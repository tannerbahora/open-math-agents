"""Generate staged family receipts from archived Git blobs and the upstream checker."""
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

OID = re.compile(r"[a-f0-9]{40}")
LEAN_PATH = re.compile(r"(proofs|reductions)/[A-Za-z0-9_.'-]+\.lean")
PREREQUISITE = re.compile(r"(statements|reductions)/[A-Za-z0-9_.'-]+\.lean")
NAME = re.compile(r"[a-z0-9][a-z0-9-]{0,48}")
LIMIT = 512 * 1024
ACCEPTED = "kernel accepted; axioms within propext, Classical.choice, Quot.sound"


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def validate_family(family):
    require(isinstance(family, dict) and set(family) == {"name", "source", "files"},
            "Invalid family fields.")
    require(NAME.fullmatch(family["name"]) and OID.fullmatch(family["source"]),
            "Invalid family name or archive commit.")
    files = family["files"]
    require(isinstance(files, list) and 1 <= len(files) <= 12, "Expected 1 to 12 files.")
    seen = set()
    for item in files:
        require(isinstance(item, dict) and set(item) == {"path", "blob"},
                "Each file requires its destination path and Git blob.")
        path, blob = item["path"], item["blob"]
        require(LEAN_PATH.fullmatch(path) and OID.fullmatch(blob), "Invalid file name or blob.")
        require(path not in seen, "Duplicate destination in family.")
        seen.add(path)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], stderr=subprocess.PIPE)


def tree_entry(repo, commit, path):
    row = git(repo, "ls-tree", "-z", commit, "--", path)
    if not row:
        return None
    info, name = row.removesuffix(b"\0").split(b"\t", 1)
    mode, kind, blob = info.decode("ascii").split()
    require(name.decode("utf-8") == path and kind == "blob" and mode == "100644",
            f"Expected a standard file at {path}.")
    return blob


def prepare(upstream, archive, family, base):
    """Preflight the entire overlay before writing any archive bytes to upstream."""
    require(OID.fullmatch(base), "Invalid upstream commit.")
    require(git(upstream, "rev-parse", "HEAD").decode().strip() == base, "Incorrect upstream checkout.")
    require(git(archive, "rev-parse", "HEAD").decode().strip() == family["source"],
            "Incorrect archive checkout.")
    require(not git(upstream, "status", "--porcelain", "-z"), "Upstream checkout must start clean.")
    files = []
    for item in family["files"]:
        path, blob = item["path"], item["blob"]
        archived = "research/finished-proofs/" + path
        require(tree_entry(archive, family["source"], archived) == blob,
                f"Archive blob mismatch at {archived}.")
        require(int(git(archive, "cat-file", "-s", blob)) <= LIMIT, f"Oversized source {path}.")
        code = git(archive, "cat-file", "blob", blob)
        digest = hashlib.sha1(b"blob " + str(len(code)).encode() + b"\0" + code).hexdigest()
        require(digest == blob, f"Source bytes differ from manifest for {path}.")
        current = tree_entry(upstream, base, path)
        require(current is None or current == blob, f"Different upstream file already exists at {path}.")
        if path.startswith("reductions/"):
            path_id = re.sub(r"[^A-Za-z0-9]", "_", Path(path).stem)
            for entry in git(upstream, "ls-tree", "-r", "--name-only", "-z", base, "--", "reductions").split(b"\0"):
                other = entry.decode("utf-8")
                if other.endswith(".lean") and other != path:
                    require(re.sub(r"[^A-Za-z0-9]", "_", Path(other).stem) != path_id,
                            f"Conflicting upstream reduction module {other}.")
            for old, _, _ in files:
                if old["path"].startswith("reductions/"):
                    require(re.sub(r"[^A-Za-z0-9]", "_", Path(old["path"]).stem) != path_id,
                            "Two staged reductions map to the same Lean module.")
        files.append((item, code, bool(current)))
    return files


def check(upstream, family, base, files, output, report):
    verified = set()
    for index, (item, code, present) in enumerate(files):
        path = item["path"]
        row = {"path": path, "blob": item["blob"], "on_upstream_at_base": present}
        report["files"].append(row)
        dest = upstream / path
        require(not dest.is_symlink() and dest.parent.resolve().parent == upstream,
                f"Unexpected checkout destination for {path}.")
        dest.parent.mkdir(exist_ok=True)
        dest.write_bytes(code)
        lint = subprocess.run([sys.executable, "-I", "tools/lint.py", path, "data/catalog.json"],
                              cwd=upstream, capture_output=True, text=True)
        info = json.loads(lint.stdout)
        row["prerequisite"] = parent = info.get("prerequisite")
        if lint.returncode or info.get("file") != path or not info.get("ok"):
            row.update(state="staged_rejected", reason="Upstream lint rejected this file.",
                       errors=info.get("errors", []))
            return
        if parent:
            require(PREREQUISITE.fullmatch(parent), "Bad prerequisite emitted by linter.")
            if parent not in verified and not tree_entry(upstream, base, parent):
                row.update(state="staged_blocked", reason=f"Unverified prerequisite {parent}.")
                return
        verdict_path = output / f"checker-{index}.json"
        rc = subprocess.run(["bash", "tools/check.sh", path, str(verdict_path)],
                            cwd=upstream).returncode
        if not verdict_path.is_file():
            row.update(state="staged_fault", reason="Checker emitted no verdict.")
            return
        verdict = json.loads(verdict_path.read_text(encoding="utf-8"))
        row["reason"] = verdict.get("reason")
        row["checker_log"] = verdict.get("log", "")
        official = verdict.get("file") == path and verdict.get("problem") == Path(path).stem
        if not (rc == 0 and official and verdict.get("verdict") == "accepted" and
                verdict.get("reason") == ACCEPTED):
            row["state"] = "staged_rejected" if verdict.get("verdict") == "rejected" else "staged_fault"
            return
        row["state"] = "staged_accepted"
        verified.add(path)
    report["state"] = "staged_accepted"


def run():
    upstream = Path.cwd()
    archive = upstream.parent / "archive"
    family = json.loads(os.environ["FAMILY"])
    base = os.environ["BASE"]
    output = (Path(os.environ["RUNNER_TEMP"]) / "proof-staging").resolve()
    output.mkdir(exist_ok=False)
    report = {"state": "staged_fault", "base": base, "source": family.get("source"),
              "family": family.get("name"), "files": []}
    try:
        validate_family(family)
        files = prepare(upstream, archive, family, base)
        check(upstream, family, base, files, output, report)
        if report["state"] != "staged_accepted" and report["files"]:
            report["state"] = report["files"][-1]["state"]
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as exc:
        report["reason"] = str(exc)
    (output / "family.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))
    # All outcomes are archived in family.json; this workflow collects receipts only.
    return 0


if __name__ == "__main__":
    if sys.argv[1:] == ["plan"]:
        families = json.loads(Path("work/final-check/staged-manifest.json").read_text(encoding="utf-8"))["families"]
        require(isinstance(families, list) and len(families) <= 12, "Expected at most 12 families.")
        for family in families:
            validate_family(family)
        require(len({family["name"] for family in families}) == len(families), "Duplicate family name.")
        print(json.dumps(families, separators=(",", ":")))
    else:
        sys.exit(run())
