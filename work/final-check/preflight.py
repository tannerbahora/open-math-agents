import hashlib
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path

BASE = os.environ["BASE"]
C = json.loads(os.environ["CANDIDATE"])
P = C["path"]
D = Path(os.environ["RUNNER_TEMP"]) / "proof-preflight"
D.mkdir(exist_ok=True)
report = D / "report.json"
receipt = dict(base=BASE, head=C["head"], path=P, blob=C["blob"])

def gh(path):
    req = urllib.request.Request("https://api.github.com/repos/" + path,
        headers={"User-Agent": "proof-preflight", "Accept": "application/vnd.github+json",
                 "Authorization": "Bearer " + os.environ["PREFLIGHT_READ_TOKEN"]})
    try:
        with urllib.request.urlopen(req, timeout=35) as response:
            return json.load(response)
    except (urllib.error.URLError, TimeoutError) as exc:
        hold(f"Could not verify the GitHub comparison ({exc!s}).", "fault")

def git(*args):
    return subprocess.check_output(["git", *args])

def local_sha(rev, path):
    q = subprocess.run(["git", "rev-parse", "--verify", rev + ":" + path],
                       text=True, capture_output=True)
    return q.stdout.strip() if q.returncode == 0 else None

def record(state, reason, **extra):
    data = dict(receipt, state=state, reason=reason, **extra)
    report.write_text(json.dumps(data, indent=2), encoding="utf-8")
    print(f"{state}: {P}: {reason}")
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as out:
        print(f"**{state}** · `{P}` · {reason}\n\nBase `{BASE}` · blob `{C['blob']}`", file=out)

def hold(reason, state="held"):
    record(state, reason)
    sys.exit(0)

if sys.argv[1] == "finish":
    raw = D / "verdict.json"
    if not raw.is_file():
        hold("The project checker generated no verdict.", "fault")
    v = json.loads(raw.read_text(encoding="utf-8"))
    if int(sys.argv[2]) != 0 or v.get("file") != P or v.get("verdict") != "accepted" or v.get("reason") != "kernel accepted; axioms within propext, Classical.choice, Quot.sound":
        record("rejected" if v.get("verdict") == "rejected" else "fault",
               v.get("reason", "Incomplete project verdict"), project=v)
    else:
        record("accepted", v["reason"], project=v)
    sys.exit(0)

oid = lambda v: bool(re.fullmatch(r"[a-f0-9]{40}", v))
assert oid(BASE) and oid(C["head"]) and oid(C["blob"])
assert re.fullmatch(r"(proofs|reductions)/[A-Za-z0-9_.'-]+\.lean", P)
assert git("rev-parse", "HEAD").decode().strip() == BASE
pr = C.get("prerequisite")
if pr:
    assert re.fullmatch(r"(statements|reductions)/[A-Za-z0-9_.'-]+\.lean", pr)
    if not local_sha(BASE, pr):
        hold(f"Awaiting upstream prerequisite {pr}.", "blocked_on_parent")
up = "lefttosolve2/open-math-agents/"
fk = "tannerbahora/open-math-agents/"
cmp = gh(fk + "compare/" + BASE + "..." + C["head"] + "?per_page=1")
f = cmp.get("files", [])
if len(f) != 1 or f[0]["filename"] != P or f[0].get("sha") != C["blob"]:
    hold("The exact head does not have precisely the declared one-file diff.")
status = f[0]["status"]
current = local_sha(BASE, P)
if status == "added" and current:
    hold("Upstream already contains the proposed addition.")
if status == "modified" and P.startswith("proofs/") and current:
    old = gh(up + "contents/" + P + "?ref=" + cmp["merge_base_commit"]["sha"])
    if old.get("sha") != current:
        hold("The upstream incumbent changed after this branch diverged.")
    (D / "old.lean").write_bytes(git("show", BASE + ":" + P))
elif status != "added":
    hold("The change is neither a new file nor a replacement proof.")
req = urllib.request.Request("https://raw.githubusercontent.com/" + fk + C["head"] + "/" + P)
with urllib.request.urlopen(req, timeout=35) as r:
    src = r.read(512 * 1024 + 1)
assert len(src) <= 512*1024
assert hashlib.sha1(b"blob " + str(len(src)).encode() + b"\0" + src).hexdigest() == C["blob"]
path = Path(P)
path.parent.mkdir(exist_ok=True)
path.write_bytes(src)
if status == "modified":
    size = subprocess.check_output([sys.executable, "-I", "tools/prooflen.py", D / "old.lean", P], text=True)
    if size.split()[0] != "shorter":
        hold("The upstream proof-length rule was not met.")
q = subprocess.run([sys.executable, "-I", "tools/lint.py", P, "data/catalog.json"], capture_output=True, text=True)
if q.returncode:
    if not q.stdout.strip():
        hold("Project linter produced no JSON.", "fault")
    hold("Project lint: " + "; ".join(json.loads(q.stdout)["errors"]), "rejected")
with open(os.environ["GITHUB_OUTPUT"], "a") as o:
    print("ok=1", file=o)
    print("path=" + P, file=o)
