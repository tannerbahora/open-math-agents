# Check dependent proofs before upstream submission

The staged workflow checks each family against one pinned upstream checkout plus the exact staged ancestors listed in its manifest. It runs the upstream linter, type guard, Lean kernel and axiom audit in order. Each family gets a separate runner and reuses its Lean installation between its files. At most two families run at once.

Install `staged-proof-preflight.yml` at `.github/workflows/staged-proof-preflight.yml` and `staged.py` at `work/final-check/staged.py` on the fork branch `final-proof-preflight`. Commit the mature source files at `research/finished-proofs/<path>` on the fork. On the workflow branch, push `work/final-check/staged-manifest.json` with this shape, replacing the example hashes with actual Git object IDs.

```json
{
  "families": [{
    "name": "reix",
    "source": "<full 40-character archive commit>",
    "files": [
      {"path": "reductions/mse-1416221.R1.H2.R1.H2.R1.lean", "blob": "<40-character Git blob>"},
      {"path": "proofs/mse-1416221.R1.H2.R1.H2.R1.H1.lean", "blob": "<40-character Git blob>"}
    ]
  }]
}
```

List ancestors before dependents. The checker validates the pinned archive tree, file type and blob digest before copying any source. An existing upstream file must have the identical blob. The official linter identifies the prerequisite for each file, and the checker requires it on upstream or previously verified in the same family. The final compile runs with an empty credential environment, reduced privileges and the network disabled.

Read the per-family JSON artifact for the outcome. A successful family reports `staged_accepted` for the family and every file. Compilation errors produce `staged_rejected`; absent prerequisites produce `staged_blocked`. Incomplete or inconsistent runs produce `staged_fault` or no receipt. Every family receipt is provisional. After an upstream parent merges, run the independent one-file preflight against that merged base before submitting a child.
