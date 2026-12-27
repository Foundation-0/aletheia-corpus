# PR ship receipt: HydroCert-Q

- Live PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/29 (base `main`, head `feat/hydro-cert-q-water-hammer`)
- Commit SHA: `a3c184966859bfe00012f83f386bb4cf6d719f72` (single commit, no AI trailers, 17 files under `studies/hydro-cert-q/`)
- SHA256SUMS: `sha256sum -c SHA256SUMS` passed 16/16 OK both in `deliverable/` and in the fresh clone
- 3-mode verifier digest (identical, exit 0 each): `2b19d73e221d14bfb90b7ae205ef2be41b068a02625906f4ea51abc88aaff9cd`
  - modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `verify_hydro_certs.py`; 291,598 node samples
- Mutation suite: 261/261 mutants rejected in pinned mode and 261/261 in unpinned mode; 10/10 controls pass; exit 0
- Hygiene: 0 `__pycache__`/`.pyc`, 0 `/home/` paths, 0 em-dashes, 0 internal IDs (R4, Track S*, EXP-*, KG-*, SOP-*, CS-*, LPI-*, AUDIT-*, Wave-*, Round-*)
- apros gate (`verify_apros_gate.py --dupes --strict`): FINDINGS.md 0/0, METHODS.md 0/0 (no README.md exists in the deliverable), PR body local 0/0, live PR body 0/0
- CI: `verify` check (hunt-verify workflow) GREEN, passed in 6 s: https://github.com/[REDACTED_SECRET:private_org_ref]/actions/runs/52058140085/job/160964648443
- Live PR body fetched via `gh pr view 29 --json body` matches the gated local draft (only a trailing newline added by GitHub); automated-posting line present exactly once
- Cleanup: `/tmp/ship_def_hydro_cert_q` and all `/tmp/hydro_*.md` / log files removed
