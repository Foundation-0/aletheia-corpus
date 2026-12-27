# PR ship receipt: FusionCert-Q

- Live PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/30 (branch `feat/fusion-cert-q-tokamak-vde` -> `main`)
- Commit SHA: `142db5e0d2ef6e5959bafc85bf70751f6e150060` (single commit, 13 files under `studies/fusion-cert-q/`)
- SHA256SUMS in `deliverable/` and in the pushed copy: 12/12 OK, exit 0
- Checker, 3 CPython modes (`-I -B`, `-I -O -B`, `-I -B -W error`): all exit 0, identical report SHA-256 `b023aabbd3b8d9692c1266c20fe4ac36263765c0d51f43f19cb046f635b42e67`
- Mutation tests: 169/169 pinned and 169/169 unpinned mutants rejected, 0 false accepts, 0 crashes, 0 wrong verdicts
- apros gate (`verify_apros_gate.py --dupes --strict`) on README.md, FINDINGS.md, METHODS.md: 0 failures, 0 warnings each
- Hygiene in pushed copy: 0 `/home/` paths, 0 em dashes, 0 internal IDs, 0 `__pycache__`/`.pyc`
- CI `verify` check (hunt-verify workflow): pass (green), run https://github.com/[REDACTED_SECRET:private_org_ref]/actions/runs/52058898708
- PR body gate before posting: 0/0; live body re-fetched via `gh pr view` and re-gated: 0 failures, 0 warnings, `Automated posting` line present exactly once
- Cleanup: `/tmp/ship_def_fusion_cert_q`, `/tmp/fusion_pr_body.md`, `/tmp/fusion_live.md` and temp JSON reports removed
