# PR ship receipt: blood-continuum-ai exact-rational IR verifier

- Live PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/23 (OPEN; base `main`, head `feat/blood-continuum-ai-ir-verifier`)
- Commit SHA: `f2c1316ee991d7c4c3aa9458070c1bfe0b3fdead` (27 files, all under the target path; working tree clean)
- Target path: `studies/blood-continuum-ai/` (repo convention per PRs #13, #21, #22: README + SHA256SUMS + verify scripts)
- SHA256SUMS: 26/26 entries OK, re-sealed in the clone after prose cleanup; manifest SHA-256 `f5486ea42fee6de9ca0c6f14d7b4081994906f7c1c31e00d315084ba33506b39`
- 3x R4 byte-identical stdout SHA-256 (modes `-I -B`, `-I -O -B`, `-I -B -W error`; all exit 0, empty stderr): suite `b4994547905e6e3511a1add41cdb995e528c72ea9e01d04926dee62f929b63c9`; checker `1bac15daea537929c497bb9fd099aafcfad999f4a4b688ec0004d286823cd4a0`
- Mutation battery: 163/163 killed, 0 survivors, 0 excuses (105 checker, 46 domain, 12 IR); runner stdout SHA-256 `15c012facb6d9aa628ee06c8020b0ac3a4cce5eab0b7f8f7f2a3ac275619f13a`
- Suite results re-confirmed in clone: 18/18 certified, 42/42 claims, 21/21 false controls refuted, 54/54 forgeries rejected, 144/144 tamper edits rejected, 88/88 probes, 40,428 exact samples with 0 violations, 0 bare assertions
- Cleanup applied in the clone copy only (original `deliverable/` untouched): "Round 3" removed from THEOREMS.md section 8 title and FINDINGS.md title/link; "R4 modes" reworded to "interpreter modes"; zero em dashes, zero `/home/` paths, zero internal IDs, zero secrets, zero `__pycache__`/`.pyc`
- apros gate (`verify_apros_gate.py --dupes --strict`): local `PR_BODY.md` 0/0 PASS; live PR body fetched back via `gh pr view 23 --json body` also 0/0 PASS (0 failures, 0 warnings)
- CI: `hunt-verify` check on PR #23 passed (6s); no `hunt/` files in the PR
