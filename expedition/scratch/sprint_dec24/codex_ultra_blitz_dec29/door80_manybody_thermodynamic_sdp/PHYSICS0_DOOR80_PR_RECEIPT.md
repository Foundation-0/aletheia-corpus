# PHYSICS0 Door 80 PR Receipt

## Live PR
- URL: https://github.com/Foundation-0/physics0/pull/28
- Repo: Foundation-0/physics0, base `main`, state OPEN
- Branch: `feat/manybody-thermodynamic-exact-sdp-brackets`
- headRefOid (live, verified via `gh pr view`): `be8d38156faca806bfc724865e467f10a3e396b6`
- Title: "Certify exact rational energy brackets for five many-body models in the thermodynamic limit"
- Live body verified byte-identical to `$HOME/.cache/pr_stage/door80-PR-BODY.md` (modulo trailing newline); ends with the automated-posting disclosure line.

## Files changed
45 files, all added under `studies/manybody-thermodynamic-exact-sdp-brackets/` (3351 insertions, 0 deletions). Verified via `git show --stat be8d381` and live `gh pr view --json files`:
- 0 `.lake/` artifacts, 0 `lake-manifest.json`, 0 `*.log`, 0 `__pycache__`
- 0 internal report/critique filenames, 0 `Door 80` / `META-*` / host-path / model-name leaks in `README.md` or `REPORT.md` (grep clean)
- Key files: `README.md`, `REPORT.md`, `brackets.tsv`, `verify_manybody_sdp_exact.py` (815 lines), `verify_flux.py`, `run_r4_all.py`, `run_flux.py`, `lean/ManyBodyRdmCert.lean` (575 lines, 48 theorems), `lean_receipt.txt`, `verification0/1/2.txt`, `flux_receipt.txt`, `SHA256SUMS`

## Lean 4.37.1 receipt
- Toolchain: `leanprover/lean4:v4.37.1` (commit 6be762c4573d467cf3159beda61a8e74cc269a36)
- `lake build`: RC=0 (5 jobs); `lake env leanchecker --fresh ManyBodyRdmCert`: RC=0
- Source audit: 0 `sorry` / `admit` / `axiom` / `native_decide` / `unsafe`; 48 theorems; imports only `Init`
- Re-confirmed live in `door80-verify-clone` at `be8d381`: `leanchecker --fresh` RC=0. Recorded in committed `lean_receipt.txt`.

## 3x R4 parity receipt (re-confirmed live in verify-clone at be8d381)
- Mode 1 `python3 -I -B`, Mode 2 `python3 -I -O -B`, Mode 3 `python3 -I -B -W error` (with `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- All three outputs byte-identical to committed `verification0/1/2.txt` (md5 `1a0a2823dfe9f9a29bb8aa6d78fba81f` each); each ends `REJECTED 613` negative controls then `PASS c48ba68cecdee827a1621b660a0557794760c79a1701293b9766f470b0a69246`
- Flux verifier: all three modes byte-identical to committed `flux_receipt.txt`
- 0 bare `assert` statements in `verify_manybody_sdp_exact.py`, `run_r4_all.py`, `run_flux.py`, `verify_flux.py`

## apros gate receipt
- `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on committed `README.md`: PASS, 0 failures (2 soft A8 paragraph-length warnings only)
- Same gate on `door80-PR-BODY.md`: PASS, 0 failures (2 soft A8 warnings only)
- Zero em dashes, zero `@`-mentions, zero internal IDs, zero host paths, zero model/vendor/CLI names in both

## Cleanup confirmation
- Deleted `$HOME/.cache/pr_stage/physics0-door80` (staged repo)
- Deleted `$HOME/.cache/pr_stage/door80-verify-clone` (verification clone, including its `.lake/` and `lake-manifest.json`)
- Deleted `door80-*` helper files in `$HOME/.cache/pr_stage/` (`door80-PR-BODY.md`, `door80-PR-TITLE.md`, `door80-verify-lean.sh`, `door80-verify-python.sh`, `door80-lean-check.sh`, `door80-verify-clone/`, `door80_evidence` if present)
- Staged repo `git status` was clean at push time; no `.lake/` or `lake-manifest.json` ever entered the commit
