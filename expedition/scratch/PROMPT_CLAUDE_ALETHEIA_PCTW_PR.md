Integrate, verify, and ship the already-verified **Claim-to-Witness Tomography (`P_CTW`) Engine** into `Foundation-0/aletheia` as a clean pull request (branch `feat/pctw-claim-witness-tomography`).

### Source Artifacts Already Verified on Disk (3x -I PASS, 12/12 Mutant Kills!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pctw_tomography/pctw_engine.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pctw_tomography/verify_pctw_tomography.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pctw_tomography/PCTW_TOMOGRAPHY_CERT.json`

### Integration & Engineering Rules
1. Clone `Foundation-0/aletheia` freshly into `/tmp/aletheia_pctw_pr` from `main` and create branch `feat/pctw-claim-witness-tomography`.
2. Inspect the repo's existing Python package layout, CLI subcommands, and test structure first.
3. Integrate cleanly following `Foundation-0/aletheia`'s exact conventions:
   - Place the core stdlib-only engine module cleanly in the package (e.g. `aletheia/pctw.py` or wherever modules live — check the actual repo layout!) and expose a clean CLI command (e.g. `pctw-check <bundle_dir> --manifest <manifest.json> [--json]`) if the repo has a CLI entrypoint, PLUS keep a clean standalone reproducible verification suite & tests (e.g. `tests/test_pctw_tomography.py` + `studies/pctw_tomography/` if `studies/` exists, or `tests/` + `docs/`).
   - Pure Python stdlib ONLY (`ast`, `re`, `json`, `hashlib`, `fractions.Fraction`, `pathlib`, `tempfile`, `shutil`). ZERO third-party dependencies, ZERO bare `assert`s in verifier scripts (keep R4 `-O` parity: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` MUST all execute identically with `failures=0` and bit-identical JSON cert!).
   - Also run `pctw` on at least ONE real bundle inside `Foundation-0/aletheia` itself (or a real-shape self-check test) in addition to the 3 positive bundles, 12-class single-fault mutant-kill suite (`12/12` = `100%`), and Lean comment/string lexer hardening suite!
4. Run ALL existing repo tests (`pytest` or `unittest` — check how `Foundation-0/aletheia` runs tests) and verify `0` regressions!
5. Run `$HOME/.local/bin/aletheia audit-check` on the new files/directories (`status=PASS`, `0` leaks, `0` bare asserts, `0` pycache!).
6. **External Writing (`apros` / Hygiene):**
   - Direct, clear engineering prose (author: Ahraz Arifuddin).
   - ZERO internal tracking IDs (`Rank *`, `EXP-*`, `SOP-*`, `LPI-*`, `P6*`, `Track S*`, `AUDIT-*`), ZERO `/home/<user>` paths, ZERO AI/vendor/CLI mentions or `Co-Authored-By` trailers anywhere in code, docs, commit messages, or PR body!
7. Commit cleanly, push `git push -q -u origin feat/pctw-claim-witness-tomography`, and open the PR via `gh pr create --repo Foundation-0/aletheia --base main --head feat/pctw-claim-witness-tomography ...`.
8. Write a concise receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pctw_aletheia_pr_receipt.txt` with `PR_URL`, `COMMIT_SHA`, `EXISTING_TESTS_STATUS`, `PCTW_3X_CHECKS`, `MUTANT_KILL_RATE`, `CERT_SHA256`, `CLI_SMOKE_TEST`, and `AUDIT_CHECK`.
