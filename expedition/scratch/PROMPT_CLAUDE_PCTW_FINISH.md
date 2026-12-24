Complete and ship the nearly-finished `P_CTW` Claim-to-Witness Tomography PR already in `/tmp/aletheia_pctw_pr` on branch `feat/pctw-claim-witness-tomography` for `Foundation-0/aletheia`.

### Existing Work Already on Disk (DO NOT rewrite from scratch — inspect & finish!)
- `/tmp/aletheia_pctw_pr/aletheia/pctw.py`
- `/tmp/aletheia_pctw_pr/aletheia/cli.py`
- `/tmp/aletheia_pctw_pr/studies/pctw_tomography/verify_pctw_tomography.py`
- `/tmp/aletheia_pctw_pr/studies/pctw_tomography/manifests/`

### Finish Checklist (Fast & Clean!)
1. Run `studies/pctw_tomography/verify_pctw_tomography.py` under 3x parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — with `PYTHONPATH=/tmp/aletheia_pctw_pr` only if needed, or clean relative import so `-I -B` works!) confirming `failures=0` and bit-identical `PCTW_TOMOGRAPHY_CERT.json` (including `3/3` positive bundles, `12/12` single-fault mutant kills, lexer hardening, and real-bundle self-check!).
2. Add concise `studies/pctw_tomography/README.md` (direct `apros` prose, author: Ahraz Arifuddin, ZERO internal tracking IDs like `Rank *`/`EXP-*`/`SOP-*`/`LPI-*`, ZERO `/home/<user>` paths, ZERO AI/vendor/CLI mentions!) and `studies/pctw_tomography/SHA256SUMS` (`sha256sum -c SHA256SUMS PASS`).
3. Add focused unit tests in `tests/test_pctw_tomography.py` covering `pctw` module + `aletheia pctw-check` CLI smoke test (JSON + exit codes on pass & fail).
4. Run `python3 -B tests/run_all.py` (or `pytest` — whichever `Foundation-0/aletheia` uses) and confirm ALL existing + new tests PASS with `0` regressions!
5. Run `$HOME/.local/bin/aletheia audit-check /tmp/aletheia_pctw_pr/studies/pctw_tomography` AND `$HOME/.local/bin/aletheia audit-check /tmp/aletheia_pctw_pr/aletheia/pctw.py` (`status=PASS`, `0` leaks, `0` bare asserts, `0` pycache!).
6. Commit cleanly on `feat/pctw-claim-witness-tomography` (NO `Co-Authored-By` or AI mentions!), push `git push -q -u origin feat/pctw-claim-witness-tomography`, and open the PR via `gh pr create --repo Foundation-0/aletheia --base main --head feat/pctw-claim-witness-tomography ...`.
7. Write concise receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pctw_aletheia_pr_receipt.txt` with `PR_URL`, `COMMIT_SHA`, `EXISTING_TESTS_STATUS`, `PCTW_3X_CHECKS`, `MUTANT_KILL_RATE`, `CERT_SHA256`, `CLI_SMOKE_TEST`, and `AUDIT_CHECK`.
