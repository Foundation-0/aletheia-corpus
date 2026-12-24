FAST FINISH-UP PASS (<=180s) for `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_artin_hasse_kummer_w4/`.

ALREADY COMPLETED ON DISK:
- `verify_artin_hasse_kummer_w4.py` (19,720 B)
- `CERT.json` (147,669 B)

DO NOT rewrite from scratch unless a test fails. Execute these 4 exact steps immediately:
1. Run `3× -I` parity check on `verify_artin_hasse_kummer_w4.py`:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_artin_hasse_kummer_w4/verify_artin_hasse_kummer_w4.py`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_artin_hasse_kummer_w4/verify_artin_hasse_kummer_w4.py`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_artin_hasse_kummer_w4/verify_artin_hasse_kummer_w4.py`
   Confirm all 3 exit 0, `0` bare asserts, `0` floats, identical `CERT.json` SHA-256 across all 3 runs, and `all_checks_passed: true` (if the last edit introduced a tiny bug, fix it cleanly and re-run `3× -I`).
2. Inspect `CERT.json` and write compact `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_artin_hasse_kummer_w4/FINDINGS.md` (`<=30` lines):
   - Exact proved/confirmed cure formula for general `(s, m, n)` (explicit Fermat-quotient / rational `C_s` / signed-sum CM trace correction at `p = 5, 7, 11`, `s in {1, 2, 3, 4, 6}`, including `(p=5, s=1,2, m=-26, n=1, K=4)`!).
   - Exact verdict at the `p^2` wall (`p = 5, K = 23, 24`, `d = 25`): exact valuation before & after `Cure 1b` / `Cure 2` (does it heal `292 -> 293+` or what exact mode survives?).
   - Exact Kummer irregular-prime `+1` upward antipode selection rule across `p in {37, 59, 67}` vs regular controls (`p = 7..71`): exact `(p, 2k) -> K` law + verbatim numbers + any honest falsifications!
   - Exact SHA-256 hashes of `verify_artin_hasse_kummer_w4.py` and `CERT.json`.
3. Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan` on `verify_artin_hasse_kummer_w4.py`, `CERT.json`, and `FINDINGS.md` (PASS on all 3).
4. Write a `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_ah_kummer_receipt.txt` summarizing all exact verdicts + SHA-256s.
