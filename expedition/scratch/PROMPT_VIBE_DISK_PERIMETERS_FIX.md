# Continuation Task: Finish `verify_disk_perimeters_n11_12.py` (`mgpai22/math` `disk-perimeters` Frontier $n = 11, 12, 13, 14$)

You already wrote `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12/verify_disk_perimeters_n11_12.py` (598 lines) before hitting the previous deadline. Now fix the remaining small bugs, run the full exact verification, verify `3x -I` parity and `audit-check`, and write the receipt!

## Exact Bugs Already Seen on First Run
1. Line 403: `check(f"lattice n={n} b_n", b == 1, f"b={b}")` failed for `n=12` because the optimal triangular-lattice perimeter for `n=12` IS `9 = 9 + 0*sqrt(3)` (`b=0`, NOT `b=1` — e.g. the 3-4-3-2 hex-cluster has 9 unit boundary steps; verify by exact lattice hull search for `n=6..15`, checking `n=11 -> 7+sqrt(3)`, `n=12 -> 9`, `n=13 -> 8+sqrt(3)`, `n=14 -> 10`, `n=15 -> 9+sqrt(3)`). Fix that check cleanly (e.g. check `b == (n % 2)` or exact expected tuple `(a, b)` for `n=11..15`, AND report exact `m_int` = strictly interior lattice points vs boundary points!).
2. Line 425: `NameError: name 'A' is not defined` — add `A = {}` before `for m in range(1, 10): A[m] = ...` (and check any other uninitialized dicts/vars in lines 425–598).

## Required Checks & Outputs
1. Fix all runtime/logic issues in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12/verify_disk_perimeters_n11_12.py` so it runs cleanly to exit code `0`, zero bare `assert`s, zero `float` in exact-$\mathbb{Q}(\sqrt{3})$ parts, and writes `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12/DISK_PERIMETERS_N11_12_CERT.json` with exact algebraic/certified-`Decimal(prec=60)` verdicts for:
   - Exact reproduction of `n = 9` and `n = 10` certificates from `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal/results/disk-perimeters/` (referencing the exact equations/constants).
   - Frontier analysis for **`n = 11`, `n = 12`, `n = 13`, `n = 14`**:
     - Does Shishir's linear viewing-angle majorant (`eq (4)`) alone close any `m_int` case for `n = 11` or `n = 12`? Report the EXACT algebraic slack `max_S - 360*m_int` in $\mathbb{Q}(\sqrt{3})$ (and `Decimal(prec=60)`) for every `(n, m_int)` pair (`n in {11, 12, 13, 14}`, all valid `m_int`)!
     - Does combining the angle-sum majorant with the exact area bound (disk packing area $\ge n \cdot \text{hex-Voronoi}$ / Fejes Tóth area bound $A_{\mathrm{hull}} \ge (n - h/2 - 1)\cdot 2\sqrt{3}$ or Thue–Groemer area + isoperimetric / chord-angle slack) close any open `(n, m_int)` case at `n = 11` or `n = 12`, OR identify the exact smallest surviving `(n, m_int)` bottleneck cases and their exact slack!
     - Explicitly distinguish **PASS/CLOSED**, **OPEN BOTTLENECK (with exact slack)**, and **matched-null / sanity checks**.
2. Run 3x `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm identical SHA-256 of `DISK_PERIMETERS_N11_12_CERT.json`.
3. Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12` and confirm `PASS`.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12_receipt.txt` with exact key=value lines:
   - `CHECKS=<N>`
   - `FAILURES=0`
   - `CERT_SHA256=<sha256>`
   - `PY_3X_PARITY=PASS`
   - `AUDIT_CHECK=PASS`
   - `N11_SUMMARY=<concise exact closed vs open m_int cases + smallest slack>`
   - `N12_SUMMARY=<concise exact closed vs open m_int cases + smallest slack>`
   - `N13_N14_SUMMARY=<concise exact closed vs open m_int cases>`
   - `VERDICT=<N1_BREAKTHROUGH | N1_PARTIAL_ADVANCE | N0_BOTTLENECK_OBSTRUCTION>`
   - `TOP_INSIGHT=<1-line exact mathematical finding>`
