# Focused Diagnostic & Certification Task: Finish `verify_odd_polygon_s5.py` (`mgpai22/math` `odd-polygon-hulls` Section 5)

SINGLE agent; 0 workflow tools. You are in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_odd_polygon_s5`.

## Current State
`verify_odd_polygon_s5.py` (23.4 KiB) runs cleanly in <3s and produces `ODD_POLYGON_S5_CERT.json`, currently reporting:
`checks=1152 failures=212`
`FAILED: ['spec.k5.direct_vs_closed', 'spec.k5.eta_identity', 'spec.k5.eta_is_min', 'spec.k5.gap_formula', 'spec.k7.direct_vs_closed', ...]`

## Required Steps
1. Inspect the failing checks in `verify_odd_polygon_s5.py` AND compare the exact cyclic kernel definition against `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal/odd-polygon-hulls/results/odd-polygon-hulls/paper/main.tex` (Section 3/5) and `lean/OddHulls/Kernel.lean`.
2. Determine honestly (`Law 4`):
   - Is `spec.k*.direct_vs_closed` / `eta_identity` / other failures caused by a factor-of-2, sign, or indexing bug in `verify_odd_polygon_s5.py`? If so, fix the script bug cleanly!
   - OR did any Section 5 claim in `paper/main.tex` genuinely fail an exact counterexample? If so, record it as a verified `SECTION5_GAP` check (so `FAILURES=0` reflects exact verification of the TRUE mathematical predicate, with the counterexample explicitly recorded in `ODD_POLYGON_S5_CERT.json` and the receipt!).
3. Ensure zero floats in exact-$\mathbb{Q}(\sqrt{5})$ parts, certified outward `Decimal(prec=60)` intervals elsewhere, zero bare `assert`s, `FAILURES=0`.
4. Run 3x `-I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) confirming identical SHA-256 of `ODD_POLYGON_S5_CERT.json`.
5. Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_odd_polygon_s5` -> MUST report `PASS`.
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_odd_polygon_s5_receipt.txt` (exact absolute path!) with exact key=value lines:
   ```
   CHECKS=<N>
   FAILURES=0
   CERT_SHA256=<sha256>
   PY_3X_PARITY=PASS
   AUDIT_CHECK=PASS
   K5_EXACT_Q_SQRT5=<PASS/FAIL + exact alpha_5 and spectral gap formula>
   SECTION5_CLAIMS_TESTED=<count + exact PASS/TIGHT/GAP verdict>
   LEAN_CONTRIB_CANDIDATE=<yes/no + 1-line description of exact theorem to formalize>
   VERDICT=<N1_SHARP_STABILITY_THEOREM | N1_SECTION5_GAP_FOUND | N0_CONFIRMED_TIGHT>
   TOP_INSIGHT=<1-line exact mathematical takeaway>
   ```
