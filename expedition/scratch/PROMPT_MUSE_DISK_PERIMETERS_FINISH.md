# Focused Engineering Task: Fix & Run `verify_disk_perimeters_n11_12.py` (`mgpai22/math` `disk-perimeters` $n = 11..14$)

SINGLE agent; 0 workflow tools. Do NOT spend time reading external papers or LaTeX files! Everything you need is ALREADY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12/verify_disk_perimeters_n11_12.py`.

## Immediate Bug to Fix
Running `python3 -I -B verify_disk_perimeters_n11_12.py` currently passes all `n=6..15` lattice checks and fails at line 165 in `iv_scale(x, c)`:
```
File "verify_disk_perimeters_n11_12.py", line 165, in iv_scale
    c = Decimal(c)
TypeError: conversion from Fraction to Decimal is not supported
```
Fix `iv_scale(x, c)` so that when `isinstance(c, F)` (a `fractions.Fraction`), it converts `c` into a certified outward-rounded `Decimal(prec=60)` interval `(Decimal(c.numerator) / Decimal(c.denominator) - EPS, Decimal(c.numerator) / Decimal(c.denominator) + EPS)` (using `iv_mul`) — or exact `Decimal(c.numerator) / Decimal(c.denominator)` with outward `EPS` padding!

## Required Steps (Keep It Fast — Target < 90 seconds!)
1. Patch `iv_scale` (and any subsequent bug if one appears when you run `python3 -I -B verify_disk_perimeters_n11_12.py`) so the script runs cleanly to exit code `0`, `FAILURES=0`, zero bare `assert`s, and writes `DISK_PERIMETERS_N11_12_CERT.json`.
2. Ensure the script prints and records in `DISK_PERIMETERS_N11_12_CERT.json` for each `n in {11, 12, 13, 14}`:
   - The exact triangular-lattice hull perimeter `P_lat(n)` in $\mathbb{Q}(\sqrt{3})$,
   - For each admissible `(n, m)` / `(n, k)` case already computed in the script: whether the viewing-angle bound and/or area-isoperimetric bound closes the case (`CLOSED`) or leaves positive slack (`OPEN`), with exact certified slack!
3. Run 3x `-I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm identical SHA-256 of `DISK_PERIMETERS_N11_12_CERT.json`.
4. Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12` -> MUST report `PASS`.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12_receipt.txt` with exact key=value lines:
   ```
   CHECKS=<N>
   FAILURES=0
   CERT_SHA256=<sha256>
   PY_3X_PARITY=PASS
   AUDIT_CHECK=PASS
   N11_SUMMARY=<concise closed vs open cases + smallest slack>
   N12_SUMMARY=<concise closed vs open cases + smallest slack>
   N13_N14_SUMMARY=<concise closed vs open cases>
   VERDICT=<N1_PARTIAL_ADVANCE | N0_BOTTLENECK_OBSTRUCTION>
   TOP_INSIGHT=<1-line summary of what closes vs survives at n=11,12>
   ```
