# Frontier Geometry & Exact Certification: `mgpai22/math` `disk-perimeters` (Schürmann Conjecture 10) at $n = 11, 12, 13, 14$

You are in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12`.
Reference portal (read in <=400L slices): `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal/results/disk-perimeters/` (especially its README/paper/Lean/Python files).

## Step 1 — Fix & Run Existing Verifier (`verify_disk_perimeters_n11_12.py`)
1. Read `verify_disk_perimeters_n11_12.py` in two <=350L chunks.
2. Fix the immediate bug at line 165 (`iv_scale` calling `Decimal(c)` on a `Fraction` — convert exact `Fraction(p, q)` using directed outward-rounded interval arithmetic `p/q` with `ROUND_FLOOR`/`ROUND_CEILING` in `Decimal(prec=60)`!), plus any remaining runtime/logic bugs.
3. Confirm it reproduces `n = 6..10` from `mgpai22/math/results/disk-perimeters/` exactly (`0` failures) AND certifies the exact triangular-lattice hull perimeters for `n = 6..15`:
   - `n=11: 7 + sqrt(3)` (`boundary=8, m_int=3`)
   - `n=12: 9` (`boundary=9, m_int=3`)
   - `n=13: 8 + sqrt(3)` (`boundary=9, m_int=4`)
   - `n=14: 10` (`boundary=10, m_int=4`)
   - `n=15: 9 + sqrt(3)` (`boundary=10, m_int=5`)

## Step 2 — Exact Frontier Tomography & Steelman Push at $n = 11, 12, 13, 14$
For every `n in {11, 12, 13, 14}` and every admissible hull-boundary count `h` / interior disk count `m = n - h`:
1. Compute the **EXACT algebraic slack** in $\mathbb{Q}(\sqrt{3})$ (and certified `Decimal(prec=60)` interval) of Shishir's linear viewing-angle majorant (`eq (4)`): `max_S(n, m) - 360 * m`.
   - Record which `(n, m)` pairs are ALREADY CLOSED (`max_S < 360 * m`) and which remain OPEN (`max_S >= 360 * m`), with exact slack!
2. **Steelman Push (Law 2):** For every surviving OPEN `(n, m)` pair at **`n = 11`** and **`n = 12`**:
   - Test the **exact area-isoperimetric / Fejes Tóth–Groemer packing area wall**: for $n$ unit-diameter (radius $1/2$, center-to-center distance $\ge 1$ — check `mgpai22/math` normalization carefully: unit-radius distance $\ge 2$ vs unit-diameter distance $\ge 1$!) disks with $h$ hull vertices and $m$ interior disks, compare the exact Groemer/Fejes Tóth convex-hull area lower bound against the exact $h$-gon isoperimetric area upper bound $P_{\mathrm{lat}}(n)^2 / (4 h \tan(\pi/h))$ (and check the refined bound when side lengths $d_i \ge 1$ constrain the perimeter $P = \sum d_i \le P_{\mathrm{lat}}(n)$).
   - Test **sharpened viewing-angle / chord-cap majorants** (e.g., exact concave envelope of the 1-edge angle contribution $\theta(d)$ on $[1, 2]$ or 2-segment piecewise linear refinement, or coupling the angle excess $\sum (d_i - 1)$ with the area deficit).
   - Determine honestly (`Law 4`): does ANY rigorous operator close ALL open `(11, m)` cases (proving Schürmann Conjecture 10 for $n = 11$!), OR does it close a strict subset of `(11, m)` / `(12, m)` cases, OR does a concrete surviving bottleneck `(n, m)` remain with an exact certified slack? Report exact numbers and exact witnesses!

## Step 3 — Verification Gates & Receipt
1. Ensure zero bare `assert`s, zero `float` in exact-$\mathbb{Q}(\sqrt{3})$ parts, clean certified interval arithmetic in `Decimal(prec=60)`, and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12/DISK_PERIMETERS_N11_12_CERT.json`.
2. Run 3x `-I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm identical `CERT_SHA256`.
3. Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12` and confirm `PASS`.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12_receipt.txt` with exact key=value lines:
   ```
   CHECKS=<N>
   FAILURES=0
   CERT_SHA256=<sha256>
   PY_3X_PARITY=PASS
   AUDIT_CHECK=PASS
   N11_SUMMARY=<exact closed vs open m cases + smallest slack>
   N12_SUMMARY=<exact closed vs open m cases + smallest slack>
   N13_N14_SUMMARY=<exact closed vs open m cases>
   VERDICT=<N1_BREAKTHROUGH_N11 | N1_PARTIAL_ADVANCE | N0_BOTTLENECK_OBSTRUCTION>
   TOP_INSIGHT=<1-line exact mathematical finding>
   ```
