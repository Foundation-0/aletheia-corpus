# Task: Stage-1 Exact Frontier Probe of Schürmann Conjecture 10 (`mgpai22/math` `disk-perimeters`) at $n = 11, 12, 13, 14$

Working directory: `$HOME/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12` (create if absent).
Read-only portal repo: `$HOME/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/disk-perimeters/` (inspect `lattice.py`, `lean/DiskPerimeters.lean`, `REVIEW.md`, and `paper/main.tex` sections 8–9 on $n=9, 10$ viewing-angle bounds!).

## Goal
Extend and stress-test the interior viewing-angle winding operator of `disk-perimeters` (which proved Schürmann Conjecture 10 for $n = 6..10$) onto the open frontier **$n = 11, 12, 13, 14$**, using pure-stdlib Python with exact arithmetic in $\mathbb{Q}(\sqrt{3})$ (pairs `(a, b)` for `a + b*sqrt(3)` over `Fraction`) plus high-precision `Decimal` (`prec=60`) with explicit certified error bounds for transcendental `atan`/`pi` inequalities (ZERO bare `assert`s, ZERO personal/home paths, ZERO internal IDs in code/comments):
1. **Exact Triangular-Lattice Benchmarks in $\mathbb{Q}(\sqrt{3})$ for $n = 6..15$:**
   - Independently compute & verify the exact triangular-lattice minimal scaled center perimeter $P_{\mathrm{lat}}(n) = a_n + b_n \sqrt{3}$ for $n = 6..15$ (comparing against `lattice.py` AND checking `b_n`, number of boundary centers $k$, and number of interior centers $m_{\mathrm{int}} = n - k$).
   - Check specifically $n = 11$ (`7 + √3`? `6 + 2√3`? verify exact minimum!) and $n = 12$ (`8 + √3`? `6 + 2√3`? `9`? verify exact minimum!).
2. **Reproduce the $n = 9$ and $n = 10$ Angle-Sum Certificates from `DiskPerimeters.lean`:**
   - Extract the exact viewing-angle upper bound $F_m(\ell)$ (maximum total angle under which $m$ interior centers at mutual distance $\ge 1$ and boundary distance $\ge 1$ can see a boundary edge of length $\ell$), the linear/piecewise-linear bounding function $\alpha \ell + \beta$, and the area constraint used for $n = 9$ and $n = 10$ in `DiskPerimeters.lean` / `paper/main.tex`.
3. **Frontier Test at $n = 11$ and $n = 12$ (Can the Angle-Sum + Area Operator Close $n = 11$ or $n = 12$?!):**
   - For EVERY feasible boundary-vs-interior split $(k, m_{\mathrm{int}})$ with $k + m_{\mathrm{int}} = n$ ($n \in \{11, 12, 13, 14\}$):
     - Compute the minimum possible boundary perimeter $P$ required by: (a) trivial boundary separation $P \ge k$, (b) the area lower bound (Groemer / Fejes Tóth / Thue hexagon cell area for $m_{\mathrm{int}}$ interior + $k$ boundary disks) combined with the isoperimetric inequality $P^2 \ge 4 \pi A$ (or polygonal isoperimetric bound $P^2 \ge 4 k \tan(\pi/k) A$), AND (c) the `disk-perimeters` interior viewing-angle winding inequality $\sum_{j=1}^k F_{m_{\mathrm{int}}}(\ell_j) \ge 2\pi m_{\mathrm{int}}$!
     - Determine **explicitly** for $n = 11$ and $n = 12$:
       1. Which $(k, m_{\mathrm{int}})$ cases are ALREADY closed unconditionally by the 1-line or piecewise-linear viewing-angle bound + area inequality?
       2. What is the **EXACT remaining bottleneck case(s)** $(k^*, m_{\mathrm{int}}^*)$ and the exact numerical gap $\Delta P = P_{\mathrm{lat}}(n) - P_{\mathrm{lb}}(k^*, m_{\mathrm{int}}^*)$ (positive = open slack needing a stronger bound; $\le 0$ = **CLOSED!!**)?
       3. Whether a sharpened piecewise-linear / 2-segment viewing-angle bound (or 4-observer angle bound) closes $n = 11$ or $n = 12$, OR whether a genuine non-lattice near-extremizer / angle-sum obstruction blocks it!

## Exact Verification Gates
1. Write `verify_disk_perimeters_n11_12.py` (pure stdlib, exact $\mathbb{Q}(\sqrt{3})$ + certified `Decimal(prec=60)`, ZERO bare `assert`s, ZERO home paths) emitting deterministic JSON `DISK_PERIMETERS_N11_12_CERT.json` with `CERT_SHA256`.
2. Run `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> `FAILURES=0`.
3. Run `"$HOME/.local/bin/aletheia" audit-check "$HOME/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12"` -> `0` failures.
4. Write concise receipt (`<=14` lines) to `$HOME/Projects/expedition/scratch/mgpai22_disk_perimeters_n11_12_receipt.txt`:
   ```
   TOTAL_CHECKS=...
   FAILURES=0
   CERT_SHA256=...
   LATTICE_N11_EXACT=...
   LATTICE_N12_EXACT=...
   N9_N10_ANGLE_SUM_REPRO=PASS
   N11_CASES_CLOSED=...
   N11_BOTTLENECK=...
   N12_CASES_CLOSED=...
   N12_BOTTLENECK=...
   FRONTIER_VERDICT=...
   PY_3X_PARITY=PASS
   AUDIT_CHECK=PASS
   ```
   Keep stdout concise.
