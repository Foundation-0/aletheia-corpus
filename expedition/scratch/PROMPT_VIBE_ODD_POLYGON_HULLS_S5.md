# Exact Algebraic Tomography of `mgpai22/math` `odd-polygon-hulls` Section 5 (Zero Floats!)

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_odd_polygon_s5`.
Read the primary source in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal/odd-polygon-hulls/results/odd-polygon-hulls/` (specifically `REVIEW.md`, `paper/main.tex` — especially Section 5 on near-maximal branching and direction-balance stability — and its existing floating-point Python check script).

## Why This Matters (`REVIEW.md:32`)
`REVIEW.md:32` explicitly states:
> "The near-maximal branching and direction-balance observations in Section 5 of the note (pages 4 to 5) are informal. The Python checks are floating-point tests of the paper's construction. Neither the tests nor the Section 5 results enter the Lean proof."

## Required Deliverables (Zero Floats in Exact Parts; Certified `Decimal(prec=60)` Elsewhere!)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_odd_polygon_s5/verify_odd_polygon_s5.py` (pure stdlib `fractions.Fraction`, `decimal.Decimal` at `prec=60` with outward interval bounds, zero `float`, zero bare `assert`s, zero code copied from `mgpai22/math`) that independently checks:
1. **Exact Algebraic Structure of the Cyclic Chord-Distance Kernel ($k = 5, 7, 9, 11$):**
   - Exact algebraic verification (in $\mathbb{Q}(\sqrt{5})$ for $k=5$ pentagons, and certified outward `Decimal(prec=60)` intervals for $k=5, 7, 9, 11$) of:
     - Apothem $1/2$, side length $\tan(\pi/k)$, polygon area $A_k = \frac{k}{4}\tan(\pi/k)$, odd-chord bound $\cos(\pi/(2k))$, and leading asymptotic coefficient $\alpha_k$ in Kurz §II.9!
     - Full eigenvalue spectrum of the cyclic $k \times k$ directional energy kernel (confirming the constant mode vs strictly negative off-constant eigenvalues, and computing the EXACT spectral gap between the constant mode and the next largest mode, checking its exact relation to $\eta_k = \frac{1}{2}\tan(\frac{\pi}{k})$ and exact minimal polynomial for $k=5$!).
2. **Exact Verification & Stress-Test of Section 5 (Direction-Balance & Branching Stability):**
   - Extract EVERY claim / inequality in Section 5 of `paper/main.tex` (near-maximal branching bound, direction-balance quadratic penalty, run-length balance defect).
   - Independently test each claim on exact $k=5$ (pentagons in $\mathbb{Q}(\sqrt{5})$ / certified `Decimal(prec=60)`) and $k=7$ (heptagons) across $n = 5..30$, including **adversarial perturbations**:
     - Imbalanced directional run lengths (deviations from balanced $(n-2)/k$ runs),
     - Branched midpoint trees (degree $\ge 3$ vertices, stars, combs),
     - Matched-null / mutant configurations.
   - Check honestly (`Law 4`): do ALL Section 5 claims hold strictly with zero counterexamples, OR is any constant/exponent in Section 5 loose, tight, or buggy? Give exact witnesses and exact certified slacks!
3. **Verification Gates & Receipt:**
   - Write `ODD_POLYGON_S5_CERT.json`.
   - Run 3x `-I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) confirming identical SHA-256 of `ODD_POLYGON_S5_CERT.json`.
   - Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_odd_polygon_s5` -> MUST report `PASS`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_odd_polygon_s5_receipt.txt` with exact key=value lines:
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
