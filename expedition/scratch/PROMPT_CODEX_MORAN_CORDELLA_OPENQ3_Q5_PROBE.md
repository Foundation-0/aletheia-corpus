You are an autonomous exact-mathematics and computational physics researcher working off the zero-skim full-paper dossier of Moran & Cordella's `arXiv:2612.22234` (*A sharp four-equilibrium bound for three positive Riesz charges and uniqueness of the minimum on a simplex*, whose companion Zenodo `25067638` directly cites `Foundation-0`).

# Read-Only Source Material
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/FULL_PAPER_DOSSIER.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/verify_formulas_and_bridges.py`

# Research Mission (Exact-Q / High-Precision Numerical Discovery — NO Lean builds here)
Attack three high-value open questions directly unlocked by `arXiv:2612.22234` & `Foundation-0/point-charges`:

1. **Open Question 3 (Non-Simplex `N = 4` Coplanar Positive Riesz Charges — Fiber-Projected Quotient `F_tilde(p)`):**
   - For `N = 4` coplanar positive Riesz charges in `R^2` (e.g., unit square, kite, trapezoid, perturbed square, near-degenerate quadrilateral) across `alpha in {1/2 (Coulomb), 1 (Log/2D), 2}`:
   - Recall the barycentric map `p_lambda = sum lambda_i x_i` has a 1-dimensional fiber `ker` (`N = 4 > dim Pi + 1 = 3`). Our dossier already verified exact negative-definite fiber deficit `d^2 F[v_ker, v_ker] = -32/3 < 0` on the `N=4` square!
   - Define the fiber-projected quotient `F_tilde(p) = inf_{lambda in Delta_3, p_lambda = p} F(lambda)` (and compare with `sup` / saddle branch!).
   - Numerically (via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES=""`) AND symbolically/exactly at high-symmetry configurations (square, kite, dart, rhombus, perturbed square):
     - Does `V_alpha` on `N=4` coplanar positive charges admit **2 distinct local minima**? (Search systematically over positive weights `q_1..q_4 > 0` and quadrilateral shapes, AND over `alpha in (0, 4]`!)
     - Where does the fiber-projection `F_tilde(p)` stay unimodal vs develop a bifurcation / non-smooth crease / double well? Certify any counterexample or tight obstruction!

2. **Open Question 5 (Exact 2D Caustic Curve `det S(lambda) = (2 alpha + 1) / (4 (alpha + 1)^2)` for `N = 3`):**
   - For `N = 3` positive Riesz charges at a triangle `x_1, x_2, x_3` and `alpha > 0` (`d = alpha + 1`):
   - Map the exact algebraic caustic `det S(lambda) = (2 alpha + 1) / (4 (alpha + 1)^2)` in barycentric `lambda`-space and its image in `p`-space (the physical equilibrium location!) across equilateral, isosceles, right, and obtuse triangles for `alpha in {1/2, 1, 2, 4}`!
   - Certify: (a) exact 3-cusp deltoid / astroid geometry and exact rational cusp coordinates for the equilateral triangle (`lambda` and `p` closed forms in `alpha`!), (b) exact threshold `alpha` / triangle-shape boundary where cusps hit or cross the incenter `S(I) = (1/2) I_2` (note `det((1/2)I_2) = 1/4 > (2 alpha + 1)/(4(alpha+1)^2)` strictly for ALL `alpha > 0` because `4(alpha+1)^2 - 4(2 alpha + 1) = 4 alpha^2 > 0`!! Prove this exact universal separation gap `1/4 - (2 alpha + 1)/(4(alpha+1)^2) = alpha^2 / (4 (alpha+1)^2)`!), and (c) verify how crossing the caustic maps onto Moran–Cordella's 4-case equilibrium classification (1, 2, 3, or 4 equilibria)!

3. **`N = 4` Non-Coplanar Coulomb (`alpha = 1/2`) Flat-Point Coexistence Constraint:**
   - Using Moran–Cordella's Theorem 1.1 (`at most 1 PSD critical point = at most 1 flat/degenerate point`) + Eq. (5.13) negative-cone inequality (`L''(0) + L''(1) > 0` along the line connecting any two equilibria):
   - Test on symmetric & perturbed `N = 4` tetrahedra with a forced flat point (`det Hess = 0, Hess >= 0`): what is the maximum number of coexisting nondegenerate equilibria found (`N_eq < 11`? Exact count vs the non-flat `N=4` record!), and verify exact Eq. (5.13) margin on every pair of coexisting equilibria!

# Deliverables (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/openq3_q5_probe/`)
1. `verify_openq3_q5_exact.py` — standalone pure-stdlib exact `int`/`Fraction` verifier (ZERO bare `assert`s, `3x -I` parity PASS, deterministic canonical SHA-256 cert `OPENQ3_Q5_CERT.json`) certifying all exact algebraic caustic, cusp, incenter gap `alpha^2 / (4(alpha+1)^2)`, and fiber-deficit identities!
2. `explore_openq3_q5_num.py` — reproducible seeded numerical search script (run via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`) for Open Q3 (`N=4` coplanar minima/bifurcations), Open Q5 caustic cusp counts, and `N=4` 3D flat-point coexistence counts.
3. `OPENQ3_Q5_REPORT.md` — concise, honest research report tagging every finding (`exact` vs `sampled`, `N0`/`N1`, falsifiers).
4. Compact `<=20L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/moran_cordella_openq3_q5_receipt.txt` with: `STATUS`, `OPENQ3_MINIMA_FINDING`, `OPENQ3_FIBER_FINDING`, `OPENQ5_INCENTER_GAP`, `OPENQ5_EQUILATERAL_CUSPS`, `N4_FLAT_MAX_EQ_FOUND`, `EXACT_PY_CHECKS`, `THREE_X_I_PARITY`, `CERT_SHA256`, `TOP_PURE_INIT_LEAN_TARGETS`, `VERDICT`.
