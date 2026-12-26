# Frontier Open-Math Strike: Three Unsolved Problems from Moran–Cordella (arXiv:2612.22234) & Riesz Energy Geometry

You are an autonomous frontier mathematical researcher applying The Aletheia Method (Laws 1–5, exact-Z/Q verification, adversarial tomography, SOP-27 recursive Why-Peeling, and LPI-95 5-Lens Neighbor Excavation).

## Context & Ground Truth on Disk
Read these primary files first before deriving anything:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/SOP27_WHY_PEEL_RIESZ_SIMPLEX.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/openq3_q5_probe/OPENQ3_Q5_REPORT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/verify_sop27_riesz_unlocks.py`

Write ALL outputs to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike/`.
Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` — pure CPU exact arithmetic: `fractions.Fraction`, `sympy`, `mpmath`, `numpy`/`scipy` for exploration only, NEVER float-only proofs!).
DO NOT run `lake build` or spawn heavy memory workloads (keep RAM < 1 GiB).

## The Three Unsolved Open Targets (Attack ALL THREE with full mathematical rigor!)

### Target 1: Convex Quadrilateral Exact Planar Minimum Bound (`M_2(4)` for Convex 4-Gons)
- Background: Moran & Cordella (`2612.22234`) studied `M_D(N)` = maximum number of strict local minima of `U_alpha(x) = sum_{i=1}^N q_i ||x - p_i||^{-alpha}` (`q_i > 0, alpha > 0`) inside the convex hull of `p_1, ..., p_N in R^D`.
- We already proved:
  - Tuned square/rhombus (`N=4` convex, unequal positive charges) gives `2` strict minima for EVERY `alpha > 0`.
  - Non-convex `N=5` planar Coulomb (`alpha = 1`) admits `5` strict minima (`M_2(5) >= 5 > N - 1`, exact-Q Krawczyk certified).
  - Non-convex `N=4` (triangle + interior charge) admits `3` strict minima.
- **OPEN QUESTION 1:** Can a **strictly convex quadrilateral** in `R^2` with positive charges `q_1, q_2, q_3, q_4 > 0` and ANY `alpha > 0` (or log potential `alpha -> 0+`) EVER produce **`3` strict local minima**, OR is `M_2^{convex}(4) = 2` sharp?
- **Method:**
  1. First try aggressively to **FALSIFY** `M_2^{convex}(4) <= 2`! Run multi-start global optimization (Nelder-Mead / L-BFGS / differential evolution / exact rational grid sweeps over kites, darts-approaching-convex, near-collinear quads, asymmetric trapezoids, cyclic quads, and extreme `alpha in {0.01, 0.5, 1, 2, 4, 10, 50}`, plus extreme charge ratios `10^{-4}..10^4`) hunting for `3` distinct strict local minima (verified via positive-definite Hessian + exact-Q Krawczyk!).
  2. In parallel, try to **PROVE** `M_2^{convex}(4) <= 2` (or discover the exact topological/algebraic obstruction: e.g., Morse index sum + boundary outflow + Delaunay/Voronoi saddle decomposition + `2` diagonal chords / Poincaré-Hopf + maximum number of negative-eigenvalue saddles inside a convex quad!).
  3. Watch out for the degenerate convex-hull boundary limit (one vertex approaching an edge -> triangle + interior point = `3` minima!). If `3` minima survive an infinitesimal convex perturbation into a strictly convex 4-gon, you have just **DISPROVED** `M_2^{convex}(4) <= 2` with an exact-Q Krawczyk proof! Conversely, if the 3rd minimum ALWAYS exits the convex hull or annihilates in a fold bifurcation at the collinear boundary, derive the exact boundary-bifurcation law and exact algebraic proof!

### Target 2: Universal Zero-Physical-Cusp Conjecture for ALL Planar Triangles (`N=3`, Arbitrary Shape, ALL `alpha > 0`)
- Background: For the equilateral triangle, we proved via the exact cubic remainder `P d(3d-1)[3 + d(1-z)] / H > 0` that there are `0` physical cusps (and `3` ordinary charge-image cusps) for ALL `alpha > 0`. Meanwhile, for EVERY non-degenerate triangle as `alpha -> 0+`, our Contact-Normal Anti-Conformal Incenter Theorem proves an exact 3-cusped deltoid at the incenter (`d_p S_aniso(I) = 0, d_pbar S_aniso(I) = -Omega/r_in, det DS_I = -1/r_in^2`).
- **OPEN QUESTION 2:** For an **arbitrary non-equilateral triangle** (acute, right, or arbitrarily obtuse/needle!) with `q_1, q_2, q_3 > 0` and ANY `alpha > 0`:
  - Does the physical interior `Delta` ALWAYS have `0` physical cusps (so the incenter-centered 3-cusped deltoid never develops a 4th cusp or swallowtail, and the critical locus inside the triangle stays strictly smooth / 0-cusp for every `alpha > 0`)?
  - OR is there a sharp **geometric shape wall** (e.g. obtuse angle `> theta_crit(alpha)` or aspect ratio wall) where a swallowtail / butterfly / physical cusp enters the interior of `Delta`?!
- **Method:**
  1. Compute the exact symbolic discriminant / Hessian-determinant `det H(x)` and cusp condition (`det H = 0` AND `nabla(det H) . ker(H) = 0`, i.e., `u^T D^3 U(x)[u,u] = 0` for `H u = 0`) over arbitrary triangles parameterized by `(a, b, c)` or angles `(A, B, C)` and `alpha > 0`.
  2. Sweep acute, right, isosceles (needle & flat), and scalene obtuse triangles across `alpha in [0.01, 50]` to detect ANY interior cusp (zero of `det H = 0` and cubic directional derivative `D^3 U[u,u,u] = 0` simultaneously inside `Delta`, WITH positive charges `q_1, q_2, q_3 > 0` solving `nabla U(x) = 0`!).
  3. Remember: at any point `x in int(Delta)`, the positive charges `q_k > 0` fixing `nabla U(x) = 0` are UNIQUELY determined up to overall scale by the barycentric / contact-normal formula `q_k = kappa * mu_k * r_k^{alpha+2}`! Substitute `q_k = mu_k * r_k^{alpha+2}` symbolically into `H(x)` and `D^3 U(x)` — this collapses the entire 5-parameter problem `(x, q)` to a pure 2-variable function of `x in Delta`!
  4. Either prove an exact SOS / algebraic positivity theorem showing `0` interior cusps for all triangles & all `alpha > 0` (or exact domain of `(A,B,C,alpha)`), OR exhibit a concrete exact-Q rational triangle + exact-Q Krawczyk-certified physical cusp!

### Target 3: Exact General-`D` Regular Simplex Companion Law & Super-Harmonic Stability Wall (`D >= 3`, `N = D + 1`)
- Background: In our Why-Peel we discovered:
  - `D = 2, N = 3`: regular triangle -> `0` physical cusps, `1` central minimum for all `alpha > 0` (Wait: check `alpha` stability in `D=2` vs `D>=3`!).
  - `D = 3, N = 4`: regular tetrahedron -> central critical point is a strict minimum ONLY for `alpha < alpha_crit(3)`? Wait: check the exact harmonic/super-harmonic sign of `H(center)`! In `D >= 3`, `Delta r^{-alpha} = alpha(alpha + 2 - D) r^{-alpha-2}` — WAIT: in `D=3, alpha=1` (Coulomb), `Delta(1/r) = 0`, so Earnshaw's theorem says `tr(H) = 0`, hence `H(center) = 0` is degenerate/flat (`alpha_crit = D - 2`? Wait: check the exact formula!). And in `D = 4, N = 5, alpha = 1`, we found **`10` exact edge-midpoint companions** (`9 t^3 - 6 t^2 + 13 t - 3 = 0`, Morse index `-1`, flat origin index `+6`)!
- **OPEN QUESTION 3:** Derive and prove in closed exact form for ALL dimensions `D >= 2`, `N = D + 1` equal positive charges at the vertices of the regular `D`-simplex, and ALL `alpha > 0`:
  1. The exact stability / harmonic bifurcation threshold `alpha_0(D)` at the barycenter (`x = 0`), and the exact Hessian eigenvalue `lambda_center(D, alpha)`!
  2. For every `k`-face (`1 <= k <= D-1`, number of faces `binom(D+1, k+1)`), the exact 1D radial equilibrium equation along the ray from the barycenter `0` toward the `k`-face barycenter! Prove the exact closed-form polynomial equation in `t` (generalizing `9t^3 - 6t^2 + 13t - 3 = 0` at `D=4, k=1, alpha=1`!), exact count of interior companions on each `k`-face stratum as a function of `(D, alpha)`, exact Morse index of every companion, and exact Poincaré–Hopf / Euler-characteristic index sum check across ALL strata!
  3. Find whether there exists a dimension `D` and exponent `alpha` where the regular `D`-simplex admits **`binom(D+1, k+1)` strict local MINIMA** (not just saddles!) — if so, this gives an explicit polynomial-in-`D` (e.g. `O(D^2)` or exponential `2^D`!) exact lower bound on `M_D(D+1)` beating `N - 1 = D` by an arbitrarily huge margin!

## Verification, Self-Peel & Deliverable Discipline
1. Write a clean zero-shared-code exact-Z/Q verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike/verify_riesz_open_strike.py` with **0 bare `assert`s** (explicit `if not ...: raise AssertionError(...)`), exact `Fraction`/`SymPy` algebraic identities + Krawczyk interval checks where needed, deterministic SHA-256 JSON certificate `RIESZ_OPEN_STRIKE_CERT.json`.
2. Verify `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike` (`PASS`, `PYCACHE=0`).
3. Apply full **`SOP-27` Recursive Why-Peeling (L0->L5)** + **`LPI-95` 5-Lens Neighbor Excavation (`U-1..U-5`)** to every verified breakthrough, written to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike/REPORT_RIESZ_OPEN_STRIKE.md`.
4. Write a concise final receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike_receipt.txt` (`<= 25` lines) listing exact status of Targets 1, 2, 3, verbatim closed-form formulas, `VERIFY_3X_I`, `CERT_SHA256`, `AUDIT_CHECK`, and Law-4 novelty tags (`N0/N1/N2`).
