Task: Public pure mathematics and standalone pure-Init Lean 4 breakthrough strike on General Quadrilateral & d-Dimensional Simplex Recursive Subdivision Geometry (`Foundation-0/incentre-lattices` + `Foundation-0/continuum` target).
Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/incentre`.
Strict rules: Pure math & formal verification ONLY. Zero em/en dashes. Zero bare `assert`s. Zero `sorry`. Compile Lean strictly via single-file `~/.elan/bin/lean <file.lean>` (do NOT run `lake build`).

Mathematical Context (Directly From PI Geometric Portal):
Start with ANY convex quadrilateral `Q = (v_0, v_1, v_2, v_3)` in `R^2` (relaxing the rigid square to rectangle, parallelogram, rhombus, and arbitrary convex quadrilateral!).
Step 1: Bisect `Q` by its two diagonals into 4 triangles `T_1, T_2, T_3, T_4` meeting at the diagonal intersection `O`.
Step 2: In each triangle `T = (A, B, C)`, pick an interior center `P` and connect `P` to `A, B, C`, subdividing `T` into 3 sub-triangles (12 sub-triangles in `Q`), and allow `P` to slide along the 3 vertex rays `(1 - t) P_0 + t V` (convex barycentric deformation!).
Step 3: Iterate fractally (`k` generations -> `4 * 3^k` triangles in 2D) and generalize to the `d`-dimensional simplex (`(d+1)` sub-simplices per generation -> `(d+1)^k` simplices!).

Deliverables:
1. **Exact-`Fraction` Python Discovery & Spectral/Invariant Engine (`verify_incentre_subdivision.py`, `0` floats, `0` bare asserts, 3-mode R4 parity):**
   - Analyze BOTH the **barycentric/centroid subdivision** (exact affine-invariant over ALL quadrilaterals & ALL `d`-simplices!) AND the **true Euclidean incentre subdivision** (where `P = (a A + b B + c C)/(a + b + c)` breaks affine invariance!) AND **vertex-ray sliding** `P(lambda) = lambda_0 A + lambda_1 B + lambda_2 C` (`sum lambda_i = 1`, `lambda_i > 0`):
     (i) Prove exact **signed-area / volume spectrum**: after `k` steps with weights `(lambda_0, lambda_1, lambda_2)`, the `3^k` sub-triangle areas are EXACTLY the multinomial expansion `(lambda_0 + lambda_1 + lambda_2)^k * Area(T)`, giving exact Renyi/Shannon area-entropy `H_q(k) = k * H_q(lambda)` and exact `d`-dimensional simplex volume-power conservation `sum_{sigma} Vol(sigma)^alpha = (sum_{i=0}^d lambda_i^alpha)^k * Vol(Delta)^alpha`!
     (ii) Discover the exact **Quadrilateral Diagonal-Area Cross-Ratio Invariant** `Area(T_1) * Area(T_3) = Area(T_2) * Area(T_4)` (which holds for EVERY convex quadrilateral — square, rectangle, parallelogram, rhombus, general quad!) AND prove how it propagates multiplicatively across ALL `k` fractal generations of ANY ray-slid subdivision (`prod_{opp}` invariant & exact Markov/transfer operator eigenvalues in `Q`!)!
     (iii) Compute the exact **Euclidean incentre vs centroid contraction & angle-degeneration dichotomy** over exact `Q` / Pythagorean-triple triangles (`3-4-5`, `5-12-13`, `8-15-17`, and exact rational parallelograms/rhombi/quads) — pinpointing the EXACT sharp formula where Euclidean incentre sliding preserves or improves minimum-angle / aspect-ratio vs where barycentric sliding degenerates!
2. **Standalone Zero-Axiom Pure-Init Lean 4 (`IncentreQuadSimplex.lean`, ZERO imports, ZERO `sorry`, `#guard_msgs in #print axioms` targeting `[]`):**
   Formally prove at least 10 sharp exact algebraic/geometric theorems in pure-Init Lean 4 (over `Int` via exact cleared-denominator cross-products / determinants):
   - Exact 2D signed-area determinant `area2` invariance under translation & shear (showing why parallelograms/rhombi/rectangles share the exact same affine area algebra),
   - Exact **Quadrilateral Diagonal-Area Cross-Ratio Theorem** (`area2 O v0 v1 * area2 O v2 v3 = area2 O v1 v2 * area2 O v3 v0` for collinear diagonal intersection `O`),
   - Exact **Barycentric & Ray-Sliding Area Partition Identity** (`area2 P A B + area2 P B C + area2 P C A = area2 A B C` and exact weighted scaling `area2 P B C = w_A * area2 A B C`),
   - Exact **Fractal Generation Moment Conservation** (`sum` of `3^k` / `(d+1)^k` weighted sub-simplex `p`-th volume moments = `(sum w_i^p)^k * V_0^p`, proved inductively for all `k : Nat`!),
   - Exact **3D Simplex (Tetrahedron) Determinant Subdivision Identity** (`4` sub-tetrahedra summing identically to parent signed volume for ANY interior/slid point `P`!).
   Compile strictly with `~/.elan/bin/lean` exit code 0!
3. Write a concise <=35L report `REPORT_LPI272F_INCENTRE.md` with exact theorem names, formulas, SHA-256 hashes, 3-mode R4 parity results, and honest Law-4 novelty tags.
