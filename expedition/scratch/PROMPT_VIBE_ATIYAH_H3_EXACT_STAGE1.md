Build a fast, self-contained, zero-shared-code exact-Z/Q Python verification suite in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atiyah_sutcliffe_h3/` targeting `Foundation-0/point-charges` (NO bare `assert`s — use explicit `if not cond: failures.append(...)`; deterministic `0` RNG; pure stdlib `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`; NO internal IDs or `[REDACTED_SECRET:unix_home_path]` paths inside generated scripts/certs).

Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atiyah_sutcliffe_h3/verify_atiyah_sutcliffe_h3.py` writing `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atiyah_sutcliffe_h3/ATIYAH_SUTCLIFFE_H3_CERT.json` and checking ALL THREE crisp algebraic pillars (avoid heavy open-ended numerical searches — use exact closed-form `Fraction` and exact quadratic extension `Q(sqrt(D))` arithmetic where needed!):

1. **Pillar 1 — Exact Euclidean `n = 3` Atiyah-Sutcliffe Determinant & Universal Schur Bounds (`1 <= D_Eucl <= 9/8`):**
   - For any triangle with rational side lengths `(a, b, c)` (`a+b >= c, a+c >= b, b+c >= a, a,b,c > 0`), verify the exact Eastwood-Norbury formula:
     `D_Eucl(a, b, c) = 1 + (a + b - c)*(a + c - b)*(b + c - a) / (8*a*b*c)`.
   - Verify by direct exact `3x3` spinor determinant computation (over exact `Fraction` / `Q(sqrt(D))` using vertex coordinates in `Q^2` for Pythagorean/Heronian triangles `(3,4,5)`, `(5,12,13)`, `(8,15,17)`, `(7,24,25)`, `(13,14,15)`, `(5,5,6)`, `(5,5,8)`, `(10,17,21)`, plus collinear `c = a + b` and equilateral `a = b = c = 1`):
     (a) Direct `3x3` spinor determinant matches `D_Eucl(a, b, c)` identically (`0` error!).
     (b) Universal bounds `1 <= D_Eucl(a, b, c) <= 9/8` (`D = 1` iff collinear, `D = 9/8` iff equilateral).
     (c) Exact **universal Schur identity** certifying `D_Eucl <= 9/8`:
         For all ordered `a >= b >= c > 0`:
         `a*b*c - (a + b - c)*(a + c - b)*(b + c - a) == (a - b)^2*(a + b - c) + c*(a - c)*(b - c) >= 0`
         (and symmetrically `== a*(a - b)*(a - c) + b*(b - c)*(b - a) + c*(c - a)*(c - b)`). Verify BOTH identities across all tested triples + a deterministic grid of 100 ordered positive integer triples!

2. **Pillar 2 — Exact Hyperbolic `H^3` Atiyah-Sutcliffe `n = 3` Exact Formula & Curvature Monotonicity (Poincare Ball / Lorentz Hyperboloid):**
   - Implement exact `Q(sqrt(D))` (`Quad(re, im, D)` with `Fraction` entries) AND Lorentz hyperboloid `X(p) = ((1 + ||p||^2)/(1 - ||p||^2), 2*p/(1 - ||p||^2))` for Poincare ball points `p in Q^3` (`||p||^2 < 1`).
   - Remember: for ANY pair of points `X_i, X_j` on the hyperboloid (`-<X_i, X_j>_L = c_ij = cosh d_ij > 1`, `s_ij = sqrt(c_ij^2 - 1) = sinh d_ij`), the geodesic ray `X_i -> X_j` hits `d H^3 = S^2` at the exact future null vector `N_ij = X_j - (c_ij - s_ij) * X_i` (verify `<N_ij, N_ij>_L == 0` identically!), with unit boundary direction `u_ij = N_{ij, 1..3} / N_{ij, 0} in S^2`!
   - Compute the exact normalized Atiyah-Sutcliffe `n = 3` determinant `D_{H^3}` (using exact Hopf spinors `s_{ij}` normalized by `<s_{ij}, s_{ji}> = 1` or exact antipodal spinor wedge products in the Poincare/ideal-boundary Atiyah-Sutcliffe construction `p_i(t) = prod_{j != i} (t - z_{ij})` where `z_{ij} in C cup {inf}` is the stereographic image of `u_{ij}` on `d H^3 = CP^1`, normalized by `prod_{i < j} (z_{ij} - z_{ji})`!):
     *(CHECK THIS NORMALIZATION! For `n` points with boundary endpoints `z_{ij} in CP^1`, the Atiyah-Sutcliffe normalized determinant is `D = det(P) / prod_{i < j} (z_{ij} - z_{ji})` where row `i` of `P` is the coefficients of `prod_{j != i} (t - z_{ij})` — wait: verify on collinear `n=2, 3` that `|D| == 1` identically, and on Euclidean equilateral `n=3` that `D == 9/8`! Notice that for general `H^3` pairs `z_{ij}` and `z_{ji}` are NOT antipodal on `S^2` — they are the two endpoints of the hyperbolic geodesic through `X_i, X_j`, and `D = det(p_i) / prod_{i < j} (z_{ij} - z_{ji})` is AUTOMATICALLY `PSL(2, C)` = `Isom^+(H^3)` invariant!!)*
   - Verify this `PSL(2, C)`-invariant exact determinant on:
     (a) **Hyperbolic collinear `n = 3`** (`p_1 = (0,0,-r), p_2 = (0,0,0), p_3 = (0,0,r)` for `r in {1/5, 1/3, 1/2, 2/3, 4/5}`): verify `D_{H^3} == 1` identically!
     (b) **Hyperbolic equilateral `n = 3` triangle** in the equatorial disk (`p_k = r * (cos(2*pi*k/3), sin(2*pi*k/3), 0)` for `r in {1/10, 1/5, 1/3, 1/2, 2/3, 4/5}`, computed in exact `Q(sqrt(3))` / `Fraction` — notice by `C_3` symmetry we can derive the EXACT RATIONAL CLOSED-FORM FORMULA `D_{H^3, eq}(c)` purely in `Fraction` as a function of `c = cosh(d) = 1 + 6*r^2 / (1 - r^2)^2` or directly in `r^2`!!):
         Verify `D_{H^3, eq}(r) > 9/8` for all `0 < r < 1`, strictly increasing in `r`, `lim_{r -> 0} D_{H^3, eq}(r) = 9/8`, and compute the exact ideal-triangle limit `lim_{r -> 1^-} D_{H^3, eq}(r)`!
     (c) **Hyperbolic right-isosceles `n = 3`** (`p_1 = (0,0,0), p_2 = (r,0,0), p_3 = (0,r,0)` for `r in {1/5, 1/3, 1/2, 2/3, 3/4}`): verify exact `PSL(2, C)` invariance (`D_{H^3}` unchanged under exact Mobius isometry!) and `|D_{H^3}| > D_Eucl(1, 1, sqrt(2))` (`> 1`).

3. **Pillar 3 — Exact Euclidean & Hyperbolic `n = 4` Regular Tetrahedron Atiyah-Sutcliffe Law & C1/C2/C3 Verification:**
   - Place the regular tetrahedron `p_k = r * v_k` (`v_k in {(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)}`, `0 < 3*r^2 < 1`, `r in {1/10, 1/5, 1/4, 1/3, 1/2}`) inside the Poincare ball `H^3`, and compare with the Euclidean limit `r -> 0`!
   - Compute the EXACT rational/algebraic `4x4` normalized determinant `D_{H^3, 4}(r)` (using the `PSL(2, C)`-invariant formula `det(p_i) / prod_{i<j}(z_{ij} - z_{ji})`!) for all 5 radii `r` AND the Euclidean regular tetrahedron (`r -> 0`)!
   - Verify exact rational formula for `D_Eucl(tetra)` (compare `|D_4|` vs `27/16` or exact value!) AND verify for ALL 5 hyperbolic radii `r`:
     * **Hyperbolic C1:** `|D_{H^3, 4}(r)| > 0`
     * **Hyperbolic C2:** `|D_{H^3, 4}(r)| >= 1`
     * **Hyperbolic C3:** `|D_{H^3, 4}(r)|^2 >= prod_{k=1}^4 |D_{H^3, 3}^{(k)}(r)|` (with exact rational/algebraic margin `|D_4|^2 / |D_3|^4` reported for every `r` AND as `r -> 0` and `r -> 1/sqrt(3)` ideal limit!).

Execution & Verification gates:
- Run `verify_atiyah_sutcliffe_h3.py` under all 3 isolated Python modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`), confirming `failures=0`, `all_checks_passed=true`, and identical `sha256sum` of `ATIYAH_SUTCLIFFE_H3_CERT.json` across all 3 runs; remove `__pycache__`.
- Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atiyah_sutcliffe_h3 --safety-scan` confirming `PASS`, `leak_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`.
- Write concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atiyah_sutcliffe_h3_receipt.txt` (checks, failures, exact 3x-I cert SHA-256, closed-form `D_{H^3, eq}(r)` & `D_{H^3, 4}(r)` values, ideal limits, C1/C2/C3 verdicts, `audit-check PASS`).
