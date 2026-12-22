You are executing `LPI-272H`, a verifier-locked frontier mathematics proof strike using `claude-opus-5-6` (`--effort max`) targeting exact `d`-dimensional Coulomb/Riesz point-charge equilibrium obstructions, regular simplex Hessian spectra, and 4-charge Morse-Hessian algebra in standalone pure-`Init` Lean 4 (ZERO Mathlib imports, ZERO `sorry`, targeting literally ZERO axioms `[]` verified by `#guard_msgs in #print axioms`).

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/point_charges`

## Mathematical Targets (Exact `Z`/`Q` Algebra & Pure-`Init` Lean 4 — Zero Floats!)

Extend the classical 3-charge collinear/planar Coulomb equilibrium theory to arbitrary dimension $d \ge 2$, general inverse-power Riesz exponent $s > 0$ (rational $s = p/q$, especially Coulomb $s = d - 2$ and logarithmic/3D Coulomb $s = 1$), and $N = 4$ tetrahedral / planar configurations:

1. **Exact Harmonic / Riesz Laplacian Trace Identity (General-$d$ Earnshaw Obstruction):**
   - For a single Riesz kernel $\Phi_s(r) = r^{-s}$ in $\mathbb{R}^d$ ($r^2 = \sum_{j=1}^d x_j^2 > 0$), prove the exact algebraic Hessian matrix formula:
     $$H_{ab}(x) = s r^{-(s+4)} \bigl((s+2) x_a x_b - r^2 \delta_{ab}\bigr)$$
     and its exact trace identity:
     $$\operatorname{tr} H(x) = s(s + 2 - d) r^{-(s+2)}.$$
   - Deduce the **exact algebraic Earnshaw dichotomy** for ANY finite configuration of positive charges $q_k > 0$ at distinct points $x^{(k)} \in \mathbb{R}^d$ evaluated at any test point $x \notin \{x^{(k)}\}$:
     - **Coulomb harmonic case ($s = d - 2$, $d \ge 3$):** $\operatorname{tr} H_{\text{total}}(x) = 0$ identically! Hence at any non-degenerate critical point, $H_{\text{total}}$ CANNOT be positive-definite AND CANNOT be negative-definite (strict saddle, Morse index $1 \le \iota \le d - 1$).
     - **Sub-harmonic / super-Coulomb case ($s > d - 2$, e.g. 3D inverse-square $s=2$ or $s \ge 2$ in $d=3$):** $\operatorname{tr} H_{\text{total}}(x) > 0$ strictly everywhere away from charges -> NO local maximum can exist!
     - **Super-harmonic / log-like case ($0 < s < d - 2$, e.g. 3D Coulomb $s = 1$ in $d = 4$):** $\operatorname{tr} H_{\text{total}}(x) < 0$ strictly everywhere -> NO local minimum can exist!
   - Formalize the cleared-denominator exact integer/rational polynomial version of the trace identity AND Earnshaw positive-definiteness obstruction (`no_strict_local_min_harmonic`) in pure-`Init` Lean 4 with ZERO axioms `[]`!

2. **Exact Regular $(d+1)$-Simplex & Regular Cross-Polytope ($2d$ charges) Central Equilibrium + Exact Hessian Spectrum for ALL $d \ge 2$:**
   - Consider $N = d + 1$ unit positive charges placed at the vertices $v_0, \dots, v_d \in \mathbb{R}^d$ of a regular $d$-simplex inscribed on the unit sphere $\|v_k\|^2 = 1$ with pairwise inner products $\langle v_i, v_j \rangle = -1/d$ ($i \neq j$), satisfying $\sum_{k=0}^d v_k = 0$ and $\sum_{k=0}^d v_k v_k^\top = \frac{d+1}{d} I_d$.
   - Prove algebraically for ALL $d \ge 2$ and ALL rational $s$:
     - The origin $x = 0$ is an exact force equilibrium: $\sum_{k=0}^d v_k = 0$.
     - The exact total Hessian at $x = 0$ is a pure scalar multiple of the identity:
       $$H_{\text{simplex}}(0) = \frac{s(d+1)(s + 2 - d)}{d} I_d$$
       with **exact uniform eigenvalue** $\lambda_{\text{simplex}}(d, s) = \frac{s(d+1)(s + 2 - d)}{d}$ of multiplicity $d$!
     - In particular, for **3D Coulomb ($d = 3, s = 1$)**, $H_{\text{simplex}}(0) = 0$ identically (a **degenerate monkey-saddle / cubic-order critical point** of the regular tetrahedron!), whereas for **Riesz $s = 2$ in $d = 3$**, $\lambda_{\text{simplex}}(3, 2) = 8/3 > 0$ (strictly stable local minimum — a **sharp phase flip right at the Coulomb exponent $s = d - 2$**!).
   - Similarly prove the **exact regular $d$-cross-polytope ($2d$ unit charges at $\pm e_1, \dots, \pm e_d$)** Hessian at $x = 0$:
     $$H_{\text{cross}}(0) = 2s(s + 2 - d) I_d$$
     and compute the **exact 3rd-order (cubic) & 4th-order (quartic) Taylor tensor** of the regular tetrahedron ($d=3, N=4, s=1$) at $x = 0$ in exact rational coordinates $v_0=(1,1,1), v_1=(1,-1,-1), v_2=(-1,1,-1), v_3=(-1,-1,1)$ (radius $\sqrt{3}$), proving the exact **cubic term** $C_{123} \neq 0$ (so the tetrahedron origin in 3D Coulomb is an **exact unstable monkey-saddle**, NOT a flat minimum, despite $H = 0$!!).

3. **Exact 4-Charge Square & Tetrahedron Off-Center Critical Points + Exact `Q` Morse-Index Classification:**
   - For the 4 unit charges at vertices of a regular tetrahedron $v_0=(1,1,1), v_1=(1,-1,-1), v_2=(-1,1,-1), v_3=(-1,-1,1)$ under 3D Coulomb ($s = 1$):
     - On each of the 4 face-normal rays $x = -t v_k$ ($t > 0$) passing through the face centers, derive the exact algebraic equilibrium equation for $t$ (check whether a second non-origin equilibrium exists on the face-normal ray and prove its exact rational bracket + sign-change / algebraic equation!).
   - For the **4-charge planar square** $(\pm 1, \pm 1)$ in $\mathbb{R}^3$ ($d=3, s=1$):
     - Prove exact equilibrium at $x = 0$ and compute the **exact rational Hessian eigenvalues** along in-plane ($x, y$) vs out-of-plane ($z$): $\lambda_x = \lambda_y = \frac{1}{2\sqrt{2}}$ (or cleared-scale $+1$) vs $\lambda_z = -\frac{1}{\sqrt{2}}$ (cleared-scale $-2$), verifying exact trace $\lambda_x + \lambda_y + \lambda_z = 0$ and **Morse index $= 1$**!
   - Also check the **Maxwell conjecture** count for `N=4` regular tetrahedron (1 origin + 4 face-ray saddles = `5 <= (4-1)^2 = 9`!) and `N=3` equilateral triangle (1 origin + 3 edge-bisector saddles = `4 = (3-1)^2`, exact saturation?! Verify carefully in exact Python over $\mathbb{Q}$!).

4. **Independent Verification Requirements (STRICT):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/point_charges/PointChargesND.lean`:
     - ZERO imports (pure `Init` only), ZERO `sorry`, ZERO `axiom`.
     - Compile cleanly with `~/.elan/bin/lean [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/point_charges/PointChargesND.lean` (exit 0, zero warnings).
     - Include `#guard_msgs in #print axioms <thm>` for EVERY headline theorem proving **`does not depend on any axioms`** (`[]` target!).
     - Prove in pure-`Init` Lean 4:
       (a) General-$d$ exact Riesz Hessian trace identity & Earnshaw dichotomy (`s = d-2` trace zero -> no strictly positive-definite / negative-definite Hessian; `s > d-2` trace positive; `0 < s < d-2` trace negative),
       (b) General-$d$ regular $(d+1)$-simplex equilibrium + exact scalar Hessian $H_{\text{simplex}}(0) = \frac{s(d+1)(s+2-d)}{d} I_d$ (cleared-denominator `Int` identity for ALL $d \ge 2$ and ALL $s$!) + sharp phase-flip theorem at $s = d - 2$,
       (c) General-$d$ regular $2d$-cross-polytope equilibrium + exact Hessian $2s(s+2-d) I_d$,
       (d) Exact 3D regular tetrahedron cubic Taylor tensor $T_{123} \neq 0$ (monkey-saddle instability despite $H(0) = 0$) & exact 3D planar square Hessian eigenvalues $(+1, +1, -2)$ (trace 0, Morse index 1).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/point_charges/verify_point_charges_nd.py`:
     - Exact `int` / `fractions.Fraction` ONLY (ZERO floats, ZERO bare `assert`).
     - Independently verifies ALL identities across $d \in \{2..8\}$, $s \in \{1..6\}$, exact rational Taylor jets through order 4 for regular tetrahedron & octahedron & planar square & equilateral triangle, plus exact Sturm/interval sign-change certificates locating the exact rational brackets of all off-center Maxwell saddles for the equilateral triangle (`3` saddles -> `4` total critical points!) and regular tetrahedron (`4` face-ray saddles -> `5` total critical points!).
     - Byte-identical stdout across ALL THREE R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, empty stderr).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/point_charges/REPORT_LPI272H_POINT_CHARGES.md`:
     - Clear, honest report with Law-4 tags, exact rational brackets, theorem/axiom summary, SHA-256 hashes, ZERO em dashes (`U+2014`), and ZERO en dashes (`U+2013`).
