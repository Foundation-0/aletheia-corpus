# `LPI-247`: Full Quadrilateral Moduli Hierarchy (Square -> Rhombus -> Kite -> Rectangle -> Parallelogram -> Cyclic/Bicentric -> Arbitrary `Q`), Multidimensional `d`-Parallelotope/Rhombohedron Lifts, Periodic Tessellation, `K_{1,d+1}` Ray-Slide Combos, `SOP-27` Why-Peeling & Law-5 Cross-Pollination

**Strictly Public Workspace Only:** Do NOT read `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]` or `[REDACTED_SECRET:private_org_ref]/`. Read only public repos (`incentre-lattices`, `continuum`, `math0`, `expedition/scratch/lpi245_incentre_fractal/`, `expedition/scratch/lpi206_ml_campaign/`).
**Hard Verification Gates:**
- Zero bare `assert`s; 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) producing byte-identical JSON output.
- Exact `int` / `fractions.Fraction` / `SymPy` oracles for all algebraic, trigonometric, Schur, conductance, Bloch, and Niven proofs; clearly tag any numerical/sampled metrics.
- ZERO em dashes (`—`) anywhere in markdown reports or receipts. `WEIGHTS=0`.

## Scientific Mission (5 Coupled Pillars)

### Pillar 1: Complete 2D Quadrilateral Moduli Taxonomy `(u, v, omega)` (Fractal `k = 0..8`)
Parametrize ANY convex quadrilateral `Q = (V_0, V_1, V_2, V_3)` up to similarity by its diagonal split ratios `u, v in (0, 1)` (where diagonals `V_0 V_2` and `V_1 V_3` intersect at `C` with `|V_0 C|/|V_0 V_2| = u`, `|V_1 C|/|V_1 V_3| = v`), diagonal length ratio `r = |V_1 V_3|/|V_0 V_2| > 0`, and crossing angle `omega in (0, pi)`!
Test EVERY distinct symmetry stratum head-to-head:
1. **Square** (`u=v=1/2, r=1, omega=pi/2`)
2. **Rhombus** (`u=v=1/2, r != 1, omega=pi/2`, edge ratio `a=1`, shear `phi != pi/2`)
3. **Kite / General Orthodiagonal Quad** (`omega = pi/2`, arbitrary `u, v, r`)
4. **Rectangle** (`u=v=1/2, r=1, omega != pi/2`, aspect `a != 1`, `cot omega = (a^2 - 1)/(2a)`)
5. **General Parallelogram `P(a, phi)`** (`u=v=1/2`, arbitrary `a > 0, phi in (0, pi)`, exact formula `cot omega = (a^2 - 1)/(2 a sin phi)` — verify!)
6. **Trapezoid** (one parallel pair, `u = v != 1/2`)
7. **Cyclic Quad** (`u(1-u) = r^2 v(1-v)`), **Tangential / Bicentric Quad**, and **Arbitrary Generic Convex Quad `Q`** (free `(u, v, r, omega)`!)

For EVERY stratum, compute and prove (exact `Fraction`/`SymPy`):
- **Exact Cotangent Stiffness & 4-Point Curvature Excess Law:**
  - Verify the exact perimeter cotangent weights `w(V_0 V_1) = w(V_2 V_3) = (1/2) cot omega` and `w(V_1 V_2) = w(V_3 V_0) = -(1/2) cot omega`!
  - Prove the **EXACT Universal Orthodiagonal Collapse Theorem:** `omega = pi/2` (Square, ALL Rhombuses, ALL Kites, ALL orthodiagonal quads!) iff ALL 4 outer perimeter cotangent weights vanish identically -> cotangent graph collapses to a pure **`K_{1,4}` star tree (`0` cycles, `0` non-tree curvature excess)**!
  - Derive the **EXACT closed-form 4-point cotangent excess / Schur resistance ratio `R_opp / R_adj`** as a function of `(u, v, r, omega)` for Parallelogram `P(a, phi)` AND arbitrary convex `Q`! Does the alternating `+(1/2) cot omega` / `-(1/2) cot omega` signed perimeter cycle (non-Delaunay negative weights inside a strictly PSD total stiffness matrix!) produce **unbounded excess as `phi -> 0` at fixed `a != 1`**, and how does it compare with our `continuum` **`SignedDefect` / `C_4` signed-cycle** operator?!
- **Fractal Angle Spectrum & Measure Dynamics (`k = 0..8`):**
  - Does EVERY non-degenerate stratum (`Rhombus`, `Parallelogram`, `Trapezoid`, `Cyclic`, `Generic Q`) converge to the exact same Sierpinski gasket angle attractor (`E_count[max] = 2/3`, `E_count[min] -> 1/15 = 12 deg`) AND suffer area starvation (`E_area[min] -> 0`) under pure incentre subdivision (`tau = 0`)?
  - Which strata (e.g., `Rhombus` with `phi = pi/3` or `2pi/7`, `Parallelogram`, `Cyclic`) maximize finite-depth `min angle`, minimize vertex holes, or preserve `pi`-rational angles?
  - Check **unit-bar conductance** (`1 + 2 (5/3)^k` and `R_opp / R_adj = (6 S_k + 4)/(5 S_k + 3)`) vs **metric-length conductance** (`w_e = 1/|e|`) vs **cotangent stiffness** across ALL strata!

### Pillar 2: Periodic Tessellation & Bloch-Fourier Spectral Analysis (`T^2` & `T^d`)
- Every simple quadrilateral `Q` tiles `R^2` periodically by `180 deg` half-turns around edge midpoints (fundamental domain = `2` tiles for general `Q`, `1` tile for any parallelogram/rhombus/rectangle/square!), and every `d`-parallelotope `A [0,1]^d` (`A in GL_d(R)`) tiles `R^d` periodically by `A Z^d`!
- Compute the **exact periodic Bloch-Fourier Laplacian / Schur-condensed symbol `L_eff(k_vec)`** on the torus `T^2` (for Square, Rhombus, Rectangle, Parallelogram `P(a, phi)`, and general `2`-tile half-turn quad `Q`) at fractal depths `k = 0, 1, 2, 3`:
  - Because Gen-`k` incentres are strictly interior to each cell, prove exact **cell-decoupled `O(N)` Bloch-Schur condensation** under periodic tessellation for ALL quadrilaterals and ALL `d`-parallelotopes!
  - Compare the **flat-cotangent Bloch dispersion** (anisotropic metric tensor `g^{-1} = (A^T A)^{-1}` invariant under fractal depth `k`!) vs **unit-bar Bloch dispersion** (isotropic topological growth `(5/3)^k` / `((d^2+d-1)/(d+1))^k`!) vs **metric-length Bloch dispersion**!

### Pillar 3: Multidimensional Extensions (`d = 2, 3, 4, 7, 8, 15, 63`)
Systematically lift Square -> Rhombus -> Rectangle -> Parallelogram -> General Polytope to `d` dimensions:
1. **`d`-Hypercube** (`A = I_d`)
2. **`d`-Orthotope / Hyper-rectangle** (`A = diag(a_1, ..., a_d)`)
3. **`d`-Rhombohedron** (all edge vectors equal length `||v_i|| = 1`, pairwise Gram angle `cos phi` — **EXPLICITLY CHECK `d = 3` Maraldi / trigonal rhombohedron `cos phi = 1/3` and `cos phi = 0, 1/2, -1/3`**, linking directly to `incentre-lattices/studies/maraldi-rhombic-dodecahedron-exact/`!)
4. **General Sheared `d`-Parallelotope** (`A in GL_d(R)` with arbitrary metric Gram matrix `G = A^T A`)
5. **General Non-Parallelotope Convex `d`-Polytopes / `d`-Simplices** (perturbed vertices breaking parallel opposite facets!)

Test and prove via exact oracles:
- **Does `d = 3` Rhombohedron BREAK the 2D Orthodiagonal Tree Collapse?** Prove explicitly why 2D rhombuses force `omega = 90 deg` (`K_{1,4}` tree collapse), whereas 3D rhombohedra have **non-orthogonal body diagonals** (even the cube has `cos = +-1/3`), computing the exact `d = 3` cotangent FEM stiffness (dihedral cotangent weights `w_{ij} = (1/6) |e_{kl}| cot(theta_{kl})`) across orthotopes, rhombohedra, and sheared parallelotopes!
- **Can ANY non-rigid `d = 3` tetrahedron / sheared orthoscheme / Hill tetrahedron / rhombohedron cell escape the Gen-1 Niven `pi`-rational dihedral obstruction?** Systematically scan and prove exact `T4` obstruction or counterexample!
- **All-`d` Exact `K_{1, d+1}` Star Gauge & 4-Regime Ray-Walk IFS under `GL_d(R)` Shear:** Prove that barycentric ray-walk thresholds (`lam <= 1/(d+1)` zero-hole cover, `lam = 1/2` integer `dim_H = log_2(d+1) = m` iff `d = 2^m - 1 = 3, 7, 15, 63`, `lam > 1/2` Cantor dust) are **100% affine (`GL_d(R)`) invariants**, whereas Euclidean inradius, covering radius, and min-dihedral transform by the **singular value condition number `kappa(A) = sigma_max(A)/sigma_min(A)`**!

### Pillar 4: Full Combos (`Quad/Parallelotope Moduli` x `K_{1, d+1}` Ray-Slide `tau` x `Fractal Depth` x `Tessellation`)
Run a clean systematic factorial sweep combining:
- Outer shape (`Square`, `Rhombus(phi=60 deg)`, `Rectangle(a=2)`, `Parallelogram(a=2, phi=60 deg)`, `Cyclic Heptagon {0,1,2,4}`, `Generic Convex Q`) AND `d = 3` (`Cube`, `Orthotope`, `Rhombohedron(60 deg)`, `Sheared Parallelotope`)
- Interior motion (`tau = 0` pure incentre, `tau = -0.90` & `-0.99` max-angle bisector shift, `tau` along shared diagonal spoke toward `C`, and `lambda`-IFS `1/(d+1)` vs `1/2`)
- Check whether **Combo (`Parallelogram / Generic Q` + `max-angle ray shift tau = -0.95`)** simultaneously:
  1. Keeps non-zero conformal curvature excess (`cot omega != 0` — NOT collapsed to a tree!),
  2. Cures area starvation (`E_area[min]` stays bounded well away from `0` at depth `k = 6`!),
  3. Cuts vertex-hole radius dramatically (`4x+` improvement!), AND
  4. Preserves cell-decoupled `O(N)` periodic Bloch-Schur elimination!

### Pillar 5: Mandatory Recursive `SOP-25 x SOP-27` Why-Peeling (`T1-T4` Sieve) & Law-5 Cross-Pollination
1. **Recursive Why-Peeling (`T1-T4` table + deep layers):** Peel EVERY surprise uncovered in Pillars 1-4 down to certified `T4` bedrock (or tag `FALSE_BEDROCK_SUSPECT`):
   - Why does `omega = pi/2` annihilate ALL 4 perimeter cotangent weights in 2D (`Square`, `Rhombus`, `Kite`)?
   - Why do opposite perimeter pairs carry **exact opposite signs `+- (1/2) cot omega`** in non-orthodiagonal quads while preserving PSD energy (`Delaunay` vs `non-Delaunay` interior crossing `C`)?
   - Why does `d = 3` rhombohedron break the 2D orthodiagonal collapse?
   - Why does `tau -> -t_max` along max-angle bisector cure area starvation across ALL quad shapes (is it because `t -> -t_max` approaches longest-edge bisection, known since Rosenberg-Stenger / Adler 1983 to produce finitely many similarity classes?! Check that exact prior-art `N0`/`N1` link!!)?
2. **Law-5 Bare-Operator Cross-Pollination (ZERO Smuggling!):**
   Strip labels to raw operators (`signed PSD frustration`, `conformal modulus anisotropy (A^T A)^{-1}`, `affine-invariant barycentric covering threshold 1/(d+1)`, `cell-decoupled diagonal-L_II Bloch-Schur solver`, `anti-starvation opposite-face bisection`) and evaluate exact transfer vs `FALSE_BEDROCK_SUSPECT` across:
   - `incentre-lattices` (Maraldi rhombic dodecahedron, radius-ratio, rigidity-nd, elastic theorem)
   - `continuum` (`SignedDefect`, `C_4` frustration, Krein/Schur, `Tripod` metric)
   - `Tidepool` (`LPI-239` / `S^63` / `SOP27_WHY_PEEL_LPI239_STAGE3B_V11_SURPRISE.md`) & `interp` / `quant` (honest verdict: genuine concrete testable operator vs `FALSE_BEDROCK_SUSPECT`!).

## Required Deliverables
1. Exact verification script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/verify_lpi247_quad_moduli_nd.py` (R4 3-mode parity `-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical JSON `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/lpi247_results.json`, `0` bare asserts).
2. Full report + embedded `SOP-27` Why-Peel: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/REPORT_LPI247_QUAD_MODULI_ND_COMBO.md` (ZERO em dashes `—`).
3. Dedicated Auto-SOP27 peel artifact (so the `SOP-27` hook is satisfied immediately): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/SOP27_WHY_PEEL_LPI247_QUAD_MODULI_ND.md` (concise `T1-T4` sieve table + certificates, ZERO em dashes `—`).
4. Compact receipt (`<= 10` lines): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/RECEIPT_LPI247_QUAD_MODULI_ND.md` with SHA-256 hashes and R4 parity status.
