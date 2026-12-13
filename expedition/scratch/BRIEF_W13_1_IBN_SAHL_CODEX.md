# Implementation Specification: Ibn Sahl's Exact Anaclastic Optics Operator (`studies/ibn-sahl-anaclastic-optics`)

You are implementing a self-contained, four-language verified study in the current git repository (`/tmp/work_w13_bayt`, already checked out on branch `feat/ibn-sahl-anaclastic-optics`).

## 0. Strict Ground Rules & Hygiene
- **DO NOT touch any existing files outside** `studies/ibn-sahl-anaclastic-optics/` and `.github/workflows/verify-ibn-sahl-anaclastic-optics.yml`. Root `verify_all_standalone.py` hashes 63 pinned root/existing files and must remain 100% untouched.
- **Environment:** ALWAYS set `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1` when running Python, C, or Lean commands.
- **Lean build serialization:** ALWAYS serialize `lake build` and `leanchecker` via `flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}"` (never use any project- or brand-named lockfile inside committed scripts).
- **Strict Public Hygiene (ZERO TOLERANCE):**
  - ZERO internal tracking IDs (no `LPI-*`, `EXP-*`, `SOP-*`, `Track S*`, `CS-*`, `SUBQ-*`, `LZ-*`, `K-*`, `AUDIT-*`).
  - ZERO hardcoded `[REDACTED_SECRET:unix_home_path]` or `[REDACTED_SECRET:macos_users_path]` user paths anywhere in committed files.
  - ZERO AI/model/CLI names anywhere in committed files.
  - ZERO secrets, ZERO binary build artifacts, ZERO `.lake/` or `__pycache__/` left inside the repository tree.
- **Honest Novelty Accounting:**
  - `N0` (Historical Prior Art): Abū Saʿd al-ʿAlāʾ ibn Sahl (Baghdad, c. 984 CE), *Kitāb al-Ḥarrāqāt* (*On Burning Instruments*), critical Arabic edition and commentary by Roshdi Rashed (1996, *Geometry and Dioptrics in the 10th Century: Ibn Sahl, al-Qūhī and Ibn al-Haytham*, Internet Archive `elshandawily478`, archival catalogue path `04_optics_mechanics_chemistry/ibn_sahl_wa_al_quhi_4th_century_h/al_handasa_wa_al_dioptrique/02_critical_arabic_edition/roshdi_rashed_dioptrique_edition/schema_metadata.json`, record id `ibn_sahl_dioptrique_refraction_rashed`).
  - `N1` (Unified Exact Certification & Modern Computational Primitive): Pure-`Init` zero-axiom (`[]`) Lean 4.36.0 formalization of all seven exact algebraic pillars (including the universal 3D global TIR-immunity conservation law and the exact osculating-sphere spherical-aberration impossibility factorization), paired with a zero-float exact-$\mathbb{Z}/\mathbb{Q}$ Python oracle/verifier, strict C11 fixed-point/exact integer ray-tracing kernel + aberration/TIR/throughput benchmark, and 100%-killed mutation-test suite.

---

## 1. Pure-`Init` Lean 4.36.0 Proof Package (`studies/ibn-sahl-anaclastic-optics/lean/`)

Create:
- `lean-toolchain`: exact line `leanprover/lean4:v4.36.0`
- `lakefile.toml`: standalone Lake config (`packages = []`, `defaultTargets = ["IbnSahlAnaclastic", "VerifyAxioms"]`, `[[lean_lib]]` for `IbnSahlAnaclastic` and `VerifyAxioms`)
- `lake-manifest.json`: `"packages": []` matching `studies/horology-operators-v1/lean/lake-manifest.json`
- `IbnSahlAnaclastic.lean`:
  - **ZERO explicit `import` statements** (pure `Init` only — zero Mathlib, zero Std).
  - **ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `unsafe`, ZERO `implemented_by`, ZERO tautologies (`X = X`)**.
  - **100% literal `[]` (`does not depend on any axioms`: 0 `Classical.choice`, 0 `propext`, 0 `Quot.sound`, 0 `sorryAx`, 0 `Lean.ofReduceBool`)** on EVERY single public theorem!
  - Hint: Inspect `studies/horology-operators-v1/lean/HorologyOperators.lean` or `studies/c1_c2_hurwitz_tusi/lean/F0BaytC1Unify/IntRingNorm.lean` (already in this repo!) to see how a clean self-contained axiom-free `Int` commutative ring + order + reflective polynomial normalizer achieves literal `[]` cleanly in Lean 4.36.0 without `omega` or `propext`. Keep the normalizer core compact and cleanly factored; ALL core lemmas and ALL domain theorems must appear in `VerifyAxioms.lean` with literal `does not depend on any axioms`!
- `VerifyAxioms.lean`:
  - `import IbnSahlAnaclastic` only, followed by `#print axioms IbnSahlAnaclastic.<name>` for EVERY single public theorem in `IbnSahlAnaclastic.lean`.

### Required Domain Theorems (`>= 32` genuine, non-trivial domain theorems across 7 pillars; every formula verified below):

Let refractive ratio be rational $n = p/q > 1$ represented by integers $p, q : \text{Int}$ with $0 < q < p$ (and $b^2 := p^2 - q^2 > 0$).

1. **Pillar 1 — Ibn Sahl's Own-Terms Right-Triangle Refraction Ratio (c. 984 CE) & Cleared Snell Equivalence:**
   - Define right-triangle refraction state: two right triangles sharing common opposite leg $h > 0$, adjacent legs $a_1, a_2$, hypotenuses $H_1, H_2 > 0$ with $H_1^2 = a_1^2 + h^2$, $H_2^2 = a_2^2 + h^2$.
   - Prove:
     - `ibn_sahl_right_triangle_snell_iff`: $p \cdot H_1 = q \cdot H_2 \iff p \cdot (h \cdot H_1) = q \cdot (h \cdot H_2)$ (for $h > 0$) and implies $p^2 H_1^2 = q^2 H_2^2$.
     - `ibn_sahl_crystal_bending_strict`: for $p > q > 0$, $H_1 > 0$, $H_2 > 0$, and $p H_1 = q H_2$, we have $H_2 > H_1$ and $a_2^2 > a_1^2$ (strict refraction toward/away from normal).
     - `ibn_sahl_hypotenuse_difference_identity`: $q^2 (a_2^2 - a_1^2) = (p^2 - q^2)(a_1^2 + h^2)$ (exact positive excess).

2. **Pillar 2 — Plano-Convex Hyperbolic Anaclastic Lens (2D & 3D Hyperboloid of Two Sheets, Glass $n=p/q \to$ Air $1$):**
   - Surface condition `onHyperboloid p q u y z : Prop := (p * p - q * q) * (u * u) - q * q * (y * y + z * z) = q * q * (p * p - q * q)`.
   - Incident direction $\vec{d}_1 = (1, 0, 0)$, outward integer normal $\vec{N} = ((p^2 - q^2) u,\; q^2 y,\; q^2 z)$, focal ray vector from $(-u, y, z)$ to focus $F = (+p, 0, 0)$: $\vec{v}_2 = (u + p,\; -y,\; -z)$.
   - Prove universally over all `p q u y z X0 : Int`:
     - `hyperboloid_focal_dist_sq_exact`: under `onHyperboloid p q u y z`,
       $$q^2 \bigl((u + p)^2 + y^2 + z^2\bigr) = (p u + q^2)^2.$$
     - `hyperboloid_focal_dist_pos`: for $0 < q < p$ and $q \le u$, $0 < p u + q^2$.
     - `hyperboloid_opl_constant`: cleared optical path length $p (X_0 - u) + (p u + q^2) = p X_0 + q^2$ (strictly independent of $(u, y, z)$, exact zero wavefront error).
     - `hyperboloid_coplanarity_cross_x`: x-component of $\vec{v}_2 \times \vec{N}$ vanishes identically (`(-y) * (q*q*z) - (-z) * (q*q*y) = 0`), proving ray-normal coplanarity.
     - `hyperboloid_vector_snell_3d_y` & `hyperboloid_vector_snell_3d_z` (and combined 3D vector theorem):
       $$q^2 (\vec{v}_2 \times \vec{N}) = p (p u + q^2) (\vec{d}_1 \times \vec{N})$$
       for ALL 3 components $(x, y, z)$!
     - `hyperboloid_incident_dot_pos`: for $0 < q < p$ and $q \le u$, $\vec{d}_1 \cdot \vec{N} = (p^2 - q^2) u > 0$.
     - `hyperboloid_transmitted_dot_exact` & `hyperboloid_transmitted_dot_pos`: under `onHyperboloid p q u y z`,
       $$\vec{v}_2 \cdot \vec{N} = (p^2 - q^2)(p u + q^2) > 0$$
       (strictly forward transmission into air at every point on the hyperboloid!).

3. **Pillar 3 — Exact Global TIR-Immunity Conservation Law & Asymptotic Critical-Cone Sharpness:**
   - Define `tirMarginHyp p q u y z := q * q * normSq3 (hypNormal p q u y z) - p * p * normSq3 (cross3 (1,0,0) (hypNormal p q u y z))`.
   - Prove universally:
     - `hyperboloid_tir_margin_constant`: under `onHyperboloid p q u y z`,
       $$\Delta_{\text{TIR}}^{\text{hyp}}(u, y, z) = q^4 (p^2 - q^2)^2.$$
     - `hyperboloid_tir_immune_strict`: for $0 < q < p$ and `onHyperboloid p q u y z`, $\Delta_{\text{TIR}}^{\text{hyp}}(u, y, z) > 0$ (100% TIR-free across all finite apertures!).
     - `asymptote_cone_tir_exact_zero`: on the asymptotic cone $(p^2 - q^2) u^2 = q^2 (y^2 + z^2)$, $\Delta_{\text{TIR}}^{\text{hyp}}(u, y, z) = 0$ (proving the hyperboloid asymptote IS the exact critical TIR cone $\sin\theta_1 = q/p = 1/n$!).

4. **Pillar 4 — Dual Prolate-Ellipsoidal Anaclastic Lens (Air $1 \to$ Glass $n=p/q$) & Biconvex Point-to-Point Stigmatic Conjugate Lens:**
   - Ellipsoid condition (front face $x = -u$, $0 < u \le p$, internal focus $F = (+q, 0, 0)$):
     `onEllipsoid p q u y z : Prop := (p * p - q * q) * (u * u) + p * p * (y * y + z * z) = p * p * (p * p - q * q)`.
   - Inward normal $\vec{N}_{\text{ell}} = ((p^2 - q^2) u,\; -p^2 y,\; -p^2 z)$, focal ray $\vec{v}_{2,\text{ell}} = (q + u,\; -y,\; -z)$.
   - Prove universally:
     - `ellipsoid_focal_dist_sq_exact`: $p^2((q + u)^2 + y^2 + z^2) = (p^2 + q u)^2$ (and $p^2 + q u > 0$ for $0 < q < p, 0 \le u$).
     - `ellipsoid_opl_constant`: cleared OPL $q (X_0 - u) + (p^2 + q u) = q X_0 + p^2$ (independent of $(u, y, z)$!).
     - `ellipsoid_vector_snell_3d`: exact cleared 3D Snell law $p^2 (\vec{v}_{2,\text{ell}} \times \vec{N}_{\text{ell}}) = q (p^2 + q u) (\vec{d}_1 \times \vec{N}_{\text{ell}})$ across all 3 components!
     - `ellipsoid_transmitted_dot_exact` & `ellipsoid_transmitted_dot_pos`: $\vec{v}_{2,\text{ell}} \cdot \vec{N}_{\text{ell}} = (p^2 - q^2)(p^2 + q u) > 0$.
   - Biconvex Ibn Sahl conjugate lens (two scaled hyperboloids of scales $s_1, s_2 > 0$ separated by flat centre plane inside glass of total half-thicknesses $D_1, D_2$, mapping point source $F_1$ to exact point image $F_2$ via collimated intermediate beam at arbitrary height $(y, z)$):
     - `biconvex_scaled_focal_dist_sq`: scaled hyperboloid $(p^2-q^2) u^2 - q^2(y^2+z^2) = s^2 q^2 (p^2-q^2)$ satisfies $q^2((u + s p)^2 + y^2 + z^2) = (p u + s q^2)^2$.
     - `biconvex_total_opl_constant`: total cleared OPL $(p u_1 + s_1 q^2) + p(D_1 - u_1) + p(D_2 - u_2) + (p u_2 + s_2 q^2) = p(D_1 + D_2) + q^2(s_1 + s_2)$ (exact point-to-point stigmatism for ALL heights $(y, z)$!).
     - `biconvex_conjugate_snell_both_faces`: exact cleared vector Snell holds simultaneously on entry and exit surfaces!

5. **Pillar 5 — Exact Osculating Spherical Lens Comparison, Spherical Aberration Impossibility & TIR Cutoff Wall:**
   - Osculating sphere at vertex $(-q, 0)$ with radius $R_{\text{par}} = (p^2 - q^2)/q$ and centre $(-p^2/q, 0)$, cleared equation (writing $u = -x$):
     `onOscSphere p q u y : Prop := (p * p - q * u) * (p * p - q * u) + q * q * (y * y) = (p * p - q * q) * (p * p - q * q)`.
   - Spherical normal $\vec{N}_{\text{sph}} = (p^2 - q u,\; q y)$, incident $\vec{d}_1 = (1, 0)$, focal ray to paraxial focus $(+p, 0)$: $\vec{v}_2 = (p + u,\; -y)$.
   - Prove universally:
     - `sphere_paraxial_focal_length_match`: vertex $(-q, 0)$ lies on BOTH hyperbola and osculating sphere, and cleared Gauss formula $(p - q)(p + q) = p^2 - q^2$ matches paraxial focal length $f = p + q$.
     - `sphere_hyperbola_residual_exact`: under `onOscSphere p q u y`,
       $$(p^2 - q^2) u^2 - q^2 y^2 - q^2(p^2 - q^2) = p^2 (u - q)^2$$
       (strictly positive whenever $u \neq q$!).
     - `sphere_focal_dist_shortage_exact`: under `onOscSphere p q u y`,
       $$q^2 \bigl((u + p)^2 + y^2\bigr) = (p u + q^2)^2 - p^2 (u - q)^2 = q (p + q)(2 p u - p q + q^2),$$
       and strictly $< (p u + q^2)^2$ whenever $u > q$ (exact OPL wavefront error!).
     - `sphere_aberration_impossibility_exact` & `sphere_aberration_strict_pos`: under `onOscSphere p q u y`,
       $$q^2 \Bigl(p^2 \bigl((u + p)^2 + y^2\bigr) (q y)^2 - q^2 \bigl((p + u)(q y) + y(p^2 - q u)\bigr)^2\Bigr) = 2 p^3 q^3 y^2 (p + q)(u - q),$$
       which is **STRICTLY POSITIVE** for ALL $0 < q < p$, $y \neq 0$, $u > q$! (Universal impossibility theorem: NO off-axis ray on a spherical lens ever focuses to the paraxial focus; it ALWAYS refracts strictly too steeply = undercorrected positive spherical aberration!)
     - `sphere_tir_discriminant_exact`: under `onOscSphere p q u y`,
       $$\Delta_{\text{TIR}}^{\text{sph}} := q^2 \|\vec{N}_{\text{sph}}\|^2 - p^2 (q y)^2 = q^2 \bigl((p^2 - q^2)^2 - p^2 y^2\bigr).$$
     - `sphere_tir_boundary_zero`: at $p y = p^2 - q^2$, $\Delta_{\text{TIR}}^{\text{sph}} = 0$.
     - `sphere_tir_failure_strict_neg`: whenever $p |y| > p^2 - q^2$ (with $0 < q < p$), $\Delta_{\text{TIR}}^{\text{sph}} < 0$ (hard TIR wall trapping outer rays inside glass!).

6. **Pillar 6 — Sharpness, Wrong-Eccentricity & Index-Boundary Obstructions:**
   - `wrong_eccentricity_snell_obstruction`: on a perturbed hyperbola $B u^2 - q^2 y^2 = q^2 B$ with normal $(B u, q^2 y)$, the cleared Snell discrepancy is $(B - (p^2 - q^2)) \cdot q^2 y \cdots$ — prove that if $B \neq p^2 - q^2$ and $y \neq 0, u > 0$, exact focus-directed Snell fails (`v2 x N` vs `p(pu+q^2) y` or focal distance square defect `(B - (p^2 - q^2))(u^2 - q^2) != 0`)!
   - `vacuum_index_degeneracy`: when $p = q$, $\Delta_{\text{TIR}}^{\text{hyp}} = 0$ and $\vec{v}_2 \cdot \vec{N} = 0$ (focusing collapses).
   - `index_inversion_no_hyperbola_branch`: when $0 < p < q$ ($n < 1$) and $u > q$, $(p^2 - q^2) u^2 - q^2 (y^2 + z^2) < q^2 (p^2 - q^2)$, so `onHyperboloid p q u y z` is **impossible** (proving the conic must transition to the ellipsoidal branch!).

7. **Pillar 7 — Exact Euclid Pythagorean Refractive-Index Generator & Zero-Sqrt Rational Hyperbolic Optical Bench:**
   - Euclid generator: $p = \alpha^2 + \beta^2$, $q = \alpha^2 - \beta^2$, $b = 2\alpha\beta$ ($\alpha > \beta > 0$).
   - Prove:
     - `euclid_index_pythagorean`: $p^2 - q^2 = b^2$ and $0 < q < p$ and $0 < b$.
     - `rational_hyperbola_param_exact`: for any $k, m : \text{Int}$ with $k > |m|$, setting $W = k^2 - m^2 > 0$, $U = q(k^2 + m^2)$, $Y = 2 b k m$ satisfies the homogenized Ibn Sahl hyperbola equation:
       $$b^2 U^2 - q^2 Y^2 = q^2 b^2 W^2.$$
     - `rational_refracted_ray_unit_norm`: setting $D_x = q(U + p W)$, $D_y = -q Y$, $R_{\text{num}} = p U + q^2 W > 0$ satisfies the exact Pythagorean unit-norm identity:
       $$D_x^2 + D_y^2 = R_{\text{num}}^2!$$
       (Every rational parameter $(k, m)$ on any Euclid refractive index yields an exact rational unit refracted vector $(D_x/R_{\text{num}}, D_y/R_{\text{num}}) \in \mathbb{Q}^2$ with ZERO square roots!)
     - `rational_hyperbola_cleared_snell`: exact cleared Snell identity on the homogenized rational point $(U, Y, W)$!

---

## 2. Exact Pure-$\mathbb{Z}/\mathbb{Q}$ Python Oracle, Verifier & Mutation Suite (`studies/ibn-sahl-anaclastic-optics/`)

All Python files MUST have:
- **ZERO bare `assert` statements** (use explicit `if ...: raise RuntimeError(...)` or `unittest.TestCase` methods so `-O` never strips checks!).
- **ZERO IEEE-754 `float`s** in `oracle.py` and `verify.py` (use ONLY `int`, `fractions.Fraction`, `math.isqrt`; no `float(...)`, no `math.sqrt`, no `/` returning float!).
- **3-mode isolated parity**: identical canonical outputs under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

Create:
1. `oracle.py`:
   - Zero-float exact-$\mathbb{Q}$ computation of ALL 7 pillars across realistic optical media:
     - Water `4/3`, Crown glass `3/2`, Pythagorean Flint `5/3` (`α=2, β=1`), Dense Pythagorean Flint `17/15` (`α=4, β=1`), Sapphire `7/4`, Diamond `12/5`, and a dense Euclid rational approximation to BK7 (`α=11, β=5` -> `p=146, q=96 -> 73/48 = 1.520833...`, or `α=9, β=4 -> 97/65 = 1.4923...`).
   - Exact rational **Ibn Sahl Hyperbola vs Osculating Sphere vs Paraboloid** comparison across 25 aperture ratios $y / R_{\text{par}} \in \{1/25, 2/25, \dots, 25/25\}$ (plus ultra-wide apertures $y / R_{\text{par}} \in \{3/2, 2, 3\}$ for Ibn Sahl where the sphere has no real intersection at all!):
     - Using exact `Fraction` + certified `math.isqrt` tight rational intervals `[lo, hi]` with width $< 10^{-30}$ where square roots occur on the sphere/paraboloid, and exact zero-error `Fraction` on Ibn Sahl's hyperbola!
     - Reports exact rational intervals for transverse focal-plane aberration $\delta y$, longitudinal focal shift $\delta f$, OPL wavefront error $\Delta\text{OPL}$, TIR transmission survival fraction (`25/25 = 100%` for Ibn Sahl vs exact sharp cutoff fraction for sphere at $1/n$!).
   - Exact biconvex conjugate lens & prolate-ellipsoidal dual verification across multiple scales/indices.
   - Exact rational Pythagorean optical-bench vector generator (exporting deterministic exact-integer test vectors for the C11 kernel!).
   - Primary-source archival metadata pin (declarative metadata dict for `ibn_sahl_dioptrique_refraction_rashed`, Roshdi Rashed 1996, *Kitāb al-Ḥarrāqāt* c. 984 CE, zero absolute paths).
   - CLI:
     - `oracle.py --emit-cert <path>` / stdout canonical sorted JSON (deterministic `certificate.json`).
     - `oracle.py --emit-c-inputs <dir>` writing exact integer/Q32.32 input files for the C11 kernel so Python and C11 cross-check bit-for-bit!
2. `certificate.json`: committed canonical deterministic JSON produced by `oracle.py`.
3. `verify.py`:
   - Fail-closed verifier enforcing:
     - Symlink-safe (`O_NOFOLLOW`) file reads; CRLF & hidden bidi Unicode rejection.
     - Closed-world AST audit: zero floats in `oracle.py` and `verify.py`; zero bare `assert`s across all `.py` files in the study.
     - Static Lean 4.36.0 lexer audit (zero `import` in `IbnSahlAnaclastic.lean`, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`, zero `X = X` tautologies, 100% of public theorems in `IbnSahlAnaclastic.lean` covered by `#print axioms` in `VerifyAxioms.lean`).
     - Live Lean 4.36.0 verification in an isolated `tempfile.TemporaryDirectory()` serialized with `flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}"`: runs `lake build`, `lake env leanchecker --fresh IbnSahlAnaclastic`, and `lake env lean VerifyAxioms.lean`, verifying exit code `0` AND confirming EVERY single public theorem prints `does not depend on any axioms` (literal `[]`).
     - Exact byte-identical recomputation of `certificate.json`.
     - Optional `--check-c-output <file>` / integrated C11 cross-check when run via `check.sh`.
     - Zero internal IDs / host paths / forbidden tokens check across study files.
4. `test_mutants.py`:
   - Assertion-free test & mutation-kill suite (`unittest` or explicit checks, zero bare `assert`s).
   - Must include:
     - Comprehensive positive, boundary, and negative-control tests (covering every pillar, TIR failure, spherical aberration sign, wrong eccentricity, $p=q$, $p<q$, malformed JSON, tampered certificate, Lean tamper injection tests for `sorry`, `axiom`, `native_decide`, unaudited theorem, broken proof).
     - **At least 65 distinct real semantic mutants** (`>= 65`, target `70–80`) applied in isolated temp copies / in-memory AST transforms across `oracle.py`, `verify.py`, and `IbnSahlAnaclastic.lean` (mutating algebraic signs, coefficients, exponents, TIR thresholds, Snell ratios, spherical radius, biconvex OPL, ellipsoid signs, Pythagorean generators, AST guards, Lean audit rules), asserting **100% kill rate (`killed == total`, `survived == 0`)** and printing an explicit summary line `MUTANTS_KILLED: N/N (100.0%)`!
     - Keep runtime fast (`<= 20–30s` per Python mode; run Lean-build tamper checks selectively and fast AST/Python semantic mutants thoroughly so 3 Python modes finish briskly!).

---

## 3. Strict C11 Exact-Integer & Q32.32 Fixed-Point Ray-Tracing Kernel (`studies/ibn-sahl-anaclastic-optics/c/`)

Create:
- `sahl_kernel.h`, `sahl_kernel.c`, and `bench_compare.c` (separate diagnostic file for the optional IEEE-754 `double` comparison & throughput benchmark so `sahl_kernel.c` itself has **ZERO floating-point types or operations**!).
- Must compile cleanly with ZERO warnings under BOTH:
  - `gcc -std=c11 -Wall -Wextra -Werror -pedantic -O3`
  - `gcc -std=c11 -Wall -Wextra -Werror -pedantic -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer`
- **Portable pure C11 only** (DO NOT use non-standard `__int128` without guarding — better yet, write a tiny clean portable `u128_t { uint64_t hi, lo; }` + `i128_t` / exact `isqrt64` & `isqrt128` helper in pure C11 so `-pedantic -Werror` passes cleanly on every C11 compiler!).
- `sahl_kernel.c` (ZERO floats!) implements:
  1. **Exact Integer Pythagorean Bench Verifier**: reads exact rational optical-bench test vectors emitted by `oracle.py`, checks homogenized hyperbola identity, exact focal distance square, exact cleared Snell residual `== 0`, exact TIR margin `== q^4(p^2 - q^2)^2 W^2`, and exact unit-norm refracted ray `D_x^2 + D_y^2 == R_num^2` in exact 128-bit integer arithmetic! Rejects any tampered vector with non-zero exit code!
  2. **Certified Q32.32 Fixed-Point Ray-Tracing Kernel (ZERO floats!)**:
     - Traces collimated rays through **Ibn Sahl Hyperbolic Lens**, **Osculating Spherical Lens**, and **Paraboloid** across all refractive indices and aperture sweeps using pure 64/128-bit integer arithmetic + exact `isqrt128`, outputting deterministic fixed-point focal miss $|\delta y|$ (in Q32.32 units), TIR survival counts, and OPL errors, cross-verified bit-for-bit against `oracle.py`!
  3. **Fail-closed negative controls**: rejects invalid $p \le q$, malformed input lines, out-of-range apertures, or tampered bench rows with documented non-zero exit codes (tested in `check.sh`!).
- `bench_compare.c`:
  - Benchmarks throughput (millions of certified fixed-point rays/sec for Ibn Sahl hyperbolic vs spherical lens — target e.g. `1,000,000` rays in `< 1s` at `-O3`, printing `THROUGHPUT_RAYS_PER_SEC` cleanly to stderr/stdout without polluting deterministic check files!).
  - Compares exact integer/Q32.32 TIR boundary sign detection against naive IEEE-754 `double` near the critical TIR boundary $p|y| \approx p^2 - q^2 \pm \epsilon$ on the spherical lens, exposing floating-point sign flip / precision loss near $\Delta_{\text{TIR}} \to 0$ where exact integer arithmetic stays sign-exact!

---

## 4. Unified `check.sh`, `SHA256SUMS`, `README.md`, and CI Workflow

1. `studies/ibn-sahl-anaclastic-optics/check.sh`:
   - POSIX `#!/bin/sh` with `set -eu`, `export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.
   - Serializes Lean compilation/verification with `flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}"`.
   - Runs ALL checks in a clean temp workspace (`trap 'rm -rf "$work"' EXIT`):
     1. `oracle.py` in all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), checking byte-identical parity with committed `certificate.json`.
     2. `verify.py --check` in all 3 isolated Python modes (including live Lean 4.36.0 `lake build`, `lake env leanchecker --fresh IbnSahlAnaclastic`, and `lake env lean VerifyAxioms.lean` confirming 100% literal `[]`).
     3. `test_mutants.py` in all 3 isolated Python modes (`>= 65` distinct real mutants, `100%` killed).
     4. Strict C11 `-O3` build AND ASan/UBSan `-O1 -g -fsanitize=address,undefined` build of `sahl_kernel` and `bench_compare`, verifying exact bit-identical cross-check against `oracle.py`, verifying fail-closed rejection on tampered inputs, and running the throughput benchmark (`bench_compare`).
     5. `sha256sum -c SHA256SUMS`.
     6. Confirms zero stray `.lake`, `__pycache__`, or compiled binaries inside `studies/ibn-sahl-anaclastic-optics/`.
2. `studies/ibn-sahl-anaclastic-optics/SHA256SUMS`:
   - Exact SHA-256 digests of all committed files in `studies/ibn-sahl-anaclastic-optics/` (excluding `SHA256SUMS` itself).
3. `studies/ibn-sahl-anaclastic-optics/README.md`:
   - Clear, concise, dense research prose (British spelling: `formalised`, `normalised`, `characterised`, `sanitiser`, `centre`, `modelling`; start directly with the mathematical proposition rather than a stock intro; no generic hype; explicit `N0` vs `N1` novelty separation; exact equations, real measured numbers from the run, reproduction command `sh studies/ibn-sahl-anaclastic-optics/check.sh`).
   - ZERO internal IDs, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/model/CLI names.
4. `.github/workflows/verify-ibn-sahl-anaclastic-optics.yml`:
   - Path-scoped to `studies/ibn-sahl-anaclastic-optics/**` and `.github/workflows/verify-ibn-sahl-anaclastic-optics.yml`.
   - Mirrors `.github/workflows/verify-horology-operators.yml` for pinned Lean `4.36.0` SHA-256 tarball (`2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`) + Python 3.12 + GCC + `sh studies/ibn-sahl-anaclastic-optics/check.sh`.

## 5. Verification Before Finishing
Before finishing your turn:
1. Run `sh studies/ibn-sahl-anaclastic-optics/check.sh` end-to-end and verify exit code `0`.
2. Run root `python3 -I -B verify_all_standalone.py` to confirm zero regressions on existing repo checks.
3. Verify `git status` shows ONLY clean committed/staged-ready files under `studies/ibn-sahl-anaclastic-optics/` and `.github/workflows/verify-ibn-sahl-anaclastic-optics.yml` (NO `.lake/`, NO `__pycache__/`, NO compiled binaries).
4. Do NOT `git push` or open a PR — leave the worktree clean (or committed cleanly on `feat/ibn-sahl-anaclastic-optics` without pushing) so the orchestrator can run independent audits and push!
5. Summarize exact counts: Lean domain + core theorem counts & `VerifyAxioms.lean` literal `[]` status, `leanchecker --fresh` exit status, mutant kill count `N/N`, C11 throughput (rays/sec), and key measured aberration/TIR numbers.
