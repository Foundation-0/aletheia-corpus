You are formalizing a zero-Mathlib, zero-axiom Pure-`Init` Lean `4.36.0` study inside:
`[REDACTED_SECRET:unix_home_path]/Projects/wt-spectral-inertia-sc-w3/studies/hollow-involution-mixed-discriminant/lean/`

Strict Engineering & Verification Rules:
- Environment: `CUDA_VISIBLE_DEVICES=""` and local RAM `< 200 MiB`.
- Serialize EVERY `lake build`, `lake env lean`, and `leanchecker --fresh` command using `flock /tmp/lean_build.lock ...`.
- Toolchain: `leanprover/lean4:v4.36.0` (installed locally).
- Pure `Init` ONLY: start `HollowMixedDisc/Basic.lean` with `prelude` + minimal `Init` imports (e.g. `import Init.Data.Int.Basic`, `import Init.NotationExtra`, and standard `Init` integer/nat lemmas if needed — ZERO Mathlib, ZERO external packages).
- STRICTLY ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `Classical` anywhere in `.lean` files.
- EVERY public `theorem` in `HollowMixedDisc.Basic` MUST depend on ZERO axioms (`[]` — printing `does not depend on any axioms` under `#print axioms`).
- Zero compiler warnings (`lake build` clean, `0` warnings).
- Use `studies/krawczyk-sylvester-morse-braid/lean/` (in the same worktree `[REDACTED_SECRET:unix_home_path]/Projects/wt-spectral-inertia-sc-w3/studies/krawczyk-sylvester-morse-braid/lean/`) as a reference for Pure-`Init` style, `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain`.

Files to create in `[REDACTED_SECRET:unix_home_path]/Projects/wt-spectral-inertia-sc-w3/studies/hollow-involution-mixed-discriminant/lean/`:
1. `lean-toolchain`: `leanprover/lean4:v4.36.0`
2. `lakefile.toml`:
   ```toml
   name = "hollow_mixed_disc"
   version = "0.1.0"
   defaultTargets = ["HollowMixedDisc"]

   [[lean_lib]]
   name = "HollowMixedDisc"
   roots = ["HollowMixedDisc.Basic"]
   ```
3. `lake-manifest.json`: empty packages manifest matching `studies/krawczyk-sylvester-morse-braid/lean/lake-manifest.json`.
4. `HollowMixedDisc/Basic.lean`: Complete, well-structured, clean Pure-`Init` formalization covering ALL sections below.
5. `VerifyAxioms.lean`: Imports `HollowMixedDisc.Basic` and runs `#print axioms <thm>` for EVERY single public theorem in `HollowMixedDisc.Basic` (so running `flock /tmp/lean_build.lock lake env lean VerifyAxioms.lean` confirms `WITH_AX=0` and counts all axiom-free theorems).

Required Mathematical Content in `HollowMixedDisc/Basic.lean` (namespace `HollowMixedDisc`):

### Section 1: Constructive Algebraic Foundations
- `CommRing α` structure (constructive commutative ring with `zero`, `one`, `add`, `neg`, `mul`, ring axioms, derived `sub`, `two`, `sq`, etc.) instantiated concretely by `Int` (`intRing`), plus exact algebraic integer rings with decidable equality (`deriving DecidableEq`):
  - `ZSqrt3`: `a + b√3` (`mul (a,b) (c,d) = (a*c + 3*b*d, a*d + b*c)`), proven a `CommRing` (or exact ring ops + verified identities).
  - `ZSqrt5`: `a + b√5` (`mul (a,b) (c,d) = (a*c + 5*b*d, a*d + b*c)`).
  - `ZAlpha`: `ℤ[α]/(α⁴ - 5α² + 5)` representing `α = 2 sin(π/5)` (`c0 + c1 α + c2 α² + c3 α³`, with exact reduction `α⁴ = 5α² - 5`), containing `√5 = 5 - 2α²`, `2c = 2 cos(2π/5) = 2 - α²`, and `2r_* = 3α - α³`. Prove exact identities in `ZAlpha`: `(5 - 2α²)² = 5`, `α⁴ - 5α² + 5 = 0`, `(2c)² + (2r_*)² = 4`.
- Non-commutative `BlockRing R` (abstract ring with `zero`, `one`, `add`, `neg`, `mul`, `tr` transpose anti-homomorphism) for general `r × r` block matrices of arbitrary dimension `r`.
- Concrete matrix types `Mat2 α` and `Mat3 α` over any `CommRing α` with `add`, `sub`, `neg`, `smul`, `mul`, `transpose`, `identity`, `diag`, `trace`, `det2` / `det3`, `commutator A B = A*B - B*A`, `frobSq` (`tr (A^T A)`). Prove `det2_mul`, `det2_transpose`, `det3_mul`, `det3_transpose` (universally over any `CommRing α` — structure `det3_mul` cleanly so elaboration is fast and under 2s!).

### Section 2: Family A — Hollow-Involution Complementarity & GTZ Submatrix Conditioning
1. **General Block Involution Theory (arbitrary `r`, via `BlockRing R`):**
   - Given `U_S, U_Sc : R` representing the `r × r` blocks of `U ∈ ℝ^{2r × r}` satisfying the orthonormal-column tight-frame condition `U_S^T U_S + U_Sc^T U_Sc = 1`:
     Define `M_SS = 2 U_S U_S^T - 1`, `M_SSc = 2 U_S U_Sc^T`, `M_ScS = 2 U_Sc U_S^T`, `M_ScSc = 2 U_Sc U_Sc^T - 1`.
   - Prove:
     - **Symmetry:** `M_SS^T = M_SS`, `M_ScSc^T = M_ScSc`, `M_SSc^T = M_ScS`.
     - **Involution (`M^2 = I_{2r}`):** All 4 block equations:
       - `M_SS * M_SS + M_SSc * M_ScS = 1`
       - `M_ScSc * M_ScSc + M_ScS * M_SSc = 1`
       - `M_SS * M_SSc + M_SSc * M_ScSc = 0` (hence `M_SS * M_SSc = -(M_SSc * M_ScSc)`)
       - `M_ScS * M_SS + M_ScSc * M_ScS = 0` (hence `M_ScS * M_SS = -(M_ScSc * M_ScS)`)
     - **Universal Power Intertwining (for all `k : Nat`):** `pow M_SS k * M_SSc = sign(k) * (M_SSc * pow M_ScSc k)` (proved by induction on `k` — directly establishing eigenvector spectral reflection `A (B v) = -λ (B v)`!).
     - **Hollowness identity:** for any `Mat2` / `Mat3` block `U_S` whose row squared norms satisfy `2 * rowNormSq i = 1`, prove every diagonal entry of `2 * U_S * U_S^T - I` equals `0` and its trace equals `0`.
2. **Exact Complementary-Block Characteristic Polynomial Reflection (for `r = 2` and `r = 3`, over ANY `CommRing α`, WITHOUT assuming `M_SSc` invertible!):**
   - Prove `charpoly_mul_comm` for `Mat2` and `Mat3`: `det (t*I - X*Y) = det (t*I - Y*X)`.
   - Deduce **universally** for all `U_S, U_Sc : Mat2 α` (and `Mat3 α`) satisfying `U_S^T * U_S + U_Sc^T * U_Sc = I`:
     - `charpoly2 M_ScSc t = charpoly2 M_SS (-t)` (since `(-1)^2 = 1`)
     - `charpoly3 M_ScSc t = -(charpoly3 M_SS (-t))` (since `(-1)^3 = -1`)
   - Prove the exact **Gram-to-Involution Eigenvalue Shift** for `Mat2` and `Mat3`:
     `det (2*mu*I - 2*(U_S * U_S^T)) = det ((2*mu - 1)*I - M_SS)` (algebraically encoding `σ_min^2(U_S) = (1 + λ_min(M_SS)) / 2`).
   - Prove for EVERY hollow symmetric `3 × 3` matrix `H3(x,y,z)`:
     `charpoly3 (H3 x y z) t = t^3 - (x^2 + y^2 + z^2)*t - 2*x*y*z`,
     and deduce that complementary triples `S, S^c` of any `6 × 3` frame satisfy identical `W(S^c) = W(S)` and opposite determinant `det3 M_ScSc = -(det3 M_SS)`!
   - Prove the exact `4 × 4` paired hollow block determinant identity (over ANY `CommRing α`):
     `det4 [[0,m,x,y],[m,0,z,w],[x,z,0,n],[y,w,n,0]] = m^2*n^2 + (x*w - y*z)^2 - 2*m*n*(x*w + y*z)`.
3. **Concrete Exact Algebraic Witnesses for Family A (kernel-checked `rfl` / zero-axiom):**
   - **Witness A1 — `6 × 3` Icosahedral ETF (`V_ico` over `ZSqrt5` and conference matrix `C_ico ∈ {-1,0,1}^{6×6}`):**
     - `V_ico` rows: `(0, 2, 1+√5), (0, 2, -(1+√5)), (2, 1+√5, 0), (2, -(1+√5), 0), (1+√5, 0, 2), (-(1+√5), 0, 2)`.
     - Prove `V_ico^T * V_ico = 4*(5 + √5)*I_3`, every row squared norm equals `2*(5 + √5)`, and `2 * V_ico * V_ico^T - 4*(5+√5)*I_6 = 4*(1+√5) * C_ico` (with `C_ico` symmetric, hollow, and `C_ico^2 = 5 * I_6`!).
     - Across ALL `20` triples `S ⊂ Fin 6` (`|S| = 3`): certify `W(C_ico[S]) = 3`, `10` triples have `xyz = +1` (exact factorization `t^3 - 3*t - 2 = (t - 2)*(t + 1)^2`), and `10` complementary triples have `xyz = -1` (exact factorization `t^3 - 3*t + 2 = (t + 2)*(t - 1)^2`), proving exact `σ_min^2(U_S) = (1 - 1/√5)/2 = (5 - √5)/10`!
   - **Witness A2 — Sharp `6 × 3` Pentagram Floor & Attainment Factorization (`ZAlpha` + exact integer bracket):**
     - Certify exact attainment polynomial factorization `mu^3 - 3*mu - (3*α - α^3) = (mu + α)*(mu^2 - α*mu + α^2 - 3)` in `ZAlpha` (and over any `CommRing`), plus exact integer proof that `4*sin^2(π/5) > 1` (so remaining roots are strictly `> -sin(π/5)`).
     - Exact integer bracket theorems proving:
       - `20610737/100000000 < (1 - sin(π/5))/2 < 20610738/100000000` (via `(5 - 8*a_hi^2)^2 < 5 < (5 - 8*a_lo^2)^2` with `a_lo = 58778524/100000000`, `a_hi = 58778526/100000000`)
       - `1/6 < 9/50 < (1 - sin(π/5))/2 < (5 - √5)/10` (with `(5 - √5)/10` bracketed in `(2763932/10000000, 2763933/10000000)`)
       - Relative lift over `1/6`: `6 * μ_lo - 1 > 236644/1000000` (`> +23.66%`!).
   - **Witness A3 — Exact Rational `FWHT` `8 × 4` Frame & Pythagorean `4 × 2` Frame:**
     - `V_fwht8 ∈ {-1, 1}^{8 × 4}` (columns `{0, 1, 2, 4}` of Walsh–Hadamard `H_8`): prove `V_fwht8^T * V_fwht8 = 8 * I_4`, every row has squared norm `4`, scaled hollow involution `K_8 = (1/2) V_fwht8 V_fwht8^T - 2 I_8 ∈ {-1, 0, 1}^{8 × 8}` satisfies `K_8^T = K_8`, `diag(K_8) = 0`, `K_8^2 = 4 I_8`!
     - Prove contiguous block `S_blk = {0,1,2,3}` has exact eigenvector `v = (1, -1, -1, 1)` with `K_8[S_blk] * v = -2 * v` (so `σ_min^2(U_{S_blk}) = 0`, singular!), while hollow-involution optimal even-parity subset `S_even = {0,3,5,6}` and complement `S_odd = {1,2,4,7}` satisfy `K_8[S_even] = 0` and `K_8[S_odd] = 0` (so `2 U_S U_S^T = I_4`, attaining `σ_min^2 = 1/2`, `4x` above the `1/8` floor!).
     - Pythagorean `4 × 2` hollow involution `K_4 = [[0,3,4,0],[3,0,0,-4],[4,0,0,3],[0,-4,3,0]]` (`5 * M_{4,2}`): prove symmetric, hollow, `K_4^2 = 25 * I_4`, complementary `2 × 2` spectra on `{0,1}` vs `{2,3}`, and `K_4[{0,3}] = 0` (`σ_min^2 = 1/2`).

### Section 3: Family B — Non-Commuting Mixed-Discriminant vs Bethe/Diagonal Capacity Gap
1. **Universal `2 × 2` Mixed Discriminant (`mixedDisc2`) over ANY `CommRing α`:**
   - `mixedDisc2 A B = a11*b22 + a22*b11 - a12*b21 - a21*b12`
   - Polarization / inclusion-exclusion: `mixedDisc2 A B = det2 (A + B) - det2 A - det2 B`
   - Symmetry & diagonal: `mixedDisc2 A B = mixedDisc2 B A`, `mixedDisc2 A A = 2 * det2 A`
   - Exact `GL_2` congruence covariance: `mixedDisc2 (T * A * T^T) (T * B * T^T) = (det2 T)^2 * mixedDisc2 A B`
   - Commutative / diagonal permanent reduction: `mixedDisc2 (diag2 a1 a2) (diag2 b1 b2) = a1*b2 + a2*b1`
   - `Caelis` elementary symmetric polynomial bridge: `mixedDisc2 I2 S = tr2 S`, `mixedDisc2 S S = 2 * det2 S`
   - Exact diagonal-pinching gap: for symmetric `2 × 2` `A, B`, `mixedDisc2 A B - mixedDisc2 (pinch2 A) (pinch2 B) = -2 * a12 * b12` (and when `b12 = -a12`, equals `+2 * a12^2`).
   - Exact rotation-misalignment formula: for `A = diag2 l1 l2` and `B = R(c,s) * diag2 m1 m2 * R(c,s)^T` with `c^2 + s^2 = 1`:
     `mixedDisc2 A B = (l1*m2 + l2*m1) + (l1 - l2)*(m1 - m2)*s^2`.
   - Exact `2 × 2` doubly-stochastic stability identity: for symmetric `A, B` with `A + B = s*I_2` and `tr2 A = s`:
     `2 * mixedDisc2 A B = s^2 + (2*frobSq A - s^2)` (at `s = 1`, `D_2(A, I-A) = (1 + V)/2`).
2. **Universal `3 × 3` Mixed Discriminant (`mixedDisc3`) over ANY `CommRing α`:**
   - Define `mixedDisc3 A B C` via exact inclusion-exclusion `det3(A+B+C) - det3(A+B) - det3(A+C) - det3(B+C) + det3 A + det3 B + det3 C`, AND prove it equals the explicit `6`-term multilinear expansion (or verify all key identities directly!).
   - Exact `S_3` symmetry (`mixedDisc3 A B C = mixedDisc3 B A C` and `mixedDisc3 A B C = mixedDisc3 A C B`).
   - Exact `GL_3` congruence covariance: `mixedDisc3 (T * A * T^T) (T * B * T^T) (T * C * T^T) = (det3 T)^2 * mixedDisc3 A B C` (prove structurally from `det3_mul` + `det3_transpose` + matrix distributivity!).
   - Exact commutative / diagonal reduction to `3 × 3` permanent:
     `mixedDisc3 (diag3 a1 a2 a3) (diag3 b1 b2 b3) (diag3 c1 c2 c3) = a1*b2*c3 + a1*b3*c2 + a2*b1*c3 + a2*b3*c1 + a3*b1*c2 + a3*b2*c1`.
   - Exact `Caelis` `e_1, e_2, e_3` polarization bridge:
     - `mixedDisc3 I3 I3 S = 2 * tr3 S`
     - `mixedDisc3 I3 S S = 2 * e2_3 S` (sum of `2 × 2` principal minors)
     - `mixedDisc3 S S S = 6 * det3 S`
   - Exact `3 × 3` Variance Identity (over ANY `CommRing α`!):
     For any symmetric `3 × 3` matrices `A1, A2, A3` with `tr3 A_i = s`:
     Define `var3 A = 2 * e2_3 A` (prove `2 * e2_3 A = (tr3 A)^2 - frobSq3 A = s^2 - frobSq3 A`!) and `V_s = frobSq3 A1 + frobSq3 A2 + frobSq3 A3 - s^2`.
     Prove universally: `V_s + var3 A1 + var3 A2 + var3 A3 = 2 * s^2`!
3. **Concrete Exact Non-Commuting Witnesses for Family B:**
   - **Witness B1 — Exact `#1707` `n = 2` Non-Commuting Blowup Family & `ε = 1/256` Witness (in `ZSqrt3` + `Int`/`Nat`):**
     - `P4 = [[4, 0], [0, 0]]`, `R4 = [[3, √3], [√3, 1]]` in `Mat2 ZSqrt3`: prove symmetric, `P4^2 = 4*P4`, `R4^2 = 4*R4`, `tr2 P4 = tr2 R4 = 4`, `det2 P4 = det2 R4 = 0`, `tr2 (R4 - P4) = 0`, `(R4 - P4)^2 = 4 * I_2` (eigenvalues `±1/2`).
     - Parametric `A1(d), A2(d)` in `Mat2 ZSqrt3` (cleared denominator `4*d` for `ε = 1/d`):
       `A1(d) = [[4*d, 0], [0, 4]]`, `A2(d) = [[3*d + 1, (d - 1)*√3], [(d - 1)*√3, d + 3]]`.
       Prove universally for ALL `d : Int`:
       - symmetric, `det2 (A1 d) = 16*d`, `det2 (A2 d) = 16*d` (i.e. `det = 1/d = ε`),
       - `commutator (A1 d) (A2 d) = [[0, 4*(d-1)^2*√3], [-4*(d-1)^2*√3, 0]]` (nonzero for all `d > 1`!),
       - `mixedDisc2 (A1 d) (A2 d) = 4*(d^2 + 6*d + 1)` (i.e. `D_2 = (1 + 6ε + ε^2)/4`!).
     - **Parametric Unbounded Blowup Theorem (for ALL `k : Nat`, `k ≥ 1`, setting `d = 4*k^2` so `2 exp M = 1/k`):**
       - `mixedDisc2` numerator at `d = 4*k^2`: `D_2 = (16*k^4 + 24*k^2 + 1) / (64*k^4)`.
       - Prove universally for all `k ≥ 4`: `16*k^4 + 24*k^2 + 1 > 64*k^3` (i.e. `D_2 > 1/k = 2 exp M`, strict positive gap!).
       - Prove universally for all `k ≥ 1`: `4*(16*k^4 + 24*k^2 + 1) > k * 64*k^3` (i.e. `D_2 / (2 exp M) > k/4`, unbounded blowup as `k → ∞`!).
     - **Headline `ε = 1/256` (`k = 8`) Witness:**
       - `D_2 = 67073 / 262144`, `2 exp M = 1/8 = 32768 / 262144`, strict positive gap `34305 / 262144 > 0`, ratio `67073 / 32768 > 2`!
   - **Witness B2 — Exact `#1702` `n = 3` Non-Commuting Householder `(1,1,1)` Rational PSD Triple (cleared denominator `18`):**
     - `B1 = [[10,-2,-2],[-2,4,4],[-2,4,4]]`, `B2 = [[4,-2,4],[-2,10,-2],[4,-2,4]]`, `B3 = [[4,4,-2],[4,4,-2],[-2,-2,10]]` in `Mat3 Int`:
     - Prove: all 3 symmetric, all `tr3 = 18`, `B1 + B2 + B3 = 18 * I_3`, PSD via exact leading principal minors `≥ 0` (`10 > 0, 36 > 0, det = 0`, etc.), ALL 3 pairs strictly non-commuting (`B1*B2 ≠ B2*B1`, `B1*B3 ≠ B3*B1`, `B2*B3 ≠ B3*B2`).
     - Prove exact Frobenius deviation `V = 2/3` (`V_18 = 216`, `216 / 324 = 2/3`), variance sum `4/3`, `V + sum Var = 2`.
     - Prove exact mixed discriminant `mixedDisc3 B1 B2 B3 = 1944` (`1944 / 18^3 = 1/3`), diagonal pinched `mixedDisc3 (pinch B1) (pinch B2) (pinch B3) = 1608` (`67/243`), strict hierarchy `2/9 = 54/243 < 67/243 < 81/243 = 1/3`!
     - Prove exact `#1702` stability inequality `D_3 * (1 - V/50) = 74/225 > 2/9` (`74*9 = 666 > 450 = 2*225`).
     - Prove exact `GL_3(ℤ)` congruence scaling on `T = [[1,1,0],[0,2,1],[0,0,1]]` (`det3 T = 2`): `mixedDisc3 (T*B1*T^T) (T*B2*T^T) (T*B3*T^T) = 4 * 1944 = 7776`!

Verification Checklist you MUST execute and verify before finishing (every Lean cmd wrapped in `flock /tmp/lean_build.lock`):
1. `cd [REDACTED_SECRET:unix_home_path]/Projects/wt-spectral-inertia-sc-w3/studies/hollow-involution-mixed-discriminant/lean`
2. `CUDA_VISIBLE_DEVICES="" flock /tmp/lean_build.lock lake build` — MUST exit 0 with ZERO warnings.
3. `CUDA_VISIBLE_DEVICES="" flock /tmp/lean_build.lock lake env lean VerifyAxioms.lean` — MUST exit 0, ZERO warnings, EVERY public theorem prints `does not depend on any axioms` (`WITH_AX=0`).
4. `CUDA_VISIBLE_DEVICES="" flock /tmp/lean_build.lock lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh HollowMixedDisc.Basic` — MUST exit 0!
5. Confirm ZERO `sorry`, `admit`, `axiom`, `native_decide`, `Classical` in all `.lean` files.

Return a concise summary with exact theorem count, build time, `WITH_AX=0`, and `leanchecker --fresh` exit status.
