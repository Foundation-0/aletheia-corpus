You are co-building the Pure-`Init` Lean 4.36.0 formalization for a self-contained add-only study in `/tmp/wt-continuum-caelis-sleep/studies/caelis-sleep-resolvent/lean/`.

## Files you own (edit ONLY these two files)
1. `/tmp/wt-continuum-caelis-sleep/studies/caelis-sleep-resolvent/lean/CaelisSleepResolvent.lean`
2. `/tmp/wt-continuum-caelis-sleep/studies/caelis-sleep-resolvent/lean/VerifyAxioms.lean`

Existing scaffold already present in `/tmp/wt-continuum-caelis-sleep/studies/caelis-sleep-resolvent/lean/`:
- `lean-toolchain` (`leanprover/lean4:v4.36.0`)
- `lakefile.toml` (package `caelis_sleep_resolvent`, libs `CaelisSleepResolvent` and `VerifyAxioms`)
- `lake-manifest.json` (zero packages)

Do NOT touch any files outside `studies/caelis-sleep-resolvent/lean/`, and do NOT leave `.lake/` or build artifacts inside `studies/caelis-sleep-resolvent/lean/` (build inside a temp directory such as `mktemp -d` by copying the 5 lean files there).

## Hard Verification Constraints
- Lean 4.36.0 Pure `Init` ONLY (zero Mathlib, zero external packages).
- ZERO axioms on EVERY public theorem: running `lake env lean VerifyAxioms.lean` MUST print `'<CaelisSleepResolvent.name>' does not depend on any axioms` for 100% of public theorems in `CaelisSleepResolvent.lean` (NO `propext`, NO `Classical.choice`, NO `Quot.sound`, NO `Lean.ofReduceBool`).
- Forbidden tokens in `.lean` files (checked by regex `\b(...)\b`): `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `macro`, `macro_rules`, `elab`.
- No host paths (`/home/`, `/Users/`), no CRLF, no internal project IDs or tool/model names in comments.
- Wrap EVERY `lake build`, `lake env lean`, and `lake env leanchecker --fresh` command in `flock /tmp/lean_build.lock ...`.
- Build + `VerifyAxioms.lean` + `lake env leanchecker --fresh CaelisSleepResolvent` MUST all exit 0 and complete comfortably fast (target total build + replay < 120s so GitHub Actions CI passes with huge margin).
- Avoid `set_option maxHeartbeats` above `1200000` (prefer default or `<= 800000` by factoring proofs cleanly and using a tiny verified pure-`Init` polynomial normalizer `PExpr` with `rfl` reflection, or clean constructive integer algebra — see `/tmp/wt-continuum-caelis-sleep/studies/caelis-continuum-inversion-v1/lean/CaelisContinuumInversion.lean` lines 1-200 for a proven zero-axiom `PExpr` normalizer pattern if helpful!).
- Target: **`>= 90` non-vacuous public theorems** (at least 90 distinct `theorem` declarations, excluding `private theorem` helpers) with 100% 1-to-1 coverage in `VerifyAxioms.lean`.

## Required Four Exact-Operator Families (Universal Theorems + Explicit Non-Vacuous Integer Witnesses)

### Family 1: `WT-NREM` ≡ `Caelis` Thomson–Schur Bare-Operator Unification & Variational Optimality
1. **Algebraic Ridge-Resolvent Equivalence (arbitrary dimension `d`, cleared integers):**
   - For symmetric PSD `S` (i.e. `H = S`), ridge `a = a_n / a_d > 0`, and `λ = 1/a = a_d / a_n > 0`, cleared identity `(a_d * H + a_n * I_d) * R = D * I_d` is algebraically identical to `(I_d + λ * S) * R' = D' * I_d` (scaling `a_n`: `a_n * (I_d + (a_d/a_n) S) = a_n I_d + a_d S`).
   - Cleared `WT-NREM` filter `W_WT_num = W * (g_d * D * I_d - (g_d - g_n) * R)` (for integer `λ`, `D * I_d = (I_d + λ S) * R`, rational `γ = g_n / g_d`):
     - Prove exact equivalence `W * (g_d * D * I_d - (g_d - g_n) * R) = W * (g_n * D * I_d + (g_d - g_n) * λ * S * R)`.
     - Prove `W_WT_num` satisfies the exact cleared `WT-NREM` normal equation: `W_WT_num * (I_d + λ S) = D * W * (g_n * I_d + g_d * λ S)`.
     - Prove general rational-ridge form with `a = a_n / a_d` (`a_n > 0, a_d > 0`): `(a_d H + a_n I_d) * R = D * I_d` implies `W_WT_num * (a_d H + a_n I_d) = D * W * (g_d * a_d * H + g_n * a_n * I_d)`.
2. **Exact Variational Optimality & Unique Global Minimum (arbitrary `m × d` matrices, symmetric PSD `S`, `λ > 0`):**
   - For cleared objective `L_lam(W') = λ * tr((W' - W) S (W' - W)^T) + ||W' - γ W||_F^2`, prove exact square completion:
     `L_lam(W_WT + Δ) - L_lam(W_WT) = tr(Δ (I_d + λ S) Δ^T) = ||Δ||_F^2 + λ * tr(Δ S Δ^T) ≥ ||Δ||_F^2`,
     and strictly `> 0` whenever `Δ ≠ 0`!
3. **Exact Eigenmode Transfer, Monotonicity & AM–GM Distortion Ceiling:**
   - Eigenmode filter `F_WT(μ; λ, γ) = 1 - (1 - γ)/(1 + λ μ)` (cleared):
     - Exact AM–GM distortion bound `4 * λ * μ * (g_d - g_n)^2 ≤ (g_d - g_n)^2 * (1 + λ * μ)^2`, with exact residual `(g_d - g_n)^2 * (1 - λ * μ)^2 ≥ 0`, attaining equality iff `g_d = g_n` or `λ * μ = 1`.
     - Strict monotonicity in `μ` and `λ` for `g_n < g_d`, `λ > 0`, `μ ≥ 0`.
     - Nullspace shrinkage (`μ = 0` gives `F_WT = γ`) and signal preservation bound (`μ > 0` gives `γ < F_WT < 1`).
4. **Dreaming-Hopfield Push-Through Identity (attributing prior art `arXiv:2612.07754` in comments):**
   - For arbitrary `U : Mat` (`N × d`), `S = U^T U` (`d × d`), `G = U U^T` (`N × N`), prove exact matrix push-through `(I_N + λ G) U = U (I_d + λ S)`, and cleared resolvent intertwining: if `(I_N + λ G) R_G = D_G I_N` and `(I_d + λ S) R_S = D_S I_d`, then `D_S * R_G * U = D_G * U * R_S`.
5. **Explicit Non-Vacuous Witnesses for Family 1:**
   - 2×2 anisotropic SPD `S = [[5,2],[2,2]]`, `λ = 2`, `γ = 1/3`, `W = [[3,-1],[2,4]]`, `Δ = [[1,-2],[0,1]]` (exact `D`, `R`, normal equation, strict positive excess).
   - 3×2 push-through witness `U = [[2,1],[-1,2],[1,-1]]`, `λ = 2`.
   - Sharp AM–GM witness `λ = 2, μ = 1/2` (equality) vs `μ = 2` (strict gap).

### Family 2: Exact `d = 3` and `d = 4` (`SU(2) ≅ S^3`) Faddeev–LeVerrier Generating Identity & Zero-Cholesky `WT-NREM`
1. **Exact `d = 4` Division-Free Faddeev–LeVerrier Algebra (for ALL `4 × 4` integer matrices `S` and ALL `λ : Int`):**
   - Define `e1_4(S) = tr_4(S)`, `e2_4(S) = ∑_{0≤i<j<4} (S i i * S j j - S i j * S j i)`, `e3_4(S) = ∑_{k=0}^3 det3_minor(S, k)`, `e4_4(S) = det4(S)`.
   - Define `B0_4 = I_4`, `B1_4(S) = e1_4(S) I_4 - S`, `B2_4(S) = e2_4(S) I_4 - S * B1_4(S)`, `B3_4(S) = e3_4(S) I_4 - S * B2_4(S)`.
   - Define `D4(λ, S) = det4(I_4 + λ S)` and `R4(λ, S) = I_4 + λ B1_4(S) + λ^2 B2_4(S) + λ^3 B3_4(S)`.
   - **Prove ALL universal `4 × 4` theorems (for arbitrary `S` and `λ`):**
     - Characteristic polynomial expansion: `D4(λ, S) = 1 + λ e1_4(S) + λ^2 e2_4(S) + λ^3 e3_4(S) + λ^4 e4_4(S)`.
     - Newton–Faddeev trace identities: `tr_4(S B0_4) = e1_4(S)`, `tr_4(S B1_4(S)) = 2 * e2_4(S)`, `tr_4(S B2_4(S)) = 3 * e3_4(S)`, `tr_4(S B3_4(S)) = 4 * e4_4(S)`.
     - `4 × 4` Cayley–Hamilton (left AND right): `S * B3_4(S) = e4_4(S) I_4` and `B3_4(S) * S = e4_4(S) I_4`.
     - **Master `d = 4` Thomson–Schur / Faddeev–LeVerrier Generating Identity (left AND right):**
       `(I_4 + λ S) * R4(λ, S) = D4(λ, S) * I_4` and `R4(λ, S) * (I_4 + λ S) = D4(λ, S) * I_4`.
     - Quadratic-form generating function: `u^T R4(λ, S) u = ||u||^2 + λ (u^T B1_4(S) u) + λ^2 (u^T B2_4(S) u) + λ^3 (u^T B3_4(S) u)`.
     - Symmetry preservation: `S^T = S → B1_4(S)^T = B1_4(S) ∧ B2_4(S)^T = B2_4(S) ∧ B3_4(S)^T = B3_4(S) ∧ R4(λ, S)^T = R4(λ, S)`.
     - Exact trace & effective-dimension polynomial identity:
       `tr_4(R4(λ, S)) = 4 + 3 λ e1_4(S) + 2 λ^2 e2_4(S) + λ^3 e3_4(S)`,
       and `4 * D4(λ, S) - tr_4(R4(λ, S)) = λ e1_4(S) + 2 λ^2 e2_4(S) + 3 λ^3 e3_4(S) + 4 λ^4 e4_4(S)`.
     - Exact `d = 4` zero-Cholesky `WT-NREM` polynomial normal equation:
       `W_FL4(W, S, λ, g_n, g_d) * (I_4 + λ S) = D4(λ, S) * W * (g_n I_4 + g_d λ S)`.
2. **Exact `d = 3` Faddeev–LeVerrier Generating Identity & Zero-Cholesky `WT-NREM`:**
   - Prove the parallel `d = 3` theorems (`D3(λ, S) = 1 + λ e1_3 + λ^2 e2_3 + λ^3 e3_3`, `(I_3 + λ S) R3 = D3 I_3`, `R3 (I_3 + λ S) = D3 I_3`, `3 D3 - tr_3(R3) = λ e1_3 + 2 λ^2 e2_3 + 3 λ^3 e3_3`, `d = 3` zero-Cholesky `WT-NREM` normal equation).
3. **Explicit Non-Vacuous Witnesses for Family 2:**
   - `d = 3` empirical SPD witness `S_3 = [[6,2,3],[2,11,3],[3,3,7]]`, `λ = 2`, `γ = 1/3`: `D3(2, S_3) > 0`, exact `e_p`, exact `WT-NREM` equality.
   - `d = 4` anisotropic `S^3` (norm² = 9) 6-point witness:
     `u0=(3,0,0,0), u1=(2,2,1,0), u2=(2,-2,1,0), u3=(2,1,-2,0), u4=(1,2,0,2), u5=(0,0,0,3)` with weights `w=(2,2,1,1,1,1)`:
     verify `D4(1, S_4) > 0`, `D4(3, S_4) > 0`, exact `e1..e4 > 0`, exact `WT-NREM` normal equation!
   - `d = 4` rank-2 witness `S_4_rk2 = v0 v0^T + v1 v1^T` with `v0=(2,1,0,1), v1=(0,1,2,-1)`: prove `e3_4(S_4_rk2) = 0`, `e4_4(S_4_rk2) = 0`, `D4(2, S_4_rk2) > 0`, and `4 D4 - tr_4(R4) < 2 * D4` (strictly `< rank = 2`)!

### Family 3: Cnidarian Bond-Laplacian / Ridge Foster Effective-Resistance Leverage & Spherical Quadrature Variance Reduction
(Credit `arXiv:2611.22070` Elmeligy, Pashine & Schwarz as prior art for the physical bond-Laplacian and Foster conservation law in comments.)
1. **Universal Cleared-Denominator Leverage Bounds (arbitrary dimension `d`, arbitrary `N` nodes with weights `w_i ≥ 0`, `S = ∑ w_i u_i u_i^T`, `λ > 0`, `(I_d + λ S) R = D I_d`, `R^T = R`, `D > 0`):**
   - Cleared leverage numerator `L_i := λ * w_i * (u_i^T R u_i)`.
   - Prove `D * (u^T R u) = ||R u||^2 + λ * (R u)^T S (R u) ≥ ||R u||^2 ≥ 0`, hence `u^T R u ≥ 0` and `L_i ≥ 0` (and `L_i > 0` when `w_i > 0, u_i ≠ 0`).
   - Prove **exact strict upper bound `L_i < D`** (i.e., `ℓ_i(λ) ∈ [0, 1)`) using `D * q = ||y||^2 + λ w_i q^2 + λ y^T S_{-i} y`!
   - Prove **exact Foster sum rule:** `∑_{i=0}^{N-1} L_i = tr_d(λ S R) = d * D - tr_d(R)` (`∑ ℓ_i(λ) = d_eff(λ)`).
   - Prove **exact rank ceiling:** whenever `S` admits a rank-`r` PSD sum `S = ∑_{k=0}^{r-1} v_k v_k^T`, `∑_{i=0}^{N-1} L_i ≤ r * D` (and strictly `< r * D` whenever `r ≥ 1`!), hence `d_eff(λ) ≤ rank(S)`!
2. **Universal Strict Monotonicity in `λ` (arbitrary dimension `d`, symmetric PSD `S`, `0 < λ1 < λ2`):**
   - Prove the exact cleared-denominator sum-of-squares identity:
     `λ1 * λ2 * D1 * D2 * (λ2 * D1 * (u^T R2 u) - λ1 * D2 * (u^T R1 u)) = λ1 * (v^T (I_d + λ2 S) v) + λ1^2 * D2^2 * (λ2 - λ1) * ||R1 u||^2`
     where `v = λ2 * D1 * (R2 u) - λ1 * D2 * (R1 u)`.
   - Deduce `λ1 * D2 * (u^T R1 u) ≤ λ2 * D1 * (u^T R2 u)` universally, and STRICT `<` whenever `u ≠ 0`!
   - Deduce strict monotonicity of every positive-weight leverage `ℓ_i(λ1) < ℓ_i(λ2)` and of effective dimension `d_eff(λ1) < d_eff(λ2)` when at least one `w_i > 0, u_i ≠ 0`!
   - Also prove monotone decrease of unweighted resistance: `D1 * (u^T R2 u) ≤ D2 * (u^T R1 u)`.
3. **Exact Ridge-Idempotence Defect & Grounded Bond-Laplacian PSD Law:**
   - Prove `D * L_i - ∑_j (λ w_i)(λ w_j)(u_i^T R u_j)^2 = λ * w_i * ||R u_i||^2 ≥ 0` (exact ridge slack distinguishing ridge leverage from unregularized `P^2 = P`).
   - Define the cleared ridge bond-Laplacian quadratic form `2 * x^T L_cleared x` and prove exact decomposition:
     `2 * (∑_i x_i^2 * (D * L_i - L_i^2) - ∑_{i ≠ j} x_i x_j * (λ w_i)(λ w_j)(u_i^T R u_j)^2) = ∑_{i, j} (λ w_i)(λ w_j)(u_i^T R u_j)^2 (x_i - x_j)^2 + 2 * ∑_i λ w_i ||R u_i||^2 x_i^2 ≥ 0`!
4. **Exact Importance-Sampling Quadrature Variance Reduction on `S^{d-1}` (Universal Finite Algebraic Optimality):**
   - For arbitrary integer leverage numerators `L_i ≥ 0` (`i < N`) and positive integer probability numerators `p_i > 0` with `P_tot = ∑ p_i` and `S_L = ∑ L_i`:
     - Prove exact Cauchy–Schwarz cleared identity:
       `P_tot * (∑_i (L_i^2 * ∏_{k≠i} p_k)) ...` — even cleaner in pairwise cleared form: for arbitrary `p_i > 0` and integer `T` such that `p_i` divides `T` (say `q_i = T / p_i`, or directly for any positive integers `p_i > 0` and common multiple `M` with `M = p_i * c_i`):
       `P_tot * (∑_i c_i * L_i^2) - M * S_L^2 = (1/2) * ∑_{i, j} ...` — or simplest of all in pure `Int` with NO division:
       `2 * (∑_i p_i * a_i^2) * (∑_j p_j * b_j^2) - 2 * (∑_i p_i * a_i * b_i)^2 = ∑_{i, j} p_i * p_j * (a_i * b_j - a_j * b_i)^2 ≥ 0`!
       Setting `a_i = L_i / p_i` (cleared via `L_i = p_i * a_i` or `a_i = L_i * q_i`, `b_i = p_i`? Specifically: for any `p_i > 0` and `q_i > 0` with `p_i * q_i = M` (common denominator `M`), `a_i = L_i * q_i, b_i = 1` with weights `p_i` gives `p_i * a_i^2 = M * q_i * L_i^2`, `p_i * b_i^2 = p_i`, `p_i * a_i * b_i = M * L_i`, so:
       `2 * (∑_i p_i) * (∑_i q_i * L_i^2) - 2 * M * (∑_i L_i)^2 = ∑_{i,j} (p_i * q_j * L_j - p_j * q_i * L_i)^2 / M ...` — wait even simpler! Multiply by `M`:
       `2 * M * (∑_i p_i) * (∑_i q_i * L_i^2) - 2 * M^2 * (∑_i L_i)^2 = ∑_{i, j} p_i * p_j * (L_i * q_i - L_j * q_j)^2 ≥ 0`!!
       CHECK THAT!
       LHS = `2 * (∑_i p_i) * (∑_j p_j * (L_j * q_j)^2) - 2 * (∑_i p_i * (L_i * q_i))^2` since `p_j * q_j = M` so `p_j * (L_j * q_j)^2 = M * q_j * L_j^2` and `p_i * L_i * q_i = M * L_i`!!
       YES!! ZERO DIVISIONS, 100% EXACT `Int`!
     - Deduce the **Uniform vs Foster Exact Variance Gap**:
       `2 * N * (∑_i L_i^2) - 2 * (∑_i L_i)^2 = ∑_{i, j} (L_i - L_j)^2 ≥ 0`,
       strictly `> 0` whenever there exist `i, j < N` with `L_i ≠ L_j`, and `= 0` when all `L_i` are equal!
     - Deduce **Uniform Worst-Case Leverage Spike Gap**:
       if `L_i ≤ L_max` for all `i < N`, then `N * L_max - ∑_i L_i = ∑_i (L_max - L_i) ≥ 0` (strictly `> 0` whenever some `L_j < L_max`).
5. **Explicit Non-Vacuous Witnesses for Family 3:**
   - 6-point anisotropic `S^3` witness at `λ1 = 1 < λ2 = 3`: verify all `0 < L_i < D`, exact Foster sum, strict monotonicity `λ1 < λ2`, strictly positive variance reduction `N ∑ L_i^2 > (∑ L_i)^2`, and isotropic 4-point `S^3` control where variance gap `= 0`.

### Family 4: *Drosophila* Hysteretic Schmitt-Trigger Quaternion / Cayley `SU(2)` Frame-Lock
(Credit Pimentel et al. *Nature* 2016 and Raccuglia et al. *Current Biology* 2019 in comments for biological motivation.)
1. **Exact Quaternion / `SU(2) ≅ S^3` Rational Cayley Retraction:**
   - Define `Quat := (Int × Int × Int × Int)` (or structure `Quat` with `w x y z : Int`), `qNormSq q = w^2 + x^2 + y^2 + z^2`, Hamilton product `qMul`, identity `qOne = (1,0,0,0)`.
   - Prove Euler's 4-square multiplicativity `qNormSq (qMul p q) = qNormSq p * qNormSq q` and right-identity `qMul q qOne = q`.
   - Define rational Cayley numerator `cayleyNum (h ω1 ω2 ω3 : Int) : Quat := (h*h - (ω1*ω1 + ω2*ω2 + ω3*ω3), 2*h*ω1, 2*h*ω2, 2*h*ω3)` and denominator `cayleyDen (h ω1 ω2 ω3 : Int) : Int := h*h + (ω1*ω1 + ω2*ω2 + ω3*ω3)`.
   - Prove `qNormSq (cayleyNum h ω1 ω2 ω3) = (cayleyDen h ω1 ω2 ω3)^2`, `cayleyDen h ω1 ω2 ω3 > 0` for `h ≠ 0`, `cayleyNum h 0 0 0 = (h*h, 0, 0, 0)`, and cleared Cayley step exact norm conservation:
     `qNormSq (qMul q (cayleyNum h ω1 ω2 ω3)) = qNormSq q * (cayleyDen h ω1 ω2 ω3)^2`!
2. **Dual-Threshold Hysteretic Schmitt-Trigger State Machine (`θ_low < θ_high`):**
   - `schmittStep (lo hi : Int) (active : Bool) (s : Int) : Bool`
   - `schmittRun`, `schmittFlips`, `singleGateStep`, `singleGateFlips`
   - Prove **zero-waste clean frame-lock**: starting `active = false`, if `∀ t < n, sig t < hi`, then `schmittRun = false` and `schmittFlips = 0`.
   - Prove **deadband latching**: starting `active = true`, if `∀ t < n, lo < sig t`, then `schmittRun = true` and `schmittFlips = 0`.
   - Prove **sharp minimum dwell bound (unlock-to-lock AND lock-to-unlock)**:
     under `Δ_max > 0`, `∀ t, |sig (t+1) - sig t| ≤ Δ_max`, starting `active = true` with `sig 0 ≥ hi`, for all `t` with `t * Δ_max < hi - lo`, `schmittRun` stays `true` (so any exit time `T` satisfies `T * Δ_max ≥ hi - lo`), and symmetric bound from `active = false, sig 0 ≤ lo`!
   - Prove **exact anti-chattering theorem**: for any alternating boundary sequence `alt a b` with `lo < a < τ ≤ b < hi`, single-threshold gate at `τ` flips at EVERY step (`singleGateFlips = n`), whereas Schmitt trigger executes `0` flips (from either deadband state) or at most `1` flip (including an initial spike `≥ hi`)!
3. **Coupled Schmitt-Gated `SU(2)` Cayley Trajectory Invariant:**
   - Define `gatedStep` that returns `(q, 1)` (unperturbed `q`!) when Schmitt output is `false` (locked), and `(qMul q (cayleyNum h ω1 ω2 ω3), cayleyDen h ω1 ω2 ω3)` when `true` (retracting).
   - Prove by induction over ANY step count `n`:
     - Cleared norm invariant `qNormSq q_n = qNormSq q_0 * denom_n^2` and `denom_n > 0` at EVERY step!
     - Clean trajectory exact frame invariance: if `∀ t < n, sig t < hi` and initially locked, then `q_n = q_0` and `denom_n = 1` (zero perturbation!).
4. **Explicit Non-Vacuous Witnesses for Family 4:**
   - `lo = 3, hi = 8, Δ_max = 2, τ = 5`, `q0 = (3, 4, 0, 0)` (`qNormSq = 25`), `h = 5`:
     - Clean 12-step witness (`0` flips, `q_12 = q0`),
     - 16-step boundary oscillation witness (`15` single-threshold flips vs `1` Schmitt flip),
     - Sharp dwell-3 witness `[8, 6, 4, 2, 4, 6, 8]` preserving exact quaternion unit norm at every step!

## Verification Protocol Before You Finish
Run this exact verification sequence in a temp dir (never leaving `.lake/` in the repo!):
```bash
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp /tmp/wt-continuum-caelis-sleep/studies/caelis-sleep-resolvent/lean/{lean-toolchain,lakefile.toml,lake-manifest.json,CaelisSleepResolvent.lean,VerifyAxioms.lean} "$tmp/"
cd "$tmp"
flock /tmp/lean_build.lock lake build
flock /tmp/lean_build.lock lake env lean VerifyAxioms.lean > "$tmp/deps.txt"
flock /tmp/lean_build.lock lake env leanchecker --fresh CaelisSleepResolvent
```
Verify:
1. Total public theorem count >= 90 (no duplicate names).
2. `VerifyAxioms.lean` lists `#print axioms CaelisSleepResolvent.<name>` for 100% of public theorems and NOTHING else.
3. Every single line of `$tmp/deps.txt` is `'CaelisSleepResolvent.<name>' does not depend on any axioms` (ZERO axioms!).
4. `leanchecker --fresh CaelisSleepResolvent` exits 0.
5. Zero forbidden tokens, zero CRLF, zero host paths, zero `.lake/` inside `/tmp/wt-continuum-caelis-sleep/studies/caelis-sleep-resolvent/lean/`.

Report back concisely with: exact theorem count, build/replay wall time, `AXIOMS=[]` confirmation, and any mathematical notes.
