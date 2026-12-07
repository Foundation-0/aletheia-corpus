# Finishing Pass — Strike 2 (`AlKashiIterativeCert.lean`)

Work ONLY inside `$HOME/Projects/expedition/studies/f0-pure-math-frontier/strike2_alkashi/`.
`AlKashiIterativeCert.lean` already builds cleanly (`0` warnings) with `85/85` theorems having **100% literal `[]` axioms**, including the signed `QFrac` arithmetic foundation (`qadd_comm/assoc`, `qmul_comm/assoc`, `qle_trans`, `qeq_trans`, `qle_refl`), exact `sin(3 deg)` rational bracket, sexagesimal scaling conjugacy (`c = 54000 * sin(3 deg)` for `D = 2700`), and `weightedDefectSum` / `perturbedOrbit` definitions!

Complete these exact remaining universal proofs inside `AlKashiIterativeCert.lean` (ALL theorems MUST remain **100% literal `[]` axioms** — ZERO `propext`, ZERO `Quot.sound`, ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `simp`/`dsimp`/`set_option`/`native_decide`, ZERO `private theorem`!):

1. **Exact Cubic Difference Factorization & General Contraction for $T_{c,D}(x) = (x^3 + c)/D$ (`D > 0`):**
   - `qcube_sub_factor`: `QEq (QSub (QCube u) (QCube v)) (QMul (QSub u v) (QAdd (QAdd (QMul u u) (QMul u v)) (QMul v v)))`.
   - `qabs_triangle` (`QLe (QAbs (QAdd x y)) (QAdd (QAbs x) (QAbs y))`) and `qabs_mul` (`QEq (QAbs (QMul x y)) (QMul (QAbs x) (QAbs y))`).
   - `cubicOp_diff_factor`: exact difference identity for `T(u) - T(v)`.
   - `cubicOp_self_map`: if `0 ≤ c`, `0 ≤ B`, `B^3 + c ≤ D * B`, and `0 ≤ x ≤ B`, then `0 ≤ T(x) ≤ B`.
   - `cubicOp_monotone`: if `0 ≤ u ≤ v`, then `T(u) ≤ T(v)`; and `cubicOp_iter_monotone`: starting at `x_0 = 0`, `x_k ≤ x_{k+1} ≤ B` for all `k : Nat`!
   - `cubicOp_contraction`: on `[0, B]` with `rho = (3 * B^2) / D`, prove `|T(u) - T(v)| ≤ rho * |u - v|`!
2. **Universal Fixed-Point Error Absorption, Cauchy Bound & Fixed-Point Sandwich:**
   - `fixed_point_error_step` & `fixed_point_error_iter`: if `QEq (T x*) x*` with `x* ∈ [0, B]` and `x_0 ∈ [0, B]`, then `|x_k - x*| ≤ rho^k * |x_0 - x*|` for all `k : Nat`!
   - `cauchy_step_bound` (`|x_{k+1} - x_k| ≤ rho^k * |x_1 - x_0|`) and `geometric_sum_identity` (`(1 - rho) * geomSum rho m = 1 - rho^m`) yielding `cauchy_range_bound`: `(1 - rho) * |x_{k+m} - x_k| ≤ rho^k * |x_1 - x_0|` for all `k, m : Nat`!
   - `fixed_point_sandwich_iter`: for any `s3_lo ≤ s3 ≤ s3_hi` and fixed point `x* ∈ [0, B]` of `T_{s3}`, iterating `T_{s3_lo}` from `0` and `T_{s3_hi}` from `B` sandwiches `x_lo_k ≤ x* ≤ x_hi_k` for all `k : Nat` (linking directly to the concrete 4-step `sin(3 deg)` radical witnesses already certified in the file!).
   - `sexagesimal_precision_all_k` and `decimal_precision_all_k`: `(1/625)^k ≤ (1/60)^k`, `(1/625)^k ≤ (1/100)^k`, `(1/625)^(2*k) ≤ (1/60)^(3*k)` for all `k : Nat`!
3. **Stage A & Stage B Depth-$L$ Telescopic Error Absorption & Structural Isomorphism:**
   - **Stage A (`telescopic_error_absorption_stageA`):** For any depth `L : Nat`, any contractive map `F` with contraction `rho ≥ 0` around fixed point `x*` (and specialized to `T_{c,D}`), and perturbed orbit `x̃_{k+1} = F(x̃_k) + δ_k` with `|δ_j| ≤ ε_j`:
     `|x̃_L - x*| ≤ rho^L * |x̃_0 - x*| + weightedDefectSum rho ε L`!
   - **Stage B (`telescopic_uniform_ceiling_stageB`):** When `ε_j = ε` is uniform and `0 ≤ rho ≤ 1`, prove `QEq (QMul (QSub qOne rho) (weightedDefectSum rho (fun _ => eps) L)) (QMul (QSub qOne (QPow rho L)) eps)` and the uniform depth-$L$ error absorption ceiling `(1 - rho) * |x̃_L - x*| ≤ (1 - rho) * rho^L * |x̃_0 - x*| + eps`, explicitly instantiated to al-Kāshī's `rho = 1/625` (giving `624/625` denominator factor, so sexagesimal per-step rounding defect `ε` amplifies by at most `625/624` regardless of depth `L`!).
4. **Verification & Cleanup:**
   - Ensure ZERO `private theorem` declarations in `AlKashiIterativeCert.lean`.
   - Update `VerifyAxioms.lean` to run `#print axioms` on **EVERY SINGLE theorem** in `AlKashiIterativeCert.lean`.
   - Run `lake build` (`0` warnings), `lake env lean VerifyAxioms.lean > axioms.log` (confirm **100% `does not depend on any axioms`**!), and `lake env $HOME/.local/bin/leanchecker --fresh AlKashiIterativeCert` + `VerifyAxioms` (`RC=0`!).
   - Remove `.lake/`, `leanchecker-*.log`, and any `__pycache__/`. Keep `axioms.log`.
   - Write a concise receipt inside this workspace: `STRIKE2_RECEIPT.md`.
