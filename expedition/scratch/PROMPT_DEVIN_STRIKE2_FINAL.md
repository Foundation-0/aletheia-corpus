# Finalizer Pass (Last 10%) — Strike 2 (`AlKashiIterativeCert.lean`)

Work ONLY inside `$HOME/Projects/expedition/studies/f0-pure-math-frontier/strike2_alkashi/`.
`AlKashiIterativeCert.lean` (`1,640` lines, `192` public theorems, `0` private theorems) ALREADY builds cleanly and includes the complete zero-axiom polynomial normalizer `qexpr_eq_of_norms`, `qcube_sub_factor`, `qmul_nonneg_mono`, `qle_congr`, `qadd_le_right`, the exact `sin(3 deg)` radical witnesses, sexagesimal scaling conjugacy (`c = 54000 * sin(3 deg)` for `D = 2700`), and `weightedDefectSum` / `perturbedOrbit`!

Finish ONLY these exact final steps (KEEP **100% LITERAL `[]` AXIOMS** on EVERY theorem, ZERO `private theorem`, ZERO `simp`/`dsimp`/`set_option`/`native_decide`, ZERO warnings!):

1. **Fix deprecated warnings:**
   - Replace deprecated `if_pos` / `if_neg` around lines 1140–1155 with `ite_eq_left` / `ite_eq_right` so `lake build` produces **0 warnings**!
2. **Add the concise final universal theorems using `qexpr_eq_of_norms` + `qmul_nonneg_mono` + `qadd_le_right` (already in the file!):**
   - `qabs_triangle` (`QLe (QAbs (QAdd x y)) (QAdd (QAbs x) (QAbs y))`) and `qabs_mul` (`QEq (QAbs (QMul x y)) (QMul (QAbs x) (QAbs y))`).
   - `cubicOp_diff_factor`, `cubicOp_self_map`, `cubicOp_monotone`, `cubicOp_iter_monotone` (`x_k ≤ x_{k+1} ≤ B` from `x_0 = 0`), and `cubicOp_contraction` (`|T u - T v| ≤ rho * |u - v|` on `[0, B]` for `rho = (3 B^2) / D`).
   - `fixed_point_error_step`, `fixed_point_error_iter` (`|x_k - x*| ≤ rho^k * |x_0 - x*|`), `cauchy_step_bound`, `geometric_sum_identity`, and `cauchy_range_bound` (`(1 - rho) * |x_{k+m} - x_k| ≤ rho^k * |x_1 - x_0|`).
   - `fixed_point_sandwich_iter`: for `s3_lo ≤ s3 ≤ s3_hi` and fixed point `x* ∈ [0, B]` of `T_{s3}`, `x_lo_k ≤ x* ≤ x_hi_k` for all `k : Nat`, instantiated to the concrete 4-step `sin(3 deg)` radical witnesses!
   - `sexagesimal_precision_all_k` (`(1/625)^k ≤ (1/60)^k`, `(1/625)^(2k) ≤ (1/60)^(3k)`) and `decimal_precision_all_k` (`(1/625)^k ≤ (1/100)^k`).
   - **Stage A (`telescopic_error_absorption_stageA`):** `|perturbedOrbit F δ x_0 L - x*| ≤ rho^L * |x_0 - x*| + weightedDefectSum rho ε L` for all `L : Nat`!
   - **Stage B (`telescopic_uniform_ceiling_stageB`):** `QEq (QMul (QSub qOne rho) (weightedDefectSum rho (fun _ => eps) L)) (QMul (QSub qOne (QPow rho L)) eps)` and uniform ceiling `(1 - rho) * |perturbedOrbit_L - x*| ≤ (1 - rho) * rho^L * |x_0 - x*| + eps`, explicitly instantiated to al-Kāshī's `rho = 1/625`!
3. **100% `VerifyAxioms.lean`, Fresh Kernel Check, & Scratch Cleanup:**
   - Update `VerifyAxioms.lean` to `#print axioms` on EVERY single theorem in `AlKashiIterativeCert.lean` (exact 1-to-1 match, `0` private theorems!).
   - Delete ALL temporary scratch files (`scratch_*.lean`, `scratch*.log`, `leanchecker-*.log`), keeping ONLY `AlKashiIterativeCert.lean`, `VerifyAxioms.lean`, `axioms.log`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `verify_alkashi_cert.py`, `test_alkashi_cert.py`, and `STRIKE2_RECEIPT.md`!
   - Run `lake build` (`RC=0`, **`0` warnings**), `lake env lean VerifyAxioms.lean > axioms.log` (confirm **100% `does not depend on any axioms`**!), and `lake env "$HOME/.local/bin/leanchecker" --fresh AlKashiIterativeCert` + `VerifyAxioms` (BOTH `RC=0`!).
   - Remove `.lake/` and any `__pycache__/`. Write concise `STRIKE2_RECEIPT.md`.
