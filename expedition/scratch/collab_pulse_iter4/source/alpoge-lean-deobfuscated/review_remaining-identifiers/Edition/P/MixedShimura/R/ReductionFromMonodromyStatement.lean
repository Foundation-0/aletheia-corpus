/- Reading edition
Derives the reduction statement for families over Siegel products by applying a monodromy
hypothesis to the restricted family and unpacking its conclusion.
-/

import P.MixedShimura.M.MinimalLieDataForMixedFamilies
import P.MixedShimura.A.AlgebraicMonodromyLieStatement
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)

theorem reduction_of_monodromy (mon : MixedShimura2.AnalyticUniformization.MinimalLieDataExists) : AlgebraicMonodromyLieStatement := by
  intro g r d e _ _ h S Γ C hc cn hm hP hC
  have key := mon g r d e h S Γ ⟨hc, cn, hP, hm, fun β hβ => ?_⟩
  · obtain ⟨𝔩, 𝔫, H⟩ := key
    exact ⟨𝔩, fun p hp q hq => ((H.left_combined_of_linear_input _ ⟨q, hq, rfl⟩).2.1 ⟨p, hp, rfl⟩).2, H.span⟩
  obtain ⟨C', hC'⟩ := hβ.pairModel_property
  refine ⟨|C| * (1 + |C'|), fun u hu i j => ?_⟩
  have hy : 0 < u.im := hu
  have a0 := abs_nonneg C'
  have a1 : C' * Real.exp (C' * u.im) ≤ Real.exp ((1 + |C'|) * (1 + u.im)) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show |C'| + |C'| * u.im ≤ _ by nlinarith))
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [le_abs_self C', Real.add_one_le_exp |C'|])
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) hy.le)) (Real.exp_pos _).le (Real.exp_pos _).le
  have a2 : 0 < ‖eval (β u).1 h‖ := norm_pos_iff.2 (hc.mem _ (hβ.mem u hu)).1
  refine (hC _ (hβ.mem u hu) _ (by nlinarith) ((hC' u hu).1.trans a1) ?_ i j).trans ?_
  · rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ a2 ((hC' u hu).2.trans a1)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

end MixedShimura2.Special2
