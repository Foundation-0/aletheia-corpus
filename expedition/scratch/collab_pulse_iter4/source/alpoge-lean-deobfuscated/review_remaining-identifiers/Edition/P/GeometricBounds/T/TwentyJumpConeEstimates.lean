/- Reading edition
Splits twenty jump iterations into two blocks of ten to establish boundedness,
computability and a comparison estimate for the resulting Ackermann-based function.
-/

import P.GeometricBounds.I.IteratedGrowthConeHeightReduction
import P.GeometricBounds.A.AuxiliaryParameterEstimateAssemblyPart2
import P.GeometricBounds.A.AuxiliaryParameterEstimatesBundle
import P.Arithmetic.C.ComputableGrowthBoundsAssembly
import P.Vojta.C.ComputabilityOfGrowthAmplification

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds

theorem twenty_jumps_eq_ten_more : (jump2^[20] fun b => ack (4 * b + 21) (b + 5)) = jump2^[10] strongAckermannBound := by
  rw [strongAckermannBound, ← Function.iterate_add_apply]

theorem twenty_jumps_good : Good (jump2^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  rw [twenty_jumps_eq_ten_more]
  exact combined_computable_growth_bound.1.jump_iterate_step_bounded 10

theorem twenty_jumps_computable : Computable (jump2^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (jump2^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact computable_amplify_growth _ ih
  rw [twenty_jumps_eq_ten_more]
  exact all _ combined_computable_growth_bound.2.1 10

theorem twenty_jumps_cone_height_bound : HoldsAbove (jump2^[20] fun b => ack (4 * b + 21) (b + 5)) UniformConeHeightBound := by
  rw [twenty_jumps_eq_ten_more]
  exact ten_jump_cone_height_reduction CombinedExplicitBoundsForm.log_jacobian_and_span_steps cone_height_reduction_steps combined_computable_growth_bound.1 (fun _ => le_rfl)
    (combined_computable_growth_bound.2.2 _ fun _ => le_rfl).all.1

end ArithmeticCore.MilnorWood2.Cone
