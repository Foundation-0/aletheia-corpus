/- Reading edition
Shows b ↦ ack(4b+21, b+5) is monotone and dominates the final bound, and derives the base
growth hypotheses from the weak final bound package.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.C.ComputableHeightBoundsFromPeriodsPart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.E ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly

namespace baseGrowthHypotheses

theorem base_ack_monotone : Monotone ackermannStartingBound := fun _ _ h => ack_le_ack (by omega) (by omega)

theorem final_le_base_ack (b : ℕ) : weakAckermannBound b ≤ ackermannStartingBound b := ack_le_ack (by omega) le_rfl

end baseGrowthHypotheses

open baseGrowthHypotheses in
theorem of_final_bound_weak : WeakExplicitBoundStatement → baseGrowthHypotheses := by
  intro weak
  obtain ⟨h₀, hc⟩ := baseBound_properties importedConstantZero importedBlockSize uniform_integer_vanishing number_field_vanishing_reduction
  have hA := imported_variation_le_ack
  generalize importedBaseBound importedConstantZero importedBlockSize = G at h₀ hc hA
  have inputs : HoldsAbove (jump2^[4] G) Inputs := fun _ h => inputs_of_fourfold_lift effective_gate_of_period_bounds _ _ ⟨h₀, h⟩ hc
  have hReadData := local_of_inputs_four_jumps counting_prerequisites rational_extension_prerequisites (h₀.jump_iterate_step_bounded 4) (holds_above_iterate_one inputs)
  have h₈ := (h₀.jump_iterate_step_bounded 4).jump_iterate_step_bounded 4
  obtain ⟨hC, hle, -⟩ := rational_place_prerequisites.diagonalIteratedJump rational_extension_prerequisites.mono _ h₈
  refine ⟨⟨base_ack_monotone, fun b => (hC.2 b).trans (hA b)⟩, fun G' h => weak.2.2 G' fun b =>
    (final_le_base_ack b).trans (h b), fun G' h => hReadData G' fun b => ((hle b).trans (hA b)).trans (h b),
    fun G' h => row_transform_of_local counting_prerequisites rational_extension_prerequisites rational_place_prerequisites h₈ hReadData G' fun b => (hA b).trans (h b)⟩

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
