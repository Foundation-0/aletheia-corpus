/- Reading edition
Proves the four-jump auxiliary bound from the base-good hypotheses, controlling iterates
of three jumps of the function by higher jumps.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.H.HeightBoundsFromEffectiveGatePart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly

theorem four_jump_auxiliary_bound_holds : FourJumpAuxiliaryBound := by
  intro A hA G' hG
  obtain ⟨h, -, loc, free⟩ := hA
  have l := loc _ fun _ => le_rfl
  have top : ∀ b, (jump2^[3] A)^[99 ^ (0 + 1)] b ≤ G' b := fun b => by
    refine ((h.jump_iterate_step_bounded 3).iterate_le_of_le_ninety_nine (by norm_num) b).trans ?_
    have := hG b
    rwa [Function.iterate_succ_apply'] at this
  exact rational_place_prerequisites.pole rational_extension_prerequisites.mono counting_prerequisites.ext counting_prerequisites.slot_optional_label_card_le rational_extension_prerequisites.level _ _ _ _ (two_stage_lift_of_iterate_bound h 0 top)
    l.1.1 l.2.1 (free _ fun _ => le_rfl) (bounded_extension_of_local rational_place_prerequisites h loc)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
