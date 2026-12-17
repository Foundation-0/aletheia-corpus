/- Reading edition
Combines counting prerequisites with local and freeness assumptions on the initial growth
function to establish the cutoff bound above its fourth jump.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.H.HeightBoundsFromEffectiveGatePart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 Compatibility

theorem four_jump_cutoff_bound : FourJumpCutoffBound := by
  rintro A ⟨hA, -, loc, free⟩ G' hG'
  have k := ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.counting_prerequisites
  have s := ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.rational_extension_prerequisites
  have t := ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.rational_place_prerequisites
  have h₃ := hA.jump_iterate_step_bounded 3
  have pole : RationalRowTransformBound (jump2^[3] A)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.slot_optional_label_card_le s.level _ _ _ _ (two_stage_lift_of_iterate_bound hA 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 (free _ fun _ => le_rfl) (bounded_extension_of_local t hA loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, hBound⟩ := (holds_above_iterate_one (holds_above_iterated_jump hA loc 3)).at h₃ (0 + 1)
  have top : ∀ b, jump2 (jump2^[3] A) b ≤ G' b := fun b => by
    rw [← Function.iterate_succ_apply' jump2 3 A]
    exact hG' b
  exact t.expTower s.mono _ _ (h₃.lift_of_iterate_bound (0 + 1) fun b => (h₃.iterate_le_of_le_ninety_nine (by norm_num) b).trans (top b)) la va cf
    le pole hBound

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
