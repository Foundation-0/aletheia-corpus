/- Reading edition
Splits eight jumps into two blocks of four and uses the four-jump cutoff bound to show
exceptional behaviour above four jumps, yielding the eight-jump tangent exceptional
statement.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.H.HeightBoundsFromEffectiveGatePart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.Compatibility ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly

namespace EightJumpTangentExceptional

theorem jump_four_four_le {A G' : ℕ → ℕ} (hG' : ∀ b, jump2^[8] A b ≤ G' b) (b : ℕ) :
    jump2^[4] (jump2^[4] A) b ≤ G' b := by
  rw [← Function.iterate_add_apply]
  exact hG' b

theorem exceptional_above_four_jumps {G : ℕ → ℕ} (h : Good G) (loc : HoldsAbove G Local2) (expTower : CutoffBound G) :
    HoldsAbove (jump2^[4] G) ExceptionalOfLargePlaceLogJacobianSum := fun G' hG' => by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, hLocTail, -⟩ := loc _ fun _ => le_rfl
  have top : ∀ b, (jump2^[3] G)^[99 ^ (0 + 1)] b ≤ G' b := fun b =>
    ((h.jump_iterate_step_bounded 3).iterate_le_of_le_ninety_nine (by norm_num) b).trans (by
      rw [← Function.iterate_succ_apply' jump2 3 G]
      exact hG' b)
  exact rational_place_prerequisites.exceptional3 rational_extension_prerequisites.mono rational_place_prerequisites.base rational_place_prerequisites.minpoly counting_prerequisites.tangent _ _ _ _
    (two_stage_lift_of_iterate_bound h 0 top) la ta hLocTail expTower (bounded_extension_of_local rational_place_prerequisites h loc)

end EightJumpTangentExceptional

theorem of_four_jump_cutoff (expTower : FourJumpCutoffBound) : EightJumpTangentExceptional := fun A base G' hG' => by
  have hA : Good A := base.1
  have loc : HoldsAbove (jump2^[4] A) Local2 := holds_above_iterated_jump hA base.2.2.1 4
  exact EightJumpTangentExceptional.exceptional_above_four_jumps (hA.jump_iterate_step_bounded 4) loc (expTower A base _ fun _ => le_rfl) G'
    (EightJumpTangentExceptional.jump_four_four_le hG')

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
