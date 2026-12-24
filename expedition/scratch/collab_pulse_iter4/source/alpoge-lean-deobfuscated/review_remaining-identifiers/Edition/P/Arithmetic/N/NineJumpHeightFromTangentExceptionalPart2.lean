/- Reading edition
Derives the nine-jump height bounds from the eight-jump tangent exceptional statement,
using that a growth function with local and exceptional properties forces the height
triple for any function dominating its jump.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.C.CountingPrerequisitesAssembly
import P.Arithmetic.H.HeightBoundsFromEffectiveGatePart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

private theorem height_triple_of_exceptional_jump {G : ℕ → ℕ} (h : Good G) (loc : HoldsAbove G Local2) (binaryEncode : ExceptionalOfLargePlaceLogJacobianSum G)
    {G' : ℕ → ℕ} (hG : ∀ b, jump2 G b ≤ G' b) : CombinedArithmeticBounds G' := by
  have k := HeightBoundAssembly.counting_prerequisites
  have t := HeightBoundAssembly.rational_place_prerequisites
  have up : ∀ {i : ℕ}, i ≤ 99 → ∀ b, G^[99 ^ i] b ≤ G' b := fun hi b =>
    (h.iterate_le_of_le_ninety_nine hi b).trans (hG b)
  have hIterBase : HoldsAbove G^[99 ^ 0] Inputs := fun _ h' => (loc _ h').1
  have fr := h.holds_above_succ_of_lift 0 fun _ h' => t.frames k.le _ _ h' (hIterBase.at h 0).2.2.1 (hIterBase.at h 0).2.2.2.1 binaryEncode
  have hQuot := h.holds_above_succ_of_lift 1 fun _ h' => t.quot _ _ h' (hIterBase.at h 1).2.2.1 (fr.at h 1)
  have tm := h.holds_above_succ_of_lift 2 fun _ h' => t.pairing_radical_bound _ _ h' (hQuot.at h 2)
  have hField := h.holds_above_succ_of_lift 1 fun _ h' => t.field _ _ h' (hIterBase.at h 1).1 (hIterBase.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have hSumCount := h.holds_above_succ_of_lift 2 fun _ h' => t.hStepInput8 k.sum k.count _ _ h' (hIterBase.at h 2).1 (hIterBase.at h 2).2.2.2.2.2.2.2.1
    (hIterBase.at h 2).2.2.2.2.2.2.2.2.2 (hField.at h 2)
  exact ⟨fr _ (up (by norm_num)), tm _ (up (by norm_num)), t.periodBounds_simplify k.dual k.ext _ (hSumCount _ (up (by norm_num)))⟩

theorem nine_jump_height_of_eight_tangent (hInput12 : EightJumpTangentExceptional) : NineJumpHeightBounds := by
  intro A base G' hG'
  have ⟨hA, _, loc, _⟩ := base
  have binaryEncode : ExceptionalOfLargePlaceLogJacobianSum (jump2^[8] A) := hInput12 A base _ fun _ => le_rfl
  have hG : ∀ b, jump2 (jump2^[8] A) b ≤ G' b := fun b => by
    have := hG' b
    rwa [Function.iterate_succ_apply'] at this
  exact height_triple_of_exceptional_jump (hA.jump_iterate_step_bounded 8) (holds_above_iterated_jump hA loc 8) binaryEncode hG

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
