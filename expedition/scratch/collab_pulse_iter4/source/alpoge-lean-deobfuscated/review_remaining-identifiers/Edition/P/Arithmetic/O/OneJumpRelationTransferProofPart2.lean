/- Reading edition
Shows positive iterates of a base-good function are locally good, then proves the one-jump
specialized relation transfer via a bounded kernel vector at ninety-nine iterates.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.C.CountingPrerequisitesAssembly
import P.Arithmetic.H.HeightBoundsFromEffectiveGatePart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 SubstMap

namespace OneJumpSpecializedRelationTransfer

private theorem local_of_iterate_pos {A : ℕ → ℕ} (hA : ArithmeticStartingBounds A) {n : ℕ} (hn : 0 < n) : Local2 A^[n] :=
  hA.2.2.1 _ fun _ => hA.1.iterate_growth_le_tower (i := 1) hn le_rfl

end OneJumpSpecializedRelationTransfer

open OneJumpSpecializedRelationTransfer in
theorem one_jump_relation_transfer_holds : OneJumpSpecializedRelationTransfer := by
  intro A hA G' hG'
  have hG := hA.1
  have ke : SmallKernelVectorBound A^[99 ^ 1] :=
    HeightBoundAssembly.rational_extension_prerequisites.kernel _ _ (hG.lift_of_iterate_bound 0 fun _ => le_rfl) (local_of_iterate_pos hA (by positivity)).1.2.2.1
  have hRelative : RegularPointHeightBound A^[99 ^ 2] :=
    HeightBoundAssembly.rational_extension_prerequisites.relative _ _ (hG.lift_of_iterate_bound 1 fun _ => le_rfl) ke
  exact HeightBoundAssembly.rational_extension_prerequisites.push HeightBoundAssembly.counting_prerequisites.hDualDerivations HeightBoundAssembly.counting_prerequisites.expansion _ _
    (hG.lift_of_iterate_bound 2 fun b => (hG.iterate_le_of_le_ninety_nine (i := 3) (by norm_num) b).trans (hG' b))
    (local_of_iterate_pos hA (by positivity)).1.1 (local_of_iterate_pos hA (by positivity)).2.1 hRelative

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
