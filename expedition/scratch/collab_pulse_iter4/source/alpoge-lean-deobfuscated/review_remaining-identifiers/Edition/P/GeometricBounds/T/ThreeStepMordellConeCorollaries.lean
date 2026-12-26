/- Reading edition
Expresses twenty-three jumps as three further jumps after twenty, establishes the
three-step Mordell cone bound and extracts both companion corollaries.
-/

import P.GeometricBounds.M.MordellTowerStepBounds
import P.GeometricBounds.T.ThreeStepParameterRelaxation
import P.GeometricBounds.T.ThreeStepTransferAssembly
import P.GeometricBounds.T.TwentyJumpConeEstimates

namespace ArithmeticCore.MilnorWood2
open V.Vojta StepBounds.Divisor2

theorem importedPairHeightDiagonal : PairHeightDiagonal2 := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[23] G = f (f (f (f^[20] G))) := fun _ _ => rfl
  have h := Cone.twenty_jumps_good.jump2.jump2
  rw [PairHeightDiagonal2, nestedBound2, three]
  exact ⟨computable_amplify_growth _ (computable_amplify_growth _ (computable_amplify_growth _ Cone.twenty_jumps_computable)),
    uniform_bounds_of_lift ArithmeticModel.finite_place_facts three_step_transfer ⟨h, h.iterate_le_of_le_ninety_nine (i := 1) (by norm_num)⟩
      (StepBounds.jump_iterate_step_bounded _ Cone.twenty_jumps_good (Cone.twenty_jumps_cone_height_bound _ fun _ => le_rfl))⟩

theorem mordell_three_step_left_corollary : PointedReductionBoundExists := (three_step_corollaries_of_uniform ArithmeticModel.finite_place_facts importedPairHeightDiagonal.2).1

theorem mordell_three_step_right_corollary : IdealReductionBoundExists := (three_step_corollaries_of_uniform ArithmeticModel.finite_place_facts importedPairHeightDiagonal.2).2

end ArithmeticCore.MilnorWood2
