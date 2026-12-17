/- Reading edition
Uses the jump recurrence and computability after twenty iterations to establish the
two-step Mordell cone bound and derive its corollary.
-/

import P.GeometricBounds.M.MordellConeComparison
import P.GeometricBounds.T.TwoStepMordellUniformBounds
import P.GeometricBounds.I.IteratedJumpMordellStatements
import P.GeometricBounds.T.TwentyJumpConeEstimates
import P.Vojta.C.ComputabilityOfGrowthAmplification

namespace ArithmeticCore.MilnorWood2
open V.Vojta

theorem iteratedJumpBound_succ (n : ℕ) : nestedBound2 (n + 1) = jump2 (nestedBound2 n) := Function.iterate_succ_apply' _ _ _

theorem importedPointHeightDiagonal : PointHeightDiagonal2 := by
  rw [PointHeightDiagonal2, iteratedJumpBound_succ 21, iteratedJumpBound_succ 20]
  exact ⟨computable_amplify_growth _ (computable_amplify_growth _ Cone.twenty_jumps_computable), fun _ _ pos le =>
    Genus2.two_step_bound_of_height ArithmeticModel.finite_place_facts Genus2.HasUniversalTranslatedEvaluator.Lemmas2 Genus2.grid_extension_and_elimination.1 Genus2.forms2
      Genus2.grid_extension_and_elimination.2.1 Cone.twenty_jumps_good (Cone.twenty_jumps_cone_height_bound _ fun _ => le_rfl) pos le⟩

theorem mordell_two_step_corollary : CurveReductionHeightExists := Genus2.two_step_corollary_of_uniform ArithmeticModel.finite_place_facts importedPointHeightDiagonal.2

end ArithmeticCore.MilnorWood2
