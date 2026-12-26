/- Reading edition
Instantiates the germ bound with an explicit tower constant and combines it with the
assembled ingredients to obtain the main period, Lang and projective height bounds.
-/

import P.Arithmetic.M.MainBoundsFromIngredientsPart2
import P.Arithmetic.P.PointBoundsFinalAssembly
import P.Vojta.I.ImplicitCoordinateHeightTransfer

namespace ArithmeticCore.EffectiveTranscendence
open StatementData ArithmeticCore.V ArithmeticCore.V.AtlasAssembly

theorem germ_bound_explicit :
    GermLogJacobianPlaceSumBound (fun n β _ => expTower 3 (10 ^ 15 * (powerDegreeBound
        (FourPointHypotheses.baseGrowth 0)^[9] n β + 1) ^ 5)) fun n β d L =>
      expTower 3 (10 ^ 15 * (powerDegreeBound (FourPointHypotheses.baseGrowth 0)^[9] n β + 1) ^ 5) *
        (d * (1 + Real.log d) ^ expTower 3 (10 ^ 15 * (powerDegreeBound (FourPointHypotheses.baseGrowth 0)^[9] n β +
            1) ^ 5) + L) + d := by
  have frames := PointBounds2.explicit_tangent_and_radical_bounds
  unfold PointBounds2.ExplicitTangentAndRadicalBounds at frames
  have h := transfer_log_jacobian_estimates absolute_value_and_basis_data.productFormulaProperties
      jump_iterate_property.reg jump_iterate_property.linear jump_iterate_property.dependent _ _
    (point_bounds_of_implicit_height bounded_parameter_data.bounded arithmetic_proof_inputs.root frames)
  beta_reduce at h
  exact h

theorem main_bounds_combined : MainPeriodBound ∧ MainLangBound ∧ MainProjectiveBound :=
  bounds_of_parametric_jacobian_sum arithmetic_proof_inputs transcendence_reduction_steps (fun n β =>
      expTower 3 (10 ^ 15 * (powerDegreeBound (FourPointHypotheses.baseGrowth 0)^[9] n β + 1) ^ 5))
    (fun g => by rw [powerDegreeTowerBound]) germ_bound_explicit

theorem main_period_bound : MainPeriodBound := main_bounds_combined.1

theorem main_lang_bound : MainLangBound := main_bounds_combined.2.1

theorem main_projective_bound : MainProjectiveBound := main_bounds_combined.2.2

theorem auxiliary_bound2 : SchemeSetting2.ImportedBombieriLang := bombieri_lang_of_projective_bound main_projective_bound

end ArithmeticCore.EffectiveTranscendence
