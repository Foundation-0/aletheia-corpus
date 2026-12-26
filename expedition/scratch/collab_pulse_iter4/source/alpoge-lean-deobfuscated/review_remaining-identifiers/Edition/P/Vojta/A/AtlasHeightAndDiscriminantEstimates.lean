/- Reading edition
Transfers point bounds through an atlas and combines them with absolute value estimates to
obtain height inequalities involving field degrees and discriminants.
-/

import P.Arithmetic.P.PointBoundsFinalAssembly
import P.Vojta.I.ImplicitCoordinateHeightTransfer
import P.Vojta.D.DivisorHeightEstimateAssembly
import P.Vojta.E.ExplicitAtlasBoundConclusionsPart3

namespace ArithmeticCore.V.AtlasAssembly
open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2
open StatementData (expTower)

theorem transfer_point_bounds_to_atlas : AtlasFrameEstimateTransfer :=
  have k := absolute_value_and_basis_data
  have transfer := assemble_constraint_reduction k.productFormulaProperties jump_iterate_property.reg jump_iterate_property.equation2
  assemble_atlas_frame_transfer k.productFormulaProperties k.dual jump_iterate_property.reg variety_point_local_realization (k.logNorm3 atlas_local_integrality)
    (germ_local_membership_of_integrality jump_iterate_property.reg jump_iterate_property.dependent) alg_of_size_finite_card_le2 (dual_basis_iterated_weight_bound jump_iterate_property.reg jump_iterate_property.linear)
    (local_place_bounds_of_reduction k.productFormulaProperties jump_iterate_property.reg transfer) (assemble_log_jacobian_witness k.productFormulaProperties jump_iterate_property.reg jump_iterate_property.linear transfer)
    (assemble_parameter_height_bound k.productFormulaProperties bounded_parameter_data.growth_properties_hold3 bounded_parameter_data.bounded bounded_parameter_data.root jump_iterate_property.reg jump_iterate_property.dependent transfer)
    (transfer_log_jacobian_estimates k.productFormulaProperties jump_iterate_property.reg jump_iterate_property.linear jump_iterate_property.dependent)

theorem explicit_atlas_point_bounds : ExplicitTowerGrowthStatement := by
  have root : Vojta.Lang2.ImplicitDerivativeHeightBound (FourPointHypotheses.baseGrowth 0)^[9] := bounded_parameter_data.root 0 _ _ ⟨(bounded_parameter_data.growth_properties_hold3 0).1, fun _ => le_rfl⟩
  have frames := PointBounds2.explicit_tangent_and_radical_bounds
  unfold PointBounds2.ExplicitTangentAndRadicalBounds at frames
  have h := transfer_point_bounds_to_atlas _ _ (point_bounds_of_implicit_height bounded_parameter_data.bounded root frames)
  beta_reduce at h
  unfold ExplicitTowerGrowthStatement auxiliaryBound5
  exact absorb_linear_terms_in_error_bound (X := fun g j => expTower 3 (10 ^ 15 * (powerDegreeBound (FourPointHypotheses.baseGrowth 0)^[9] g (logSizeBudget g j) + 1) ^ 5))
    (Z := fun g _ => expTower 3 (endpointCutWeight g 3)) (T := fun g _ => expTower 4 (endpointCutWeight g 4)) h

theorem atlas_height_bound_for_divisors : VariableDivisorHeightInequality :=
  have atlas := atlas_existence_reduction2 exists_integral_primitive_element affine_coordinates_exist regular_fraction_on_affine
    (local_diff_basis_of_fractions regular_fraction_on_affine)
  have poly := adjoin_bounded_values_proof product_formula_properties_hold
  assemble_divisor_height_estimate product_formula_properties_hold atlas
    (big_by_reduction (rank_bound_of_denominator_and_aux exists_common_valuation_denominator trace_is_bounded_polynomial) atlas absolute_value_and_basis_data.dual
      valuative_center_exists) absolute_value_and_basis_data.dual rank_differentials_eq_dim det_pairing_exists poly
    (local_weil_bound_reduction product_formula_properties_hold poly affine_partition_of_unity) generic_closed_facts_hold explicit_atlas_and_small_point_bounds.2
    (c := fun g => auxiliaryBound5 g g) explicit_atlas_point_bounds.diagonal_specialization

theorem single_divisor_height_bound : TruncatedCountingHeightInequality :=
  single_divisor_estimate_of_family (weil_finite_support_of_places_facts product_formula_properties_hold) generic_closed_facts_hold
    (places_over_finite_set_sum_bound product_formula_properties_hold) atlas_height_bound_for_divisors

end ArithmeticCore.V.AtlasAssembly
