/- Reading edition
Bundles frame, valuation, height, tower and inequality inputs into a structure. Combines
them with regularity and atlas data to derive the main explicit bounds and the two-variety
consequences.
-/

import P.Arithmetic.L.LocalJacobianHeightTransferBounds
import P.Arithmetic.A.AssembledIngredientsAndGermBoundPart2
import P.Arithmetic.A.AffineValuationCenter
import P.Arithmetic.A.AffineIdealGermsAndGenerators
import P.Arithmetic.I.IdealPairHeightTransfers
import P.Arithmetic.I.IdealLogJacobianValuationBound
import P.Arithmetic.U.UnitIdealWeilFunction
import P.Arithmetic.L.LocalWeilGeneratorComparison

namespace ArithmeticCore.ExplicitTowerBounds
open StatementData ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 ArithmeticCore.V.AtlasAssembly ArithmeticCore.Complete2 ArithmeticCore.Complete2.IdealSheafHeightBounds ArithmeticCore.EffectiveTranscendence

structure TowerHeightReductionSteps : Prop where
  frames : EffectiveTranscendence.TranscendenceReductionSteps
  inputData2 : FrameMatrixEstimate
  auxData8 : HeightComparisonInput
  levelData4 : ValuationMatrixEstimate
  boundData3 : TowerParameterBounds
  stageData2 : InequalityConsequences
  finalData2 : FinalReduction

theorem main_reduction_of_parameters (p : TowerHeightReductionSteps) : AtlasHeightEstimateTransfer :=
  have k := absolute_value_and_basis_data
  p.levelData4 k.productFormulaProperties k.dual jump_iterate_property.reg variety_point_local_realization (k.logNorm3 atlas_local_integrality) arithmetic_proof_inputs.regular p.frames.alg_of_size_finite_card_le2
    (local_place_bounds_of_reduction k.productFormulaProperties jump_iterate_property.reg arithmetic_proof_inputs.transfer) (assemble_log_jacobian_witness k.productFormulaProperties jump_iterate_property.reg jump_iterate_property.linear arithmetic_proof_inputs.transfer)
    (assemble_parameter_height_bound k.productFormulaProperties bounded_parameter_data.growth_properties_hold3 bounded_parameter_data.bounded bounded_parameter_data.root jump_iterate_property.reg jump_iterate_property.dependent arithmetic_proof_inputs.transfer)
    (p.inputData2 (derive_ideal_jacobian_valuation_bound affine_valuation_center rank_differentials_eq_dim det_pairing_exists arithmetic_proof_inputs.base)
      arithmetic_proof_inputs.sizes (reduction_of_auxiliary_estimates arithmetic_proof_inputs p.frames) fun g => regularity_of_iterated_growth arithmetic_proof_inputs p.frames (g + 1))
    (p.auxData8 k.productFormulaProperties jump_iterate_property.reg arithmetic_proof_inputs.transfer)

theorem explicit_bounds (p : TowerHeightReductionSteps) : ExplicitTowerBounds.ExplicitAtlasPlaceBound ∧ SharpIdealAtlasInequality uniformTowerBound := by
  have h := main_reduction_of_parameters p _ _ germ_logJacobian_place_sum_bound
  beta_reduce at h
  exact (p.stageData2 (p.boundData3 arithmetic_proof_inputs.baseGrowth)).1 h

theorem main_consequences (p : TowerHeightReductionSteps) : SharpIdealPairInequality ∧ SharpIdealInequality ∧ (DegreeUniformAtlasHeightBound → GlobalHeightInequality3) :=
  have atlas := atlas_existence_reduction2 exists_integral_primitive_element affine_coordinates_exist regular_fraction_on_affine
    (local_diff_basis_of_fractions regular_fraction_on_affine)
  have poly := adjoin_bounded_values_proof product_formula_properties_hold
  have hDual := big_by_reduction (rank_bound_of_denominator_and_aux exists_common_valuation_denominator trace_is_bounded_polynomial) atlas absolute_value_and_basis_data.dual
    valuative_center_exists
  have divisor := Complete2.local_weil_bound_reduction product_formula_properties_hold poly affine_partition_of_unity
  have ideal := IdealSheafHeightBounds.local_weil_bound_reduction product_formula_properties_hold poly affine_partition_of_unity
  have bounded := (ideal_atlas_to_height_transfer product_formula_properties_hold atlas hDual absolute_value_and_basis_data.dual rank_differentials_eq_dim
    det_pairing_exists poly divisor generic_closed_facts_hold ideal_support_and_generators ideal _ explicit_atlas_and_small_point_bounds.2 _).1
    (explicit_bounds p).2
  ⟨bounded, remove_auxiliary_ideal product_formula_properties_hold affine_coordinates_exist bounded,
    p.finalData2 product_formula_properties_hold atlas hDual absolute_value_and_basis_data.dual rank_differentials_eq_dim det_pairing_exists poly divisor
      generic_closed_facts_hold ideal_support_and_generators ideal _ explicit_atlas_and_small_point_bounds.2⟩

end ArithmeticCore.ExplicitTowerBounds
