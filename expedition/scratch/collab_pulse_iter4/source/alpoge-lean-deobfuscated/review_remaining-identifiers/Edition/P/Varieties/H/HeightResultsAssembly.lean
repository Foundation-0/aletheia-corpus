/- Reading edition
Assembles foundational inputs, imported assumptions and reduction steps into the final
height results, including rational frame integrality and the geometric hypotheses needed
for the base statement.
-/

import P.Varieties.L.LocalMinorNormProperties
import P.Varieties.W.WeightedActionAxioms
import P.Varieties.A.AdelicMinorNormIndex
import P.Varieties.M.MaximalSupermodularSubspace
import P.Varieties.A.AdelicExtensionToGaloisField
import P.Varieties.M.MinimumNormConvexCombination
import P.Varieties.L.LeadingTermNormalForm
import P.Varieties.B.BlockSmithNormalForm
import P.Varieties.D.DiagonalBlockReduction
import P.Varieties.F.FischerPairingOnPolynomials
import P.Varieties.B.BlockInvariantPolynomialConstruction
import P.Varieties.I.InvariantHeightSlopeBound
import P.Varieties.T.TensorSlopeBoundForBlocks
import P.Varieties.P.PrimitiveMatricesAndIndexWeight
import P.Varieties.L.LogarithmicDerivativeValuations
import P.Varieties.P.PlaceExtensionThroughTower
import P.Varieties.A.AtlasExistence
import P.Varieties.R.RationalConeAlternative
import P.Varieties.A.AbsoluteValueFromDiscreteValuation
import P.Varieties.G.GermFromAlgebraicClosure
import P.Varieties.A.AtlasOrControlDichotomy
import P.Varieties.P.PositiveHeightForbidsSemistability
import P.Varieties.D.DestabilizingSubfoliationExistence
import P.Varieties.Z.ZeroEstimateForSubfoliations
import P.Varieties.F.FilteredSpanGrowth
import P.Varieties.C.ClosedCountFromCoreInputs
import P.Varieties.C.ConstantFieldOfFlatFamily
import P.Varieties.R.RestrictionOfVanishingData
import P.Varieties.C.ControlImpliesUniformization
import P.Varieties.W.WeightFunctionFromCore
import P.Varieties.S.SpecializationIntegralityProof
import P.Varieties.D.DiagonalBoundAssembly
import P.Varieties.S.SignedSumProductValuation
import P.Varieties.N.NoBoundsOnInvariantSubfield
import P.Varieties.C.ControlFromReductionSteps
import P.Varieties.F.FrameTermValuationTransfer
import P.Varieties.D.DerivationIntegralityCriterionPart2
import P.Varieties.A.AlgebraicityOfExpansionCoefficients
import P.Varieties.I.IntegralJacobianFrameAssembly
import P.Varieties.F.FrameExistenceFromIntegrality
import P.Varieties.H.HeightResultsBaseCompanion
import P.Varieties.B.BaseStatementFromHypotheses
import P.Varieties.I.IntegralLogTensorFinalAssembly
import P.AdditionalResults.P.PointCoverAndComponentBoundConsequences
import P.AdditionalResults.F.FiniteLogJacobianWitnessReduction
import P.AdditionalResults.V.ValuationCompactnessAndHeightAssembly
import P.AdditionalResults.D.DescentOfStrictLogJacobianBounds

open UniformBounds2.Top

namespace ProjectiveVarieties2.K

theorem foundational_inputs_hold : FoundationalInputs where
  loc := local_minor_norm_properties
  base5 := arithmetic_action_axioms
  local2 := global_index_of_local
  regular2 := exists_maximal_supermodular_subspace
  extend := galoisCompatibility_holds
  minNormPoint := exists_min_norm_convex_combination
  hMaxDist := lead_normal_form_exists
  diagonalBlocks := block_smith_form
  diagonal4 := block_reduction_of_tensor_action
  fibers := pair_adjoint_and_definite
  invariant := invariant_fibers_of_action_axioms
  transfer8 := invariant_height_slope_bound
  tensor := tensorSlopeBound_of_inputs
  split := splitting_of_destabilizing

theorem reduction_steps_hold : ReductionSteps2 where
  fields := field_embeddings_of_inputs
  importedBase := place_extension_of_assumptions
  atlas := atlas_of_assumptions
  countableFacts := rational_cone_alternative
  basePoint3 := absolute_value_extension_of_assumptions
  germ := germ_of_core_foundations
  germBound := dichotomy_of_inputs
  positive := derivation_bound_of_coefficients
  tower2 := destabilizing_subfoliation_exists
  spanningFamily := zero_estimate_of_subfoliation
  pointSet := hilbert_growth_bound
  count := count_of_core_and_closed_bound
  constants := flatFrameDescent_of_imported
  restrict := coordinateTransfer_of_imported
  frame3 := control_implies_uniformization
  period2 := exists_weight_function_of_core
  lattice3 := specialization_integrality_of_assumptions
  diagonal_bound_of_uniform_inputs := diagonal_bound_of_core
  diagonal := signed_sum_product_of_core
  contra := no_bounds_on_invariant_subfield
  base_companion_proof := control_of_reduction_chain
  chartBound2 := weight_bound_of_inputs
  chartEnergyBound := bounds_of_smooth_form_witness
  localAlgebraicity := algebraicity_from_local_expansions
  assemble6 := integral_frame_bound_of_inputs
  toFrame := frame_existence_of_integral_bound

theorem imported_assumptions_hold : ImportedAssumptions :=
  have o := B.imported_foundations
  ⟨core_inputs_of_foundational foundational_inputs_hold, o.latticeInput, o.bounded_images_form_sublattice, o.first_component, o.valuationResult, SmoothHypersurfaces2.algebraic_component_inputs.radiusInput (SmoothHypersurfaces2.algebraic_component_inputs.desc o.latticeInput), o.mem_range_of_mem_all_dvr, o.patchAux, o.holomorphicInput, o.holomorphic, o.rings, o.baseData3,
    B.derivation_frame_cover_of_inputs SmoothHypersurfaces2.explicit_bounds_of_ingredients.smoothModelMonomial o.latticeInput, analytic_frame_coordinates2, jacobian_bound_or_adapted_basis, adapted_basis_properties, local_jacobian_bound_properties, relation_condition3, twisted_tensor_addition_and_spans, tensor_power_consequence, theta_coordinate_derivative_relations, valuation_eq_prime_zpow, exists_weight_zero_quotient, adapted_basis_over_field_tower, uniform_general_type_bound2, computable_point_cover_input, frame_and_adapted_basis_consequence, point_cover_component_bound_right,
    PartialHomomorphisms.FiniteJacobianWitnesses.finite_log_jacobian_witnesses (PartialHomomorphisms.LogJacobianBoundDescent.unit_bound_at_integral_parameters analytic_frame_coordinates2 adapted_basis_properties jacobian_bound_or_adapted_basis local_jacobian_bound_properties) frame_and_adapted_basis_consequence computable_point_cover_input PartialHomomorphisms.ValuationCompactness2.hCompact2⟩

theorem rational_frame_integrality : RationalFrameIntegrality := (cases_of_input_bound imported_assumptions_hold reduction_steps_hold).2

theorem geometric_hypotheses_hold : D.GeometricHypotheses :=
  have o := B.imported_foundations
  have b := B.algebraic_component_inputs
  have hAux := b.areaExport o
  ⟨o, b.baseExport o, b.szpiroExport o, hAux, b.periodExport o, b.comparisonExport o hAux (b.modelExport o hAux (b.periodExport o)), b.fieldData5 o,
    b.twistExport o, b.squarefreeExport o⟩

end ProjectiveVarieties2.K

namespace ProjectiveVarieties2.HeightResults

theorem base_companion_proof : ControlFromVanishingBounds := K.height_base_companion_of_core K.imported_assumptions_hold (K.cases_of_input_bound K.imported_assumptions_hold K.reduction_steps_hold).1

theorem base_proof : Base := K.base_of_substitution_and_derivatives K.geometric_hypotheses_hold B.integral_log_tensor_expansion K.rational_frame_integrality

end ProjectiveVarieties2.HeightResults
