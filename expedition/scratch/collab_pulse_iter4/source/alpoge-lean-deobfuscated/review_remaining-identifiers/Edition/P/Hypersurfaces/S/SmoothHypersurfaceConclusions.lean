/- Reading edition
Assembles algebraic, special case, and analytic inputs to derive finiteness, two effective
conditions, a Szpiro bound, and companion results for smooth hypersurfaces.
-/

import P.Hypersurfaces.H.HypersurfaceResultAssembly
import P.Hypersurfaces.M.MetricAndHyperbolicityAssembly
import P.Hypersurfaces.U.UniversalHomogeneousFormData
import P.Hypersurfaces.L.LinearSubstitutionIdentities
import P.Hypersurfaces.V.ValuationCriterionForSmoothForms
import P.AdditionalResults.A.AlgebraicityAndDerivationExpansion
import P.Hypersurfaces.B.BoundedTensorSublatticeReduction
import P.Hypersurfaces.I.InfinitesimalActionIndependence
import P.Hypersurfaces.V.ValuationLiftingPrinciple
import P.Hypersurfaces.U.UniversalSubstitutionJacobian
import P.Hypersurfaces.I.IntegralSubstitutionDerivativeSystem
import P.Hypersurfaces.B.BaseReductionByAlgebraicClosure
import P.Hypersurfaces.C.CommonFrameForExtendedValuations
import P.Hypersurfaces.F.FrameDescentThroughFieldNorms
import P.Hypersurfaces.B.BoundedFibersForAlgebraicExtensions
import P.Hypersurfaces.S.SpecializationOfUniversalForms
import P.Hypersurfaces.S.SpecializationOfTransformedForms
import P.Hypersurfaces.C.CoefficientDerivativeMatrixDescent
import P.Hypersurfaces.F.FiniteLogarithmicReductionCharts
import P.Hypersurfaces.U.UniformGeometricPointReduction
import P.Hypersurfaces.V.ValuationFramesFromLogDerivatives
import P.Hypersurfaces.F.FiniteSpecializationsOfFormOrbits
import P.Hypersurfaces.C.CoefficientTestsForGoodReduction
import P.Hypersurfaces.F.FiniteOrbitsOverGeneratedSubrings
import P.Hypersurfaces.Q.QuantitativeLocalDerivationFlows
import P.Hypersurfaces.C.ComplexGramDeterminantBoundsPart3
import P.Hypersurfaces.C.CoefficientDerivationReduction
import P.Hypersurfaces.D.DerivationInvariantUnderSubstitution
import P.Hypersurfaces.G.GramEstimateByCoefficientMinors
import P.Hypersurfaces.N.NormalizedDerivativeGrowth
import P.Hypersurfaces.S.SmoothFormAuxiliaryBounds
import P.Hypersurfaces.C.CoefficientDualsModuloSpan
import P.Hypersurfaces.E.EnergyBoundsAndCoreAssembly
import P.Hypersurfaces.V.ValuationIntegralityNumberFields
import P.Hypersurfaces.N.NumberFieldHeightAndSizeComparisons
import P.Hypersurfaces.A.AlgebraicSizeArithmeticAndRoots
import P.AdditionalResults.H.HypersurfaceWitnessAssembly
import P.Hypersurfaces.M.MultiplicativeSubstitutionEstimates
import P.Hypersurfaces.C.ComplexLinearSubstitutionBounds
import P.Hypersurfaces.L.LatticeBasisCoordinateBounds
import P.Hypersurfaces.V.ValuationIntegralityConsequences
import P.Hypersurfaces.T.TracePairingEmbeddingBound
import P.Hypersurfaces.W.WeightedDescentBound
import P.Hypersurfaces.U.UniformDualBoundFromLatticeBases
import P.Hypersurfaces.G.GlobalMatrixApproximationBound
import P.AdditionalResults.B.BoundedDenominatorMatrixCosets
import P.AdditionalResults.F.FactorialDegreeGaloisExtension
import P.Hypersurfaces.I.IntegralCoefficientDescent
import P.Hypersurfaces.E.EffectiveHeightBoundForForms
import P.Hypersurfaces.E.EffectiveIntegralCoefficientBound
import P.Hypersurfaces.F.FinitenessOfSIntegralFormOrbits
import P.Hypersurfaces.H.HeightBoundsFromLocalEquivalence
import P.AdditionalResults.S.SmoothHypersurfaceSzpiroCompanion
import P.Hypersurfaces.F.FiniteRefinementOfValuationConditions
import P.Hypersurfaces.A.AlgebraicElementValuationBaseChange
import P.Hypersurfaces.F.FrameHeightBoundProof
import P.Hypersurfaces.H.HomogeneousModelsAndDerivationData
import P.Hypersurfaces.P.PointwiseExtensionAssembly
import P.Hypersurfaces.S.SpecializationFinitenessFromHeightBounds
import P.Hypersurfaces.W.WeightedSimplexFromEvaluation
import P.Hypersurfaces.G.GeometricBaseChangeHeightControl
import P.Hypersurfaces.P.PointwiseTerminalEstimateAssembly
import P.Hypersurfaces.L.LocalHyperbolicReduction
import P.Hypersurfaces.P.PolynomialKernelReduction
import P.AdditionalResults.H.HypersurfacePointwiseReduction
import P.Hypersurfaces.S.SimultaneousValuationPowerEstimates
import P.Hypersurfaces.Q.QuantitativeCompanionFromFrames

namespace SmoothHypersurfaces2

theorem algebraic_component_inputs : FrameImplications where
  elimination2 := universal_form_data_nonempty
  substitutionLaws := linear_substitution_identities
  goodReduction2 := form_valuation_iff_integral_and_unit
  latticeInput := algebraicity_and_derivation_expansion
  bounded_images_form_sublattice := bounded_tensor_sublattice
  minor2 := exists_infinitesimal_action_minor
  lift := etale_lift
  liftCriterion := exists_substitution_of_trans_and_lift
  action3 := derivative_control_of_substitution
  base := base_of_substitution_and_derivatives
  desc := exists_common_frame_of_derivations
  radiusInput := frame_descent_of_norm
  flow := exists_bounded_local_derivation_flow
  gramEstimates := complex_gram_determinant_bounds
  positive := derivation_bound_of_coefficients
  energyInvariance := derivation_invariant_under_subst
  coefficientMinorBound := gram_bound_by_coefficient_minors
  derivativeGrowth := normalized_derivative_bound_of_flow
  chartEnergyBound := bounds_of_smooth_form_witness
  eliminationInput := coeff_duals_of_substitution_data
  core := core_of_energy_and_chart_bounds
  coefficientDerivativeMatrix := coefficient_derivative_matrix_of_core
  partialDiagonalSum := finite_log_reduction_charts
  integral_log_tensor_expansion := valuation_frames_of_derivative_bounds
  patchState := bounded_specialization_lifts
  heightInput := valuation_integrality_facts
  sizeHeightComparison := height_size_comparisons
  specialized_root_bound := specialized_root_size_bound
  specialize4 := transformed_size_of_specialization
  heightDerivation := specialization_of_universal_form_data
  interp := geometric_point_of_generic_bounds
  base_bound := hypersurface_witnesses_of_aux_data
  substitutionBounds := subst_estimates_of_subst_identities
  complexSubstBounds := complex_subst_bounds_of_subst_laws
  reduced := exists_basis_with_coordinate_bound
  traceDual := consequences_of_valuation_integrality
  basisInput := embedding_bound_of_trace_bound
  dualBasis := dual_bound_of_lattice_basis_bounds
  sectionFamily_exists := weighted_bound_descent_step
  localInput := exists_uniform_galois_degree_bound
  glue := global_matrix_approximation_bound
  transferCert := finite_cosets_of_bounded_denominators
  decomposition2 := integral_bound_of_extension_bound
  first_effective_condition := first_effective_condition_of_bounds
  second_effective_condition := second_effective_of_lattice_bounds
  finiteness := s_integral_orbit_finiteness
  importedHypersurfaceSzpiroProof := height_bound_of_local_equivalence
  second_companion := second_companion_of_szpiro

theorem special_case_component_input : SpecializationInputs where
  fixedOrbitFiniteness := finite_transformed_specializations
  genericOrbitFiniteness := specialization_of_reduction_tests
  quantitative_consequence := finite_orbits_over_generated_subring

theorem analytic_component_inputs : ReductionImplications where
  first_component := finite_valuation_refinement_of_cover
  valuationResult := valuation_result_of_algebraic_closure
  preservingFields := aux_data_of_model_and_derivations
  reg := weighted_simplex_of_evaluation
  boundaryHeightBound := height_control_of_geometric_base_change
  frameHeightBound := frame_height_bound_proof
  right_terminal_step := estimate_of_pointwise_and_terminal
  logWeightEstimates := local_consequence_of_neighborhoods
  independence := kernel_reduction_of_penultimate
  below := imported_below_of_pointwise_terminal
  uniform_bounds_of_system_bounds := simultaneous_valuation_power_bounds
  companionInput := consequence_of_pointwise_extension
  quantitative_companion := quantitative_companion_of_frames
  frameSpecialization := specialization_of_height_finiteness

theorem finiteness : SIntegralOrbitFiniteness := (assemble_hypersurface_results smooth_hypersurfaces_result algebraic_component_inputs special_case_component_input analytic_component_inputs).1
theorem first_effective_condition : SIntegralFormHeightBound := (assemble_hypersurface_results smooth_hypersurfaces_result algebraic_component_inputs special_case_component_input analytic_component_inputs).2.1
theorem second_effective_condition : IntegerFormCoefficientBound := (assemble_hypersurface_results smooth_hypersurfaces_result algebraic_component_inputs special_case_component_input analytic_component_inputs).2.2.1
theorem importedHypersurfaceSzpiroProof : Quantitative2.Szpiro2 := (assemble_hypersurface_results smooth_hypersurfaces_result algebraic_component_inputs special_case_component_input analytic_component_inputs).2.2.2.1
theorem second_companion : Quantitative2.EquivalentFormFiniteness := (assemble_hypersurface_results smooth_hypersurfaces_result algebraic_component_inputs special_case_component_input analytic_component_inputs).2.2.2.2.1
theorem quantitative_consequence : Quantitative2.GeometricOrbitFiniteness := (assemble_hypersurface_results smooth_hypersurfaces_result algebraic_component_inputs special_case_component_input analytic_component_inputs).2.2.2.2.2.1
theorem quantitative_companion : Quantitative2.AlgebraicOrIndependentLogForms := (assemble_hypersurface_results smooth_hypersurfaces_result algebraic_component_inputs special_case_component_input analytic_component_inputs).2.2.2.2.2.2

end SmoothHypersurfaces2
