/- Reading edition
Wires intermediate analytic, degree, valuation, number-field, and local-product-expansion
results into the main finiteness branch package, concluding the tail-controlled-point
statement and the combined target bundle.
-/

import P.Siegel.T.ThetaEmbeddingLevelStructure
import P.Siegel.H.HolomorphicRegularityAlgebraicLocus
import P.Siegel.C.CountingGermPairsFromMatrices
import P.Siegel.M.MultivariateSchwarzInterpolationBound
import P.Siegel.A.AlgebraicIndependenceFromInjectiveDerivative
import P.AdditionalResults.D.DerivationsOfPolynomialRelations
import P.Siegel.T.TangentKernelTranscendenceBound
import P.Siegel.H.HolomorphicTranscendenceDegreeRules
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples
import P.Siegel.C.CountableSubfieldGenericPoints
import P.Siegel.P.PrimeIdealTranscendenceDegree
import P.Siegel.H.HomogenizationIdealCorrespondence
import P.Siegel.D.DimensionAsTranscendenceDegree
import P.Siegel.N.NoetherianClosedSetDimension
import P.Siegel.S.SpecialDefectPrinciple
import P.Siegel.D.DefiningIdealFieldDescent
import P.Siegel.G.GenericPointClosures
import P.Siegel.G.GroupSaturationOfClosedSets
import P.AdditionalResults.G.GenericExtensionOfRingHomomorphisms
import P.MixedShimura.A.AlgebraicGermAndMatrixSpanReductions
import P.PureShimura.C.CuspNeighbourhoodLowerBounds
import P.PureShimura.T.ThetaBaseFromNondegenerateJets
import P.PureShimura.C.CuspFactorCountingAssembly
import P.PureShimura.L.LocalChartsAndFormSpaces
import P.PureShimura.P.PointCountConsequences
import P.PureShimura.S.SideFactorAndBoundedFormInputs
import P.PureShimura.A.AdmissibleDiscsAndLatticeDescent
import P.PureShimura.T.TensorOperationsOnPolarizedVariations
import P.PureShimura.M.MinimalLieSpanAndRationalMatrixCasts
import P.PureShimura.W.WronskianJacobianDeterminants
import P.PureShimura.D.DischargedHypothesesAssembly
import P.PureShimura.T.ThetaChartImmersionAndAlgebraicity
import P.PureShimura.S.SiegelFinitenessReductionLemmas
import P.PureShimura.A.AnalyticCurvesInClosedSubsets
import P.PureShimura.A.AdjointEigenspacesAndAnalyticCharts
import P.PureShimura.P.PrimeHeightDimensionBounds
import P.PureShimura.D.DerivationFlowTranscendence
import P.PureShimura.P.ProjectiveChartPlacementData
import P.PureShimura.P.ProjectionLocusAlgebraicity
import P.PureShimura.L.LocalHolomorphicFlowExistence
import P.PureShimura.W.WeaklySpecialClosureDimension
import P.PureShimura.G.GraphSubalgebraRelations
import P.PureShimura.A.AlgebraicDependenceAndAnalyticSections
import P.PureShimura.C.CountableClosedCoversOfSubvarieties
import P.SpecialSubvarieties.B.BundledAnalyticAndCountingHypotheses
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.M.MinimalLieDomainAssembly
import P.PureShimura.N.NormalizerSubalgebraAndBlockProducts
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.K.KillingProjectionsAndAnalyticLines
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.C.ComplexifiedAdjointKillingIdentities
import P.PureShimura.C.CountingThroughAnalyticArcs
import P.PureShimura.S.SiegelBoundsAndThetaContinuation
import P.PureShimura.D.DegenerationStatementAssembly
import P.PureShimura.R.RationalSubspaceInvarianceUnderSlices
import P.PureShimura.O.OrbitTransitivityDischarge

set_option autoImplicit false
namespace FinitenessBranchAssembly

structure Hypotheses : Prop where

theorem theta_height_parallelogram_bounds5 (_o : Hypotheses) : Siegel2.F.hNPos4 :=
  Siegel2.F.noetherian_dimension_theory
theorem theta_height_consequence2 (o : Hypotheses) : Siegel2.F.QuotientByGroupTransfer :=
  Siegel2.F.invariant_closed_structure_transfer (theta_height_parallelogram_bounds5 o)
theorem frame_adjoint_input (_o : Hypotheses) : Siegel2.F.LevelThreeSpecialSetSpec :=
  Siegel2.F.generic_extension_of_finite_type
theorem adjoint_pairs_exist (o : Hypotheses) : Siegel2.F.AdjointPairs :=
  Siegel2.F.prime_ideal_trdeg_properties (frame_adjoint_input o)
theorem frame_operator_anticommutators (_o : Hypotheses) : Siegel2.F.OperatorAnticommutators :=
  Siegel2.F.irreducible_prime_ideal_correspondence
theorem frame_transport (o : Hypotheses) : Siegel2.F.ModelDimensionFormula :=
  Siegel2.F.dimension_equals_transcendence_degree (adjoint_pairs_exist o) (frame_operator_anticommutators o)
theorem degree_filtration_input (_o : Hypotheses) : Siegel2.F.hMulBound6 :=
  Siegel2.F.defining_ideal_field_descent
theorem base_frame_input (_o : Hypotheses) : Siegel2.F.domainAutomorphismProperties :=
  Siegel2.F.complex_extensions_and_independence
theorem frame_base_consequence2 (o : Hypotheses) : Siegel2.F.GenericPointOverCountable :=
  Siegel2.F.generic_point_of_domain_automorphisms (base_frame_input o)
theorem frame_degree_filtration (o : Hypotheses) : Siegel2.F.BinaryPolynomial2 :=
  Siegel2.F.generic_point_existence (adjoint_pairs_exist o) (frame_operator_anticommutators o) (frame_transport o) (degree_filtration_input o) (frame_base_consequence2 o)
theorem lie_structure_input (_o : Hypotheses) : PureShimura2.Lie.Comparison2 :=
  PureShimura2.L.cayley_param_bijection
theorem canonical_heights_holds (_o : Hypotheses) : PureShimura2.F.CanonicalHeights2 :=
  PureShimura2.L.canonical_heights_holds3
theorem lie_complement_input (_o : Hypotheses) : PureShimura2.Lie.PeriodDomainCompatibility :=
  PureShimura2.L.lie_domain_chart_structure
theorem n_side_input (_o : Hypotheses) : PureShimura2.N.BoundedFrobeniusPrime :=
  PureShimura2.L.bounded_frobenius_prime_holds
theorem frame_n_consequence (o : Hypotheses) : PureShimura2.F.SubvarietyBasicProperties :=
  PureShimura2.L.energy_valuation_bounds_hold (lie_structure_input o) (lie_complement_input o) (n_side_input o)
theorem frame_constant_input (_o : Hypotheses) : PureShimura2.F.LieDomainTransportByIsomorphism :=
  PureShimura2.L.lie_domain_transport_by_isomorphism2
theorem local_expansion_product_formula (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.FrameBoundImplication :=
  PureShimura2.HasLocalProductExpansion.height_condition_of_subgroup_vanishing
theorem local_expansion_basis (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalStructureStatement :=
  local_expansion_product_formula o (lie_structure_input o) (lie_complement_input o)
theorem local_expansion_basis_property (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.PeriodTopologyImplication :=
  PureShimura2.HasLocalProductExpansion.chartBound_scale
theorem local_expansion_subring (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.PeriodCoordinateTopology :=
  local_expansion_basis_property o (lie_structure_input o) (lie_complement_input o) (local_expansion_basis o)
theorem transfer_from_equality_expansion3 (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.TransferFromEqualityExpansion :=
  PureShimura2.HasLocalProductExpansion.stepIndex
theorem step_index_canonical (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ComponentBoundsTransfer :=
  transfer_from_equality_expansion3 o (canonical_heights_holds o)
theorem local_expansion_subring_property (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HolomorphicAxiomsImplication :=
  PureShimura2.HasLocalProductExpansion.holomorphic_axioms_of_frame
theorem local_product_expansion (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HolomorphicFunctionAxioms :=
  local_expansion_subring_property o (local_expansion_basis o) (local_expansion_subring o)
theorem local_expansion_degree_bound (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ClosedSetReduction :=
  PureShimura2.HasLocalProductExpansion.closed_iff_and_separation
theorem local_expansion_tail (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.GrowthBoundImplication :=
  PureShimura2.HasLocalProductExpansion.discriminant_estimates_le_bound
theorem n_side_base (_o : Hypotheses) : PureShimura2.N.domainAutomorphismProperties :=
  PureShimura2.L.domain_automorphism_properties3
theorem analytic_frame_coordinates_holds (_o : Hypotheses) : PureShimura2.Lie.AnalyticFrameCoordinates :=
  PureShimura2.L.analytic_frame_coordinates_exist
theorem lie_frame_property2 (_o : Hypotheses) : PureShimura2.Lie.GaloisEquivThetaRatios :=
  PureShimura2.L.galois_equiv_theta_ratios
theorem degree_structure_data (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.ProjectiveThetaImageInvariance :=
  PureShimura2.EntrywiseAnalyticAt.P.projective_theta_invariance_holds (n_side_input o) (n_side_base o) (lie_structure_input o) (lie_complement_input o) (analytic_frame_coordinates_holds o) (lie_frame_property2 o)
theorem numerical_bounds2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.NumericalBounds :=
  local_expansion_tail o (canonical_heights_holds o) (degree_structure_data o) (local_expansion_basis o)
theorem local_expansion_estimate (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AutomorphicClosedSetCriterion :=
  local_expansion_degree_bound o (canonical_heights_holds o) (local_expansion_subring o) (local_product_expansion o) (numerical_bounds2 o)
theorem left_supplement_of_base2 (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AnalyticClosedComparisonImplication :=
  PureShimura2.HasLocalProductExpansion.left_supplement_of_base
theorem local_analytic_frame_coordinates2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AnalyticFrameCoordinates :=
  left_supplement_of_base2 o (canonical_heights_holds o) (local_expansion_basis o) (local_product_expansion o)
theorem height_bound_of_coordinate_selection3 (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HomogeneousComparisonImplication :=
  PureShimura2.HasLocalProductExpansion.height_bound_of_coordinate_selection
theorem frame_from_lie_and_n (o : Hypotheses) : PureShimura2.F.SpecialLieStructure :=
  PureShimura2.L.polynomial_perturbation_bounds_hold (lie_structure_input o) (lie_complement_input o) (n_side_input o) (n_side_base o)
theorem local_expansion_criterion (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.BoundedRepresentativesImplication :=
  PureShimura2.HasLocalProductExpansion.localPairing
theorem algebraic_locus_from_holomorphic_regularity3 (_o : Hypotheses) : Siegel2.AlgebraicLocusFromHolomorphicRegularity :=
  Siegel2.Relations2.algebraic_locus_of_holomorphic2
theorem framework_auxiliary_fact (_o : Hypotheses) : Siegel2.HolomorphicImpliesContDiffOne :=
  Siegel2.holomorphic_contDiffOn_one
theorem scheme_setting_applied (o : Hypotheses) : Siegel2.AlgebraicLocusFromLocalCharts :=
  algebraic_locus_from_holomorphic_regularity3 o (framework_auxiliary_fact o)
theorem framework_compatibility (_o : Hypotheses) : Siegel2.WeightedMaximum :=
  Siegel2.weighted_maximum_estimate
theorem substitution_invariance_holds2 (_o : Hypotheses) : Siegel2.TraceBoundedConjugatesInSet :=
  Siegel2.integer_entries_bounded_by_trace
theorem reduction_transfer (o : Hypotheses) : PureShimura2.QuadraticProjectionBound :=
  PureShimura2.R.conjugated_structure_bound (substitution_invariance_holds2 o)
theorem prime_filtration_find (o : Hypotheses) : PureShimura2.F.FiniteCompatibleSubspacesAtLevel :=
  PureShimura2.PrimeFiltrationFamily.find (reduction_transfer o)
theorem prime_filtration_assembly (o : Hypotheses) : PureShimura2.F.FiniteTranslatesMeetingReducedSet :=
  PureShimura2.PrimeFiltrationFamily.finiteTranslatesMeetingReducedSet_of_inputs (framework_compatibility o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_n_consequence o) (frame_constant_input o) (prime_filtration_find o)
theorem prime_filtration_refinement (o : Hypotheses) : PureShimura2.F.LocalFinitenessAndTranslateLifting :=
  PureShimura2.PrimeFiltrationFamily.local_finiteness_of_translates2 (canonical_heights_holds o) (frame_n_consequence o) (frame_constant_input o) (local_expansion_subring o) (prime_filtration_assembly o)
theorem local_expansion_lie_criterion (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalChartsImplication :=
  PureShimura2.HasLocalProductExpansion.local_chart_from_base
theorem local_expansion_lie_consequence2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalWeakSpecialCharts :=
  local_expansion_lie_criterion o (lie_structure_input o) (lie_complement_input o) (frame_from_lie_and_n o) (local_expansion_basis o) (local_expansion_subring o)
theorem local_expansion_auxiliary2 (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ImpliesLocalLogApproximation :=
  PureShimura2.HasLocalProductExpansion.implies_local_log_approximation
theorem coordinate_dependence_compare (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalLogApproximationAndSeparation :=
  local_expansion_auxiliary2 o (local_expansion_subring o)
theorem local_expansion_exists_lift_embedding (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.TranscendenceBoundImplication :=
  PureShimura2.HasLocalProductExpansion.exists_lift_embedding
theorem framework_finiteness_input (_o : Hypotheses) : Siegel2.DominatesNineAckIterates :=
  Siegel2.coordinates_algebraically_independent
theorem entrywise_analytic_reduction (_o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.finitenessFromInputs :=
  PureShimura2.EntrywiseAnalyticAt.Y.finiteness_branch_holds2
theorem optimal_subvariety_input2 (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.AnalyticityAndNormalSums :=
  MixedShimura2.AnalyticUniformization.Q.analyticity_and_normal_sums
theorem number_field_expansion_subring (o : Hypotheses) : PureShimura2.FunctionalTranscendence.PeriodCoordinateTopology :=
  PureShimura2.FunctionalTranscendence.MatrixAnalyticity.chartBound_scale (lie_structure_input o) (lie_complement_input o) (optimal_subvariety_input2 o)
theorem degree_height_comparison (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.automorphicFormsClosure :=
  PureShimura2.EntrywiseAnalyticAt.P.automorphic_forms_closure_holds (degree_structure_data o) (number_field_expansion_subring o) (canonical_heights_holds o)
theorem hasPermutationExpansion_holds (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.HasPermutationExpansion :=
  PureShimura2.EntrywiseAnalyticAt.P.permutation_expansion_holds (degree_structure_data o) (n_side_input o) (n_side_base o) (lie_structure_input o) (number_field_expansion_subring o) (canonical_heights_holds o)
theorem entrywise_analytic_n_criterion (_o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.frameCoverFromInputs :=
  PureShimura2.EntrywiseAnalyticAt.Y.local_chart_assembly_holds
theorem adapted_polynomial_basis_exists (_o : Hypotheses) : Siegel2.AdaptedPolynomialBasis :=
  Siegel2.Relations2.adapted_polynomial_basis3
theorem prelim_auxiliary_hypothesis (_o : Hypotheses) : Siegel2.GramDeterminantBounds :=
  Siegel2.gram_bounds
theorem prelim_reduction_hypothesis (_o : Hypotheses) : Siegel2.ReducedBoundProperties :=
  Siegel2.dominance_closure_properties
theorem preliminary_consequence2 (o : Hypotheses) : PureShimura2.AdaptedPolynomialBasis :=
  PureShimura2.R.cartan_embedding (adapted_polynomial_basis_exists o) (prelim_auxiliary_hypothesis o) (prelim_reduction_hypothesis o) (substitution_invariance_holds2 o)
theorem n_side_relfinrank_bound (_o : Hypotheses) : PureShimura2.N.ChartAnalyticityImplication :=
  PureShimura2.N.HolomorphicSliceChart.relfinrank_bounds_of_orbit_card
theorem n_side_composite (o : Hypotheses) : PureShimura2.N.AdaptedValuationEstimates :=
  n_side_relfinrank_bound o (n_side_input o) (n_side_base o)
theorem entrywise_analytic_composite (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.localSliceParametrization :=
  PureShimura2.N.RationalSubspaceInvariance.rational_subspace_slice_result (n_side_input o) (n_side_base o) (n_side_composite o) (frame_from_lie_and_n o)
theorem entrywise_analytic_degree_number_field (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.poincareSeriesConvergence :=
  PureShimura2.EntrywiseAnalyticAt.P.poincare_series_converges (degree_structure_data o) (number_field_expansion_subring o)
theorem side_factor_family (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.SideFactorFamily :=
  PureShimura2.EntrywiseAnalyticAt.Y.guardedPhi (n_side_input o) (n_side_base o) (n_side_composite o) (degree_structure_data o)
theorem entrywise_analytic_of_n_side (_o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.ultrafilterCuspApproach :=
  PureShimura2.N.NilpotentOrbitDegeneration.degeneration_result
theorem entrywise_analytic_g_side (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.cuspFactorCountingBound :=
  PureShimura2.EntrywiseAnalyticAt.G.cusp_factor_counting_bound_holds (lie_structure_input o) (lie_complement_input o) (n_side_base o) (degree_structure_data o)
theorem entrywise_analytic_base_bound (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.finiteCover :=
  PureShimura2.EntrywiseAnalyticAt.B.finite_cusp_cover_of_inputs (lie_structure_input o) (n_side_input o) (n_side_base o) (canonical_heights_holds o) (degree_structure_data o) (degree_height_comparison o) (entrywise_analytic_degree_number_field o) (side_factor_family o) (entrywise_analytic_of_n_side o) (entrywise_analytic_composite o) (entrywise_analytic_g_side o)
theorem entrywise_analytic_n_side2 (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.GradedAlgebraRealization :=
  entrywise_analytic_n_criterion o (preliminary_consequence2 o) (n_side_input o) (n_side_base o) (n_side_composite o) (entrywise_analytic_composite o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_n_consequence o) (frame_constant_input o) (prime_filtration_assembly o) (degree_structure_data o) (degree_height_comparison o) (entrywise_analytic_base_bound o) (side_factor_family o)
theorem jacobian_transfer_holds (_o : Hypotheses) : Siegel2.AnalyticRigidity :=
  Siegel2.jacobian_transfer2
theorem entrywise_generation_of_jacobian_transfer (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.finiteDimensionalGradedPieces :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.graded_pieces_finite_of_jacobian (jacobian_transfer_holds o)
theorem frame_entrywise_consequence (o : Hypotheses) : PureShimura2.F.IndependentFormCountBound :=
  entrywise_analytic_reduction o (frame_from_lie_and_n o) (degree_height_comparison o) (hasPermutationExpansion_holds o) (entrywise_analytic_n_side2 o) (entrywise_generation_of_jacobian_transfer o)
theorem frame_prime_filtration_consequence (o : Hypotheses) : PureShimura2.F.ThetaQuotientDependence :=
  PureShimura2.PrimeFiltrationFamily.chart_dependence_of_dimension_bound (frame_entrywise_consequence o)
theorem curve_valuation_ratio (o : Hypotheses) : PureShimura2.ThetaAlgebraicityFromTorsion :=
  PureShimura2.PrimeFiltrationFamily.curve_valuation_ratio_cases (scheme_setting_applied o) (framework_finiteness_input o) (adjoint_pairs_exist o) (frame_operator_anticommutators o) (frame_transport o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_n_consequence o) (frame_constant_input o) (prime_filtration_refinement o) (local_expansion_subring o) (local_product_expansion o) (local_expansion_lie_consequence2 o) (coordinate_dependence_compare o) (frame_prime_filtration_consequence o)
theorem local_valuation_bound (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.WeakSpecialTranscendenceBound :=
  local_expansion_exists_lift_embedding o (adjoint_pairs_exist o) (frame_operator_anticommutators o) (frame_transport o) (frame_from_lie_and_n o) (curve_valuation_ratio o)
theorem local_expansion_integrality2 (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.IntegralityOverThetaRing :=
  PureShimura2.HasLocalProductExpansion.int
theorem integer_expansion_bound (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AlgebraicRelationProperty :=
  local_expansion_integrality2 o (canonical_heights_holds o) (local_product_expansion o) (numerical_bounds2 o)
theorem local_expansion_coefficient_bound (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.IntegralExtensionPreservesRank :=
  PureShimura2.HasLocalProductExpansion.monic_relation_dim_transfer
theorem local_expansion_scheme_consequence (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.boundedRepresentatives :=
  local_expansion_criterion o (scheme_setting_applied o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_n_consequence o) (prime_filtration_refinement o) (step_index_canonical o) (local_expansion_subring o) (local_product_expansion o) (numerical_bounds2 o) (local_expansion_lie_consequence2 o) (coordinate_dependence_compare o) (local_valuation_bound o) (integer_expansion_bound o) (local_expansion_coefficient_bound o)
theorem coordinate_selection_consequence (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HomogeneousHeightComparison :=
  height_bound_of_coordinate_selection3 o (canonical_heights_holds o) (frame_from_lie_and_n o) (numerical_bounds2 o) (local_expansion_estimate o) (local_expansion_scheme_consequence o)
theorem local_expansion_projective_criterion (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.mixedShimuraReduction :=
  PureShimura2.HasLocalProductExpansion.intStep
theorem approximate_quadratic_form_principle3 (o : Hypotheses) : Siegel2.F.ApproximateQuadraticFormPrinciple :=
  Siegel2.F.special_defect_principle (theta_height_parallelogram_bounds5 o)
theorem local_expansion_size_zero (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ClosedCriterionImplication :=
  PureShimura2.HasLocalProductExpansion.hPrimeCase
theorem local_expansion_closure (o : Hypotheses) : PureShimura2.CharacterizationStatement :=
  local_expansion_size_zero o (canonical_heights_holds o) (local_expansion_estimate o)
theorem number_field_lie_input (o : Hypotheses) : PureShimura2.FunctionalTranscendence.DefiningMatrixHeightBound :=
  PureShimura2.FunctionalTranscendence.BoundedDomainChart.nat_mod2 (lie_structure_input o) (lie_complement_input o) (analytic_frame_coordinates_holds o) (optimal_subvariety_input2 o)
theorem number_field_lie_refined (o : Hypotheses) : PureShimura2.FunctionalTranscendence.BoundedWronskianPowerExpansion :=
  PureShimura2.FunctionalTranscendence.WronskianJacobian.bounded_wronskian_power_expansion (lie_structure_input o) (lie_complement_input o) (number_field_lie_input o)
theorem peaking_approximation_holds (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.PeakingApproximationHypothesis :=
  PureShimura2.EntrywiseAnalyticAt.P.local_approx_holds (degree_structure_data o) (n_side_input o) (n_side_base o) (lie_structure_input o) (number_field_expansion_subring o) (canonical_heights_holds o)
theorem entrywise_analytic_degree_bound2 (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.boundedFormsVanishAtCusps :=
  PureShimura2.EntrywiseAnalyticAt.Y.orbit_statement_holds (n_side_base o) (degree_structure_data o)
theorem entrywise_analytic_y_side (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.Y.FiniteCuspCover :=
  PureShimura2.EntrywiseAnalyticAt.Y.finite_cusp_cover_holds (preliminary_consequence2 o) (n_side_base o) (canonical_heights_holds o) (frame_constant_input o) (prime_filtration_assembly o) (degree_structure_data o) (degree_height_comparison o) (entrywise_analytic_base_bound o)
theorem finitely_generated_from_family (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover :=
  PureShimura2.EntrywiseAnalyticAt.Y.finitely_generated_of_cusp_cover (entrywise_analytic_y_side o)
theorem entrywise_analytic_scheme_consequence (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.stabilizes :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.boundedMeasurable_holds (scheme_setting_applied o) (frame_adjoint_input o) (framework_finiteness_input o) (entrywise_generation_of_jacobian_transfer o)
theorem finitely_generated_of_degree_holds (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.homogeneousCoordinateModelExists :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.coordinate_model_of_stabilization (scheme_setting_applied o) (entrywise_generation_of_jacobian_transfer o) (entrywise_analytic_scheme_consequence o)
theorem finitely_generated_number_field_case (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.ThetaBaseWithDivisibleWeight :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.theta_base_of_structural_inputs (n_side_input o) (canonical_heights_holds o) (frame_from_lie_and_n o) (number_field_expansion_subring o) (number_field_lie_input o) (number_field_lie_refined o) (degree_height_comparison o) (peaking_approximation_holds o) (side_factor_family o) (entrywise_analytic_degree_bound2 o) (entrywise_analytic_n_side2 o) (finitely_generated_from_family o) (finitely_generated_of_degree_holds o)
theorem finitely_generated_base (o : Hypotheses) : PureShimura2.ThetaBaseExistence :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.base_proof (finitely_generated_number_field_case o)
theorem local_expansion_projective_consequence (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HoldsForArithmeticSubgroups :=
  (local_expansion_projective_criterion o (theta_height_parallelogram_bounds5 o) (approximate_quadratic_form_principle3 o) (theta_height_consequence2 o) (frame_transport o) (frame_degree_filtration o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_constant_input o) (curve_valuation_ratio o) (local_expansion_closure o) (step_index_canonical o) (local_product_expansion o) (local_expansion_estimate o) (local_analytic_frame_coordinates2 o) (coordinate_selection_consequence o)).1 (finitely_generated_base o)
theorem tail_controlled_point_lemma (o : Hypotheses) : PureShimura2.G.uniformPrimeIndexedPeriodBound :=
  PureShimura2.HasLocalProductExpansion.outputMatrix (theta_height_parallelogram_bounds5 o) (theta_height_consequence2 o) (adjoint_pairs_exist o) (frame_operator_anticommutators o) (frame_transport o) (frame_degree_filtration o) (lie_structure_input o) (canonical_heights_holds o) (frame_n_consequence o) (frame_constant_input o) (local_expansion_basis o) (local_expansion_subring o) (step_index_canonical o) (local_product_expansion o) (local_expansion_estimate o) (local_analytic_frame_coordinates2 o) (coordinate_selection_consequence o) (fun _ => (local_expansion_projective_consequence o))
theorem uniformization_theta_parallelogram_bounds2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.hNPos4 :=
  Siegel2.AnalyticUniformization.noetherian_dimension_theory
theorem prelim_compactness_input (_o : Hypotheses) : Siegel2.HolomorphicTranscendenceDegreeRules :=
  Siegel2.AnalyticInputs2.holomorphic_trdeg_rules
theorem degree_compactness_consequence (o : Hypotheses) : PureShimura2.FunctionalTranscendence.UniformizationFromInputs :=
  PureShimura2.FunctionalTranscendence.uniformization_from_inputs (uniformization_theta_parallelogram_bounds2 o) (prelim_compactness_input o)
theorem number_field_component_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.EvaluationBoundFromTransfer :=
  PureShimura2.FunctionalTranscendence.normalized_evaluation_bound_proof
theorem analytic_uniformization_extension_step (_o : Hypotheses) : Siegel2.AnalyticUniformization.relationFromInverseFunction :=
  Siegel2.AnalyticUniformization.line_restriction_from_inputs
theorem lie_analytic_extension (_o : Hypotheses) : Siegel2.AnalyticUniformization.InverseFunctionTheorem2 :=
  Siegel2.AnalyticUniformization.inverse_function_theorem_proof
theorem analytic_uniformization_of_lie_extension (o : Hypotheses) : Siegel2.AnalyticUniformization.algebraicRelationRestricts :=
  analytic_uniformization_extension_step o (lie_analytic_extension o)
theorem analytic_uniformization_regular_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.algebraicityFromClosure :=
  Siegel2.AnalyticUniformization.zero_product_algebraic_proof
theorem analytic_uniformization_regular_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.hPos13 :=
  Siegel2.AnalyticUniformization.R.theta_translate_norm_bounds3
theorem analytic_uniformization_regular_part (o : Hypotheses) : Siegel2.AnalyticUniformization.algebraicityFromRelation :=
  analytic_uniformization_regular_criterion o (analytic_uniformization_regular_input o)
theorem analytic_uniformization_bridge (_o : Hypotheses) : Siegel2.AnalyticUniformization.existsTranscendenceBasis :=
  Siegel2.AnalyticUniformization.transcendence_basis_exists
theorem degree_uniformization_consequence (o : Hypotheses) : PureShimura2.FunctionalTranscendence.NormalizedEvaluationBound :=
  number_field_component_lemma o (uniformization_theta_parallelogram_bounds2 o) (analytic_uniformization_of_lie_extension o) (analytic_uniformization_regular_part o) (analytic_uniformization_bridge o)
theorem number_field_tangent_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.ImplicitDataFromInputs :=
  PureShimura2.FunctionalTranscendence.analytic_uniformization4
theorem lie_analytic_dvd_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.ArithmeticComputability :=
  Siegel2.AnalyticUniformization.analytic_implicit_root_proof
theorem analytic_uniformization_dimension (_o : Hypotheses) : Siegel2.AnalyticUniformization.existsSeparableSystem :=
  Siegel2.AnalyticUniformization.radical_polynomial_family_exists
theorem degree_lie_dvd_consequence (o : Hypotheses) : PureShimura2.FunctionalTranscendence.ImplicitDataFromFrame :=
  number_field_tangent_lemma o (lie_analytic_dvd_input o) (uniformization_theta_parallelogram_bounds2 o) (analytic_uniformization_dimension o)
theorem number_field_extension_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.SectionDataFromInputs :=
  PureShimura2.FunctionalTranscendence.ray_agreement_data_construction
theorem lie_analytic_base (_o : Hypotheses) : Siegel2.AnalyticUniformization.hNeg :=
  Siegel2.AnalyticUniformization.place_extension
theorem degree_lie_extension_consequence (o : Hypotheses) : PureShimura2.FunctionalTranscendence.SectionDataFromImplicit :=
  number_field_extension_lemma o (lie_analytic_base o) (lie_analytic_extension o)
theorem number_field_assembly_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.levelBoundFromInputs :=
  PureShimura2.FunctionalTranscendence.uniform_level_bound3
theorem number_field_base_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.PointMorphisms :=
  PureShimura2.FunctionalTranscendence.matched_locus_cover
theorem number_field_val_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.ComponentCoverFromAction :=
  PureShimura2.FunctionalTranscendence.connected_component_covering
theorem number_field_core_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.ActionCocycleIdentities :=
  PureShimura2.FunctionalTranscendence.action_identities_hold
theorem number_field_val_input (o : Hypotheses) : PureShimura2.FunctionalTranscendence.LevelFourPeriodicVectorsFixed :=
  number_field_val_lemma o (number_field_core_input o)
theorem number_field_reduction_lemma2 (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.SectionDataPropertiesFromInputs :=
  PureShimura2.FunctionalTranscendence.transverse_derivatives_vanish
theorem analytic_uniformization_dimension_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.derivativeAlgebraicityFromInputs :=
  Siegel2.AnalyticUniformization.derivative_algebraicity_proof
theorem analytic_uniformization_dimension_regular (o : Hypotheses) : Siegel2.AnalyticUniformization.hSmulUnit :=
  analytic_uniformization_dimension_criterion o (analytic_uniformization_regular_input o) (analytic_uniformization_dimension o)
theorem number_field_reduction_derived (o : Hypotheses) : PureShimura2.FunctionalTranscendence.SectionDataProperties :=
  number_field_reduction_lemma2 o (analytic_uniformization_regular_input o) (uniformization_theta_parallelogram_bounds2 o) (analytic_uniformization_of_lie_extension o) (analytic_uniformization_regular_part o) (analytic_uniformization_dimension_regular o)
theorem number_field_auxiliary_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.BlockDerivativeFormula :=
  PureShimura2.FunctionalTranscendence.connection_formula_statement
theorem analytic_uniformization_combination (_o : Hypotheses) : Siegel2.AnalyticUniformization.logDerivLieAlgebraFromInputs :=
  Siegel2.AnalyticUniformization.matrix_differential_assembly_proof
theorem analytic_uniformization_lie_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.logDerivPropsFromCalculus :=
  Siegel2.AnalyticUniformization.log_derivative_matrix_proof
theorem logarithmic_derivative_valuation_holds (_o : Hypotheses) : Siegel2.AnalyticUniformization.MatrixInvDetDerivative :=
  Siegel2.AnalyticUniformization.matrix_inv_det_deriv_holds
theorem analytic_uniformization_of_lie_base (o : Hypotheses) : Siegel2.AnalyticUniformization.normSeminormProps :=
  analytic_uniformization_lie_criterion o (lie_analytic_base o) (logarithmic_derivative_valuation_holds o)
theorem analytic_uniformization_theta_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.localFrameFromInputs :=
  Siegel2.AnalyticUniformization.maximal_independent_reduction
theorem analytic_uniformization_theta_regular (o : Hypotheses) : Siegel2.AnalyticUniformization.normSubmultiplicative :=
  analytic_uniformization_theta_criterion o (lie_analytic_base o) (analytic_uniformization_regular_input o) (uniformization_theta_parallelogram_bounds2 o)
theorem analytic_uniformization_refinement_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.spanConstancyFromODE :=
  Siegel2.AnalyticUniformization.matrix_form_derivative_structure
theorem analytic_uniformization_basic (_o : Hypotheses) : Siegel2.AnalyticUniformization.importedConstantZero :=
  Siegel2.AnalyticUniformization.linear_ode_zero_uniqueness_proof
theorem analytic_uniformization_refinement (o : Hypotheses) : Siegel2.AnalyticUniformization.normMonotone :=
  analytic_uniformization_refinement_criterion o (analytic_uniformization_basic o)
theorem analytic_uniformization_combined2 (o : Hypotheses) : Siegel2.AnalyticUniformization.hBOne :=
  analytic_uniformization_combination o (analytic_uniformization_regular_input o) (uniformization_theta_parallelogram_bounds2 o) (analytic_uniformization_of_lie_base o) (analytic_uniformization_theta_regular o) (analytic_uniformization_refinement o)
theorem analytic_uniformization_assembly_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.monodromyMembershipFromInputs :=
  Siegel2.AnalyticUniformization.conjugation_invariance_theorem
theorem analytic_uniformization_assembled2 (o : Hypotheses) : Siegel2.AnalyticUniformization.hMonoParams :=
  analytic_uniformization_assembly_criterion o (lie_analytic_base o) (logarithmic_derivative_valuation_holds o) (analytic_uniformization_basic o) (analytic_uniformization_of_lie_base o)
theorem number_field_analytic_base_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.FlagDerivativeVanishingFromInputs :=
  PureShimura2.FunctionalTranscendence.entrywise_analytic_of_period_input
theorem number_field_analytic_base (o : Hypotheses) : PureShimura2.FunctionalTranscendence.truncationTailBound :=
  number_field_analytic_base_lemma o (lie_analytic_base o)
theorem number_field_step_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.normSliceDecomposition :=
  PureShimura2.FunctionalTranscendence.evaluation_rank_bound_proof
theorem number_field_extra_base_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.CoverInertConjugateImplication :=
  PureShimura2.FunctionalTranscendence.invariant_subalgebra_criterion_proof
theorem number_field_extra_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.IdentityPrincipleFromAction :=
  PureShimura2.FunctionalTranscendence.H.connected_extends
theorem degree_base_lemma (o : Hypotheses) : PureShimura2.FunctionalTranscendence.IdentityPrincipleOnCover :=
  number_field_extra_lemma o (number_field_core_input o)
theorem number_field_extra_base (o : Hypotheses) : PureShimura2.FunctionalTranscendence.HeightSizeComparisons :=
  number_field_extra_base_lemma o (lie_analytic_base o) (degree_base_lemma o)
theorem degree_main_consequence (o : Hypotheses) : PureShimura2.FunctionalTranscendence.uniformLevelBound :=
  number_field_assembly_lemma o (number_field_base_input o) (number_field_val_input o) (number_field_reduction_derived o) (number_field_auxiliary_input o) (analytic_uniformization_combined2 o) (analytic_uniformization_assembled2 o) (number_field_analytic_base o) (number_field_step_input o) (number_field_extra_base o)
theorem frame_lie_n_bound (o : Hypotheses) : PureShimura2.F.MinimalLieDomainProperties :=
  PureShimura2.L.minimalLieDomain_of_inputs (lie_structure_input o) (lie_complement_input o) (frame_from_lie_and_n o) (frame_n_consequence o)
theorem degree_analytic_criterion (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.CommutatorSpanFromKey :=
  PureShimura2.FunctionalTranscendence.commutator_span_proof
theorem key_from_inputs (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.ChainReduction :=
  PureShimura2.FunctionalTranscendence.change_support_weight_bound
theorem analytic_uniformization_adjoint_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.prime_ideal_trdeg_properties :=
  Siegel2.AnalyticUniformization.log_gram_det_laplacian_pairs
theorem analytic_uniformization_adjoint_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.ProjectionTraceNonneg :=
  Siegel2.AnalyticUniformization.projection_trace_nonneg_proof
theorem uniformization_adjoint_pairs3 (o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointPairs :=
  analytic_uniformization_adjoint_criterion o (lie_analytic_base o) (logarithmic_derivative_valuation_holds o) (analytic_uniformization_adjoint_input o)
theorem analytic_uniformization_aux2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.IntegralLatticeBasisExists :=
  Siegel2.AnalyticUniformization.lattice_basis_proof
theorem number_field_p_assembly_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.SubharmonicConstancyFromInputs :=
  PureShimura2.FunctionalTranscendence.P.finiteness_statement_holds2
theorem number_field_h_input_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.CoverSurjectiveFromConnected :=
  PureShimura2.FunctionalTranscendence.H.preconnected_induction
theorem analytic_uniformization_height_input2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.PolynomialComplementConnected :=
  Siegel2.AnalyticUniformization.polynomial_complement_connected_proof
theorem number_field_sl2_input (o : Hypotheses) : PureShimura2.FunctionalTranscendence.recursive_bound_spec :=
  number_field_h_input_lemma o (analytic_uniformization_height_input2 o)
theorem analytic_uniformization_anticommutator_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.ConstancyFromLaplacianFacts :=
  Siegel2.AnalyticUniformization.constancy_of_slow_growth
theorem analytic_uniformization_commutator (_o : Hypotheses) : Siegel2.AnalyticUniformization.LaplacianBasicFacts :=
  Siegel2.AnalyticUniformization.laplacian_basic_facts_proof
theorem operator_anticommutators_holds2 (o : Hypotheses) : Siegel2.AnalyticUniformization.OperatorAnticommutators :=
  analytic_uniformization_anticommutator_criterion o (analytic_uniformization_commutator o)
theorem number_field_p_transfer_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.FiniteLiftFamilyFromInputs :=
  PureShimura2.FunctionalTranscendence.P.lift_condition_of_analytic_inputs
theorem number_field_h_step_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.LiftingFromCoveringMap :=
  PureShimura2.FunctionalTranscendence.H.lift_extends
theorem number_field_h_base_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.CoveringMapFromAction :=
  PureShimura2.FunctionalTranscendence.H.uniformization_holds2
theorem number_field_h_base (o : Hypotheses) : PureShimura2.FunctionalTranscendence.CoverIsCoveringMap :=
  number_field_h_base_lemma o (number_field_core_input o)
theorem number_field_h_step (o : Hypotheses) : PureShimura2.FunctionalTranscendence.AnalyticLiftingUpperHalfPlane :=
  number_field_h_step_lemma o (number_field_core_input o) (number_field_h_base o)
theorem number_field_p_transfer (o : Hypotheses) : PureShimura2.FunctionalTranscendence.FiniteLiftFamily :=
  number_field_p_transfer_lemma o (number_field_core_input o) (number_field_h_step o)
theorem degree_anticommutator_consequence (o : Hypotheses) : PureShimura2.FunctionalTranscendence.SubharmonicConstancy2 :=
  number_field_p_assembly_lemma o (number_field_sl2_input o) (degree_base_lemma o) (operator_anticommutators_holds2 o) (number_field_p_transfer o)
theorem number_field_extra_transfer_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.ConstancyFromCoverInputs :=
  PureShimura2.FunctionalTranscendence.constancy_of_critical_function
theorem degree_base_refinement (o : Hypotheses) : PureShimura2.FunctionalTranscendence.mainStatement :=
  number_field_extra_transfer_lemma o (degree_base_lemma o)
theorem degree_key_bound (o : Hypotheses) : PureShimura2.FunctionalTranscendence.KeyVanishingStatement :=
  key_from_inputs o (lie_analytic_base o) (uniformization_adjoint_pairs3 o) (analytic_uniformization_aux2 o) (degree_anticommutator_consequence o) (degree_base_refinement o)
theorem degree_key_consequence (o : Hypotheses) : PureShimura2.FunctionalTranscendence.CommutatorSpanStatement :=
  degree_analytic_criterion o (lie_analytic_base o) (logarithmic_derivative_valuation_holds o) (degree_key_bound o)
theorem degree_lie_analytic_reduction (o : Hypotheses) : PureShimura2.FunctionalTranscendence.ChartVariationFromInputs :=
  PureShimura2.FunctionalTranscendence.AdmissibleDiscs.reduction_main2 (lie_analytic_base o)
theorem analytic_uniformization_misc (_o : Hypotheses) : Siegel2.AnalyticUniformization.SchwarzPickUpperHalfPlane :=
  Siegel2.AnalyticUniformization.schwarz_pick_upper_half_plane_proof
theorem degree_lie_analytic (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.polynomialGrowthOfAnalyticDiscs :=
  PureShimura2.FunctionalTranscendence.BoundedDomainChart.exists_scalar_of_commute (lie_structure_input o) (lie_complement_input o) (optimal_subvariety_input2 o) (analytic_uniformization_misc o)
theorem degree_lie_analytic_consequence (o : Hypotheses) : PureShimura2.FunctionalTranscendence.ChartVariationExists :=
  degree_lie_analytic_reduction o (degree_lie_analytic o)
theorem degree_frame_bound (o : Hypotheses) : PureShimura2.FunctionalTranscendence.CanonicalHeightBoundForInducedHom :=
  PureShimura2.FunctionalTranscendence.degree_le_of_bounded_shear (canonical_heights_holds o) (frame_lie_n_bound o) (degree_key_consequence o) (degree_lie_analytic_consequence o)
theorem degree_frame_top (o : Hypotheses) : PureShimura2.FunctionalTranscendence.uniformFromCore :=
  PureShimura2.FunctionalTranscendence.top (frame_lie_n_bound o) (lie_structure_input o) (lie_complement_input o)
theorem degree_number_field_reduction (o : Hypotheses) : PureShimura2.FunctionalTranscendence.AdmissibilityAlongDisc :=
  PureShimura2.FunctionalTranscendence.AdmissibleDiscs.admissibility_along_disc (number_field_expansion_subring o)
theorem degree_span_le (o : Hypotheses) : PureShimura2.FunctionalTranscendence.UniformBoundsFromInputs :=
  PureShimura2.FunctionalTranscendence.span_le2 (lie_structure_input o)
theorem optimal_uniformization_property (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.NonvanishingLocusConnected :=
  MixedShimura2.AnalyticUniformization.P.nonvanishing_locus_preconnected
theorem optimal_analytic_uniformization2 (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.ThetaRatioClosureStatement :=
  MixedShimura2.AnalyticUniformization.theta_ratio_closure
theorem uniform_bounds (o : Hypotheses) : PureShimura2.FunctionalTranscendence.UniformBounds2 :=
  degree_span_le o (optimal_uniformization_property o) (optimal_analytic_uniformization2 o) (number_field_lie_input o)
theorem degree_analytic_input_criterion (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.FrameChartFromInputs :=
  PureShimura2.FunctionalTranscendence.frame_chart_exists
theorem entrywise_analytic_of_inputs (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.existsEquivariantMatrixForm :=
  PureShimura2.EntrywiseAnalyticAt.P.equivariant_matrix_form_of_hyps (degree_structure_data o) (n_side_input o) (n_side_base o) (lie_structure_input o) (number_field_expansion_subring o) (canonical_heights_holds o)
theorem analytic_uniformization_slice (_o : Hypotheses) : Siegel2.AnalyticUniformization.pairedRowProduct :=
  Siegel2.AnalyticUniformization.zariski_closure_fibre_lift_proof
theorem analytic_uniformization_regularity (_o : Hypotheses) : Siegel2.AnalyticUniformization.BinaryField :=
  Siegel2.AnalyticUniformization.R.binaryField_holds
theorem number_field_cover_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.LocalSectionFromInputs :=
  PureShimura2.FunctionalTranscendence.analytic_section_through_closed_set
theorem number_field_cover_step_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.SectionCoverFromInputs :=
  PureShimura2.FunctionalTranscendence.local_branches_cover_proof
theorem number_field_cover_dvd_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.LocalSolutionFromImplicit :=
  PureShimura2.FunctionalTranscendence.matched_implicit_function_proof
theorem number_field_cast_input (o : Hypotheses) : PureShimura2.FunctionalTranscendence.PointMapInjective :=
  number_field_cover_dvd_lemma o (lie_analytic_dvd_input o) (lie_analytic_extension o)
theorem number_field_cover_aux_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.CompactFundamentalSet :=
  PureShimura2.FunctionalTranscendence.matched_compact_fundamental_set
theorem number_field_cover_step (o : Hypotheses) : PureShimura2.FunctionalTranscendence.FiniteLocalSectionCover :=
  number_field_cover_step_lemma o (number_field_cast_input o) (number_field_cover_aux_input o)
theorem integral_scaling_height_bound_holds (o : Hypotheses) : PureShimura2.FunctionalTranscendence.IntegralScalingHeightBound :=
  number_field_cover_lemma o (analytic_uniformization_height_input2 o) (number_field_cover_step o)
theorem slice_subvariety_and_dimension_holds (o : Hypotheses) : PureShimura2.FunctionalTranscendence.SliceSubvarietyAndDimension :=
  PureShimura2.FunctionalTranscendence.exists_poly_eval_ne_zero (analytic_uniformization_bridge o) (analytic_uniformization_dimension o) (analytic_uniformization_slice o) (analytic_uniformization_regularity o) (integral_scaling_height_bound_holds o)
theorem degree_number_field_consequence (o : Hypotheses) : PureShimura2.FunctionalTranscendence.FrameChartExistence :=
  degree_analytic_input_criterion o (lie_analytic_base o) (logarithmic_derivative_valuation_holds o) (analytic_uniformization_regular_input o) (n_side_input o) (n_side_base o) (entrywise_analytic_of_inputs o) (number_field_lie_input o) (number_field_lie_refined o) (slice_subvariety_and_dimension_holds o)
theorem lie_analytic_bound (o : Hypotheses) : PureShimura2.AnalyticUniformization :=
  degree_compactness_consequence o (number_field_expansion_subring o) (degree_uniformization_consequence o) (degree_lie_dvd_consequence o) (degree_lie_extension_consequence o) (degree_main_consequence o) (degree_frame_bound o) (degree_frame_top o) (degree_number_field_reduction o) (uniform_bounds o) (degree_number_field_consequence o)
theorem g_side_compactness (o : Hypotheses) : PureShimura2.G.TranscendenceDegreeComparison :=
  PureShimura2.AdjointCharts.arc_bound_of_chart_properties (prelim_compactness_input o) (n_side_input o) (n_side_base o)
theorem g_side_prime_filtration (o : Hypotheses) : PureShimura2.G.SpecialClosureCountableCover :=
  PureShimura2.PrimeFiltrationFamily.lie_domain_cover_of_algebraicity (frame_degree_filtration o) (canonical_heights_holds o) (frame_n_consequence o) (frame_constant_input o) (curve_valuation_ratio o)
theorem geometry_from_transport_and_inverse (o : Hypotheses) : PureShimura2.G.GeometryFromTransportAndInverse :=
  PureShimura2.G.interp (adjoint_pairs_exist o) (frame_operator_anticommutators o) (frame_transport o) (theta_height_parallelogram_bounds5 o) (prelim_compactness_input o)
theorem g_side_frame_criterion (_o : Hypotheses) : PureShimura2.G.FlowBoundFromFactorization :=
  PureShimura2.G.flow_dimension_from_factorization
theorem g_side_base_fact (_o : Hypotheses) : PureShimura2.G.HolomorphicFlowExists :=
  PureShimura2.G.HolomorphicFlow.ode_mem_invariant
theorem g_side_degree_filtration (o : Hypotheses) : PureShimura2.G.TranscendenceData :=
  PureShimura2.G.FactorizationProof2.coordinateTransformDerivatives (adjoint_pairs_exist o) (degree_filtration_input o)
theorem g_side_base_frame (o : Hypotheses) : PureShimura2.G.zariskiLimit :=
  g_side_frame_criterion o (base_frame_input o) (g_side_base_fact o) (g_side_degree_filtration o)
theorem has_invariant_placement_size (o : Hypotheses) : PureShimura2.G.HasInvariantPlacementSize :=
  PureShimura2.G.hgZero2 (n_side_input o) (n_side_base o) (entrywise_analytic_of_inputs o) (number_field_lie_input o) (number_field_lie_refined o)
theorem g_side_degree_bound (o : Hypotheses) : PureShimura2.G.AnalyticCurveStatement :=
  PureShimura2.FunctionalTranscendence.filteredWindow (adjoint_pairs_exist o) (frame_operator_anticommutators o) (frame_transport o) (analytic_uniformization_dimension o) (analytic_uniformization_slice o) (analytic_uniformization_regularity o) (integral_scaling_height_bound_holds o) (optimal_analytic_uniformization2 o) (number_field_expansion_subring o) (uniform_bounds o)
theorem g_side_frame (o : Hypotheses) : PureShimura2.G.AnalyticProjectionSections :=
  PureShimura2.AdjointCharts.analytic_charts_of_domain_properties (frame_from_lie_and_n o) (n_side_input o) (n_side_base o) (n_side_composite o)
theorem bounded_seminorm_kernel_generators (o : Hypotheses) : PureShimura2.G.BoundedSeminormKernelGenerators :=
  PureShimura2.G.GraphRelations.rel (n_side_input o) (degree_structure_data o) (canonical_heights_holds o) (finitely_generated_base o) (curve_valuation_ratio o)
theorem g_side_conclusion (o : Hypotheses) : PureShimura2.G.FinitenessStatement2 :=
  geometry_from_transport_and_inverse o (g_side_base_frame o) (number_field_expansion_subring o) (has_invariant_placement_size o) (g_side_degree_bound o) (g_side_frame o) (g_side_compactness o) (bounded_seminorm_kernel_generators o) (g_side_prime_filtration o) (lie_analytic_bound o) (curve_valuation_ratio o) (canonical_heights_holds o) (frame_constant_input o)
theorem tail_controlled_point (o : Hypotheses) : PureShimura2.WellDefinednessStatements :=
  tail_controlled_point_lemma o (finitely_generated_base o) (lie_analytic_bound o) (curve_valuation_ratio o) (local_expansion_closure o) (g_side_compactness o) (g_side_prime_filtration o) (g_side_conclusion o)
theorem projective_transfer_holds (o : Hypotheses) : PureShimura2.ProjectiveTransfer :=
  (local_expansion_projective_criterion o (theta_height_parallelogram_bounds5 o) (approximate_quadratic_form_principle3 o) (theta_height_consequence2 o) (frame_transport o) (frame_degree_filtration o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_constant_input o) (curve_valuation_ratio o) (local_expansion_closure o) (step_index_canonical o) (local_product_expansion o) (local_expansion_estimate o) (local_analytic_frame_coordinates2 o) (coordinate_selection_consequence o)).2
theorem frame_lie_consequence (o : Hypotheses) : PureShimura2.F.BlockLieProducts :=
  PureShimura2.L.block_lie_products_hold (lie_structure_input o) (lie_complement_input o) (frame_from_lie_and_n o)
theorem degree_bridge_consequence (o : Hypotheses) : PureShimura2.UniformGenusBound :=
  PureShimura2.EntrywiseAnalyticAt.B.uniform_genus_bound_of_auxiliaries (entrywise_analytic_of_n_side o)
theorem n_side_counting_criterion (_o : Hypotheses) : PureShimura2.N.DefinabilityImpliesCounting :=
  PureShimura2.N.HeightCounting.count2
theorem count_bound3 (_o : Hypotheses) : Siegel2.Count2.GermCountingHypothesis :=
  Siegel2.Count2.exists_related_germ_pair
theorem n_side_slice_property (_o : Hypotheses) : PureShimura2.N.LocalChartFromStructure :=
  PureShimura2.N.NilpotentOrbitSlice.slice
theorem n_side_slice (o : Hypotheses) : PureShimura2.N.LocalUnipotentChart :=
  n_side_slice_property o (n_side_input o) (n_side_base o) (n_side_composite o)
theorem row_schedule (_o : Hypotheses) : PureShimura2.N.spanCondition :=
  PureShimura2.N.ThetaExtension.rowSchedule
theorem n_side_schedule_aux (_o : Hypotheses) : PureShimura2.N.ThetaAnalyticContinuation :=
  PureShimura2.N.ThetaExtension.projection_bounds
theorem counting_implies_analytic_arc (o : Hypotheses) : PureShimura2.CountingImpliesAnalyticArc :=
  n_side_counting_criterion o (count_bound3 o) (frame_transport o) (n_side_base o) (n_side_composite o) (n_side_slice o) (row_schedule o) (n_side_schedule_aux o)
theorem prime_filtration_frame_consequence (o : Hypotheses) : PureShimura2.F.LevelThreeSpecialSetDescription :=
  PureShimura2.PrimeFiltrationFamily.special_set_spec_of_lie_geometry (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_n_consequence o) (frame_constant_input o) (curve_valuation_ratio o)
theorem exists_unit_jacobian_minor3 (_o : Hypotheses) : Siegel2.existsUnitJacobianMinor :=
  Siegel2.AnalyticInputs2.polynomial_relations_of_derivations
theorem transcendence_bound_from_tangent_kernel3 (o : Hypotheses) : Siegel2.TranscendenceBoundFromTangentKernel :=
  Siegel2.AnalyticInputs2.tangent_kernel_trdeg_bound (exists_unit_jacobian_minor3 o) (prelim_compactness_input o)
theorem height_size_comparisons_holds (o : Hypotheses) : PureShimura2.F.HeightSizeComparisons :=
  PureShimura2.negStep.zilber_pink_main (transcendence_bound_from_tangent_kernel3 o) (frame_from_lie_and_n o) (frame_n_consequence o) (n_side_input o) (n_side_base o)
theorem algebraic_size_bounds_holds (o : Hypotheses) : PureShimura2.F.hMulLe17 :=
  PureShimura2.negStep.special_closure_of_analytic_curve (frame_from_lie_and_n o) (frame_lie_consequence o) (n_side_input o) (n_side_base o) (curve_valuation_ratio o) (lie_analytic_bound o) (adjoint_pairs_exist o) (frame_operator_anticommutators o) (frame_transport o) (theta_height_parallelogram_bounds5 o) (prime_filtration_frame_consequence o) (height_size_comparisons_holds o)
theorem adapted_valuation_estimates_holds (o : Hypotheses) : PureShimura2.AdaptedValuationEstimates :=
  PureShimura2.negStep.main_of_inputs10 (frame_from_lie_and_n o) (frame_n_consequence o) (frame_lie_consequence o) (curve_valuation_ratio o) (preliminary_consequence2 o) (degree_bridge_consequence o) (reduction_transfer o) (counting_implies_analytic_arc o) (prime_filtration_frame_consequence o) (algebraic_size_bounds_holds o)
theorem prime_filtration_criterion (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.FinalBranchFromInputs :=
  PureShimura2.FunctionalTranscendence.final_branch_from_inputs
theorem number_field_filtration_extra_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.ZeroProductFromIdentityPrinciple :=
  PureShimura2.FunctionalTranscendence.analytic_zero_divisor_dichotomy
theorem degree_base_consequence (o : Hypotheses) : PureShimura2.FunctionalTranscendence.ZeroProductOnConnectedCover :=
  number_field_filtration_extra_lemma o (degree_base_lemma o)
theorem number_field_filtration_step_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.PrimeLocusLiftReduction :=
  PureShimura2.FunctionalTranscendence.connected_prime_locus_lift
theorem number_field_filtration_scheme_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.FiberSurjectivityFromInputs :=
  PureShimura2.FunctionalTranscendence.algebraic_closure_step
theorem number_field_filtration_scheme (o : Hypotheses) : PureShimura2.FunctionalTranscendence.ZeroLocusRealization :=
  number_field_filtration_scheme_lemma o (scheme_setting_applied o) (analytic_uniformization_regularity o)
theorem number_field_scheme_setting (o : Hypotheses) : PureShimura2.FunctionalTranscendence.ConnectedPrimeLocusLift :=
  number_field_filtration_step_lemma o (analytic_uniformization_bridge o) (analytic_uniformization_dimension o) (number_field_base_input o) (number_field_val_input o) (degree_base_lemma o) (analytic_uniformization_slice o) (integral_scaling_height_bound_holds o) (number_field_filtration_scheme o)
theorem prime_filtration_family_exists2 (o : Hypotheses) : PureShimura2.PrimeFiltrationFamily :=
  prime_filtration_criterion o (number_field_expansion_subring o) (number_field_lie_input o) (optimal_analytic_uniformization2 o) (degree_base_consequence o) (number_field_scheme_setting o) (degree_frame_bound o) (uniform_bounds o)
theorem assemble_finiteness_results (o : Hypotheses) : CoreInputs2.OrthogonalToBoth :=
  ⟨(tail_controlled_point o), (projective_transfer_holds o), (adapted_valuation_estimates_holds o), (curve_valuation_ratio o), (finitely_generated_base o), (lie_analytic_bound o), (prime_filtration_family_exists2 o), (counting_implies_analytic_arc o)⟩

theorem tail_controlled_point_exists : PureShimura2.WellDefinednessStatements := (assemble_finiteness_results ⟨⟩).1
theorem both : CoreInputs2.OrthogonalToBoth := assemble_finiteness_results ⟨⟩

end FinitenessBranchAssembly
