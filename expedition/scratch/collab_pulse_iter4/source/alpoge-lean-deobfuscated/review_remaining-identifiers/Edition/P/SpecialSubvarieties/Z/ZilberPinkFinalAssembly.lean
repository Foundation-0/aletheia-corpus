/- Reading edition
Assembles the Zilber–Pink argument by wiring many component lemmas under an empty
assumption structure, chaining finiteness, height, Lie-theoretic and number-field
estimates into the main implication from scheme-wise hypotheses.
-/

import P.Siegel.C.ConditionalResultsSummary
import P.Siegel.T.ThetaEmbeddingLevelStructure
import P.Siegel.H.HolomorphicRegularityAlgebraicLocus
import P.Siegel.C.CountingGermPairsFromMatrices
import P.Siegel.C.ComplexReindexingOfIntegerPolynomials
import P.Siegel.V.ValuationsOverAlgebraicClosureExtensions
import P.Siegel.G.GaloisMatchingOfComplexEmbeddings
import P.Siegel.T.TorsionReductionRigidityProof
import P.Siegel.D.DensityBoundOverPartitionedUnions
import P.Siegel.I.IntegralAnalyticFunctionsOnHalfPlane
import P.Siegel.B.BoundedFieldExtensionProof
import P.Siegel.S.SurjectiveQuotientDensity
import P.Siegel.P.ParameterSelectionInequalities
import P.Siegel.T.ThreeCirclesZeroDecay
import P.Siegel.N.NonvanishingNearIntegerPoints
import P.Siegel.A.AlgebraicallyIndependentPointsDense
import P.Siegel.M.MultivariateSchwarzInterpolationBound
import P.Siegel.A.AlgebraicIndependenceFromInjectiveDerivative
import P.Siegel.I.IntegerPolynomialCoefficientBounds
import P.AdditionalResults.D.DerivationsOfPolynomialRelations
import P.Siegel.T.TangentKernelTranscendenceBound
import P.Siegel.H.HolomorphicTranscendenceDegreeRules
import P.Siegel.P.PrimeIdealTranscendenceDegree
import P.Siegel.H.HomogenizationIdealCorrespondence
import P.Siegel.F.FieldOfDefinitionProperties
import P.Siegel.D.DimensionAsTranscendenceDegree
import P.Siegel.N.NoetherianClosedSetDimension
import P.Siegel.S.SpecialDefectPrinciple
import P.Siegel.G.GenericPointClosures
import P.Siegel.G.GaloisConjugatePointInvariance
import P.Siegel.S.SpecialBoundsOverFiniteFields
import P.Siegel.A.AlgebraicSpecialPointFiniteness
import P.Siegel.C.CountableAlgClosedSpecialization
import P.Siegel.G.GroupSaturationOfClosedSets
import P.Siegel.B.BoundedDegreeAlgebraicSpecialization
import P.Siegel.M.MainFinitenessAssembly
import P.Siegel.C.CorrespondenceTransferOfClosedSets
import P.AdditionalResults.I.IntegralScalingAtHeightBound
import P.Siegel.A.ArithmeticActionLemmas
import P.MixedShimura.U.UltrafilterTransferOfJacobianBounds
import P.MixedShimura.L.LogJacobianBoundFromPointEstimates
import P.MixedShimura.N.NormalizedProjectiveHeightProperties
import P.MixedShimura.P.PolynomialBoundsAndArithmeticDescent
import P.PureShimura.C.CuspNeighbourhoodLowerBounds
import P.PureShimura.C.CuspFactorCountingAssembly
import P.PureShimura.L.LocalChartsAndFormSpaces
import P.PureShimura.P.PointCountConsequences
import P.PureShimura.S.SideFactorAndBoundedFormInputs
import P.PureShimura.A.AdmissibleDiscsAndLatticeDescent
import P.PureShimura.D.DischargedHypothesesAssembly
import P.PureShimura.C.ChartAndCompatibilityAssembly
import P.PureShimura.I.IntegralIsometryRigidityAssembly
import P.PureShimura.T.ThetaChartImmersionAndAlgebraicity
import P.PureShimura.A.AdjointEigenspacesAndAnalyticCharts
import P.PureShimura.M.MonodromyStableSubspaces
import P.PureShimura.R.RootMultiplicativeCharacters
import P.PureShimura.I.IntegerCastAdjointCompatibility
import P.PureShimura.C.CongruenceReductionAndTraceArguments
import P.PureShimura.P.PowersAlgebraicNumbersAndAssemblies
import P.PureShimura.F.FixedFormForcesIdentityEndomorphism
import P.PureShimura.G.GraphSubspacesOfProductData
import P.PureShimura.G.GraphSubspacesOfProductDomains
import P.PureShimura.M.MatchingStatementAssembly
import P.PureShimura.P.ProductModularFormSlices
import P.PureShimura.S.ScalarExtensionOfKillingForm
import P.PureShimura.P.PolynomialBoundArithmeticForDescent
import P.PureShimura.C.CentralizerKillingOrthogonality
import P.PureShimura.P.PositiveDefiniteNormComparisons
import P.PureShimura.F.FullRankThetaSelection
import P.PureShimura.B.BadPrimeModulusAssembly
import P.PureShimura.C.ChainSchwarzSubalgebraAssembly
import P.PureShimura.U.UnipotenceAndSpanAssembly
import P.PureShimura.I.IntegralSizeMonotonicity
import P.PureShimura.P.PeriodicMapUnipotence
import P.PureShimura.L.LevelBoundAssembly
import P.PureShimura.C.CellCommutationProof
import P.PureShimura.A.AlgebraicMatrixFunctionsAndLevels
import P.PureShimura.S.SourceBoundsAssembly
import P.PureShimura.C.CuspAsymptoticsAndValuations
import P.PureShimura.P.PeriodRepresentationConstruction
import P.PureShimura.G.GeneratedFieldValuationTransfer
import P.PureShimura.G.GaloisOrbitSpecializationPoints
import P.PureShimura.S.SubvarietyIrreducibleCoreAssembly
import P.PureShimura.K.KillingFormGradingEigenvalueBounds
import P.PureShimura.F.FactorialPowerBound
import P.PureShimura.H.HeightInputAssembly
import P.PureShimura.V.ValuationOrderBranchWitness
import P.PureShimura.E.EffectiveArithmeticNullstellensatz
import P.PureShimura.H.HomogeneousZeroEstimateProof
import P.PureShimura.B.BlockDiagonalizationAndFieldDescent
import P.PureShimura.L.LocalDifferentialModelConstruction
import P.PureShimura.C.CongruenceCosetRepresentatives
import P.PureShimura.T.TwistedWronskianCosetRigidity
import P.PureShimura.V.ValuationConjugationAndDescentAssembly
import P.PureShimura.W.WeightedPolynomialScalingAndAssembly
import P.PureShimura.W.WeightedPolynomialJetBoundsAndDescent
import P.PureShimura.W.WeightedHomogeneousOrbitPolynomial
import P.PureShimura.S.SpecialPointStabilizerConstruction
import P.PureShimura.S.SpecialPointDifferentialJetBounds
import P.PureShimura.T.ThetaGaloisTransform
import P.PureShimura.G.GeneratedFieldDegree
import P.PureShimura.O.OtherPrimeFamily
import P.PureShimura.S.SchemeClassFromZeroBound
import P.PureShimura.I.InertiaPrimeFamily
import P.SpecialSubvarieties.K.KernelLevelToHeightReduction
import P.PureShimura.N.NormalizerSubalgebraAndBlockProducts
import P.PureShimura.C.ComplexifiedAdjointKillingIdentities
import P.PureShimura.C.CountingThroughAnalyticArcs
import P.PureShimura.S.SplitGadgetEigenvalueNodes
import P.PureShimura.S.SiegelBoundsAndThetaContinuation
import P.PureShimura.D.DegenerationStatementAssembly
import P.PureShimura.R.RationalSubspaceInvarianceUnderSlices
import P.PureShimura.O.OrbitTransitivityDischarge
import P.PureShimura.A.ArithmeticSaturationUnderSubgroups
import P.PureShimura.T.ThetaSizeAndDependencyAssembly

set_option autoImplicit false
namespace ZilberPinkAssembly2

structure Hypotheses : Prop where

theorem base_frame_input (_o : Hypotheses) : Siegel2.F.domainAutomorphismProperties :=
  Siegel2.F.complex_extensions_and_independence
theorem base_frame_consequence (o : Hypotheses) : Siegel2.F.GaloisTransitivity :=
  Siegel2.F.complex_automorphism_toolkit (base_frame_input o)
theorem succ_step_input (_o : Hypotheses) : Siegel2.F.hNPos4 :=
  Siegel2.F.noetherian_dimension_theory
theorem primary_structure_input (_o : Hypotheses) : Siegel2.F.LevelThreeSpecialSetSpec :=
  Siegel2.F.generic_extension_of_finite_type
theorem primary_structure_derived (o : Hypotheses) : Siegel2.F.AdjointPairs :=
  Siegel2.F.prime_ideal_trdeg_properties (primary_structure_input o)
theorem auxiliary_estimate_input (_o : Hypotheses) : Siegel2.F.OperatorAnticommutators :=
  Siegel2.F.irreducible_prime_ideal_correspondence
theorem combined_primary_estimate (o : Hypotheses) : Siegel2.F.ModelDimensionFormula :=
  Siegel2.F.dimension_equals_transcendence_degree (primary_structure_derived o) (auxiliary_estimate_input o)
theorem secondary_estimate_input (_o : Hypotheses) : Siegel2.F.ProductExpansionNormBounds :=
  Siegel2.F.field_of_definition_properties
theorem degree_filtration_input (_o : Hypotheses) : Siegel2.F.hMulBound6 :=
  Siegel2.F.defining_ideal_field_descent
theorem base_frame_derived_bound (o : Hypotheses) : Siegel2.F.GenericPointOverCountable :=
  Siegel2.F.generic_point_of_domain_automorphisms (base_frame_input o)
theorem binary_polynomial_input (o : Hypotheses) : Siegel2.F.BinaryPolynomial2 :=
  Siegel2.F.generic_point_existence (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (degree_filtration_input o) (base_frame_derived_bound o)
theorem paired_flag_transfer (_o : Hypotheses) : Siegel2.F.HasPairedFlagTransfer :=
  Siegel2.F.correspondence_transfer
theorem flag_transfer_consequence (o : Hypotheses) : Siegel2.F.hErrorNonneg2 :=
  Siegel2.F.special_conjugation_invariance (succ_step_input o) (paired_flag_transfer o) (combined_primary_estimate o) (secondary_estimate_input o) (binary_polynomial_input o)
theorem primary_structure_refined (o : Hypotheses) : Siegel2.F.BoundedDegreeSpecialization :=
  Siegel2.F.specialize_to_bounded_degree (primary_structure_input o)
theorem refined_flag_consequence (o : Hypotheses) : Siegel2.F.hProductNonneg2 :=
  Siegel2.F.special_extends_to_finite_fields (primary_structure_refined o) (auxiliary_estimate_input o) (secondary_estimate_input o) (degree_filtration_input o) (binary_polynomial_input o) (flag_transfer_consequence o)
theorem base_flag_consequence (o : Hypotheses) : Siegel2.F.hFirstProduct2 :=
  Siegel2.F.special_algebraic_points_finite (base_frame_consequence o) (flag_transfer_consequence o)
theorem succ_flag_consequence (o : Hypotheses) : Siegel2.F.hRate2 :=
  Siegel2.F.countable_algClosed_specialization (succ_step_input o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (binary_polynomial_input o) (flag_transfer_consequence o)
theorem prelim_full_consequence (o : Hypotheses) : Siegel2.F.OptimalFinitenessFromBounds :=
  Siegel2.F.main_finiteness_assembly (base_frame_input o) (base_frame_consequence o) (succ_step_input o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (secondary_estimate_input o) (binary_polynomial_input o) (flag_transfer_consequence o) (refined_flag_consequence o) (base_flag_consequence o) (succ_flag_consequence o)
theorem aux_generator_finiteness (_o : Hypotheses) : PureShimura2.LinearGroup.SchemeSpecializationReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.transcendence_assembly
theorem canonical_heights_holds (_o : Hypotheses) : PureShimura2.F.CanonicalHeights2 :=
  PureShimura2.L.canonical_heights_holds3
theorem lie_structure_input (_o : Hypotheses) : PureShimura2.Lie.Comparison2 :=
  PureShimura2.L.cayley_param_bijection
theorem lie_complement_input (_o : Hypotheses) : PureShimura2.Lie.PeriodDomainCompatibility :=
  PureShimura2.L.lie_domain_chart_structure
theorem n_side_input (_o : Hypotheses) : PureShimura2.N.BoundedFrobeniusPrime :=
  PureShimura2.L.bounded_frobenius_prime_holds
theorem n_side_base (_o : Hypotheses) : PureShimura2.N.domainAutomorphismProperties :=
  PureShimura2.L.domain_automorphism_properties3
theorem frame_from_lie_and_n (o : Hypotheses) : PureShimura2.F.SpecialLieStructure :=
  PureShimura2.L.polynomial_perturbation_bounds_hold (lie_structure_input o) (lie_complement_input o) (n_side_input o) (n_side_base o)
theorem frame_lie_consequence (o : Hypotheses) : PureShimura2.F.BlockLieProducts :=
  PureShimura2.L.block_lie_products_hold (lie_structure_input o) (lie_complement_input o) (frame_from_lie_and_n o)
theorem frame_constant_input (_o : Hypotheses) : PureShimura2.F.LieDomainTransportByIsomorphism :=
  PureShimura2.L.lie_domain_transport_by_isomorphism2
theorem lie_pair_consequence (o : Hypotheses) : PureShimura2.F.SpecialPointCountabilityAndDensity :=
  PureShimura2.L.special_points_countable_dense (lie_structure_input o) (lie_complement_input o)
theorem prelim_reduction_input (_o : Hypotheses) : Siegel2.TraceBoundedConjugatesInSet :=
  Siegel2.integer_entries_bounded_by_trace
theorem reduction_transfer (o : Hypotheses) : PureShimura2.QuadraticProjectionBound :=
  PureShimura2.R.conjugated_structure_bound (prelim_reduction_input o)
theorem prime_filtration_find (o : Hypotheses) : PureShimura2.F.FiniteCompatibleSubspacesAtLevel :=
  PureShimura2.PrimeFiltrationFamily.find (reduction_transfer o)
theorem frame_n_consequence (o : Hypotheses) : PureShimura2.F.SubvarietyBasicProperties :=
  PureShimura2.L.energy_valuation_bounds_hold (lie_structure_input o) (lie_complement_input o) (n_side_input o)
theorem scheme_setting_input (_o : Hypotheses) : Siegel2.AlgebraicLocusFromHolomorphicRegularity :=
  Siegel2.Relations2.algebraic_locus_of_holomorphic2
theorem scheme_setting_hypothesis (_o : Hypotheses) : Siegel2.HolomorphicImpliesContDiffOne :=
  Siegel2.holomorphic_contDiffOn_one
theorem scheme_setting_applied (o : Hypotheses) : Siegel2.AlgebraicLocusFromLocalCharts :=
  scheme_setting_input o (scheme_setting_hypothesis o)
theorem valuation_input (_o : Hypotheses) : Siegel2.DominatesNineAckIterates :=
  Siegel2.coordinates_algebraically_independent
theorem local_expansion_subring_lemma (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.PeriodTopologyImplication :=
  PureShimura2.HasLocalProductExpansion.chartBound_scale
theorem local_expansion_basis_lemma (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.FrameBoundImplication :=
  PureShimura2.HasLocalProductExpansion.height_condition_of_subgroup_vanishing
theorem local_expansion_basis (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalStructureStatement :=
  local_expansion_basis_lemma o (lie_structure_input o) (lie_complement_input o)
theorem local_expansion_subring (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.PeriodCoordinateTopology :=
  local_expansion_subring_lemma o (lie_structure_input o) (lie_complement_input o) (local_expansion_basis o)
theorem prelim_filtration_input (_o : Hypotheses) : Siegel2.WeightedMaximum :=
  Siegel2.weighted_maximum_estimate
theorem prime_filtration_assembly (o : Hypotheses) : PureShimura2.F.FiniteTranslatesMeetingReducedSet :=
  PureShimura2.PrimeFiltrationFamily.finiteTranslatesMeetingReducedSet_of_inputs (prelim_filtration_input o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_n_consequence o) (frame_constant_input o) (prime_filtration_find o)
theorem prime_filtration_refinement (o : Hypotheses) : PureShimura2.F.LocalFinitenessAndTranslateLifting :=
  PureShimura2.PrimeFiltrationFamily.local_finiteness_of_translates2 (canonical_heights_holds o) (frame_n_consequence o) (frame_constant_input o) (local_expansion_subring o) (prime_filtration_assembly o)
theorem local_expansion_product_lemma (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HolomorphicAxiomsImplication :=
  PureShimura2.HasLocalProductExpansion.holomorphic_axioms_of_frame
theorem local_product_expansion (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HolomorphicFunctionAxioms :=
  local_expansion_product_lemma o (local_expansion_basis o) (local_expansion_subring o)
theorem local_expansion_frame_lemma (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalChartsImplication :=
  PureShimura2.HasLocalProductExpansion.local_chart_from_base
theorem local_expansion_frame (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalWeakSpecialCharts :=
  local_expansion_frame_lemma o (lie_structure_input o) (lie_complement_input o) (frame_from_lie_and_n o) (local_expansion_basis o) (local_expansion_subring o)
theorem coordinate_dependence_lemma (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ImpliesLocalLogApproximation :=
  PureShimura2.HasLocalProductExpansion.implies_local_log_approximation
theorem coordinate_dependence_compare (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalLogApproximationAndSeparation :=
  coordinate_dependence_lemma o (local_expansion_subring o)
theorem degree_family_lemma (_o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.finitenessFromInputs :=
  PureShimura2.EntrywiseAnalyticAt.Y.finiteness_branch_holds2
theorem left_base_supplement_lie (_o : Hypotheses) : PureShimura2.Lie.AnalyticFrameCoordinates :=
  PureShimura2.L.analytic_frame_coordinates_exist
theorem lie_supplement_complement (_o : Hypotheses) : PureShimura2.Lie.GaloisEquivThetaRatios :=
  PureShimura2.L.galois_equiv_theta_ratios
theorem degree_structure_data (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.ProjectiveThetaImageInvariance :=
  PureShimura2.EntrywiseAnalyticAt.P.projective_theta_invariance_holds (n_side_input o) (n_side_base o) (lie_structure_input o) (lie_complement_input o) (left_base_supplement_lie o) (lie_supplement_complement o)
theorem optimal_subvariety_input2 (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.AnalyticityAndNormalSums :=
  MixedShimura2.AnalyticUniformization.Q.analyticity_and_normal_sums
theorem number_field_expansion_subring (o : Hypotheses) : PureShimura2.FunctionalTranscendence.PeriodCoordinateTopology :=
  PureShimura2.FunctionalTranscendence.MatrixAnalyticity.chartBound_scale (lie_structure_input o) (lie_complement_input o) (optimal_subvariety_input2 o)
theorem degree_height_comparison (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.automorphicFormsClosure :=
  PureShimura2.EntrywiseAnalyticAt.P.automorphic_forms_closure_holds (degree_structure_data o) (number_field_expansion_subring o) (canonical_heights_holds o)
theorem permutation_expansion (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.HasPermutationExpansion :=
  PureShimura2.EntrywiseAnalyticAt.P.permutation_expansion_holds (degree_structure_data o) (n_side_input o) (n_side_base o) (lie_structure_input o) (number_field_expansion_subring o) (canonical_heights_holds o)
theorem degree_consequence_lemma (_o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.frameCoverFromInputs :=
  PureShimura2.EntrywiseAnalyticAt.Y.local_chart_assembly_holds
theorem preliminary_consequence_input (_o : Hypotheses) : Siegel2.AdaptedPolynomialBasis :=
  Siegel2.Relations2.adapted_polynomial_basis3
theorem prelim_auxiliary_hypothesis (_o : Hypotheses) : Siegel2.GramDeterminantBounds :=
  Siegel2.gram_bounds
theorem prelim_reduction_hypothesis (_o : Hypotheses) : Siegel2.ReducedBoundProperties :=
  Siegel2.dominance_closure_properties
theorem preliminary_consequence2 (o : Hypotheses) : PureShimura2.AdaptedPolynomialBasis :=
  PureShimura2.R.cartan_embedding (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o) (prelim_reduction_hypothesis o) (prelim_reduction_input o)
theorem n_side_composite_lemma (_o : Hypotheses) : PureShimura2.N.ChartAnalyticityImplication :=
  PureShimura2.N.HolomorphicSliceChart.relfinrank_bounds_of_orbit_card
theorem n_side_composite (o : Hypotheses) : PureShimura2.N.AdaptedValuationEstimates :=
  n_side_composite_lemma o (n_side_input o) (n_side_base o)
theorem degree_n_transfer (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.localSliceParametrization :=
  PureShimura2.N.RationalSubspaceInvariance.rational_subspace_slice_result (n_side_input o) (n_side_base o) (n_side_composite o) (frame_from_lie_and_n o)
theorem degree_expansion_compat (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.poincareSeriesConvergence :=
  PureShimura2.EntrywiseAnalyticAt.P.poincare_series_converges (degree_structure_data o) (number_field_expansion_subring o)
theorem side_factor_family (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.SideFactorFamily :=
  PureShimura2.EntrywiseAnalyticAt.Y.guardedPhi (n_side_input o) (n_side_base o) (n_side_composite o) (degree_structure_data o)
theorem degree_n_bridge_input (_o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.ultrafilterCuspApproach :=
  PureShimura2.N.NilpotentOrbitDegeneration.degeneration_result
theorem degree_lie_bound (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.cuspFactorCountingBound :=
  PureShimura2.EntrywiseAnalyticAt.G.cusp_factor_counting_bound_holds (lie_structure_input o) (lie_complement_input o) (n_side_base o) (degree_structure_data o)
theorem degree_branch_bound (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.finiteCover :=
  PureShimura2.EntrywiseAnalyticAt.B.finite_cusp_cover_of_inputs (lie_structure_input o) (n_side_input o) (n_side_base o) (canonical_heights_holds o) (degree_structure_data o) (degree_height_comparison o) (degree_expansion_compat o) (side_factor_family o) (degree_n_bridge_input o) (degree_n_transfer o) (degree_lie_bound o)
theorem degree_assembly_consequence (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.GradedAlgebraRealization :=
  degree_consequence_lemma o (preliminary_consequence2 o) (n_side_input o) (n_side_base o) (n_side_composite o) (degree_n_transfer o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_n_consequence o) (frame_constant_input o) (prime_filtration_assembly o) (degree_structure_data o) (degree_height_comparison o) (degree_branch_bound o) (side_factor_family o)
theorem prelim_finite_generation_input (_o : Hypotheses) : Siegel2.AnalyticRigidity :=
  Siegel2.jacobian_transfer2
theorem finitely_generated_degree (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.finiteDimensionalGradedPieces :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.graded_pieces_finite_of_jacobian (prelim_finite_generation_input o)
theorem frame_degree_assembly (o : Hypotheses) : PureShimura2.F.IndependentFormCountBound :=
  degree_family_lemma o (frame_from_lie_and_n o) (degree_height_comparison o) (permutation_expansion o) (degree_assembly_consequence o) (finitely_generated_degree o)
theorem prime_filtration_degree (o : Hypotheses) : PureShimura2.F.ThetaQuotientDependence :=
  PureShimura2.PrimeFiltrationFamily.chart_dependence_of_dimension_bound (frame_degree_assembly o)
theorem curve_valuation_ratio (o : Hypotheses) : PureShimura2.ThetaAlgebraicityFromTorsion :=
  PureShimura2.PrimeFiltrationFamily.curve_valuation_ratio_cases (scheme_setting_applied o) (valuation_input o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_n_consequence o) (frame_constant_input o) (prime_filtration_refinement o) (local_expansion_subring o) (local_product_expansion o) (local_expansion_frame o) (coordinate_dependence_compare o) (prime_filtration_degree o)
theorem prime_filtration_valuation (o : Hypotheses) : PureShimura2.F.LevelThreeSpecialSetDescription :=
  PureShimura2.PrimeFiltrationFamily.special_set_spec_of_lie_geometry (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_n_consequence o) (frame_constant_input o) (curve_valuation_ratio o)
theorem aux_generator_assembly_lemma (_o : Hypotheses) : PureShimura2.LinearGroup.GaloisTransportReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.main_descent_assembly
theorem frame_lie_n_bound (o : Hypotheses) : PureShimura2.F.MinimalLieDomainProperties :=
  PureShimura2.L.minimalLieDomain_of_inputs (lie_structure_input o) (lie_complement_input o) (frame_from_lie_and_n o) (frame_n_consequence o)
theorem factorization_data_holds (o : Hypotheses) : PureShimura2.F.hTwoLeC :=
  PureShimura2.TranscendenceData.level_three_stabilizer_fixes_lie_center_of_inputs (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_lie_n_bound o) (frame_constant_input o)
theorem aux_generator_setup (_o : Hypotheses) : PureShimura2.LinearGroup.FrobeniusNorm :=
  PureShimura2.LinearGroup.inverse_matching_holds
theorem aux_generator_field (_o : Hypotheses) : PureShimura2.LinearGroup.K :=
  PureShimura2.LinearGroup.k
theorem local_expansion_closure_lemma (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ClosedCriterionImplication :=
  PureShimura2.HasLocalProductExpansion.hPrimeCase
theorem local_expansion_estimate_lemma (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ClosedSetReduction :=
  PureShimura2.HasLocalProductExpansion.closed_iff_and_separation
theorem discriminant_estimates (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.GrowthBoundImplication :=
  PureShimura2.HasLocalProductExpansion.discriminant_estimates_le_bound
theorem numerical_bounds2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.NumericalBounds :=
  discriminant_estimates o (canonical_heights_holds o) (degree_structure_data o) (local_expansion_basis o)
theorem local_expansion_estimate (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AutomorphicClosedSetCriterion :=
  local_expansion_estimate_lemma o (canonical_heights_holds o) (local_expansion_subring o) (local_product_expansion o) (numerical_bounds2 o)
theorem local_expansion_closure (o : Hypotheses) : PureShimura2.CharacterizationStatement :=
  local_expansion_closure_lemma o (canonical_heights_holds o) (local_expansion_estimate o)
theorem polynomial_root_approximation (o : Hypotheses) : PureShimura2.LinearGroup.PointMorphisms :=
  PureShimura2.LinearGroup.UniformStatement.pre_finiteness_statement_holds (local_expansion_closure o) (aux_generator_setup o)
theorem number_field_lie_input (o : Hypotheses) : PureShimura2.FunctionalTranscendence.DefiningMatrixHeightBound :=
  PureShimura2.FunctionalTranscendence.BoundedDomainChart.nat_mod2 (lie_structure_input o) (lie_complement_input o) (left_base_supplement_lie o) (optimal_subvariety_input2 o)
theorem number_field_lie_refined (o : Hypotheses) : PureShimura2.FunctionalTranscendence.BoundedWronskianPowerExpansion :=
  PureShimura2.FunctionalTranscendence.WronskianJacobian.bounded_wronskian_power_expansion (lie_structure_input o) (lie_complement_input o) (number_field_lie_input o)
theorem degree_generation_permutation (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.PeakingApproximationHypothesis :=
  PureShimura2.EntrywiseAnalyticAt.P.local_approx_holds (degree_structure_data o) (n_side_input o) (n_side_base o) (lie_structure_input o) (number_field_expansion_subring o) (canonical_heights_holds o)
theorem degree_n_side_bound (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.boundedFormsVanishAtCusps :=
  PureShimura2.EntrywiseAnalyticAt.Y.orbit_statement_holds (n_side_base o) (degree_structure_data o)
theorem degree_family_assembly (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.Y.FiniteCuspCover :=
  PureShimura2.EntrywiseAnalyticAt.Y.finite_cusp_cover_holds (preliminary_consequence2 o) (n_side_base o) (canonical_heights_holds o) (frame_constant_input o) (prime_filtration_assembly o) (degree_structure_data o) (degree_height_comparison o) (degree_branch_bound o)
theorem finitely_generated_from_family (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover :=
  PureShimura2.EntrywiseAnalyticAt.Y.finitely_generated_of_cusp_cover (degree_family_assembly o)
theorem finitely_generated_scheme (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.stabilizes :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.boundedMeasurable_holds (scheme_setting_applied o) (primary_structure_input o) (valuation_input o) (finitely_generated_degree o)
theorem finitely_generated_scheme_refined (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.homogeneousCoordinateModelExists :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.coordinate_model_of_stabilization (scheme_setting_applied o) (finitely_generated_degree o) (finitely_generated_scheme o)
theorem finitely_generated_base_input (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.ThetaBaseWithDivisibleWeight :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.theta_base_of_structural_inputs (n_side_input o) (canonical_heights_holds o) (frame_from_lie_and_n o) (number_field_expansion_subring o) (number_field_lie_input o) (number_field_lie_refined o) (degree_height_comparison o) (degree_generation_permutation o) (side_factor_family o) (degree_n_side_bound o) (degree_assembly_consequence o) (finitely_generated_from_family o) (finitely_generated_scheme_refined o)
theorem finitely_generated_base (o : Hypotheses) : PureShimura2.ThetaBaseExistence :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.base_proof (finitely_generated_base_input o)
theorem approximation_flag_transfer (o : Hypotheses) : PureShimura2.LinearGroup.CorrespondencePreservesClosedSets :=
  PureShimura2.LinearGroup.UniformStatement.trace_height_bound (paired_flag_transfer o) (local_expansion_closure o) (aux_generator_setup o)
theorem step_index_lemma (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.TransferFromEqualityExpansion :=
  PureShimura2.HasLocalProductExpansion.stepIndex
theorem step_index_canonical (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ComponentBoundsTransfer :=
  step_index_lemma o (canonical_heights_holds o)
theorem slot_labels_bound (o : Hypotheses) : PureShimura2.LinearGroup.DiagonalAbsoluteValueEstimates :=
  PureShimura2.LinearGroup.UniformStatement.slotLabels (finitely_generated_base o) (local_expansion_closure o) (curve_valuation_ratio o) (frame_constant_input o) (prime_filtration_refinement o) (step_index_canonical o) (aux_generator_setup o)
theorem prime_filtration_number_field_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.FinalBranchFromInputs :=
  PureShimura2.FunctionalTranscendence.final_branch_from_inputs
theorem optimal_subvariety_auxiliary (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.ThetaRatioClosureStatement :=
  MixedShimura2.AnalyticUniformization.theta_ratio_closure
theorem number_field_degree_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.ZeroProductOnConnectedCover :=
  PureShimura2.FunctionalTranscendence.analytic_product_zero_dichotomy
theorem number_field_scheme_setting (o : Hypotheses) : PureShimura2.FunctionalTranscendence.ConnectedPrimeLocusLift :=
  PureShimura2.FunctionalTranscendence.connected_prime_locus_lift_holds (scheme_setting_applied o)
theorem number_field_left_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.CommutatorSpanFromKey :=
  PureShimura2.FunctionalTranscendence.commutator_span_proof
theorem lie_analytic_base (_o : Hypotheses) : Siegel2.AnalyticUniformization.hNeg :=
  Siegel2.AnalyticUniformization.place_extension
theorem lie_analytic_auxiliary (_o : Hypotheses) : Siegel2.AnalyticUniformization.MatrixInvDetDerivative :=
  Siegel2.AnalyticUniformization.matrix_inv_det_deriv_holds
theorem change_support_weight_bound2 (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.ChainReduction :=
  PureShimura2.FunctionalTranscendence.change_support_weight_bound
theorem lie_analytic_structure (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointPairs :=
  PureShimura2.FunctionalTranscendence.adjoint_pairs2
theorem lie_analytic_estimate (_o : Hypotheses) : Siegel2.AnalyticUniformization.IntegralLatticeBasisExists :=
  Siegel2.AnalyticUniformization.lattice_basis_proof
theorem number_field_weight_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.SubharmonicConstancy2 :=
  PureShimura2.FunctionalTranscendence.bounded_slope_constancy
theorem number_field_support_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.mainStatement :=
  PureShimura2.FunctionalTranscendence.critical_constancy
theorem left_intermediate_consequence2 (o : Hypotheses) : PureShimura2.FunctionalTranscendence.KeyVanishingStatement :=
  change_support_weight_bound2 o (lie_analytic_base o) (lie_analytic_structure o) (lie_analytic_estimate o) (number_field_weight_input o) (number_field_support_input o)
theorem number_field_left_consequence (o : Hypotheses) : PureShimura2.FunctionalTranscendence.CommutatorSpanStatement :=
  number_field_left_lemma o (lie_analytic_base o) (lie_analytic_auxiliary o) (left_intermediate_consequence2 o)
theorem number_field_reduction_lemma (o : Hypotheses) : PureShimura2.FunctionalTranscendence.ChartVariationFromInputs :=
  PureShimura2.FunctionalTranscendence.AdmissibleDiscs.reduction_main2 (lie_analytic_base o)
theorem lie_analytic_extra (_o : Hypotheses) : Siegel2.AnalyticUniformization.SchwarzPickUpperHalfPlane :=
  Siegel2.AnalyticUniformization.schwarz_pick_upper_half_plane_proof
theorem degree_lie_analytic (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.polynomialGrowthOfAnalyticDiscs :=
  PureShimura2.FunctionalTranscendence.BoundedDomainChart.exists_scalar_of_commute (lie_structure_input o) (lie_complement_input o) (optimal_subvariety_input2 o) (lie_analytic_extra o)
theorem number_field_reduction (o : Hypotheses) : PureShimura2.FunctionalTranscendence.ChartVariationExists :=
  number_field_reduction_lemma o (degree_lie_analytic o)
theorem degree_bounded_shear (o : Hypotheses) : PureShimura2.FunctionalTranscendence.CanonicalHeightBoundForInducedHom :=
  PureShimura2.FunctionalTranscendence.degree_le_of_bounded_shear (canonical_heights_holds o) (frame_lie_n_bound o) (number_field_left_consequence o) (number_field_reduction o)
theorem uniform_bounds_lemma (o : Hypotheses) : PureShimura2.FunctionalTranscendence.UniformBoundsFromInputs :=
  PureShimura2.FunctionalTranscendence.span_le2 (lie_structure_input o)
theorem optimal_subvariety_projection (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.NonvanishingLocusConnected :=
  MixedShimura2.AnalyticUniformization.P.nonvanishing_locus_preconnected
theorem uniform_bounds (o : Hypotheses) : PureShimura2.FunctionalTranscendence.UniformBounds2 :=
  uniform_bounds_lemma o (optimal_subvariety_projection o) (optimal_subvariety_auxiliary o) (number_field_lie_input o)
theorem prime_filtration_family (o : Hypotheses) : PureShimura2.PrimeFiltrationFamily :=
  prime_filtration_number_field_lemma o (number_field_expansion_subring o) (number_field_lie_input o) (optimal_subvariety_auxiliary o) (number_field_degree_input o) (number_field_scheme_setting o) (degree_bounded_shear o) (uniform_bounds o)
theorem prime_filtration_expansion (o : Hypotheses) : PureShimura2.F.GeneralPositionDensity :=
  PureShimura2.PrimeFiltrationFamily.generalPosition_of_inputs (canonical_heights_holds o) (frame_n_consequence o) (frame_constant_input o) (local_expansion_subring o) (prime_filtration_refinement o)
theorem width_factor_bound (o : Hypotheses) : PureShimura2.LinearGroup.ValuativeCertificate :=
  PureShimura2.LinearGroup.UniformStatement.widthFactor (frame_from_lie_and_n o) (frame_lie_n_bound o) (factorization_data_holds o) (aux_generator_setup o)
theorem approximation_filtration_bound (o : Hypotheses) : PureShimura2.LinearGroup.growthStatement :=
  PureShimura2.LinearGroup.UniformStatement.hPowerLower2 (finitely_generated_base o) (local_expansion_closure o) (prime_filtration_family o) (curve_valuation_ratio o) (frame_lie_n_bound o) (prime_filtration_expansion o) (local_product_expansion o) (aux_generator_setup o) (approximation_flag_transfer o) (slot_labels_bound o) (width_factor_bound o)
theorem offdiag_height_bound (o : Hypotheses) : PureShimura2.LinearGroup.MinimalLieDomainGaloisTransport :=
  PureShimura2.LinearGroup.UniformStatement.height_bound_of_offdiag (finitely_generated_base o) (curve_valuation_ratio o) (frame_from_lie_and_n o) (frame_n_consequence o) (frame_lie_n_bound o) (frame_constant_input o) (prime_filtration_refinement o) (factorization_data_holds o) (aux_generator_field o) (aux_generator_setup o) (approximation_flag_transfer o) (slot_labels_bound o) (approximation_filtration_bound o)
theorem aux_generator_final_lemma (_o : Hypotheses) : PureShimura2.LinearGroup.InertiaFinitenessReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.galois_reduction_assembly
theorem aux_generator_count (_o : Hypotheses) : PureShimura2.LinearGroup.Transfer4 :=
  PureShimura2.LinearGroup.hIgnore
theorem iterated_contraction (_o : Hypotheses) : PureShimura2.LinearGroup.BoundedSymplecticDiagonalization :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.exists_iterated_contraction
theorem aux_submodule_input (_o : Hypotheses) : PureShimura2.LinearGroup.ProductDatumExists :=
  PureShimura2.LinearGroup.isChartPlace.posDef_succ_smul_sub_of_form_le
theorem integer_log_height (o : Hypotheses) : PureShimura2.LinearGroup.productCompat :=
  PureShimura2.LinearGroup.isChartPlace.integerLogHeight (n_side_input o) (canonical_heights_holds o)
theorem submodule_system_height (o : Hypotheses) : PureShimura2.LinearGroup.BoundedEntries :=
  PureShimura2.LinearGroup.SubmoduleModel.pm (integer_log_height o)
theorem aux_degree_approximation (o : Hypotheses) : PureShimura2.LinearGroup.ProductClosedSetsViaThetaProducts :=
  PureShimura2.LinearGroup.isChartPlace.product_theta_base_assembly (n_side_input o) (degree_structure_data o) (canonical_heights_holds o) (finitely_generated_base o) (local_expansion_closure o)
theorem size_bound (o : Hypotheses) : PureShimura2.LinearGroup.hasSizeBound :=
  PureShimura2.LinearGroup.SubmoduleModel.componentInterval (aux_submodule_input o) (submodule_system_height o) (aux_degree_approximation o) (aux_generator_setup o)
theorem aux_reverse_input (_o : Hypotheses) : PureShimura2.LinearGroup.MatrixTransportAxioms :=
  PureShimura2.LinearGroup.pair_matching_compatibility
theorem aux_contraction_step (_o : Hypotheses) : PureShimura2.LinearGroup.LinearLeafMapIntoTarget :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.reduction_holds
theorem aux_graph_input (_o : Hypotheses) : PureShimura2.LinearGroup.ProductCompatibility3 :=
  PureShimura2.LinearGroup.isChartPlace.productCompatibility_holds
theorem eval_graph_closure (o : Hypotheses) : PureShimura2.LinearGroup.PairedLeafTransport :=
  PureShimura2.LinearGroup.SubmoduleModel.evalGraphClosure (aux_generator_setup o) (offdiag_height_bound o) (aux_contraction_step o) (aux_graph_input o)
theorem reverse_mul_eq_smul_one (_o : Hypotheses) : PureShimura2.LinearGroup.IsogenyImageLevelCompatibility :=
  PureShimura2.LinearGroup.SubmoduleModel.mul_eq_smul_one_of_reverse
theorem number_field_height_props (o : Hypotheses) : PureShimura2.LinearGroup.ProjectiveHeightLaws :=
  PureShimura2.LinearGroup.SubmoduleModel.height_properties_of_number_field_eq (aux_generator_setup o) (aux_reverse_input o) (iterated_contraction o) (aux_contraction_step o) (eval_graph_closure o) (reverse_mul_eq_smul_one o)
theorem rat_indicator_input (_o : Hypotheses) : PureShimura2.LinearGroup.RootMultiplicativeSeparation :=
  PureShimura2.LinearGroup.RootMultiplicativeCharacters.ratIndicator
theorem shift_overlap (o : Hypotheses) : PureShimura2.LinearGroup.SpecialPointFixingAutomorphism :=
  PureShimura2.LinearGroup.SpecialPointFixing.shiftOverlap (rat_indicator_input o)
theorem aux_reduction_consequence (o : Hypotheses) : PureShimura2.LinearGroup.ChartVariationExists :=
  PureShimura2.LinearGroup.CoordinateAgreement.reduction_main2 (aux_generator_setup o) (aux_generator_count o) (number_field_height_props o) (shift_overlap o)
theorem aux_lie_frame (o : Hypotheses) : PureShimura2.LinearGroup.WronskianNonvanishing :=
  PureShimura2.LinearGroup.Ab.finiteness_main (lie_structure_input o) (lie_complement_input o) (frame_from_lie_and_n o)
theorem aux_degree_frame (o : Hypotheses) : PureShimura2.LinearGroup.WronskianGaloisEquivariance :=
  PureShimura2.LinearGroup.FunctionalRelations.disjoint_center (n_side_input o) (frame_from_lie_and_n o) (degree_height_comparison o) (frame_degree_assembly o) (number_field_lie_input o) (number_field_lie_refined o) (aux_generator_setup o)
theorem certificate_boxes (o : Hypotheses) : PureShimura2.LinearGroup.SL :=
  PureShimura2.LinearGroup.Ab.certificateBoxes (lie_structure_input o) (lie_complement_input o) (degree_structure_data o) (number_field_expansion_subring o) (number_field_lie_input o) (reverse_mul_eq_smul_one o)
theorem aux_certificate_assembly (o : Hypotheses) : PureShimura2.LinearGroup.GaloisEquivarianceOfCharpoly :=
  PureShimura2.LinearGroup.Ab.jacobian_det_ne_zero_of_relations (degree_structure_data o) (number_field_expansion_subring o) (canonical_heights_holds o) (aux_generator_setup o) (aux_lie_frame o) (aux_degree_frame o) (certificate_boxes o)
theorem aux_certificate_consequence (o : Hypotheses) : PureShimura2.LinearGroup.GeneralFrobAndReductionSpec :=
  PureShimura2.LinearGroup.CoordinateAgreement.reduction_chain_assembly (aux_generator_setup o) (aux_generator_count o) (size_bound o) (number_field_height_props o) (shift_overlap o) (aux_certificate_assembly o)
theorem aux_generator_finiteness_frame (o : Hypotheses) : PureShimura2.F.InertiaFiniteness :=
  aux_generator_final_lemma o (aux_generator_setup o) (aux_generator_field o) (aux_generator_count o) (iterated_contraction o) (size_bound o) (aux_reduction_consequence o) (aux_certificate_consequence o)
theorem aux_generator_assembly (o : Hypotheses) : PureShimura2.GaloisTransportOfLieDomains :=
  aux_generator_assembly_lemma o (frame_from_lie_and_n o) (frame_n_consequence o) (frame_lie_n_bound o) (frame_lie_consequence o) (lie_pair_consequence o) (factorization_data_holds o) (aux_generator_setup o) (aux_generator_field o) (polynomial_root_approximation o) (offdiag_height_bound o) (aux_generator_finiteness_frame o)
theorem primary_structure_finiteness (o : Hypotheses) : PureShimura2.LevelThreeSpecialSetSpec :=
  aux_generator_finiteness o (base_frame_consequence o) (secondary_estimate_input o) (canonical_heights_holds o) (frame_lie_consequence o) (frame_constant_input o) (lie_pair_consequence o) (prime_filtration_find o) (prime_filtration_valuation o) (local_product_expansion o) (preliminary_consequence2 o) (curve_valuation_ratio o) (aux_generator_assembly o)
theorem degree_bridge_consequence (o : Hypotheses) : PureShimura2.UniformGenusBound :=
  PureShimura2.EntrywiseAnalyticAt.B.uniform_genus_bound_of_auxiliaries (degree_n_bridge_input o)
theorem slice_count_input (_o : Hypotheses) : PureShimura2.N.DefinabilityImpliesCounting :=
  PureShimura2.N.HeightCounting.count2
theorem count_input (_o : Hypotheses) : Siegel2.Count2.GermCountingHypothesis :=
  Siegel2.Count2.exists_related_germ_pair
theorem slice_lemma (_o : Hypotheses) : PureShimura2.N.LocalChartFromStructure :=
  PureShimura2.N.NilpotentOrbitSlice.slice
theorem n_side_slice (o : Hypotheses) : PureShimura2.N.LocalUnipotentChart :=
  slice_lemma o (n_side_input o) (n_side_base o) (n_side_composite o)
theorem row_schedule (_o : Hypotheses) : PureShimura2.N.spanCondition :=
  PureShimura2.N.ThetaExtension.rowSchedule
theorem n_side_schedule_aux (_o : Hypotheses) : PureShimura2.N.ThetaAnalyticContinuation :=
  PureShimura2.N.ThetaExtension.projection_bounds
theorem slice_count_consequence (o : Hypotheses) : PureShimura2.CountingImpliesAnalyticArc :=
  slice_count_input o (count_input o) (combined_primary_estimate o) (n_side_base o) (n_side_composite o) (n_side_slice o) (row_schedule o) (n_side_schedule_aux o)
theorem lie_analytic_succ (_o : Hypotheses) : Siegel2.AnalyticUniformization.hNPos4 :=
  Siegel2.AnalyticUniformization.noetherian_dimension_theory
theorem prelim_compactness_input (_o : Hypotheses) : Siegel2.HolomorphicTranscendenceDegreeRules :=
  Siegel2.AnalyticInputs2.holomorphic_trdeg_rules
theorem number_field_lie_succ (o : Hypotheses) : PureShimura2.FunctionalTranscendence.UniformizationFromInputs :=
  PureShimura2.FunctionalTranscendence.uniformization_from_inputs (lie_analytic_succ o) (prelim_compactness_input o)
theorem number_field_rank_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.NormalizedEvaluationBound :=
  PureShimura2.FunctionalTranscendence.normalized_evaluation_bound
theorem number_field_index_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.ImplicitDataFromFrame :=
  PureShimura2.FunctionalTranscendence.implicit_derivative_data_exists
theorem number_field_trace_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.SectionDataFromImplicit :=
  PureShimura2.FunctionalTranscendence.ray_agreement_data_exists
theorem number_field_norm_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.uniformLevelBound :=
  PureShimura2.FunctionalTranscendence.uniform_level_bound_holds
theorem number_field_top_bound (o : Hypotheses) : PureShimura2.FunctionalTranscendence.uniformFromCore :=
  PureShimura2.FunctionalTranscendence.top (frame_lie_n_bound o) (lie_structure_input o) (lie_complement_input o)
theorem number_field_expansion_reduction (o : Hypotheses) : PureShimura2.FunctionalTranscendence.AdmissibilityAlongDisc :=
  PureShimura2.FunctionalTranscendence.AdmissibleDiscs.admissibility_along_disc (number_field_expansion_subring o)
theorem number_field_orbit_lemma (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.FrameChartFromInputs :=
  PureShimura2.FunctionalTranscendence.frame_chart_exists
theorem lie_analytic_reduction (_o : Hypotheses) : Siegel2.AnalyticUniformization.hPos13 :=
  Siegel2.AnalyticUniformization.R.theta_translate_norm_bounds3
theorem degree_expansion_bound (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.existsEquivariantMatrixForm :=
  PureShimura2.EntrywiseAnalyticAt.P.equivariant_matrix_form_of_hyps (degree_structure_data o) (n_side_input o) (n_side_base o) (lie_structure_input o) (number_field_expansion_subring o) (canonical_heights_holds o)
theorem lie_analytic_component (_o : Hypotheses) : Siegel2.AnalyticUniformization.existsTranscendenceBasis :=
  Siegel2.AnalyticUniformization.transcendence_basis_exists
theorem lie_analytic_tangent (_o : Hypotheses) : Siegel2.AnalyticUniformization.existsSeparableSystem :=
  Siegel2.AnalyticUniformization.radical_polynomial_family_exists
theorem paired_row_product (_o : Hypotheses) : Siegel2.AnalyticUniformization.pairedRowProduct :=
  Siegel2.AnalyticUniformization.zariski_closure_fibre_lift_proof
theorem binary_field_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.BinaryField :=
  Siegel2.AnalyticUniformization.R.binaryField_holds
theorem number_field_cover_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.IntegralScalingHeightBound :=
  PureShimura2.FunctionalTranscendence.integral_scaling_height
theorem number_field_cover (o : Hypotheses) : PureShimura2.FunctionalTranscendence.SliceSubvarietyAndDimension :=
  PureShimura2.FunctionalTranscendence.exists_poly_eval_ne_zero (lie_analytic_component o) (lie_analytic_tangent o) (paired_row_product o) (binary_field_input o) (number_field_cover_input o)
theorem number_field_orbit (o : Hypotheses) : PureShimura2.FunctionalTranscendence.FrameChartExistence :=
  number_field_orbit_lemma o (lie_analytic_base o) (lie_analytic_auxiliary o) (lie_analytic_reduction o) (n_side_input o) (n_side_base o) (degree_expansion_bound o) (number_field_lie_input o) (number_field_lie_refined o) (number_field_cover o)
theorem lie_analytic_bound (o : Hypotheses) : PureShimura2.AnalyticUniformization :=
  number_field_lie_succ o (number_field_expansion_subring o) (number_field_rank_input o) (number_field_index_input o) (number_field_trace_input o) (number_field_norm_input o) (degree_bounded_shear o) (number_field_top_bound o) (number_field_expansion_reduction o) (uniform_bounds o) (number_field_orbit o)
theorem compactness_base_input (_o : Hypotheses) : Siegel2.existsUnitJacobianMinor :=
  Siegel2.AnalyticInputs2.polynomial_relations_of_derivations
theorem compactness_consequence (o : Hypotheses) : Siegel2.TranscendenceBoundFromTangentKernel :=
  Siegel2.AnalyticInputs2.tangent_kernel_trdeg_bound (compactness_base_input o) (prelim_compactness_input o)
theorem neg_step_main (o : Hypotheses) : PureShimura2.F.HeightSizeComparisons :=
  PureShimura2.negStep.zilber_pink_main (compactness_consequence o) (frame_from_lie_and_n o) (frame_n_consequence o) (n_side_input o) (n_side_base o)
theorem neg_step_reduction (o : Hypotheses) : PureShimura2.F.hMulLe17 :=
  PureShimura2.negStep.special_closure_of_analytic_curve (frame_from_lie_and_n o) (frame_lie_consequence o) (n_side_input o) (n_side_base o) (curve_valuation_ratio o) (lie_analytic_bound o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (succ_step_input o) (prime_filtration_valuation o) (neg_step_main o)
theorem neg_step_consequence (o : Hypotheses) : PureShimura2.AdaptedValuationEstimates :=
  PureShimura2.negStep.main_of_inputs10 (frame_from_lie_and_n o) (frame_n_consequence o) (frame_lie_consequence o) (curve_valuation_ratio o) (preliminary_consequence2 o) (degree_bridge_consequence o) (reduction_transfer o) (slice_count_consequence o) (prime_filtration_valuation o) (neg_step_reduction o)
theorem int_step_lemma (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.mixedShimuraReduction :=
  PureShimura2.HasLocalProductExpansion.intStep
theorem succ_step_derived (o : Hypotheses) : Siegel2.F.ApproximateQuadraticFormPrinciple :=
  Siegel2.F.special_defect_principle (succ_step_input o)
theorem succ_step_refined (o : Hypotheses) : Siegel2.F.QuotientByGroupTransfer :=
  Siegel2.F.invariant_closed_structure_transfer (succ_step_input o)
theorem left_supplement_lemma (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AnalyticClosedComparisonImplication :=
  PureShimura2.HasLocalProductExpansion.left_supplement_of_base
theorem left_base_supplement2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AnalyticFrameCoordinates :=
  left_supplement_lemma o (canonical_heights_holds o) (local_expansion_basis o) (local_product_expansion o)
theorem coordinate_selection_bound (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HomogeneousComparisonImplication :=
  PureShimura2.HasLocalProductExpansion.height_bound_of_coordinate_selection
theorem local_pairing_lemma (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.BoundedRepresentativesImplication :=
  PureShimura2.HasLocalProductExpansion.localPairing
theorem local_valuation_lemma (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.TranscendenceBoundImplication :=
  PureShimura2.HasLocalProductExpansion.exists_lift_embedding
theorem local_valuation_bound (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.WeakSpecialTranscendenceBound :=
  local_valuation_lemma o (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (frame_from_lie_and_n o) (curve_valuation_ratio o)
theorem integer_expansion_lemma (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.IntegralityOverThetaRing :=
  PureShimura2.HasLocalProductExpansion.int
theorem integer_expansion_bound (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AlgebraicRelationProperty :=
  integer_expansion_lemma o (canonical_heights_holds o) (local_product_expansion o) (numerical_bounds2 o)
theorem local_expansion_auxiliary (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.IntegralExtensionPreservesRank :=
  PureShimura2.HasLocalProductExpansion.monic_relation_dim_transfer
theorem local_pairing_bound (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.boundedRepresentatives :=
  local_pairing_lemma o (scheme_setting_applied o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_n_consequence o) (prime_filtration_refinement o) (step_index_canonical o) (local_expansion_subring o) (local_product_expansion o) (numerical_bounds2 o) (local_expansion_frame o) (coordinate_dependence_compare o) (local_valuation_bound o) (integer_expansion_bound o) (local_expansion_auxiliary o)
theorem coordinate_selection_consequence (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HomogeneousHeightComparison :=
  coordinate_selection_bound o (canonical_heights_holds o) (frame_from_lie_and_n o) (numerical_bounds2 o) (local_expansion_estimate o) (local_pairing_bound o)
theorem int_step_consequence (o : Hypotheses) : PureShimura2.ProjectiveTransfer :=
  (int_step_lemma o (succ_step_input o) (succ_step_derived o) (succ_step_refined o) (combined_primary_estimate o) (binary_polynomial_input o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_constant_input o) (curve_valuation_ratio o) (local_expansion_closure o) (step_index_canonical o) (local_product_expansion o) (local_expansion_estimate o) (left_base_supplement2 o) (coordinate_selection_consequence o)).2
theorem aux_branch_assembly_lemma (_o : Hypotheses) : PureShimura2.LinearGroup.uniformDescentFromAuxiliaryBounds :=
  PureShimura2.LinearGroup.CoordinateAgreement.uniform_descent_from_aux_bounds
theorem aux_contraction_base (_o : Hypotheses) : PureShimura2.LinearGroup.DominatingRationalVectorExists :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.exists_point5
theorem aux_contraction_main (_o : Hypotheses) : PureShimura2.LinearGroup.HeightSizeComparisons :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.zilber_pink_main
theorem aux_cover_input (_o : Hypotheses) : PureShimura2.LinearGroup.IntegralScalingHeightBound :=
  PureShimura2.LinearGroup.hCombined3
theorem aux_cover_assembly (o : Hypotheses) : PureShimura2.LinearGroup.SelfCorrespondencePreservesLeafSpace :=
  PureShimura2.LinearGroup.CoordinateAgreement.self_correspondence_preserves_leaves (aux_cover_input o) (frame_from_lie_and_n o) (aux_generator_setup o) (aux_generator_field o) (polynomial_root_approximation o) (offdiag_height_bound o)
theorem aux_reduction_step (o : Hypotheses) : PureShimura2.LinearGroup.hMulLe17 :=
  PureShimura2.LinearGroup.CoordinateAgreement.special_closure_of_analytic_curve (factorization_data_holds o) (aux_generator_setup o) (aux_generator_field o) (aux_generator_count o) (polynomial_root_approximation o) (offdiag_height_bound o) (size_bound o) (aux_reduction_consequence o) (aux_cover_assembly o)
theorem scale_chain (_o : Hypotheses) : PureShimura2.LinearGroup.BlockStatementFamily :=
  PureShimura2.LinearGroup.HeightBoundedSubspaces.scaleChain
theorem prelim_scaling_input (_o : Hypotheses) : Siegel2.WeightedSlTwoNormEstimate :=
  Siegel2.inverse_weighted_coercivity
theorem aux_scaling_consequence (o : Hypotheses) : PureShimura2.LinearGroup.IntertwinerEntryBound :=
  PureShimura2.LinearGroup.EffectiveHeightBounds4.standardProductBasis (prelim_scaling_input o) (prelim_reduction_hypothesis o) (prelim_reduction_input o)
theorem aux_reduction_contraction (o : Hypotheses) : PureShimura2.LinearGroup.hBetaLe5 :=
  PureShimura2.LinearGroup.EffectiveHeightBounds4.hEstimate13 (reduction_transfer o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_n_consequence o) (frame_lie_n_bound o) (frame_constant_input o) (iterated_contraction o) (scale_chain o) (aux_scaling_consequence o)
theorem paired_row_from_product (_o : Hypotheses) : ThetaMatrixArithmetic.pairedRowProduct :=
  MixedShimura2.PointedDifferentialAlgebra.paired_row_product_of_base_input
theorem orthogonal_zilber_pink (o : Hypotheses) : PureShimura2.LinearGroup.ValuationMatrixBounds :=
  PureShimura2.LinearGroup.CoordinateAgreement.zilber_pink_of_orthogonal_to_both (paired_row_from_product o)
theorem orthogonal_all_statements (o : Hypotheses) : PureShimura2.LinearGroup.StepDescentProperty :=
  PureShimura2.LinearGroup.CoordinateAgreement.all_statements_of_orthogonal_to_both (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_lie_n_bound o) (frame_constant_input o)
theorem aux_orthogonal_scaling (o : Hypotheses) : PureShimura2.LinearGroup.relationAxioms :=
  PureShimura2.LinearGroup.EffectiveHeightBounds4.both_finiteness_of_orthogonality (preliminary_consequence2 o) (reduction_transfer o) (canonical_heights_holds o) (frame_n_consequence o) (frame_constant_input o) (scale_chain o) (orthogonal_all_statements o)
theorem effective_companion_assembly (o : Hypotheses) : ZilberPinkReduction.UniformDimensionDescentAllSchemes :=
  ZilberPinkReduction.uniform_dimension_descent_all_schemes (aux_branch_assembly_lemma o) (preliminary_consequence2 o) (reduction_transfer o) (canonical_heights_holds o) (frame_constant_input o) (aux_generator_setup o) (aux_contraction_base o) (aux_contraction_main o) (aux_reduction_step o) (aux_reduction_contraction o) (orthogonal_zilber_pink o) (orthogonal_all_statements o) (aux_orthogonal_scaling o)
theorem aux_flag_lemma (_o : Hypotheses) : PureShimura2.LinearGroup.LevelThreeDescriptionReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.framework_assembly
theorem flag_transfer_auxiliary (_o : Hypotheses) : Siegel2.ThetaAndLieBounds.ValuationBoundStatement :=
  Siegel2.ThetaAndLieBounds.dyadic_theta_dependence2
theorem aux_flag_consequence (o : Hypotheses) : PureShimura2.TorsionBoundReduction :=
  aux_flag_lemma o (flag_transfer_auxiliary o) (prime_filtration_valuation o) (orthogonal_all_statements o)
theorem second_effective_companion2 (o : Hypotheses) : ZilberPinkReduction.ZilberPinkOfUniformBounds :=
  ZilberPinkReduction.zilber_pink_reduction_of_hypotheses (prelim_full_consequence o) (primary_structure_finiteness o) (neg_step_consequence o) (int_step_consequence o) (effective_companion_assembly o) (aux_flag_consequence o)
theorem lie_number_field_branch (o : Hypotheses) : PureShimura2.scaleFactor5.LocalChartsExist :=
  PureShimura2.scaleFactor5.Ab.local_charts_exist_of_realization (lie_structure_input o) (lie_complement_input o) (number_field_expansion_subring o)
theorem branch_assembly_input (o : Hypotheses) : PureShimura2.scaleFactor5.ChartThetaCompatibility :=
  (PureShimura2.scaleFactor5.charts_and_compatibility_of_hypotheses (base_frame_input o) (base_frame_consequence o) (degree_filtration_input o) (primary_structure_derived o) (prelim_scaling_input o) (prelim_reduction_hypothesis o) (prelim_reduction_input o) (lie_structure_input o) (lie_complement_input o) (n_side_input o) (n_side_base o) (n_side_composite o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_lie_n_bound o) (lie_pair_consequence o) (factorization_data_holds o) (prime_filtration_refinement o) (degree_structure_data o) (degree_height_comparison o) (degree_expansion_bound o) (finitely_generated_base_input o) (number_field_expansion_subring o) (number_field_lie_input o) (step_index_canonical o) (local_expansion_estimate o) (local_valuation_bound o) (preliminary_consequence2 o) (finitely_generated_base o) (prime_filtration_family o) (curve_valuation_ratio o)).2
theorem canonical_form (o : Hypotheses) : PureShimura2.scaleFactor5.GenusTransferExists :=
  PureShimura2.scaleFactor5.ChartAssembly.canon2 (lie_number_field_branch o) (branch_assembly_input o)
theorem rank_structure (o : Hypotheses) : ZilberPinkReduction.ThetaFamiliesExistForAllData :=
  ZilberPinkReduction.rankStructure (canonical_form o)
theorem sl2_height_input (_o : Hypotheses) : PureShimura2.H.FinalTheoremReduction :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.ht
theorem height_bridge (o : Hypotheses) : PureShimura2.H.FiniteSiegelCellCover :=
  PureShimura2.EntrywiseAnalyticAt.G.bound_of_adapted_basis_and_cusp (preliminary_consequence2 o) (degree_n_bridge_input o)
theorem g_side_frame (o : Hypotheses) : PureShimura2.G.AnalyticProjectionSections :=
  PureShimura2.AdjointCharts.analytic_charts_of_domain_properties (frame_from_lie_and_n o) (n_side_input o) (n_side_base o) (n_side_composite o)
theorem g_side_compactness (o : Hypotheses) : PureShimura2.G.TranscendenceDegreeComparison :=
  PureShimura2.AdjointCharts.arc_bound_of_chart_properties (prelim_compactness_input o) (n_side_input o) (n_side_base o)
theorem cover_base_input (_o : Hypotheses) : ThetaMatrixArithmetic.IntegralScalingHeightBound :=
  ThetaMatrixArithmetic.exists_integral_scaling_height_bound
theorem cover_scaling_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement :=
  Siegel2.uniformHeightOrSubspace.AnalyticRigidity.bounded_field_extension_holds (cover_base_input o)
theorem global_sections (o : Hypotheses) : MixedShimura2.Special2.GlobalSections2 :=
  MixedShimura2.Special2.projective_height_properties (cover_scaling_consequence o)
theorem optimal_subvariety_key (_o : Hypotheses) : MixedShimura2.Special2.K.LogJacobianHeightBound :=
  MixedShimura2.Special2.K.log_jacobian_height_bound
theorem optimal_subvariety_sections (o : Hypotheses) : MixedShimura2.Special2.DerivationHeightStatement :=
  MixedShimura2.Special2.K.ultrafilter_bound_of_log_jacobian (global_sections o) (optimal_subvariety_key o)
theorem optimal_subvariety_base (o : Hypotheses) : MixedShimura2.TaggedLimitProperty :=
  MixedShimura2.FieldDegreeStatement.generic_criterion_of_specs (base_frame_derived_bound o) (primary_structure_input o)
theorem lie_analytic_extension (_o : Hypotheses) : Siegel2.AnalyticUniformization.InverseFunctionTheorem2 :=
  Siegel2.AnalyticUniformization.inverse_function_theorem_proof
theorem key_consistency (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.galoisClosedDescent :=
  Siegel2.IsKeyConsistent.galois_fixed_locus_defined_over (base_frame_consequence o)
theorem ground_relation_x (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound :=
  Siegel2.ValuationGaloisDescent.x_of_ground_relation_and_m (base_frame_input o)
theorem ground_relation_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.FieldEnlargementBound :=
  Siegel2.ValuationGaloisDescent.evalRight
theorem atom_budget_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.H.ThetaRatioHeightBound S :=
  PureShimura2.Z.everyAtom.budget (S := S) (degree_structure_data o) (number_field_expansion_subring o) (side_factor_family o) (height_bridge o) (number_field_lie_input o) (number_field_lie_refined o) (degree_height_comparison o) (g_side_frame o) (g_side_compactness o) (lie_analytic_bound o) (number_field_height_props o) (size_bound o) (optimal_subvariety_sections o) (global_sections o) (optimal_subvariety_base o) (optimal_subvariety_input2 o) (degree_filtration_input o) (base_frame_consequence o) (prelim_compactness_input o) (lie_analytic_extension o) (key_consistency o) (ground_relation_x o) (ground_relation_input o) (paired_row_from_product o) (cover_base_input o)
theorem height_unit_input (_o : Hypotheses) : PureShimura2.H.SchemeConclusionFromPrimeFamilies :=
  PureShimura2.H.U.prime_sum_height_bound_proof
theorem height_unit_lemma (_o : Hypotheses) : PureShimura2.H.AuxReduction :=
  PureShimura2.H.U.final_assembly4
theorem atom_frobenius_input (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ModelWithNormalizedGenerator :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.main2
theorem horizontal_points (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.AuxiliaryElementExists :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.horizontalPoints
theorem atom_star (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.vanishingCriterion :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.star
theorem frobenius_degree_input (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.hMulBound6 :=
  Siegel2.FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.weight_polynomial_matrix_bound
theorem relation_condition4 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedSeminormKernelGenerators :=
  Siegel2.uniformHeightOrSubspace.I.rel (frobenius_degree_input o) (atom_star o)
theorem frobenius_filtration_input (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.uniformApprox :=
  Siegel2.FrobeniusProjectiveFiltration.integral_multiplier_exists
theorem frobenius_relation_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.valuationTransfer :=
  Siegel2.ValuationGaloisDescent.local_hull_descent_theorem (frobenius_filtration_input o)
theorem atom_filtration (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.MinpolyLiftBound :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.monic_relation_bound
theorem frobenius_atom_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds :=
  ((((((Siegel2.ValuationGaloisDescent.all).2).2).2).2).2).1 (atom_filtration o) (frobenius_degree_input o)
theorem base_frame_relation (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PrimeSumHeightBound :=
  (((((Siegel2.ValuationGaloisDescent.all).2).2).2).2).1 (base_frame_input o)
theorem prime_ideal_input (_o : Hypotheses) : PureShimura2.H.ExtendAutomorphismMatchingValuation :=
  PureShimura2.H.IsNoetherNormal.exists_aut_extending_agreement
theorem shift_lemma_input (_o : Hypotheses) : PureShimura2.H.GaloisConjugationStatement :=
  PureShimura2.H.ThetaGaloisAction.theta_values_galois_transform
theorem height_unit_base (o : Hypotheses) : PureShimura2.H.GeneratedFieldDegreeBound :=
  PureShimura2.H.U.hs2 (shift_lemma_input o) (base_frame_input o)
theorem height_estimate_lemma (_o : Hypotheses) : PureShimura2.H.MainReduction10 :=
  PureShimura2.H.E.level_bound
theorem sl2_triple_input (_o : Hypotheses) : PureShimura2.FinitenessEstimates.MainAssemblyReduction :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.main_assembly_holds
theorem number_field_sl2_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.recursive_bound_spec :=
  PureShimura2.FunctionalTranscendence.imported_hodge_input
theorem joint_assembly_lemma (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ParameterSelectionReduction :=
  Siegel2.uniformHeightOrSubspace.expansion_bound
theorem additional_joint_input2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.OrderDiscriminantBound :=
  Siegel2.uniformHeightOrSubspace.generic_root_count_bound
theorem sector_and_auxiliary_inputs2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TorsionReductionRigidity :=
  Siegel2.uniformHeightOrSubspace.IntegerRelationBound.sector_and_auxiliary_inputs
theorem upper_companion3 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.uniformDimensionWitnessBound :=
  Siegel2.FrobeniusInputs.polynomial_coeff_estimate
theorem joint_final_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SmallParameterNonvanishing :=
  Siegel2.uniformHeightOrSubspace.nonvanishing_near_int_point
theorem joint_approximation (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UniformStatement :=
  joint_assembly_lemma o (additional_joint_input2 o) (sector_and_auxiliary_inputs2 o) (upper_companion3 o) (joint_final_input o)
theorem bool_indicator (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.InducedHomFamilyExists :=
  Siegel2.uniformHeightOrSubspace.AlgIndepDensity.indicator2
theorem sl2_height_bound (_o : Hypotheses) : PureShimura2.H.AnalyticDiscDistortionBound :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.comparisonBound_scale
theorem sl2_weight_input (_o : Hypotheses) : PureShimura2.FinitenessEstimates.AnalyticDiscChainCover :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.chartWithDiscriminant_holds
theorem mono_element (_o : Hypotheses) : PureShimura2.FinitenessEstimates.algebraicPeriodicity :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.monoElt
theorem sl2_eigen_input (_o : Hypotheses) : PureShimura2.FinitenessEstimates.heightComparison3 :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.gram_bound_holds
theorem sl2_assembly_lemma (_o : Hypotheses) : PureShimura2.FinitenessEstimates.periodicCurveChain :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.periodStatement
theorem sl2_kernel_input (_o : Hypotheses) : PureShimura2.FinitenessEstimates.PolyGrowthCongruentIsUnipotent :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.unique_up_to_congruence
theorem sl2_assembly (o : Hypotheses) : PureShimura2.FinitenessEstimates.periodicCurveStatement :=
  sl2_assembly_lemma o (canonical_heights_holds o) (number_field_expansion_subring o) (sl2_height_bound o) (sl2_eigen_input o) (sl2_kernel_input o)
theorem weighted_column_blocks (o : Hypotheses) : PureShimura2.FinitenessEstimates.mainChain :=
  PureShimura2.FinitenessEstimates.VariationPullback.weightedColumnBlocks (lie_analytic_base o) (lie_analytic_auxiliary o) (number_field_reduction o)
theorem prime_ideal_degree_bound (o : Hypotheses) : PureShimura2.H.ConnectedCoverTranscendence :=
  PureShimura2.H.IsNoetherNormal.assembly_of_height_inputs (canonical_heights_holds o) (frame_lie_n_bound o) (number_field_expansion_subring o) (number_field_left_consequence o) (number_field_reduction o)
theorem sl2_column_consequence (o : Hypotheses) : PureShimura2.FinitenessEstimates.GradedFamilyAuxiliaryData :=
  weighted_column_blocks o (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_lie_n_bound o) (frame_constant_input o) (factorization_data_holds o) (number_field_expansion_subring o) (degree_lie_analytic o) (left_intermediate_consequence2 o) (prime_ideal_degree_bound o)
theorem sl2_auxiliary (_o : Hypotheses) : PureShimura2.FinitenessEstimates.QuadraticFieldExtensionBound :=
  PureShimura2.FinitenessEstimates.level_bound_of_sub_lemmas
theorem growth_placement_height (_o : Hypotheses) : PureShimura2.FinitenessEstimates.SpanCongruenceBound :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.height_bound_of_growth_and_placement
theorem common_shared_consequence2 (o : Hypotheses) : PureShimura2.FinitenessEstimates.BoundedInvariantProjector :=
  PureShimura2.FinitenessEstimates.Ab.consequence_of_common_and_shared (canonical_heights_holds o)
theorem sl2_common_lemma (_o : Hypotheses) : PureShimura2.FinitenessEstimates.CoreDichotomyReduction :=
  PureShimura2.FinitenessEstimates.Ab.main_assembly2
theorem sl2_common_input (_o : Hypotheses) : PureShimura2.FinitenessEstimates.LatticeCommutantBound :=
  PureShimura2.FinitenessEstimates.Ab.polyBounded_stabilizer_main
theorem sl2_common_bound (o : Hypotheses) : PureShimura2.FinitenessEstimates.periodBound :=
  sl2_common_lemma o (canonical_heights_holds o) (sl2_eigen_input o) (sl2_kernel_input o) (growth_placement_height o) (sl2_common_input o)
theorem sl2_defect_lemma (_o : Hypotheses) : PureShimura2.FinitenessEstimates.LieEnvelopeReduction :=
  PureShimura2.FinitenessEstimates.Ab.lieEnvelopeReduction_holds
theorem defect_ideal (_o : Hypotheses) : PureShimura2.H.LatticeIndexBound :=
  PureShimura2.H.GradingEigenBounds.defectIdeal
theorem sl2_defect_consequence (o : Hypotheses) : PureShimura2.FinitenessEstimates.LieEnvelopeDimensionCondition :=
  sl2_defect_lemma o (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_n_consequence o) (frame_lie_n_bound o) (frame_lie_consequence o) (common_shared_consequence2 o) (defect_ideal o)
theorem sl2_n_lemma (_o : Hypotheses) : PureShimura2.FinitenessEstimates.boundedPrimeChain :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.selectCoordinateBlock
theorem sl2_n_side (o : Hypotheses) : PureShimura2.FinitenessEstimates.BoundedFrobeniusPrime :=
  sl2_n_lemma o (sl2_height_bound o) (sl2_eigen_input o)
theorem sl2_gram_lemma (_o : Hypotheses) : PureShimura2.FinitenessEstimates.ReductionToMain :=
  PureShimura2.FinitenessEstimates.Ab.hNormSmul
theorem joint_gram_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ThreeCirclesBound :=
  Siegel2.uniformHeightOrSubspace.hScaledBound
theorem sl2_number_field_side (o : Hypotheses) : PureShimura2.FinitenessEstimates.gramFH2 :=
  PureShimura2.FinitenessEstimates.Ab.exists_point_coord (number_field_expansion_subring o) (n_side_input o) (n_side_base o)
theorem sl2_min_gram_lemma (_o : Hypotheses) : PureShimura2.FinitenessEstimates.VanishingReduction :=
  PureShimura2.FinitenessEstimates.Ab.vanishingReduction2
theorem block_min_gram (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LatticeSpanDenominatorBound :=
  Siegel2.uniformHeightOrSubspace.blockMinGram
theorem sl2_min_gram_bound (o : Hypotheses) : PureShimura2.FinitenessEstimates.VanishingPropagation :=
  sl2_min_gram_lemma o (canonical_heights_holds o) (block_min_gram o) (growth_placement_height o)
theorem sl2_gram_consequence (o : Hypotheses) : PureShimura2.FinitenessEstimates.MainReduction3 :=
  sl2_gram_lemma o (frame_from_lie_and_n o) (joint_gram_input o) (sl2_eigen_input o) (sl2_n_side o) (common_shared_consequence2 o) (sl2_number_field_side o) (sl2_min_gram_bound o)
theorem height_sl2_consequence (o : Hypotheses) : PureShimura2.H.FinitenessStatement2 :=
  sl2_triple_input o (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_constant_input o) (number_field_sl2_input o) (joint_approximation o) (bool_indicator o) (sl2_height_bound o) (sl2_weight_input o) (mono_element o) (sl2_eigen_input o) (sl2_assembly o) (sl2_column_consequence o) (sl2_auxiliary o) (growth_placement_height o) (common_shared_consequence2 o) (sl2_common_bound o) (sl2_defect_consequence o) (sl2_n_side o) (sl2_gram_consequence o)
theorem lie_analytic_dvd_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.ArithmeticComputability :=
  Siegel2.AnalyticUniformization.analytic_implicit_root_proof
theorem number_field_cast_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.PointMapInjective :=
  PureShimura2.FunctionalTranscendence.matched_implicit_function
theorem number_field_val_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.LevelFourPeriodicVectorsFixed :=
  PureShimura2.FunctionalTranscendence.component_cover
theorem box_aux_index_ext (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ResiduePowerLifting :=
  Siegel2.FrobeniusProjectiveFiltration.BoxAuxIndex.ext
theorem key_consistent_height (o : Hypotheses) : PureShimura2.H.ThetaEquations :=
  PureShimura2.H.U.exists_polynomial_simple_root (key_consistency o)
theorem mul_s2_condition (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.hErrorNonneg2 :=
  Siegel2.FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.hStep16
theorem additional_joint_input_proof2 (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.OrderDiscriminantBound :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.additional_joint_input_proof
theorem paired_row_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedDefiningMatrices :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.frameEquations (mul_s2_condition o) (atom_filtration o) (additional_joint_input_proof2 o)
theorem frobenius_global_sections (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.GlobalSections2 :=
  Siegel2.FrobeniusProjectiveFiltration.BoxAuxIndex.projective_height_properties
theorem paired_row_sections (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedRationalInteriorBall :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.exists_finite_valuation_conditions (frobenius_global_sections o)
theorem cast_val_dvd (o : Hypotheses) : PureShimura2.H.PeriodRepresentationOfChartBounds :=
  PureShimura2.H.E.cast_val_of_dvd (number_field_expansion_subring o) (uniform_bounds o) (lie_analytic_dvd_input o) (number_field_cast_input o) (number_field_val_input o) (frobenius_degree_input o) (box_aux_index_ext o) (key_consistent_height o) (relation_condition4 o) (paired_row_consequence o) (paired_row_sections o)
theorem approximation_base_input (_o : Hypotheses) : ThetaMatrixArithmetic.PointMorphisms :=
  ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts
theorem binary_field (o : Hypotheses) : ThetaMatrixArithmetic.BinaryField :=
  ThetaMatrixArithmetic.norm_lower_bound_of_conjugate_bounds (approximation_base_input o)
theorem atom_side_factor (o : Hypotheses) : PureShimura2.H.ThetaRatioExponentialBounds :=
  PureShimura2.Z.everyAtom.theta_size_bound (degree_structure_data o) (number_field_expansion_subring o) (side_factor_family o)
theorem zero_add_shift_mixed (o : Hypotheses) : PureShimura2.H.growthProp :=
  PureShimura2.H.ThetaGaloisAction.zero_add_shift_eq_mixed_add_zero (atom_side_factor o)
theorem height_shift_estimate (o : Hypotheses) : PureShimura2.H.sourceThreeBounds :=
  PureShimura2.H.E.admissible_of_index (frobenius_degree_input o) (atom_filtration o) (binary_field o) (zero_add_shift_mixed o)
theorem coordinate_selection_height (o : Hypotheses) : PureShimura2.H.HomogeneousHeightComparison :=
  PureShimura2.H.E.height_bound_of_coordinate_selection (number_field_degree_input o) (local_product_expansion o) (box_aux_index_ext o) (scheme_setting_applied o) (degree_filtration_input o)
theorem pair_height_input (_o : Hypotheses) : PureShimura2.H.PrimeAvoidanceFiniteness :=
  PureShimura2.H.AuxiliaryAlgebra.noether_normalization2
theorem pair_height_consequence (o : Hypotheses) : PureShimura2.H.residueSeparationFromInputs :=
  PureShimura2.H.SpecializationSeparation.linear_combination_not_torsion (pair_height_input o)
theorem frame_degree_height (o : Hypotheses) : PureShimura2.H.SlotPermutationRigidity :=
  PureShimura2.H.ConjugateThetaCoordinates.card_ringHom_le_finrank2 (base_frame_consequence o) (degree_height_comparison o)
theorem combined_polynomial_bound (_o : Hypotheses) : PureShimura2.H.PolynomialGrowthBound2 :=
  PureShimura2.H.EffectiveNullstellensatz4.bound_of_combined_polynomial_families
theorem combined_height_bound (o : Hypotheses) : PureShimura2.H.explicitStabilizerConstants :=
  pair_height_consequence o (key_consistent_height o) (frame_degree_height o) (combined_polynomial_bound o)
theorem height_unit_combined (o : Hypotheses) : PureShimura2.H.AuxiliaryVanishing :=
  PureShimura2.H.U.generated_field_separation_holds (shift_lemma_input o) (base_frame_input o) (combined_height_bound o)
theorem joint_index_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder :=
  Siegel2.uniformHeightOrSubspace.I.exists_growth_exponent
theorem ultralimit_filtration (o : Hypotheses) : PureShimura2.H.TaggedLimitProperty :=
  PureShimura2.H.E.ultralimitFiltration (local_product_expansion o) (zero_add_shift_mixed o) (joint_index_input o)
theorem joint_expansion_height (o : Hypotheses) : PureShimura2.H.TranslationBoundsAndSubmoduleCriterion :=
  PureShimura2.H.E.main_step (local_product_expansion o) (joint_index_input o)
theorem rescale_unit (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.EmbeddingValuationEquidistribution :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.rescaleUnit
theorem joint_rescale_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GenericPointWithCuspValuation :=
  Siegel2.uniformHeightOrSubspace.I.exists_generic_valuation_point
theorem level_four_left_common (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.IndexBoundStatement :=
  Siegel2.uniformHeightOrSubspace.left_common_of_level_four_rigidity
theorem rounded_average (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.QuotientDensityBound :=
  Siegel2.uniformHeightOrSubspace.I.exists_rounded_average (level_four_left_common o)
theorem joint_rounding_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UnionDensityBound :=
  Siegel2.uniformHeightOrSubspace.I.union_density_of_piece_bounds
theorem canonical_heights_height (o : Hypotheses) : PureShimura2.H.CanonicalHeights2 :=
  height_estimate_lemma o (height_sl2_consequence o) (cast_val_dvd o) (height_shift_estimate o) (height_unit_base o) (coordinate_selection_height o) (height_unit_combined o) (ultralimit_filtration o) (joint_expansion_height o) (rescale_unit o) (joint_index_input o) (joint_rescale_input o) (rounded_average o) (joint_rounding_input o) (number_field_sl2_input o)
theorem height_unit_assembly (o : Hypotheses) : PureShimura2.H.SchemeClassFromZeroBound :=
  height_unit_lemma o (atom_frobenius_input o) (horizontal_points o) (atom_star o) (relation_condition4 o) (frobenius_relation_consequence o) (frobenius_atom_consequence o) (base_frame_relation o) (prime_ideal_input o) (height_unit_base o) (canonical_heights_height o)
theorem residue_subspace_lemma (_o : Hypotheses) : PureShimura2.H.inertiaPrimeFamilyFromInputs :=
  PureShimura2.H.U.main_of_theta
theorem integral_conjugate (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CartanConjugacy :=
  Siegel2.ValuationGaloisDescent.exists_integral_conjugate (base_frame_input o)
theorem residue_subspace_true (o : Hypotheses) : PureShimura2.H.ResidueSubspaceFamily true :=
  residue_subspace_lemma o (shift_lemma_input o) (combined_height_bound o) (integral_conjugate o) (cover_scaling_consequence o)
theorem residue_subspace_false_lemma (_o : Hypotheses) : PureShimura2.H.otherPrimeFamilyFromInputs :=
  PureShimura2.H.U.other_prime_family
theorem prime_ideal_auxiliary (_o : Hypotheses) : PureShimura2.H.TowerCompletionExists :=
  PureShimura2.H.IsNoetherNormal.statement_holds
theorem residue_assembly_lemma (_o : Hypotheses) : PureShimura2.H.ValuationSeparationAssembly :=
  PureShimura2.H.LocalExpansionGalois.jacobson_etale_lifts_localize
theorem pair_model_property (_o : Hypotheses) : PureShimura2.H.KummerInertiaRootGeneration :=
  PureShimura2.H.AuxiliaryAlgebra.pairModel_property
theorem prime_ideal_bound (_o : Hypotheses) : PureShimura2.H.DifferenceCoefficientValuationBound :=
  PureShimura2.H.IsNoetherNormal.factorial_coeff_valuation_small
theorem prime_ideal_n_side (_o : Hypotheses) : PureShimura2.N.InertiaAutomorphismRoot :=
  PureShimura2.H.IsNoetherNormal.key_lemma_holds
theorem residue_assembly (o : Hypotheses) : PureShimura2.H.jacobsonEtaleLiftsUnderLocalization :=
  residue_assembly_lemma o (shift_lemma_input o) (frame_degree_height o) (combined_height_bound o) (prime_ideal_input o) (pair_model_property o) (prime_ideal_bound o) (prime_ideal_n_side o)
theorem joint_all_component (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedCommonFieldExtension :=
  ((((Siegel2.ValuationGaloisDescent.all).2).2).2).1
theorem residue_subspace_false (o : Hypotheses) : PureShimura2.H.ResidueSubspaceFamily false :=
  residue_subspace_false_lemma o (pair_height_input o) (key_consistent_height o) (prime_ideal_auxiliary o) (residue_assembly o) (joint_all_component o) (cover_scaling_consequence o)
theorem active_slot (_o : Hypotheses) : PureShimura2.H.CellCommutationForAllSchemes :=
  PureShimura2.H.CellCommutation.isActiveSlot
theorem aux_final_lemma (_o : Hypotheses) : PureShimura2.LinearGroup.PositiveFormRigidityReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.chart_reduction_assembly
theorem aux_final_consequence (o : Hypotheses) : PureShimura2.StabilizerFixesCentralizerModLevel :=
  aux_final_lemma o (aux_cover_input o) (aux_generator_setup o) (aux_generator_count o) (iterated_contraction o) (size_bound o) (aux_reduction_consequence o)
theorem scheme_height_lemma (_o : Hypotheses) : PureShimura2.heightSubmodule.mainImplication :=
  PureShimura2.heightSubmodule.ValuationConjugation.block_statements_of_torsion_inputs
theorem three_term_distinct_bound (o : Hypotheses) : PureShimura2.H.levelBoundFromInputs :=
  PureShimura2.H.LevelBoundAlgebraic.level_bound_of_automorphisms_and_theta_base (base_frame_input o) (canonical_heights_holds o) (finitely_generated_base o)
theorem number_field_extra_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.IdentityPrincipleOnCover :=
  PureShimura2.FunctionalTranscendence.imported_height_input
theorem lie_number_field_compat (o : Hypotheses) : PureShimura2.H.SubvarietyAssembly.SubvarietyIrreducibleCore :=
  PureShimura2.H.SubvarietyAssembly.subvariety_core_of_inputs (lie_analytic_base o) (lie_analytic_auxiliary o) (left_intermediate_consequence2 o) (number_field_reduction o) (number_field_expansion_subring o) (number_field_lie_input o) (optimal_subvariety_auxiliary o) (number_field_extra_input o) (number_field_degree_input o) (number_field_scheme_setting o) (degree_bounded_shear o) (uniform_bounds o)
theorem compat_valuation_bound (o : Hypotheses) : PureShimura2.H.OrbitDensityOnSubvarieties :=
  PureShimura2.H.SubvarietyAssembly.main_of_subvariety_core (n_side_input o) (frame_n_consequence o) (curve_valuation_ratio o) (prime_filtration_refinement o) (lie_number_field_compat o)
theorem three_term_consequence (o : Hypotheses) : PureShimura2.H.uniformLevelBound :=
  three_term_distinct_bound o (lie_structure_input o) (lie_complement_input o) (n_side_input o) (n_side_base o) (compat_valuation_bound o)
theorem torsion_condition2 (o : Hypotheses) : PureShimura2.H.ConditionalRationalTorsionBound :=
  PureShimura2.H.SpecialPointTorsion.tor (base_frame_input o)
theorem paired_common_condition3 (_o : Hypotheses) : PureShimura2.H.LargePrimeDividesPolyValue :=
  PureShimura2.H.AuxiliaryAlgebra.paired_common_condition_proof
theorem torsion_pair_consequence (o : Hypotheses) : PureShimura2.heightSubmodule.scaledIntegralityTransitivity :=
  PureShimura2.heightSubmodule.SpecialPointStabilizer.algebraic_of_fiber_relation (torsion_condition2 o) (paired_common_condition3 o)
theorem contraction_factorization (o : Hypotheses) : PureShimura2.heightSubmodule.FiniteCosetRepresentatives :=
  PureShimura2.heightSubmodule.E.exists_coset_representatives4 (iterated_contraction o) (factorization_data_holds o)
theorem scheme_expansion_input (_o : Hypotheses) : PureShimura2.heightSubmodule.BoundedLocalDataPrimes :=
  PureShimura2.heightSubmodule.E.main_theorem8
theorem shifted_step (_o : Hypotheses) : PureShimura2.heightSubmodule.WitnessOfCongruenceData :=
  PureShimura2.heightSubmodule.E.component2
theorem level_product (o : Hypotheses) : PureShimura2.heightSubmodule.ExistsWronskianGaloisScalar :=
  PureShimura2.heightSubmodule.P.levelProduct (base_frame_consequence o) (lie_structure_input o) (lie_complement_input o) (degree_structure_data o) (canonical_heights_holds o) (frame_from_lie_and_n o) (number_field_lie_refined o) (aux_lie_frame o) (aux_degree_frame o) (certificate_boxes o)
theorem certificate_level_bound (o : Hypotheses) : PureShimura2.heightSubmodule.TwistedWronskianAutomorphy :=
  PureShimura2.heightSubmodule.P.bounded_growth (lie_structure_input o) (lie_complement_input o) (degree_structure_data o) (canonical_heights_holds o) (number_field_lie_refined o) (certificate_boxes o)
theorem aux_sector_bound (o : Hypotheses) : PureShimura2.heightSubmodule.TorsionReductionRigidity :=
  PureShimura2.heightSubmodule.Q.twisted_wronskian_coset_rigidity (degree_structure_data o) (aux_lie_frame o) (iterated_contraction o)
theorem joint_consequence_lemma (_o : Hypotheses) : PureShimura2.heightSubmodule.AnnihilatingPolyAssembly :=
  PureShimura2.heightSubmodule.E.joint_consequence_of_inputs
theorem scheme_root_input (_o : Hypotheses) : PureShimura2.heightSubmodule.HomogeneousZeroEstimate :=
  PureShimura2.heightSubmodule.ExpansionCoefficientBounds.homogeneous_zero_estimate
theorem scheme_contraction_input (_o : Hypotheses) : PureShimura2.heightSubmodule.HeightBoundedSubspaces :=
  PureShimura2.heightSubmodule.encodedChartWitness.trace_bound_theorem
theorem degree_scheme_input (o : Hypotheses) : PureShimura2.heightSubmodule.AuxiliaryPolynomialExistence4 :=
  PureShimura2.heightSubmodule.Q.exists_weighted_orbit_polynomial (degree_structure_data o)
theorem degree_lie_scheme (o : Hypotheses) : PureShimura2.heightSubmodule.ExistsLocalDifferentialModel :=
  PureShimura2.heightSubmodule.Q.exists_local_differential_model (degree_structure_data o) (number_field_lie_input o)
theorem torsion_pair_auxiliary (o : Hypotheses) : PureShimura2.heightSubmodule.SpecialPointExpandingStabilizer :=
  PureShimura2.heightSubmodule.SpecialPointStabilizer.special_point_expanding_stabilizer (torsion_condition2 o) (paired_common_condition3 o)
theorem charpoly_root_norm_bound (_o : Hypotheses) : PureShimura2.heightSubmodule.SimultaneousDiagonalization :=
  PureShimura2.heightSubmodule.encodedChartWitness.norm_charpoly_root_le
theorem scheme_root_auxiliary (_o : Hypotheses) : PureShimura2.heightSubmodule.DifferentialJetSizeBound :=
  PureShimura2.heightSubmodule.ExpansionCoefficientBounds.differential_jet_size_bound
theorem scheme_root_extra (_o : Hypotheses) : PureShimura2.heightSubmodule.WronskianJetSizeBound :=
  PureShimura2.heightSubmodule.ExpansionCoefficientBounds.wronskian_jet_size_bound
theorem scheme_level_bound (o : Hypotheses) : PureShimura2.heightSubmodule.auxiliaryConstruction :=
  PureShimura2.heightSubmodule.P.matrix_point_norm_two_sided (base_frame_consequence o) (lie_structure_input o) (lie_complement_input o) (degree_structure_data o) (canonical_heights_holds o) (frame_from_lie_and_n o) (lie_pair_consequence o) (aux_generator_finiteness_frame o) (number_field_lie_refined o) (aux_lie_frame o) (aux_degree_frame o) (certificate_boxes o) (size_bound o) (number_field_height_props o) (degree_lie_scheme o) (torsion_pair_auxiliary o) (charpoly_root_norm_bound o) (scheme_root_auxiliary o) (scheme_root_extra o)
theorem joint_consequence2 (o : Hypotheses) : PureShimura2.heightSubmodule.DoubleCoverWithSmallBoundary :=
  joint_consequence_lemma o (n_side_input o) (canonical_heights_holds o) (frame_from_lie_and_n o) (frame_degree_assembly o) (degree_height_comparison o) (degree_structure_data o) (scheme_root_input o) (scheme_contraction_input o) (contraction_factorization o) (degree_scheme_input o) (certificate_level_bound o) (scheme_level_bound o)
theorem scheme_height_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.H.uniformCoordinateSystemBound S :=
  scheme_height_lemma o (canonical_heights_holds o) (lie_pair_consequence o) (number_field_expansion_subring o) (degree_structure_data o) (aux_generator_setup o) (size_bound o) (number_field_height_props o) (three_term_consequence o) (torsion_pair_consequence o) (contraction_factorization o) (scheme_expansion_input o) (shifted_step o) (level_product o) (certificate_level_bound o) (aux_sector_bound o) (joint_consequence2 o) S
theorem height_branch_assembly (o : Hypotheses) : ZilberPinkReduction.HeightBoundFromKernelLevel :=
  ZilberPinkReduction.hPowAux4 (sl2_height_input o) (fun S => (atom_budget_bound o S)) (height_unit_input o) (frame_from_lie_and_n o) (ground_relation_x o) (height_unit_assembly o) (residue_subspace_true o) (residue_subspace_false o) (active_slot o) (aux_generator_assembly o) (aux_final_consequence o) (fun S => (scheme_height_bound o S))
theorem all_branches_combined (o : Hypotheses) : ZilberPinkReduction.HeightSizeComparisons :=
  ZilberPinkReduction.zilber_pink_main (second_effective_companion2 o) (rank_structure o) (height_branch_assembly o)

theorem both : ZilberPinkReduction.HeightSizeComparisons := all_branches_combined ⟨⟩

theorem zilber_pink_main : (∀ S, PureShimura2.uniformKernelLevelBound S) → PureShimura2.ZilberPink2 := both
end ZilberPinkAssembly2
