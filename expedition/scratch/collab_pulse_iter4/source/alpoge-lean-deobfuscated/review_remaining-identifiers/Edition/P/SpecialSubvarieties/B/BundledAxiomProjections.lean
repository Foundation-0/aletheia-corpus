/- Reading edition
Defines one propositional bundle of assumptions and many projection lemmas, each
extracting a named statement (Lie algebra structure, heights, theta functions,
uniformization, counting) for later use.
-/

import P.Siegel.C.ConditionalResultsSummary
import P.Siegel.H.HolomorphicRegularityAlgebraicLocus
import P.Siegel.M.MultivariatePowerSeriesAnalyticity
import P.Siegel.R.RankOneIntegerConeDecomposition
import P.Siegel.C.CountingGermPairsFromMatrices
import P.Siegel.T.ThetaGaloisPropertySummary
import P.Siegel.C.ComplexReindexingOfIntegerPolynomials
import P.Siegel.V.ValuationsOverAlgebraicClosureExtensions
import P.Siegel.G.GaloisMatchingOfComplexEmbeddings
import P.Siegel.S.SpectralProjectionVanishing
import P.Siegel.C.CubicFactorIdentityProof
import P.Siegel.T.TorsionReductionRigidityProof
import P.Siegel.D.DensityBoundOverPartitionedUnions
import P.Siegel.I.IntegralAnalyticFunctionsOnHalfPlane
import P.Siegel.B.BoundedFieldExtensionProof
import P.Siegel.S.SurjectiveQuotientDensity
import P.Siegel.P.ParameterSelectionInequalities
import P.Siegel.I.IntegralGramDeterminantBounds
import P.Siegel.H.HarnackInequalityUpperHalfPlane
import P.Siegel.U.UpperHalfPlaneComparisonProof
import P.Siegel.T.TwoAdicPowerVanishing
import P.Siegel.S.SiegelQuadraticFormPolarization
import P.Siegel.S.ShortWordsAvoidingSubspaces
import P.Siegel.U.UnipotenceFromLinearGrowth
import P.Siegel.M.MatrixEntryBoundsAndChains
import P.Siegel.T.ThreeCirclesZeroDecay
import P.Siegel.N.NonvanishingNearIntegerPoints
import P.Siegel.A.AlgebraicallyIndependentPointsDense
import P.Siegel.N.NonexplicitPairingBoxLowerBound
import P.Siegel.A.AlgebraicIndependenceFromInjectiveDerivative
import P.Siegel.T.ThetaConeClosureAndHolomorphicCharts
import P.Siegel.G.GeneralPositionDensityOfDomains
import P.Siegel.M.MinimalLieDomainProperties
import P.Siegel.P.ProjectionCharacterizesSpecialDomain
import P.Siegel.D.DensityOfSpecialPointsInLoci
import P.Siegel.C.CountabilityOfSpecialPoints
import P.Siegel.E.ExistenceOfLevelStructures
import P.Siegel.F.FiniteSymplecticMapsBetweenReducedSets
import P.Siegel.A.AtypicalFrameworkInputWiring
import P.Siegel.I.IntegerPolynomialCoefficientBounds
import P.Siegel.A.AlgebraicityOfLieDomainOrbits
import P.Siegel.G.GaloisIntegralityFromConjugationAction
import P.AdditionalResults.F.FixedVectorsForLevelFourMatrices
import P.AdditionalResults.D.DerivationsOfPolynomialRelations
import P.AdditionalResults.C.ConsequenceOfSecondAuxiliaryIndex
import P.Siegel.M.ModularFormNormTransferReduction
import P.Siegel.M.ModularFormThetaPowerComparison
import P.Siegel.B.BoundedThetaZeroLocusClosure
import P.Siegel.T.ThetaLocusClosednessAssembly
import P.Siegel.M.ModularFinitenessTransferAssembly
import P.Siegel.A.AlgebraicThetaValuesAndFinalAssembly
import P.Siegel.S.SpecialOrbitDescriptionAtLevelThree
import P.Siegel.P.PolynomialAnalyticSlicePerturbations
import P.Siegel.T.TangentKernelTranscendenceBound
import P.Siegel.H.HolomorphicTranscendenceDegreeRules
import P.Siegel.S.SliceAndProjectionIdentities
import P.Siegel.A.AnalyticCurvesInSpecialSets
import P.Siegel.S.SpecialClosureDimensionInvariance
import P.Siegel.B.BoundedProjectionTensorsOnTranslates
import P.AdditionalResults.U.UniformGaussianThetaBound
import P.Siegel.T.ThetaSpecialSetAssembly
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples
import P.Siegel.C.ComplexAutomorphismToolkit
import P.Siegel.C.CountableSubfieldGenericPoints
import P.Siegel.P.PrimeIdealTranscendenceDegree
import P.Siegel.H.HomogenizationIdealCorrespondence
import P.Siegel.F.FieldOfDefinitionProperties
import P.Siegel.D.DimensionAsTranscendenceDegree
import P.Siegel.N.NoetherianClosedSetDimension
import P.Siegel.S.SpecialDefectPrinciple
import P.Siegel.D.DefiningIdealFieldDescent
import P.Siegel.G.GenericPointClosures
import P.Siegel.G.GaloisConjugatePointInvariance
import P.Siegel.S.SpecialBoundsOverFiniteFields
import P.Siegel.A.AlgebraicSpecialPointFiniteness
import P.Siegel.C.CountableAlgClosedSpecialization
import P.Siegel.G.GroupSaturationOfClosedSets
import P.AdditionalResults.G.GenericExtensionOfRingHomomorphisms
import P.Siegel.B.BoundedDegreeAlgebraicSpecialization
import P.Siegel.M.MainFinitenessAssembly
import P.Siegel.C.CorrespondenceTransferOfClosedSets
import P.Siegel.C.CoveringLiftProofs
import P.Siegel.S.SeparatedFiniteSetsAndRetraction
import P.Siegel.P.PowerSumHankelRootCount
import P.SpecialSubvarieties.H.HolomorphicProductZeroDivisors
import P.AdditionalResults.I.IntegralScalingAtHeightBound
import P.MixedShimura.S.SpecialCaseStatementBundle
import P.MixedShimura.C.CompatibleArithmeticActionsReduction
import P.MixedShimura.A.AlgebraicityAndSmallHeightGerms
import P.MixedShimura.B.BalancedExponentsAndCornerInvariance
import P.MixedShimura.U.UltrafilterTransferOfJacobianBounds
import P.MixedShimura.T.ThetaFieldIntegrality
import P.MixedShimura.W.WeightCompatibilityStatement
import P.MixedShimura.L.LogJacobianBoundFromPointEstimates
import P.MixedShimura.N.NormalizedProjectiveHeightProperties
import P.MixedShimura.T.ThetaMinorsAndHeightBounds
import P.MixedShimura.I.InertConjugatePlaceBounds
import P.MixedShimura.R.ReductionFromMonodromyStatement
import P.MixedShimura.S.SpanDivisibilityAndOrbitDivisibility
import P.MixedShimura.K.KroneckerPackingEquivalence
import P.MixedShimura.P.ParabolicElementDecomposition
import P.MixedShimura.D.DerivationsVanishOnRootsOfUnity
import P.MixedShimura.B.BoundedPointsAndLinePeriods
import P.MixedShimura.C.CoordinateContinuityAndMainAssembly
import P.MixedShimura.U.UniformisationCorollaries
import P.MixedShimura.L.LocalRingUnitFromValuations
import P.MixedShimura.S.ShearMatricesAndCongruenceApproximation
import P.MixedShimura.D.DuplicationHeightLowerBound
import P.MixedShimura.S.StageHypothesesAndLogHeightBounds
import P.MixedShimura.M.MainModelStatementsAssembly
import P.SpecialSubvarieties.S.SpecialThetaTransformationResults
import P.MixedShimura.P.PairedPeriodMatrixHeightBounds
import P.MixedShimura.F.FieldGrowthTransferProof
import P.MixedShimura.T.TraceExponentialFinalAssembly
import P.MixedShimura.T.TransportStatementsFromHypothesisBundles
import P.MixedShimura.M.MonodromyTransportOfTruncatedValues
import P.MixedShimura.O.OrbitCountingWithSmallQuotients
import P.MixedShimura.T.ThetaTranslationPairings
import P.MixedShimura.G.GeometricBaseChangeAtPlaces
import P.MixedShimura.C.CoordinateRecoveryAtValuations
import P.MixedShimura.S.SpecializationUnderGaloisConjugation
import P.MixedShimura.B.BoundedIntegerMatrixCounting
import P.MixedShimura.I.IntegerMatrixEntryBounds
import P.MixedShimura.R.RationalBasisSelection
import P.SpecialSubvarieties.J.JointOrthogonalityAssembly
import P.MixedShimura.N.NullImagesOfLowDimensionalAnalyticMaps
import P.MixedShimura.G.GenericPointForCountableAnalyticFamilies
import P.MixedShimura.C.ClosedSetLatticeEmbeddings
import P.MixedShimura.G.GaloisBoundedFiniteness
import P.MixedShimura.R.RankLocusDeterminantEquations
import P.MixedShimura.S.SymplecticBlockLieAlgebraDecomposition
import P.MixedShimura.B.BlockLieActionsAndProductLoci
import P.MixedShimura.T.TangentStatementFromCharts
import P.MixedShimura.W.WeaklySpecialConsequenceAssembly
import P.MixedShimura.N.NineBlockSymplecticDecomposition
import P.MixedShimura.P.PullbackAlongIntegerMatrices
import P.MixedShimura.C.ComplexStructuresOnMixedPeriods
import P.MixedShimura.M.MumfordTateLieAlgebraComputations
import P.MixedShimura.S.SiegelBlockCoordinatesAndContinuity
import P.MixedShimura.T.TangentSpacesOfMixedDomain
import P.MixedShimura.L.LieSpanPeriodTangentCharts
import P.MixedShimura.T.ThetaTensorPowersAndIsogenies
import P.MixedShimura.T.ThetaFourTermRelation
import P.MixedShimura.C.CombinedHypothesisAssembly
import P.MixedShimura.B.BoundedIntegerMatrixSpans
import P.MixedShimura.G.GaloisConjugateDeterminantBound
import P.MixedShimura.N.NormalizerSizePolyBound
import P.MixedShimura.B.BoundedBasisFromSiegel
import P.MixedShimura.A.AlgebraicIntegerGaloisProof
import P.MixedShimura.T.ThetaRootsOfUnity
import P.MixedShimura.G.GenericPointCriterionAssembly
import P.MixedShimura.U.UnipotentDecompositionAssembly
import P.MixedShimura.G.GrowthStatementFromStageInputs
import P.MixedShimura.C.CornerShiftHolomorphyAndCurveInvariance
import P.MixedShimura.C.CountingFamilyReductionStatement
import P.MixedShimura.P.ParallelogramPolarization
import P.MixedShimura.Z.ZeroCountingInterpolation
import P.MixedShimura.G.GaloisDeterminantBounds
import P.MixedShimura.D.DyadicDependenceExtension
import P.MixedShimura.S.SeminormKernelGeneratorBounds
import P.MixedShimura.S.SmallHeightRootsOfUnity
import P.MixedShimura.M.MixedArithmeticBoundsProof
import P.MixedShimura.L.LatticeAndThetaComparisonAssembly
import P.MixedShimura.C.ClosedSetTransportUnderSymmetries
import P.MixedShimura.J.JacobiDescentAndMixedTransfer
import P.MixedShimura.A.AnalyticDeformationAssembly

set_option autoImplicit false
namespace BundledAxiomProjections

structure Hypotheses : Prop where

theorem coeff_norm_holds (_o : Hypotheses) : Siegel2.coefficientNorm2 :=
  Siegel2.complex_structure_properties
theorem lie_block_algebra_statement (_o : Hypotheses) : MixedShimura2.LieBlockAlgebraStatement :=
  MixedShimura2.lieBlockAlgebraStatement_holds
theorem prelim_auxiliary_hypothesis (_o : Hypotheses) : Siegel2.GramDeterminantBounds :=
  Siegel2.gram_bounds
theorem jacobi_group_lift (_o : Hypotheses) : MixedShimura2.JacobiGroupLiftStatement :=
  MixedShimura2.ParabolicLieAlgebraBounds.jacobi_lift_statement_holds
theorem mixed_coordinate_statement (o : Hypotheses) : MixedShimura2.MixedCoordinateStatement :=
  MixedShimura2.SiegelCoordinateChart.stabilizer_finiteness_of_inputs (prelim_auxiliary_hypothesis o) (lie_block_algebra_statement o) (jacobi_group_lift o)
theorem complex_structure_equivariance (o : Hypotheses) : MixedShimura2.ComplexStructureEquivariance :=
  MixedShimura2.LocalUniformization.complex_structure_equivariance2 (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (jacobi_group_lift o) (mixed_coordinate_statement o)
theorem mumford_tate_algebra (o : Hypotheses) : MixedShimura2.MumfordTateAlgebraStatement :=
  MixedShimura2.SpecialLieStructure.mumfordTate_statement_holds (coeff_norm_holds o) (lie_block_algebra_statement o) (mixed_coordinate_statement o) (complex_structure_equivariance o)
theorem atypical_estimates (_o : Hypotheses) : Siegel2.hCoordBounds :=
  Siegel2.estimates3
theorem local_uniformization2 (_o : Hypotheses) : Siegel2.LocalUniformization :=
  Siegel2.local_uniformization
theorem minimal_lie_domain_properties2 (_o : Hypotheses) : Siegel2.MinimalLieDomainProperties :=
  Siegel2.minimal_lie_domain_properties
theorem conjugation_transport (o : Hypotheses) : MixedShimura2.ConjugationTransportStatement :=
  MixedShimura2.SiegelCoordinateChart.T.conjugation_transport_of_inputs (lie_block_algebra_statement o) (jacobi_group_lift o) (complex_structure_equivariance o) (mumford_tate_algebra o)
theorem subalgebra_gradient_models2 (_o : Hypotheses) : Siegel2.TangentSymplecticCorrespondence :=
  Siegel2.subalgebra_gradient_models
theorem unipotent_decomposition (o : Hypotheses) : MixedShimura2.UnipotentDecompositionStatement :=
  MixedShimura2.FieldDegreeStatement.unipotent_decomposition_of_inputs (coeff_norm_holds o) (lie_block_algebra_statement o) (complex_structure_equivariance o) (local_uniformization2 o) (subalgebra_gradient_models2 o) (jacobi_group_lift o) (mumford_tate_algebra o) (conjugation_transport o)
theorem faithful_embeddings_from_columns (o : Hypotheses) : MixedShimura2.FaithfulEmbeddingsFromColumns :=
  MixedShimura2.ParabolicLieAlgebraBounds.estimates_of_local_uniformization (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (local_uniformization2 o) (minimal_lie_domain_properties2 o) (lie_block_algebra_statement o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (mumford_tate_algebra o) (conjugation_transport o) (unipotent_decomposition o)
theorem polynomial_perturbation_bounds2 (_o : Hypotheses) : Siegel2.SpecialLieStructure :=
  Siegel2.projection_structure_bounds
theorem stabilizer_finiteness (_o : Hypotheses) : Siegel2.SiegelCoordinateChart :=
  Siegel2.cayley_chart_properties
theorem galois_twist_scalars (_o : Hypotheses) : Siegel2.MemSubvarietyIffCoordInSlice :=
  Siegel2.mem_locus_iff_coordinate_mem_slice
theorem energy_valuation_bounds2 (_o : Hypotheses) : Siegel2.SubvarietyBasicProperties :=
  Siegel2.locus_structure_properties
theorem mixed_ten_pow_eight_le_bound (o : Hypotheses) : MixedShimura2.ExistsPointCommutingWithLieCentralizer :=
  MixedShimura2.ParabolicLieAlgebraBounds.special_sets_and_minimal_closure (coeff_norm_holds o) (atypical_estimates o) (polynomial_perturbation_bounds2 o) (stabilizer_finiteness o) (subalgebra_gradient_models2 o) (galois_twist_scalars o) (energy_valuation_bounds2 o)
theorem weakly_special_chart (o : Hypotheses) : MixedShimura2.WeaklySpecialChartStatement :=
  MixedShimura2.MemSubvarietyIffCoordInSlice.tangent_space_assembly (stabilizer_finiteness o) (complex_structure_equivariance o) (mumford_tate_algebra o)
theorem weakly_special_lattice (o : Hypotheses) : MixedShimura2.WeaklySpecialLatticeStatement :=
  MixedShimura2.SubvarietyBasicProperties.weakly_special_lattice_of_chart (complex_structure_equivariance o) (mumford_tate_algebra o) (weakly_special_chart o)
theorem mixed_sl_statement (o : Hypotheses) : MixedShimura2.SL :=
  MixedShimura2.ParabolicLieAlgebraBounds.certificateBoxes (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (local_uniformization2 o) (mixed_ten_pow_eight_le_bound o) (lie_block_algebra_statement o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (mumford_tate_algebra o) (conjugation_transport o) (unipotent_decomposition o) (weakly_special_lattice o)
theorem bounded_projector_realization5 (o : Hypotheses) : MixedShimura2.BoundedProjectorRealization :=
  MixedShimura2.final_statement_of_inputs (coeff_norm_holds o) (lie_block_algebra_statement o) (mixed_coordinate_statement o) (mumford_tate_algebra o) (faithful_embeddings_from_columns o) (mixed_sl_statement o)
theorem tangent_doubling_polynomial (_o : Hypotheses) : Siegel2.TangentDoublingPolynomial :=
  Siegel2.polynomial_recovery_of_cayley
theorem block_lie_products (_o : Hypotheses) : Siegel2.BlockLieProducts :=
  Siegel2.block_lie_products_holds
theorem lie_domain_transport_by_iso (_o : Hypotheses) : Siegel2.LieDomainTransportByIsomorphism :=
  Siegel2.lie_domain_transport
theorem auxiliary_statement2 (_o : Hypotheses) : Siegel2.TorsionCriterion :=
  Siegel2.projection_characterizes_domain
theorem coefficient_specialization (_o : Hypotheses) : Siegel2.SubvarietyContainsLines :=
  Siegel2.complex_shift_mem_domain
theorem auxiliary_hypothesis (_o : Hypotheses) : Siegel2.SpecialPointCountabilityAndDensity :=
  Siegel2.special_points_dense
theorem auxiliary_statement_holds2 (_o : Hypotheses) : Siegel2.SpecialPointsCountableRigid :=
  Siegel2.special_points_countable_and_degenerate
theorem prelim_scaling_input (_o : Hypotheses) : Siegel2.WeightedSlTwoNormEstimate :=
  Siegel2.inverse_weighted_coercivity
theorem weighted_maximum (_o : Hypotheses) : Siegel2.WeightedMaximum :=
  Siegel2.weighted_maximum_estimate
theorem prelim_reduction_hypothesis (_o : Hypotheses) : Siegel2.ReducedBoundProperties :=
  Siegel2.dominance_closure_properties
theorem places_four (_o : Hypotheses) : Siegel2.placesFour :=
  Siegel2.reduced_metric_and_complex_structure_bounds
theorem substitution_invariance (_o : Hypotheses) : Siegel2.TraceBoundedConjugatesInSet :=
  Siegel2.integer_entries_bounded_by_trace
theorem substitution_invariance_criterion (_o : Hypotheses) : Siegel2.ProjectionBoundFromMatrixEstimates :=
  Siegel2.projection_bound_from_matrix_estimates
theorem consequence_of_substitution_invariance (o : Hypotheses) : Siegel2.QuadraticProjectionBound :=
  substitution_invariance_criterion o (coeff_norm_holds o) (atypical_estimates o) (polynomial_perturbation_bounds2 o) (prelim_scaling_input o) (prelim_reduction_hypothesis o) (places_four o) (substitution_invariance o)
theorem orbit_closedness (_o : Hypotheses) : Siegel2.FinitenessStatement :=
  Siegel2.siegel_set_finite
theorem tangent_lift (_o : Hypotheses) : Siegel2.ReductionTheoryFacts :=
  Siegel2.siegel_translation_and_compactness
theorem supporting_property (_o : Hypotheses) : Siegel2.FiniteCompatibleSubspacesAtLevel :=
  Siegel2.finite_special_subalgebras_bounded_level
theorem orbit_distance (_o : Hypotheses) : Siegel2.CentralizerTransposeConstancy :=
  Siegel2.hodge_conj_commutant_constant
theorem finite_translates_meeting_reduced (_o : Hypotheses) : Siegel2.FiniteTranslatesMeetingReducedSet :=
  Siegel2.finite_translates_meeting_reduced_set2
theorem eventual_form_representation_input (_o : Hypotheses) : Siegel2.LocalFinitenessAndTranslateLifting :=
  Siegel2.local_finiteness_and_translate_lifting2
theorem grid_decay_power_bound_input (_o : Hypotheses) : Siegel2.GeneralPositionDensity :=
  Siegel2.general_position_density2
theorem supporting_statement (_o : Hypotheses) : Siegel2.HolomorphicImpliesContDiffOne :=
  Siegel2.holomorphic_contDiffOn_one
theorem scheme_setting_auxiliary (_o : Hypotheses) : Siegel2.AlgebraicLocusFromHolomorphicRegularity :=
  Siegel2.Relations2.algebraic_locus_of_holomorphic2
theorem scheme_setting_applied (o : Hypotheses) : Siegel2.AlgebraicLocusFromLocalCharts :=
  scheme_setting_auxiliary o (supporting_statement o)
theorem first_aux_index (_o : Hypotheses) : Siegel2.FirstAuxIndex :=
  Siegel2.translation_rules_hold
theorem adapted_polynomial_basis_criterion (_o : Hypotheses) : Siegel2.ThetaLevelExistenceFromReduction :=
  Siegel2.level_structure_existence
theorem base_of_substitution_and_derivatives2 (_o : Hypotheses) : Siegel2.ThetaBaseExistence :=
  Siegel2.Relations2.main_statement_holds2
theorem adapted_polynomial_basis (_o : Hypotheses) : Siegel2.AdaptedPolynomialBasis :=
  Siegel2.Relations2.adapted_polynomial_basis3
theorem consequence_of_adapted_polynomial_basis (o : Hypotheses) : Siegel2.FrobeniusGradingExists :=
  adapted_polynomial_basis_criterion o (base_of_substitution_and_derivatives2 o) (adapted_polynomial_basis o) (first_aux_index o)
theorem aux_index_holds (_o : Hypotheses) : Siegel2.SecondAuxIndex :=
  Siegel2.theta_level_group_properties
theorem gradient_stability2 (_o : Hypotheses) : Siegel2.hHost :=
  Siegel2.exists_holomorphic_locus_chart
theorem transcendence_derivations2 (_o : Hypotheses) : Siegel2.hFamily7 :=
  Siegel2.transcendence_derivations
theorem derivation_descent2 (_o : Hypotheses) : Siegel2.hFamilyBound2 :=
  Siegel2.derivation_descent_proof
theorem holomorphic_circle_sampling_bound2 (_o : Hypotheses) : Siegel2.HolomorphicCircleSamplingBound :=
  Siegel2.holomorphic_circle_sampling_bound
theorem auxiliary_context (_o : Hypotheses) : Siegel2.AnalyticRigidity :=
  Siegel2.jacobian_transfer2
theorem auxiliary_property (_o : Hypotheses) : Siegel2.ChartPullbackAndThetaConeImmersion :=
  Siegel2.chart_pullback_and_cone_immersion
theorem coordinate_dependence_transfer3 (_o : Hypotheses) : Siegel2.coordinateDependenceTransfer :=
  Siegel2.coordinate_dependence_transfer2
theorem top_component_holds (_o : Hypotheses) : Siegel2.ConeVanishingIdealPrimeDependence :=
  Siegel2.theta_cone_prime_and_dimension_bound
theorem local_log_approximation_and_separation (_o : Hypotheses) : Siegel2.LocalLogApproximationAndSeparation :=
  Siegel2.local_log_approximation_separation
theorem projective_theta_image_invariance3 (o : Hypotheses) : Siegel2.ProjectiveThetaImageInvariance :=
  Siegel2.ThetaImageCone.projective_theta_image_invariance (scheme_setting_applied o)
theorem dominates_nine_ack_iterates (_o : Hypotheses) : Siegel2.DominatesNineAckIterates :=
  Siegel2.coordinates_algebraically_independent
theorem generic_extension_of_finite_type2 (_o : Hypotheses) : Siegel2.F.LevelThreeSpecialSetSpec :=
  Siegel2.F.generic_extension_of_finite_type
theorem adjoint_pairs_of_generic_extension (o : Hypotheses) : Siegel2.F.AdjointPairs :=
  Siegel2.F.prime_ideal_trdeg_properties (generic_extension_of_finite_type2 o)
theorem degree_filtration_input (_o : Hypotheses) : Siegel2.F.hMulBound6 :=
  Siegel2.F.defining_ideal_field_descent
theorem base_frame_input (_o : Hypotheses) : Siegel2.F.domainAutomorphismProperties :=
  Siegel2.F.complex_extensions_and_independence
theorem base_frame_consequence (o : Hypotheses) : Siegel2.F.GaloisTransitivity :=
  Siegel2.F.complex_automorphism_toolkit (base_frame_input o)
theorem consequence_of_base_frame_input (o : Hypotheses) : Siegel2.F.GenericPointOverCountable :=
  Siegel2.F.generic_point_of_domain_automorphisms (base_frame_input o)
theorem consequence_of_generic_extension (o : Hypotheses) : Siegel2.F.BoundedDegreeSpecialization :=
  Siegel2.F.specialize_to_bounded_degree (generic_extension_of_finite_type2 o)
theorem theta_height_parallelogram_bounds (_o : Hypotheses) : Siegel2.F.hNPos4 :=
  Siegel2.F.noetherian_dimension_theory
theorem approximate_quadratic_form_principle (o : Hypotheses) : Siegel2.F.ApproximateQuadraticFormPrinciple :=
  Siegel2.F.special_defect_principle (theta_height_parallelogram_bounds o)
theorem hasPairedFlagTransfer (_o : Hypotheses) : Siegel2.F.HasPairedFlagTransfer :=
  Siegel2.F.correspondence_transfer
theorem consequence_of_theta_height_parallelogram (o : Hypotheses) : Siegel2.F.QuotientByGroupTransfer :=
  Siegel2.F.invariant_closed_structure_transfer (theta_height_parallelogram_bounds o)
theorem operator_anticommutators (_o : Hypotheses) : Siegel2.F.OperatorAnticommutators :=
  Siegel2.F.irreducible_prime_ideal_correspondence
theorem consequence_of_adjoint_pairs_and_operators (o : Hypotheses) : Siegel2.F.ModelDimensionFormula :=
  Siegel2.F.dimension_equals_transcendence_degree (adjoint_pairs_of_generic_extension o) (operator_anticommutators o)
theorem base_frame_auxiliary_input (_o : Hypotheses) : Siegel2.F.ProductExpansionNormBounds :=
  Siegel2.F.field_of_definition_properties
theorem binary_polynomial_input (o : Hypotheses) : Siegel2.F.BinaryPolynomial2 :=
  Siegel2.F.generic_point_existence (adjoint_pairs_of_generic_extension o) (operator_anticommutators o) (consequence_of_adjoint_pairs_and_operators o) (degree_filtration_input o) (consequence_of_base_frame_input o)
theorem dyadicThetaDependence_holds (o : Hypotheses) : Siegel2.F.hErrorNonneg2 :=
  Siegel2.F.special_conjugation_invariance (theta_height_parallelogram_bounds o) (hasPairedFlagTransfer o) (consequence_of_adjoint_pairs_and_operators o) (base_frame_auxiliary_input o) (binary_polynomial_input o)
theorem dyadicDependenceExtension_holds (o : Hypotheses) : Siegel2.F.hProductNonneg2 :=
  Siegel2.F.special_extends_to_finite_fields (consequence_of_generic_extension o) (operator_anticommutators o) (base_frame_auxiliary_input o) (degree_filtration_input o) (binary_polynomial_input o) (dyadicThetaDependence_holds o)
theorem satisfies_weight_quintic (o : Hypotheses) : Siegel2.F.hFirstProduct2 :=
  Siegel2.F.special_algebraic_points_finite (base_frame_consequence o) (dyadicThetaDependence_holds o)
theorem rate_of_flag_transfer_and_adjoint_pairs (o : Hypotheses) : Siegel2.F.hRate2 :=
  Siegel2.F.countable_algClosed_specialization (theta_height_parallelogram_bounds o) (adjoint_pairs_of_generic_extension o) (operator_anticommutators o) (consequence_of_adjoint_pairs_and_operators o) (binary_polynomial_input o) (dyadicThetaDependence_holds o)
theorem consequence_of_base_frame_and_adjoint_pairs (o : Hypotheses) : Siegel2.F.OptimalFinitenessFromBounds :=
  Siegel2.F.main_finiteness_assembly (base_frame_input o) (base_frame_consequence o) (theta_height_parallelogram_bounds o) (adjoint_pairs_of_generic_extension o) (operator_anticommutators o) (consequence_of_adjoint_pairs_and_operators o) (base_frame_auxiliary_input o) (binary_polynomial_input o) (dyadicThetaDependence_holds o) (dyadicDependenceExtension_holds o) (satisfies_weight_quintic o) (rate_of_flag_transfer_and_adjoint_pairs o)
theorem grid_decay_of_prelim_auxiliary (o : Hypotheses) : Siegel2.ThetaTranslationAndLevelMonotonicity :=
  Siegel2.CongruenceAndGaloisLifting.theta_translation_level_mono2 (prelim_auxiliary_hypothesis o)
theorem defining_matrix_height_bound5 (o : Hypotheses) : Siegel2.DefiningMatrixHeightBound :=
  Siegel2.AnalyticInputs2.consequence_of_second_aux_index (aux_index_holds o)
theorem lie_domain_algebraicity2 (o : Hypotheses) : Siegel2.LieDomainAlgebraicityAndIrreducibility :=
  Siegel2.AnalyticInputs2.lie_domain_algebraicity (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (aux_index_holds o) (gradient_stability2 o) (transcendence_derivations2 o) (top_component_holds o) (auxiliary_property o) (dominates_nine_ack_iterates o) (projective_theta_image_invariance3 o) (defining_matrix_height_bound5 o) (adjoint_pairs_of_generic_extension o) (operator_anticommutators o) (consequence_of_adjoint_pairs_and_operators o)
theorem galois_action_computability_input (o : Hypotheses) : Siegel2.GaloisSymplecticActionTransport :=
  Siegel2.GaloisActionOnDomainPoints.galois_symplectic_action_transport (coeff_norm_holds o) (prelim_auxiliary_hypothesis o)
theorem galois_action_on_domain_points_input (o : Hypotheses) : Siegel2.GaloisInverseAndCommutantTransport :=
  Siegel2.GaloisActionOnDomainPoints.galois_inverse_and_commutant (coeff_norm_holds o)
theorem arithmetic_computability3 (o : Hypotheses) : Siegel2.ArithmeticComputability :=
  Siegel2.CongruenceAndGaloisLifting.arithmetic_computability2 (prelim_auxiliary_hypothesis o) (galois_action_computability_input o) (galois_action_on_domain_points_input o)
theorem scheme_setting_consequence (_o : Hypotheses) : Siegel2.GaloisThetaTwist :=
  Siegel2.Relations2.galois_conjugate_theta
theorem galois_action_of_scheme_setting (o : Hypotheses) : Siegel2.NormalizedThetaGaloisExistence :=
  Siegel2.GaloisActionOnDomainPoints.normalized_galois_theta_existence (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (base_of_substitution_and_derivatives2 o) (scheme_setting_consequence o)
theorem galois_action_point_morphisms_input (o : Hypotheses) : Siegel2.ConjugateExistenceAtEveryLevel :=
  Siegel2.GaloisActionOnDomainPoints.conjugate_existence_every_level (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (galois_action_of_scheme_setting o)
theorem point_morphisms (o : Hypotheses) : Siegel2.PointMorphisms :=
  Siegel2.CongruenceAndGaloisLifting.point_morphisms2 (grid_decay_of_prelim_auxiliary o) (galois_action_point_morphisms_input o) (arithmetic_computability3 o)
theorem fixed_of_pow_mod_four2 (_o : Hypotheses) : Siegel2.LevelFourPeriodicVectorsFixed :=
  Siegel2.AnalyticInputs2.fixed_of_pow_mod_four
theorem algebraic_integer_galois3 (o : Hypotheses) : Siegel2.hTwoLeC :=
  Siegel2.AnalyticInputs2.algebraic_integer_galois_of_inputs (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (lie_domain_transport_by_iso o) (orbit_distance o) (fixed_of_pow_mod_four2 o)
theorem field_embedding_transfer_input (_o : Hypotheses) : Siegel2.IntegralKernelLifting :=
  Siegel2.CongruenceAndGaloisLifting.integral_kernel_lifting_holds
theorem field_embedding_transfer5 (o : Hypotheses) : Siegel2.FieldEmbeddingTransfer :=
  Siegel2.CongruenceAndGaloisLifting.field_embedding_transfer6 (atypical_estimates o) (field_embedding_transfer_input o)
theorem galois_action_of_prelim_auxiliary (o : Hypotheses) : Siegel2.GaloisCompositionAndLevelFourAction :=
  Siegel2.GaloisActionOnDomainPoints.galois_composition_and_level_four (coeff_norm_holds o) (prelim_auxiliary_hypothesis o)
theorem diagonal_absolute_value_estimates5 (o : Hypotheses) : Siegel2.DiagonalAbsoluteValueEstimates :=
  Siegel2.CongruenceAndGaloisLifting.slotLabels (prelim_auxiliary_hypothesis o) (lie_domain_transport_by_iso o) (eventual_form_representation_input o) (aux_index_holds o) (galois_action_of_prelim_auxiliary o) (grid_decay_of_prelim_auxiliary o) (lie_domain_algebraicity2 o) (point_morphisms o) (hasPairedFlagTransfer o)
theorem valuative_certificate3 (o : Hypotheses) : Siegel2.ValuativeCertificate :=
  Siegel2.CongruenceAndGaloisLifting.widthFactor (polynomial_perturbation_bounds2 o) (minimal_lie_domain_properties2 o) (arithmetic_computability3 o) (algebraic_integer_galois3 o) (field_embedding_transfer_input o) (field_embedding_transfer5 o)
theorem grid_decay_power_lower_bound (o : Hypotheses) : Siegel2.growthStatement :=
  Siegel2.CongruenceAndGaloisLifting.hPowerLower2 (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (grid_decay_power_bound_input o) (aux_index_holds o) (galois_action_of_prelim_auxiliary o) (lie_domain_algebraicity2 o) (point_morphisms o) (diagonal_absolute_value_estimates5 o) (valuative_certificate3 o) (hasPairedFlagTransfer o)
theorem supporting_conditions2 (o : Hypotheses) : Siegel2.ConjugateSubvarietyExistence :=
  Siegel2.CongruenceAndGaloisLifting.hLowerBound6 (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (lie_domain_transport_by_iso o) (eventual_form_representation_input o) (lie_domain_algebraicity2 o) (arithmetic_computability3 o) (point_morphisms o) (field_embedding_transfer5 o) (diagonal_absolute_value_estimates5 o) (grid_decay_power_lower_bound o) (hasPairedFlagTransfer o)
theorem eventual_form_representation4 (o : Hypotheses) : Siegel2.ConjugateSubvarietyRigidity :=
  Siegel2.CongruenceAndGaloisLifting.hC8Le (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (lie_domain_transport_by_iso o) (eventual_form_representation_input o) (arithmetic_computability3 o) (algebraic_integer_galois3 o) (field_embedding_transfer5 o) (grid_decay_power_lower_bound o)
theorem inertia_finiteness3 (o : Hypotheses) : Siegel2.InertiaFiniteness :=
  Siegel2.CongruenceAndGaloisLifting.inertia_finiteness4 (atypical_estimates o) (local_uniformization2 o) (galois_action_on_domain_points_input o) (arithmetic_computability3 o) (field_embedding_transfer_input o)
theorem ten_pow_eight_le_T2 (o : Hypotheses) : Siegel2.ThetaGaloisTransportAndAlgebraicity :=
  Siegel2.AnalyticInputs2.main_bound_of_component_statements (auxiliary_statement_holds2 o) (grid_decay_of_prelim_auxiliary o) (inertia_finiteness3 o) (base_frame_consequence o)
theorem preliminary_auxiliary_consequence (o : Hypotheses) : Siegel2.LevelThreeSpecialSetDescription :=
  Siegel2.AnalyticInputs2.level_three_special_set_description2 (prelim_auxiliary_hypothesis o) (local_uniformization2 o) (energy_valuation_bounds2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (aux_index_holds o) (lie_domain_algebraicity2 o)
theorem exists_unit_jacobian_minor (_o : Hypotheses) : Siegel2.existsUnitJacobianMinor :=
  Siegel2.AnalyticInputs2.polynomial_relations_of_derivations
theorem prelim_compactness_input (_o : Hypotheses) : Siegel2.HolomorphicTranscendenceDegreeRules :=
  Siegel2.AnalyticInputs2.holomorphic_trdeg_rules
theorem consequence_of_jacobian_and_compactness (o : Hypotheses) : Siegel2.TranscendenceBoundFromTangentKernel :=
  Siegel2.AnalyticInputs2.tangent_kernel_trdeg_bound (exists_unit_jacobian_minor o) (prelim_compactness_input o)
theorem height_size_comparison_input (o : Hypotheses) : Siegel2.SliceAndProjectionIdentities :=
  Siegel2.AnalyticInputs2.slice_and_projection_identities (coeff_norm_holds o) (atypical_estimates o) (polynomial_perturbation_bounds2 o) (stabilizer_finiteness o) (subalgebra_gradient_models2 o) (block_lie_products o)
theorem height_size_comparisons3 (o : Hypotheses) : Siegel2.HeightSizeComparisons :=
  Siegel2.AnalyticInputs2.modular_relation_of_countable_zeros (stabilizer_finiteness o) (subalgebra_gradient_models2 o) (galois_twist_scalars o) (consequence_of_jacobian_and_compactness o) (prelim_compactness_input o) (height_size_comparison_input o)
theorem algebraic_size_bounds3 (o : Hypotheses) : Siegel2.hMulLe17 :=
  Siegel2.AnalyticInputs2.algebraic_size_bounds2 (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (block_lie_products o) (aux_index_holds o) (defining_matrix_height_bound5 o) (lie_domain_algebraicity2 o) (adjoint_pairs_of_generic_extension o) (operator_anticommutators o) (consequence_of_adjoint_pairs_and_operators o) (theta_height_parallelogram_bounds o) (preliminary_auxiliary_consequence o) (height_size_comparisons3 o)
theorem torsion_values (o : Hypotheses) : Siegel2.hBetaLe5 :=
  Siegel2.AnalyticInputs2.torsion_values_of_inputs2 (prelim_auxiliary_hypothesis o) (lie_domain_transport_by_iso o) (aux_index_holds o) (hasPairedFlagTransfer o) (preliminary_auxiliary_consequence o)
theorem combined_analytic_input (o : Hypotheses) : Siegel2.ValuationMatrixBounds :=
  Siegel2.AnalyticInputs2.bounded_projection_tensor_assembly (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (auxiliary_statement2 o) (consequence_of_substitution_invariance o) (aux_index_holds o) (preliminary_auxiliary_consequence o) (algebraic_size_bounds3 o) (torsion_values o)
theorem theta_norm_uniform_bound2 (_o : Hypotheses) : Siegel2.ThetaBoundAboveImaginaryFloor :=
  Siegel2.AnalyticInputs2.theta_norm_uniform_bound
theorem derived_analytic_input (o : Hypotheses) : Siegel2.ModularAndThetaFormPowerComparison :=
  Siegel2.AnalyticInputs2.modular_theta_power_comparison (prelim_auxiliary_hypothesis o) (tangent_lift o) (aux_index_holds o) (theta_norm_uniform_bound2 o)
theorem consequence_of_theta_image_invariance (o : Hypotheses) : Siegel2.BoundedThetaFormZeroLocusClosed :=
  Siegel2.AnalyticInputs2.bounded_theta_form_zero_locus_closed (coeff_norm_holds o) (block_lie_products o) (aux_index_holds o) (projective_theta_image_invariance3 o)
theorem integralFractionGeneratorBounds_holds (o : Hypotheses) : Siegel2.integralFractionGeneratorBounds :=
  Siegel2.AnalyticInputs2.reduction_of_hypotheses (prelim_auxiliary_hypothesis o)
theorem preliminary_theta_image_consequence (o : Hypotheses) : Siegel2.ModularClosedIffThetaClosedSaturated :=
  Siegel2.AnalyticInputs2.theta_locus_closedness_assembly (prelim_auxiliary_hypothesis o) (aux_index_holds o) (base_frame_auxiliary_input o) (derived_analytic_input o) (consequence_of_theta_image_invariance o) (integralFractionGeneratorBounds_holds o)
theorem lie_height_input (o : Hypotheses) : Siegel2.FinitenessTransferToModularForms :=
  Siegel2.AnalyticInputs2.finiteness_transfer_to_modular_forms (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (block_lie_products o) (aux_index_holds o) (defining_matrix_height_bound5 o) (lie_domain_algebraicity2 o) (consequence_of_adjoint_pairs_and_operators o) (theta_height_parallelogram_bounds o) (approximate_quadratic_form_principle o) (consequence_of_theta_height_parallelogram o) (preliminary_auxiliary_consequence o) (preliminary_theta_image_consequence o)
theorem atypical_coefficient_assembly (o : Hypotheses) : Siegel2.AuxiliaryResults15 :=
  ⟨(coeff_norm_holds o), (prelim_auxiliary_hypothesis o), (atypical_estimates o), (local_uniformization2 o), (polynomial_perturbation_bounds2 o), (stabilizer_finiteness o), (subalgebra_gradient_models2 o), (tangent_doubling_polynomial o), (galois_twist_scalars o), (energy_valuation_bounds2 o), (minimal_lie_domain_properties2 o), (block_lie_products o), (lie_domain_transport_by_iso o), (auxiliary_statement2 o), (coefficient_specialization o), (auxiliary_hypothesis o), (auxiliary_statement_holds2 o), (prelim_scaling_input o), (weighted_maximum o), (prelim_reduction_hypothesis o), (places_four o), (substitution_invariance o), (consequence_of_substitution_invariance o), (orbit_closedness o), (tangent_lift o), (supporting_property o), (orbit_distance o), (finite_translates_meeting_reduced o), (eventual_form_representation_input o), (grid_decay_power_bound_input o), (supporting_statement o), (scheme_setting_applied o), (first_aux_index o), (consequence_of_adapted_polynomial_basis o), (aux_index_holds o), (gradient_stability2 o), (transcendence_derivations2 o), (derivation_descent2 o), (holomorphic_circle_sampling_bound2 o), (auxiliary_context o), (auxiliary_property o), (coordinate_dependence_transfer3 o), (top_component_holds o), (local_log_approximation_and_separation o), (projective_theta_image_invariance3 o), (dominates_nine_ack_iterates o), (generic_extension_of_finite_type2 o), (adjoint_pairs_of_generic_extension o), (degree_filtration_input o), (base_frame_input o), (base_frame_consequence o), (consequence_of_base_frame_input o), (consequence_of_generic_extension o), (theta_height_parallelogram_bounds o), (approximate_quadratic_form_principle o), (hasPairedFlagTransfer o), (consequence_of_theta_height_parallelogram o), (operator_anticommutators o), (consequence_of_adjoint_pairs_and_operators o), (base_frame_auxiliary_input o), (binary_polynomial_input o), (dyadicThetaDependence_holds o), (dyadicDependenceExtension_holds o), (satisfies_weight_quintic o), (rate_of_flag_transfer_and_adjoint_pairs o), (consequence_of_base_frame_and_adjoint_pairs o), (grid_decay_of_prelim_auxiliary o), (defining_matrix_height_bound5 o), (lie_domain_algebraicity2 o), (arithmetic_computability3 o), (point_morphisms o), (fixed_of_pow_mod_four2 o), (algebraic_integer_galois3 o), (field_embedding_transfer_input o), (field_embedding_transfer5 o), (diagonal_absolute_value_estimates5 o), (valuative_certificate3 o), (grid_decay_power_lower_bound o), (supporting_conditions2 o), (eventual_form_representation4 o), (inertia_finiteness3 o), (ten_pow_eight_le_T2 o), (preliminary_auxiliary_consequence o), (exists_unit_jacobian_minor o), (prelim_compactness_input o), (consequence_of_jacobian_and_compactness o), (height_size_comparison_input o), (height_size_comparisons3 o), (algebraic_size_bounds3 o), (torsion_values o), (combined_analytic_input o), (theta_norm_uniform_bound2 o), (derived_analytic_input o), (consequence_of_theta_image_invariance o), (integralFractionGeneratorBounds_holds o), (preliminary_theta_image_consequence o), (lie_height_input o)⟩
theorem lambda_bounds_hold (_o : Hypotheses) : Siegel2.AnalyticUniformization.hLambdaBounds :=
  Siegel2.AnalyticUniformization.siegel_action_properties
theorem analytic_uniformization_general_condition (_o : Hypotheses) : Siegel2.AnalyticUniformization.ActionCocycleFromCalculus :=
  Siegel2.AnalyticUniformization.action_cocycle_from_calculus
theorem lie_analytic_base (_o : Hypotheses) : Siegel2.AnalyticUniformization.hNeg :=
  Siegel2.AnalyticUniformization.place_extension
theorem analytic_uniformization_lie_base (o : Hypotheses) : Siegel2.AnalyticUniformization.ActionCocycleIdentities :=
  analytic_uniformization_general_condition o (lie_analytic_base o)
theorem one_le_j (_o : Hypotheses) : Siegel2.AnalyticUniformization.hOneLeJ :=
  Siegel2.AnalyticUniformization.complex_structure_of_siegel_point
theorem analytic_auxiliary_condition (_o : Hypotheses) : Siegel2.AnalyticUniformization.SiegelAnalyticityFromInputs :=
  Siegel2.AnalyticUniformization.siegel_analyticity_proof
theorem uniformization_jacobian_cube (o : Hypotheses) : Siegel2.AnalyticUniformization.hJCube :=
  analytic_auxiliary_condition o (lie_analytic_base o) (one_le_j o) (lambda_bounds_hold o)
theorem analyticUniformization_lemma (_o : Hypotheses) : Siegel2.AnalyticUniformization.RealSpanRationalCriterion :=
  Siegel2.AnalyticUniformization.real_span_rational_criterion
theorem analytic_uniformization_auxiliary_condition (_o : Hypotheses) : Siegel2.AnalyticUniformization.MultiplicityBound :=
  Siegel2.AnalyticUniformization.rational_projection_preserves_invariance
theorem analytic_auxiliary_implication (_o : Hypotheses) : Siegel2.AnalyticUniformization.FinrankBoundFromInputs :=
  Siegel2.AnalyticUniformization.real_eval_linear_injective
theorem analytic_auxiliary_consequence (o : Hypotheses) : Siegel2.AnalyticUniformization.FinrankComplexImageBound :=
  analytic_auxiliary_implication o (one_le_j o)
theorem theta_translate_norm_bounds (_o : Hypotheses) : Siegel2.AnalyticUniformization.hPos13 :=
  Siegel2.AnalyticUniformization.R.theta_translate_norm_bounds3
theorem analyticUniformization_estimate (_o : Hypotheses) : Siegel2.AnalyticUniformization.ExpSeriesAnalyticity :=
  Siegel2.AnalyticUniformization.exp_series_analyticity_proof
theorem analytic_uniformization_premise (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaAnalyticFromExpSeries :=
  Siegel2.AnalyticUniformization.theta_analytic_from_exp_series
theorem analytic_uniformization_property (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaGrowthFromAnalytic :=
  Siegel2.AnalyticUniformization.theta_growth_from_analytic
theorem analytic_uniformization_general_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.RationalVanishingIdentity :=
  Siegel2.AnalyticUniformization.analytic_eq_zero_of_vanish_on_rationals
theorem analyticUniformization_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.GrowthSubalgebraFromAction :=
  Siegel2.AnalyticUniformization.moderate_growth_subalgebra_exists
theorem analytic_base_condition (_o : Hypotheses) : Siegel2.AnalyticUniformization.SizeBoundsFromInputs :=
  Siegel2.AnalyticUniformization.size_bounds_from_inputs
theorem analyticUniformization_component (_o : Hypotheses) : Siegel2.AnalyticUniformization.periodicity :=
  Siegel2.AnalyticUniformization.coordinate_identity
theorem analytic_uniformization_auxiliary_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaTransformationFromInputs :=
  Siegel2.AnalyticUniformization.theta_transformation_proof
theorem analytic_uniformization_requirement (_o : Hypotheses) : Siegel2.AnalyticUniformization.GradientNondegeneracyFromInputs :=
  Siegel2.AnalyticUniformization.gradient_nondegeneracy_from_inputs
theorem analytic_uniformization_base_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.AutomorphicMatrixFromInputs :=
  Siegel2.AnalyticUniformization.automorphic_matrix_proof
theorem analytic_uniformization_base_hypothesis (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaModularityFromAux :=
  Siegel2.AnalyticUniformization.theta_modularity_from_aux
theorem analytic_uniformization_support_hypothesis (_o : Hypotheses) : Siegel2.AnalyticUniformization.RatioImmersionFromInputs :=
  Siegel2.AnalyticUniformization.ratio_immersion_proof
theorem analytic_uniformization_auxiliary2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.conjugationReduction :=
  Siegel2.AnalyticUniformization.uniformization_from_theta_proof
theorem analytic_uniformization_support (_o : Hypotheses) : Siegel2.AnalyticUniformization.PeriodLieAlgebraFromInputs :=
  Siegel2.AnalyticUniformization.period_lie_algebra_from_inputs
theorem analytic_uniformization_hypothesis (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaFormAlgebraicityFromInputs :=
  Siegel2.AnalyticUniformization.exists_nonzero_relation_of_inputs
theorem analytic_uniformization_initial_condition (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaFormConstructionFromInputs :=
  Siegel2.AnalyticUniformization.theta_form_construction_proof
theorem analytic_auxiliary_hypothesis (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdmissibleAlgebraFromInputs :=
  Siegel2.AnalyticUniformization.arithmetic_bound_of_inputs
theorem analytic_uniformization_basic_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.ActionDerivativeFromInputs :=
  Siegel2.AnalyticUniformization.action_derivative_from_inputs
theorem analytic_uniformization_initial_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.VectorFrameFromInputs :=
  Siegel2.AnalyticUniformization.admissible_algebra_step_of_inputs
theorem analytic_uniformization_initial_property (_o : Hypotheses) : Siegel2.AnalyticUniformization.CanonicalFormFromInputs :=
  Siegel2.AnalyticUniformization.admissible_function_result_of_inputs
theorem analytic_uniformization_precondition (_o : Hypotheses) : Siegel2.AnalyticUniformization.FrameChartFromInputs :=
  Siegel2.AnalyticUniformization.frame_chart_proof
theorem analytic_uniformization_conjugation (o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaModerateGrowth :=
  ((Siegel2.AnalyticUniformization.frame_chart_and_uniformization_of_inputs (galois_action_of_prelim_auxiliary o) (consequence_of_adapted_polynomial_basis o) (aux_index_holds o) (top_component_holds o) (local_log_approximation_and_separation o) (lie_analytic_base o) (one_le_j o) (lambda_bounds_hold o) (analytic_uniformization_lie_base o) (uniformization_jacobian_cube o) (analyticUniformization_lemma o) (analytic_uniformization_auxiliary_condition o) (analytic_auxiliary_consequence o) (theta_translate_norm_bounds o) (analyticUniformization_estimate o) (analytic_uniformization_premise o) (analytic_uniformization_property o) (analytic_uniformization_general_input o) (analyticUniformization_input o) (analytic_base_condition o) (analyticUniformization_component o) (analytic_uniformization_auxiliary_fact o) (analytic_uniformization_requirement o) (analytic_uniformization_base_input o) (analytic_uniformization_base_hypothesis o) (analytic_uniformization_support_hypothesis o) (analytic_uniformization_auxiliary2 o) (analytic_uniformization_support o) (analytic_uniformization_hypothesis o) (analytic_uniformization_initial_condition o) (analytic_auxiliary_hypothesis o) (analytic_uniformization_basic_fact o) (analytic_uniformization_initial_input o) (analytic_uniformization_initial_property o) (analytic_uniformization_precondition o)).2).2
theorem conjugation_estimates (o : Hypotheses) : Siegel2.AnalyticUniformization.ExistsLocalChart :=
  ((Siegel2.AnalyticUniformization.frame_chart_and_uniformization_of_inputs (galois_action_of_prelim_auxiliary o) (consequence_of_adapted_polynomial_basis o) (aux_index_holds o) (top_component_holds o) (local_log_approximation_and_separation o) (lie_analytic_base o) (one_le_j o) (lambda_bounds_hold o) (analytic_uniformization_lie_base o) (uniformization_jacobian_cube o) (analyticUniformization_lemma o) (analytic_uniformization_auxiliary_condition o) (analytic_auxiliary_consequence o) (theta_translate_norm_bounds o) (analyticUniformization_estimate o) (analytic_uniformization_premise o) (analytic_uniformization_property o) (analytic_uniformization_general_input o) (analyticUniformization_input o) (analytic_base_condition o) (analyticUniformization_component o) (analytic_uniformization_auxiliary_fact o) (analytic_uniformization_requirement o) (analytic_uniformization_base_input o) (analytic_uniformization_base_hypothesis o) (analytic_uniformization_support_hypothesis o) (analytic_uniformization_auxiliary2 o) (analytic_uniformization_support o) (analytic_uniformization_hypothesis o) (analytic_uniformization_initial_condition o) (analytic_auxiliary_hypothesis o) (analytic_uniformization_basic_fact o) (analytic_uniformization_initial_input o) (analytic_uniformization_initial_property o) (analytic_uniformization_precondition o)).2).1
theorem analytic_uniformization_supporting_property (_o : Hypotheses) : Siegel2.AnalyticUniformization.InverseDetDerivFromCalculus :=
  Siegel2.AnalyticUniformization.inverse_det_deriv_from_calculus
theorem analytic_meet_dist_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.ComplexStructureDerivFromInputs :=
  Siegel2.AnalyticUniformization.complex_structure_deriv_from_inputs
theorem analytic_uniformization_condition (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointRepresentationFromInputs :=
  Siegel2.AnalyticUniformization.adjoint_representation_exists
theorem analytic_uniformization_auxiliary_property (_o : Hypotheses) : Siegel2.AnalyticUniformization.BlockDiagonalRepresentation :=
  Siegel2.AnalyticUniformization.block_diagonal_representation_exists
theorem analytic_adjoint_pairs_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.ProjectionTraceNonneg :=
  Siegel2.AnalyticUniformization.projection_trace_nonneg_proof
theorem analytic_adjoint_pairs_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.prime_ideal_trdeg_properties :=
  Siegel2.AnalyticUniformization.log_gram_det_laplacian_pairs
theorem analytic_anticommutator_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.LaplacianBasicFacts :=
  Siegel2.AnalyticUniformization.laplacian_basic_facts_proof
theorem analytic_operator_anticommutators_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.ConstancyFromLaplacianFacts :=
  Siegel2.AnalyticUniformization.constancy_of_slow_growth
theorem analytic_uniformization_transfer_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.SchwarzPickUpperHalfPlane :=
  Siegel2.AnalyticUniformization.schwarz_pick_upper_half_plane_proof
theorem analytic_uniformization_implication (_o : Hypotheses) : Siegel2.AnalyticUniformization.ImagBoundFromSchwarzPick :=
  Siegel2.AnalyticUniformization.imag_bound_from_schwarz_pick
theorem analytic_uniformization_base3 (_o : Hypotheses) : Siegel2.AnalyticUniformization.PolynomialComplementConnected :=
  Siegel2.AnalyticUniformization.polynomial_complement_connected_proof
theorem analytic_uniformization_h_condition (_o : Hypotheses) : Siegel2.AnalyticUniformization.CoverSurjectiveFromConnected :=
  Siegel2.AnalyticUniformization.H.preconnected_induction
theorem analytic_uniformization_h_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.IdentityPrincipleFromAction :=
  Siegel2.AnalyticUniformization.H.connected_extends
theorem analytic_uniformization_h_property (_o : Hypotheses) : Siegel2.AnalyticUniformization.CoveringMapFromAction :=
  Siegel2.AnalyticUniformization.H.uniformization_holds2
theorem analytic_uniformization_h_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.LiftingFromCoveringMap :=
  Siegel2.AnalyticUniformization.H.lift_extends
theorem analytic_uniformization_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.IntegralLatticeBasisExists :=
  Siegel2.AnalyticUniformization.lattice_basis_proof
theorem analytic_adjoint_pairs_transfer (_o : Hypotheses) : Siegel2.AnalyticUniformization.LogGramDetFromInputs :=
  Siegel2.AnalyticUniformization.log_gram_det_from_inputs
theorem analytic_uniformization_transfer (_o : Hypotheses) : Siegel2.AnalyticUniformization.CuspLogBoundFromInputs :=
  Siegel2.AnalyticUniformization.modular_action_main_assembly
theorem analytic_anticommutator_transfer (_o : Hypotheses) : Siegel2.AnalyticUniformization.ConstancyFromInputs :=
  Siegel2.AnalyticUniformization.heightSup_constant_proof
theorem analytic_uniformization_basic_condition (_o : Hypotheses) : Siegel2.AnalyticUniformization.AnalyticLevelSection :=
  Siegel2.AnalyticUniformization.exists_analytic_section_in_level_set
theorem analytic_uniformization_h_transfer_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.SpanRigidityFromInputs :=
  Siegel2.AnalyticUniformization.level_set_points_coincide
theorem analytic_uniformization_input2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.LatticeInvarianceFromInputs :=
  Siegel2.AnalyticUniformization.lattice_bound_on_cover
theorem analytic_uniformization_assumption (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointCombinationFromInputs :=
  Siegel2.AnalyticUniformization.representation_bound_on_cover
theorem uniformization_density_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.RationalLieSubalgebraExists :=
  Siegel2.AnalyticUniformization.rational_lie_subalgebra_exists
theorem analytic_uniformization_base2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdmissibleSpanFromInputs :=
  Siegel2.AnalyticUniformization.monodromy_lie_algebra_of_inputs
theorem canonical_height_bound_for_induced_hom (o : Hypotheses) : Siegel2.AnalyticUniformization.CanonicalHeightBoundForInducedHom :=
  Siegel2.AnalyticUniformization.induced_hom_bound_of_inputs (lie_analytic_base o) (analytic_uniformization_supporting_property o) (one_le_j o) (lambda_bounds_hold o) (analytic_uniformization_general_condition o) (analytic_auxiliary_condition o) (analytic_meet_dist_criterion o) (analytic_uniformization_condition o) (analytic_uniformization_auxiliary_property o) (analytic_adjoint_pairs_input o) (analytic_adjoint_pairs_criterion o) (analytic_anticommutator_input o) (analytic_operator_anticommutators_criterion o) (analytic_uniformization_transfer_input o) (analytic_uniformization_implication o) (analytic_uniformization_base3 o) (analytic_uniformization_h_condition o) (analytic_uniformization_h_criterion o) (analytic_uniformization_h_property o) (analytic_uniformization_h_input o) (analytic_uniformization_fact o) (analytic_adjoint_pairs_transfer o) (analytic_uniformization_transfer o) (analytic_anticommutator_transfer o) (analytic_uniformization_basic_condition o) (analytic_uniformization_h_transfer_criterion o) (analytic_uniformization_input2 o) (analytic_uniformization_assumption o) (analyticUniformization_lemma o) (analytic_uniformization_auxiliary_condition o) (uniformization_density_fact o) (analytic_uniformization_base2 o)
theorem analytic_derivation_descent_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.MinimalityFromInputs :=
  Siegel2.AnalyticUniformization.lie_subalgebra_bound_on_cover
theorem analytic_meet_dist (o : Hypotheses) : Siegel2.AnalyticUniformization.hMeetDist :=
  analytic_meet_dist_criterion o (lie_analytic_base o) (one_le_j o) (uniformization_jacobian_cube o)
theorem analytic_uniformization_h_transfer (o : Hypotheses) : Siegel2.AnalyticUniformization.IdentityPrincipleOnCover :=
  analytic_uniformization_h_criterion o (analytic_uniformization_lie_base o)
theorem analytic_uniformization_h_consequence (o : Hypotheses) : Siegel2.AnalyticUniformization.DerivativeSpanRigidity :=
  analytic_uniformization_h_transfer_criterion o (uniformization_jacobian_cube o) (analytic_uniformization_h_transfer o)
theorem analytic_uniformization_step (_o : Hypotheses) : Siegel2.AnalyticUniformization.RealSpanLieClosure :=
  Siegel2.AnalyticUniformization.span_closed_bracket_and_symplectic
theorem analytic_derivation_descent_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.ConstantFinrankOnConnected :=
  Siegel2.AnalyticUniformization.finrank_anticommutant_constant_proof
theorem derivation_descent3 (_o : Hypotheses) : Siegel2.AnalyticUniformization.hFamilyBound2 :=
  Siegel2.AnalyticUniformization.derivation_descent_proof
theorem analytic_consequence_of_derivation_descent (o : Hypotheses) : Siegel2.AnalyticUniformization.MinimalLieSubalgebraCriterion :=
  analytic_derivation_descent_criterion o (one_le_j o) (uniformization_jacobian_cube o) (analytic_meet_dist o) (analytic_uniformization_h_consequence o) (analytic_uniformization_step o) (analytic_derivation_descent_input o) (derivation_descent3 o)
theorem analytic_uniformization_supporting_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.existsTranscendenceBasis :=
  Siegel2.AnalyticUniformization.transcendence_basis_exists
theorem analytic_uniformization_base_property (_o : Hypotheses) : Siegel2.AnalyticUniformization.existsSeparableSystem :=
  Siegel2.AnalyticUniformization.radical_polynomial_family_exists
theorem analytic_point_morphisms_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.SolutionCoverFromInputs :=
  Siegel2.AnalyticUniformization.matched_locus_is_cover
theorem lie_analytic_dvd_extension_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.LocalSolutionFromImplicit :=
  Siegel2.AnalyticUniformization.matched_implicit_function_proof
theorem lie_analytic_dvd_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.ArithmeticComputability :=
  Siegel2.AnalyticUniformization.analytic_implicit_root_proof
theorem lie_analytic_extension (_o : Hypotheses) : Siegel2.AnalyticUniformization.InverseFunctionTheorem2 :=
  Siegel2.AnalyticUniformization.inverse_function_theorem_proof
theorem lie_analytic_dvd_extension_consequence (o : Hypotheses) : Siegel2.AnalyticUniformization.PointMapInjective :=
  lie_analytic_dvd_extension_criterion o (lie_analytic_dvd_input o) (lie_analytic_extension o)
theorem analytic_extension_criterion (_o : Hypotheses) : Siegel2.AnalyticUniformization.SectionCoverFromInputs :=
  Siegel2.AnalyticUniformization.local_branches_cover_proof
theorem analytic_extension_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.CompactFundamentalSet :=
  Siegel2.AnalyticUniformization.matched_compact_fundamental_set
theorem analytic_extension_consequence (o : Hypotheses) : Siegel2.AnalyticUniformization.FiniteLocalSectionCover :=
  analytic_extension_criterion o (lie_analytic_dvd_extension_consequence o) (analytic_extension_input o)
theorem analytic_point_morphisms (o : Hypotheses) : Siegel2.AnalyticUniformization.PointMorphisms :=
  analytic_point_morphisms_criterion o (analytic_uniformization_lie_base o) (lie_analytic_dvd_extension_consequence o) (analytic_extension_consequence o)
theorem analytic_uniformization_basic_property (_o : Hypotheses) : Siegel2.AnalyticUniformization.ComponentCoverFromAction :=
  Siegel2.AnalyticUniformization.connected_component_covering
theorem level_four_periodic_vectors_fixed2 (o : Hypotheses) : Siegel2.AnalyticUniformization.LevelFourPeriodicVectorsFixed :=
  analytic_uniformization_basic_property o (analytic_uniformization_lie_base o)
theorem analytic_uniformization_supporting_condition (_o : Hypotheses) : Siegel2.AnalyticUniformization.ZeroProductFromIdentityPrinciple :=
  Siegel2.AnalyticUniformization.analytic_zero_divisor_dichotomy
theorem analytic_paired_row_product (_o : Hypotheses) : Siegel2.AnalyticUniformization.pairedRowProduct :=
  Siegel2.AnalyticUniformization.zariski_closure_fibre_lift_proof
theorem binary_field2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.BinaryField :=
  Siegel2.AnalyticUniformization.R.binaryField_holds
theorem analytic_uniformization_auxiliary_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.LocalSectionFromInputs :=
  Siegel2.AnalyticUniformization.analytic_section_through_closed_set
theorem analytic_supporting_hypothesis (_o : Hypotheses) : Siegel2.AnalyticUniformization.FiberSurjectivityFromInputs :=
  Siegel2.AnalyticUniformization.algebraic_closure_step
theorem analytic_uniformization_supporting_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.UniformizationReduction2 :=
  Siegel2.AnalyticUniformization.zero_locus_fibre_assembly
theorem ladder_compactness (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaPolynomialCorrespondence :=
  Siegel2.AnalyticUniformization.ladder_compactness_holds
theorem analytic_uniformization_general_hypothesis (_o : Hypotheses) : Siegel2.AnalyticUniformization.PrimeIdealRealizationFromInputs :=
  Siegel2.AnalyticUniformization.prime_ideal_realization
theorem analytic_uniformization_general_property (_o : Hypotheses) : Siegel2.AnalyticUniformization.FinalBranchFromInputs :=
  Siegel2.AnalyticUniformization.final_branch_from_inputs2
theorem prime_filtration_family2 (o : Hypotheses) : Siegel2.PrimeFiltrationFamily :=
  Siegel2.AnalyticUniformization.prime_filtration_family_of_inputs (consequence_of_adapted_polynomial_basis o) (scheme_setting_applied o) (lambda_bounds_hold o) (analytic_uniformization_lie_base o) (analytic_uniformization_conjugation o) (conjugation_estimates o) (canonical_height_bound_for_induced_hom o) (analytic_consequence_of_derivation_descent o) (analytic_uniformization_supporting_input o) (analytic_uniformization_base_property o) (analytic_point_morphisms o) (analytic_extension_consequence o) (analytic_uniformization_base3 o) (level_four_periodic_vectors_fixed2 o) (analytic_uniformization_h_transfer o) (analytic_uniformization_supporting_condition o) (analytic_paired_row_product o) (binary_field2 o) (analytic_uniformization_auxiliary_input o) (analytic_supporting_hypothesis o) (analytic_uniformization_supporting_fact o) (ladder_compactness o) (analytic_uniformization_general_hypothesis o) (analytic_uniformization_general_property o)
theorem grid_decay_of_prime_filtration (o : Hypotheses) : Siegel2.GaloisTransportOfLieDomains :=
  Siegel2.CongruenceAndGaloisLifting.final_assembly5 (consequence_of_adapted_polynomial_basis o) (prime_filtration_family2 o) (local_uniformization2 o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (block_lie_products o) (auxiliary_hypothesis o) (auxiliary_statement_holds2 o) (arithmetic_computability3 o) (field_embedding_transfer5 o) (supporting_conditions2 o) (eventual_form_representation4 o) (inertia_finiteness3 o)
theorem galois_height_input (o : Hypotheses) : Siegel2.ThetaSpecialSetSpecification :=
  Siegel2.AnalyticInputs2.theta_special_set_specification (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (auxiliary_hypothesis o) (supporting_property o) (aux_index_holds o) (lie_domain_algebraicity2 o) (base_frame_auxiliary_input o) (grid_decay_of_prime_filtration o) (ten_pow_eight_le_T2 o) (preliminary_auxiliary_consequence o)
theorem counting_input (_o : Hypotheses) : Siegel2.Count2.GermCountingHypothesis :=
  Siegel2.Count2.exists_related_germ_pair
theorem count_finiteness_bound (_o : Hypotheses) : Siegel2.Count2.heightBound24 :=
  Siegel2.Count2.cone_chart_cover_holds
theorem count_uniform_bound (_o : Hypotheses) : Siegel2.Count2.WronskianJacobianBound :=
  Siegel2.Count2.power_series_analytic_holds
theorem optimal_assembled_bundle (o : Hypotheses) : MixedShimura2.GeometricAndArithmeticHypotheses :=
  ⟨(atypical_coefficient_assembly o), (base_of_substitution_and_derivatives2 o), (adapted_polynomial_basis o), (galois_action_of_scheme_setting o), (galois_action_computability_input o), (galois_action_on_domain_points_input o), (galois_action_of_prelim_auxiliary o), (galois_action_point_morphisms_input o), (grid_decay_of_prime_filtration o), (galois_height_input o), (lie_analytic_dvd_input o), (lie_analytic_extension o), (counting_input o), (count_finiteness_bound o), (count_uniform_bound o)⟩
theorem optimal_defect_monotonicity (o : Hypotheses) : MixedShimura2.AnalyticCoveringStatement :=
  MixedShimura2.consequence_of_chart_and_lattice_inputs (complex_structure_equivariance o) (weakly_special_chart o) (weakly_special_lattice o)
theorem optimal_intersection_stability (o : Hypotheses) : MixedShimura2.ProductCompatibilityStatement :=
  MixedShimura2.BlockLieProducts.block_product_locus_properties (prelim_auxiliary_hypothesis o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o)
theorem optimal_finitely_many_types (_o : Hypotheses) : MixedShimura2.IntegerSolutionBoundStatement :=
  MixedShimura2.ParabolicLieAlgebraBounds.exists_uniform_linear_system_bound
theorem optimal_weakly_special_closure (o : Hypotheses) : MixedShimura2.weightSpan :=
  MixedShimura2.ParabolicLieAlgebraBounds.pairedConstruction (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (polynomial_perturbation_bounds2 o) (prelim_scaling_input o) (prelim_reduction_hypothesis o) (places_four o) (substitution_invariance o) (lie_block_algebra_statement o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (mumford_tate_algebra o) (conjugation_transport o) (unipotent_decomposition o)
theorem optimal_level_structure_spec (o : Hypotheses) : MixedShimura2.SquareMatrix3 :=
  MixedShimura2.ParabolicLieAlgebraBounds.estimates_of_tangent_lift (prelim_auxiliary_hypothesis o) (tangent_lift o) (lie_block_algebra_statement o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (mumford_tate_algebra o) (conjugation_transport o) (unipotent_decomposition o) (weakly_special_lattice o) (optimal_weakly_special_closure o)
theorem optimal_galois_orbit_bound (o : Hypotheses) : MixedShimura2.OrbitDimensionAndIntersectionFormula :=
  MixedShimura2.combine_lie_domain_and_growth_bounds (mumford_tate_algebra o) (weakly_special_lattice o)
theorem optimal_height_lower_bound (o : Hypotheses) : MixedShimura2.rankInvariant :=
  MixedShimura2.scaleFactor5.block_lie_assembly (coeff_norm_holds o) (atypical_estimates o) (block_lie_products o) (lie_block_algebra_statement o) (complex_structure_equivariance o) (weakly_special_lattice o)
theorem optimal_point_counting (o : Hypotheses) : MixedShimura2.TangentSpaceEquationsStatement :=
  MixedShimura2.tangent_statement_of_inputs (complex_structure_equivariance o) (weakly_special_chart o)
theorem optimal_definable_family (o : Hypotheses) : MixedShimura2.BoundedLieGeneratorsStatement :=
  MixedShimura2.ParabolicLieAlgebraBounds.bounded_lie_generators_holds (prelim_auxiliary_hypothesis o) (lie_block_algebra_statement o) (jacobi_group_lift o) (complex_structure_equivariance o) (mumford_tate_algebra o) (conjugation_transport o) (unipotent_decomposition o) (optimal_weakly_special_closure o)
theorem optimal_lie_block_assembly (o : Hypotheses) : MixedShimura2.auxiliaryForms :=
  ⟨(lie_block_algebra_statement o), (jacobi_group_lift o), (mixed_coordinate_statement o), (complex_structure_equivariance o), (mumford_tate_algebra o), (conjugation_transport o), (unipotent_decomposition o), (weakly_special_chart o), (weakly_special_lattice o), (optimal_defect_monotonicity o), (optimal_intersection_stability o), (faithful_embeddings_from_columns o), (optimal_finitely_many_types o), (optimal_weakly_special_closure o), (optimal_level_structure_spec o), (mixed_ten_pow_eight_le_bound o), (mixed_sl_statement o), (optimal_galois_orbit_bound o), (optimal_height_lower_bound o), (optimal_point_counting o), (optimal_definable_family o), (bounded_projector_realization5 o)⟩
theorem optimal_minor_criterion (o : Hypotheses) : MixedShimura2.RelativeScaledBasisBound :=
  MixedShimura2.B.relative_scaled_basis_bound (scheme_setting_applied o)
theorem optimal_infinitesimal_action_minors (o : Hypotheses) : MixedShimura2.hBOne :=
  MixedShimura2.B.infinitesimal_minors_of_inputs (prelim_auxiliary_hypothesis o) (analyticUniformization_estimate o) (lie_block_algebra_statement o) (mixed_coordinate_statement o)
theorem optimal_analytic_input (_o : Hypotheses) : MixedShimura2.DuplicationModelHeightLowerBound :=
  MixedShimura2.B.duplication_height_lower_bound_holds
theorem optimal_tangent_rank_bound (o : Hypotheses) : MixedShimura2.unipotentGrowth :=
  MixedShimura2.B.theta_bound_of_auxiliary_estimates (base_of_substitution_and_derivatives2 o) (adapted_polynomial_basis o) (first_aux_index o) (tangent_lift o) (galois_action_of_scheme_setting o) (optimal_analytic_input o)
theorem optimal_algebraic_closure (o : Hypotheses) : MixedShimura2.ThetaTransformationLaw :=
  MixedShimura2.G.extendedGroupLaw (coeff_norm_holds o) (prelim_auxiliary_hypothesis o)
theorem optimal_component_count (o : Hypotheses) : MixedShimura2.isBoundedMeasurable2 :=
  MixedShimura2.B.stage_bound_of_value_context (prelim_auxiliary_hypothesis o) (aux_index_holds o) (tangent_lift o) (lie_block_algebra_statement o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (optimal_minor_criterion o) (optimal_infinitesimal_action_minors o) (optimal_algebraic_closure o)
theorem optimal_degree_bound (o : Hypotheses) : MixedShimura2.GaloisTransportExistence :=
  MixedShimura2.G.galois_transport_existence_of_inputs (coeff_norm_holds o) (mixed_coordinate_statement o) (optimal_minor_criterion o) (optimal_infinitesimal_action_minors o)
theorem optimal_complexity_bound (o : Hypotheses) : MixedShimura2.GaloisTransportGroupoid :=
  MixedShimura2.G.transport_groupoid_of_inputs (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (jacobi_group_lift o) (mixed_coordinate_statement o) (optimal_intersection_stability o) (optimal_infinitesimal_action_minors o)
theorem optimal_unlikely_intersection (o : Hypotheses) : MixedShimura2.GaloisTransportUnique :=
  MixedShimura2.G.transport_unique_of_inputs (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (jacobi_group_lift o) (mixed_coordinate_statement o) (optimal_minor_criterion o) (optimal_infinitesimal_action_minors o)
theorem optimal_anomalous_locus (o : Hypotheses) : MixedShimura2.TransportPreservesDimension :=
  MixedShimura2.G.transport_preserves_dim_holds (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_minor_criterion o) (optimal_infinitesimal_action_minors o)
theorem optimal_special_closure (o : Hypotheses) : MixedShimura2.GaloisTransportExists :=
  MixedShimura2.G.galois_action_of_theta_compatibility (coeff_norm_holds o) (optimal_infinitesimal_action_minors o) (optimal_degree_bound o)
theorem optimal_theta_input (_o : Hypotheses) : MixedShimura2.LocalSetupExists :=
  MixedShimura2.K.algebraic_independence_witness
theorem optimal_modular_form_input (_o : Hypotheses) : MixedShimura2.AnalyticCoverDimensionBound :=
  MixedShimura2.K.dimension_bound_of_cover
theorem optimal_polynomial_relation_input (_o : Hypotheses) : MixedShimura2.hLambdaR :=
  MixedShimura2.FieldDegreeStatement.ratio_rank_descent
theorem optimal_subvariety_base (o : Hypotheses) : MixedShimura2.TaggedLimitProperty :=
  MixedShimura2.FieldDegreeStatement.generic_criterion_of_specs (consequence_of_base_frame_input o) (generic_extension_of_finite_type2 o)
theorem optimal_derivation_bounded_relations (_o : Hypotheses) : MixedShimura2.DerivationFromBoundedRelations :=
  MixedShimura2.K.jets
theorem optimal_wronskian_input (_o : Hypotheses) : MixedShimura2.RankLocusEquationsStatement :=
  MixedShimura2.stabilizerMonoid.exists_eval_det_ne_zero_of_indep
theorem optimal_wronskian_vanishing (o : Hypotheses) : MixedShimura2.GaloisBoundedFinitenessStatement :=
  MixedShimura2.GaloisFinitenessProof.galois_bounded_finiteness (base_frame_consequence o) (dyadicThetaDependence_holds o)
theorem optimal_zero_estimate_input (_o : Hypotheses) : MixedShimura2.ProjectedTransportBound :=
  MixedShimura2.K.ClosedLatticeEmbedding.translation_action_coordinates
theorem optimal_theta_assembly (o : Hypotheses) : MixedShimura2.Inputs2 :=
  ⟨(optimal_theta_input o), (optimal_modular_form_input o), (optimal_polynomial_relation_input o), (optimal_subvariety_base o), (optimal_derivation_bounded_relations o), (optimal_wronskian_input o), (optimal_wronskian_vanishing o), (optimal_zero_estimate_input o)⟩
theorem optimal_theta_composite (o : Hypotheses) : MixedShimura2.IsTaylorDominated :=
  (MixedShimura2.C.glue2 (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_theta_assembly o) (optimal_infinitesimal_action_minors o) (optimal_tangent_rank_bound o) (optimal_component_count o) (optimal_anomalous_locus o) (optimal_special_closure o)).1
theorem optimal_nested_composite (o : Hypotheses) : MixedShimura2.BoundedDiagonalTorsion :=
  ((MixedShimura2.C.glue2 (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_theta_assembly o) (optimal_infinitesimal_action_minors o) (optimal_tangent_rank_bound o) (optimal_component_count o) (optimal_anomalous_locus o) (optimal_special_closure o)).2).1
theorem optimal_height_comparison (o : Hypotheses) : MixedShimura2.uniformThetaSelfBound :=
  MixedShimura2.C.closed_iff_common_zero_locus (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_theta_assembly o) (optimal_infinitesimal_action_minors o) (optimal_component_count o) (optimal_theta_composite o) (optimal_nested_composite o)
theorem optimal_defining_matrix_height (o : Hypotheses) : MixedShimura2.DefiningMatrixHeightBound :=
  MixedShimura2.C.defining_matrix_height_bound2 (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_component_count o) (optimal_height_comparison o)
theorem optimal_matrix_entry_bound (o : Hypotheses) : MixedShimura2.ThetaModelExistence :=
  MixedShimura2.C.theta_model_existence_of_inputs (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_infinitesimal_action_minors o) (optimal_tangent_rank_bound o) (optimal_component_count o) (optimal_height_comparison o)
theorem optimal_galois_degree_bound (o : Hypotheses) : MixedShimura2.AnalyticCurveStatement :=
  MixedShimura2.C.exists_monomial_coordinate_data (optimal_lie_block_assembly o) (optimal_infinitesimal_action_minors o) (optimal_component_count o)
theorem optimal_orbit_size_bound (o : Hypotheses) : MixedShimura2.MonomialCoordinateCompatibility :=
  MixedShimura2.C.approx_parallelogram_limit_of_inputs (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_theta_assembly o) (optimal_infinitesimal_action_minors o) (optimal_component_count o) (optimal_nested_composite o)
theorem optimal_large_orbit (o : Hypotheses) : MixedShimura2.ThetaModelSpecStatement :=
  MixedShimura2.C.theta_model_spec_of_inputs (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_infinitesimal_action_minors o) (optimal_tangent_rank_bound o) (optimal_component_count o) (optimal_anomalous_locus o) (optimal_special_closure o) (optimal_nested_composite o) (optimal_height_comparison o) (optimal_orbit_size_bound o)
theorem optimal_finiteness_reduction (o : Hypotheses) : MixedShimura2.BoundedModelPairsExist :=
  MixedShimura2.C.bounded_model_pairs_of_inputs (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_infinitesimal_action_minors o) (optimal_tangent_rank_bound o) (optimal_component_count o) (optimal_special_closure o) (optimal_height_comparison o)
theorem optimal_finiteness_of_maximal (o : Hypotheses) : MixedShimura2.IntegerPointCurveStatement :=
  MixedShimura2.scaleFactor5.counting_statement_from_axioms (counting_input o) (count_finiteness_bound o) (count_uniform_bound o)
theorem optimal_minor_assembly (o : Hypotheses) : MixedShimura2.factorization3 :=
  ⟨(optimal_minor_criterion o), (optimal_infinitesimal_action_minors o), (optimal_analytic_input o), (optimal_tangent_rank_bound o), (optimal_algebraic_closure o), (optimal_component_count o), (optimal_degree_bound o), (optimal_complexity_bound o), (optimal_unlikely_intersection o), (optimal_anomalous_locus o), (optimal_special_closure o), (optimal_theta_composite o), (optimal_nested_composite o), (optimal_height_comparison o), (optimal_defining_matrix_height o), (optimal_matrix_entry_bound o), (optimal_galois_degree_bound o), (optimal_orbit_size_bound o), (optimal_large_orbit o), (optimal_finiteness_reduction o), (optimal_finiteness_of_maximal o)⟩
theorem optimal_family_uniformity (o : Hypotheses) : MixedShimura2.UltralimitSpecializationStatement :=
  MixedShimura2.ultralimit_specialization_holds (optimal_assembled_bundle o) (optimal_theta_assembly o) (optimal_minor_assembly o)
theorem optimal_fiber_dimension (o : Hypotheses) : MixedShimura2.boundedSectionSpan :=
  MixedShimura2.bounded_section_span_of_inputs (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_theta_assembly o) (optimal_minor_assembly o)
theorem optimal_generic_fiber (o : Hypotheses) : MixedShimura2.optFiniteOfCoreAndLift :=
  MixedShimura2.theta_finiteness_holds (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_minor_assembly o) (optimal_family_uniformity o) (optimal_fiber_dimension o)
theorem optimal_fiber_composite (o : Hypotheses) : MixedShimura2.hasModularRealizations :=
  (MixedShimura2.AnalyticUniformization.all_statements_of_inputs (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_theta_assembly o) (optimal_minor_assembly o)).1
theorem optimal_isogeny_bound (o : Hypotheses) : MixedShimura2.AnalyticFamilyThroughPointsStatement :=
  MixedShimura2.weightedOrderSum.analytic_family_statement_of_inputs (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_theta_assembly o) (optimal_minor_assembly o) (optimal_fiber_composite o) (optimal_family_uniformity o)
theorem optimal_endomorphism_bound (o : Hypotheses) : MixedShimura2.boundedThetaComparisonData :=
  MixedShimura2.bounded_theta_comparison_of_inputs (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_theta_assembly o) (optimal_minor_assembly o) (optimal_fiber_composite o) (optimal_family_uniformity o) (optimal_isogeny_bound o)
theorem optimal_polarization_bound (o : Hypotheses) : MixedShimura2.CurveAtypicalityStatement :=
  MixedShimura2.curve_atypicality_holds (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_theta_assembly o) (optimal_minor_assembly o) (optimal_fiber_composite o)
theorem optimal_period_bound (o : Hypotheses) : MixedShimura2.GrowthStatement :=
  MixedShimura2.growth_statement_of_inputs2 (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_minor_assembly o)
theorem optimal_siegel_domain_bound (o : Hypotheses) : MixedShimura2.PointCountingStatement :=
  MixedShimura2.counting_family_reduction (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_theta_assembly o) (optimal_minor_assembly o) (optimal_polarization_bound o) (optimal_period_bound o)
theorem optimal_reduction_theory (o : Hypotheses) : MixedShimura2.AdaptedValuationEstimates :=
  MixedShimura2.adapted_valuation_estimates_of_bounds (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_siegel_domain_bound o)
theorem optimal_induced_hom_family (o : Hypotheses) : MixedShimura2.InducedHomFamilyExists :=
  MixedShimura2.uniform_family_holds (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_theta_assembly o) (optimal_minor_assembly o) (optimal_family_uniformity o) (optimal_endomorphism_bound o) (optimal_reduction_theory o)
theorem optimal_uniformization_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.JetIndex :=
  MixedShimura2.AnalyticUniformization.jetIndex_package
theorem analytic_uniformization_lie_consequence (o : Hypotheses) : Siegel2.AnalyticUniformization.CoverIsCoveringMap :=
  analytic_uniformization_h_property o (analytic_uniformization_lie_base o)
theorem analytic_uniformization_composite (o : Hypotheses) : Siegel2.AnalyticUniformization.AnalyticLiftingUpperHalfPlane :=
  analytic_uniformization_h_input o (analytic_uniformization_lie_base o) (analytic_uniformization_lie_consequence o)
theorem recursive_bound_spec_holds (o : Hypotheses) : Siegel2.AnalyticUniformization.recursive_bound_spec :=
  analytic_uniformization_h_condition o (analytic_uniformization_base3 o)
theorem analytic_operator_anticommutators (o : Hypotheses) : Siegel2.AnalyticUniformization.OperatorAnticommutators :=
  analytic_operator_anticommutators_criterion o (analytic_anticommutator_input o)
theorem analytic_square_condition (_o : Hypotheses) : Siegel2.AnalyticUniformization.MatrixInvDetDerivative :=
  Siegel2.AnalyticUniformization.matrix_inv_det_deriv_holds
theorem analytic_adjoint_pairs (o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointPairs :=
  analytic_adjoint_pairs_criterion o (lie_analytic_base o) (analytic_square_condition o) (analytic_adjoint_pairs_input o)
theorem analytic_consequence_of_adjoint_pairs (o : Hypotheses) : Siegel2.AnalyticUniformization.LogGramDetSubharmonicity :=
  analytic_adjoint_pairs_transfer o (lie_analytic_base o) (uniformization_jacobian_cube o) (analytic_adjoint_pairs o)
theorem analytic_uniformization_consequence (o : Hypotheses) : Siegel2.AnalyticUniformization.ProductExpansionNormBounds :=
  analytic_uniformization_implication o (analytic_uniformization_transfer_input o)
theorem analytic_transfer_consequence (o : Hypotheses) : Siegel2.AnalyticUniformization.HeightLogBoundNearCusp :=
  analytic_uniformization_transfer o (analytic_uniformization_lie_base o) (analytic_uniformization_composite o) (analytic_uniformization_consequence o)
theorem analytic_anticommutator_consequence (o : Hypotheses) : Siegel2.AnalyticUniformization.SubharmonicConstancy :=
  analytic_anticommutator_transfer o (recursive_bound_spec_holds o) (analytic_operator_anticommutators o) (analytic_transfer_consequence o)
theorem clifford_sums_estimate (o : Hypotheses) : Siegel2.AnalyticUniformization.LatticeSpanProperty :=
  analytic_uniformization_input2 o (uniformization_jacobian_cube o) (analytic_uniformization_fact o) (analytic_consequence_of_adjoint_pairs o) (analytic_anticommutator_consequence o) (analytic_uniformization_basic_condition o) (analytic_uniformization_h_consequence o)
theorem analytic_uniformization_assembled (o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointRepresentationExists :=
  analytic_uniformization_condition o (lie_analytic_base o) (one_le_j o) (lambda_bounds_hold o) (uniformization_jacobian_cube o) (analytic_meet_dist o)
theorem gradient_stability3 (_o : Hypotheses) : Siegel2.AnalyticUniformization.hHost :=
  Siegel2.AnalyticUniformization.exists_holomorphic_locus_chart
theorem uniformization_integral_scaling (o : Hypotheses) : Siegel2.AnalyticUniformization.IntegralScalingHeightBound :=
  analytic_uniformization_auxiliary_input o (analytic_uniformization_base3 o) (analytic_extension_consequence o)
theorem uniformization_scaling_consequence (o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaAnalyticProperties :=
  analytic_uniformization_premise o (analyticUniformization_estimate o)
theorem uniformization_norm_estimate (o : Hypotheses) : Siegel2.AnalyticUniformization.transformLaw :=
  analytic_uniformization_auxiliary_fact o (galois_action_of_prelim_auxiliary o) (lambda_bounds_hold o) (analytic_uniformization_lie_base o) (uniformization_scaling_consequence o) (analytic_uniformization_general_input o)
theorem uniformization_chart_bound (o : Hypotheses) : Siegel2.AnalyticUniformization.ActionDerivativeFormula :=
  analytic_uniformization_basic_fact o (lie_analytic_base o) (analytic_uniformization_lie_base o)
theorem monodromy_membership (_o : Hypotheses) : Siegel2.AnalyticUniformization.monodromyMembershipFromInputs :=
  Siegel2.AnalyticUniformization.conjugation_invariance_theorem
theorem imported_constant_zero (_o : Hypotheses) : Siegel2.AnalyticUniformization.importedConstantZero :=
  Siegel2.AnalyticUniformization.linear_ode_zero_uniqueness_proof
theorem log_deriv_props (_o : Hypotheses) : Siegel2.AnalyticUniformization.logDerivPropsFromCalculus :=
  Siegel2.AnalyticUniformization.log_derivative_matrix_proof
theorem uniformization_compact_bound (o : Hypotheses) : Siegel2.AnalyticUniformization.normSeminormProps :=
  log_deriv_props o (lie_analytic_base o) (analytic_square_condition o)
theorem uniformization_etale_specialization (o : Hypotheses) : Siegel2.AnalyticUniformization.hMonoParams :=
  monodromy_membership o (lie_analytic_base o) (analytic_square_condition o) (imported_constant_zero o) (uniformization_compact_bound o)
theorem modular_rel_of_countable_zeros (_o : Hypotheses) : Siegel2.AnalyticUniformization.CoverInertConjugateImplication :=
  Siegel2.AnalyticUniformization.local_core_holds
theorem uniformization_height_size (o : Hypotheses) : Siegel2.AnalyticUniformization.HeightSizeComparisons :=
  modular_rel_of_countable_zeros o (lie_analytic_base o) (analytic_uniformization_h_transfer o)
theorem analytic_theta_height_parallelogram_bounds (_o : Hypotheses) : Siegel2.AnalyticUniformization.hNPos4 :=
  Siegel2.AnalyticUniformization.noetherian_dimension_theory
theorem evaluation_bound_from_transfer (_o : Hypotheses) : Siegel2.AnalyticUniformization.EvaluationBoundFromTransfer :=
  Siegel2.AnalyticUniformization.curve_extension_holds
theorem relation_from_inverse_function (_o : Hypotheses) : Siegel2.AnalyticUniformization.relationFromInverseFunction :=
  Siegel2.AnalyticUniformization.line_restriction_from_inputs
theorem uniformization_zero_count_bound (o : Hypotheses) : Siegel2.AnalyticUniformization.algebraicRelationRestricts :=
  relation_from_inverse_function o (lie_analytic_extension o)
theorem algebraicity_from_closure (_o : Hypotheses) : Siegel2.AnalyticUniformization.algebraicityFromClosure :=
  Siegel2.AnalyticUniformization.zero_product_algebraic_proof
theorem uniformization_extrapolation (o : Hypotheses) : Siegel2.AnalyticUniformization.algebraicityFromRelation :=
  algebraicity_from_closure o (theta_translate_norm_bounds o)
theorem uniformization_interpolation (o : Hypotheses) : Siegel2.AnalyticUniformization.NormalizedEvaluationBound :=
  evaluation_bound_from_transfer o (analytic_theta_height_parallelogram_bounds o) (uniformization_zero_count_bound o) (uniformization_extrapolation o) (analytic_uniformization_supporting_input o)
theorem implicit_data (_o : Hypotheses) : Siegel2.AnalyticUniformization.ImplicitDataFromInputs :=
  Siegel2.AnalyticUniformization.tangent_derivative_holds
theorem uniformization_vanishing_order (o : Hypotheses) : Siegel2.AnalyticUniformization.ImplicitDataFromFrame :=
  implicit_data o (lie_analytic_dvd_input o) (analytic_theta_height_parallelogram_bounds o) (analytic_uniformization_base_property o)
theorem section_data (_o : Hypotheses) : Siegel2.AnalyticUniformization.SectionDataFromInputs :=
  Siegel2.AnalyticUniformization.local_nonvanishing_holds
theorem uniformization_multiplicity_bound (o : Hypotheses) : Siegel2.AnalyticUniformization.SectionDataFromImplicit :=
  section_data o (lie_analytic_base o) (lie_analytic_extension o)
theorem section_data_properties (_o : Hypotheses) : Siegel2.AnalyticUniformization.SectionDataPropertiesFromInputs :=
  Siegel2.AnalyticUniformization.tangent_lift_holds2
theorem derivative_algebraicity (_o : Hypotheses) : Siegel2.AnalyticUniformization.derivativeAlgebraicityFromInputs :=
  Siegel2.AnalyticUniformization.derivative_algebraicity_proof
theorem uniformization_auxiliary_function (o : Hypotheses) : Siegel2.AnalyticUniformization.hSmulUnit :=
  derivative_algebraicity o (theta_translate_norm_bounds o) (analytic_uniformization_base_property o)
theorem uniformization_aux_coefficients (o : Hypotheses) : Siegel2.AnalyticUniformization.SectionDataProperties :=
  section_data_properties o (theta_translate_norm_bounds o) (analytic_theta_height_parallelogram_bounds o) (uniformization_zero_count_bound o) (uniformization_extrapolation o) (uniformization_auxiliary_function o)
theorem transition_matrix (_o : Hypotheses) : Siegel2.AnalyticUniformization.TransitionMatrixFromInputs :=
  Siegel2.AnalyticUniformization.block_derivative_formula_holds
theorem uniformization_schwarz_lemma (o : Hypotheses) : Siegel2.AnalyticUniformization.BlockDerivativeFormula :=
  transition_matrix o (lie_analytic_base o) (analytic_square_condition o) (theta_translate_norm_bounds o) (uniformization_zero_count_bound o) (uniformization_extrapolation o) (uniformization_auxiliary_function o)
theorem log_deriv_lie_algebra (_o : Hypotheses) : Siegel2.AnalyticUniformization.logDerivLieAlgebraFromInputs :=
  Siegel2.AnalyticUniformization.matrix_differential_assembly_proof
theorem local_frame (_o : Hypotheses) : Siegel2.AnalyticUniformization.localFrameFromInputs :=
  Siegel2.AnalyticUniformization.maximal_independent_reduction
theorem uniformization_cauchy_estimate (o : Hypotheses) : Siegel2.AnalyticUniformization.normSubmultiplicative :=
  local_frame o (lie_analytic_base o) (theta_translate_norm_bounds o) (analytic_theta_height_parallelogram_bounds o)
theorem span_constancy_from_ode (_o : Hypotheses) : Siegel2.AnalyticUniformization.spanConstancyFromODE :=
  Siegel2.AnalyticUniformization.matrix_form_derivative_structure
theorem uniformization_taylor_bound (o : Hypotheses) : Siegel2.AnalyticUniformization.normMonotone :=
  span_constancy_from_ode o (imported_constant_zero o)
theorem uniformization_action_minors (o : Hypotheses) : Siegel2.AnalyticUniformization.hBOne :=
  log_deriv_lie_algebra o (theta_translate_norm_bounds o) (analytic_theta_height_parallelogram_bounds o) (uniformization_compact_bound o) (uniformization_cauchy_estimate o) (uniformization_taylor_bound o)
theorem flag_derivative_vanishing (_o : Hypotheses) : Siegel2.AnalyticUniformization.FlagDerivativeVanishingFromInputs :=
  Siegel2.AnalyticUniformization.local_matrix_bound_holds
theorem uniformization_rank_bound (o : Hypotheses) : Siegel2.AnalyticUniformization.truncationTailBound :=
  flag_derivative_vanishing o (lie_analytic_base o)
theorem norm_slice_decomposition (_o : Hypotheses) : Siegel2.AnalyticUniformization.normSliceDecomposition :=
  Siegel2.AnalyticUniformization.evaluation_rank_bound_proof
theorem uniformization_closing_bound (o : Hypotheses) : Siegel2.AnalyticUniformization.ZeroLocusRealization :=
  analytic_supporting_hypothesis o (scheme_setting_applied o) (binary_field2 o)
theorem optimal_uniformization_ext (o : Hypotheses) : MixedShimura2.AnalyticUniformization.Ext :=
  ⟨(analytic_uniformization_lie_base o), (analytic_uniformization_composite o), (recursive_bound_spec_holds o), (analytic_uniformization_h_transfer o), (analytic_operator_anticommutators o), (analytic_uniformization_base3 o), (analytic_uniformization_transfer_input o), (one_le_j o), (lambda_bounds_hold o), (uniformization_jacobian_cube o), (lie_analytic_base o), (analytic_meet_dist o), (analytic_square_condition o), (analytic_uniformization_fact o), (clifford_sums_estimate o), (analytic_uniformization_assembled o), (analyticUniformization_lemma o), (analytic_uniformization_step o), (gradient_stability3 o), (analytic_consequence_of_derivation_descent o), (lie_block_algebra_statement o), (jacobi_group_lift o), (prelim_auxiliary_hypothesis o), (mixed_coordinate_statement o), (lie_domain_transport_by_iso o), (complex_structure_equivariance o), (conjugation_transport o), (unipotent_decomposition o), (canonical_height_bound_for_induced_hom o), (atypical_estimates o), (energy_valuation_bounds2 o), (algebraic_integer_galois3 o), (theta_translate_norm_bounds o), (polynomial_perturbation_bounds2 o), (coeff_norm_holds o), (optimal_infinitesimal_action_minors o), (mumford_tate_algebra o), (optimal_component_count o), (optimal_height_comparison o), (aux_index_holds o), (analytic_uniformization_supporting_input o), (analytic_uniformization_base_property o), (lie_analytic_extension o), (analytic_point_morphisms o), (analytic_paired_row_product o), (binary_field2 o), (uniformization_integral_scaling o), (optimal_minor_criterion o), (uniformization_scaling_consequence o), (analyticUniformization_component o), (uniformization_norm_estimate o), (uniformization_chart_bound o), (scheme_setting_applied o), (optimal_tangent_rank_bound o), (analytic_uniformization_conjugation o), (level_four_periodic_vectors_fixed2 o), (uniformization_etale_specialization o), (uniformization_height_size o), (analytic_theta_height_parallelogram_bounds o), (uniformization_interpolation o), (uniformization_vanishing_order o), (uniformization_multiplicity_bound o), (uniformization_aux_coefficients o), (uniformization_schwarz_lemma o), (uniformization_action_minors o), (uniformization_rank_bound o), (norm_slice_decomposition o), (weakly_special_lattice o), (uniformization_closing_bound o), (uniformization_compact_bound o), (lie_analytic_dvd_input o), (uniformization_auxiliary_function o), (optimal_defect_monotonicity o), (optimal_derivation_bounded_relations o)⟩
theorem optimal_composite_extension (o : Hypotheses) : MixedShimura2.ClosedZeroLocusOfGrowthBound :=
  ((MixedShimura2.AnalyticUniformization.main_theorem_of_packages (optimal_uniformization_input o) (optimal_uniformization_ext o)).1).1
theorem optimal_extension_bound (o : Hypotheses) : MixedShimura2.FullFinitenessImpliesMixedStatement :=
  MixedShimura2.ProjectiveTransfer.pure_case_transfer_of_inputs (atypical_coefficient_assembly o) (lie_block_algebra_statement o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (mumford_tate_algebra o) (conjugation_transport o) (faithful_embeddings_from_columns o) (optimal_zero_estimate_input o) (optimal_infinitesimal_action_minors o) (optimal_tangent_rank_bound o) (optimal_component_count o) (optimal_defining_matrix_height o) (optimal_matrix_entry_bound o) (optimal_orbit_size_bound o) (optimal_large_orbit o) (optimal_composite_extension o)
theorem optimal_sub_extension (o : Hypotheses) : MixedShimura2.ProjectiveTransfer.MixedTransferStatement :=
  MixedShimura2.ProjectiveTransfer.mixed_transfer_via_descent (atypical_coefficient_assembly o) (lie_block_algebra_statement o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (mumford_tate_algebra o) (conjugation_transport o) (unipotent_decomposition o) (weakly_special_chart o) (optimal_defect_monotonicity o) (optimal_zero_estimate_input o) (optimal_infinitesimal_action_minors o) (optimal_tangent_rank_bound o) (optimal_component_count o) (optimal_matrix_entry_bound o) (optimal_orbit_size_bound o) (optimal_large_orbit o) (optimal_composite_extension o)
theorem optimal_extension_closure (o : Hypotheses) : MixedShimura2.CurveInvarianceStatement :=
  MixedShimura2.curve_invariance_of_inputs (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_minor_assembly o) (optimal_polarization_bound o) (optimal_period_bound o)
theorem special_base_input (_o : Hypotheses) : MixedShimura2.Special2.WeightedTensor :=
  MixedShimura2.Special2.K.weighted_tensor_holds
theorem integral_scaling_height_bound (_o : Hypotheses) : ThetaMatrixArithmetic.IntegralScalingHeightBound :=
  ThetaMatrixArithmetic.exists_integral_scaling_height_bound
theorem bounded_field_extension2 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement :=
  Siegel2.uniformHeightOrSubspace.AnalyticRigidity.bounded_field_extension_holds (integral_scaling_height_bound o)
theorem global_sections (o : Hypotheses) : MixedShimura2.Special2.GlobalSections2 :=
  MixedShimura2.Special2.projective_height_properties (bounded_field_extension2 o)
theorem special_level_mod_vector (o : Hypotheses) : MixedShimura2.Special2.ResidueBox.PolynomialRelationsAndFlowInvariance :=
  MixedShimura2.Special2.ResidueBox.polynomial_relations_and_flow_invariance (mumford_tate_algebra o)
theorem special_level_mod_input (_o : Hypotheses) : MixedShimura2.Special2.ResidueBox.ExistsSeparatingRelations :=
  MixedShimura2.Special2.ResidueBox.ratIndicator
theorem special_level_reduction (o : Hypotheses) : MixedShimura2.Special2.DerivationInputsReduction :=
  MixedShimura2.Special2.ResidueBox.hSizeEq2 (optimal_tangent_rank_bound o) (optimal_component_count o) (special_level_mod_vector o) (special_level_mod_input o)
theorem special_place_extension (_o : Hypotheses) : MixedShimura2.Special2.hNeg :=
  MixedShimura2.Special2.K.exists_nested_height_subfields
theorem log_jacobian_height_bound3 (_o : Hypotheses) : MixedShimura2.Special2.K.LogJacobianHeightBound :=
  MixedShimura2.Special2.K.log_jacobian_height_bound
theorem optimal_subvariety_sections (o : Hypotheses) : MixedShimura2.Special2.DerivationHeightStatement :=
  MixedShimura2.Special2.K.ultrafilter_bound_of_log_jacobian (global_sections o) (log_jacobian_height_bound3 o)
theorem special_place_bound (o : Hypotheses) : MixedShimura2.Special2.GenericPointHeightStatement :=
  MixedShimura2.Special2.generic_point_height_bound (global_sections o) (bounded_field_extension2 o) (special_place_extension o) (optimal_subvariety_sections o)
theorem special_valuation_bound (o : Hypotheses) : MixedShimura2.Special2.ThetaHeightBound4 :=
  MixedShimura2.Special2.of_global_sections_and_extension_bound (global_sections o) (bounded_field_extension2 o) (special_place_bound o)
theorem special_valuation_input (_o : Hypotheses) : MixedShimura2.Special2.SolutionCurveVanishing :=
  MixedShimura2.Special2.derivation_lifts_to_analytic
theorem special_derivation_bounded_relations (_o : Hypotheses) : MixedShimura2.Special2.DerivationFromBoundedRelations :=
  ((MixedShimura2.IsKeyConsistent.special_theta_results).2).1
theorem special_derivation_input (_o : Hypotheses) : MixedShimura2.Special2.LocalDerivativeMatrixBound :=
  (((MixedShimura2.IsKeyConsistent.special_theta_results).2).2).1
theorem key_consistency (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.galoisClosedDescent :=
  Siegel2.IsKeyConsistent.galois_fixed_locus_defined_over (base_frame_consequence o)
theorem special_kernel_bound (o : Hypotheses) : MixedShimura2.Special2.GaloisEquivarianceOfCharpoly :=
  MixedShimura2.Special2.final_statement_of_inputs3 (prelim_auxiliary_hypothesis o) (lambda_bounds_hold o) (analytic_uniformization_lie_base o) (uniformization_jacobian_cube o) (lie_analytic_dvd_input o) (lie_analytic_extension o) (key_consistency o) (jacobi_group_lift o) (mixed_coordinate_statement o) (mumford_tate_algebra o) (optimal_infinitesimal_action_minors o) (optimal_tangent_rank_bound o) (optimal_component_count o) (optimal_special_closure o) (optimal_height_comparison o)
theorem special_kernel_input (_o : Hypotheses) : MixedShimura2.Special2.ThetaMonomialRationality :=
  MixedShimura2.Special2.K.weight_compatibility_holds
theorem special_lifting_input (_o : Hypotheses) : MixedShimura2.Special2.DeterminantRatioDichotomy :=
  MixedShimura2.growthMultiplier.rational_inverse_proof
theorem special_lifting (o : Hypotheses) : MixedShimura2.Special2.HeightBoundStatement5 :=
  special_level_reduction o (global_sections o) (special_valuation_bound o) (special_place_extension o) (optimal_subvariety_sections o) (special_valuation_input o) (special_derivation_bounded_relations o) (special_derivation_input o) (special_kernel_bound o) (special_kernel_input o) (special_lifting_input o) (mumford_tate_algebra o)
theorem special_lift_consequence (o : Hypotheses) : MixedShimura2.Special2.UniformLevelExistenceAssembly :=
  MixedShimura2.PointedDifferentialAlgebra.statement_of_large_index (global_sections o)
theorem general_field_level_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.FrobeniusCharacterization :=
  Siegel2.Relations2.general_level_bound_of_input (first_aux_index o)
theorem dyadic_theta_frame2 (o : Hypotheses) : Siegel2.ThetaAndLieBounds.Frame :=
  ⟨(coeff_norm_holds o), (prelim_auxiliary_hypothesis o), (atypical_estimates o), (local_uniformization2 o), (polynomial_perturbation_bounds2 o), (stabilizer_finiteness o), (subalgebra_gradient_models2 o), (galois_twist_scalars o), (energy_valuation_bounds2 o), (minimal_lie_domain_properties2 o), (block_lie_products o), (lie_domain_transport_by_iso o), (prelim_scaling_input o), (prelim_reduction_hypothesis o), (places_four o), (substitution_invariance o), (orbit_distance o), (consequence_of_substitution_invariance o), (base_of_substitution_and_derivatives2 o), (adapted_polynomial_basis o), (galois_action_of_scheme_setting o), (galois_action_on_domain_points_input o), (galois_action_of_prelim_auxiliary o), (grid_decay_of_prime_filtration o)⟩
theorem theta_matrix_jacobian_transfer (_o : Hypotheses) : ThetaMatrixArithmetic.AnalyticRigidity :=
  ThetaMatrixArithmetic.jacobian_transfer2
theorem mixed_arithmetic_ext (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.Ext :=
  ⟨(dyadic_theta_frame2 o), (integral_scaling_height_bound o), (theta_matrix_jacobian_transfer o), ⟨(lie_block_algebra_statement o), ⟨(jacobi_group_lift o), ⟨(mixed_coordinate_statement o), ⟨(complex_structure_equivariance o), ⟨(mumford_tate_algebra o), ⟨(conjugation_transport o), (unipotent_decomposition o)⟩⟩⟩⟩⟩⟩, (optimal_finitely_many_types o), ⟨(optimal_minor_criterion o), ⟨(optimal_infinitesimal_action_minors o), ⟨(optimal_analytic_input o), ⟨(optimal_tangent_rank_bound o), ⟨(optimal_component_count o), (optimal_special_closure o)⟩⟩⟩⟩⟩, ⟨(optimal_degree_bound o), ⟨(optimal_complexity_bound o), (optimal_anomalous_locus o)⟩⟩⟩
theorem galois_enclosure_with_lifts (_o : Hypotheses) : ThetaMatrixArithmetic.PointMorphisms :=
  ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts
theorem mixed_arithmetic_height_bound (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.HeightAxioms :=
  MixedShimura2.MixedArithmeticBounds.I.heightAxioms_of_globalSections (galois_enclosure_with_lifts o) (global_sections o)
theorem mixed_arithmetic_degree_input (_o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.ParallelogramFromHypotheses :=
  MixedShimura2.MixedArithmeticBounds.I.theta_parallelogram_bounds
theorem special_paired_flag_transfer (_o : Hypotheses) : MixedShimura2.Special2.HasPairedFlagTransfer :=
  MixedShimura2.ValuationGaloisDescent.translateWitt
theorem mixed_arithmetic_norm_input (_o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.thetaCoordAt :=
  MixedShimura2.MixedArithmeticBounds.I.hyPolar
theorem theta_matrix_first_aux_index (_o : Hypotheses) : ThetaMatrixArithmetic.FirstAuxIndex :=
  ThetaMatrixArithmetic.translation_rules_hold
theorem mixed_arithmetic_norm_bound (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.ThetaNonvanishing4 :=
  MixedShimura2.MixedArithmeticBounds.I.hNonneg35 (theta_matrix_first_aux_index o) (theta_matrix_jacobian_transfer o)
theorem special_theta_height_parallelogram (o : Hypotheses) : MixedShimura2.Special2.hNPos4 :=
  mixed_arithmetic_degree_input o (global_sections o) (mixed_arithmetic_height_bound o) (special_paired_flag_transfer o) (mixed_arithmetic_norm_input o) (mixed_arithmetic_norm_bound o)
theorem special_approx_quadratic_form (_o : Hypotheses) : MixedShimura2.Special2.ApproximateQuadraticFormPrinciple :=
  MixedShimura2.levelCount.quasi_quadratic_approximation_proof
theorem special_exp_decay_grid_zeros (_o : Hypotheses) : MixedShimura2.Special2.hMulBound6 :=
  MixedShimura2.levelCount.defining_ideal_field_descent
theorem special_dyadic_dependence_ext (_o : Hypotheses) : MixedShimura2.Special2.hProductNonneg2 :=
  MixedShimura2.RepSubgroupConjAndIndex.dyadic_dependence_extension
theorem special_bounded_seminorm_kernel (_o : Hypotheses) : MixedShimura2.Special2.BoundedSeminormKernelGenerators :=
  MixedShimura2.RepSubgroupConjAndIndex.seminormKernelGenerators_holds
theorem theta_arith_matrix (_o : Hypotheses) : ThetaMatrixArithmetic.hBOne :=
  ThetaMatrixArithmetic.orbit_filtration_exists
theorem theta_matrix_etale_specialization (_o : Hypotheses) : ThetaMatrixArithmetic.hMonoParams :=
  ThetaMatrixArithmetic.exists_staged_basis
theorem theta_matrix_auxiliary_bound (_o : Hypotheses) : ThetaMatrixArithmetic.hInitialBound3 :=
  ThetaMatrixArithmetic.det_norm_le_prod_residual_bounds
theorem special_binary_polynomial (o : Hypotheses) : MixedShimura2.Special2.BinaryPolynomial2 :=
  MixedShimura2.levelCount.binary_polynomial_of_global_sections (global_sections o)
theorem mixed_arithmetic_coordinate_bound (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.ThetaSiegelLemma :=
  MixedShimura2.NormalizerSizePolyBound.galois_determinant_proof (theta_arith_matrix o) (theta_matrix_etale_specialization o) (theta_matrix_auxiliary_bound o) (special_binary_polynomial o)
theorem mixed_arithmetic_field_input (_o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.ThetaStructureProperties :=
  MixedShimura2.MixedArithmeticBounds.ThetaTranslationPairing.theta_structure_properties
theorem special_field_degree_input (_o : Hypotheses) : MixedShimura2.Special2.SmallHeightRootOfUnityBound :=
  MixedShimura2.HeightReduction2.smallHeightRootOfUnity_holds
theorem mixed_arithmetic_field_degree (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.TranslationBoundForExponentials :=
  MixedShimura2.NormalizerSizePolyBound.normalizer_bound_proof (global_sections o) (special_bounded_seminorm_kernel o) (special_field_degree_input o)
theorem mixed_arithmetic_discriminant (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.ThetaSymmetry :=
  MixedShimura2.MixedArithmeticBounds.I.equivC (coeff_norm_holds o)
theorem mixed_arithmetic_place_input (_o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.BoundedBasisChangeSpanning :=
  MixedShimura2.MixedArithmeticBounds.block_diagonal_compat_holds
theorem mixed_arithmetic_place_bound (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.MixedArithmeticStatement :=
  MixedShimura2.ThetaRootsOfUnity.dyadic_theta_proof (mixed_arithmetic_height_bound o)
theorem paired_row_from_product (_o : Hypotheses) : ThetaMatrixArithmetic.pairedRowProduct :=
  MixedShimura2.PointedDifferentialAlgebra.paired_row_product_of_base_input
theorem mixed_arithmetic_torsion_bound (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.HeightTransfer4 :=
  MixedShimura2.MixedArithmeticBounds.field_growth_transfer_of_paired (paired_row_from_product o)
theorem mixed_arithmetic_isogeny_bound (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.RationalRelationApproximation :=
  MixedShimura2.EffectiveSiegelBounds.small_basis_from_siegel (optimal_finitely_many_types o)
theorem mixed_point_morphisms (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.PointMorphisms :=
  MixedShimura2.MixedArithmeticBoundsProof.exists_galois_enclosure_with_lifts (local_uniformization2 o) (mixed_arithmetic_isogeny_bound o)
theorem mixed_algebraic_integer_galois (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.hTwoLeC :=
  MixedShimura2.SymmetricPairingLemmas.galois_bound_of_matrix_bounds (mixed_arithmetic_isogeny_bound o)
theorem mixed_arithmetic_orbit_bound (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.ConjugatedNormalizerSizeBound :=
  MixedShimura2.MixedArithmeticBounds.conjugated_normalizer_size_bound (optimal_finitely_many_types o) (lie_block_algebra_statement o) (jacobi_group_lift o)
theorem mixed_arithmetic_conjugate_bound (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.TraceExponentialBounds :=
  MixedShimura2.PointedDifferentialAlgebra.trace_exponential_bounds_holds (mixed_arithmetic_ext o) (global_sections o) (mixed_arithmetic_height_bound o) (mixed_arithmetic_discriminant o) (special_paired_flag_transfer o) (mixed_arithmetic_norm_input o) (mixed_arithmetic_norm_bound o)
theorem mixed_arithmetic_final_bound (o : Hypotheses) : MixedShimura2.MixedArithmeticBounds.CombinedHypotheses :=
  ⟨(global_sections o), (mixed_arithmetic_height_bound o), (special_theta_height_parallelogram o), (special_approx_quadratic_form o), (mixed_arithmetic_norm_bound o), (special_exp_decay_grid_zeros o), (special_dyadic_dependence_ext o), (special_bounded_seminorm_kernel o), (mixed_arithmetic_coordinate_bound o), (mixed_arithmetic_field_input o), (mixed_arithmetic_field_degree o), (mixed_arithmetic_discriminant o), (mixed_arithmetic_place_input o), (mixed_arithmetic_place_bound o), (mixed_arithmetic_torsion_bound o), (mixed_point_morphisms o), (mixed_algebraic_integer_galois o), (mixed_arithmetic_orbit_bound o), (mixed_arithmetic_conjugate_bound o)⟩
theorem special_orbit_lower_bound (o : Hypotheses) : MixedShimura2.Special2.UniformFrobeniusCondition :=
  MixedShimura2.MixedArithmeticBounds.exists_small_admissible_lie (mixed_arithmetic_ext o) (mixed_arithmetic_final_bound o)
theorem special_orbit_comparison (o : Hypotheses) : MixedShimura2.Special2.LatticeModel :=
  MixedShimura2.Special2.shearedGrading (general_field_level_bound o) (optimal_tangent_rank_bound o) (special_orbit_lower_bound o)
theorem special_height_upper_bound (o : Hypotheses) : MixedShimura2.Special2.SmallSubSpecialStatement :=
  ((((((MixedShimura2.Special2.G.preliminary_hypotheses (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (adapted_polynomial_basis o) (lie_block_algebra_statement o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (mumford_tate_algebra o) (conjugation_transport o) (unipotent_decomposition o) (weakly_special_lattice o) (optimal_intersection_stability o) (optimal_finitely_many_types o) (optimal_weakly_special_closure o) (optimal_definable_family o) (optimal_level_structure_spec o)).2).2).2).2).2).1
theorem special_height_lower_bound (o : Hypotheses) : MixedShimura2.Special2.DimensionReductionStatement :=
  MixedShimura2.PointedDifferentialAlgebra.final_of_trace_bounds (mixed_arithmetic_ext o) (weakly_special_lattice o) (optimal_intersection_stability o) (optimal_unlikely_intersection o) (global_sections o) (mixed_arithmetic_height_bound o) (mixed_arithmetic_discriminant o) (special_paired_flag_transfer o) (mixed_arithmetic_norm_input o) (mixed_arithmetic_conjugate_bound o)
theorem special_counting_bound (o : Hypotheses) : MixedShimura2.Special2.MaximalThetaPlaceAssembly :=
  MixedShimura2.PointedDifferentialAlgebra.maximal_theta_place_assembly_proof (mixed_arithmetic_ext o) (global_sections o)
theorem special_counting_input (_o : Hypotheses) : MixedShimura2.Special2.ThetaTorsionAxiomsStatement :=
  ((((MixedShimura2.IsKeyConsistent.special_theta_results).2).2).2).1
theorem special_finiteness (o : Hypotheses) : MixedShimura2.Special2.GaloisThetaActionStatement :=
  ((((((MixedShimura2.IsKeyConsistent.special_theta_results).2).2).2).2).2).1 (optimal_component_count o) (optimal_degree_bound o) (optimal_complexity_bound o)
theorem special_maximal_finiteness (o : Hypotheses) : MixedShimura2.Special2.GaloisTransportOfNormalizer :=
  MixedShimura2.MixedArithmeticBounds.main_of_ext (mixed_arithmetic_ext o)
theorem special_uniform_finiteness (o : Hypotheses) : MixedShimura2.Special2.TameRamificationLevelStatement :=
  MixedShimura2.ValuationGaloisDescent.galois_descent_assembly (special_counting_input o) (special_finiteness o) (special_maximal_finiteness o) (base_frame_input o)
theorem special_level_finiteness (o : Hypotheses) : MixedShimura2.Special2.boundedRowTransition :=
  MixedShimura2.ValuationGaloisDescent.ackermannBound2 (special_counting_input o) (special_uniform_finiteness o) (complex_structure_equivariance o) (mumford_tate_algebra o)
theorem special_point_finiteness (o : Hypotheses) : MixedShimura2.Special2.NonsplitPlaceCountAssembly :=
  MixedShimura2.Special2.OrbitCountingAndSpecialization.statement_of_curve_inputs (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (global_sections o)
theorem special_closing_input (_o : Hypotheses) : MixedShimura2.Special2.UniformLevelAssembly :=
  MixedShimura2.Special2.K.uniform_level_assembly_holds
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
theorem special_reduction_consequence (o : Hypotheses) : MixedShimura2.Special2.SegmentOrPolynomialAssembly :=
  MixedShimura2.Special2.OrbitCountingAndSpecialization.statement_of_auxiliary_inputs (analytic_uniformization_lie_base o) (optimal_intersection_stability o) (recursive_bound_spec_holds o)
theorem special_reduction_bound (o : Hypotheses) : MixedShimura2.Special2.CountingCurveAssembly :=
  (((((MixedShimura2.Special2.G.preliminary_hypotheses (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (adapted_polynomial_basis o) (lie_block_algebra_statement o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (mumford_tate_algebra o) (conjugation_transport o) (unipotent_decomposition o) (weakly_special_lattice o) (optimal_intersection_stability o) (optimal_finitely_many_types o) (optimal_weakly_special_closure o) (optimal_definable_family o) (optimal_level_structure_spec o)).2).2).2).2).1
theorem uniform_height_geometric_hypothesis (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.StabilizerFixesCentralizerModLevel :=
  Siegel2.uniformHeightOrSubspace.G.stabilizer_centralizer_inputs_hold
theorem height_bound_of_growth_and_placement2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SpanCongruenceAssembly :=
  Siegel2.uniformHeightOrSubspace.height_bound_of_growth_and_placement
theorem uniform_height_or_subspace_main (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SpanCongruenceBound :=
  height_bound_of_growth_and_placement2 o (uniform_height_geometric_hypothesis o)
theorem scaled_adjoint_product_nonneg2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PositivityFromSlTwoFamily :=
  Siegel2.uniformHeightOrSubspace.scaled_adjoint_product_nonneg
theorem uniform_height_base_condition (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ShortWordNonvanishing :=
  Siegel2.uniformHeightOrSubspace.nonvanishing_short_word
theorem exists_torsion_mul_eval_ne_zero3 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CommonNonvanishingElement :=
  Siegel2.uniformHeightOrSubspace.common_nonvanishing_element
theorem uniform_height_subspace_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GlobalPositivityFromOnePoint :=
  scaled_adjoint_product_nonneg2 o (uniform_height_base_condition o) (exists_torsion_mul_eval_ne_zero3 o)
theorem block_min_gram (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LatticeSpanDenominatorBound :=
  Siegel2.uniformHeightOrSubspace.blockMinGram
theorem special_generic_point (o : Hypotheses) : MixedShimura2.Special2.ModPrimeOrbitDivisibilityStatement :=
  MixedShimura2.Special2.orbit_divisibility_of_positivity_gram (uniform_height_subspace_bound o) (block_min_gram o)
theorem special_generic_bound (o : Hypotheses) : MixedShimura2.Special2.PairedSegmentOutputStatement :=
  (((MixedShimura2.Special2.G.preliminary_hypotheses (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (adapted_polynomial_basis o) (lie_block_algebra_statement o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (mumford_tate_algebra o) (conjugation_transport o) (unipotent_decomposition o) (weakly_special_lattice o) (optimal_intersection_stability o) (optimal_finitely_many_types o) (optimal_weakly_special_closure o) (optimal_definable_family o) (optimal_level_structure_spec o)).2).2).1
theorem special_group_orbit (o : Hypotheses) : MixedShimura2.Special2.G.Frame2 :=
  ⟨(coeff_norm_holds o), (prelim_auxiliary_hypothesis o), (lie_block_algebra_statement o), (jacobi_group_lift o), (mixed_coordinate_statement o), (complex_structure_equivariance o), (mumford_tate_algebra o), (conjugation_transport o), (weakly_special_lattice o), (optimal_intersection_stability o)⟩
theorem special_group_finiteness (o : Hypotheses) : MixedShimura2.Special2.UnipotentLevelBoundStatement :=
  MixedShimura2.Special2.G.unipotent_level_bound_holds (special_group_orbit o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (adapted_polynomial_basis o) (unipotent_decomposition o) (optimal_weakly_special_closure o) (optimal_definable_family o) (optimal_finitely_many_types o)
theorem key_consistency_height_criterion (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SiegelProductReduction :=
  Siegel2.IsKeyConsistent.doubling_compatibility_assembly
theorem uniformHeight_keyConsistent (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BlockDiagonalSymplecticEmbedding :=
  Siegel2.IsKeyConsistent.blockDiag_package
theorem uniform_height_of_key_consistency (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SiegelProductProjections :=
  key_consistency_height_criterion o (coeff_norm_holds o) (lambda_bounds_hold o) (uniformization_jacobian_cube o) (uniformHeight_keyConsistent o)
theorem key_consistency_lie_analytic_criterion (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TensorSquareReduction :=
  Siegel2.IsKeyConsistent.tensor_polynomial_family_compat
theorem uniform_height_of_lie_analytic_base (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TensorSquareRepresentation :=
  key_consistency_lie_analytic_criterion o (lie_analytic_base o) (uniformization_jacobian_cube o)
theorem uniformHeight_coordinate_normalization (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SiegelEstimatesReduction :=
  Siegel2.uniformHeightOrSubspace.gram_bound_holds
theorem uniform_height_of_prelim_auxiliary (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.heightComparison3 :=
  uniformHeight_coordinate_normalization o (coeff_norm_holds o) (prelim_auxiliary_hypothesis o)
theorem coordinate_block_selection (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedPrimeChain :=
  Siegel2.uniformHeightOrSubspace.selectCoordinateBlock
theorem field_results2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ZeroEstimates :=
  Siegel2.uniformHeightOrSubspace.chain_field_results
theorem uniform_height_auxiliary_criterion (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.DiscDistortionReduction :=
  Siegel2.uniformHeightOrSubspace.haAux6
theorem uniform_height_auxiliary_hypothesis (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.HarnackUpperHalfPlane :=
  Siegel2.uniformHeightOrSubspace.hA7
theorem uniform_height_auxiliary_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AnalyticDiscDistortion :=
  uniform_height_auxiliary_criterion o (one_le_j o) (lambda_bounds_hold o) (uniformization_jacobian_cube o) (uniform_height_auxiliary_hypothesis o)
theorem bounded_frobenius_prime (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedFrobeniusPrime :=
  coordinate_block_selection o (lambda_bounds_hold o) (uniformization_jacobian_cube o) (field_results2 o) (uniform_height_auxiliary_bound o) (uniform_height_of_prelim_auxiliary o)
theorem uniform_height_combination_criterion (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.periodicCurveChain :=
  Siegel2.uniformHeightOrSubspace.periodStatement
theorem uniformHeightOrSubspace_lower (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UpperHalfPlaneComparisonReduction :=
  Siegel2.uniformHeightOrSubspace.haLower2
theorem uniform_height_auxiliary_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UpperHalfPlaneMapComparison :=
  uniformHeightOrSubspace_lower o (uniform_height_auxiliary_bound o) (uniform_height_of_prelim_auxiliary o)
theorem hyperbolicity_from_height_bounds (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.HyperbolicityFromHeightBounds :=
  Siegel2.uniformHeightOrSubspace.wittVariables
theorem remaining_condition_criterion (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CuspLimitReduction :=
  Siegel2.uniformHeightOrSubspace.remaining_condition
theorem remaining_condition3 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PeriodicMapCuspLimit :=
  remaining_condition_criterion o (uniform_height_auxiliary_bound o) (uniform_height_of_prelim_auxiliary o)
theorem uniform_height_combination (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.periodicCurveStatement :=
  uniform_height_combination_criterion o (lambda_bounds_hold o) (uniformization_jacobian_cube o) (uniform_height_of_prelim_auxiliary o) (uniform_height_auxiliary_consequence o) (hyperbolicity_from_height_bounds o) (remaining_condition3 o)
theorem uniform_height_base_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LiftUniqueness :=
  Siegel2.uniformHeightOrSubspace.continuous_lift_unique
theorem analytic_lift_criterion (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ReductionImplication3 :=
  Siegel2.uniformHeightOrSubspace.analytic_disc_lift
theorem analytic_lift_statement (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AnalyticLiftStatement :=
  analytic_lift_criterion o (analytic_uniformization_composite o)
theorem weight_realization_from_reflections (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TracedHeightImplication :=
  Siegel2.uniformHeightOrSubspace.joined_in_thickening
theorem traced_height (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.tracedHeight :=
  Siegel2.uniformHeightOrSubspace.path_and_homotopy_lifting
theorem weight_realization_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LiftingStatement5 :=
  Siegel2.uniformHeightOrSubspace.avoiding_retraction_exists
theorem bounded_weight_realization (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedWeightRealization :=
  weight_realization_from_reflections o (traced_height o) (weight_realization_input o)
theorem principal_model_reduction_from_inputs (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.principalModelReductionFromInputs :=
  Siegel2.uniformHeightOrSubspace.principal_model_reduction
theorem principal_model_reduction_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ProductModelCriterion :=
  Siegel2.uniformHeightOrSubspace.straight_path_chain_bound
theorem bounded_principal_model_reduction2 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ProductCompatibility4 :=
  principal_model_reduction_from_inputs o (field_results2 o) (principal_model_reduction_input o)
theorem block_statement_family_criterion (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.mainImplication :=
  Siegel2.uniformHeightOrSubspace.assemble_height_transfer
theorem block_statement_family (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BlockStatementFamily :=
  block_statement_family_criterion o (field_results2 o)
theorem bounded_weight_realization_criterion (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GenericJoinedTransferAssembly :=
  Siegel2.uniformHeightOrSubspace.generic_join_transfer
theorem additional_joint_input2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.OrderDiscriminantBound :=
  Siegel2.uniformHeightOrSubspace.generic_root_count_bound
theorem bounded_weight_auxiliary_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TranscendenceStatement :=
  Siegel2.uniformHeightOrSubspace.local_separation_of_slices
theorem consequence_of_bounded_weight_realization (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GenericDirectionJoinedTransfer :=
  bounded_weight_realization_criterion o (analytic_uniformization_base3 o) (additional_joint_input2 o) (bounded_weight_auxiliary_input o) (bounded_weight_realization o)
theorem uniform_height_supporting_property (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BallComplementPreconnectedDense :=
  Siegel2.uniformHeightOrSubspace.complement_connected_dense
theorem traced_height_joint_input_criterion (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LocalSectionJoinAssembly :=
  Siegel2.uniformHeightOrSubspace.local_section_joins_base
theorem consequence_of_traced_height_and_joint_input (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LocalSectionJoinsBaseFiber :=
  traced_height_joint_input_criterion o (traced_height o) (additional_joint_input2 o)
theorem bool_indicator (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.InducedHomFamilyExists :=
  Siegel2.uniformHeightOrSubspace.AlgIndepDensity.indicator2
theorem uniform_height_auxiliary_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ParameterSelectionReduction :=
  Siegel2.uniformHeightOrSubspace.expansion_bound
theorem sector_and_auxiliary_inputs2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TorsionReductionRigidity :=
  Siegel2.uniformHeightOrSubspace.IntegerRelationBound.sector_and_auxiliary_inputs
theorem upper_companion3 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.uniformDimensionWitnessBound :=
  Siegel2.FrobeniusInputs.polynomial_coeff_estimate
theorem joint_final_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SmallParameterNonvanishing :=
  Siegel2.uniformHeightOrSubspace.nonvanishing_near_int_point
theorem joint_approximation (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UniformStatement :=
  uniform_height_auxiliary_input o (additional_joint_input2 o) (sector_and_auxiliary_inputs2 o) (upper_companion3 o) (joint_final_input o)
theorem special_assembly_bound (o : Hypotheses) : MixedShimura2.Special2.LinePeriodStatement :=
  MixedShimura2.Special2.line_period_statement_holds (analytic_uniformization_lie_base o) (recursive_bound_spec_holds o) (analytic_uniformization_lie_consequence o) (analytic_uniformization_composite o) (uniform_height_base_input o) (analytic_lift_statement o) (bounded_weight_realization o) (bounded_principal_model_reduction2 o) (block_statement_family o) (consequence_of_bounded_weight_realization o) (uniform_height_supporting_property o) (consequence_of_traced_height_and_joint_input o) (uniform_height_auxiliary_bound o) (uniform_height_of_prelim_auxiliary o) (bounded_frobenius_prime o) (bool_indicator o) (joint_approximation o)
theorem optimal_unif_ax_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.MinimalLieDataFromInputs :=
  MixedShimura2.AnalyticUniformization.minimal_lie_data_proof
theorem optimal_unif_transcendence_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.otherPrimeFamilyFromInputs :=
  MixedShimura2.AnalyticUniformization.monodromy_span_statement_proof
theorem optimal_unif_dimension_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.StandardRepsFromInputs :=
  MixedShimura2.AnalyticUniformization.StandardSymplecticRep.standard_rep_from_inputs
theorem optimal_unif_dimension_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.StandardRepresentations :=
  optimal_unif_dimension_input o (lie_analytic_base o) (one_le_j o) (uniformization_jacobian_cube o) (analytic_meet_dist o)
theorem optimal_unif_leaf_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.FinalTheoremReduction :=
  MixedShimura2.AnalyticUniformization.rep_closed_sum_tensor
theorem optimal_unif_height_or_subspace (o : Hypotheses) : MixedShimura2.AnalyticUniformization.uniformHeightOrSubspace :=
  optimal_unif_leaf_input o (uniformization_jacobian_cube o)
theorem optimal_unif_orbit_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.PeriodDifferenceSpanFromInputs :=
  MixedShimura2.AnalyticUniformization.period_difference_span_proof
theorem optimal_unif_orbit_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.PeriodDifferenceInMonodromySpan :=
  optimal_unif_orbit_input o (optimal_unif_dimension_bound o) (optimal_unif_height_or_subspace o) (clifford_sums_estimate o)
theorem optimal_unif_stabilizer_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.ApproximationRationality :=
  optimal_unif_transcendence_input o (analytic_uniformization_assembled o) (optimal_unif_dimension_bound o) (optimal_unif_height_or_subspace o) (analyticUniformization_lemma o) (optimal_unif_orbit_bound o)
theorem optimal_unif_chart_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.MonodromyNormalizesFromInputs :=
  MixedShimura2.AnalyticUniformization.monodromy_normalizes_proof
theorem optimal_unif_chart_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.MonodromyNormalizesLieAlgebra :=
  optimal_unif_chart_input o (one_le_j o) (uniformization_jacobian_cube o) (analytic_uniformization_step o) (gradient_stability3 o) (analytic_consequence_of_derivation_descent o)
theorem optimal_unif_metric_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.CoordinateModelFromInputs :=
  MixedShimura2.AnalyticUniformization.SymplecticGrowth.lift_assembly_from_inputs
theorem optimal_unif_distance_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.LiftGrowthBoundFromInputs :=
  MixedShimura2.AnalyticUniformization.matrix_growth_of_half_plane_bounds
theorem optimal_unif_distance_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.LiftGrowthBound :=
  optimal_unif_distance_input o (one_le_j o) (lambda_bounds_hold o) (uniformization_jacobian_cube o) (analytic_uniformization_transfer_input o)
theorem optimal_unif_fundamental_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.CoordinateAnalyticityFromInputs :=
  MixedShimura2.AnalyticUniformization.SymplecticGrowth.derivative_formula_from_inputs
theorem optimal_unif_fundamental_domain (o : Hypotheses) : MixedShimura2.AnalyticUniformization.GrowthDataFromUniform :=
  optimal_unif_fundamental_input o (lie_analytic_base o) (analytic_square_condition o)
theorem optimal_unif_reduction_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.ThetaSubgroupExists :=
  MixedShimura2.AnalyticUniformization.SymplecticGrowth.pairing_le_neg_trace
theorem optimal_unif_reduced_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.CoordinateModelExists :=
  optimal_unif_metric_input o (prelim_auxiliary_hypothesis o) (jacobi_group_lift o) (mixed_coordinate_statement o) (analytic_uniformization_lie_base o) (optimal_unif_distance_bound o) (optimal_unif_fundamental_domain o) (optimal_unif_reduction_input o)
theorem optimal_unif_cusp_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.evalDegreeFromPairBounds :=
  MixedShimura2.AnalyticUniformization.eval_degree_from_pair_bounds
theorem optimal_unif_cusp_estimate (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.MonodromyMeansFromInputs :=
  MixedShimura2.AnalyticUniformization.monodromy_means_from_inputs
theorem optimal_unif_imaginary_part (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.MatrixCoefficientsFromInputs :=
  MixedShimura2.AnalyticUniformization.matrix_coefficients_from_inputs
theorem optimal_unif_imag_part_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.boundedFrameRescaling :=
  optimal_unif_imaginary_part o (optimal_unif_dimension_bound o) (optimal_unif_height_or_subspace o)
theorem optimal_unif_theta_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.RepresentationProjectionFromInputs :=
  MixedShimura2.AnalyticUniformization.representation_projection_from_inputs
theorem optimal_unif_theta_growth (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.ConstancyFromCoverInputs :=
  MixedShimura2.AnalyticUniformization.local_algebraicity
theorem optimal_unif_theta_nonvanishing (o : Hypotheses) : MixedShimura2.AnalyticUniformization.mainStatement :=
  optimal_unif_theta_growth o (analytic_uniformization_h_transfer o)
theorem optimal_unif_theta_ratio (o : Hypotheses) : MixedShimura2.AnalyticUniformization.tripleNormLimit :=
  optimal_unif_theta_input o (lie_analytic_base o) (analytic_square_condition o) (uniformization_jacobian_cube o) (analytic_uniformization_fact o) (clifford_sums_estimate o) (optimal_unif_theta_nonvanishing o)
theorem optimal_unif_theta_quotient (o : Hypotheses) : MixedShimura2.AnalyticUniformization.MonodromyHasMeans :=
  optimal_unif_cusp_estimate o (optimal_unif_height_or_subspace o) (optimal_unif_imag_part_bound o) (optimal_unif_theta_ratio o)
theorem optimal_unif_period_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.BoundedDescendedSections :=
  MixedShimura2.AnalyticUniformization.bounded_descended_sections
theorem optimal_unif_lattice_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.CoboundaryModuloSubmodule :=
  MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.coboundary_modulo_submodule_proof
theorem optimal_unif_lattice_basis (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.ShiftExistsFromInputs :=
  MixedShimura2.AnalyticUniformization.shift_exists_from_inputs
theorem optimal_unif_lattice_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.ShiftExistsStatement :=
  optimal_unif_lattice_basis o (one_le_j o) (optimal_unif_distance_bound o)
theorem optimal_unif_algebraic_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.InvariantCenterFromInputs :=
  MixedShimura2.AnalyticUniformization.invariant_center_from_inputs
theorem optimal_unif_definable_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.SubharmonicConstancyFromInputs :=
  MixedShimura2.AnalyticUniformization.P.connected_lift_consequence
theorem optimal_unif_counting_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.FiniteLiftFamilyFromInputs :=
  MixedShimura2.AnalyticUniformization.P.lift_condition_of_analytic_inputs
theorem optimal_unif_counting_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.FiniteLiftFamily :=
  optimal_unif_counting_input o (analytic_uniformization_lie_base o) (analytic_uniformization_composite o)
theorem optimal_unif_rational_points (o : Hypotheses) : MixedShimura2.AnalyticUniformization.SubharmonicConstancy2 :=
  optimal_unif_definable_input o (recursive_bound_spec_holds o) (analytic_uniformization_h_transfer o) (analytic_operator_anticommutators o) (optimal_unif_counting_bound o)
theorem optimal_unif_block_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.HermitianLengthFromInputs :=
  MixedShimura2.AnalyticUniformization.hermitian_length_from_inputs
theorem optimal_unif_block_family (o : Hypotheses) : MixedShimura2.AnalyticUniformization.LocalPosDefDerivativeProperty :=
  optimal_unif_block_input o (lie_analytic_base o)
theorem optimal_unif_curve_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.InvariantProjectionFromInputs :=
  MixedShimura2.AnalyticUniformization.invariant_projection_from_inputs
theorem optimal_unif_curve_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.InvariantSelfAdjointProjection :=
  optimal_unif_curve_input o (optimal_unif_dimension_bound o) (optimal_unif_height_or_subspace o) (optimal_unif_theta_ratio o)
theorem optimal_unif_curve_family (o : Hypotheses) : MixedShimura2.AnalyticUniformization.InvariantCenterExists :=
  optimal_unif_algebraic_input o (lie_analytic_base o) (one_le_j o) (uniformization_jacobian_cube o) (analytic_meet_dist o) (optimal_unif_rational_points o) (optimal_unif_block_family o) (optimal_unif_theta_nonvanishing o) (optimal_unif_curve_bound o)
theorem optimal_unif_degree_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.RationalDualityFromInputs :=
  MixedShimura2.AnalyticUniformization.rational_duality_from_inputs
theorem optimal_unif_degree_growth (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.TorsionPoints2 :=
  MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.co
theorem optimal_unif_degree_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.CoordinateAlgebraTraceOrthogonality :=
  optimal_unif_degree_input o (optimal_unif_degree_growth o) (optimal_unif_theta_quotient o) (optimal_unif_lattice_input o) (optimal_unif_lattice_bound o) (optimal_unif_curve_family o)
theorem optimal_unif_galois_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.DifferenceSpanStableFromInputs :=
  MixedShimura2.AnalyticUniformization.difference_span_stable_from_inputs
theorem optimal_unif_galois_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.DifferenceSpanStable :=
  optimal_unif_galois_input o (optimal_unif_theta_nonvanishing o) (optimal_unif_stabilizer_bound o)
theorem optimal_unif_galois_orbit (o : Hypotheses) : MixedShimura2.AnalyticUniformization.hWLe3 :=
  optimal_unif_cusp_input o (optimal_unif_theta_quotient o) (optimal_unif_period_input o) (optimal_unif_lattice_input o) (optimal_unif_lattice_bound o) (optimal_unif_curve_family o) (optimal_unif_degree_bound o) (optimal_unif_galois_bound o)
theorem optimal_unif_isogeny_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.NormalizedLiftFromInputs :=
  MixedShimura2.AnalyticUniformization.normalized_lift_proof
theorem optimal_unif_endo_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.HeisenbergVanishingFromInputs :=
  MixedShimura2.AnalyticUniformization.heisenberg_vanishing_proof
theorem optimal_unif_polarization_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.HarmonicSublinearFromInputs :=
  MixedShimura2.AnalyticUniformization.imaginary_ratio_estimate
theorem optimal_unif_polarization_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.HarmonicRealPartSublinear :=
  optimal_unif_polarization_input o (analytic_uniformization_transfer_input o)
theorem optimal_unif_regularity_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.InvariantFunctionalBoundFromInputs :=
  MixedShimura2.AnalyticUniformization.invariant_functional_bound_from_inputs
theorem optimal_unif_regularity (o : Hypotheses) : MixedShimura2.AnalyticUniformization.InvariantFunctionalBound :=
  optimal_unif_regularity_input o (one_le_j o) (optimal_unif_stabilizer_bound o) (optimal_unif_curve_bound o)
theorem optimal_unif_holomorphic_cont_diff (o : Hypotheses) : MixedShimura2.AnalyticUniformization.HolomorphicImpliesContDiffOne :=
  optimal_unif_endo_input o (lie_analytic_base o) (one_le_j o) (uniformization_jacobian_cube o) (optimal_unif_distance_bound o) (optimal_unif_rational_points o) (optimal_unif_polarization_bound o) (optimal_unif_theta_nonvanishing o) (optimal_unif_stabilizer_bound o) (optimal_unif_regularity o)
theorem optimal_unif_smoothness (o : Hypotheses) : MixedShimura2.AnalyticUniformization.hPowDiv2 :=
  optimal_unif_isogeny_input o (optimal_unif_theta_quotient o) (optimal_unif_stabilizer_bound o) (optimal_unif_period_input o) (optimal_unif_lattice_bound o) (optimal_unif_holomorphic_cont_diff o)
theorem optimal_unif_jacobian_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.MainImplication4 :=
  MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.cocycle_assembly_proof
theorem optimal_unif_immersion_input (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.BoundedDegreeAlgebraicRelations :=
  MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.indexWeight
theorem optimal_unif_immersion (o : Hypotheses) : MixedShimura2.AnalyticUniformization.ModPSpanWitness :=
  optimal_unif_jacobian_input o (lie_block_algebra_statement o) (jacobi_group_lift o) (optimal_unif_degree_growth o) (optimal_unif_immersion_input o)
theorem optimal_unif_closing_bound (o : Hypotheses) : MixedShimura2.AnalyticUniformization.MinimalLieDataExists :=
  optimal_unif_ax_input o (prelim_auxiliary_hypothesis o) (lie_domain_transport_by_iso o) (lie_block_algebra_statement o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (conjugation_transport o) (unipotent_decomposition o) (analytic_uniformization_lie_base o) (canonical_height_bound_for_induced_hom o) (analytic_consequence_of_derivation_descent o) (optimal_unif_stabilizer_bound o) (optimal_unif_chart_bound o) (optimal_unif_reduced_bound o) (optimal_unif_galois_orbit o) (optimal_unif_smoothness o) (optimal_unif_immersion o)
theorem special_main_consequence (o : Hypotheses) : MixedShimura2.Special2.AlgebraicMonodromyLieStatement :=
  MixedShimura2.Special2.reduction_of_monodromy (optimal_unif_closing_bound o)
theorem exists_const_smul_of_torsion_lifts2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ChainPropagationFromInputs :=
  Siegel2.uniformHeightOrSubspace.exists_const_smul_of_torsion_lifts
theorem joint_gram_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ThreeCirclesBound :=
  Siegel2.uniformHeightOrSubspace.hScaledBound
theorem uniform_height_main_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ChainPropagationBound :=
  exists_const_smul_of_torsion_lifts2 o (uniform_height_auxiliary_bound o) (uniform_height_of_prelim_auxiliary o) (bounded_frobenius_prime o) (joint_gram_input o)
theorem main_reduction_base (o : Hypotheses) : MixedShimura2.Special2.MainReduction3.SelfNormalizingFrameStatement :=
  (((((((MixedShimura2.Special2.G.preliminary_hypotheses (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (adapted_polynomial_basis o) (lie_block_algebra_statement o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (mumford_tate_algebra o) (conjugation_transport o) (unipotent_decomposition o) (weakly_special_lattice o) (optimal_intersection_stability o) (optimal_finitely_many_types o) (optimal_weakly_special_closure o) (optimal_definable_family o) (optimal_level_structure_spec o)).2).2).2).2).2).2).2
theorem main_reduction_step (o : Hypotheses) : MixedShimura2.Special2.MainReduction3.ShiftedMatrixEquivarianceAndBounds :=
  MixedShimura2.Special2.pow_bound_le_counting_bound (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (lambda_bounds_hold o) (jacobi_group_lift o) (mixed_coordinate_statement o)
theorem isometry_congruent_identity_mod_four (_o : Hypotheses) : ThetaMatrixArithmetic.hFirstFamily :=
  ThetaMatrixArithmetic.hAtZero3
theorem main_reduction_induction (o : Hypotheses) : MixedShimura2.Special2.MainReduction3.CommutationCriterion :=
  MixedShimura2.Special2.arithmetic_reduction_statement_holds (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (isometry_congruent_identity_mod_four o)
theorem main_reduction_conclusion (o : Hypotheses) : MixedShimura2.Special2.MainReduction3.AdmissibleLocusCharacterization :=
  MixedShimura2.Special2.MainReduction3.scaleFilter (prelim_auxiliary_hypothesis o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (conjugation_transport o) (unipotent_decomposition o)
theorem trace_orthogonal_and_projection_bounds (_o : Hypotheses) : ThetaMatrixArithmetic.TraceOrthogonalAndProjectionBounds :=
  ThetaMatrixArithmetic.Z.hOneLeZ2
theorem dyadic_theta_dependence_bound2 (o : Hypotheses) : Siegel2.ThetaAndLieBounds.FactorNormBound :=
  Siegel2.ThetaAndLieBounds.hGLe4 (polynomial_perturbation_bounds2 o) (consequence_of_substitution_invariance o) (trace_orthogonal_and_projection_bounds o)
theorem uniform_height_geometric_condition (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CellProjectionAssembly :=
  Siegel2.uniformHeightOrSubspace.G.lie_reduction_assembly
theorem uniform_height_geometric_property (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.HodgeFormAssembly :=
  Siegel2.uniformHeightOrSubspace.G.complex_structure_bound_step
theorem uniform_height_dichotomy (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.HodgeFormRealization :=
  uniform_height_geometric_property o (coeff_norm_holds o) (uniform_height_geometric_hypothesis o)
theorem uniform_height_subspace_case (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CellProjectionEstimates :=
  uniform_height_geometric_condition o (coeff_norm_holds o) (atypical_estimates o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (uniform_height_geometric_hypothesis o) (uniform_height_dichotomy o)
theorem uniform_height_supporting_condition (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GramFactorFromInputs :=
  Siegel2.uniformHeightOrSubspace.IntegerRelationBound.gram_factor_of_inputs
theorem uniformHeight_adjoint_weights (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CubicFactorIdentity :=
  Siegel2.uniformHeightOrSubspace.IntegerRelationBound.uniformizerBounds_holds
theorem uniform_height_bounded_case (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.gramFH2 :=
  uniform_height_supporting_condition o (coeff_norm_holds o) (uniform_height_of_prelim_auxiliary o) (uniform_height_geometric_hypothesis o) (uniformHeight_adjoint_weights o)
theorem uniform_height_supporting_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.VanishingReduction :=
  Siegel2.uniformHeightOrSubspace.IntegerRelationBound.projection_vanishing_assembly
theorem uniform_height_geometric_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GradedFamilyClosureAssembly :=
  Siegel2.uniformHeightOrSubspace.G.pairing_mem_span_conj
theorem uniform_height_final (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GradedFamilyClosureStable :=
  uniform_height_geometric_input o (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (uniform_height_geometric_hypothesis o)
theorem field_results_main (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.VanishingPropagation :=
  uniform_height_supporting_input o (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (block_min_gram o) (uniform_height_geometric_hypothesis o) (uniform_height_or_subspace_main o) (uniform_height_final o)
theorem bounded_subalgebra_core (o : Hypotheses) : MixedShimura2.Special2.MainReduction3.PointMorphisms :=
  MixedShimura2.Special2.MainReduction3.pre_finiteness_statement_holds (lambda_bounds_hold o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (block_lie_products o) (dyadic_theta_dependence_bound2 o) (uniform_height_subspace_case o) (uniform_height_bounded_case o) (field_results_main o)
theorem subalgebra_core_finite (o : Hypotheses) : MixedShimura2.Special2.MainReduction3.SubspaceCountingAndSeparationBounds :=
  MixedShimura2.IntegralBounds.small_point_gap_of_integer_solution (optimal_finitely_many_types o)
theorem theta_arith_bound (_o : Hypotheses) : ThetaMatrixArithmetic.hKPow :=
  ThetaMatrixArithmetic.taggedIndexImage
theorem subalgebra_core_dim (o : Hypotheses) : MixedShimura2.Special2.MainReduction3.BoundedProjectorStatement :=
  MixedShimura2.Special2.tensor_bound_statement_holds (coeff_norm_holds o) (theta_arith_bound o)
theorem subalgebra_core_jacobi (o : Hypotheses) : MixedShimura2.Special2.MainReduction3.hTwoLeC :=
  MixedShimura2.Special2.MainReduction3.finiteness_statement_holds (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (jacobi_group_lift o) (mixed_coordinate_statement o) (main_reduction_conclusion o) (subalgebra_core_finite o) (subalgebra_core_dim o)
theorem subalgebra_core_atypical (o : Hypotheses) : MixedShimura2.Special2.MainReduction3.ActionAndInversePowerBounds :=
  MixedShimura2.Special2.reduction_statement_holds (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (places_four o) (jacobi_group_lift o) (mixed_coordinate_statement o)
theorem subalgebra_core_lift (o : Hypotheses) : MixedShimura2.Special2.MainReduction3.ComplexityPropagationStatement :=
  MixedShimura2.IntegralBounds.main_reduction_of_lie_and_jacobi (lie_block_algebra_statement o) (jacobi_group_lift o)
theorem subalgebra_core_chart (o : Hypotheses) : MixedShimura2.Special2.MainReduction3.BoundedGeneratorsStatement :=
  MixedShimura2.Special2.MainReduction3.many_translates_proof (adapted_polynomial_basis o) (lambda_bounds_hold o) (uniformization_jacobian_cube o) (uniform_height_auxiliary_bound o) (uniform_height_of_prelim_auxiliary o) (jacobi_group_lift o) (mixed_coordinate_statement o) (mumford_tate_algebra o) (conjugation_transport o) (unipotent_decomposition o) (optimal_weakly_special_closure o) (main_reduction_base o) (main_reduction_step o) (subalgebra_core_atypical o) (subalgebra_core_lift o) (subalgebra_core_finite o)
theorem subalgebra_core_typed (o : Hypotheses) : MixedShimura2.Special2.MainReduction3.GeneratorInvarianceStatement :=
  MixedShimura2.Special2.MainReduction3.generator_invariance_proof (prelim_auxiliary_hypothesis o) (jacobi_group_lift o) (mumford_tate_algebra o) (conjugation_transport o) (main_reduction_base o)
theorem subalgebra_core_domain (o : Hypotheses) : MixedShimura2.Special2.MainReduction3.ExistsBoundedCommonLieAlgebra :=
  MixedShimura2.Special2.MainReduction3.main_reduction_of_components (prelim_auxiliary_hypothesis o) (lambda_bounds_hold o) (uniformization_jacobian_cube o) (uniform_height_of_prelim_auxiliary o) (bounded_frobenius_prime o) (uniform_height_main_consequence o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (conjugation_transport o) (main_reduction_base o) (main_reduction_step o) (main_reduction_induction o) (main_reduction_conclusion o) (bounded_subalgebra_core o) (subalgebra_core_jacobi o) (subalgebra_core_chart o) (subalgebra_core_typed o)
theorem special_base_domain (o : Hypotheses) : MixedShimura2.Special2.MonodromyNormalizationStatement :=
  MixedShimura2.Special2.main_bound_of_inputs2 (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (polynomial_perturbation_bounds2 o) (lambda_bounds_hold o) (uniformization_jacobian_cube o) (analytic_uniformization_lie_base o) (uniform_height_of_key_consistency o) (analytic_uniformization_assembled o) (uniform_height_of_lie_analytic_base o) (clifford_sums_estimate o) (canonical_height_bound_for_induced_hom o) (uniformization_density_fact o) (uniform_height_of_prelim_auxiliary o) (bounded_frobenius_prime o) (uniform_height_combination o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (optimal_intersection_stability o) (special_assembly_bound o) (special_main_consequence o) (subalgebra_core_domain o)
theorem special_main_input (o : Hypotheses) : MixedShimura2.Special2.ApproximationLevelStatement :=
  special_reduction_bound o (uniform_height_geometric_hypothesis o) (uniform_height_or_subspace_main o) (conjugation_transport o) (optimal_intersection_stability o) (special_generic_point o) (special_generic_bound o) (special_group_finiteness o) (special_base_domain o)
theorem box_aux_index_ext (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ResiduePowerLifting :=
  Siegel2.FrobeniusProjectiveFiltration.BoxAuxIndex.ext
theorem atom_filtration (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.MinpolyLiftBound :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.monic_relation_bound
theorem mul_s2_condition (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.hErrorNonneg2 :=
  Siegel2.FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.hStep16
theorem additional_joint_input_proof2 (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.OrderDiscriminantBound :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.additional_joint_input_proof
theorem frame_equations_of_atom_filtration (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedDefiningMatrices :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.frameEquations (mul_s2_condition o) (atom_filtration o) (additional_joint_input_proof2 o)
theorem frobenius_filtration_global_sections (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.GlobalSections2 :=
  Siegel2.FrobeniusProjectiveFiltration.BoxAuxIndex.projective_height_properties
theorem paired_row_sections (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedRationalInteriorBall :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.exists_finite_valuation_conditions (frobenius_filtration_global_sections o)
theorem two_le_shift (o : Hypotheses) : Siegel2.ThetaAndLieBounds.hTwoLeShift :=
  Siegel2.ThetaAndLieBounds.hComp11 (prelim_auxiliary_hypothesis o) (lie_domain_transport_by_iso o)
theorem binary_field (o : Hypotheses) : ThetaMatrixArithmetic.BinaryField :=
  ThetaMatrixArithmetic.norm_lower_bound_of_conjugate_bounds (galois_enclosure_with_lifts o)
theorem dyadic_theta_size_bound (o : Hypotheses) : Siegel2.ThetaAndLieBounds.IntegerRelationBound :=
  Siegel2.ThetaAndLieBounds.hSizeBound9 (places_four o) (binary_field o)
theorem special_unif_base (o : Hypotheses) : MixedShimura2.Special2.CountingCurveExistenceStatement :=
  MixedShimura2.UniformizationLift.uniformization_of_combined_hypotheses (prelim_auxiliary_hypothesis o) (lambda_bounds_hold o) (analytic_uniformization_lie_base o) (uniformization_jacobian_cube o) (lie_analytic_dvd_input o) (lie_analytic_extension o) (level_four_periodic_vectors_fixed2 o) (frobenius_degree_input o) (box_aux_index_ext o) (atom_filtration o) (key_consistency o) (relation_condition4 o) (frame_equations_of_atom_filtration o) (paired_row_sections o) (two_le_shift o) (dyadic_theta_size_bound o) (binary_field o) (galois_enclosure_with_lifts o) (jacobi_group_lift o) (mixed_coordinate_statement o) (complex_structure_equivariance o) (mumford_tate_algebra o) (optimal_intersection_stability o) (optimal_infinitesimal_action_minors o) (optimal_component_count o) (optimal_special_closure o) (optimal_height_comparison o)
theorem special_counting_K (o : Hypotheses) : MixedShimura2.Special2.ThetaFieldIntegralityStatement :=
  MixedShimura2.Special2.K.theta_field_integrality_holds (special_counting_input o) (special_paired_flag_transfer o) (special_finiteness o) (base_frame_input o)
theorem special_counting (o : Hypotheses) : MixedShimura2.Special2.ThetaCongruenceRigidityStatement :=
  MixedShimura2.ValuationGaloisDescent.valuation_bound_of_theta (special_counting_input o)
theorem special_final (o : Hypotheses) : MixedShimura2.Special2.ThetaFieldSeparationStatement :=
  ((((((MixedShimura2.IsKeyConsistent.special_theta_results).2).2).2).2).2).2 (special_finiteness o) (special_counting o) (special_counting_K o) (base_frame_input o)
theorem special_component_count (o : Hypotheses) : MixedShimura2.Special2.ModularThetaTransformStatement :=
  (((((MixedShimura2.IsKeyConsistent.special_theta_results).2).2).2).2).1 (optimal_component_count o) (optimal_complexity_bound o)
theorem special_counting_aux (o : Hypotheses) : MixedShimura2.Special2.TruncatedSpanValuationBound :=
  MixedShimura2.Special2.K.theta_valuation_bound_holds (special_counting_input o) (special_paired_flag_transfer o)
theorem special_descent_bounds (o : Hypotheses) : MixedShimura2.Special2.SpecializationGaloisStatement :=
  MixedShimura2.Special2.OrbitCountingAndSpecialization.specialization_galois_of_inputs (analytic_uniformization_h_transfer o) (analytic_uniformization_lie_base o) (box_aux_index_ext o) (scheme_setting_applied o) (degree_filtration_input o) (optimal_intersection_stability o) (optimal_infinitesimal_action_minors o) (special_component_count o) (special_counting_aux o)
theorem joint_index_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder :=
  Siegel2.uniformHeightOrSubspace.I.exists_growth_exponent
theorem special_descent_count (o : Hypotheses) : MixedShimura2.Special2.CurveAlgebraicityStatement :=
  MixedShimura2.Special2.OrbitCountingAndSpecialization.hVolumeLim (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_infinitesimal_action_minors o) (optimal_component_count o) (joint_index_input o)
theorem special_descent_final (o : Hypotheses) : MixedShimura2.Special2.MonodromyTransportStatement :=
  MixedShimura2.Special2.OrbitCountingAndSpecialization.monodromy_transport_of_inputs (analytic_uniformization_lie_base o) (optimal_lie_block_assembly o) (optimal_infinitesimal_action_minors o) (optimal_component_count o) (joint_index_input o) (special_component_count o) (special_counting_input o) (special_counting o) (special_counting_aux o)
theorem rescale_unit (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.EmbeddingValuationEquidistribution :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.rescaleUnit
theorem joint_rescale_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GenericPointWithCuspValuation :=
  Siegel2.uniformHeightOrSubspace.I.exists_generic_valuation_point
theorem left_common_of_level_four_rigidity2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.IndexBoundStatement :=
  Siegel2.uniformHeightOrSubspace.left_common_of_level_four_rigidity
theorem rounded_average (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.QuotientDensityBound :=
  Siegel2.uniformHeightOrSubspace.I.exists_rounded_average (left_common_of_level_four_rigidity2 o)
theorem joint_rounding_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UnionDensityBound :=
  Siegel2.uniformHeightOrSubspace.I.union_density_of_piece_bounds
theorem special_assembly (o : Hypotheses) : MixedShimura2.Special2.SegmentOrPolynomialStatement :=
  special_reduction_consequence o (special_main_input o) (special_unif_base o) (special_counting_K o) (special_final o) (special_descent_bounds o) (special_descent_count o) (special_descent_final o) (special_component_count o) (rescale_unit o) (joint_index_input o) (joint_rescale_input o) (rounded_average o) (joint_rounding_input o)
theorem frobenius_projective_filtration_input (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.uniformApprox :=
  Siegel2.FrobeniusProjectiveFiltration.integral_multiplier_exists
theorem local_valuation_transfer_holds (o : Hypotheses) : MixedShimura2.Special2.LocalValuationTransferStatement :=
  MixedShimura2.ValuationGaloisDescent.theta_arithmetic_of_frobenius_filtration (special_counting_input o) (special_component_count o) (special_counting_K o) (frobenius_projective_filtration_input o)
theorem frobenius_relation_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.valuationTransfer :=
  Siegel2.ValuationGaloisDescent.local_hull_descent_theorem (frobenius_projective_filtration_input o)
theorem frobenius_atom_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds :=
  ((((((Siegel2.ValuationGaloisDescent.all).2).2).2).2).2).1 (atom_filtration o) (frobenius_degree_input o)
theorem valuation_domination_count (o : Hypotheses) : MixedShimura2.Special2.ValuationDominationCountStatement :=
  MixedShimura2.Special2.K.valuation_domination_count_holds (base_frame_input o) (bounded_field_extension2 o)
theorem primitive_specializations_definable (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedExistenceStatement :=
  Siegel2.uniformHeightOrSubspace.AnalyticRigidity.paired_common_condition_proof
theorem local_isogeny_estimate_holds (o : Hypotheses) : MixedShimura2.Special2.LocalIsogenyEstimate :=
  special_closing_input o (atom_frobenius_input o) (horizontal_points o) (atom_star o) (relation_condition4 o) (special_assembly o) (special_counting_K o) (local_valuation_transfer_holds o) (frobenius_relation_consequence o) (frobenius_atom_consequence o) (valuation_domination_count o) (special_base_input o) (primitive_specializations_definable o)
theorem local_place_relation_holds (o : Hypotheses) : MixedShimura2.Special2.LocalPlaceRelationStatement :=
  MixedShimura2.ValuationGaloisDescent.galois_theta_assembly (special_counting_input o) (special_finiteness o) (special_component_count o) (special_maximal_finiteness o)
theorem integral_conjugate (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CartanConjugacy :=
  Siegel2.ValuationGaloisDescent.exists_integral_conjugate (base_frame_input o)
theorem nonsplit_place_count_holds (o : Hypotheses) : MixedShimura2.Special2.NonsplitPlaceCountStatement :=
  special_point_finiteness o (special_orbit_comparison o) (local_isogeny_estimate_holds o) (local_place_relation_holds o) (special_finiteness o) (special_maximal_finiteness o) (integral_conjugate o) (special_base_input o) (optimal_component_count o) (optimal_intersection_stability o)
theorem maximal_theta_place_count (o : Hypotheses) : MixedShimura2.Special2.MaximalThetaPlaceCountStatement :=
  special_counting_bound o (special_orbit_comparison o) (special_base_input o) (special_level_finiteness o) (optimal_infinitesimal_action_minors o) (optimal_component_count o) (mixed_coordinate_statement o) (mumford_tate_algebra o) (unipotent_decomposition o) (optimal_intersection_stability o) (optimal_finitely_many_types o) (nonsplit_place_count_holds o)
theorem tame_level_assembly_holds (o : Hypotheses) : MixedShimura2.Special2.TameLevelAssembly :=
  MixedShimura2.Special2.OrbitCountingAndSpecialization.refinement_statement_of_inputs (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_component_count o)
theorem special_or_small_places (o : Hypotheses) : MixedShimura2.Special2.SpecialOrSmallPlaces :=
  tame_level_assembly_holds o (local_isogeny_estimate_holds o) (special_uniform_finiteness o) (special_base_input o) (optimal_infinitesimal_action_minors o) (mixed_coordinate_statement o)
theorem uniform_level_existence (o : Hypotheses) : MixedShimura2.Special2.UniformLevelExistenceCondition :=
  special_lift_consequence o (special_orbit_comparison o) (special_base_input o) (optimal_special_closure o) (optimal_tangent_rank_bound o) (special_height_upper_bound o) (special_height_lower_bound o) (maximal_theta_place_count o) (special_or_small_places o)
theorem specialized_orthogonality (o : Hypotheses) : JointOrthogonality.specializedOrthogonalityInput :=
  MixedShimura2.Special2.every_atom_of_auxiliary_inputs (optimal_assembled_bundle o) (optimal_lie_block_assembly o) (optimal_minor_assembly o) (optimal_siegel_domain_bound o) (optimal_extension_closure o) (special_base_input o) (global_sections o) (special_lifting o) (uniform_level_existence o) (special_orbit_lower_bound o)
theorem orthogonal_to_both_holds (o : Hypotheses) : JointOrthogonality.OrthogonalToBoth :=
  JointOrthogonality.eq_top_of_base_and_generator_mem (bounded_projector_realization5 o) (optimal_generic_fiber o) (optimal_induced_hom_family o) (optimal_extension_bound o) (optimal_sub_extension o) (specialized_orthogonality o)

theorem importedMixedShimuraZilberPink : MixedShimura2.MixedOptimalityStatement ∧ MixedShimura2.JacobiOptimalityStatement := orthogonal_to_both_holds ⟨⟩

end BundledAxiomProjections
