/- Reading edition
Packages a single propositional hypothesis bundle and derives from it many component
statements, such as height comparisons, Galois and theta descent, Frobenius reduction, Lie
domain transport and frame matrix facts, used in the reduction.
-/

import P.SpecialSubvarieties.D.DiscriminantBoundInstances
import P.SpecialPoints.M.MainTheoremFinalAssembly
import P.PureShimura.T.TwistedTorsionFiberBound
import P.PureShimura.E.ExplicitConstantsForEffectiveBounds
import P.PureShimura.D.DualSpanBoundsAndSmallIntegerPoints
import P.PureShimura.E.ExplicitTranslateCountingBounds
import P.PureShimura.E.ExplicitEliminationAndCentralizerBounds
import P.PureShimura.S.SmallFramesForIsolatedFixedPoints
import P.PureShimura.E.EffectiveStabilizerAssembly
import P.SpecialPoints.A.AnalyticAndPeriodicStabilizerEstimates
import P.SpecialPoints.H.HomogeneousMonomialBasesAndThetaTransfer
import P.SpecialPoints.P.PairedDomainBoundsFromThetaData
import P.SpecialPoints.A.ArithmeticInputsForStabilizerBounds
import P.PureShimura.E.ExplicitStabilizerAndSpectrumBounds
import P.SpecialPoints.B.BoundedEquationsForPeriodModels
import P.SpecialPoints.A.ArithmeticGroupEstimateTransfer
import P.SpecialPoints.I.IteratedBoundsFromValuationEstimates
import P.SpecialPoints.E.ExplicitTowerBoundsAtDivisibleLevels
import P.SpecialPoints.I.IteratedNumberFieldIntegralityBounds
import P.SpecialPoints.S.SchemeEstimateMonotonicity
import P.SpecialPoints.E.ExtractNumberFieldWitnessData
import P.SpecialSubvarieties.G.GroundRelationSchemeTransfer
import P.SpecialSubvarieties.P.PairedBoundsFromCanonicalHeightInput
import P.SpecialPoints.E.ExtendedAckermannIterationBounds
import P.SpecialPoints.A.AnalyticHypothesisSpecializations
import P.SpecialSubvarieties.E.ExplicitBoundsAndTwoVarietyBundle
import P.SpecialPoints.A.AckermannSegmentOutputBounds
import P.SpecialPoints.I.IteratedSegmentReduction
import P.SpecialPoints.B.BoundedAdjointIntertwiningMatrices
import P.PureShimura.S.SecondAuxiliaryIndexAtBound
import P.PureShimura.Q.QuantitativeBranchAssembly
import P.SpecialPoints.S.SupplementaryIntegralityReduction
import P.PureShimura.E.EffectiveFrobeniusReductionAssembly
import P.PureShimura.E.EffectiveFrobHodgeFrameDivisibility
import P.PureShimura.Q.QuantitativeVersionsOfReductionSteps
import P.PureShimura.Q.QuantitativeGaloisLevelCongruence
import P.PureShimura.R.RectangleKernelTransfer
import P.SpecialPoints.I.ImportedResultInstancesHub
import P.PureShimura.U.UniformBoundReductionVariants
import P.SpecialPoints.G.GradedFamilyAndHeightAssembly
import P.PureShimura.M.ModelValuationUpperBound
import P.PureShimura.T.ThetaSpanningAndIteratedBoundAssembly
import P.PureShimura.C.CoordinateMonomialFamilies
import P.PureShimura.Q.QuantitativeTorusSimilitudeApprox
import P.PureShimura.Q.QuantitativeCentralizerSimilitudeCongruence
import P.SpecialPoints.M.ModelEvaluationsAndValuationBounds
import P.PureShimura.P.PrimeToPTorsionAssembly
import P.PureShimura.C.CoreStatementAssembly
import P.PureShimura.Q.QuantitativeCosetRepresentatives
import P.PureShimura.F.FrameworkQuadraticExtensionBound
import P.SpecialPoints.D.DomainBoundsAndExplicitConstantsAssembly
import P.SpecialPoints.P.PolynomialSubstitutionAndChartDerivatives
import P.SpecialPoints.U.UniformStabilizerWitnessEstimates
import P.PureShimura.A.AdditiveRootRelationCertificates
import P.SpecialPoints.F.FactorialCongruencesAndAdjointDegrees
import P.SpecialPoints.B.BoundedFactorizationOnMinimalSubspaces
import P.PureShimura.P.ProductReductionAndKernelBounds
import P.PureShimura.E.EffectiveKillingAndDegreeBounds
import P.SpecialPoints.A.AlgebraicWitnessesFromHeightBounds
import P.SpecialPoints.S.ShortCosetWordsAndMatrixBounds
import P.SpecialPoints.B.BoundedIntegralSpansFromCoordinates
import P.SpecialPoints.B.BoundedProductDomainData
import P.SpecialPoints.A.ArithmeticActionAndTorsionBounds
import P.SpecialPoints.R.ReductionOfBoundedSpecialPoints
import P.SpecialPoints.G.GeneralCongruenceLiftAndRigidity
import P.SpecialPoints.T.ThetaPowerAndPeriodTransfer
import P.SpecialPoints.I.IntegralMatrixBoundsForPeriodValues
import P.SpecialPoints.I.IntegralVectorsFromKillingPairings
import P.SpecialPoints.C.CountableFibersAndScaledThetaPairs
import P.SpecialPoints.T.ThetaWronskianScaleLowerBound
import P.SpecialPoints.Q.QuantitativeThetaSetupAssembly
import P.SpecialPoints.T.ThetaChoiceFromWronskianBounds
import P.SpecialPoints.B.BoundedChartCoverFromMatrixWitnesses
import P.SpecialPoints.E.EquivalenceCompatibilityAssembly
import P.SpecialPoints.C.CellProjectionEntryBounds
import P.SpecialPoints.P.PeriodFiberZeroFreeBound
import P.SpecialPoints.C.CompatibilityScaleBound
import P.SpecialPoints.A.AuxiliaryScaleBound
import P.SpecialPoints.Q.QuadraticFormSizeBound
import P.SpecialPoints.R.ReductionTheoryCounting
import P.SpecialPoints.S.StabilityOfIntegralCoordinateBounds
import P.SpecialPoints.H.HolomorphicGrowthAssembly
import P.SpecialPoints.H.HomogeneousApproximationBounds
import P.SpecialPoints.P.ProjectiveJacobianLowerBounds
import P.SpecialPoints.C.ChartPointDimensionAndBounds
import P.SpecialPoints.T.ThetaWeightLowerBounds
import P.SpecialPoints.T.TransformedThetaHeightBounds
import P.SpecialPoints.Q.QuadraticFormComparison
import P.SpecialPoints.B.BoundedDirectionsForLocalProducts
import P.SpecialPoints.E.EffectiveDomainPointBounds
import P.SpecialPoints.J.JacobianBoundAssembly
import P.SpecialPoints.T.ThetaNormalizationChains
import P.SpecialPoints.G.GlobalHomogeneousGrowthEstimates
import P.SpecialPoints.F.FirstJointChartEstimate
import P.SpecialPoints.T.ThetaCoordinateUpperEstimates
import P.SpecialPoints.I.IntegralSizeFromCongruenceRepresentatives
import P.SpecialPoints.S.ShortMatrixWordsAndCoefficientBounds
import P.SpecialPoints.E.EffectivePrimeAndValuationBounds
import P.SpecialPoints.H.HomogeneousEvaluationAndDeterminantBounds
import P.SpecialPoints.G.GaloisThetaCompatibilityVariants
import P.SpecialPoints.G.GradedIntegralityAndCommonDenominators
import P.SpecialPoints.T.ThetaProductCoordinateModels
import P.SpecialPoints.B.BoundsForNormalizedModelCoordinates
import P.SpecialPoints.T.TorusCharactersAndAnalyticVanishing
import P.PureShimura.B.BoundedHeckeCosetCount
import P.SpecialPoints.C.CountableNormalizedPolynomialValues
import P.SpecialPoints.T.ThetaRatiosAndUnitValues
import P.SpecialPoints.E.EffectiveModelNoetherNormalization
import P.SpecialPoints.B.BoundedRelationsAndIntegralPresentations
import P.SpecialPoints.B.BoundedGaloisFieldsAndTorsion
import P.SpecialPoints.G.GenericEvaluationAndCoordinateAlgebraicity
import P.SpecialPoints.M.MonomialCoverAndInverseModelBounds
import P.SpecialPoints.R.RationalMatrixProductsAndTorsionBounds
import P.SpecialPoints.P.PrimeParameterMatrixEntryBounds
import P.PureShimura.S.SubringInjectivityAndReindexing
import P.PureShimura.N.NormalizedJetFrameExistence
import P.PureShimura.B.BoundedGlobalChartRealization
import P.SpecialPoints.K.KillingFormPullbackIdentities
import P.SpecialPoints.B.BoundedIdealIdentitiesAndLocalization
import P.SpecialPoints.E.EffectiveEtaleLieFrameBounds
import P.SpecialPoints.J.JetRowReconstructionAssembly
import P.SpecialPoints.T.TransformedPolynomialNumeratorBounds
import P.SpecialPoints.I.InvariantNumeratorsAndRowDenominators
import P.SpecialPoints.G.GenericDerivativeAndTransitionBounds
import P.SpecialPoints.B.BoundedDeterminantNumerators
import P.SpecialPoints.L.LevelThreeInvarianceAndPairingBounds
import P.SpecialPoints.P.PeriodBoundProjections
import P.SpecialPoints.F.FieldExtensionAndProductReductions
import P.PureShimura.I.IteratedBoundTransferForTraceBounds
import P.SpecialPoints.H.HermitianPeriodRepresentationBounds
import P.SpecialPoints.O.OpenSetCommutingTangents
import P.SpecialPoints.R.RootDataBoundsFromGrowthInputs
import P.PureShimura.R.RationalSubdomainEmbeddingsOfGadgets
import P.SpecialPoints.S.SmallPrimeAndFieldBounds
import P.SpecialPoints.B.BoundedSimpleDecomposition
import P.SpecialPoints.S.SubspaceDatumBounds
import P.PureShimura.S.SlTwoRepresentationConstructionBounds
import P.PureShimura.D.DominatedHyperbolicityHeightBound
import P.SpecialPoints.I.IntegralSubdatumAndProducts
import P.SpecialPoints.S.SubspaceHeightBounds
import P.SpecialPoints.B.BoundedEigenvectorsForAdjointSeparation
import P.SpecialPoints.R.RationalSubspaceWitnessBounds
import P.SpecialPoints.B.BoundedLieRepresentationEquations
import P.SpecialPoints.B.BoundedUnitaryLieLattices
import P.SpecialPoints.I.IteratedScaleArithmeticBounds
import P.SpecialPoints.K.KernelSpanAndExtension
import P.SpecialPoints.M.MatrixScaleChainBounds
import P.SpecialPoints.W.WeightMovingAndSeparation
import P.SpecialPoints.U.UniformLocalizedEtaleLiftBounds
import P.SpecialPoints.F.FinalDomainConstantBoundAssembly
import P.SpecialPoints.U.UniformGenusBoundAssembly
import P.SpecialPoints.C.CombinedGaloisTraceDescentConsequences
import P.SpecialPoints.A.AssemblyOfPeriodCoordinateConsequences
import P.SpecialPoints.F.FinitenessBranchInputAssembly

set_option autoImplicit false
set_option linter.all false
namespace TwoVarietyReduction
open PureShimuraBounds2 PureShimuraBounds2.J

structure Hypotheses : Prop where
  structureInput : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds

theorem zero_free_region_and_frobenius_prime_inputs (o : Hypotheses) : FinitenessBranchBridge.Hypotheses :=
  PureShimuraBounds2.J.to_combined_input o.structureInput
theorem symplectic_action_and_cocycle_properties (o : Hypotheses) : Siegel2.GramDeterminantBounds :=
  FinitenessBranchBridge.prelim_auxiliary_hypothesis (zero_free_region_and_frobenius_prime_inputs o)
theorem polynomial_perturbation_bounds2 (o : Hypotheses) : Siegel2.SpecialLieStructure :=
  FinitenessBranchBridge.polynomial_perturbation_bounds2 (zero_free_region_and_frobenius_prime_inputs o)
theorem energy_valuation_bounds2 (o : Hypotheses) : Siegel2.SubvarietyBasicProperties :=
  FinitenessBranchBridge.energy_valuation_bounds2 (zero_free_region_and_frobenius_prime_inputs o)
theorem block_lie_products (o : Hypotheses) : Siegel2.BlockLieProducts :=
  FinitenessBranchBridge.block_lie_products (zero_free_region_and_frobenius_prime_inputs o)
theorem lie_domain_transport_by_iso (o : Hypotheses) : Siegel2.LieDomainTransportByIsomorphism :=
  FinitenessBranchBridge.lie_domain_transport_by_iso (zero_free_region_and_frobenius_prime_inputs o)
theorem period_flag_preservation_iff_compatibility (o : Hypotheses) : Siegel2.TorsionCriterion :=
  Siegel2.projection_characterizes_domain
theorem quadratic_projection_bound2 (o : Hypotheses) : Siegel2.QuadraticProjectionBound :=
  FinitenessBranchBridge.quadratic_projection_bound2 (zero_free_region_and_frobenius_prime_inputs o)
theorem theta_stabilizer_and_bounded_form_properties (o : Hypotheses) : Siegel2.SecondAuxIndex :=
  FinitenessBranchBridge.aux_index_holds (zero_free_region_and_frobenius_prime_inputs o)
theorem eventually_exists_grading_representation (o : Hypotheses) : Siegel2.FrobeniusGradingExists :=
  FinitenessBranchBridge.atypical_assembly (zero_free_region_and_frobenius_prime_inputs o)
theorem finite_type_domain_hom_extension (o : Hypotheses) : Siegel2.F.LevelThreeSpecialSetSpec :=
  FinitenessBranchBridge.primary_structure_input (zero_free_region_and_frobenius_prime_inputs o)
theorem prime_ideal_transcendence_rank_properties (o : Hypotheses) : Siegel2.F.AdjointPairs :=
  FinitenessBranchBridge.primary_structure_derived (zero_free_region_and_frobenius_prime_inputs o)
theorem subvariety_and_prime_ideal_correspondence (o : Hypotheses) : Siegel2.F.OperatorAnticommutators :=
  FinitenessBranchBridge.auxiliary_estimate_input (zero_free_region_and_frobenius_prime_inputs o)
theorem frame_product_expansion_norm_bounds (o : Hypotheses) : Siegel2.F.ProductExpansionNormBounds :=
  FinitenessBranchBridge.frame_product_expansion_norm_bounds (zero_free_region_and_frobenius_prime_inputs o)
theorem model_dimension_formula (o : Hypotheses) : Siegel2.F.ModelDimensionFormula :=
  FinitenessBranchBridge.combined_primary_estimate (zero_free_region_and_frobenius_prime_inputs o)
theorem theta_height_parallelogram_bounds4 (o : Hypotheses) : Siegel2.F.hNPos4 :=
  FinitenessBranchBridge.theta_height_parallelogram_bounds4 (zero_free_region_and_frobenius_prime_inputs o)
theorem defining_ideals_and_dimension_in_imported_models (o : Hypotheses) : Siegel2.F.BinaryPolynomial2 :=
  FinitenessBranchBridge.binary_polynomial_input (zero_free_region_and_frobenius_prime_inputs o)
theorem dyadic_theta_dependence4 (o : Hypotheses) : Siegel2.F.hErrorNonneg2 :=
  FinitenessBranchBridge.dyadic_theta_dependence4 (zero_free_region_and_frobenius_prime_inputs o)
theorem unramified_discriminant2 (o : Hypotheses) : Siegel2.F.hRate2 :=
  FinitenessBranchBridge.unramified_discriminant2 (zero_free_region_and_frobenius_prime_inputs o)
theorem complex_automorphism_extension_and_independent_tuples (o : Hypotheses) : Siegel2.F.domainAutomorphismProperties :=
  FinitenessBranchBridge.base_frame_input (zero_free_region_and_frobenius_prime_inputs o)
theorem automorphisms_of_complex_tuples_and_conjugate_orbits (o : Hypotheses) : Siegel2.F.GaloisTransitivity :=
  FinitenessBranchBridge.height_bridge_frame_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem defining_matrix_height_bound5 (o : Hypotheses) : Siegel2.DefiningMatrixHeightBound :=
  FinitenessBranchBridge.defining_matrix_height_bound5 (zero_free_region_and_frobenius_prime_inputs o)
theorem local_uniformization2 (o : Hypotheses) : Siegel2.LocalUniformization :=
  FinitenessBranchBridge.local_uniformization2 (zero_free_region_and_frobenius_prime_inputs o)
theorem lie_domain_algebraicity_and_irreducibility (o : Hypotheses) : Siegel2.LieDomainAlgebraicityAndIrreducibility :=
  FinitenessBranchBridge.lie_domain_algebraicity2 (zero_free_region_and_frobenius_prime_inputs o)
theorem special_set_description_at_level (o : Hypotheses) : Siegel2.LevelThreeSpecialSetDescription :=
  Siegel2.AnalyticInputs2.level_three_special_set_description2 (symplectic_action_and_cocycle_properties o) (local_uniformization2 o) (energy_valuation_bounds2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (theta_stabilizer_and_bounded_form_properties o) (lie_domain_algebraicity_and_irreducibility o)
theorem stabilizer_finiteness (o : Hypotheses) : Siegel2.SiegelCoordinateChart :=
  FinitenessBranchBridge.stabilizer_finiteness (zero_free_region_and_frobenius_prime_inputs o)
theorem subalgebra_gradient_models2 (o : Hypotheses) : Siegel2.TangentSymplecticCorrespondence :=
  FinitenessBranchBridge.subalgebra_gradient_models2 (zero_free_region_and_frobenius_prime_inputs o)
theorem galois_twist_scalars (o : Hypotheses) : Siegel2.MemSubvarietyIffCoordInSlice :=
  FinitenessBranchBridge.galois_twist_scalars (zero_free_region_and_frobenius_prime_inputs o)
theorem transcendence_bound_from_tangent_kernel2 (o : Hypotheses) : Siegel2.TranscendenceBoundFromTangentKernel :=
  FinitenessBranchBridge.transcendence_bound_from_tangent_kernel2 (zero_free_region_and_frobenius_prime_inputs o)
theorem holomorphic_transcendence_degree_rules (o : Hypotheses) : Siegel2.HolomorphicTranscendenceDegreeRules :=
  FinitenessBranchBridge.holomorphic_transcendence_degree_rules (zero_free_region_and_frobenius_prime_inputs o)
theorem siegel_complex_structure_map_properties (o : Hypotheses) : Siegel2.coefficientNorm2 :=
  FinitenessBranchBridge.coeff_norm_holds (zero_free_region_and_frobenius_prime_inputs o)
theorem atypical_estimates (o : Hypotheses) : Siegel2.hCoordBounds :=
  FinitenessBranchBridge.atypical_estimates (zero_free_region_and_frobenius_prime_inputs o)
theorem siegel2_slice_and_projection_identities (o : Hypotheses) : Siegel2.SliceAndProjectionIdentities :=
  Siegel2.AnalyticInputs2.slice_and_projection_identities (siegel_complex_structure_map_properties o) (atypical_estimates o) (polynomial_perturbation_bounds2 o) (stabilizer_finiteness o) (subalgebra_gradient_models2 o) (block_lie_products o)
theorem height_size_comparisons3 (o : Hypotheses) : Siegel2.HeightSizeComparisons :=
  Siegel2.AnalyticInputs2.modular_relation_of_countable_zeros (stabilizer_finiteness o) (subalgebra_gradient_models2 o) (galois_twist_scalars o) (transcendence_bound_from_tangent_kernel2 o) (holomorphic_transcendence_degree_rules o) (siegel2_slice_and_projection_identities o)
theorem defining_height_consequence (o : Hypotheses) : Siegel2.hMulLe17 :=
  Siegel2.AnalyticInputs2.algebraic_size_bounds2 (symplectic_action_and_cocycle_properties o) (energy_valuation_bounds2 o) (block_lie_products o) (theta_stabilizer_and_bounded_form_properties o) (defining_matrix_height_bound5 o) (lie_domain_algebraicity_and_irreducibility o) (prime_ideal_transcendence_rank_properties o) (subvariety_and_prime_ideal_correspondence o) (model_dimension_formula o) (theta_height_parallelogram_bounds4 o) (special_set_description_at_level o) (height_size_comparisons3 o)
theorem paired_flag_transfer (o : Hypotheses) : Siegel2.F.HasPairedFlagTransfer :=
  FinitenessBranchBridge.paired_flag_transfer (zero_free_region_and_frobenius_prime_inputs o)
theorem shift_algebraic_input (o : Hypotheses) : Siegel2.hBetaLe5 :=
  Siegel2.AnalyticInputs2.torsion_values_of_inputs2 (symplectic_action_and_cocycle_properties o) (lie_domain_transport_by_iso o) (theta_stabilizer_and_bounded_form_properties o) (paired_flag_transfer o) (special_set_description_at_level o)
theorem modular_and_theta_form_power_comparison (o : Hypotheses) : Siegel2.ModularAndThetaFormPowerComparison :=
  FinitenessBranchBridge.derived_analytic_input (zero_free_region_and_frobenius_prime_inputs o)
theorem projective_theta_image_closed_on_coordinate_charts (o : Hypotheses) : Siegel2.ProjectiveThetaImageInvariance :=
  FinitenessBranchBridge.projective_theta_invariance (zero_free_region_and_frobenius_prime_inputs o)
theorem siegel2_bounded_theta_form_zero_locus_closed (o : Hypotheses) : Siegel2.BoundedThetaFormZeroLocusClosed :=
  Siegel2.AnalyticInputs2.bounded_theta_form_zero_locus_closed (siegel_complex_structure_map_properties o) (block_lie_products o) (theta_stabilizer_and_bounded_form_properties o) (projective_theta_image_closed_on_coordinate_charts o)
theorem exists_form_with_orbit_zero_locus (o : Hypotheses) : Siegel2.integralFractionGeneratorBounds :=
  Siegel2.AnalyticInputs2.reduction_of_hypotheses (symplectic_action_and_cocycle_properties o)
theorem modular_closed_iff_theta_closed_saturated (o : Hypotheses) : Siegel2.ModularClosedIffThetaClosedSaturated :=
  Siegel2.AnalyticInputs2.theta_locus_closedness_assembly (symplectic_action_and_cocycle_properties o) (theta_stabilizer_and_bounded_form_properties o) (frame_product_expansion_norm_bounds o) (modular_and_theta_form_power_comparison o) (siegel2_bounded_theta_form_zero_locus_closed o) (exists_form_with_orbit_zero_locus o)
theorem special_points_dense_in_lie_domain (o : Hypotheses) : Siegel2.SpecialPointCountabilityAndDensity :=
  FinitenessBranchBridge.atypical_input_alpha (zero_free_region_and_frobenius_prime_inputs o)
theorem finite_compatible_subspaces_at_level (o : Hypotheses) : Siegel2.FiniteCompatibleSubspacesAtLevel :=
  Siegel2.finite_special_subalgebras_bounded_level
theorem galois_transport_lie_domains (o : Hypotheses) : Siegel2.GaloisTransportOfLieDomains :=
  FinitenessBranchBridge.galois_transport_lie_domains (zero_free_region_and_frobenius_prime_inputs o)
theorem galois_action_and_algebraicity_of_special_theta_ratios (o : Hypotheses) : Siegel2.ThetaGaloisTransportAndAlgebraicity :=
  FinitenessBranchBridge.ten_pow_eight_le_T_holds (zero_free_region_and_frobenius_prime_inputs o)
theorem siegel2_theta_special_set_specification (o : Hypotheses) : Siegel2.ThetaSpecialSetSpecification :=
  Siegel2.AnalyticInputs2.theta_special_set_specification (siegel_complex_structure_map_properties o) (symplectic_action_and_cocycle_properties o) (energy_valuation_bounds2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (special_points_dense_in_lie_domain o) (finite_compatible_subspaces_at_level o) (theta_stabilizer_and_bounded_form_properties o) (lie_domain_algebraicity_and_irreducibility o) (frame_product_expansion_norm_bounds o) (galois_transport_lie_domains o) (galois_action_and_algebraicity_of_special_theta_ratios o) (special_set_description_at_level o)
theorem explicit_tower_trivial_on (o : Hypotheses) : GrowthBounds.IsTrivialOn :=
  ⟨(symplectic_action_and_cocycle_properties o), (polynomial_perturbation_bounds2 o), (energy_valuation_bounds2 o), (block_lie_products o), (lie_domain_transport_by_iso o), (period_flag_preservation_iff_compatibility o), (quadratic_projection_bound2 o), (theta_stabilizer_and_bounded_form_properties o), (eventually_exists_grading_representation o), (finite_type_domain_hom_extension o), (prime_ideal_transcendence_rank_properties o), (subvariety_and_prime_ideal_correspondence o), (frame_product_expansion_norm_bounds o), (model_dimension_formula o), (theta_height_parallelogram_bounds4 o), (defining_ideals_and_dimension_in_imported_models o), (dyadic_theta_dependence4 o), (unramified_discriminant2 o), (complex_automorphism_extension_and_independent_tuples o), (automorphisms_of_complex_tuples_and_conjugate_orbits o), (defining_matrix_height_bound5 o), (special_set_description_at_level o), (defining_height_consequence o), (shift_algebraic_input o), (modular_closed_iff_theta_closed_saturated o), (siegel2_theta_special_set_specification o)⟩
theorem level_membership_and_equivariance_of_automorphisms (o : Hypotheses) : PureShimura2.F.CanonicalHeights2 :=
  FinitenessBranchBridge.canonical_heights_finiteness (zero_free_region_and_frobenius_prime_inputs o)
theorem pure_shimura2_level_three_special_set_spec (o : Hypotheses) : PureShimura2.LevelThreeSpecialSetSpec :=
  FinitenessBranchBridge.finiteness_branch_fact (zero_free_region_and_frobenius_prime_inputs o)
theorem vanishing_ideal_minimal_prime_and_generator_bounds (o : Hypotheses) : PureShimuraBounds2.K.LatticeIndexBound :=
  PureShimuraBounds2.K.everyAtom.defectIdeal
theorem complex_equivalence_extension_holds (o : Hypotheses) : PureShimuraBounds2.K.complexEquivalenceExtension :=
  PureShimuraBounds2.FieldClosureComparison.complex_equivalence_extension
theorem automorphic_zilber_pink_reduction2 (o : Hypotheses) : PureShimuraBounds2.U.AutomorphicZilberPinkReduction :=
  PureShimuraBounds2.U.adjoin_eq_top_of_tower_generators (explicit_tower_trivial_on o) (level_membership_and_equivariance_of_automorphisms o) (pure_shimura2_level_three_special_set_spec o) (vanishing_ideal_minimal_prime_and_generator_bounds o) (complex_equivalence_extension_holds o)
theorem bounded_auxiliary_polynomial_exists (o : Hypotheses) : PureShimuraBounds2.U.BoundedAuxiliaryPolynomial :=
  PureShimuraBounds2.U.everyAtom.selectByKeyOrder (zero_free_region_and_frobenius_prime_inputs o)
theorem theta_algebraicity_from_torsion (o : Hypotheses) : PureShimura2.ThetaAlgebraicityFromTorsion :=
  FinitenessBranchBridge.theta_algebraicity_from_torsion (zero_free_region_and_frobenius_prime_inputs o)
theorem iteration_count_bound_holds (o : Hypotheses) : PureShimuraBounds2.U.IterationCountBound :=
  PureShimuraBounds2.U.CoordPolynomial.iteration_count_bound (theta_algebraicity_from_torsion o) (level_membership_and_equivariance_of_automorphisms o)
theorem bounded_equation_environment (o : Hypotheses) : PureShimura2.BoundedEquationFamily.Environment :=
  PureShimuraBounds2.U.everyAtom.norm_sq_variation_bounds (zero_free_region_and_frobenius_prime_inputs o)
theorem period_coordinate_topology (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.PeriodCoordinateTopology :=
  FinitenessBranchBridge.local_expansion_chart_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem component_bounds_from_periods (o : Hypotheses) : PureShimuraBounds2.U.ComponentBoundsFromPeriods :=
  PureShimuraBounds2.U.combine_level_three_scale_bounds (bounded_equation_environment o) (period_coordinate_topology o) (explicit_tower_trivial_on o)
theorem local_structure_of_adapted_frames (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalStructureStatement :=
  FinitenessBranchBridge.bounded_coordinate_descent2 (zero_free_region_and_frobenius_prime_inputs o)
theorem cut_out_orbit_transfer2 (o : Hypotheses) : PureShimuraBounds2.B.CutOutOrbitTransfer :=
  PureShimuraBounds2.B.FormAlgebra.cut_out_orbit_transfer (level_membership_and_equivariance_of_automorphisms o) (local_structure_of_adapted_frames o)
theorem component_bounds_transfer3 (o : Hypotheses) : PureShimuraBounds2.B.ComponentBoundsTransfer :=
  PureShimuraBounds2.B.component_transfer_holds (cut_out_orbit_transfer2 o)
theorem transfer_component_bounds_between_subgroups (o : Hypotheses) : PureShimuraBounds2.U.adicIdeal :=
  PureShimuraBounds2.U.finiteIndex (component_bounds_transfer3 o)
theorem transfer_of_imported_models_and_coordinate_bounds (o : Hypotheses) : PureShimuraBounds2.transferAcrossDomain :=
  PureShimuraBounds2.U.CoordPolynomial.basepoint_invariance
theorem projective_theta_image_invariance2 (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.ProjectiveThetaImageInvariance :=
  FinitenessBranchBridge.projective_theta_image_invariance2 (zero_free_region_and_frobenius_prime_inputs o)
theorem polynomial_growth_subalgebra_and_slash_invariance (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.automorphicFormsClosure :=
  FinitenessBranchBridge.degree_height_comparison (zero_free_region_and_frobenius_prime_inputs o)
theorem has_permutation_expansion (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.HasPermutationExpansion :=
  FinitenessBranchBridge.has_permutation_expansion (zero_free_region_and_frobenius_prime_inputs o)
theorem peaking_approximation_hypothesis (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.PeakingApproximationHypothesis :=
  FinitenessBranchBridge.peaking_approximation_hypothesis (zero_free_region_and_frobenius_prime_inputs o)
theorem finite_nilpotent_cone_cover_with_forms (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.finiteCover :=
  FinitenessBranchBridge.entrywise_analytic_degree_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem local_slice_parametrization (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.localSliceParametrization :=
  FinitenessBranchBridge.entrywise_analytic_n_side (zero_free_region_and_frobenius_prime_inputs o)
theorem side_factor_family (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.SideFactorFamily :=
  FinitenessBranchBridge.side_factor_family (zero_free_region_and_frobenius_prime_inputs o)
theorem control_implies_bounded_equation_family (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.boundedFormsVanishAtCusps :=
  FinitenessBranchBridge.entrywise_analytic_embedding_criterion (zero_free_region_and_frobenius_prime_inputs o)
theorem finite_nilpotent_cone_orbit_cover (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover :=
  FinitenessBranchBridge.finitely_generated_from_family (zero_free_region_and_frobenius_prime_inputs o)
theorem period_chart_openness_and_exponential_automorphisms (o : Hypotheses) : PureShimura2.N.BoundedFrobeniusPrime :=
  FinitenessBranchBridge.n_side_input (zero_free_region_and_frobenius_prime_inputs o)
theorem domain_automorphism_properties (o : Hypotheses) : PureShimura2.N.domainAutomorphismProperties :=
  FinitenessBranchBridge.domain_automorphism_properties (zero_free_region_and_frobenius_prime_inputs o)
theorem chart_bound_scale (o : Hypotheses) : PureShimura2.FunctionalTranscendence.PeriodCoordinateTopology :=
  FinitenessBranchBridge.chart_bound_scale (zero_free_region_and_frobenius_prime_inputs o)
theorem defining_matrix_height_bound3 (o : Hypotheses) : PureShimura2.FunctionalTranscendence.DefiningMatrixHeightBound :=
  FinitenessBranchBridge.defining_matrix_height_bound3 (zero_free_region_and_frobenius_prime_inputs o)
theorem theta_embedding_local_analytic_inverse (o : Hypotheses) : PureShimura2.Z.BoundedResidueBasisDegree :=
  FinitenessBranchBridge.finiteness_z_branch_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem hermitian_domain_parametrization_properties (o : Hypotheses) : PureShimura2.Lie.Comparison2 :=
  FinitenessBranchBridge.lie_comparison (zero_free_region_and_frobenius_prime_inputs o)
theorem period_domain_compatibility (o : Hypotheses) : PureShimura2.Lie.PeriodDomainCompatibility :=
  FinitenessBranchBridge.lie_domain_fact (zero_free_region_and_frobenius_prime_inputs o)
theorem algebraic_integer_galois2 (o : Hypotheses) : PureShimura2.F.hTwoLeC :=
  FinitenessBranchBridge.algebraic_integer_galois2 (zero_free_region_and_frobenius_prime_inputs o)
theorem polynomial_perturbation_bounds (o : Hypotheses) : PureShimura2.F.SpecialLieStructure :=
  FinitenessBranchBridge.polynomial_perturbation_bounds (zero_free_region_and_frobenius_prime_inputs o)
theorem minimal_lie_domain_properties (o : Hypotheses) : PureShimura2.F.MinimalLieDomainProperties :=
  FinitenessBranchBridge.finiteness_input_fact2 (zero_free_region_and_frobenius_prime_inputs o)
theorem lie_domain_transport_by_isomorphism (o : Hypotheses) : PureShimura2.F.LieDomainTransportByIsomorphism :=
  FinitenessBranchBridge.lie_domain_transport_by_isomorphism (zero_free_region_and_frobenius_prime_inputs o)
theorem special_point_countability_and_density (o : Hypotheses) : PureShimura2.F.SpecialPointCountabilityAndDensity :=
  FinitenessBranchBridge.special_point_countability_and_density (zero_free_region_and_frobenius_prime_inputs o)
theorem finite_translates_meeting_reduced_set (o : Hypotheses) : PureShimura2.F.FiniteTranslatesMeetingReducedSet :=
  FinitenessBranchBridge.finite_translates_meeting_reduced_set (zero_free_region_and_frobenius_prime_inputs o)
theorem theta_base_existence (o : Hypotheses) : PureShimura2.ThetaBaseExistence :=
  FinitenessBranchBridge.finitely_generated_base (zero_free_region_and_frobenius_prime_inputs o)
theorem adapted_polynomial_basis2 (o : Hypotheses) : PureShimura2.AdaptedPolynomialBasis :=
  FinitenessBranchBridge.adapted_polynomial_basis2 (zero_free_region_and_frobenius_prime_inputs o)
theorem integral_relation_over_theta_coordinates (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AlgebraicRelationProperty :=
  FinitenessBranchBridge.local_height_bound_from_regularity2 (zero_free_region_and_frobenius_prime_inputs o)
theorem holomorphic_function_axioms (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HolomorphicFunctionAxioms :=
  FinitenessBranchBridge.local_expansion_product (zero_free_region_and_frobenius_prime_inputs o)
theorem numerical_bounds2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.NumericalBounds :=
  FinitenessBranchBridge.numerical_bounds2 (zero_free_region_and_frobenius_prime_inputs o)
theorem component_bounds_transfer (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ComponentBoundsTransfer :=
  FinitenessBranchBridge.component_bounds_transfer (zero_free_region_and_frobenius_prime_inputs o)
theorem hermitian_kernel_and_chart_properties (o : Hypotheses) : PureShimura2.SubdataAndModularForms.ModelDimensionFormula :=
  FinitenessBranchBridge.side_family_kernel_input (zero_free_region_and_frobenius_prime_inputs o)
theorem lie_embedding_datum_transfer (o : Hypotheses) : PureShimura2.SubdataAndModularForms.HasPairedFlagTransfer :=
  FinitenessBranchBridge.adic_lift_paired_flag_transfer (zero_free_region_and_frobenius_prime_inputs o)
theorem automorphism_group_lie_properties (o : Hypotheses) : PureShimura2.SubdataAndModularForms.QuadraticFieldExtensionBound :=
  FinitenessBranchBridge.adic_lift_extension (zero_free_region_and_frobenius_prime_inputs o)
theorem jacobian_form_and_quotient_lower_bound (o : Hypotheses) : PureShimura2.SubdataAndModularForms.QuotientGrowthBound :=
  FinitenessBranchBridge.adic_lift_uniqueness (zero_free_region_and_frobenius_prime_inputs o)
theorem congruence_basis_change_mem_framework (o : Hypotheses) : PureShimura2.ModularFunctionBounds.BoundedThetaSetupExists :=
  FinitenessBranchBridge.weight_basis_eigen_relation (zero_free_region_and_frobenius_prime_inputs o)
theorem holomorphic_division_of_local_domination (o : Hypotheses) : PureShimura2.ModularFunctionBounds.HolomorphicDivision2 :=
  FinitenessBranchBridge.weight_basis_spanning (zero_free_region_and_frobenius_prime_inputs o)
theorem nondegenerate_linear_projection_integrality (o : Hypotheses) : PureShimura2.ModularFunctionBounds.LinearProjectiveEmbedding :=
  FinitenessBranchBridge.weight_basis_independent (zero_free_region_and_frobenius_prime_inputs o)
theorem forms_nondegenerate_subtuple_and_integrality (o : Hypotheses) : PureShimura2.ModularFunctionBounds.ProjectiveEmbeddingFromForms :=
  FinitenessBranchBridge.weight_basis_rational (zero_free_region_and_frobenius_prime_inputs o)
theorem sample_domain_and_coordinate_expansion (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.ModelChartReductionBridge :=
  FinitenessBranchBridge.model_valuation_lower_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem prime_zero_locus_nonvanishing_dense (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.PrimeZeroLocusOpenDense :=
  FinitenessBranchBridge.model_valuation_upper_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem equivariant_basis_change_jacobian_pullback (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.existsUnitJacobianMinor :=
  FinitenessBranchBridge.model_unit_jacobian_minor (zero_free_region_and_frobenius_prime_inputs o)
theorem modular_action_continuity_and_derivative_equivariance (o : Hypotheses) : PureShimura2.scaleFactor5.torsionLevelFromThreeBounds :=
  FinitenessBranchBridge.bridge_filtration_step_input (zero_free_region_and_frobenius_prime_inputs o)
theorem adapted_valuation_estimates4 (o : Hypotheses) : PureShimura2.N.AdaptedValuationEstimates :=
  FinitenessBranchBridge.adapted_valuation_estimates4 (zero_free_region_and_frobenius_prime_inputs o)
theorem theta_descent_galois_stable (o : Hypotheses) : PureShimura2.scaleFactor5.ConjugationDataLaws :=
  PureShimura2.scaleFactor5.ChartVectorFieldCalculus.conjugation_data_laws_hold (domain_automorphism_properties o) (period_chart_openness_and_exponential_automorphisms o) (adapted_valuation_estimates4 o)
theorem local_chart_vector_field_and_lift_properties (o : Hypotheses) : PureShimura2.scaleFactor5.valuationModelCriterion :=
  FinitenessBranchBridge.bridge_filtration_aux_input (zero_free_region_and_frobenius_prime_inputs o)
theorem chart_analyticity_laws (o : Hypotheses) : PureShimura2.scaleFactor5.ChartAnalyticityLaws :=
  FinitenessBranchBridge.bridge_filtration_input (zero_free_region_and_frobenius_prime_inputs o)
theorem exists_equivariant_matrix_form (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.existsEquivariantMatrixForm :=
  FinitenessBranchBridge.entrywise_analytic_bridge (zero_free_region_and_frobenius_prime_inputs o)
theorem equivariant_matrix_form_theta_relations (o : Hypotheses) : PureShimura2.scaleFactor5.AdaptedProfileScheme :=
  PureShimura2.scaleFactor5.S.rankStructure (period_chart_openness_and_exponential_automorphisms o) (domain_automorphism_properties o) (projective_theta_image_invariance2 o) (level_membership_and_equivariance_of_automorphisms o) (exists_equivariant_matrix_form o) (chart_analyticity_laws o) (local_chart_vector_field_and_lift_properties o) (modular_action_continuity_and_derivative_equivariance o)
theorem automorphic_closed_set_criterion2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AutomorphicClosedSetCriterion :=
  FinitenessBranchBridge.automorphic_closed_set_criterion2 (zero_free_region_and_frobenius_prime_inputs o)
theorem modular_algebraicity_laws (o : Hypotheses) : PureShimura2.scaleFactor5.ModularAlgebraicityLaws :=
  PureShimura2.scaleFactor5.K.reduction_step2 (hermitian_domain_parametrization_properties o) (period_domain_compatibility o) (projective_theta_image_invariance2 o) (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (chart_bound_scale o) (component_bounds_transfer o) (automorphic_closed_set_criterion2 o)
theorem valuation_lower_bound_holds (o : Hypotheses) : PureShimura2.scaleFactor5.ValuationLowerBound2 :=
  PureShimura2.scaleFactor5.S.valuation_lower_bound_proof (period_chart_openness_and_exponential_automorphisms o) (domain_automorphism_properties o) (projective_theta_image_invariance2 o) (chart_analyticity_laws o) (local_chart_vector_field_and_lift_properties o) (equivariant_matrix_form_theta_relations o) (modular_algebraicity_laws o)
theorem algebraic_derivative_bounds (o : Hypotheses) : PureShimura2.scaleFactor5.AlgebraicDerivativeBounds :=
  PureShimura2.scaleFactor5.LocalLiftData.twistedKillingForm
theorem theta_descent_degree_bound (o : Hypotheses) : PureShimura2.scaleFactor5.BoundedGenericLift2 :=
  PureShimura2.scaleFactor5.LocalLiftData.bounded_generic_lift_holds (period_chart_openness_and_exponential_automorphisms o) (algebraic_derivative_bounds o) (local_chart_vector_field_and_lift_properties o) (theta_descent_galois_stable o)
theorem theta_descent_height_bound (o : Hypotheses) : PureShimura2.scaleFactor5.JetCorrespondenceRingLaws :=
  PureShimura2.scaleFactor5.JetCorrespondenceAlgebra.jet_correspondence_ring_laws
theorem theta_descent_level_bound (o : Hypotheses) : PureShimura2.scaleFactor5.factorization3 :=
  PureShimura2.scaleFactor5.MatrixAnalyticDerivatives.parameterFiber (domain_automorphism_properties o) (period_chart_openness_and_exponential_automorphisms o)
theorem model_continuation_on_preconnected (o : Hypotheses) : PureShimura2.scaleFactor5.ModelTransitionBounds :=
  PureShimura2.scaleFactor5.S.exists_bounded_algebraic_lift (period_chart_openness_and_exponential_automorphisms o) (domain_automorphism_properties o) (theta_descent_height_bound o) (local_chart_vector_field_and_lift_properties o) (theta_descent_galois_stable o) (equivariant_matrix_form_theta_relations o) (chart_analyticity_laws o) (theta_descent_level_bound o)
theorem algebraic_idempotent_exists (o : Hypotheses) : PureShimura2.scaleFactor5.AlgebraicIdempotentExists :=
  FinitenessBranchBridge.bridge_level_input (zero_free_region_and_frobenius_prime_inputs o)
theorem compact_projection_laws (o : Hypotheses) : PureShimura2.scaleFactor5.CompactProjectionLaws :=
  FinitenessBranchBridge.bridge_level_aux_input (zero_free_region_and_frobenius_prime_inputs o)
theorem weak_special_transcendence_bound (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.WeakSpecialTranscendenceBound :=
  FinitenessBranchBridge.local_expansion_valuation (zero_free_region_and_frobenius_prime_inputs o)
theorem exists_theta_relation_with_nonzero_partial (o : Hypotheses) : PureShimura2.scaleFactor5.LocalImmersionStatement :=
  PureShimura2.scaleFactor5.S.etaOfScale (polynomial_perturbation_bounds o) (chart_analyticity_laws o) (weak_special_transcendence_bound o)
theorem related_models_differ_by_level_three (o : Hypotheses) : PureShimura2.scaleFactor5.PolyGrowthCongruentIsUnipotent :=
  PureShimura2.scaleFactor5.Ab.unique_up_to_congruence (projective_theta_image_invariance2 o) (domain_automorphism_properties o) (modular_action_continuity_and_derivative_equivariance o) (theta_descent_galois_stable o) (compact_projection_laws o) (exists_theta_relation_with_nonzero_partial o)
theorem continuation_along_contractible (o : Hypotheses) : PureShimura2.scaleFactor5.ContinuationAlongContractible :=
  PureShimura2.scaleFactor5.Ab.final_theorem_of_inputs (theta_descent_galois_stable o) (projective_theta_image_invariance2 o) (polynomial_growth_subalgebra_and_slash_invariance o) (modular_action_continuity_and_derivative_equivariance o) (algebraic_idempotent_exists o) (chart_analyticity_laws o) (valuation_lower_bound_holds o) (theta_descent_degree_bound o) (related_models_differ_by_level_three o)
theorem special_point_structure_of_hypotheses (o : Hypotheses) : PureShimura2.scaleFactor5.SpecialPointStructure2 :=
  FinitenessBranchBridge.bridge_level_setup (zero_free_region_and_frobenius_prime_inputs o)
theorem theta_descent_norm_bound (o : Hypotheses) : PureShimura2.scaleFactor5.TraceBallsContractibleAndCovering :=
  PureShimura2.scaleFactor5.ContractibleTraceBalls.trace_balls_contractible_covering (special_point_structure_of_hypotheses o)
theorem trace_ball_properties (o : Hypotheses) : PureShimura2.scaleFactor5.TraceBallProperties :=
  PureShimura2.scaleFactor5.ContractibleTraceBalls.domain_property_of_invariance (projective_theta_image_invariance2 o)
theorem minimal_lie_ad_spanned_by_level (o : Hypotheses) : PureShimura2.scaleFactor5.RationalProjection2.spanCondition :=
  FinitenessBranchBridge.theta_descent_nested_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem commutation_criterion (o : Hypotheses) : PureShimura2.scaleFactor5.CommutationCriterion :=
  PureShimura2.scaleFactor5.CayleyChart.perm_apply_eq_of_fixes_torsion
theorem trace_algebra_extension (o : Hypotheses) : PureShimura2.scaleFactor5.TraceAlgebraExtension :=
  PureShimura2.scaleFactor5.ThresholdObstructionExclusion.no_obstruction_beyond_threshold
theorem exists_automorphism_intertwining_projection (o : Hypotheses) : PureShimura2.scaleFactor5.LiftingStatement3 :=
  PureShimura2.scaleFactor5.ProjectionAlgebra.mem_intertwiner_iff (special_point_structure_of_hypotheses o) (trace_algebra_extension o)
theorem exists_good_wronskian_scalar (o : Hypotheses) : PureShimura2.scaleFactor5.existsGoodWronskianScalar :=
  PureShimura2.scaleFactor5.S.lam (chart_analyticity_laws o) (theta_descent_galois_stable o) (algebraic_idempotent_exists o) (equivariant_matrix_form_theta_relations o) (valuation_lower_bound_holds o) (theta_descent_degree_bound o) (model_continuation_on_preconnected o) (related_models_differ_by_level_three o)
theorem power_sum_nonvanishing (o : Hypotheses) : PureShimura2.scaleFactor5.powerSumNonvanishing :=
  PureShimura2.scaleFactor5.PowerInjectivity.pow
theorem local_charts_exist (o : Hypotheses) : PureShimura2.scaleFactor5.LocalChartsExist :=
  FinitenessBranchBridge.scale_factor_fact (zero_free_region_and_frobenius_prime_inputs o)
theorem padic_gl_lift_from_commensuration (o : Hypotheses) : PureShimura2.scaleFactor5.IsogenyImageLevelCompatibility :=
  PureShimura2.scaleFactor5.RationalProjection2.mul_eq_smul_one_of_reverse (polynomial_perturbation_bounds o) (projective_theta_image_invariance2 o) (minimal_lie_ad_spanned_by_level o) (power_sum_nonvanishing o) (algebraic_idempotent_exists o) (compact_projection_laws o) (local_charts_exist o) (theta_descent_galois_stable o)
theorem padic_gl_transport_between_models (o : Hypotheses) : PureShimura2.scaleFactor5.discLiftingCriterion :=
  PureShimura2.scaleFactor5.DominatesLogIterates.hGlb (projective_theta_image_invariance2 o) (modular_action_continuity_and_derivative_equivariance o) (theta_descent_galois_stable o) (compact_projection_laws o) (chart_analyticity_laws o) (modular_algebraicity_laws o) (related_models_differ_by_level_three o) (continuation_along_contractible o) (theta_descent_norm_bound o) (special_point_structure_of_hypotheses o) (exists_good_wronskian_scalar o) (padic_gl_lift_from_commensuration o)
theorem conjugation_and_analytic_hypotheses (o : Hypotheses) : PureShimura2.scaleFactor5.DominatesLogIterates.PointCountHypotheses :=
  ⟨(projective_theta_image_invariance2 o), (modular_action_continuity_and_derivative_equivariance o), (theta_descent_galois_stable o), (compact_projection_laws o), (chart_analyticity_laws o), (modular_algebraicity_laws o), (related_models_differ_by_level_three o), (continuation_along_contractible o), (theta_descent_norm_bound o), (special_point_structure_of_hypotheses o)⟩
theorem theta_base_with_divisible_weight (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.ThetaBaseWithDivisibleWeight :=
  FinitenessBranchBridge.theta_base_with_divisible_weight (zero_free_region_and_frobenius_prime_inputs o)
theorem exists_expansion_at_level_weight (o : Hypotheses) : PureShimura2.scaleFactor5.IntertwinerEntryBound :=
  PureShimura2.scaleFactor5.IntertwinerBoundFromModularData.standardProductBasis (theta_base_with_divisible_weight o)
theorem automorphic_action_transport_by_level (o : Hypotheses) : PureShimura2.scaleFactor5.LevelTransport :=
  PureShimura2.scaleFactor5.DominatesLogIterates.hkReal (conjugation_and_analytic_hypotheses o) (level_membership_and_equivariance_of_automorphisms o) (component_bounds_transfer o) (exists_expansion_at_level_weight o) (padic_gl_transport_between_models o)
theorem theta_family_data_exists (o : Hypotheses) : PureShimura2.scaleFactor5.GenusTransferExists :=
  FinitenessBranchBridge.scale_factor_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem pure_shimura_hypotheses (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.everyAtom.RestIndex :=
  ⟨(projective_theta_image_invariance2 o), (polynomial_growth_subalgebra_and_slash_invariance o), (has_permutation_expansion o), (peaking_approximation_hypothesis o), (finite_nilpotent_cone_cover_with_forms o), (local_slice_parametrization o), (side_factor_family o), (control_implies_bounded_equation_family o), (finite_nilpotent_cone_orbit_cover o), (period_chart_openness_and_exponential_automorphisms o), (domain_automorphism_properties o), (chart_bound_scale o), (defining_matrix_height_bound3 o), (theta_embedding_local_analytic_inverse o), (hermitian_domain_parametrization_properties o), (period_domain_compatibility o), (complex_automorphism_extension_and_independent_tuples o), (level_membership_and_equivariance_of_automorphisms o), (algebraic_integer_galois2 o), (polynomial_perturbation_bounds o), (minimal_lie_domain_properties o), (lie_domain_transport_by_isomorphism o), (special_point_countability_and_density o), (finite_translates_meeting_reduced_set o), (theta_base_existence o), (adapted_polynomial_basis2 o), (integral_relation_over_theta_coordinates o), (holomorphic_function_axioms o), (numerical_bounds2 o), (component_bounds_transfer o), (hermitian_kernel_and_chart_properties o), (lie_embedding_datum_transfer o), (automorphism_group_lie_properties o), (jacobian_form_and_quotient_lower_bound o), (congruence_basis_change_mem_framework o), (holomorphic_division_of_local_domination o), (nondegenerate_linear_projection_integrality o), (forms_nondegenerate_subtuple_and_integrality o), (sample_domain_and_coordinate_expansion o), (prime_zero_locus_nonvanishing_dense o), (equivariant_basis_change_jacobian_pullback o), (modular_action_continuity_and_derivative_equivariance o), (theta_descent_galois_stable o), (local_chart_vector_field_and_lift_properties o), (chart_analyticity_laws o), (equivariant_matrix_form_theta_relations o), (valuation_lower_bound_holds o), (theta_descent_degree_bound o), (model_continuation_on_preconnected o), (continuation_along_contractible o), (theta_descent_norm_bound o), (trace_ball_properties o), (minimal_lie_ad_spanned_by_level o), (related_models_differ_by_level_three o), (algebraic_idempotent_exists o), (compact_projection_laws o), (special_point_structure_of_hypotheses o), (commutation_criterion o), (exists_automorphism_intertwining_projection o), (padic_gl_transport_between_models o), (automorphic_action_transport_by_level o), (local_charts_exist o), (theta_family_data_exists o)⟩
theorem weighted_holomorphic_bound_halved_on_compact (o : Hypotheses) : Siegel2.AnalyticRigidity :=
  FinitenessBranchBridge.jacobian_transfer (zero_free_region_and_frobenius_prime_inputs o)
theorem algebraic_locus_from_local_charts (o : Hypotheses) : Siegel2.AlgebraicLocusFromLocalCharts :=
  FinitenessBranchBridge.scheme_setting_applied (zero_free_region_and_frobenius_prime_inputs o)
theorem exists_reduced_siegel_representative (o : Hypotheses) : Siegel2.AdaptedPolynomialBasis :=
  FinitenessBranchBridge.preliminary_consequence_input (zero_free_region_and_frobenius_prime_inputs o)
theorem uniform_siegel_level_estimates (o : Hypotheses) : PureShimuraBounds2.Ackermann2.uniformSiegelLevelEstimates :=
  PureShimuraBounds2.J.hTagSpec
theorem global_sections_rank_bound (o : Hypotheses) : PureShimura2.E.GlobalSections2 :=
  FinitenessBranchBridge.estimates_lower_branch (zero_free_region_and_frobenius_prime_inputs o)
theorem approx_padic_nilpotent_exp (o : Hypotheses) : PureShimura2.E.ArithmeticElementsLiftToSiegel :=
  FinitenessBranchBridge.estimates_upper_branch (zero_free_region_and_frobenius_prime_inputs o)
theorem bounded_symplectic_diagonalization3 (o : Hypotheses) : PureShimura2.LinearGroup.BoundedSymplecticDiagonalization :=
  FinitenessBranchBridge.bounded_symplectic_diagonalization3 (zero_free_region_and_frobenius_prime_inputs o)
theorem wronskian_nonvanishing (o : Hypotheses) : PureShimura2.LinearGroup.WronskianNonvanishing :=
  FinitenessBranchBridge.aux_generator_input_fact (zero_free_region_and_frobenius_prime_inputs o)
theorem level_invariant_subspace_ad_invariant (o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.invariantSubspaceClosed :=
  FinitenessBranchBridge.auxiliary_norm_comparison (zero_free_region_and_frobenius_prime_inputs o)
theorem exists_monic_weighted_homogeneous_product (o : Hypotheses) : PureShimura2.heightSubmodule.AuxiliaryPolynomialExistence4 :=
  FinitenessBranchBridge.height_submodule_estimate (zero_free_region_and_frobenius_prime_inputs o)
theorem finite_siegel_cell_cover (o : Hypotheses) : PureShimura2.H.FiniteSiegelCellCover :=
  FinitenessBranchBridge.height_auxiliary_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem analytic_frame_coordinates (o : Hypotheses) : PureShimura2.Lie.AnalyticFrameCoordinates :=
  FinitenessBranchBridge.analytic_frame_coordinates (zero_free_region_and_frobenius_prime_inputs o)
theorem weyl_complete_reducibility (o : Hypotheses) : PureShimura2.BinaryPolynomial2.WeylCompleteReducibility :=
  FinitenessBranchBridge.binary_polynomial_degree_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem finite_nilpotent_cone_cover (o : Hypotheses) : PureShimura2.UniformGenusBound :=
  FinitenessBranchBridge.finiteness_branch_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem local_weak_special_charts (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalWeakSpecialCharts :=
  FinitenessBranchBridge.local_expansion_closure_lemma2 (zero_free_region_and_frobenius_prime_inputs o)
theorem bounded_representatives (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.boundedRepresentatives :=
  FinitenessBranchBridge.bounded_representatives (zero_free_region_and_frobenius_prime_inputs o)
theorem bounded_quotient_integral_over (o : Hypotheses) : PureShimura2.Z.BoundedQuotientIntegralOver :=
  FinitenessBranchBridge.ratio_integrality_input (zero_free_region_and_frobenius_prime_inputs o)
theorem linear_growth_of_translates_in_nilpotent_cones (o : Hypotheses) : PureShimura2.Z.AdaptedProfileScheme :=
  FinitenessBranchBridge.z_adapted_profile_scheme (zero_free_region_and_frobenius_prime_inputs o)
theorem combined_projection_and_profile_inputs (o : Hypotheses) : PureShimuraBounds2.CoreInputAssembly.CoreSiegelAndProjectionInputs :=
  PureShimuraBounds2.CoreInputAssembly.core_conclusion_of_finiteness_inputs (theta_stabilizer_and_bounded_form_properties o) (weighted_holomorphic_bound_halved_on_compact o) (algebraic_locus_from_local_charts o) (symplectic_action_and_cocycle_properties o) (exists_reduced_siegel_representative o) (uniform_siegel_level_estimates o) (control_implies_bounded_equation_family o) (finite_nilpotent_cone_cover_with_forms o) (projective_theta_image_invariance2 o) (finite_nilpotent_cone_orbit_cover o) (polynomial_growth_subalgebra_and_slash_invariance o) (local_slice_parametrization o) (side_factor_family o) (chart_bound_scale o) (defining_matrix_height_bound3 o) (theta_base_existence o) (global_sections_rank_bound o) (approx_padic_nilpotent_exp o) (finite_translates_meeting_reduced_set o) (polynomial_perturbation_bounds o) (level_membership_and_equivariance_of_automorphisms o) (bounded_symplectic_diagonalization3 o) (wronskian_nonvanishing o) (level_invariant_subspace_ad_invariant o) (exists_monic_weighted_homogeneous_product o) (finite_siegel_cell_cover o) (period_domain_compatibility o) (analytic_frame_coordinates o) (hermitian_domain_parametrization_properties o) (domain_automorphism_properties o) (period_chart_openness_and_exponential_automorphisms o) (weyl_complete_reducibility o) (adapted_polynomial_basis2 o) (finite_nilpotent_cone_cover o) (local_weak_special_charts o) (bounded_representatives o) (integral_relation_over_theta_coordinates o) (weak_special_transcendence_bound o) (bounded_quotient_integral_over o) (linear_growth_of_translates_in_nilpotent_cones o)
theorem hermitian_points_have_domain_lifts (o : Hypotheses) : HermitianTransfer.HermitianPointsHaveDomainLifts :=
  FinitenessBranchBridge.bridge_chart_premise (zero_free_region_and_frobenius_prime_inputs o)
theorem period_representation_iff_zero_or_abelian (o : Hypotheses) : PureShimura2.Lie.PeriodRepresentationOfChartBounds :=
  FinitenessBranchBridge.bridge_transfer_premise (zero_free_region_and_frobenius_prime_inputs o)
theorem minuscule_abelian_dichotomy (o : Hypotheses) : PureShimura2.Lie.MinusculeAbelianDichotomy :=
  FinitenessBranchBridge.finiteness_lie_base_input (zero_free_region_and_frobenius_prime_inputs o)
theorem rational_sl2_frame_weight_realization (o : Hypotheses) : PureShimura2.Lie.boundedWeightRealization :=
  FinitenessBranchBridge.finiteness_lie_bounded_weight (zero_free_region_and_frobenius_prime_inputs o)
theorem dominates_ack_iterates_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.J.DominatesAckIterates 9 F :=
  fun F g l => PureShimuraBounds2.J.ground_dominates_ack_iterates (ground_iterated_scale g 0)
theorem linear_system_height_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedLinearSystemSolutions F :=
  fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.linear_systems_have_bounded_solutions (F := (hxPolar^[0] F)) ((dominates_ack_iterates_at_iterated_scale o).at g l 0)
theorem rational_subspace_height_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.tripleNormLimit F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodDomainPowers.hSignSq (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem coordinate_and_subspace_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.frameCoordinateAndSubspaceBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedRootData.blockProjectionMatrix (F := (hxPolar^[1] F)) (G := (hxPolar (hxPolar^[1] F))) ⟨ground_iterated_scale g 1, fun _ => le_rfl⟩ ((linear_system_height_bound_at_iterated_scale o).at g l 1) ((rational_subspace_height_bounds_at_iterated_scale o).at g l 1)
theorem poly_zero_and_eigenvalue_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.jetRowReconstruction F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.jet_row_reconstruction_of_inputs (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem bounded_abelian_lie_extension_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedAbelianLieExtension F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.FrameHeightCriterion.tor (F := (hxPolar^[1] F)) (G := (hxPolar (hxPolar^[1] F))) ⟨ground_iterated_scale g 1, fun _ => le_rfl⟩ ((rational_subspace_height_bounds_at_iterated_scale o).at g l 1)
theorem bounded_full_frame_exists_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedFullFrameExists F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedRootData.fix_advice (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) (complex_automorphism_extension_and_independent_tuples o) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((linear_system_height_bound_at_iterated_scale o).at g l 2) ((poly_zero_and_eigenvalue_bounds_at_iterated_scale o).at g l 2) ((bounded_abelian_lie_extension_at_iterated_scale o).at g l 2)
theorem number_field_degree_and_conjugate_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedNumberFieldAndConjugates F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2.number_field_bounds (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩ ((linear_system_height_bound_at_iterated_scale o).at g l 0)
theorem bounded_abelian_weight_representation_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedAbelianWeightRepresentation F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedMatrixModels.shifted_power_root_bound (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((coordinate_and_subspace_bounds_at_iterated_scale o).at g l 2)
theorem bounded_period_representation_exists_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodRepresentationOfChartBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodRepBounds.cast_val_of_dvd (F := (hxPolar^[3] F)) (G := (hxPolar (hxPolar^[3] F))) ⟨ground_iterated_scale g 3, fun _ => le_rfl⟩ ((number_field_degree_and_conjugate_bounds_at_iterated_scale o).at g l 3) ((bounded_abelian_weight_representation_at_iterated_scale o).at g l 3)
theorem bounded_weight_realization_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedWeightRealization F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2.move (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((number_field_degree_and_conjugate_bounds_at_iterated_scale o).at g l 2) ((coordinate_and_subspace_bounds_at_iterated_scale o).at g l 2)
theorem bounded_int_span_basis_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.RepresentationIdentities F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodDomainPowers.right_independent_of_basis_change (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem lift_datum_and_sl2_frame_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.ResiduePowerLifting F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.KernelSpans.ext (F := (hxPolar^[1] F)) (G := (hxPolar (hxPolar^[1] F))) (automorphisms_of_complex_tuples_and_conjugate_orbits o) ⟨ground_iterated_scale g 1, fun _ => le_rfl⟩ ((linear_system_height_bound_at_iterated_scale o).at g l 1) ((bounded_int_span_basis_at_iterated_scale o).at g l 1) ((number_field_degree_and_conjugate_bounds_at_iterated_scale o).at g l 1)
theorem bounded_common_field_extension_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedCommonFieldExtension F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra.hundred_le_lam (F := (hxPolar^[1] F)) (G := (hxPolar (hxPolar^[1] F))) ⟨ground_iterated_scale g 1, fun _ => le_rfl⟩ ((poly_zero_and_eigenvalue_bounds_at_iterated_scale o).at g l 1)
theorem minuscule_set_root_realization (o : Hypotheses) : PureShimura2.LieFrameReduction.MinusculeSetsNormalize :=
  PureShimura2.LieFrameReduction.T.selectorValue
theorem embedded_domain_representation_and_trace_identities (o : Hypotheses) : PureShimura2.LieFrameReduction.CanonicalHeights2 :=
  PureShimura2.LieFrameReduction.affineLineGrading
theorem admissible_conjugator_cutout_pair (o : Hypotheses) : PureShimura2.LieFrameReduction.EquationHeightBound :=
  PureShimura2.LT.A.cut2 (automorphisms_of_complex_tuples_and_conjugate_orbits o)
theorem integral_preimages_and_real_scalar_generators (o : Hypotheses) : PureShimura2.LieFrameReduction.IntegralPreimagesAndRealScalarGenerators :=
  PureShimura2.LT.A.lieCenter (automorphisms_of_complex_tuples_and_conjugate_orbits o)
theorem symplectic_lie_rep_properties (o : Hypotheses) : PureShimura2.LieFrameReduction.TermModelProperties :=
  PureShimura2.LieFrameReduction.S.derive_bound_from_cut (integral_preimages_and_real_scalar_generators o) (admissible_conjugator_cutout_pair o)
theorem projector_trace_compatibility (o : Hypotheses) : PureShimura2.LieFrameReduction.ProjectorTraceCompatibility :=
  PureShimura2.LieFrameReduction.S.derive_paired_subspace_bound
theorem projector_rank_drop_bound (o : Hypotheses) : PureShimura2.LieFrameReduction.PrimeToPTorsionGeneration :=
  PureShimura2.LieFrameReduction.S.gen
theorem bounded_points_and_representations_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedPointsAndRepresentations F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2.normalized_theta_chart_bounds (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem bounded_admissible_conjugator_pair_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedConjugatorPairRanked F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2.liftArgumentPerm (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem retraction_for_local_charts_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.RetractionForLocalCharts F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2.energy (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem bounded_frame_matrix_exists (o : Hypotheses) : PureShimuraBounds2.LatticeExpressionJoinBound.BoundedFrameMatrixExists :=
  PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2.bounded_of_bounded_mul
theorem bounded_representation_model_exists_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedTermModelExists F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.LieFrameReduction.S.boundedTermModel_of_dominance (𝔉 := (hxPolar^[2] F)) (𝔊 := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((linear_system_height_bound_at_iterated_scale o).at g l 2) ((number_field_degree_and_conjugate_bounds_at_iterated_scale o).at g l 2) ((coordinate_and_subspace_bounds_at_iterated_scale o).at g l 2) (bounded_frame_matrix_exists o) (embedded_domain_representation_and_trace_identities o)
theorem bounded_submodule_and_intertwiner_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedDescendedSections F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.TorsionRigidity.reindexRat (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩ ((linear_system_height_bound_at_iterated_scale o).at g l 0)
theorem bounded_subdatum_basis_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedSubdatumBasis F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.TransferLemmas.bounded_subdatum_basis (F := (hxPolar^[1] F)) (G := (hxPolar (hxPolar^[1] F))) ((linear_system_height_bound_at_iterated_scale o).at g l 1) ⟨ground_iterated_scale g 1, fun _ => le_rfl⟩ ((rational_subspace_height_bounds_at_iterated_scale o).at g l 1)
theorem bounded_subdatum_reduction_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedSubdatumReduction F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.LT.A.hbStep (Φ := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) (automorphisms_of_complex_tuples_and_conjugate_orbits o) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((linear_system_height_bound_at_iterated_scale o).at g l 2) ((coordinate_and_subspace_bounds_at_iterated_scale o).at g l 2) ((bounded_subdatum_basis_at_iterated_scale o).at g l 2)
theorem bounded_intertwining_matrix_lift_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedIntertwiningMatrixLift F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.LieFrameReduction.S.hyperbolicity_from_height_bounds_dominated (𝔉 := (hxPolar^[0] F)) (𝔊 := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩ ((linear_system_height_bound_at_iterated_scale o).at g l 0)
theorem positive_representation_trace_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.positiveRepresentationTraceBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.LieFrameReduction.positive_trace_bounds_of_ingredients (Φ := (hxPolar^[3] F)) (Ψ := (hxPolar (hxPolar^[3] F))) ⟨ground_iterated_scale g 3, fun _ => le_rfl⟩ (minuscule_set_root_realization o) (embedded_domain_representation_and_trace_identities o) (admissible_conjugator_cutout_pair o) (symplectic_lie_rep_properties o) (projector_trace_compatibility o) (projector_rank_drop_bound o) ((coordinate_and_subspace_bounds_at_iterated_scale o).at g l 3) ((bounded_weight_realization_at_iterated_scale o).at g l 3) ((bounded_points_and_representations_at_iterated_scale o).at g l 3) ((bounded_admissible_conjugator_pair_at_iterated_scale o).at g l 3) ((retraction_for_local_charts_at_iterated_scale o).at g l 3) ((bounded_representation_model_exists_at_iterated_scale o).at g l 3) ((bounded_submodule_and_intertwiner_at_iterated_scale o).at g l 3) ((bounded_subdatum_reduction_at_iterated_scale o).at g l 3) ((bounded_intertwining_matrix_lift_at_iterated_scale o).at g l 3)
theorem period_representation_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodRepresentationBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.period_rep_bounds_of_inputs (F := (hxPolar^[4] F)) (G := (hxPolar (hxPolar^[4] F))) ⟨ground_iterated_scale g 4, fun _ => le_rfl⟩ (siegel_complex_structure_map_properties o) (hermitian_points_have_domain_lifts o) (hermitian_domain_parametrization_properties o) (period_representation_iff_zero_or_abelian o) (minuscule_abelian_dichotomy o) (rational_sl2_frame_weight_realization o) ((coordinate_and_subspace_bounds_at_iterated_scale o).at g l 4) ((bounded_full_frame_exists_at_iterated_scale o).at g l 4) ((bounded_period_representation_exists_at_iterated_scale o).at g l 4) ((bounded_weight_realization_at_iterated_scale o).at g l 4) ((lift_datum_and_sl2_frame_at_iterated_scale o).at g l 4) ((bounded_common_field_extension_at_iterated_scale o).at g l 4) ((positive_representation_trace_bounds_at_iterated_scale o).at g l 4)
theorem datum_diagonal_or_extension_dichotomy_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (784 + 5) fun F => PureShimuraBounds2.ThetaCoordinateBounds.BoundedPeriodDichotomy F :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.CoreInputAssembly.torsion_bound_of_integrality_input (combined_projection_and_profile_inputs o) (hxPolar^[5] F) (ground_iterated_scale g 5) ((period_representation_bounds_at_iterated_scale o).at g l 5)
theorem coordinate_columns_from_theta_and_level_bounds (o : Hypotheses) : PureShimuraBounds2.Ackermann2.torsionTransferFromPeriodEstimates :=
  PureShimuraBounds2.Ackermann2.torsion_transfer_of_domain_lifts (hermitian_points_have_domain_lifts o)
theorem diagonal_torsion_from_generalized_inverse (o : Hypotheses) : PureShimuraBounds2.B.DiagonalTorsionFromGeneralizedInverse :=
  PureShimuraBounds2.B.HeightLinearAlgebra.main_statement_of_component_inputs
theorem bounded_generalized_inverse_of_hypotheses (o : Hypotheses) : PureShimuraBounds2.B.BoundedGeneralizedInverse :=
  PureShimuraBounds2.B.HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height
theorem bounded_diagonal_torsion (o : Hypotheses) : PureShimuraBounds2.B.BoundedDiagonalTorsion :=
  (diagonal_torsion_from_generalized_inverse o) (bounded_generalized_inverse_of_hypotheses o)
theorem period_representation_from_inverse_and_torsion (o : Hypotheses) : PureShimuraBounds2.B.PeriodRepresentationFromInverseAndTorsion :=
  PureShimuraBounds2.B.wiring_construction (hermitian_points_have_domain_lifts o)
theorem exists_bounded_period_representation_with_killing_trace (o : Hypotheses) : PureShimuraBounds2.B.BoundedPeriodRepresentationWithKillingTrace :=
  (period_representation_from_inverse_and_torsion o) (bounded_generalized_inverse_of_hypotheses o) (bounded_diagonal_torsion o)
theorem approximation_from_generalized_inverse (o : Hypotheses) : PureShimuraBounds2.B.ApproximationFromGeneralizedInverse :=
  PureShimuraBounds2.B.convex_on
theorem approximable_family_from_killing_trace (o : Hypotheses) : PureShimuraBounds2.B.ApproximableFamilyFromKillingTrace :=
  (approximation_from_generalized_inverse o) (bounded_generalized_inverse_of_hypotheses o)
theorem atypical_height_lower_bound (o : Hypotheses) : Siegel2.ExplicitReducedMetricBounds :=
  Siegel2.explicit_reduced_metric_bounds
theorem explicit_integer_trace_bound (o : Hypotheses) : Siegel2.ExplicitIntegerTraceBound :=
  Siegel2.explicit_integer_entry_trace_bound
theorem congruence_subgroup_index_bound (o : Hypotheses) : PureShimuraBounds2.B.LatticeIndexBound :=
  PureShimuraBounds2.B.IndexBound.defectIdeal (atypical_height_lower_bound o) (explicit_integer_trace_bound o)
theorem complex_structure_algebraic_bound (o : Hypotheses) : PureShimura2.SubdataAndModularForms.ComplexStructureAlgebraicBound :=
  FinitenessBranchBridge.adic_lift_continuation (zero_free_region_and_frobenius_prime_inputs o)
theorem theta_character_exists (o : Hypotheses) : PureShimuraBounds2.B.ThetaCharacterExists :=
  PureShimura2.SubdataAndModularForms.R.transfer_statement (hermitian_kernel_and_chart_properties o) (complex_structure_algebraic_bound o)
theorem grading_level_bounds (o : Hypotheses) : PureShimuraBounds2.B.GradingLevelBounds :=
  PureShimura2.SubdataAndModularForms.T.level_structure_assembly
theorem siegel2_theta_base_existence (o : Hypotheses) : Siegel2.ThetaBaseExistence :=
  FinitenessBranchBridge.atypical_branch (zero_free_region_and_frobenius_prime_inputs o)
theorem normalized_theta_galois_existence (o : Hypotheses) : Siegel2.NormalizedThetaGaloisExistence :=
  FinitenessBranchBridge.atypical_reduction (zero_free_region_and_frobenius_prime_inputs o)
theorem explicit_projection_entry_bound (o : Hypotheses) : GrowthBounds.ExplicitProjectionEntryBound :=
  Siegel2.explicit_projection_entry_bound_proof (siegel_complex_structure_map_properties o) (polynomial_perturbation_bounds2 o)
theorem dyadic_theta_dependence_bound (o : Hypotheses) : Siegel2.ThetaAndLieBounds.LieSizeExponentBound :=
  Siegel2.ThetaAndLieBounds.lie_size_exponent_bound (polynomial_perturbation_bounds2 o) (explicit_projection_entry_bound o)
theorem theta_field_degree_and_height_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.thetaFieldBoundFromCommutingSpan :=
  PureShimura2.SubdataAndModularForms.T.explicit_descent_assembly (siegel2_theta_base_existence o) (normalized_theta_galois_existence o) (dyadic_theta_dependence_bound o)
theorem algebraic_bound_from_field_and_height (o : Hypotheses) : PureShimuraBounds2.Ackermann2.algebraicBoundFromFieldAndHeight :=
  PureShimuraBounds2.Ackermann2.algebraic_bound_of_degree_and_height
theorem congruence_lift_of_level (o : Hypotheses) : PureShimura2.SubdataAndModularForms.CongruenceLiftOfLevel :=
  FinitenessBranchBridge.adic_lift_analyticity (zero_free_region_and_frobenius_prime_inputs o)
theorem coefficient_norm_by_theta_power (o : Hypotheses) : PureShimuraBounds2.Ackermann2.coefficientNormByThetaPower :=
  PureShimura2.SubdataAndModularForms.U.explicit_reduction_assembly (adapted_polynomial_basis2 o) (finite_nilpotent_cone_cover o) (congruence_lift_of_level o)
theorem domain_points_have_hermitian_lifts (o : Hypotheses) : HermitianTransfer.DomainPointsHaveHermitianLifts :=
  FinitenessBranchBridge.bridge_frame_consequence (zero_free_region_and_frobenius_prime_inputs o)
theorem b_theta_height_bound_of_generating_set (o : Hypotheses) : PureShimuraBounds2.B.ThetaHeightBoundOfGeneratingSet :=
  PureShimuraBounds2.B.TorsionRigidity.den (siegel_complex_structure_map_properties o) (local_uniformization2 o) (block_lie_products o) (dyadic_theta_dependence_bound o)
theorem uniform_congruence_lift_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.uniformCongruenceLiftBound :=
  PureShimuraBounds2.B.TorsionRigidity.torsion_rigidity_chain (siegel_complex_structure_map_properties o) (symplectic_action_and_cocycle_properties o) (atypical_estimates o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (domain_points_have_hermitian_lifts o) (hermitian_points_have_domain_lifts o) (bounded_generalized_inverse_of_hypotheses o) (b_theta_height_bound_of_generating_set o) (explicit_projection_entry_bound o)
theorem partner_subspace_bounded_span (o : Hypotheses) : PureShimuraBounds2.Ackermann2.MinimalSubspaceSpanBound :=
  PureShimuraBounds2.Ackermann2.bounded_integral_span_of_coords
theorem galois_lift_input_code_index_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.GaloisLiftInputCodeIndexBound :=
  PureShimuraBounds2.Ackermann2.val (partner_subspace_bounded_span o)
theorem coordinate_columns_from_diagonal_restriction_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.ThetaCoordinateBounds.ColumnsFromBoundedPeriods F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (coordinate_columns_from_theta_and_level_bounds o) (bounded_diagonal_torsion o) (exists_bounded_period_representation_with_killing_trace o) (approximable_family_from_killing_trace o) (congruence_subgroup_index_bound o) (theta_character_exists o) (grading_level_bounds o) (uniform_siegel_level_estimates o) (theta_field_degree_and_height_bound o) (algebraic_bound_from_field_and_height o) (coefficient_norm_by_theta_power o) (uniform_congruence_lift_bound o) (galois_lift_input_code_index_bound o) (hxPolar^[0] F) (ground_iterated_scale g 0)
theorem irreducible_form_bounds_from_row_schedules (o : Hypotheses) : PureShimuraBounds2.Ackermann2.IrreducibleFormBoundsFromRowSchedules :=
  PureShimuraBounds2.Ackermann2.torsion_bound_from_period_generation
theorem bounded_coset_representative (o : Hypotheses) : PureShimuraBounds2.Ackermann2.FiniteCosetRepresentatives :=
  PureShimuraBounds2.Ackermann2.bounded_coset_representatives
theorem valuation_matrix_ackermann_reduction (o : Hypotheses) : PureShimuraBounds2.ValuationMatrixBounds.HasAckermannReduction :=
  PureShimuraBounds2.ValuationMatrixBounds.ackermann_reduction
theorem conjugated_matrix_entry_bound (o : Hypotheses) : PureShimuraBounds2.ValuationMatrixBounds.ConjugatedMatrixEntryBound :=
  PureShimuraBounds2.ValuationMatrixBounds.conjugate_entry_bound_holds
theorem finite_same_value_fiber_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.UniformDedekindZetaZeroFreeRegion F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.zeroFree_scale (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem quadratic_form_growth_at_period_points_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.QuadraticFormGrowthAtPeriodPoints F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.sizeBound_scale (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem siegel_set_cover_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.ValuationMatrixBounds.ArithmeticActionClosedSetCriterion F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ArithmeticClosedSetReduction (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) (valuation_matrix_ackermann_reduction o) (conjugated_matrix_entry_bound o) ((finite_same_value_fiber_at_iterated_scale o).at g l 1) ((quadratic_form_growth_at_period_points_at_iterated_scale o).at g l 1)
theorem projection_entry_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.ValuationMatrixBounds.ProjectionEntryBoundsAtPeriodPoints F :=
  fun F g l => PureShimuraBounds2.ValuationMatrixBounds.cellBound_of_ground (G := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem domain_projection_congruence_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 2) fun F => PureShimuraBounds2.AdaptedPolynomialBasis F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.LocalCoordinateBounds.reduce2 (F := (hxPolar^[2] F)) (ground_iterated_scale g 2) ((siegel_set_cover_bounds_at_iterated_scale o).at g l 2) ((projection_entry_bound_at_iterated_scale o).at g l 2)
theorem subfamily_stability_from_bounds (o : Hypotheses) : PureShimuraBounds2.Ackermann2.SubfamilyStabilityFromBounds :=
  PureShimuraBounds2.Ackermann2.period_generation_from_reduction
theorem sub_family_stable_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.ThetaCoordinateBounds.SubFamilyStable F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (subfamily_stability_from_bounds o) (hxPolar^[3] F) (ground_iterated_scale g 3) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 3) ((rational_subspace_height_bounds_at_iterated_scale o).at g l 3)
theorem irreducible_datum_row_schedule_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (784 + 0) fun F => PureShimuraBounds2.Ackermann2.IrreducibleDatumRowScheduleBound F :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.CoreInputAssembly.coefficient_descent_at_iterated_scale (combined_projection_and_profile_inputs o) (hxPolar^[0] F) (ground_iterated_scale g 0)
theorem vanishing_criterion_row_schedule_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (784 + 0) fun F => PureShimuraBounds2.Ackermann2.VanishingCriterionRowScheduleBound F :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.CoreInputAssembly.vertexSetoid (combined_projection_and_profile_inputs o) (hxPolar^[0] F) (ground_iterated_scale g 0)
theorem irreducible_form_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 784) fun F => PureShimuraBounds2.ThetaCoordinateBounds.IrreducibleFormBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (irreducible_form_bounds_from_row_schedules o) (bounded_coset_representative o) (hxPolar^[784] F) (ground_iterated_scale g 784) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 784) ((sub_family_stable_at_iterated_scale o).at g l 784) ((irreducible_datum_row_schedule_bound_at_iterated_scale o).at g l 784) ((vanishing_criterion_row_schedule_bound_at_iterated_scale o).at g l 784)
theorem bounded_irreducible_decomp_central_kernel_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedSimpleDecomposition F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra.bounded_simple_decomposition (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((linear_system_height_bound_at_iterated_scale o).at g l 2) ((rational_subspace_height_bounds_at_iterated_scale o).at g l 2) ((bounded_subdatum_basis_at_iterated_scale o).at g l 2)
theorem bounded_irreducible_decomposition_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 3 fun F => PureShimuraBounds2.ThetaCoordinateBounds.BoundedIrreducibleDecomposition F :=
  fun F g l => PureShimuraBounds2.J.extract_field_and_map_witnesses (F := (hxPolar^[3] F)) ((bounded_irreducible_decomp_central_kernel_at_iterated_scale o).at g l 3)
theorem bounded_form_and_normalized_expansion_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (9 + 789) fun F => PureShimuraBounds2.ThetaCoordinateBounds.BoundedFormProperty F :=
  .intStep 9 (fun G => (hxPolar^[9] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ThetaCoordinateBounds.everyAtom.all (pure_shimura_hypotheses o) (F := (hxPolar^[789] F)) (ground_iterated_scale g 789) ((datum_diagonal_or_extension_dichotomy_at_iterated_scale o).at g l 789) ((coordinate_columns_from_diagonal_restriction_at_iterated_scale o).at g l 789) ((irreducible_form_bounds_at_iterated_scale o).at g l 789) ((sub_family_stable_at_iterated_scale o).at g l 789) ((bounded_irreducible_decomposition_at_iterated_scale o).at g l 789) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 789)
theorem congruence_lift_fixing_centralizer_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.ThetaCoordinateBounds.CongruenceLiftFixingCentralizer F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ThetaCoordinateBounds.MatrixSubspaceSizeProperties.exists_int_lift_of_reduction (F := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 3)
theorem exists_explicit_inequalities_scheme_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (9 + 798) fun F => PureShimuraBounds2.existsAdmissibleThetaChoice F :=
  .intStep 9 (fun G => (hxPolar^[9] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ThetaCoordinateBounds.everyAtom.top (pure_shimura_hypotheses o) (F := (hxPolar^[798] F)) (ground_iterated_scale g 798) ((bounded_form_and_normalized_expansion_at_iterated_scale o).at g l 798) ((bounded_irreducible_decomposition_at_iterated_scale o).at g l 798) ((congruence_lift_fixing_centralizer_at_iterated_scale o).at g l 798)
theorem core_implication_chain (o : Hypotheses) : PureShimuraBounds2.existsAdmissibleThetaChoice PureShimuraBounds2.hFirstFamily :=
  scheme_bound_of_iterated_base (exists_explicit_inequalities_scheme_at_iterated_scale o)
theorem bounded_hermitian_domain_point_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.approxPoint F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.DomainPointBounds.hyPos (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem arithmetic_form_bounds_from_theta_setup_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.ThetaChartSetup.AdmissibleSetupFromThetaData F S :=
  fun F g l => PureShimuraBounds2.ThetaChartSetup.admissible_setup_of_theta_bounds (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (hxPolar^[0] F) S
theorem height_size_uniform_from_core (o : Hypotheses) : PureShimuraBounds2.HeightSizeComparisons.uniformFromCore :=
  PureShimuraBounds2.HeightSizeComparisons.everyAtom.top (zero_free_region_and_frobenius_prime_inputs o)
theorem height_size_algebraic_admissible_growth (o : Hypotheses) : PureShimuraBounds2.HeightSizeComparisons.algebraicAdmissibleGrowth :=
  PureShimuraBounds2.HeightSizeComparisons.PolynomialFiberBounds.ack_growth_of_bounded_parameters
theorem bounded_wronskian_power_expansion2 (o : Hypotheses) : PureShimura2.FunctionalTranscendence.BoundedWronskianPowerExpansion :=
  FinitenessBranchBridge.bounded_wronskian_power_expansion2 (zero_free_region_and_frobenius_prime_inputs o)
theorem analytic_coordinates_from_automorphic_form_ratios (o : Hypotheses) : PureShimuraBounds2.HeightSizeComparisons.AnalyticFrameCoordinates :=
  PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds.left_supplement_of_base (period_chart_openness_and_exponential_automorphisms o) (domain_automorphism_properties o) (defining_matrix_height_bound3 o) (bounded_wronskian_power_expansion2 o) (modular_action_continuity_and_derivative_equivariance o)
theorem dense_period_subspace_is_top4 (o : Hypotheses) : PureShimuraBounds2.HeightSizeComparisons.DensePeriodSubspaceIsTop :=
  PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds.Comparison3 (local_charts_exist o)
theorem bounded_frame_cover_from_theta_support (o : Hypotheses) : PureShimuraBounds2.ThetaChartSetup.ChartsFromBoundedThetaData :=
  PureShimuraBounds2.ThetaChartSetup.FieldInequalityAt.uniform_flag_bound_of_step (defining_matrix_height_bound3 o) (level_membership_and_equivariance_of_automorphisms o) (wronskian_nonvanishing o) (analytic_coordinates_from_automorphic_form_ratios o) (dense_period_subspace_is_top4 o)
theorem effective_domain_and_chart_bounds_step_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.ThetaChartSetup.GeometryFromTransportAndInverse F :=
  fun F g l => PureShimuraBounds2.ThetaChartSetup.FrameCountingBounds.geometryFromTransportAndInverse_holds (hxPolar^[0] F)
theorem projected_transport_bound (o : Hypotheses) : PureShimuraBounds2.ThetaChartSetup.ProjectedTransportBound :=
  PureShimuraBounds2.ThetaChartSetup.KillingFormTransport.exists_supported_translate_relation (hermitian_domain_parametrization_properties o) (period_domain_compatibility o)
theorem exists_adapted_projection (o : Hypotheses) : PureShimuraBounds2.ThetaChartSetup.ExistsCommutingIdempotentInverse :=
  PureShimuraBounds2.HeightSizeComparisons.everyAtom.mid (zero_free_region_and_frobenius_prime_inputs o)
theorem analytic_disc_comparison_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.AnalyticDiscDistortionBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.LocalChart.comparisonBound_scale (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem charts_exist_and_bounded_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.PeriodCoordinateTopology F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.LocalChart.chartBound_scale (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem effective_domain_and_chart_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.HeightSizeComparisons.EffectiveDomainAndChartBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((effective_domain_and_chart_bounds_step_at_iterated_scale o).at g l 1) (projected_transport_bound o) (exists_adapted_projection o) (ground_iterated_scale g 1) ((analytic_disc_comparison_at_iterated_scale o).at g l 1) ((charts_exist_and_bounded_at_iterated_scale o).at g l 1)
theorem theta_setup_from_quantitative_bounds_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.ThetaChartSetup.ThetaSetupFromQuantitativeBounds F S :=
  fun F g l => PureShimuraBounds2.ThetaChartSetup.FrameCountingBounds.bounded_theta_setup_of_estimates (hxPolar^[0] F) S
theorem common_algebraic_parameter (o : Hypotheses) : PureShimuraBounds2.ThetaChartSetup.CommonAlgebraicParameter :=
  PureShimuraBounds2.ThetaChartSetup.exists_common_algebraic_parameter
theorem theta_chart_refinement (o : Hypotheses) : PureShimuraBounds2.ThetaChartSetup.WronskianScaleLowerBound :=
  PureShimuraBounds2.ThetaChartSetup.wronskian_scale_lower_bound
theorem wronskian_power_rep_from_value_bounds_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.ThetaChartSetup.WronskiansFromTorsionValues F S :=
  fun F g l => PureShimuraBounds2.ThetaChartSetup.wronskian_rep_of_torsion_bounds (level_membership_and_equivariance_of_automorphisms o) (wronskian_nonvanishing o) (hxPolar^[0] F) S
theorem height_domination_reduction (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.HeightDominationReduction :=
  PureShimuraBounds2.ThetaCoordinateBounds.IndexBound.height_domination_statement
theorem height_domination_extension (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.HeightDominationExtension :=
  (height_domination_reduction o) (theta_base_existence o) (nondegenerate_linear_projection_integrality o)
theorem local_projective_immersion_and_factorization (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.RetractionForLocalCharts :=
  PureShimuraBounds2.ThetaCoordinateBounds.PolynomialChartFunctions.energy (defining_matrix_height_bound3 o) (theta_embedding_local_analytic_inverse o)
theorem analytic_dilation_rigidity_of_hypotheses (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.AnalyticDilationRigidity :=
  PureShimuraBounds2.ThetaCoordinateBounds.Morphism3.analytic_dilation_rigidity
theorem coord_polynomial_point_count_hypotheses (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.CoordPolynomial.PointCountHypotheses :=
  ⟨(projective_theta_image_invariance2 o), (period_chart_openness_and_exponential_automorphisms o), (domain_automorphism_properties o), (modular_action_continuity_and_derivative_equivariance o), (theta_descent_galois_stable o), (local_chart_vector_field_and_lift_properties o), (chart_analyticity_laws o), (polynomial_growth_subalgebra_and_slash_invariance o), (component_bounds_transfer o), (equivariant_matrix_form_theta_relations o), (valuation_lower_bound_holds o), (theta_descent_degree_bound o), (model_continuation_on_preconnected o), (continuation_along_contractible o), (theta_descent_norm_bound o), (trace_ball_properties o), (minimal_lie_ad_spanned_by_level o), (automorphism_group_lie_properties o), (local_projective_immersion_and_factorization o), (analytic_dilation_rigidity_of_hypotheses o)⟩
theorem local_constancy_of_eigenfunction (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.LocalConstancyOfEigenfunction :=
  PureShimuraBounds2.ThetaCoordinateBounds.CoordPolynomial.rigidity_from_chart_input (coord_polynomial_point_count_hypotheses o) (local_charts_exist o)
theorem wronskian_power_point_count_hypotheses (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds.PointCountHypotheses :=
  ⟨(level_membership_and_equivariance_of_automorphisms o), (polynomial_perturbation_bounds o), (lie_domain_transport_by_isomorphism o), (special_point_countability_and_density o), (theta_base_existence o), (integral_relation_over_theta_coordinates o), (holomorphic_function_axioms o), (sample_domain_and_coordinate_expansion o), (equivariant_basis_change_jacobian_pullback o), (jacobian_form_and_quotient_lower_bound o), (chart_analyticity_laws o), (height_domination_extension o), (local_constancy_of_eigenfunction o)⟩
theorem contracting_stabilizer_reduction (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.ContractingStabilizerReduction :=
  PureShimuraBounds2.ThetaCoordinateBounds.PolynomialChartFunctions.bounded_contracting_stabilizers
theorem torsion_values_level_bound (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.BoundedContractingStabilizers (PureShimuraBounds2.A 20) :=
  (contracting_stabilizer_reduction o) (complex_automorphism_extension_and_independent_tuples o) (automorphism_group_lie_properties o)
theorem bounded_wronskian_power_expansion_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.ThetaCoordinateBounds.BoundedWronskianPowerExpansion F :=
  fun F g l => PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds.bounded_wronskian_power_expansion (F := (hxPolar^[0] F)) (wronskian_power_point_count_hypotheses o) (torsion_values_level_bound o) (ground_iterated_scale g 0)
theorem bounded_form_and_independent_expansion_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 798 fun F => PureShimuraBounds2.ThetaChartSetup.TorsionEmbeddingInputs F :=
  fun F g l => PureShimuraBounds2.J.paired_bounds_of_height_and_growth (level_membership_and_equivariance_of_automorphisms o) (F := (hxPolar^[798] F)) ((bounded_form_and_normalized_expansion_at_iterated_scale o).at g l 798)
theorem val_bounds_from_explicit_inequalities_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.ThetaChartSetup.TorsionValuesFromExplicitBounds F S :=
  fun F g l => PureShimuraBounds2.ThetaChartSetup.val_of_cleared_denominator (hxPolar^[0] F) S
theorem canonical_theta_value_bounds_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 0) fun F => PureShimuraBounds2.ThetaChartSetup.CanonicalThetaValueBounds F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((val_bounds_from_explicit_inequalities_at_iterated_scale o S).at g l 0) (ground_iterated_scale g 0) ((of_groundRelation n).at g l 0)
theorem wronskian_power_representation_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (2 + 798) fun F => PureShimuraBounds2.ThetaChartSetup.WronskianPowerRepresentation F S :=
  .intStep 2 (fun G => (hxPolar (hxPolar G))) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((wronskian_power_rep_from_value_bounds_at_iterated_scale o S).at g l 798) (ground_iterated_scale g 798) ((of_groundRelation n).at g l 798) ((bounded_wronskian_power_expansion_at_iterated_scale o).at g l 798) ((bounded_form_and_independent_expansion_at_iterated_scale o).at g l 798) ((canonical_theta_value_bounds_at_iterated_scale o S n).at g l 798)
theorem aux_generator_special_linear (o : Hypotheses) : PureShimura2.LinearGroup.SL :=
  FinitenessBranchBridge.aux_generator_special_linear (zero_free_region_and_frobenius_prime_inputs o)
theorem coordinate_growth_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.ProjectiveThetaImageInvariance F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.compatibility_scale (F := (hxPolar^[0] F)) (projective_theta_image_invariance2 o) (ground_iterated_scale g 0)
theorem uniform_level_points_in_cusps_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.uniformLevelPointsInCusps F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.BoundedEquationFamily.bounded_chart_cover_of_growth (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem cusp_covering_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.ValuationMatrixBounds.ThetaModularProducts F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3.cusp_of_orders_11223 (F := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 3) ((uniform_level_points_in_cusps_at_iterated_scale o).at g l 3)
theorem cusp_data_estimates_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.scaleFactor5 F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.CuspNeighborhoods.dist_sq_le_of_segment (projective_theta_image_invariance2 o) (side_factor_family o) (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem homogeneous_growth_at_period_points_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.ValuationMatrixBounds.growthEstimate2 F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds.tagCoordMap (F := (hxPolar^[4] F)) (domain_automorphism_properties o) (projective_theta_image_invariance2 o) (side_factor_family o) (ground_iterated_scale g 4) ((cusp_covering_at_iterated_scale o).at g l 4) ((cusp_data_estimates_at_iterated_scale o).at g l 4) ((coordinate_growth_bounds_at_iterated_scale o).at g l 4)
theorem generic_bounded_point_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.IsSpecialPoint F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.DomainPointBounds.genericFiberMap (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem exists_bounded_stabilizer_constant (o : Hypotheses) : PureShimuraBounds2.EffectiveBounds3.BoundedStabilizerConstant :=
  PureShimuraBounds2.EffectiveBounds3.EquivariantExponentBounds.finite_doubleCosets_of_bound (automorphisms_of_complex_tuples_and_conjugate_orbits o)
theorem core_uniform_point_stabilizer_bound (o : Hypotheses) : PureShimuraBounds2.EffectiveStabilizerBounds.uniformPointStabilizerBound :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.uniform_point_stabilizer_explicit
theorem frame_point_stabilizer_bound (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.uniformPointStabilizerBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.stabilizer_bound_iterated (F := (hxPolar^[0] F)) (exists_bounded_stabilizer_constant o) (core_uniform_point_stabilizer_bound o) (ground_iterated_scale g 0)
theorem frame_local_models (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.ValuationMatrixBounds.LocalModels F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.LocalMatrixProducts.supportFiltration (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((frame_point_stabilizer_bound o).at g l 1)
theorem frame_bounded_point_vanishing_criterion (o : Hypotheses) : AtIteratedScale 6 (1 + 5) fun F => PureShimuraBounds2.ValuationMatrixBounds.boundedPointVanishingCriterion F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.HolomorphicGrowth.growthBound_scale (F := (hxPolar^[5] F)) (ground_iterated_scale g 5) ((homogeneous_growth_at_period_points_at_iterated_scale o).at g l 5) ((charts_exist_and_bounded_at_iterated_scale o).at g l 5) ((frame_local_models o).at g l 5)
theorem scheme_level_holomorphic_coordinate_height_comparison (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 6) fun F => PureShimuraBounds2.ValuationMatrixBounds.HolomorphicCoordinateHeightComparison F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.HomogeneousApprox.composeLeft (F := (hxPolar^[6] F)) (S := S) (ground_iterated_scale g 6) ((of_groundRelation n).at g l 6) ((generic_bounded_point_at_iterated_scale o).at g l 6) ((frame_bounded_point_vanishing_criterion o).at g l 6) ((charts_exist_and_bounded_at_iterated_scale o).at g l 6)
theorem scheme_level_projective_height_laws (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 7) fun F => PureShimuraBounds2.ValuationMatrixBounds.ProjectiveHeightLaws F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.TransformedThetaBounds.height_properties_of_number_field_eq (projective_theta_image_invariance2 o) (aux_generator_special_linear o) (exists_monic_weighted_homogeneous_product o) (F := (hxPolar^[7] F)) (S := S) (ground_iterated_scale g 7) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 7) ((coordinate_growth_bounds_at_iterated_scale o).at g l 7) ((homogeneous_growth_at_period_points_at_iterated_scale o).at g l 7) ((scheme_level_holomorphic_coordinate_height_comparison o S n).at g l 7)
theorem scheme_level_frame_determinant_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 8) fun F => PureShimuraBounds2.ValuationMatrixBounds.FrameDeterminantBounds F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3.nu2 (F := (hxPolar^[8] F)) (S := S) (projective_theta_image_invariance2 o) (ground_iterated_scale g 8) ((of_groundRelation n).at g l 8) ((scheme_level_projective_height_laws o S n).at g l 8) ((frame_bounded_point_vanishing_criterion o).at g l 8) ((cusp_covering_at_iterated_scale o).at g l 8) ((cusp_data_estimates_at_iterated_scale o).at g l 8) ((coordinate_growth_bounds_at_iterated_scale o).at g l 8) ((quadratic_form_growth_at_period_points_at_iterated_scale o).at g l 8)
theorem theta_monomial_sum_exp_bounds (o : Hypotheses) : PureShimura2.H.ThetaRatioExponentialBounds :=
  FinitenessBranchBridge.height_final_input (zero_free_region_and_frobenius_prime_inputs o)
theorem theta_decay_beats_polynomial (o : Hypotheses) : PureShimura2.Z.ThetaDecayBeatsPolynomial :=
  PureShimura2.Z.Lower.normalization_scale (theta_monomial_sum_exp_bounds o) (projective_theta_image_invariance2 o)
theorem scheme_level_dimension_ultraproduct (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 9) fun F => PureShimuraBounds2.ValuationMatrixBounds.DimensionUltraproduct F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds.up (F := (hxPolar^[9] F)) (S := S) (domain_automorphism_properties o) (projective_theta_image_invariance2 o) (side_factor_family o) (ground_iterated_scale g 9) (control_implies_bounded_equation_family o) (theta_decay_beats_polynomial o) ((of_groundRelation n).at g l 9) ((cusp_covering_at_iterated_scale o).at g l 9) ((cusp_data_estimates_at_iterated_scale o).at g l 9) ((scheme_level_frame_determinant_bounds o S n).at g l 9)
theorem scheme_level_growth_prop (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 10) fun F => PureShimuraBounds2.ValuationMatrixBounds.growthProp F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3.zero_add_shift_eq_mixed_add_zero (F := (hxPolar^[10] F)) (S := S) (ground_iterated_scale g 10) ((scheme_level_dimension_ultraproduct o S n).at g l 10)
theorem scheme_level_unit_jacobian_minor (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 1) fun F => PureShimuraBounds2.ValuationMatrixBounds.existsUnitJacobianMinor F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ProjectiveJacobian.base_scale_input (defining_matrix_height_bound3 o) (theta_embedding_local_analytic_inverse o) (F := (hxPolar^[1] F)) (S := S) (ground_iterated_scale g 1) ((of_groundRelation n).at g l 1) ((charts_exist_and_bounded_at_iterated_scale o).at g l 1)
theorem exists_bounded_translate_of_theta_sum_lower_bound (o : Hypotheses) : PureShimura2.H.growthProp :=
  FinitenessBranchBridge.height_growth_prop (zero_free_region_and_frobenius_prime_inputs o)
theorem scheme_level_height_normalization (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.HeightNormalization F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.PolynomialFiberBounds.ad_diagonal_mulVec_basis (F := (hxPolar^[0] F)) (S := S) (exists_bounded_translate_of_theta_sum_lower_bound o) (linear_growth_of_translates_in_nilpotent_cones o) (theta_monomial_sum_exp_bounds o) (ground_iterated_scale g 0) ((of_groundRelation n).at g l 0)
theorem cusp_lower_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.ValuationMatrixBounds.LinearDescentOfTrivialTorsionFiber F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds.first_joint_of_inputs (F := (hxPolar^[1] F)) (domain_automorphism_properties o) (projective_theta_image_invariance2 o) (side_factor_family o) (ground_iterated_scale g 1) ((cusp_data_estimates_at_iterated_scale o).at g l 1)
theorem scheme_level_unit_combination (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 9) fun F => PureShimuraBounds2.ValuationMatrixBounds.unitCombination F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.PolynomialFiberBounds.lo (F := (hxPolar^[9] F)) (S := S) (ground_iterated_scale g 9) ((of_groundRelation n).at g l 9) ((scheme_level_frame_determinant_bounds o S n).at g l 9) ((scheme_level_height_normalization o S n).at g l 9) ((frame_bounded_point_vanishing_criterion o).at g l 9) ((cusp_lower_bound_at_iterated_scale o).at g l 9) ((generic_bounded_point_at_iterated_scale o).at g l 9) ((cusp_covering_at_iterated_scale o).at g l 9) ((cusp_data_estimates_at_iterated_scale o).at g l 9)
theorem scheme_level_bounded_theta_setup (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 800) fun F => PureShimuraBounds2.ThetaChartSetup.BoundedThetaSetupExists F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((theta_setup_from_quantitative_bounds_at_iterated_scale o S).at g l 800) (common_algebraic_parameter o) (theta_chart_refinement o) (ground_iterated_scale g 800) ((of_groundRelation n).at g l 800) ((wronskian_power_representation_at_iterated_scale o S n).at g l 800) ((effective_domain_and_chart_bounds_at_iterated_scale o).at g l 800) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 800) ((scheme_level_frame_determinant_bounds o S n).at g l 800) ((scheme_level_growth_prop o S n).at g l 800) ((scheme_level_unit_jacobian_minor o S n).at g l 800) ((scheme_level_unit_combination o S n).at g l 800)
theorem scheme_level_arithmetic_form_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 801) fun F => PureShimuraBounds2.ArithmeticFormBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((arithmetic_form_bounds_from_theta_setup_at_iterated_scale o S).at g l 801) (height_size_uniform_from_core o) (height_size_algebraic_admissible_growth o) (bounded_frame_cover_from_theta_support o) (scaled_pair_bound_of_family_equation.at g l 801) n.2 ((effective_domain_and_chart_bounds_at_iterated_scale o).at g l 801) ((scheme_level_bounded_theta_setup o S n).at g l 801) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 801)
theorem field_degree_bound_from_finite_galois_orbit (o : Hypotheses) : ThetaMatrixArithmetic.pairedRowProduct :=
  FinitenessBranchBridge.theta_paired_row_product (zero_free_region_and_frobenius_prime_inputs o)
theorem energy_valuation_bounds (o : Hypotheses) : PureShimura2.F.SubvarietyBasicProperties :=
  FinitenessBranchBridge.energy_valuation_bounds (zero_free_region_and_frobenius_prime_inputs o)
theorem special_closure_spec (o : Hypotheses) : PureShimuraBounds2.F.SpecialClosureSpec :=
  PureShimura2.PrimeFiltrationFamily.M.height_statement_of_inputs (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (theta_algebraicity_from_torsion o)
theorem level_three_special_set_description (o : Hypotheses) : PureShimura2.F.LevelThreeSpecialSetDescription :=
  FinitenessBranchBridge.level_three_special_set_description (zero_free_region_and_frobenius_prime_inputs o)
theorem partner_descent_and_kernel_test_bounds (o : Hypotheses) : PureShimura2.LinearGroup.StepDescentProperty :=
  FinitenessBranchBridge.aux_generator_matrix_fact (zero_free_region_and_frobenius_prime_inputs o)
theorem torsion_level_from_descent_bounds (o : Hypotheses) : PureShimuraBounds2.Ackermann2.torsionLevelFromDescentBounds :=
  PureShimura2.LinearGroup.CoordinateAgreement.torsion_level_from_descent (level_three_special_set_description o) (partner_descent_and_kernel_test_bounds o)
theorem source_torsion_level_from_three_bounds (o : Hypotheses) : PureShimuraBounds2.torsionLevelOfIterate :=
  PureShimura2.LinearGroup.CoordinateAgreement.branch_witness_assembly (field_degree_bound_from_finite_galois_orbit o) (special_closure_spec o) (torsion_level_from_descent_bounds o)
theorem integral_descent_kernel_level (o : Hypotheses) : PureShimuraBounds2.Ackermann2.kernelLevelFromProductAndThetaBounds :=
  PureShimura2.Top.MainReduction4.kernelLevel_proof
theorem integral_descent_bounded_product_datum (o : Hypotheses) : PureShimuraBounds2.Ackermann2.boundedProductDatum :=
  PureShimuraBounds2.Ackermann2.bounded_product_datum2
theorem integral_descent_compatible_lift (o : Hypotheses) : PureShimuraBounds2.Ackermann2.compatibleLiftFromProductBound :=
  PureShimura2.Top.ProductDatumLevels.compatibleLift_of_productBound (level_membership_and_equivariance_of_automorphisms o) (lie_domain_transport_by_isomorphism o) (partner_subspace_bounded_span o) (integral_descent_bounded_product_datum o)
theorem integral_descent_theta_lift (o : Hypotheses) : PureShimuraBounds2.Ackermann2.thetaLiftFromScaledPairs :=
  PureShimuraBounds2.Ackermann2.ThetaRatiosAndUnitValues.theta_lift_bound_of_scaled_pairs
theorem eigenvector_height_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.EigenvectorHeightBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.RootSpaces.weight_vector_bound_of_inputs (F := (hxPolar^[1] F)) (G := (hxPolar (hxPolar^[1] F))) ⟨ground_iterated_scale g 1, fun _ => le_rfl⟩ ((linear_system_height_bound_at_iterated_scale o).at g l 1) ((poly_zero_and_eigenvalue_bounds_at_iterated_scale o).at g l 1)
theorem bounded_frame_rescaling_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedFrameRescaling F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.RootSpaces.rep (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((eigenvector_height_bound_at_iterated_scale o).at g l 2)
theorem bounded_tori_and_reduction_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedToriAndFrameReductions F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedMatrixModels.selectionMatrix (F := (hxPolar^[3] F)) (G := (hxPolar (hxPolar^[3] F))) (automorphisms_of_complex_tuples_and_conjugate_orbits o) ⟨ground_iterated_scale g 3, fun _ => le_rfl⟩ ((poly_zero_and_eigenvalue_bounds_at_iterated_scale o).at g l 3) ((bounded_frame_rescaling_at_iterated_scale o).at g l 3)
theorem type_a_lift_from_abelian_frame_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.NonabelianReduction F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedMatrixModels.matrix_model_of_lattice_and_rep_bounds (F := (hxPolar^[3] F)) (G := (hxPolar (hxPolar^[3] F))) ⟨ground_iterated_scale g 3, fun _ => le_rfl⟩ ((linear_system_height_bound_at_iterated_scale o).at g l 3) ((poly_zero_and_eigenvalue_bounds_at_iterated_scale o).at g l 3) ((number_field_degree_and_conjugate_bounds_at_iterated_scale o).at g l 3) ((bounded_abelian_weight_representation_at_iterated_scale o).at g l 3)
theorem bounded_product_datum_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedProductDatum F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.TransferLemmas.bounded_product_datum (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem bounded_affine_subspace_lift_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedAffineSubspaceLift F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.main_reduction_of_inputs (F := (hxPolar^[4] F)) (G := (hxPolar (hxPolar^[4] F))) ⟨ground_iterated_scale g 4, fun _ => le_rfl⟩ (hermitian_domain_parametrization_properties o) (minuscule_abelian_dichotomy o) (rational_sl2_frame_weight_realization o) ((coordinate_and_subspace_bounds_at_iterated_scale o).at g l 4) ((bounded_tori_and_reduction_at_iterated_scale o).at g l 4) ((bounded_full_frame_exists_at_iterated_scale o).at g l 4) ((bounded_weight_realization_at_iterated_scale o).at g l 4) ((lift_datum_and_sl2_frame_at_iterated_scale o).at g l 4) ((type_a_lift_from_abelian_frame_at_iterated_scale o).at g l 4) ((bounded_irreducible_decomp_central_kernel_at_iterated_scale o).at g l 4) ((bounded_product_datum_at_iterated_scale o).at g l 4) ((bounded_common_field_extension_at_iterated_scale o).at g l 4)
theorem uniform_reduction_family_bound_step (o : Hypotheses) : PureShimuraBounds2.Ackermann2.reductionToFiniteFamilyBounds :=
  PureShimura2.LinearGroup.EffectiveHeightBounds4.cartan_embedding (polynomial_perturbation_bounds o)
theorem uniform_reduction_family_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.EffectiveBounds3.uniformReductionFamilyBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (uniform_reduction_family_bound_step o) (hxPolar^[3] F) (ground_iterated_scale g 3) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 3)
theorem k_algebraic_height_properties (o : Hypotheses) : PureShimuraBounds2.K.algebraicHeightProperties :=
  PureShimuraBounds2.K.EqualityExpansion.algebraic_height_properties
theorem k_bounded_primitive_element (o : Hypotheses) : PureShimuraBounds2.K.boundedPrimitiveElementStatement :=
  PureShimuraBounds2.K.AuxiliaryGaloisFields.bounded_primitive_element (k_algebraic_height_properties o)
theorem core_trace_descent_bounds (o : Hypotheses) : PureShimuraBounds2.Setup6.traceDescentBounds :=
  PureShimuraBounds2.LocalizedEtaleBounds.core_bound_two_mul_sq
theorem good_level_multiple_bound (o : Hypotheses) : GrowthBounds.unipotentGrowth :=
  GrowthBounds.growth_at_twentieth_iterate
theorem explicit_tower_kernel_and_descent (o : Hypotheses) : GrowthBounds.KernelAndDescentFromGrowthBounds :=
  PureShimuraBounds2.J.paired_tower_bounds_at_thirty
theorem explicit_tower_theta_ratio_equations (o : Hypotheses) : GrowthBounds.ThetaRatioEquationsFromGrowthBounds :=
  PureShimuraBounds2.J.tower_equation_bound_at_eight
theorem explicit_tower_algebraic_relation_height_bound (o : Hypotheses) : GrowthBounds.algebraicRelationHeightBound :=
  GrowthBounds.J.htBound6
theorem siegel_lie_subalgebra_properties (o : Hypotheses) : Siegel2.ThetaAndLieBounds.PeriodMatrixStructure :=
  FinitenessBranchBridge.dyadic_theta_transfer (zero_free_region_and_frobenius_prime_inputs o)
theorem support_degree_and_log_growth_bounds (o : Hypotheses) : Siegel2.ThetaAndLieBounds.ValuationBoundStatement :=
  FinitenessBranchBridge.branch_auxiliary_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem growth_bounds_torsion_level_from_descent_bounds (o : Hypotheses) : GrowthBounds.torsionLevelFromDescentBounds :=
  Siegel2.ThetaAndLieBounds.assemble_relation_input_bundle (siegel_lie_subalgebra_properties o) (support_degree_and_log_growth_bounds o)
theorem atypical_counting_bound (o : Hypotheses) : Siegel2.DerivedSubalgebraIndexBound :=
  Siegel2.derived_subalgebra_index_bound (siegel_complex_structure_map_properties o) (atypical_estimates o) (polynomial_perturbation_bounds2 o)
theorem explicit_weighted_inverse_bound (o : Hypotheses) : Siegel2.ExplicitWeightedInverseBound :=
  Siegel2.explicit_inverse_weighted_estimate
theorem uniform_cell_assignment_bound (o : Hypotheses) : PureShimuraBounds2.UniformConstantBounds.UniformGenusBound :=
  PureShimuraBounds2.UniformConstantBounds.uniform_genus_bound_of_auxiliaries GrowthBounds.J.mem_admissible_iff (good_level_multiple_bound o) (explicit_tower_kernel_and_descent o) (explicit_tower_theta_ratio_equations o) (explicit_tower_algebraic_relation_height_bound o) (growth_bounds_torsion_level_from_descent_bounds o) (atypical_counting_bound o) (explicit_weighted_inverse_bound o) (atypical_height_lower_bound o) (explicit_integer_trace_bound o)
theorem minimal_lie_domain_properties2 (o : Hypotheses) : Siegel2.MinimalLieDomainProperties :=
  FinitenessBranchBridge.minimal_lie_domain_properties2 (zero_free_region_and_frobenius_prime_inputs o)
theorem weighted_matrix_mono_kronecker_blocks (o : Hypotheses) : Siegel2.ReducedBoundProperties :=
  FinitenessBranchBridge.prelim_reduction_hypothesis (zero_free_region_and_frobenius_prime_inputs o)
theorem galois_inverse_and_commutant_transport (o : Hypotheses) : Siegel2.GaloisInverseAndCommutantTransport :=
  FinitenessBranchBridge.galois_inverse_commutant (zero_free_region_and_frobenius_prime_inputs o)
theorem symplectic_std_and_theta_char_on_rationals (o : Hypotheses) : Siegel2.ThetaAndLieBounds.ThetaStandardAndRational :=
  FinitenessBranchBridge.theta_standard_rational2 (zero_free_region_and_frobenius_prime_inputs o)
theorem theta_char_shift_scaling_and_dual_level (o : Hypotheses) : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed :=
  FinitenessBranchBridge.theta_matrix_level_four_fixed (zero_free_region_and_frobenius_prime_inputs o)
theorem galois_transport_of_realizations (o : Hypotheses) : PureShimura2.GaloisTransportOfRealizations :=
  FinitenessBranchBridge.bridge_domain_input (zero_free_region_and_frobenius_prime_inputs o)
theorem stabilizer_fixes_centralizer_mod_level (o : Hypotheses) : PureShimura2.StabilizerFixesCentralizerModLevel :=
  FinitenessBranchBridge.aux_final_consequence (zero_free_region_and_frobenius_prime_inputs o)
theorem self_correspondence_preserves_minimal_lie (o : Hypotheses) : PureShimura2.LinearGroup.SelfCorrespondencePreservesLeafSpace :=
  FinitenessBranchBridge.aux_generator_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem valuation_matrix_bounds3 (o : Hypotheses) : PureShimura2.LinearGroup.ValuationMatrixBounds :=
  FinitenessBranchBridge.valuation_matrix_bounds3 (zero_free_region_and_frobenius_prime_inputs o)
theorem integral_scaling_height_bound2 (o : Hypotheses) : PureShimura2.LinearGroup.IntegralScalingHeightBound :=
  FinitenessBranchBridge.integral_scaling_height_bound2 (zero_free_region_and_frobenius_prime_inputs o)
theorem galois_correspondence_inv_and_level_equivariance (o : Hypotheses) : PureShimura2.LinearGroup.FrobeniusNorm :=
  FinitenessBranchBridge.aux_generator_base_input (zero_free_region_and_frobenius_prime_inputs o)
theorem aux_generator_field (o : Hypotheses) : PureShimura2.LinearGroup.K :=
  FinitenessBranchBridge.aux_generator_field (zero_free_region_and_frobenius_prime_inputs o)
theorem minimal_lie_domain_galois_transport (o : Hypotheses) : PureShimura2.LinearGroup.MinimalLieDomainGaloisTransport :=
  FinitenessBranchBridge.minimal_lie_domain_galois_transport (zero_free_region_and_frobenius_prime_inputs o)
theorem paired_coordinates_cut_out_by_torsion (o : Hypotheses) : PureShimura2.LinearGroup.ProductCompatibility3 :=
  FinitenessBranchBridge.paired_coordinates_cut_out_by_torsion (zero_free_region_and_frobenius_prime_inputs o)
theorem siegel_model_exists (o : Hypotheses) : PureShimura2.LinearGroup.SiegelModelExists :=
  FinitenessBranchBridge.bridge_chart_input (zero_free_region_and_frobenius_prime_inputs o)
theorem matrix_intertwining_congruence (o : Hypotheses) : PureShimura2.LinearGroup.GaloisConjugationStatement :=
  FinitenessBranchBridge.bridge_chart_aux_input (zero_free_region_and_frobenius_prime_inputs o)
theorem datum_and_siegel_correspondence_pair (o : Hypotheses) : PureShimura2.LinearGroup.HasPermutationExpansion :=
  FinitenessBranchBridge.bridge_domain_premise (zero_free_region_and_frobenius_prime_inputs o)
theorem congruence_compatible_of_galois_compatible (o : Hypotheses) : PureShimura2.HasPermutationExpansion.CongruenceOfGaloisCompatibility :=
  PureShimura2.LinearGroup.ResidueSubspaceFamily.compatible_of_reduction (integral_scaling_height_bound2 o) (polynomial_perturbation_bounds o) (galois_correspondence_inv_and_level_equivariance o) (aux_generator_field o) (minimal_lie_domain_galois_transport o) (paired_coordinates_cut_out_by_torsion o) (siegel_model_exists o) (matrix_intertwining_congruence o) (datum_and_siegel_correspondence_pair o)
theorem coordinate_denominator_bound (o : Hypotheses) : PureShimura2.BinaryPolynomial2.CoordinateDenominatorBound :=
  PureShimura2.BinaryPolynomial2.padic_embedding_statement_holds
theorem modular_intertwining_dim_and_lie_ops (o : Hypotheses) : PureShimura2.F.FieldEmbeddingTransfer :=
  FinitenessBranchBridge.bridge_frame_derived (zero_free_region_and_frobenius_prime_inputs o)
theorem admissible_torus_poly_generator (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.TorsionReductionRigidity :=
  FinitenessBranchBridge.bridge_orbit_input (zero_free_region_and_frobenius_prime_inputs o)
theorem fixing_endomorphism_properties (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.FixingEndomorphismProperties :=
  FinitenessBranchBridge.bridge_orbit_aux_input (zero_free_region_and_frobenius_prime_inputs o)
theorem galois_mod_level_unique_and_finite_kernel (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds :=
  FinitenessBranchBridge.bridge_orbit_step_input (zero_free_region_and_frobenius_prime_inputs o)
theorem good_places_and_special_point_support_field (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.unipotentGrowth :=
  FinitenessBranchBridge.bridge_orbit_setup (zero_free_region_and_frobenius_prime_inputs o)
theorem paired_correspondences_of_theta_families (o : Hypotheses) : PureShimura2.LinearGroup.hasSizeBound :=
  FinitenessBranchBridge.size_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem bounded_local_data_primes (o : Hypotheses) : PureShimura2.BinaryPolynomial2.EffectivePrimeBound.BoundedLocalDataPrimes :=
  PureShimura2.BinaryPolynomial2.EffectivePrimeBound.main_theorem8 (integral_scaling_height_bound2 o) (polynomial_perturbation_bounds o) (galois_correspondence_inv_and_level_equivariance o) (aux_generator_field o) (minimal_lie_domain_galois_transport o) (paired_coordinates_cut_out_by_torsion o) (paired_correspondences_of_theta_families o)
theorem scheme_ladic_lie_algebra_from_inputs (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.ladicLieAlgebraFromInputs S :=
  PureShimura2.BinaryPolynomial2.EffectivePrimeBound.conditional_inputs_of_linear_hyp (coordinate_denominator_bound o) (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (minimal_lie_domain_properties o) (special_point_countability_and_density o) (algebraic_integer_galois2 o) (modular_intertwining_dim_and_lie_ops o) (galois_correspondence_inv_and_level_equivariance o) (valuation_matrix_bounds3 o) (bounded_symplectic_diagonalization3 o) (admissible_torus_poly_generator o) (fixing_endomorphism_properties o) (galois_mod_level_unique_and_finite_kernel o) (good_places_and_special_point_support_field o) (bounded_local_data_primes o) S
theorem padic_logarithm_existence (o : Hypotheses) : PureShimura2.BinaryPolynomial2.LogarithmExistence :=
  PureShimura2.BinaryPolynomial2.padic_logVector_properties
theorem galois_transport_of_lie_domains (o : Hypotheses) : PureShimura2.GaloisTransportOfLieDomains :=
  FinitenessBranchBridge.galois_transport_of_lie_domains (zero_free_region_and_frobenius_prime_inputs o)
theorem galois_transport_of_homomorphisms (o : Hypotheses) : PureShimura2.GaloisTransportOfHomomorphisms :=
  FinitenessBranchBridge.bridge_domain_step_input (zero_free_region_and_frobenius_prime_inputs o)
theorem bounded_affine_subspace_lift (o : Hypotheses) : PureShimura2.Top.boundedAffineSubspaceLift :=
  FinitenessBranchBridge.finiteness_top_aux_consequence (zero_free_region_and_frobenius_prime_inputs o)
theorem place_matching_automorphism_exists (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.PlaceExistenceHypothesis :=
  FinitenessBranchBridge.bridge_orbit_premise (zero_free_region_and_frobenius_prime_inputs o)
theorem fixed_torus_lift_eigenvalue_valuation (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.hasTranslationInvariantSize.EigenDecomposition S :=
  FinitenessBranchBridge.bridge_filtration_consequence (zero_free_region_and_frobenius_prime_inputs o) S
theorem scheme_factorial_power_intertwined_mod_subgroup (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.factorial_power_intertwined_mod_subgroup S :=
  PureShimura2.BinaryPolynomial2.A.twisted_minor_bound_holds (padic_logarithm_existence o) (coordinate_denominator_bound o) (valuation_matrix_bounds3 o) (place_matching_automorphism_exists o) (admissible_torus_poly_generator o) (fixing_endomorphism_properties o) (galois_mod_level_unique_and_finite_kernel o) S (fixed_torus_lift_eigenvalue_valuation o S)
theorem scheme_ladic_lie_algebra_properties (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.LadicLieAlgebraProperties S :=
  (scheme_ladic_lie_algebra_from_inputs o S) (padic_logarithm_existence o) (galois_transport_of_lie_domains o) (galois_transport_of_homomorphisms o) (stabilizer_fixes_centralizer_mod_level o) (self_correspondence_preserves_minimal_lie o) (bounded_affine_subspace_lift o) (scheme_factorial_power_intertwined_mod_subgroup o S)
theorem galois_transport_of_equivariant_basis_changes (o : Hypotheses) : PureShimura2.LinearGroup.ProjectiveHeightLaws :=
  FinitenessBranchBridge.number_field_height_props (zero_free_region_and_frobenius_prime_inputs o)
theorem scheme_torsion_generation_reduction (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.TorsionGenerationReduction S :=
  PureShimura2.BinaryPolynomial2.BoundedRepresentation.gen (siegel_complex_structure_map_properties o) (symplectic_action_and_cocycle_properties o) (siegel2_theta_base_existence o) (normalized_theta_galois_existence o) (symplectic_std_and_theta_char_on_rationals o) (theta_char_shift_scaling_and_dual_level o) (field_degree_bound_from_finite_galois_orbit o) (polynomial_perturbation_bounds o) (minimal_lie_domain_properties o) (self_correspondence_preserves_minimal_lie o) (galois_transport_of_equivariant_basis_changes o) (datum_and_siegel_correspondence_pair o) (matrix_intertwining_congruence o) (galois_mod_level_unique_and_finite_kernel o) S
theorem trace_form_reductive_criterion_alg_closed (o : Hypotheses) : PureShimura2.BinaryPolynomial2.TraceFormReductiveCriterionAlgClosed :=
  PureShimura2.BinaryPolynomial2.W.killing_derived_compl_center
theorem centralizer_vanishing_reduction (o : Hypotheses) : PureShimura2.BinaryPolynomial2.CentralizerVanishingReduction :=
  PureShimura2.BinaryPolynomial2.W.centralizer_of_dense_specialization
theorem binary_polynomial_homogeneous (o : Hypotheses) : PureShimura2.BinaryPolynomial2.CartanConjugacy :=
  FinitenessBranchBridge.binary_polynomial_homogeneous (zero_free_region_and_frobenius_prime_inputs o)
theorem centralizer_dichotomy_reduction (o : Hypotheses) : PureShimura2.BinaryPolynomial2.CentralizerDichotomyReduction :=
  PureShimura2.BinaryPolynomial2.X.specializations_bound
theorem dense_specialization_properties (o : Hypotheses) : PureShimura2.BinaryPolynomial2.DenseSpecializationProperties :=
  PureShimura2.BinaryPolynomial2.W.faithful_representation_statement
theorem cartan_classification (o : Hypotheses) : PureShimura2.Lie.CartanClassification :=
  FinitenessBranchBridge.bridge_frame_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem minuscule_representation_exists (o : Hypotheses) : PureShimura2.Lie.DefiningMatrixHeightBound :=
  FinitenessBranchBridge.bridge_transfer_input (zero_free_region_and_frobenius_prime_inputs o)
theorem centralizer_rank_dichotomy (o : Hypotheses) : PureShimura2.BinaryPolynomial2.CentralizerRankDichotomy :=
  (centralizer_dichotomy_reduction o) (weyl_complete_reducibility o) (dense_specialization_properties o) (cartan_classification o) (minuscule_abelian_dichotomy o) (minuscule_representation_exists o)
theorem uniform_conjugation_bound (o : Hypotheses) : PureShimura2.BinaryPolynomial2.UniformConjugationBound :=
  (centralizer_vanishing_reduction o) (binary_polynomial_homogeneous o) (centralizer_rank_dichotomy o)
theorem poincare_series_convergence (o : Hypotheses) : PureShimura2.BinaryPolynomial2.poincareSeriesConvergence :=
  PureShimura2.BinaryPolynomial2.IsAdStable.sum2 (automorphisms_of_complex_tuples_and_conjugate_orbits o)
theorem normalizer_conjugation (o : Hypotheses) : PureShimura2.BinaryPolynomial2.NormalizerConjugation :=
  PureShimura2.HasPermutationExpansion.real_ceiling_bound (weyl_complete_reducibility o) (automorphisms_of_complex_tuples_and_conjugate_orbits o) (polynomial_perturbation_bounds o) (minimal_lie_domain_properties o)
theorem lattice_index_bound2 (o : Hypotheses) : Siegel2.LatticeIndexBound :=
  FinitenessBranchBridge.lattice_index_bound2 (zero_free_region_and_frobenius_prime_inputs o)
theorem siegel_polynomial_special_level_bound (o : Hypotheses) : Siegel2.torsionLevelFromThreeBounds :=
  FinitenessBranchBridge.main_theorem9 (zero_free_region_and_frobenius_prime_inputs o)
theorem mod_p_span_witness (o : Hypotheses) : PureShimura2.BinaryPolynomial2.ModPSpanWitness :=
  PureShimura2.HasPermutationExpansion.span_bounded_elements_eq_top (siegel_complex_structure_map_properties o) (symplectic_action_and_cocycle_properties o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (lattice_index_bound2 o) (siegel2_theta_base_existence o) (normalized_theta_galois_existence o) (siegel_polynomial_special_level_bound o) (symplectic_std_and_theta_char_on_rationals o) (theta_char_shift_scaling_and_dual_level o) (field_degree_bound_from_finite_galois_orbit o)
theorem scheme_binary_reduction (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.SourceHypotheses.UnipotentClosureVanishing S :=
  FinitenessBranchBridge.scheme_binary_reduction (zero_free_region_and_frobenius_prime_inputs o) S
theorem scheme_binary_valuation (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.LAdicLieSpanContains S :=
  FinitenessBranchBridge.scheme_binary_valuation (zero_free_region_and_frobenius_prime_inputs o) S
theorem weighted_matrix_pos_def_and_inv (o : Hypotheses) : Siegel2.WeightedSlTwoNormEstimate :=
  FinitenessBranchBridge.prelim_scaling_input (zero_free_region_and_frobenius_prime_inputs o)
theorem reduced_metric_complex_bounds (o : Hypotheses) : Siegel2.placesFour :=
  FinitenessBranchBridge.reduced_metric_complex_bounds (zero_free_region_and_frobenius_prime_inputs o)
theorem entry_bound_of_trace_and_adjoint_span (o : Hypotheses) : Siegel2.TraceBoundedConjugatesInSet :=
  FinitenessBranchBridge.prelim_reduction_input (zero_free_region_and_frobenius_prime_inputs o)
theorem scheme_model_descent_from_inputs (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.modelDescentFromInputs S :=
  PureShimura2.BinaryPolynomial2.everyAtom.exists_domain_genus_constant_le_A60 (automorphisms_of_complex_tuples_and_conjugate_orbits o) (siegel_complex_structure_map_properties o) (symplectic_action_and_cocycle_properties o) (exists_reduced_siegel_representative o) (weighted_matrix_pos_def_and_inv o) (weighted_matrix_mono_kronecker_blocks o) (reduced_metric_complex_bounds o) (entry_bound_of_trace_and_adjoint_span o) (siegel2_theta_base_existence o) (normalized_theta_galois_existence o) (galois_inverse_and_commutant_transport o) (symplectic_std_and_theta_char_on_rationals o) (theta_char_shift_scaling_and_dual_level o) (field_degree_bound_from_finite_galois_orbit o) (polynomial_perturbation_bounds o) (minimal_lie_domain_properties o) (valuation_matrix_bounds3 o) (congruence_compatible_of_galois_compatible o) S
theorem chain_propagation_bound (o : Hypotheses) : PureShimura2.BinaryPolynomial2.ChainPropagationBound :=
  PureShimura2.BinaryPolynomial2.traceForm_rational_comparison
theorem scheme_model_descent_over_bounded_field (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.ModelDescentOverBoundedField S :=
  (scheme_model_descent_from_inputs o S) (weyl_complete_reducibility o) (chain_propagation_bound o) (galois_transport_of_realizations o) (self_correspondence_preserves_minimal_lie o)
theorem scheme_prime_to_p_torsion_generation (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.PrimeToPTorsionGeneration S :=
  (scheme_torsion_generation_reduction o S) (weyl_complete_reducibility o) (trace_form_reductive_criterion_alg_closed o) (uniform_conjugation_bound o) (padic_logarithm_existence o) (coordinate_denominator_bound o) (poincare_series_convergence o) (normalizer_conjugation o) (mod_p_span_witness o) (galois_transport_of_realizations o) (siegel_model_exists o) (scheme_binary_reduction o S) (scheme_binary_valuation o S) (scheme_model_descent_over_bounded_field o S) (scheme_ladic_lie_algebra_properties o S)
theorem bounded_index_nonvanishing_subgroup (o : Hypotheses) : PureShimura2.EffectiveLieBound.BoundedIndexNonvanishingSubgroup :=
  FinitenessBranchBridge.bridge_reduction_input (zero_free_region_and_frobenius_prime_inputs o)
theorem spectrum_card_algebraic (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.SpectrumCardAlgebraic :=
  FinitenessBranchBridge.bridge_reduction_aux_input (zero_free_region_and_frobenius_prime_inputs o)
theorem neat_congruence_and_power_generation (o : Hypotheses) : PureShimura2.EffectiveLieBound.UnipotentCriterion :=
  FinitenessBranchBridge.bridge_reduction_premise (zero_free_region_and_frobenius_prime_inputs o)
theorem exists_bounded_frobenius_prime_in_coset (o : Hypotheses) : PureShimura2.EffectiveLieBound.EffectiveBoundStatement :=
  FinitenessBranchBridge.bridge_reduction_step_input (zero_free_region_and_frobenius_prime_inputs o)
theorem number_field_galois_index (o : Hypotheses) : PureShimura2.EffectiveLieBound.NumberFieldGaloisIndex :=
  FinitenessBranchBridge.bridge_reduction_setup (zero_free_region_and_frobenius_prime_inputs o)
theorem local_alignment_matrices (o : Hypotheses) : PureShimura2.EffectiveLieBound.LocalAlignmentMatrices :=
  FinitenessBranchBridge.bridge_reduction_estimate (zero_free_region_and_frobenius_prime_inputs o)
theorem logarithm_existence (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.LogarithmExistence :=
  FinitenessBranchBridge.bridge_reduction_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem central_idempotent_decomposition (o : Hypotheses) : PureShimura2.EffectiveLieBound.CentralIdempotentDecomposition :=
  FinitenessBranchBridge.bridge_reduction_derived (zero_free_region_and_frobenius_prime_inputs o)
theorem centralizer_separability_bound (o : Hypotheses) : PureShimura2.EffectiveLieBound.CentralizerSeparabilityBound :=
  FinitenessBranchBridge.bridge_reduction_refined (zero_free_region_and_frobenius_prime_inputs o)
theorem compatible_systems_exist (o : Hypotheses) : PureShimura2.EffectiveLieBound.CompatibleSystemsExist :=
  FinitenessBranchBridge.bridge_reduction_consequence (zero_free_region_and_frobenius_prime_inputs o)
theorem scheme_padic_comparison (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.Ext S :=
  FinitenessBranchBridge.scheme_padic_comparison (zero_free_region_and_frobenius_prime_inputs o) S
theorem siegel_and_galois_representation_inputs (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.UniformConstantBounds.SiegelAndGaloisRepresentationInputs S :=
  ⟨⟨(automorphisms_of_complex_tuples_and_conjugate_orbits o), ⟨(siegel_complex_structure_map_properties o), ⟨(symplectic_action_and_cocycle_properties o), ⟨(local_uniformization2 o), ⟨(polynomial_perturbation_bounds2 o), ⟨(energy_valuation_bounds2 o), ⟨(minimal_lie_domain_properties2 o), ⟨(block_lie_products o), ⟨(lie_domain_transport_by_iso o), ⟨(weighted_matrix_mono_kronecker_blocks o), ⟨(siegel2_theta_base_existence o), ⟨(normalized_theta_galois_existence o), ⟨(galois_inverse_and_commutant_transport o), ⟨(symplectic_std_and_theta_char_on_rationals o), ⟨(theta_char_shift_scaling_and_dual_level o), (field_degree_bound_from_finite_galois_orbit o)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨(polynomial_perturbation_bounds o), ⟨(minimal_lie_domain_properties o), ⟨(galois_transport_of_realizations o), ⟨(stabilizer_fixes_centralizer_mod_level o), ⟨(self_correspondence_preserves_minimal_lie o), ⟨(valuation_matrix_bounds3 o), ⟨(congruence_compatible_of_galois_compatible o), ⟨(scheme_ladic_lie_algebra_properties o S), (scheme_prime_to_p_torsion_generation o S)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨(bounded_index_nonvanishing_subgroup o), ⟨(spectrum_card_algebraic o), ⟨(neat_congruence_and_power_generation o), ⟨(fun _ => (exists_bounded_frobenius_prime_in_coset o)), ⟨(number_field_galois_index o), ⟨(local_alignment_matrices o), ⟨(logarithm_existence o), ⟨(central_idempotent_decomposition o), ⟨(centralizer_separability_bound o), ⟨(compatible_systems_exist o), (scheme_padic_comparison o S)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem bounded_valuation_duality_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LocalizedEtaleBounds.BoundedValuationDuality F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LocalizedEtaleBounds.localized_etale_lifts_of_growth (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem uniform_prime_for_subspace_points (o : Hypotheses) : PureShimuraBounds2.LatticeExpressionJoinBound.uniformPrimeForSubspacePoints :=
  PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra.exists_small_odd_prime
theorem bounded_spanning_set_comparison_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedSpanningSetComparison F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodDomainPowers.height_bound_of_growth_and_placement (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem bounded_special_point_and_admissible_data_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.M.BoundedSpecialPointAndAdmissibleData F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.zero_weight_witness_transfer (F := (hxPolar^[4] F)) (ground_iterated_scale g 4) ((bounded_spanning_set_comparison_at_iterated_scale o).at g l 4) ((bounded_abelian_lie_extension_at_iterated_scale o).at g l 4) ((bounded_tori_and_reduction_at_iterated_scale o).at g l 4)
theorem bounded_domain_plane_norm_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 0 fun F => PureShimuraBounds2.M.BoundedDomainPlaneNorm F S :=
  fun F g l => PureShimuraBounds2.M.norm_bound_of_explicit_inequalities (F := (hxPolar^[0] F)) (S := S) ((of_groundRelation n).at g l 0)
theorem correspondence_commutes_with_centralizer (o : Hypotheses) : PureShimura2.LinearGroup.CorrespondenceCommutesWithCentralizer :=
  FinitenessBranchBridge.bridge_level_step_input (zero_free_region_and_frobenius_prime_inputs o)
theorem reduction_specs_kummer_inertia_root_generation (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.KummerInertiaRootGeneration :=
  PureShimura2.isBoundedMeasurable2.pairModel_property
theorem etale_identity_chart_of_prime_to_p_index (o : Hypotheses) : PureShimura2.Lattice3.isBoundedMeasurable2.KummerInertiaRootGeneration :=
  PureShimura2.Lattice3.IsRelated2.pairModel_property (reduction_specs_kummer_inertia_root_generation o)
theorem kernel_eq_of_mod_p_alg_indep (o : Hypotheses) : PureShimura2.ModPFrobenius.PrimeToPTorsionGeneration :=
  PureShimura2.ModPFrobenius.residue_kernel_eq_ideal
theorem frobenius_good_point_statement (o : Hypotheses) : PureShimura2.ModPFrobenius.GoodPointStatement :=
  PureShimura2.ModPFrobenius.P.inj (kernel_eq_of_mod_p_alg_indep o)
theorem descent_adapted_valuation_of_chart (o : Hypotheses) : PureShimura2.Lattice3.exists_adapted_valuation_of_chart :=
  PureShimura2.Lattice3.P.framework_mem_of_intertwine (frobenius_good_point_statement o)
theorem descent_translate_compatible_reduction (o : Hypotheses) : PureShimura2.Lattice3.exists_translate_compatible_reduction :=
  PureShimura2.Lattice3.P.exists_good_translate_holds
theorem descent_frobenius_lifting_property (o : Hypotheses) : PureShimura2.Lattice3.FrobeniusLiftingProperty :=
  PureShimura2.Lattice3.P.period_matrices_of_integral_pairing (frobenius_good_point_statement o)
theorem descent_bounded_weight_eigenbasis (o : Hypotheses) : PureShimura2.Lattice3.BoundedWeightEigenbasis :=
  PureShimura2.Lattice3.TorusWeightDecomposition.progression2
theorem compact_projection_decomposition_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.M.AlgebraicIdempotentExists F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.IntegralityBoundReduction.algebraicIdempotentExists_of_groundRelation (F := (hxPolar^[0] F)) (compact_projection_laws o) (ground_iterated_scale g 0) ((linear_system_height_bound_at_iterated_scale o).at g l 0)
theorem reduction_specs_level_three_acts_freely (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.LevelThreeActsFreely :=
  PureShimuraBounds2.M.CoordPolynomial.factorization_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem reduction_specs_explicit_stabilizer_constants (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.explicitStabilizerConstants :=
  PureShimura2.isBoundedMeasurable2.linear_combination_not_torsion
theorem reduction_specs_transfer_under_translation (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.ReductionTransferUnderTranslation :=
  PureShimura2.isBoundedMeasurable2.scaled_translate_of_good_reduction
theorem equivariant_basis_change_of_coordinate_transport (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.LevelTransport :=
  PureShimura2.isBoundedMeasurable2.hkBound6
theorem reduction_specs_model_projection_properties (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.ModelProjectionProperties :=
  PureShimura2.isBoundedMeasurable2.model_projection_properties
theorem modular_form_statement (o : Hypotheses) : PureShimura2.FrobeniusNorm.ModularFormStatement :=
  PureShimuraBounds2.M.CoordPolynomial.base_frame_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem invariant_integrality_at_primes (o : Hypotheses) : PureShimura2.FrobeniusNorm.invariantIntegralityAtPrimes :=
  PureShimura2.FrobeniusNorm.B.invariant_integrality_holds
theorem reduction_specs_matches_subfamily (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.ReductionMatchesSubfamily :=
  PureShimura2.FrobeniusNorm.B.chart_assembly_holds (modular_form_statement o) (invariant_integrality_at_primes o)
theorem isogeny_transport_of_galois_compatible_data (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.boundedWeightRealization :=
  PureShimuraBounds2.M.CoordPolynomial.move_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem reduction_specs_special_points_uniform_residues (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.SpecialPointsUniformResidues :=
  PureShimuraBounds2.M.CoordPolynomial.ramified_chain_conclusion (zero_free_region_and_frobenius_prime_inputs o)
theorem frobenius_point_count_hypotheses (o : Hypotheses) : PureShimura2.FrobeniusNorm.G.PointCountHypotheses :=
  PureShimuraBounds2.M.CoordPolynomial.point_count_hypotheses (zero_free_region_and_frobenius_prime_inputs o)
theorem analytic_division_property (o : Hypotheses) : PureShimura2.FrobeniusNorm.analyticDivisionProperty :=
  PureShimura2.FrobeniusNorm.G.exists_complex_compatible_form
theorem frobenius_norm_resultant (o : Hypotheses) : PureShimura2.FrobeniusNorm.ComponentBoundsAssembly :=
  PureShimura2.FrobeniusNorm.G.component_bounds_assembly (hermitian_domain_parametrization_properties o) (period_domain_compatibility o) (chart_bound_scale o) (defining_matrix_height_bound3 o)
theorem bounded_noether_norm_and_generators_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.M.PrimeAvoidanceFiniteness F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.EqualityExpansion.height_noether_normalization (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem alg_rel_transitivity_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.M.AlgRelTransitivity F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.BoundedIntegralPresentations.bounded_dependence_transitive (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem det_power_form_quotient_rel_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.M.existsWeightZeroQuotient F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.AlgebraicRelationsAndJets.shiftDerivation (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) (vanishing_ideal_minimal_prime_and_generator_bounds o) ((alg_rel_transitivity_at_iterated_scale o).at g l 1)
theorem k_complex_fiber_witnesses (o : Hypotheses) : PureShimuraBounds2.K.complexFiberWitnesses :=
  PureShimuraBounds2.FieldClosureComparison.complex_fiber_witnesses
theorem coordinate_height_transfer_of_hypotheses (o : Hypotheses) : PureShimuraBounds2.K.coordinateHeightTransfer :=
  PureShimuraBounds2.K.EqualityExpansion.coordinate_height_transfer
theorem bounded_integral_props_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.M.BoundedIntegralProps F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.BoundedIntegralPresentations.partitionEntropy (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem bounded_common_denominator_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.M.BoundedCommonDenominator F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.PolynomialValueDescent.assemble_polynomial_value_bounds (complex_equivalence_extension_holds o) (k_complex_fiber_witnesses o) (coordinate_height_transfer_of_hypotheses o) (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((bounded_integral_props_at_iterated_scale o).at g l 1)
theorem scheme_level_joint_domain_models (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 2) fun F => PureShimuraBounds2.M.ExistsJointDomainModels F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (PureShimura2.FrobeniusNorm.G.theta_model_conclusions_of_estimates (F := (hxPolar^[2] F)) (frobenius_point_count_hypotheses o) (analytic_division_property o) (frobenius_norm_resultant o) (S := S) (ground_iterated_scale g 2) ((of_groundRelation n).at g l 2) ((bounded_noether_norm_and_generators_at_iterated_scale o).at g l 2) ((det_power_form_quotient_rel_at_iterated_scale o).at g l 2) ((bounded_common_denominator_at_iterated_scale o).at g l 2) ((alg_rel_transitivity_at_iterated_scale o).at g l 2)).1
theorem scheme_level_theta_coord_model (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 2) fun F => PureShimuraBounds2.M.ExistsThetaCoordModel F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (PureShimura2.FrobeniusNorm.G.theta_model_conclusions_of_estimates (F := (hxPolar^[2] F)) (frobenius_point_count_hypotheses o) (analytic_division_property o) (frobenius_norm_resultant o) (S := S) (ground_iterated_scale g 2) ((of_groundRelation n).at g l 2) ((bounded_noether_norm_and_generators_at_iterated_scale o).at g l 2) ((det_power_form_quotient_rel_at_iterated_scale o).at g l 2) ((bounded_common_denominator_at_iterated_scale o).at g l 2) ((alg_rel_transitivity_at_iterated_scale o).at g l 2)).2
theorem noether_projection_and_primitive_element_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.M.BoundedNoetherProjectionAndPrimitiveElement F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.EqualityExpansion.normalization_with_primitive_element (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem integral_evaluation_range_coefficient_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.M.IntegralEvaluationRangeCoefficientBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.BoundedIntegralPresentations.boundedDenominator_holds2 (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem bounded_integral_equation_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.M.BoundedIntegralEquation F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.EqualityExpansion.generic_eval_bound_transfer (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((integral_evaluation_range_coefficient_bound_at_iterated_scale o).at g l 1)
theorem integral_linear_solvability_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.M.IntegralLinearSolvability F :=
  fun F g l => PureShimuraBounds2.M.BoundedIntegralPresentations.exists_integral_lift2 (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem unramified_and_split_prime_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.CoordPolynomial.prime_valuation_bounds_of_growth (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem reduction_denominator_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 2) fun F => PureShimuraBounds2.M.ReductionDenominatorBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.GradedIntegrality.integrality_bound_of_normalization (F := (hxPolar^[2] F)) (ground_iterated_scale g 2) ((bounded_noether_norm_and_generators_at_iterated_scale o).at g l 2) ((noether_projection_and_primitive_element_at_iterated_scale o).at g l 2) ((bounded_integral_equation_at_iterated_scale o).at g l 2) ((integral_linear_solvability_at_iterated_scale o).at g l 2) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 2)
theorem good_reduction_outside_model_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.M.GoodReductionOutsideModelBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.isBoundedMeasurable2.uniform_full_reduction_of_ground (ℱ := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((reduction_denominator_bound_at_iterated_scale o).at g l 3)
theorem reduction_specs_vanishing_criterion (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.vanishingCriterion :=
  PureShimura2.isBoundedMeasurable2.star
theorem reduction_specs_level3_galois_action_lift (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.Level3GaloisActionLift :=
  PureShimura2.isBoundedMeasurable2.level3_galois_action_lift
theorem domain_model_transition_and_lift_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 2) fun F => PureShimuraBounds2.M.DomainModelTransitionAndLift F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.NormalizedModelCoordinates.hEqOn (F := (hxPolar^[2] F)) (S := S) (ground_iterated_scale g 2) ((of_groundRelation n).at g l 2) ((alg_rel_transitivity_at_iterated_scale o).at g l 2) ((bounded_noether_norm_and_generators_at_iterated_scale o).at g l 2) ((bounded_integral_props_at_iterated_scale o).at g l 2) ((det_power_form_quotient_rel_at_iterated_scale o).at g l 2)
theorem uniform_residues_for_coprime_levels_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 5) fun F => PureShimuraBounds2.M.UniformResiduesForCoprimeLevels F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.isBoundedMeasurable2.uniform_good_reduction_residues (ℱ := (hxPolar^[5] F)) (S := S) (ground_iterated_scale g 5) (automorphisms_of_complex_tuples_and_conjugate_orbits o) (reduction_specs_explicit_stabilizer_constants o) (reduction_specs_kummer_inertia_root_generation o) (reduction_specs_vanishing_criterion o) (reduction_specs_model_projection_properties o) (reduction_specs_level3_galois_action_lift o) (reduction_specs_special_points_uniform_residues o) ((scheme_level_theta_coord_model o S n).at g l 5) ((good_reduction_outside_model_bound_at_iterated_scale o).at g l 5) ((bounded_special_point_and_admissible_data_at_iterated_scale o).at g l 5) ((domain_model_transition_and_lift_at_iterated_scale o S n).at g l 5)
theorem reduction_specs_bounded_polynomial_for_integrality (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.BoundedPolynomialForIntegrality :=
  PureShimuraBounds2.M.CoordPolynomial.bounded_integrality_polynomial (zero_free_region_and_frobenius_prime_inputs o)
theorem scheme_level_power_growth_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 10) fun F => PureShimuraBounds2.ValuationMatrixBounds.PowerGrowthBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3.dependsOn (F := (hxPolar^[10] F)) (S := S) (ground_iterated_scale g 10) ((scheme_level_dimension_ultraproduct o S n).at g l 10) ((scheme_level_unit_combination o S n).at g l 10) ((cusp_data_estimates_at_iterated_scale o).at g l 10)
theorem core_z_finite_representatives_of_reduction (o : Hypotheses) : PureShimuraBounds2.Z.finiteRepresentativesOfReduction :=
  PureShimuraBounds2.Z.GenericValueBounds.subalgebra_eq_top_of_generators
theorem core_z_congruence_reduction_criterion (o : Hypotheses) : PureShimuraBounds2.Z.congruenceReductionCriterion :=
  PureShimuraBounds2.Z.GenericValueBounds.bounded_congruence_reduction
theorem bounded_congruence_reduction_at_period_points_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.Z.boundedCongruenceReductionAtPeriodPoints F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (core_z_congruence_reduction_criterion o) (hxPolar^[3] F) (ground_iterated_scale g 3) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 3) ((siegel_set_cover_bounds_at_iterated_scale o).at g l 3)
theorem bounded_congruence_reps_at_period_points_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.Z.ThetaTorsionAndClosedSubgroupBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (core_z_finite_representatives_of_reduction o) (hxPolar^[4] F) (ground_iterated_scale g 4) ((bounded_congruence_reduction_at_period_points_at_iterated_scale o).at g l 4)
theorem model_transition_and_integrality_away_from_finitely_many_primes (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.ModelTransitionBounds :=
  PureShimura2.isBoundedMeasurable2.exists_bounded_algebraic_lift
theorem model_transition_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.M.ModelTransitionBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.ValuationComparisonTransfer.exists_bounded_algebraic_lift (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) (model_transition_and_integrality_away_from_finitely_many_primes o) ((alg_rel_transitivity_at_iterated_scale o).at g l 1) ((integral_linear_solvability_at_iterated_scale o).at g l 1) ((bounded_noether_norm_and_generators_at_iterated_scale o).at g l 1) ((bounded_integral_props_at_iterated_scale o).at g l 1) ((integral_evaluation_range_coefficient_bound_at_iterated_scale o).at g l 1)
theorem effective_valuation_dominance_threshold_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.M.BoundedPolynomialForIntegrality F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.ValuationComparisonTransfer.pow_bound_le_counting_bound (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((integral_evaluation_range_coefficient_bound_at_iterated_scale o).at g l 1)
theorem similitude_valuation_squaring_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 11) fun F => PureShimuraBounds2.M.SimilitudeValuationSquaring F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.isBoundedMeasurable2.similitude_squaring_of_inputs (Fs := (hxPolar^[11] F)) (depth4 := S) (ground_iterated_scale g 11) (reduction_specs_bounded_polynomial_for_integrality o) (reduction_specs_model_projection_properties o) ((scheme_level_theta_coord_model o S n).at g l 11) ((scheme_level_power_growth_bound o S n).at g l 11) ((bounded_congruence_reps_at_period_points_at_iterated_scale o).at g l 11) ((domain_model_transition_and_lift_at_iterated_scale o S n).at g l 11) ((model_transition_bounds_at_iterated_scale o).at g l 11) ((effective_valuation_dominance_threshold_at_iterated_scale o).at g l 11)
theorem scheme_level_witness_to_good_reduction (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 12) fun F => PureShimuraBounds2.M.LevelWitnessToGoodReduction F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.isBoundedMeasurable2.uniform_level_witness (ℱ := (hxPolar^[12] F)) (S := S) (ground_iterated_scale g 12) (automorphisms_of_complex_tuples_and_conjugate_orbits o) (isogeny_transport_of_galois_compatible_data o) ((similitude_valuation_squaring_at_iterated_scale o S n).at g l 12)
theorem scheme_level_good_reduction_and_hecke_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 13) fun F => PureShimuraBounds2.M.GoodReductionAndHeckeBounds F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.isBoundedMeasurable2.uniform_good_reduction_hecke_bounds (ℱ := (hxPolar^[13] F)) (S := S) (ground_iterated_scale g 13) (automorphisms_of_complex_tuples_and_conjugate_orbits o) (special_point_countability_and_density o) (reduction_specs_level_three_acts_freely o) (reduction_specs_explicit_stabilizer_constants o) (reduction_specs_kummer_inertia_root_generation o) (reduction_specs_transfer_under_translation o) (equivariant_basis_change_of_coordinate_transport o) (reduction_specs_model_projection_properties o) (reduction_specs_matches_subfamily o) (isogeny_transport_of_galois_compatible_data o) (reduction_specs_special_points_uniform_residues o) ((scheme_level_joint_domain_models o S n).at g l 13) ((scheme_level_theta_coord_model o S n).at g l 13) ((good_reduction_outside_model_bound_at_iterated_scale o).at g l 13) ((uniform_residues_for_coprime_levels_at_iterated_scale o S n).at g l 13) ((scheme_level_witness_to_good_reduction o S n).at g l 13)
theorem frame_model_chart_reduction_bridge (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 4) fun F => PureShimuraBounds2.M.ModelChartReductionBridge F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.FrobeniusNorm.B.scheme_bound_of_theta_model_estimates (F := (hxPolar^[4] F)) (ground_iterated_scale g 4) (level_membership_and_equivariance_of_automorphisms o) (modular_form_statement o) (invariant_integrality_at_primes o) (reduction_specs_model_projection_properties o) (reduction_specs_explicit_stabilizer_constants o) (reduction_specs_kummer_inertia_root_generation o) (S := S) ((of_groundRelation n).at g l 4) ((scheme_level_joint_domain_models o S n).at g l 4) ((domain_model_transition_and_lift_at_iterated_scale o S n).at g l 4) ((good_reduction_outside_model_bound_at_iterated_scale o).at g l 4) ((model_transition_bounds_at_iterated_scale o).at g l 4) ((bounded_noether_norm_and_generators_at_iterated_scale o).at g l 4) ((bounded_common_denominator_at_iterated_scale o).at g l 4)
theorem frame_theta_ratio_bounded (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 0) fun F => PureShimuraBounds2.M.ThetaRatioBounded F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.NormalizedModelCoordinates.theta_ratio_bounds (F := (hxPolar^[0] F)) (S := S) (ground_iterated_scale g 0) ((of_groundRelation n).at g l 0)
theorem special_point_galois_triviality_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 1 fun F => PureShimuraBounds2.M.SpecialPointGaloisTriviality F S :=
  fun F g l => PureShimuraBounds2.M.galois_theta_compat (F := (hxPolar^[1] F)) (S := S) (algebraic_integer_galois2 o) ((frame_theta_ratio_bounded o S n).at g l 1) ((bounded_domain_plane_norm_at_iterated_scale o S n).at g l 1)
theorem descent_orbit_finite (o : Hypotheses) : PureShimura2.Lattice3.BaseCaseAndSquaring :=
  PureShimuraBounds2.M.CoordPolynomial.base_case_and_squaring (zero_free_region_and_frobenius_prime_inputs o)
theorem frame_bounded_subspace_count (o : Hypotheses) : AtIteratedScale 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedSubspaceCount F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.AdjointSeparation.stable_subspace_bounds_of_root_bounds (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((eigenvector_height_bound_at_iterated_scale o).at g l 2) ((rational_subspace_height_bounds_at_iterated_scale o).at g l 2)
theorem frame_bounded_weight_eigenbasis (o : Hypotheses) : AtIteratedScale 6 3 fun F => PureShimuraBounds2.M.BoundedWeightEigenbasis F :=
  fun F g l => PureShimuraBounds2.M.poly_indep_of_linear_indep (F := (hxPolar^[3] F)) ((bounded_spanning_set_comparison_at_iterated_scale o).at g l 3) ((frame_bounded_subspace_count o).at g l 3)
theorem frame_congruence_subgroup_level_data (o : Hypotheses) (S : PureShimura2.Scheme2) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.M.CongruenceSubgroupLevelData F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.GoodParams.congruence_level_data_quantitative (ℱ := (hxPolar^[3] F)) (S := S) (ground_iterated_scale g 3) (descent_orbit_finite o) ((frame_bounded_weight_eigenbasis o).at g l 3)
theorem mod_p_good_reduction_bound2 (o : Hypotheses) : PureShimura2.ModPFrobenius.GoodReductionBound2 :=
  PureShimura2.isBoundedMeasurable2.intervalGrading
theorem frame_galois_action_level_congruence (o : Hypotheses) (S : PureShimura2.Scheme2) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.M.GaloisActionLevelCongruence F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.GoodParams.galois_level_congruence_quantitative (ℱ := (hxPolar^[4] F)) (S := S) (ground_iterated_scale g 4) (algebraic_idempotent_exists o) (correspondence_commutes_with_centralizer o) (mod_p_good_reduction_bound2 o) ((compact_projection_decomposition_at_iterated_scale o).at g l 4) ((frame_congruence_subgroup_level_data o S).at g l 4)
theorem frame_exists_bounded_subdomain_data (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.ExistsBoundedSubdomainData F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra.bounded_subspace_datum (F := (hxPolar^[3] F)) (G := (hxPolar (hxPolar^[3] F))) ⟨ground_iterated_scale g 3, fun _ => le_rfl⟩ (polynomial_perturbation_bounds o) (minimal_lie_domain_properties o) (bounded_symplectic_diagonalization3 o) ((linear_system_height_bound_at_iterated_scale o).at g l 3) ((rational_subspace_height_bounds_at_iterated_scale o).at g l 3) ((frame_bounded_subspace_count o).at g l 3) ((bounded_subdatum_basis_at_iterated_scale o).at g l 3)
theorem frame_m_exists_bounded_subdomain_data (o : Hypotheses) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.M.ExistsBoundedSubdomainData F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.base_change_witness_transfer (F := (hxPolar^[4] F)) (ground_iterated_scale g 4) ((bounded_spanning_set_comparison_at_iterated_scale o).at g l 4) ((frame_exists_bounded_subdomain_data o).at g l 4)
theorem frame_prime_to_p_torsion_generation (o : Hypotheses) : AtIteratedScale 6 (1 + 5) fun F => PureShimuraBounds2.M.PrimeToPTorsionGeneration F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.GeneralPos.primeToPTorsion_of_core_inputs (Φ := (hxPolar^[5] F)) (ground_iterated_scale g 5) (bounded_symplectic_diagonalization3 o) ((compact_projection_decomposition_at_iterated_scale o).at g l 5) ((frame_m_exists_bounded_subdomain_data o).at g l 5)
theorem holomorphic_coord_height_comparison (o : Hypotheses) : PureShimura2.ModPFrobenius.HolomorphicCoordinateHeightComparison :=
  PureShimura2.ModPFrobenius.P.composeLeft (frobenius_good_point_statement o)
theorem descent_matrix_group (o : Hypotheses) : PureShimura2.Lattice3.frobenius_lift_of_scaled_point :=
  PureShimura2.Lattice3.PowerSeriesExpansions.main_of_good_point_and_comparison (frobenius_good_point_statement o) (holomorphic_coord_height_comparison o)
theorem etale_criterion_statement (o : Hypotheses) : PureShimura2.MatrixGroup.EtaleCriterionStatement :=
  PureShimuraBounds2.M.CoordPolynomial.base_frame_valuation (zero_free_region_and_frobenius_prime_inputs o)
theorem has_family_size_with_advice (o : Hypotheses) : PureShimura2.Lattice3.hasFamilySizeWithAdvice :=
  PureShimura2.Lattice3.P.hZero5 (etale_criterion_statement o) (frobenius_good_point_statement o)
theorem frame_chart_existence (o : Hypotheses) : PureShimura2.MatrixGroup.FrameChartExistence :=
  PureShimura2.MatrixGroup.IntegralSpecialization2.frame_chart_exists (mod_p_good_reduction_bound2 o)
theorem descent_stabilizer_finite (o : Hypotheses) : PureShimura2.Lattice3.factorial_power_intertwined_mod_subgroup :=
  PureShimura2.Lattice3.P.twisted_minor_bound_holds (frame_chart_existence o) (frobenius_good_point_statement o)
theorem diagonal_torsion_multiplicative (o : Hypotheses) : PureShimura2.Lattice3.DiagonalTorsionMultiplicative :=
  PureShimuraBounds2.M.CoordPolynomial.progression_base_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem centralizer_similitude_congr (o : Hypotheses) : PureShimura2.Lattice3.CentralizerSimilitudeCongr :=
  PureShimuraBounds2.M.CoordPolynomial.filtration_chart_consequence (zero_free_region_and_frobenius_prime_inputs o)
theorem frame_torus_elements_bounded (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.TorusElementsBounded F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodDomainPowers.torus_elements_bounded (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem exists_bounded_base_rep_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.ExistsBoundedBaseRep F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.AdjointSeparation.exists_fourth_root_of_vanishing (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((eigenvector_height_bound_at_iterated_scale o).at g l 2) ((frame_torus_elements_bounded o).at g l 2)
theorem exists_bounded_base_rep_admissible_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 3 fun F => PureShimuraBounds2.M.ExistsBoundedBaseRep F :=
  fun F g l => PureShimuraBounds2.M.bounded_representation_of_integral (F := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((bounded_spanning_set_comparison_at_iterated_scale o).at g l 3) ((exists_bounded_base_rep_at_iterated_scale o).at g l 3)
theorem mod_p_total_v_gram (o : Hypotheses) : PureShimura2.ModPFrobenius.totalVGram :=
  PureShimura2.isBoundedMeasurable2.binaryEncode
theorem chart_jacobian_det_change_formula (o : Hypotheses) : PureShimura2.ModPFrobenius.existsUnitJacobianMinor :=
  PureShimura2.ModPFrobenius.polynomial_relations_of_derivations
theorem mod_p_uniform_general_type_bound (o : Hypotheses) : PureShimura2.ModPFrobenius.uniformGeneralTypeBound :=
  PureShimura2.ModPFrobenius.uniform_general_type_bound3
theorem frobenius_commutes_with_reduction (o : Hypotheses) : PureShimura2.ModPFrobenius.p_basis_of_dual_derivations :=
  PureShimura2.ModPFrobenius.pBasis_criterion
theorem mod_p_galois_equiv_theta_ratios (o : Hypotheses) : PureShimura2.ModPFrobenius.GaloisEquivThetaRatios :=
  PureShimura2.ModPFrobenius.assemble_height_witness_bound
theorem mod_p_frobenius_action_on_ratios (o : Hypotheses) : PureShimura2.ModPFrobenius.RetractionForLocalCharts :=
  (((((((((PureShimura2.ModPFrobenius.P.expTower (mod_p_good_reduction_bound2 o) (mod_p_total_v_gram o) (kernel_eq_of_mod_p_alg_indep o) (chart_jacobian_det_change_formula o) (mod_p_uniform_general_type_bound o) (frobenius_commutes_with_reduction o) (mod_p_galois_equiv_theta_ratios o)).2).2).2).2).2).2).2).2).2
theorem frobenius_fixed_points (o : Hypotheses) : PureShimura2.ModPFrobenius.correspondence_integrality_and_places :=
  PureShimura2.ModPFrobenius.P.generatorInAdjoin (mod_p_good_reduction_bound2 o) (mod_p_total_v_gram o) (kernel_eq_of_mod_p_alg_indep o) (chart_jacobian_det_change_formula o) (mod_p_uniform_general_type_bound o)
theorem mod_p_valuation_transfer (o : Hypotheses) : PureShimura2.ModPFrobenius.valuationTransfer :=
  PureShimura2.ModPFrobenius.IsBetweenAt.isBetweenAt_of_affine (frobenius_fixed_points o) (mod_p_uniform_general_type_bound o)
theorem mod_p_valuation_lower_bound2 (o : Hypotheses) : PureShimura2.ModPFrobenius.ValuationLowerBound2 :=
  (((((PureShimura2.ModPFrobenius.P.expTower (mod_p_good_reduction_bound2 o) (mod_p_total_v_gram o) (kernel_eq_of_mod_p_alg_indep o) (chart_jacobian_det_change_formula o) (mod_p_uniform_general_type_bound o) (frobenius_commutes_with_reduction o) (mod_p_galois_equiv_theta_ratios o)).2).2).2).2).1
theorem mod_p_congruence_data_and_coset_transitivity (o : Hypotheses) : PureShimura2.ModPFrobenius.ProjectedTransportBound :=
  PureShimura2.ModPFrobenius.IsRelated2.exists_supported_translate_relation (mod_p_good_reduction_bound2 o) (mod_p_valuation_transfer o) (mod_p_valuation_lower_bound2 o)
theorem frobenius_height_bound (o : Hypotheses) : PureShimura2.ModPFrobenius.torus_fixed_point_tangent_eigenvalues :=
  PureShimura2.ModPFrobenius.CayleyParametrization.eval_exp_smul_eq_zero (period_chart_openness_and_exponential_automorphisms o) (period_coordinate_topology o) (holomorphic_function_axioms o)
theorem frame_vanishing_set_reduction_bound (o : Hypotheses) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.M.VanishingSetReductionBound F :=
  fun F g l => PureShimuraBounds2.M.CoordPolynomial.homogeneous_valuation_bound_of_growth (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem orbit_density_on_subvarieties (o : Hypotheses) : PureShimura2.H.OrbitDensityOnSubvarieties :=
  FinitenessBranchBridge.height_bridge_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem holomorphic_orbit_identity (o : Hypotheses) : PureShimuraBounds2.M.HolomorphicOrbitIdentity :=
  PureShimuraBounds2.M.TorusAnalyticVanishing.analytic_consequence_of_theta_data (theta_base_existence o) (orbit_density_on_subvarieties o) (period_coordinate_topology o) (holomorphic_function_axioms o) (chart_bound_scale o)
theorem orbit_vanishing_from_short_words (o : Hypotheses) : PureShimuraBounds2.J.MonotoneInScale fun F => PureShimuraBounds2.M.OrbitVanishingBound F :=
  PureShimuraBounds2.M.OrbitVanishingBound.mono
theorem frame_orbit_vanishing_bound (o : Hypotheses) : AtIteratedScale 7 1 fun F => PureShimuraBounds2.M.OrbitVanishingBound F :=
  .of_composed_self_iterate (m := 6) (i := 1) (orbit_vanishing_from_short_words o) 1 1 (fun G => (hxPolar (PureShimuraBounds2.integerLogHeight (hxPolar G)))) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.OrbitVanishing.chain_of_normal (vanishing_ideal_minimal_prime_and_generator_bounds o) (complex_equivalence_extension_holds o) (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((integral_evaluation_range_coefficient_bound_at_iterated_scale o).at g l 1)
theorem frame_conditional_rational_torsion_bound (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.M.ConditionalRationalTorsionBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.AuxiliaryGaloisFields.tor (F := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((frame_bounded_weight_eigenbasis o).at g l 3)
theorem frobenius_degree_bound (o : Hypotheses) : PureShimura2.ModPFrobenius.isotropic_rank_one_pair_orthogonal_mod_sq :=
  PureShimura2.ModPFrobenius.cross_isotropic_mod_sq
theorem frobenius_valuation_bound (o : Hypotheses) : PureShimura2.ModPFrobenius.isotropic_lines_card_le_succ :=
  PureShimura2.ModPFrobenius.isotropic_vectors_dim_three
theorem adjoint_basis_congruence_span (o : Hypotheses) : PureShimura2.ModPFrobenius.AdjointBasisCongruenceSpan :=
  PureShimuraBounds2.M.CoordPolynomial.prime_filtration_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem frame_adjoint_basis_congruence_span (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.M.AdjointBasisCongruenceSpan F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.CoordPolynomial.adjoint_span_of_iterated_bound (hxPolar^[3] F) (ground_iterated_scale g 3) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 3) (adjoint_basis_congruence_span o)
theorem frame_rep_subgroup_conj_and_index (o : Hypotheses) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.M.RepSubgroupConjAndIndex F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.natSmulCancels.growthBound_of_core_statements (F := (hxPolar^[4] F)) (ground_iterated_scale g 4) (integral_scaling_height_bound2 o) (frobenius_degree_bound o) (frobenius_valuation_bound o) ((frame_adjoint_basis_congruence_span o).at g l 4)
theorem frame_prime_similitude_height_bound (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.M.PrimeSimilitudeHeightBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.OrbitVanishing.prime_parameter_entry_bound (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_centralizer_orbit_vanishing (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 5) fun F => PureShimuraBounds2.M.CentralizerOrbitVanishing F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.OrbitVanishing.combine_coordinate_and_torsion_bounds (integral_scaling_height_bound2 o) (descent_bounded_weight_eigenbasis o) (holomorphic_orbit_identity o) (F := (hxPolar^[5] F)) (S := S) (ground_iterated_scale g 5) ((frame_orbit_vanishing_bound o).at g l 5) ((domain_model_transition_and_lift_at_iterated_scale o S n).at g l 5) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 5) ((frame_conditional_rational_torsion_bound o).at g l 5) ((frame_rep_subgroup_conj_and_index o).at g l 5) ((frame_prime_similitude_height_bound o).at g l 5) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 5)
theorem basepoint_frobenius_lift_on_ratios_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 6) fun F => PureShimuraBounds2.M.BasepointFrobeniusLiftOnRatios F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.ModPFrobenius.P.final_bound_of_components (Fs := (hxPolar^[6] F)) (depth4 := S) (ground_iterated_scale g 6) (mod_p_frobenius_action_on_ratios o) (mod_p_congruence_data_and_coset_transitivity o) (frobenius_height_bound o) ((reduction_denominator_bound_at_iterated_scale o).at g l 6) ((frame_vanishing_set_reduction_bound o).at g l 6) ((frame_centralizer_orbit_vanishing o S n).at g l 6) ((domain_model_transition_and_lift_at_iterated_scale o S n).at g l 6) ((model_transition_bounds_at_iterated_scale o).at g l 6) ((frame_rep_subgroup_conj_and_index o).at g l 6)
theorem frame_centralizer_similitude_congr (o : Hypotheses) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.M.CentralizerSimilitudeCongr F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.X.centralizer_similitude_congr_quantitative (F := (hxPolar^[4] F)) (ground_iterated_scale g 4) (algebraic_idempotent_exists o) ((frame_adjoint_basis_congruence_span o).at g l 4)
theorem basepoint_frob_inertia_spec_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 7) fun F => PureShimuraBounds2.M.BasepointFrobInertiaSpec F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.Q.basepoint_frob_inertia_effective (ℱ := (hxPolar^[7] F)) (S := S) (ground_iterated_scale g 7) (algebraic_idempotent_exists o) (compact_projection_laws o) (correspondence_commutes_with_centralizer o) (etale_identity_chart_of_prime_to_p_index o) (frobenius_good_point_statement o) (descent_matrix_group o) (has_family_size_with_advice o) (descent_stabilizer_finite o) (diagonal_torsion_multiplicative o) (centralizer_similitude_congr o) ((compact_projection_decomposition_at_iterated_scale o).at g l 7) ((scheme_level_theta_coord_model o S n).at g l 7) ((exists_bounded_base_rep_admissible_at_iterated_scale o).at g l 7) ((basepoint_frobenius_lift_on_ratios_at_iterated_scale o S n).at g l 7) ((frame_conditional_rational_torsion_bound o).at g l 7) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 7) ((frame_congruence_subgroup_level_data o S).at g l 7) ((frame_galois_action_level_congruence o S).at g l 7) ((frame_centralizer_similitude_congr o).at g l 7)
theorem descent_reduction_specs_variant (o : Hypotheses) : PureShimura2.Lattice3.isBoundedMeasurable2.LevelTransport :=
  PureShimura2.Lattice3.IsRelated2.hkBound6 (equivariant_basis_change_of_coordinate_transport o)
theorem descent_period_lattice (o : Hypotheses) : PureShimura2.Lattice3.integral_expansion_and_rigid_ring_maps :=
  PureShimura2.Lattice3.P.etale_integrality_holds (frobenius_good_point_statement o)
theorem uniform_constants_implication (o : Hypotheses) : PureShimura2.ModPFrobenius.UniformConstantsImplication :=
  PureShimura2.ModPFrobenius.P.parameterCoord
theorem simultaneous_diagonalization (o : Hypotheses) : PureShimura2.Lattice3.SimultaneousDiagonalization :=
  PureShimura2.Lattice3.PowerSeriesExpansions.norm_charpoly_root_le (uniform_constants_implication o) (mod_p_good_reduction_bound2 o)
theorem descent_period_rationality (o : Hypotheses) : PureShimura2.Lattice3.div_prime_integral_of_galois_fixed :=
  PureShimura2.Lattice3.N.exists_homogeneous_criterion
theorem descent_period_density (o : Hypotheses) : PureShimura2.Lattice3.expansion_coeff_algebraic_and_equivariant :=
  PureShimura2.Lattice3.P.jet_algebraic_and_equivariant_holds
theorem power_series_hom_subst_factorization (o : Hypotheses) : PureShimura2.ModPFrobenius.DensePeriodSubspaceIsTop :=
  PureShimura2.ModPFrobenius.P.sub2
theorem linear_leaf_map_into_target (o : Hypotheses) : PureShimura2.Lattice3.LinearLeafMapIntoTarget :=
  PureShimura2.Lattice3.P.reduction_holds
theorem descent_closing_upper (o : Hypotheses) : PureShimura2.Lattice3.integral_closure_graded_description :=
  PureShimura2.Lattice3.P.integral_subring_characterization_holds
theorem descent_closing_degree (o : Hypotheses) : PureShimura2.Lattice3.exists_canonical_frobenius_evaluation :=
  PureShimura2.Lattice3.N.main_assembly4
theorem descent_closing_height (o : Hypotheses) : PureShimura2.Lattice3.exists_lifted_point_with_pi_expansion :=
  PureShimura2.Lattice3.PowerSeriesExpansions.goodReduction_of_hypotheses (uniform_constants_implication o) (mod_p_good_reduction_bound2 o) (mod_p_total_v_gram o) (power_series_hom_subst_factorization o) (linear_leaf_map_into_target o) (descent_period_density o) (descent_closing_upper o) (descent_closing_degree o)
theorem symplectic_valuation_criterion (o : Hypotheses) : PureShimura2.Lattice3.SymplecticValuationCriterion :=
  PureShimura2.Lattice3.PowerSeriesExpansions.statement_of_lifted_pi_expansion (mod_p_good_reduction_bound2 o) (descent_period_density o) (descent_closing_height o)
theorem galois_action_intertwines_generators (o : Hypotheses) : PureShimura2.Lattice3.FrobLiftConjugatesGenerators :=
  PureShimuraBounds2.M.CoordPolynomial.move_side_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem torus_similitude_padic_approx_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.M.TorusSimilitudePadicApprox F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.natSmulCancels.torus_similitude_padic_approx_quant (F := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((exists_bounded_base_rep_admissible_at_iterated_scale o).at g l 3) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 3)
theorem basepoint_galois_matrix_congruence_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 8) fun F => PureShimuraBounds2.M.BasepointGaloisMatrixCongruence F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.polynomialGrowthLiftSubring.basepoint_split_reduction_effective (ℱ := (hxPolar^[8] F)) (S := S) (ground_iterated_scale g 8) (galois_correspondence_inv_and_level_equivariance o) (galois_transport_of_homomorphisms o) (stabilizer_fixes_centralizer_mod_level o) (descent_reduction_specs_variant o) (mod_p_good_reduction_bound2 o) (frobenius_good_point_statement o) (frobenius_height_bound o) (descent_period_lattice o) (descent_matrix_group o) (has_family_size_with_advice o) (simultaneous_diagonalization o) (descent_period_rationality o) (symplectic_valuation_criterion o) (galois_action_intertwines_generators o) (descent_bounded_weight_eigenbasis o) (diagonal_torsion_multiplicative o) ((scheme_level_theta_coord_model o S n).at g l 8) ((exists_bounded_base_rep_admissible_at_iterated_scale o).at g l 8) ((basepoint_frobenius_lift_on_ratios_at_iterated_scale o S n).at g l 8) ((frame_conditional_rational_torsion_bound o).at g l 8) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 8) ((special_point_galois_triviality_at_iterated_scale o S n).at g l 8) ((frame_congruence_subgroup_level_data o S).at g l 8) ((torus_similitude_padic_approx_at_iterated_scale o).at g l 8) ((basepoint_frob_inertia_spec_at_iterated_scale o S n).at g l 8)
theorem frobenius_inertia_and_galois_congruence_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 9) fun F => PureShimuraBounds2.M.FrobeniusInertiaAndGaloisCongruence F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.GeneralPos.core_conclusion_of_inputs (Φ := (hxPolar^[9] F)) (S := S) (ground_iterated_scale g 9) (paired_correspondences_of_theta_families o) (polynomial_perturbation_bounds o) (minimal_lie_domain_galois_transport o) (descent_bounded_weight_eigenbasis o) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 9) ((special_point_galois_triviality_at_iterated_scale o S n).at g l 9) ((compact_projection_decomposition_at_iterated_scale o).at g l 9) ((frame_prime_to_p_torsion_generation o).at g l 9) ((frame_m_exists_bounded_subdomain_data o).at g l 9) ((basepoint_frob_inertia_spec_at_iterated_scale o S n).at g l 9) ((basepoint_galois_matrix_congruence_at_iterated_scale o S n).at g l 9)
theorem coprime_similitude_zpowers_spec_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 5) fun F => PureShimuraBounds2.M.CoprimeSimilitudeZpowersSpec F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.GoodParams.coprime_similitude_spec_quantitative (ℱ := (hxPolar^[5] F)) (S := S) (ground_iterated_scale g 5) (etale_identity_chart_of_prime_to_p_index o) (descent_reduction_specs_variant o) (descent_period_lattice o) ((frame_model_chart_reduction_bridge o S n).at g l 5) ((frame_congruence_subgroup_level_data o S).at g l 5)
theorem power_series_integral_of_bounded_denominator_powers (o : Hypotheses) : PureShimura2.Lattice3.integral_of_bounded_denominator_powers :=
  PureShimura2.Lattice3.P.integral_of_bounded_multiples
theorem theta_height_parallelogram_bounds6 (o : Hypotheses) : PureShimura2.hwLe.hNPos4 :=
  PureShimura2.hwLe.quintic_arith_bound (mod_p_total_v_gram o) (kernel_eq_of_mod_p_alg_indep o) (frobenius_good_point_statement o) (mod_p_galois_equiv_theta_ratios o) (power_series_integral_of_bounded_denominator_powers o) (descent_period_density o)
theorem local_finiteness_and_translate_lifting (o : Hypotheses) : PureShimura2.F.LocalFinitenessAndTranslateLifting :=
  FinitenessBranchBridge.local_finiteness_and_translate_lifting (zero_free_region_and_frobenius_prime_inputs o)
theorem subvariety_irreducible_core (o : Hypotheses) : PureShimura2.H.SubvarietyAssembly.SubvarietyIrreducibleCore :=
  FinitenessBranchBridge.height_family_property (zero_free_region_and_frobenius_prime_inputs o)
theorem valuation_integral_matrix_lifting (o : Hypotheses) : PureShimuraBounds2.K.valuationIntegralMatrixLifting :=
  PureShimuraBounds2.K.everyAtom.flat
theorem unit_det_covering_matrices_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.M.UnitDetCoveringMatrices F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.CongruenceOrbitProjectors.leadingCoefficientSpace (F := (hxPolar^[3] F)) (theta_base_existence o) (energy_valuation_bounds o) (theta_algebraicity_from_torsion o) (local_finiteness_and_translate_lifting o) (subvariety_irreducible_core o) (valuation_integral_matrix_lifting o) (ground_iterated_scale g 3) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 3)
theorem hecke_coset_count_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.M.HeckeCosetCountBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.natSmulCancels.hecke_coset_count_bound_quant (F := (hxPolar^[4] F)) (period_chart_openness_and_exponential_automorphisms o) (diagonal_torsion_multiplicative o) (ground_iterated_scale g 4) ((frame_conditional_rational_torsion_bound o).at g l 4) ((frame_bounded_weight_eigenbasis o).at g l 4) ((unit_det_covering_matrices_at_iterated_scale o).at g l 4) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 4)
theorem frame_model_hecke_coset_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : AtIteratedScale 6 5 fun F => PureShimuraBounds2.M.ModelHeckeCosetBound F S :=
  fun F g l => PureShimura2.hwLe.model_hecke_bound_of_count_bound (ℱ := (hxPolar^[5] F)) S ((hecke_coset_count_bound_at_iterated_scale o).at g l 5)
theorem exists_complex_frob_lift (o : Hypotheses) : PureShimura2.SquareMatrix3.ExistsComplexFrobLift :=
  PureShimuraBounds2.M.CoordPolynomial.uniform_period_probe (zero_free_region_and_frobenius_prime_inputs o)
theorem frame_adapted_valuation_estimates (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 5) fun F => PureShimuraBounds2.M.AdaptedValuationEstimates F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.natSmulCancels.adapted_valuation_estimates_quant (ℱ := (hxPolar^[5] F)) (S := S) (ground_iterated_scale g 5) (galois_transport_of_homomorphisms o) (exists_complex_frob_lift o) (descent_bounded_weight_eigenbasis o) ((hecke_coset_count_bound_at_iterated_scale o).at g l 5) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 5) ((special_point_galois_triviality_at_iterated_scale o S n).at g l 5) ((bounded_domain_plane_norm_at_iterated_scale o S n).at g l 5)
theorem local_frob_lift_from_orbit_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 14) fun F => PureShimuraBounds2.M.LocalFrobLiftFromOrbit F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.local_frob_lift_quant (ℱ := (hxPolar^[14] F)) (S := S) (ground_iterated_scale g 14) (mod_p_good_reduction_bound2 o) (theta_height_parallelogram_bounds6 o) ((scheme_level_good_reduction_and_hecke_bounds o S n).at g l 14) ((frame_model_hecke_coset_bound o S).at g l 14) ((frame_adapted_valuation_estimates o S n).at g l 14) ((frame_model_chart_reduction_bridge o S n).at g l 14) ((frame_congruence_subgroup_level_data o S).at g l 14) ((coprime_similitude_zpowers_spec_at_iterated_scale o S n).at g l 14)
theorem bounded_coordinate_witness (o : Hypotheses) : PureShimura2.ModPFrobenius.boundedCoordinateWitness :=
  PureShimura2.ModPFrobenius.P.exceptionRateNNReal
theorem core_projection_galois (o : Hypotheses) : PureShimura2.Lattice3.lower_of_linear_coeff_vanishing :=
  PureShimura2.Lattice3.SpanProof.targetNode (kernel_eq_of_mod_p_alg_indep o) (bounded_coordinate_witness o) (power_series_hom_subst_factorization o) (frobenius_good_point_statement o)
theorem congruence_subgroup_level_data (o : Hypotheses) : PureShimura2.Lattice3.CongruenceSubgroupLevelData :=
  PureShimura2.Lattice3.GoodParams.congruence_level_data_holds (descent_bounded_weight_eigenbasis o) (descent_orbit_finite o)
theorem reduction_denominator_bound (o : Hypotheses) : PureShimura2.MatrixGroup.ReductionDenominatorBound :=
  PureShimura2.MatrixGroup.importedConstantZero.patchState
theorem full_model_reduction_above (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.FullModelReductionAbove :=
  PureShimura2.Lattice3.IsRelated2.full_model_reduction_of_tower (reduction_denominator_bound o)
theorem lattice_full_model_reduction_above (o : Hypotheses) : PureShimura2.Lattice3.isBoundedMeasurable2.FullModelReductionAbove :=
  PureShimura2.Lattice3.IsRelated2.full_model_reduction_transfer (full_model_reduction_above o)
theorem tangent_expressions_span_all (o : Hypotheses) : PureShimura2.Lattice3.TangentExpressionsSpanAll :=
  PureShimura2.Lattice3.Reduction25.reduction_statement_of_inputs (period_chart_openness_and_exponential_automorphisms o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lattice_full_model_reduction_above o) (uniform_constants_implication o)
theorem core_projection_frame (o : Hypotheses) : PureShimura2.Lattice3.exists_etale_subgroup_with_invariants :=
  PureShimura2.Lattice3.P.integral_invariants_holds (etale_criterion_statement o) (frobenius_good_point_statement o)
theorem core_projection_chart (o : Hypotheses) : PureShimura2.Lattice3.nilpotent_family_prime_criterion :=
  PureShimura2.Lattice3.SpanProof.nilpotent_family_criterion_of_inputs (frame_chart_existence o) (power_series_hom_subst_factorization o) (frobenius_good_point_statement o) (core_projection_frame o)
theorem rational_period_map_integrality_and_chain_rule (o : Hypotheses) : PureShimura2.Lattice3.BoundedSymplecticDiagonalization :=
  PureShimura2.Lattice3.SpanProof.exists_iterated_contraction (power_series_hom_subst_factorization o)
theorem model_extension_transfers_reduction_props (o : Hypotheses) : PureShimura2.Lattice3.extension_transfers_reduction_props :=
  PureShimura2.Lattice3.IsRelated2.exists_dual_derivations9
theorem mod_p_exists_bounded_base_rep (o : Hypotheses) : PureShimura2.ModPFrobenius.ExistsBoundedBaseRep :=
  PureShimura2.ModPFrobenius.exists_torus_data
theorem unit_square_roots_generate_finite_field (o : Hypotheses) : PureShimura2.Lattice3.UnitSquareRootsGenerateFiniteField :=
  PureShimura2.Lattice3.N.unit_square_roots_finite_field
theorem residue_power_lifting (o : Hypotheses) : PureShimura2.Lattice3.ResiduePowerLifting :=
  PureShimura2.Lattice3.X.ext (mod_p_exists_bounded_base_rep o) (unit_square_roots_generate_finite_field o) (descent_bounded_weight_eigenbasis o)
theorem frame_limit_structure_statement (o : Hypotheses) (S : PureShimura2.Scheme2) : AtIteratedScale 6 (1 + 2) fun F => PureShimuraBounds2.M.LimitStructureStatement F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.ModPFrobenius.P.iterated_bound_of_transitions (Fs := (hxPolar^[2] F)) (depth4 := S) (ground_iterated_scale g 2) ((model_transition_bounds_at_iterated_scale o).at g l 2)
theorem frame_bounded_symplectic_diagonalization (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.M.BoundedSymplecticDiagonalization F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.ValuationComparisonTransfer.exists_iterated_contraction (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) (rational_period_map_integrality_and_chain_rule o) ((bounded_integral_props_at_iterated_scale o).at g l 1) ((integral_evaluation_range_coefficient_bound_at_iterated_scale o).at g l 1)
theorem lower_or_periodic_orbit (o : Hypotheses) : PureShimura2.keyEstimate.LowerOrPeriodicOrbit :=
  PureShimura2.keyEstimate.lower_or_periodic_of_auxiliary (frobenius_good_point_statement o) (descent_period_density o) (descent_period_lattice o) (core_projection_frame o) (core_projection_galois o) (mod_p_galois_equiv_theta_ratios o)
theorem core_projection_domain (o : Hypotheses) : PureShimura2.keyEstimate.hKDLeW :=
  PureShimura2.keyEstimate.dyadicScale (frobenius_good_point_statement o) (descent_period_lattice o) (descent_adapted_valuation_of_chart o) (frame_chart_existence o)
theorem theta_height_bound_of_generating_set (o : Hypotheses) : PureShimura2.keyEstimate.ThetaHeightBoundOfGeneratingSet :=
  PureShimura2.keyEstimate.den (lower_or_periodic_orbit o) (core_projection_domain o)
theorem frame_quadratic_field_extension_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : AtIteratedScale 6 (1 + 5) fun F => PureShimuraBounds2.M.QuadraticFieldExtensionBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.keyEstimate.X.gram_reduction (F := (hxPolar^[5] F)) (𝒮 := S) (ground_iterated_scale g 5) (integral_scaling_height_bound2 o) (adjoint_basis_congruence_span o) (frobenius_degree_bound o) (frobenius_valuation_bound o) ((frame_adjoint_basis_congruence_span o).at g l 5) ((frame_rep_subgroup_conj_and_index o).at g l 5) ((frame_conditional_rational_torsion_bound o).at g l 5)
theorem frame_dynamical_setting (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 7) fun F => PureShimuraBounds2.M.DynamicalSetting2 F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.keyEstimate.Assembly3.reduction_statement_quantitative (ℱ := (hxPolar^[7] F)) (S := S) (ground_iterated_scale g 7) (frobenius_height_bound o) (mod_p_valuation_transfer o) (theta_height_bound_of_generating_set o) (etale_identity_chart_of_prime_to_p_index o) ((basepoint_frobenius_lift_on_ratios_at_iterated_scale o S n).at g l 7) ((frame_rep_subgroup_conj_and_index o).at g l 7) ((frame_conditional_rational_torsion_bound o).at g l 7) ((frame_quadratic_field_extension_bound o S).at g l 7) ((coprime_similitude_zpowers_spec_at_iterated_scale o S n).at g l 7) ((frame_model_chart_reduction_bridge o S n).at g l 7)
theorem affine_subdomain_model_pullback (o : Hypotheses) : PureShimura2.Lattice3.AffineSubdomainModelPullback :=
  PureShimuraBounds2.M.CoordPolynomial.point_count_frame_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem frame_bounded_affine_model_pullback (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 1) fun F => PureShimuraBounds2.M.BoundedAffineModelPullback F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.ThetaRatiosAndUnitValues.bounded_period_map_extension (F := (hxPolar^[1] F)) (affine_subdomain_model_pullback o) (vanishing_ideal_minimal_prime_and_generator_bounds o) (ground_iterated_scale g 1) (S := S) ((of_groundRelation n).at g l 1) ((bounded_noether_norm_and_generators_at_iterated_scale o).at g l 1) ((bounded_integral_props_at_iterated_scale o).at g l 1)
theorem first_order_taylor_coeff_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.M.AnalyticRelationPropagation F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.AlgebraicRelationsAndJets.binomialMatrix (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((bounded_noether_norm_and_generators_at_iterated_scale o).at g l 1) ((bounded_integral_props_at_iterated_scale o).at g l 1) ((integral_evaluation_range_coefficient_bound_at_iterated_scale o).at g l 1)
theorem integral_family_stabilizer_index_bound (o : Hypotheses) : PureShimuraBounds2.M.IntegralFamilyStabilizerIndexBound :=
  PureShimuraBounds2.M.GradedIntegrality.level2
theorem frame_all_subspaces_vanishing_spec (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 14) fun F => PureShimuraBounds2.M.AllSubspacesVanishingSpec F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.ModelEvaluationBounds.assemble_model_valuation_bounds (F := (hxPolar^[14] F)) (S := S) (ground_iterated_scale g 14) (period_chart_openness_and_exponential_automorphisms o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o) (level_membership_and_equivariance_of_automorphisms o) (etale_identity_chart_of_prime_to_p_index o) (descent_period_lattice o) (uniform_constants_implication o) (power_series_hom_subst_factorization o) (frobenius_good_point_statement o) (descent_adapted_valuation_of_chart o) (core_projection_chart o) (rational_period_map_integrality_and_chain_rule o) (model_extension_transfers_reduction_props o) (descent_bounded_weight_eigenbasis o) (congruence_subgroup_level_data o) (residue_power_lifting o) ((scheme_level_theta_coord_model o S n).at g l 14) ((good_reduction_outside_model_bound_at_iterated_scale o).at g l 14) ((exists_bounded_base_rep_admissible_at_iterated_scale o).at g l 14) ((frame_limit_structure_statement o S).at g l 14) ((frame_bounded_symplectic_diagonalization o).at g l 14) ((frame_dynamical_setting o S n).at g l 14) ((frame_model_chart_reduction_bridge o S n).at g l 14) ((frame_m_exists_bounded_subdomain_data o).at g l 14) ((frame_bounded_affine_model_pullback o S n).at g l 14) ((coprime_similitude_zpowers_spec_at_iterated_scale o S n).at g l 14) ((scheme_level_good_reduction_and_hecke_bounds o S n).at g l 14) ((first_order_taylor_coeff_bound_at_iterated_scale o).at g l 14) (integral_family_stabilizer_index_bound o)
theorem frame_general_prime_power_orbit (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 15) fun F => PureShimuraBounds2.M.GeneralPrimePowerOrbit F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.ModelEvaluationBounds.combine_good_reduction_bounds (F := (hxPolar^[15] F)) (S := S) (ground_iterated_scale g 15) (mod_p_good_reduction_bound2 o) (frobenius_good_point_statement o) (core_projection_galois o) (descent_bounded_weight_eigenbasis o) (congruence_subgroup_level_data o) (tangent_expressions_span_all o) ((frame_model_chart_reduction_bridge o S n).at g l 15) ((coprime_similitude_zpowers_spec_at_iterated_scale o S n).at g l 15) ((scheme_level_good_reduction_and_hecke_bounds o S n).at g l 15) ((frame_all_subspaces_vanishing_spec o S n).at g l 15)
theorem frame_level_subgroup_etale_reduction (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 16) fun F => PureShimuraBounds2.M.LevelSubgroupEtaleReduction F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.level_subgroup_etale_reduction_quantitative (ℱ := (hxPolar^[16] F)) (S := S) (ground_iterated_scale g 16) (frobenius_good_point_statement o) (has_family_size_with_advice o) (descent_bounded_weight_eigenbasis o) (diagonal_torsion_multiplicative o) ((frame_conditional_rational_torsion_bound o).at g l 16) ((local_frob_lift_from_orbit_at_iterated_scale o S n).at g l 16) ((frame_model_chart_reduction_bridge o S n).at g l 16) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 16) ((frame_congruence_subgroup_level_data o S).at g l 16) ((frobenius_inertia_and_galois_congruence_at_iterated_scale o S n).at g l 16) ((frame_general_prime_power_orbit o S n).at g l 16)
theorem frame_split_prime_all_level_hecke_spec (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 17) fun F => PureShimuraBounds2.M.SplitPrimeAllLevelHeckeSpec F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.Q.split_prime_hecke_effective (ℱ := (hxPolar^[17] F)) (S := S) (ground_iterated_scale g 17) (algebraic_idempotent_exists o) (compact_projection_laws o) (correspondence_commutes_with_centralizer o) (etale_identity_chart_of_prime_to_p_index o) (frobenius_good_point_statement o) (descent_adapted_valuation_of_chart o) (descent_translate_compatible_reduction o) (descent_frobenius_lifting_property o) (descent_bounded_weight_eigenbasis o) ((compact_projection_decomposition_at_iterated_scale o).at g l 17) ((scheme_level_good_reduction_and_hecke_bounds o S n).at g l 17) ((scheme_level_theta_coord_model o S n).at g l 17) ((frame_model_chart_reduction_bridge o S n).at g l 17) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 17) ((special_point_galois_triviality_at_iterated_scale o S n).at g l 17) ((frame_congruence_subgroup_level_data o S).at g l 17) ((frame_galois_action_level_congruence o S).at g l 17) ((frobenius_inertia_and_galois_congruence_at_iterated_scale o S n).at g l 17) ((coprime_similitude_zpowers_spec_at_iterated_scale o S n).at g l 17) ((frame_level_subgroup_etale_reduction o S n).at g l 17)
theorem frame_m_effective_conductor_inertia_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 18) fun F => PureShimuraBounds2.M.EffectiveConductorInertiaBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.AuxiliaryGaloisFields.exists_log_bound_for_kernel_tower (ℱ := (hxPolar^[18] F)) (S := S) (ground_iterated_scale g 18) ((bounded_special_point_and_admissible_data_at_iterated_scale o).at g l 18) ((bounded_domain_plane_norm_at_iterated_scale o S n).at g l 18) ((frame_split_prime_all_level_hecke_spec o S n).at g l 18)
theorem frame_x_effective_conductor_inertia_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 19 fun F => PureShimuraBounds2.X.EffectiveConductorInertiaBound F S :=
  fun F g l => PureShimuraBounds2.J.x_of_ground_relation_and_m (F := (hxPolar^[19] F)) (S := S) (ground_iterated_scale g 19) ((frame_m_effective_conductor_inertia_bound o S n).at g l 19)
theorem bounded_reduction_witnesses_from_frobenius (o : Hypotheses) : PureShimuraBounds2.QuantitativeReduction.BoundedReductionWitnessesFromFrobenius :=
  PureShimuraBounds2.QuantitativeReduction.exit
theorem zeta_and_frobenius_bounds (o : Hypotheses) : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds :=
  FinitenessBranchBridge.bridge_domain_derived (zero_free_region_and_frobenius_prime_inputs o)
theorem absolute_constants_bounded_at_large_scale (o : Hypotheses) : PureShimuraBounds2.X.AbsoluteConstantsBoundedAtLargeScale :=
  PureShimuraBounds2.J.abs2 o.structureInput
theorem local_padic_frobenius_ring_properties (o : Hypotheses) : PureShimura2.LatticeModel.boundedFiberWitnesses :=
  FinitenessBranchBridge.bridge_orbit_derived (zero_free_region_and_frobenius_prime_inputs o)
theorem algebraic_lie_isomorphism_from_weighted_data (o : Hypotheses) : PureShimura2.LatticeModel.PeriodCoordinatesSatisfyDomain :=
  FinitenessBranchBridge.bridge_filtration_derived (zero_free_region_and_frobenius_prime_inputs o)
theorem etale_chart_upward_closed (o : Hypotheses) : PureShimura2.Lattice3.EtaleChartUpwardClosed :=
  PureShimura2.Lattice3.SpanProof.property_transfers_to_overgroup
theorem residue_closure_and_unit_translation_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 17) fun F => PureShimuraBounds2.M.ResidueClosureAndUnitTranslation F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.Reduction25.assembled_spec_quantitative (ℱ := (hxPolar^[17] F)) (S := S) (ground_iterated_scale g 17) (level_membership_and_equivariance_of_automorphisms o) (descent_period_lattice o) (descent_closing_upper o) (core_projection_chart o) (descent_bounded_weight_eigenbasis o) ((scheme_level_good_reduction_and_hecke_bounds o S n).at g l 17) ((scheme_level_theta_coord_model o S n).at g l 17) ((frame_model_chart_reduction_bridge o S n).at g l 17) ((frame_congruence_subgroup_level_data o S).at g l 17) ((coprime_similitude_zpowers_spec_at_iterated_scale o S n).at g l 17) ((frame_all_subspaces_vanishing_spec o S n).at g l 17) ((frame_general_prime_power_orbit o S n).at g l 17) ((frame_level_subgroup_etale_reduction o S n).at g l 17)
theorem level3_gamma_translate_norm_frame_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 17) fun F => PureShimuraBounds2.M.LocalLiftToCongruenceFrame F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.Q.local_lift_frame_effective (ℱ := (hxPolar^[17] F)) (S := S) (ground_iterated_scale g 17) (algebraic_idempotent_exists o) (compact_projection_laws o) (correspondence_commutes_with_centralizer o) (descent_translate_compatible_reduction o) (descent_frobenius_lifting_property o) (descent_bounded_weight_eigenbasis o) ((compact_projection_decomposition_at_iterated_scale o).at g l 17) ((frame_model_chart_reduction_bridge o S n).at g l 17) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 17) ((special_point_galois_triviality_at_iterated_scale o S n).at g l 17) ((frame_congruence_subgroup_level_data o S).at g l 17) ((frame_galois_action_level_congruence o S).at g l 17) ((frobenius_inertia_and_galois_congruence_at_iterated_scale o S n).at g l 17) ((frame_level_subgroup_etale_reduction o S n).at g l 17)
theorem inertia_fixed_and_nested_reduction_split_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 18) fun F => PureShimuraBounds2.M.NestedSplitFrobSimilitude F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.Q.torsion_reduction_effective (ℱ := (hxPolar^[18] F)) (S := S) (ground_iterated_scale g 18) (algebraic_idempotent_exists o) (compact_projection_laws o) (correspondence_commutes_with_centralizer o) (frobenius_good_point_statement o) (descent_adapted_valuation_of_chart o) (descent_bounded_weight_eigenbasis o) (diagonal_torsion_multiplicative o) ((compact_projection_decomposition_at_iterated_scale o).at g l 18) ((scheme_level_theta_coord_model o S n).at g l 18) ((frame_conditional_rational_torsion_bound o).at g l 18) ((local_frob_lift_from_orbit_at_iterated_scale o S n).at g l 18) ((frame_model_chart_reduction_bridge o S n).at g l 18) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 18) ((special_point_galois_triviality_at_iterated_scale o S n).at g l 18) ((frobenius_inertia_and_galois_congruence_at_iterated_scale o S n).at g l 18) ((frame_general_prime_power_orbit o S n).at g l 18) ((residue_closure_and_unit_translation_at_iterated_scale o S n).at g l 18) ((frame_split_prime_all_level_hecke_spec o S n).at g l 18) ((level3_gamma_translate_norm_frame_at_iterated_scale o S n).at g l 18)
theorem exists_prime_and_admissible_reduction_split_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 19) fun F => PureShimuraBounds2.M.ExistsSplitFrobModelLift F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.combined_reduction_quantitative (ℱ := (hxPolar^[19] F)) (S := S) (ground_iterated_scale g 19) (frobenius_good_point_statement o) (etale_chart_upward_closed o) ((scheme_level_good_reduction_and_hecke_bounds o S n).at g l 19) ((local_frob_lift_from_orbit_at_iterated_scale o S n).at g l 19) ((frame_model_chart_reduction_bridge o S n).at g l 19) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 19) ((frame_congruence_subgroup_level_data o S).at g l 19) ((frobenius_inertia_and_galois_congruence_at_iterated_scale o S n).at g l 19) ((coprime_similitude_zpowers_spec_at_iterated_scale o S n).at g l 19) ((frame_general_prime_power_orbit o S n).at g l 19) ((frame_level_subgroup_etale_reduction o S n).at g l 19) ((inertia_fixed_and_nested_reduction_split_at_iterated_scale o S n).at g l 19)
theorem exists_unit_locus_with_unique_admissible_coset (o : Hypotheses) : PureShimura2.hwLe.UniformBounds2 :=
  PureShimura2.hwLe.span_le2 (mod_p_good_reduction_bound2 o) (mod_p_total_v_gram o) (kernel_eq_of_mod_p_alg_indep o) (frobenius_good_point_statement o)
theorem lattice3_lift_preserves_integral_frob_congruence (o : Hypotheses) : PureShimura2.Lattice3.lift_preserves_integral_frob_congruence :=
  PureShimura2.Lattice3.P.of_eqOn (frobenius_good_point_statement o)
theorem frobenius_related_of_coord_congruence (o : Hypotheses) : PureShimura2.hwLe.FrobeniusCongruenceOrbitLift :=
  PureShimura2.hwLe.frobenius_orbit_lift_of_inputs (mod_p_good_reduction_bound2 o) (kernel_eq_of_mod_p_alg_indep o) (frobenius_good_point_statement o) (descent_period_lattice o) (lattice3_lift_preserves_integral_frob_congruence o)
theorem level3_admissible_iff_theta_frob_congruent (o : Hypotheses) : PureShimura2.hwLe.Level3OrbitRelationCriterion :=
  PureShimura2.hwLe.level3_orbit_relation_criterion_holds
theorem level_three_double_coset_stability_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 5) fun F => PureShimuraBounds2.M.LevelThreeDoubleCosetStability F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.bounded_projector_realization_quant (ℱ := (hxPolar^[5] F)) (S := S) (ground_iterated_scale g 5) (galois_transport_of_homomorphisms o) (stabilizer_fixes_centralizer_mod_level o) (descent_bounded_weight_eigenbasis o) ((hecke_coset_count_bound_at_iterated_scale o).at g l 5) ((special_point_galois_triviality_at_iterated_scale o S n).at g l 5)
theorem level3_frob_frame_transfer_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 17) fun F => PureShimuraBounds2.M.Level3FrobFrameTransfer F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.level3_frob_frame_transfer_quant (ℱ := (hxPolar^[17] F)) (S := S) (ground_iterated_scale g 17) (algebraic_idempotent_exists o) (compact_projection_laws o) (correspondence_commutes_with_centralizer o) (descent_bounded_weight_eigenbasis o) ((compact_projection_decomposition_at_iterated_scale o).at g l 17) ((frame_model_chart_reduction_bridge o S n).at g l 17) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 17) ((special_point_galois_triviality_at_iterated_scale o S n).at g l 17) ((frame_congruence_subgroup_level_data o S).at g l 17) ((frame_galois_action_level_congruence o S).at g l 17) ((frobenius_inertia_and_galois_congruence_at_iterated_scale o S n).at g l 17) ((frame_level_subgroup_etale_reduction o S n).at g l 17)
theorem level3_frobenius_compatibility_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 18) fun F => PureShimuraBounds2.M.ModThreeReduction F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.assembled_statement_quant (ℱ := (hxPolar^[18] F)) (S := S) (ground_iterated_scale g 18) (frobenius_good_point_statement o) (exists_unit_locus_with_unique_admissible_coset o) (frobenius_related_of_coord_congruence o) (level3_admissible_iff_theta_frob_congruent o) (descent_bounded_weight_eigenbasis o) ((scheme_level_good_reduction_and_hecke_bounds o S n).at g l 18) ((frame_model_hecke_coset_bound o S).at g l 18) ((level_three_double_coset_stability_at_iterated_scale o S n).at g l 18) ((level3_frob_frame_transfer_at_iterated_scale o S n).at g l 18) ((local_frob_lift_from_orbit_at_iterated_scale o S n).at g l 18) ((frame_model_chart_reduction_bridge o S n).at g l 18) ((unramified_and_split_prime_bound_at_iterated_scale o).at g l 18) ((frame_congruence_subgroup_level_data o S).at g l 18) ((coprime_similitude_zpowers_spec_at_iterated_scale o S n).at g l 18) ((frobenius_inertia_and_galois_congruence_at_iterated_scale o S n).at g l 18) ((frame_general_prime_power_orbit o S n).at g l 18)
theorem extend_lie_point_morphisms (o : Hypotheses) : PureShimura2.extendLie.PointMorphisms :=
  (PureShimuraBounds2.M.CoordPolynomial.degreeBlock (zero_free_region_and_frobenius_prime_inputs o)).1
theorem extend_lie_algebraic_integer_galois (o : Hypotheses) : PureShimura2.extendLie.hTwoLeC :=
  ((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (zero_free_region_and_frobenius_prime_inputs o)).2).1
theorem admissible_family_cover_lift_bounds (o : Hypotheses) : PureShimura2.extendLie.FieldEmbeddingTransfer :=
  (((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (zero_free_region_and_frobenius_prime_inputs o)).2).2).1
theorem admissible_family_valuation_and_curve_bounds (o : Hypotheses) : PureShimura2.extendLie.DiagonalAbsoluteValueEstimates :=
  ((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (zero_free_region_and_frobenius_prime_inputs o)).2).2).2).1
theorem admissible_family_fn_bounded (o : Hypotheses) : PureShimura2.extendLie.ValuativeCertificate :=
  (((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (zero_free_region_and_frobenius_prime_inputs o)).2).2).2).2).1
theorem extend_lie_growth_statement (o : Hypotheses) : PureShimura2.extendLie.growthStatement :=
  ((((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (zero_free_region_and_frobenius_prime_inputs o)).2).2).2).2).2).1
theorem unit_preserving_translation_of_common_translates (o : Hypotheses) : PureShimura2.extendLie.ConjugateSubvarietyExistence :=
  (((((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (zero_free_region_and_frobenius_prime_inputs o)).2).2).2).2).2).2).1
theorem exists_lift_bounded_of_share_channel (o : Hypotheses) : PureShimura2.extendLie.ConjugateSubvarietyRigidity :=
  ((((((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (zero_free_region_and_frobenius_prime_inputs o)).2).2).2).2).2).2).2).1
theorem extend_lie_inertia_finiteness (o : Hypotheses) : PureShimura2.extendLie.InertiaFiniteness :=
  (((((((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (zero_free_region_and_frobenius_prime_inputs o)).2).2).2).2).2).2).2).2).1
theorem extend_lie_renaming_away_transfer (o : Hypotheses) : PureShimura2.extendLie.renamingAwayTransfer :=
  PureShimuraBounds2.M.CoordPolynomial.bounded_degree_separation (zero_free_region_and_frobenius_prime_inputs o)
theorem extend_lie_form_characterization (o : Hypotheses) : PureShimura2.extendLie.FormCharacterization :=
  PureShimura2.extendLie.DegreeProjectionAndEtale.heights_statement_holds
theorem extend_lie_first_aux_index (o : Hypotheses) : PureShimura2.extendLie.FirstAuxIndex :=
  PureShimura2.extendLie.DegreeProjectionAndEtale.leading_block_matrix_bound
theorem etale_reduction_and_chart_transfer_of_hypotheses (o : Hypotheses) : PureShimura2.extendLie.EtaleReductionAndChartTransfer :=
  PureShimura2.extendLie.DegreeProjectionAndEtale.etale_reduction_and_chart_transfer
theorem etale_open_image_and_finite_subcover (o : Hypotheses) : PureShimura2.extendLie.PeriodRepresentationOfChartBounds :=
  PureShimura2.extendLie.R.cast_val_of_dvd
theorem extend_lie_exists_weight_zero_quotient (o : Hypotheses) : PureShimura2.extendLie.existsWeightZeroQuotient :=
  PureShimura2.extendLie.R.exists_etale_coord_derivations
theorem etale_coordinate_properties (o : Hypotheses) : PureShimura2.extendLie.EtaleCoordinateProperties :=
  PureShimura2.extendLie.R.etale_coordinate_ring_properties
theorem analytic_etale_lifting (o : Hypotheses) : PureShimura2.extendLie.AnalyticEtaleLifting :=
  PureShimura2.extendLie.EtaleAnalyticContinuation.imp_of_const
theorem henselian_lifting (o : Hypotheses) : PureShimura2.extendLie.HenselianLifting :=
  PureShimura2.extendLie.R.hElim2
theorem coordinate_family_existence_and_level_orbit (o : Hypotheses) : PureShimura2.extendLie.MixedArithmeticStatement :=
  PureShimura2.extendLie.point2
theorem isogeny_transition_and_localization_properties (o : Hypotheses) : PureShimura2.extendLie.GramDeterminantAndGenerationBounds :=
  ((((((((((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (zero_free_region_and_frobenius_prime_inputs o)).2).2).2).2).2).2).2).2).2).2).2).1
theorem galois_conjugation_compatibility (o : Hypotheses) : PureShimura2.extendLie.galoisConjugationCompatibility :=
  (((((((((((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (zero_free_region_and_frobenius_prime_inputs o)).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem gauge_derivation_curvature_and_det (o : Hypotheses) : PureShimura2.matrixSubring2.FrameChartExistence :=
  PureShimura2.matrixSubring2.P.frame_chart_exists
theorem bounded_chart_family_existence (o : Hypotheses) : PureShimuraBounds2.C.boundedChartFamilyExistence :=
  PureShimura2.extendLie.HeightBoundStatement3.bounded_chart_statement_of_inputs (etale_open_image_and_finite_subcover o) (extend_lie_exists_weight_zero_quotient o) (etale_coordinate_properties o) (analytic_etale_lifting o) (henselian_lifting o) (coordinate_family_existence_and_level_orbit o) (isogeny_transition_and_localization_properties o) (galois_conjugation_compatibility o) (gauge_derivation_curvature_and_det o)
theorem exists_level_three_equivariant_galois_lift (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.M.Level3GaloisActionLift S :=
  PureShimura2.isBoundedMeasurable2.uniform_level3_galois_lift S
theorem model_valuation_upper_spec_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.M.ModelValuationUpperSpec F :=
  fun F g l => PureShimura2.extendLie.ThetaModelValuation.model_valuation_upper_of_ground (ℱ := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem extend_lie_transfer_across_domain (o : Hypotheses) : PureShimura2.extendLie.transferAcrossDomain :=
  PureShimuraBounds2.M.CoordPolynomial.move_imported_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem wronskian_galois_equivariance (o : Hypotheses) : PureShimura2.LinearGroup.WronskianGaloisEquivariance :=
  FinitenessBranchBridge.aux_generator_reduction (zero_free_region_and_frobenius_prime_inputs o)
theorem galois_equiv_theta_ratios_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (4 + 800) fun F => PureShimuraBounds2.X.GaloisEquivThetaRatios F S :=
  .intStep 4 (fun G => (hxPolar (hxPolar^[3] G))) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.H.everyAtom.norm2 (hermitian_domain_parametrization_properties o) (period_domain_compatibility o) (projective_theta_image_invariance2 o) (level_membership_and_equivariance_of_automorphisms o) (bounded_wronskian_power_expansion2 o) (wronskian_nonvanishing o) (wronskian_galois_equivariance o) (aux_generator_special_linear o) (paired_correspondences_of_theta_families o) (galois_transport_of_equivariant_basis_changes o) (integral_relation_over_theta_coordinates o) (holomorphic_function_axioms o) (polynomial_perturbation_bounds o) (lie_domain_transport_by_isomorphism o) (special_point_countability_and_density o) (chart_bound_scale o) (F := (hxPolar^[800] F)) (S := S) (ground_iterated_scale g 800) ((of_groundRelation n).at g l 800) ((generic_bounded_point_at_iterated_scale o).at g l 800) ((bounded_form_and_independent_expansion_at_iterated_scale o).at g l 800) ((canonical_theta_value_bounds_at_iterated_scale o S n).at g l 800) ((wronskian_power_representation_at_iterated_scale o S n).at g l 800)
theorem galois_equivariance_of_theta_ratios_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 804 fun F => PureShimuraBounds2.M.GaloisEquivThetaRatios F S :=
  fun F g l => PureShimuraBounds2.M.galois_theta_ratio_of_variant (F := (hxPolar^[804] F)) (S := S) ((galois_equiv_theta_ratios_at_iterated_scale o S n).at g l 804)
theorem level_three_transport_index_bounds_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 804 fun F => PureShimuraBounds2.M.LevelThreeTransportIndexBounds F S :=
  fun F g l => PureShimura2.extendLie.secondAux_of_firstAux (ℱ := (hxPolar^[804] F)) (S := S) (ground_iterated_scale g 804) (extend_lie_first_aux_index o) (extend_lie_transfer_across_domain o) (modular_form_statement o) ((galois_equivariance_of_theta_ratios_at_iterated_scale o S n).at g l 804) ((bounded_domain_plane_norm_at_iterated_scale o S n).at g l 804)
theorem matrix_subring_rectangle_kernel_existence (o : Hypotheses) : PureShimura2.matrixSubring2.RectangleKernelExistence :=
  PureShimuraBounds2.M.CoordPolynomial.rectangle_kernel_existence (zero_free_region_and_frobenius_prime_inputs o)
theorem bounded_compatible_graded_lie_data_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.M.BoundedCompatibleGradedLieData F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.matrixSubring2.FinitenessStatement.rectangle_kernel_transfer (F := (hxPolar^[0] F)) (ground_iterated_scale g 0) (matrix_subring_rectangle_kernel_existence o)
theorem bounded_domain_model_condition_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 5) fun F => PureShimuraBounds2.M.BoundedDomainModelCondition F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.block_statements_of_torsion_inputs (F := (hxPolar^[5] F)) (S := S) (torsion_values_level_bound o) (ground_iterated_scale g 5) ((bounded_special_point_and_admissible_data_at_iterated_scale o).at g l 5) ((domain_model_transition_and_lift_at_iterated_scale o S n).at g l 5)
theorem subring_extension_specializations_and_nullstellensatz (o : Hypotheses) : PureShimura2.matrixSubring2.DomainPointsHaveHermitianLifts :=
  PureShimura2.matrixSubring2.chart_points_realized_holds
theorem special_point_fixing_automorphism (o : Hypotheses) : PureShimura2.LinearGroup.SpecialPointFixingAutomorphism :=
  FinitenessBranchBridge.special_point_fixing_automorphism (zero_free_region_and_frobenius_prime_inputs o)
theorem matrix_subring_algebraic_relation_property (o : Hypotheses) : PureShimura2.matrixSubring2.AlgebraicRelationProperty :=
  PureShimura2.matrixSubring2.P.int
theorem etale_lifts_at_finite_points (o : Hypotheses) : PureShimura2.matrixSubring2.BoundedFrameMatrixExists :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_torsion_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem local_evaluation_pullback_and_derivations (o : Hypotheses) : PureShimura2.matrixSubring2.DiscreteValueAndLogHeightBounds :=
  PureShimura2.matrixSubring2.discrete_value_height_bounds_holds
theorem matrix_subring_chart_derivations2 (o : Hypotheses) : PureShimura2.matrixSubring2.ChartDerivations2 :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_frame_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem matrix_subring_bounded_local_data_primes (o : Hypotheses) : PureShimura2.matrixSubring2.BoundedLocalDataPrimes :=
  PureShimuraBounds2.M.CoordPolynomial.orbit_closedness_lie (zero_free_region_and_frobenius_prime_inputs o)
theorem jet_row_annihilator_and_pairing_identities (o : Hypotheses) : PureShimura2.matrixSubring2.DerivationFromBoundedRelations :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_base_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem compatible_gauge_frame_and_group_factorization (o : Hypotheses) : PureShimura2.matrixSubring2.LocalStructureStatement :=
  PureShimura2.matrixSubring2.P.height_condition_of_subgroup_vanishing (period_chart_openness_and_exponential_automorphisms o) (domain_automorphism_properties o) (jet_row_annihilator_and_pairing_identities o)
theorem semisimple_torsion_approximation (o : Hypotheses) : PureShimura2.matrixSubring2.SemisimpleTorsionApproximation :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_frame_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem matrix_subring_equivariant_frame_comparison (o : Hypotheses) : PureShimura2.matrixSubring2.equivariantFrameComparison :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_base_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem matrix_subring_rational_image_height_bound (o : Hypotheses) : PureShimura2.matrixSubring2.RationalImageAndCanonicalHeightBound :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_composed_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem exists_normalized_jet_frame (o : Hypotheses) : PureShimuraBounds2.C.existsNormalizedJetFrame :=
  PureShimura2.matrixSubring2.P.normalized_jet_frame_exists (period_chart_openness_and_exponential_automorphisms o) (domain_automorphism_properties o) (local_evaluation_pullback_and_derivations o) (jet_row_annihilator_and_pairing_identities o) (matrix_subring_rational_image_height_bound o)
theorem realized_frame_identities (o : Hypotheses) : PureShimuraBounds2.C.realizedFrameIdentities :=
  PureShimuraBounds2.C.KillingFormPullback.killing_form_pullback_proportional
theorem generic_derivative_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 2) fun F => PureShimuraBounds2.C.genericDerivativeBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.GenericValueBounds.generic_derivative_bound_of_inputs (F := (hxPolar^[2] F)) (ground_iterated_scale g 2) ((alg_rel_transitivity_at_iterated_scale o).at g l 2) (local_evaluation_pullback_and_derivations o) ((det_power_form_quotient_rel_at_iterated_scale o).at g l 2)
theorem bounded_generic_value_locus_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.C.boundedGenericValueLocus F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.GenericValueBounds.bounded_generic_value_locus_of_inputs (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((alg_rel_transitivity_at_iterated_scale o).at g l 1) ((bounded_integral_props_at_iterated_scale o).at g l 1) ((integral_evaluation_range_coefficient_bound_at_iterated_scale o).at g l 1)
theorem generic_derivative_and_height_inputs_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 3 fun F => PureShimuraBounds2.C.J.GenericDerivativeAndHeightInputs F :=
  fun F g l => ⟨(ground_iterated_scale g 3), (complex_equivalence_extension_holds o), (k_complex_fiber_witnesses o), (coordinate_height_transfer_of_hypotheses o), ((alg_rel_transitivity_at_iterated_scale o).at g l 3), ((generic_derivative_bound_at_iterated_scale o).at g l 3), ((bounded_generic_value_locus_at_iterated_scale o).at g l 3)⟩
theorem matrix_subring_prime_to_p_torsion_generation (o : Hypotheses) : PureShimura2.matrixSubring2.PrimeToPTorsionGeneration :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_generation_condition (zero_free_region_and_frobenius_prime_inputs o)
theorem jacobian_power_representation (o : Hypotheses) : PureShimuraBounds2.C.jacobianPowerRepresentation :=
  PureShimuraBounds2.C.DifferentialLifts.jacobian_eq_const_mul_det_pow (hermitian_domain_parametrization_properties o) (period_domain_compatibility o) (projective_theta_image_invariance2 o) (defining_matrix_height_bound3 o) (special_point_structure_of_hypotheses o) (matrix_subring_chart_derivations2 o) (matrix_subring_bounded_local_data_primes o)
theorem short_row_pairing_and_transform_representations_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.C.ShortRowPairingAndTransformRepresentations F :=
  fun F g l => PureShimuraBounds2.C.DifferentialLifts.assemble_differential_row_bounds (projective_theta_image_invariance2 o) (defining_matrix_height_bound3 o) (matrix_subring_prime_to_p_torsion_generation o) (semisimple_torsion_approximation o) (jacobian_power_representation o) (realized_frame_identities o) (hxPolar^[0] F) (ground_iterated_scale g 0)
theorem bounded_row_transition_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 3) fun F => PureShimuraBounds2.C.boundedRowTransition F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.GenericValueBounds.ackermannBound2 (F := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((alg_rel_transitivity_at_iterated_scale o).at g l 3) (local_evaluation_pullback_and_derivations o) ((bounded_integral_props_at_iterated_scale o).at g l 3) ((generic_derivative_bound_at_iterated_scale o).at g l 3)
theorem adjoint_stability_of_level_three (o : Hypotheses) : PureShimuraBounds2.C.adjointStabilityOfLevelThree :=
  PureShimuraBounds2.C.KillingFormPullback.assemble_killing_form_consequences (minimal_lie_ad_spanned_by_level o) (bounded_symplectic_diagonalization3 o) (minimal_lie_domain_properties o)
theorem jet_row_reconstruction (o : Hypotheses) : PureShimuraBounds2.C.jetRowReconstruction :=
  PureShimuraBounds2.C.jet_row_reconstruction_of_inputs (period_chart_openness_and_exponential_automorphisms o) (domain_automorphism_properties o) (level_membership_and_equivariance_of_automorphisms o) (jet_row_annihilator_and_pairing_identities o) (adjoint_stability_of_level_three o)
theorem bounded_pairing_numerators_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.C.boundedPairingNumerators F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.J.bounded_pairing_numerators_of_inputs (F := (hxPolar^[4] F)) ((generic_derivative_and_height_inputs_at_iterated_scale o).at g l 4) (level_membership_and_equivariance_of_automorphisms o) ((bounded_noether_norm_and_generators_at_iterated_scale o).at g l 4) ((bounded_integral_props_at_iterated_scale o).at g l 4) ((short_row_pairing_and_transform_representations_at_iterated_scale o).at g l 4) ((bounded_row_transition_at_iterated_scale o).at g l 4) (jet_row_reconstruction o) (exists_normalized_jet_frame o) (realized_frame_identities o)
theorem bounded_transform_numerators_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 5) fun F => PureShimuraBounds2.C.boundedTransformNumerators F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.EffectiveBounds2.bounded_transform_numerators_of_inputs (F := (hxPolar^[5] F)) (ground_iterated_scale g 5) ((alg_rel_transitivity_at_iterated_scale o).at g l 5) (compatible_gauge_frame_and_group_factorization o) (exists_normalized_jet_frame o) (realized_frame_identities o) ((bounded_noether_norm_and_generators_at_iterated_scale o).at g l 5) ((bounded_integral_props_at_iterated_scale o).at g l 5) ((generic_derivative_bound_at_iterated_scale o).at g l 5) ((short_row_pairing_and_transform_representations_at_iterated_scale o).at g l 5) ((bounded_pairing_numerators_at_iterated_scale o).at g l 5)
theorem bounded_frame_reduction_cover_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 6) fun F => PureShimuraBounds2.C.boundedFrameReductionCover F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.LocalCoordinateBounds.assemble_local_coordinate_estimates (F := (hxPolar^[6] F)) (local_charts_exist o) (special_point_fixing_automorphism o) (matrix_subring_algebraic_relation_property o) (etale_lifts_at_finite_points o) (local_evaluation_pullback_and_derivations o) (subring_extension_specializations_and_nullstellensatz o) (matrix_subring_chart_derivations2 o) (matrix_subring_bounded_local_data_primes o) (compatible_gauge_frame_and_group_factorization o) (semisimple_torsion_approximation o) (matrix_subring_equivariant_frame_comparison o) (exists_normalized_jet_frame o) (realized_frame_identities o) (ground_iterated_scale g 6) ((bounded_noether_norm_and_generators_at_iterated_scale o).at g l 6) ((bounded_integral_props_at_iterated_scale o).at g l 6) ((generic_derivative_bound_at_iterated_scale o).at g l 6) ((bounded_pairing_numerators_at_iterated_scale o).at g l 6) ((bounded_transform_numerators_at_iterated_scale o).at g l 6)
theorem bounded_number_field_generators_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 0 fun F => PureShimuraBounds2.C.boundedNumberFieldGenerators F :=
  fun F g l => PureShimuraBounds2.C.EffectiveBounds2.bounded_field_generators_of_growth (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem bounded_integral_kernel_statement (o : Hypotheses) : PureShimuraBounds2.K.boundedIntegralKernelStatement :=
  PureShimuraBounds2.K.AuxiliaryGaloisFields.bounded_integral_kernel_holds (k_algebraic_height_properties o)
theorem dominates_ackermann_at_level_thirty_one_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.J.DominatesAckIterates 31 F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.J.iterate99_dominates_ack_iterates (ground_iterated_scale g 0)
theorem uniform_factorial_localization_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 1 fun F => PureShimuraBounds2.C.uniformFactorialLocalization F :=
  fun F g l => PureShimuraBounds2.baseError.exists_poly_derivation_extends (F := (hxPolar^[1] F)) (bounded_integral_kernel_statement o) (vanishing_ideal_minimal_prime_and_generator_bounds o) (k_bounded_primitive_element o) ((dominates_ackermann_at_level_thirty_one_at_iterated_scale o).at g l 1)
theorem effective_etale_chart_lifting_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.C.effectiveEtaleChartLifting F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.BoxRow.effective_etale_lifting_of_growth (vanishing_ideal_minimal_prime_and_generator_bounds o) (complex_automorphism_extension_and_independent_tuples o) (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem effective_arithmetic_model_existence_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 7) fun F => PureShimuraBounds2.C.effectiveArithmeticModelExistence F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.matrixSubring2.EtaleSubringBounds.N.assembled_bound_of_inputs (F := (hxPolar^[7] F)) (ground_iterated_scale g 7) (subring_extension_specializations_and_nullstellensatz o) ((bounded_frame_reduction_cover_at_iterated_scale o).at g l 7) ((bounded_number_field_generators_at_iterated_scale o).at g l 7) ((uniform_factorial_localization_at_iterated_scale o).at g l 7) ((effective_etale_chart_lifting_at_iterated_scale o).at g l 7)
theorem bounded_global_chart_cover_with_reduction_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 804) fun F => PureShimuraBounds2.M.BoundedGlobalChartCoverWithReduction F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.graded_family_of_auxiliary_results (F := (hxPolar^[804] F)) (S := S) (extend_lie_point_morphisms o) (extend_lie_algebraic_integer_galois o) (admissible_family_cover_lift_bounds o) (admissible_family_valuation_and_curve_bounds o) (admissible_family_fn_bounded o) (extend_lie_growth_statement o) (unit_preserving_translation_of_common_translates o) (exists_lift_bounded_of_share_channel o) (extend_lie_inertia_finiteness o) (frobenius_good_point_statement o) (reduction_specs_kummer_inertia_root_generation o) (reduction_specs_vanishing_criterion o) (reduction_specs_model_projection_properties o) (mod_p_total_v_gram o) (descent_bounded_weight_eigenbasis o) (extend_lie_renaming_away_transfer o) (extend_lie_form_characterization o) (extend_lie_first_aux_index o) (etale_reduction_and_chart_transfer_of_hypotheses o) (invariant_integrality_at_primes o) (bounded_chart_family_existence o) (ground_iterated_scale g 804) (exists_level_three_equivariant_galois_lift o S) ((scheme_level_good_reduction_and_hecke_bounds o S n).at g l 804) ((good_reduction_outside_model_bound_at_iterated_scale o).at g l 804) ((coprime_similitude_zpowers_spec_at_iterated_scale o S n).at g l 804) ((special_point_galois_triviality_at_iterated_scale o S n).at g l 804) ((model_valuation_upper_spec_at_iterated_scale o).at g l 804) ((level_three_transport_index_bounds_at_iterated_scale o S n).at g l 804) ((bounded_domain_plane_norm_at_iterated_scale o S n).at g l 804) ((bounded_compatible_graded_lie_data_at_iterated_scale o).at g l 804) ((bounded_domain_model_condition_at_iterated_scale o S n).at g l 804) ((effective_arithmetic_model_existence_at_iterated_scale o).at g l 804)
theorem etale_chart_lifting_statement (o : Hypotheses) : PureShimura2.IsPrimrecBoundedIndex.EtaleChartLiftingStatement :=
  PureShimura2.IsPrimrecBoundedIndex.etaleChartLifting_holds
theorem finite_etale_section_lift (o : Hypotheses) : PureShimura2.IsPrimrecBoundedIndex.AnalyticCurveStatement :=
  PureShimura2.IsPrimrecBoundedIndex.filteredWindow
theorem etale_chart_unique_lift_input (o : Hypotheses) : PureShimura2.HeightCountStatement.etaleChartUniqueLiftInput :=
  PureShimura2.HeightCountStatement.IsRelated2.etale_chart_unique_lift
theorem residue_etale_jacobian_selection (o : Hypotheses) : PureShimura2.HeightCountStatement.residueEtaleJacobianSelection :=
  PureShimura2.HeightCountStatement.IsRelated2.exists_symmetric_section
theorem isogenies_equal_of_equal_frame_action (o : Hypotheses) : PureShimura2.HeightCountStatement.congruenceInvariantFrameRigidity :=
  PureShimura2.HeightCountStatement.congruence_invariant_frame_rigidity
theorem frame_transport_under_level_three_action (o : Hypotheses) : PureShimura2.HeightCountStatement.frameRelationCongruenceInvariance :=
  PureShimura2.HeightCountStatement.frame_relation_congruence_invariance
theorem galois_compatible_isogeny_intertwining (o : Hypotheses) : PureShimura2.HeightCountStatement.AdaptedValuationEstimates :=
  PureShimuraBounds2.M.CoordPolynomial.adapted_estimates_variant (zero_free_region_and_frobenius_prime_inputs o)
theorem integral_homogeneous_descent (o : Hypotheses) : PureShimura2.HeightCountStatement.integralHomogeneousDescent :=
  PureShimura2.HeightCountStatement.integral_homogeneous_descent_direct
theorem induced_hom_family_exists (o : Hypotheses) : PureShimura2.HeightCountStatement.InducedHomFamilyExists :=
  PureShimuraBounds2.M.CoordPolynomial.combined_lattice_statement
theorem bounded_torus_polynomial_generator_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedTorusPolynomialGenerator F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.AlgebraicCoordinateCalculus.sector_and_auxiliary_inputs (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem frob_hodge_frame_divisibility_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.M.FrobHodgeFrameDivisibility F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.HeightCountStatement.key_dichotomy (ℱ := (hxPolar^[1] F)) (ground_iterated_scale g 1) (fixing_endomorphism_properties o) ((bounded_spanning_set_comparison_at_iterated_scale o).at g l 1) ((poly_zero_and_eigenvalue_bounds_at_iterated_scale o).at g l 1) ((bounded_torus_polynomial_generator_at_iterated_scale o).at g l 1)
theorem exists_frob_frame_operator_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 5) fun F => PureShimuraBounds2.M.ExistsFrobFrameOperator F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.HeightCountStatement.N.effective_frob_reduction_assembly (ℱ := (hxPolar^[5] F)) (S := S) (ground_iterated_scale g 5) (etale_chart_lifting_statement o) (finite_etale_section_lift o) (frobenius_good_point_statement o) (etale_chart_unique_lift_input o) (residue_etale_jacobian_selection o) (isogenies_equal_of_equal_frame_action o) (frame_transport_under_level_three_action o) (galois_compatible_isogeny_intertwining o) (integral_homogeneous_descent o) (induced_hom_family_exists o) ((frame_model_chart_reduction_bridge o S n).at g l 5) ((frob_hodge_frame_divisibility_at_iterated_scale o).at g l 5)
theorem global_chart_cover_with_rank_presentations_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 805) fun F => PureShimuraBounds2.X.DefiningMatrixHeightBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.defining_matrix_height_bound_assembly (F := (hxPolar^[805] F)) (S := S) (descent_bounded_weight_eigenbasis o) (ground_iterated_scale g 805) ((scheme_level_theta_coord_model o S n).at g l 805) ((frame_model_chart_reduction_bridge o S n).at g l 805) ((exists_prime_and_admissible_reduction_split_at_iterated_scale o S n).at g l 805) ((level3_frobenius_compatibility_at_iterated_scale o S n).at g l 805) ((bounded_global_chart_cover_with_reduction_at_iterated_scale o S n).at g l 805) ((exists_frob_frame_operator_at_iterated_scale o S n).at g l 805)
theorem has_uniform_reduction_data_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 806) fun F => PureShimuraBounds2.QuantitativeReduction.hasUniformReductionData F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.QuantitativeReduction.BoundedMatrixModels.norm_sq_variation_bounds (F := (hxPolar^[806] F)) (S := S) (local_padic_frobenius_ring_properties o) (algebraic_lie_isomorphism_from_weighted_data o) (ground_iterated_scale g 806) ((of_groundRelation n).at g l 806) ((bounded_tori_and_reduction_at_iterated_scale o).at g l 806) ((global_chart_cover_with_rank_presentations_at_iterated_scale o S n).at g l 806) ((scheme_level_good_reduction_and_hecke_bounds o S n).at g l 806)
theorem uniform_representation_data_transfer_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.X.uniformPeriodModelSizeTransfer F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.J.iterate99_bound_of_integrality (F := (hxPolar^[4] F)) (ground_iterated_scale g 4) ((bounded_tori_and_reduction_at_iterated_scale o).at g l 4) ((positive_representation_trace_bounds_at_iterated_scale o).at g l 4)
theorem zero_locus_component_degree_bound (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.FiniteDegreeClosureCardBound :=
  FinitenessBranchBridge.point_stabilizer_descent_input (zero_free_region_and_frobenius_prime_inputs o)
theorem subvariety_union_hcontrol_sum (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.ThetaAdditionFormula :=
  FinitenessBranchBridge.point_stabilizer_descent_aux (zero_free_region_and_frobenius_prime_inputs o)
theorem graded_algebra_degree_and_linear_dependence (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.BoundedDegreeAlgebraicRelations :=
  FinitenessBranchBridge.stabilizers_rational (zero_free_region_and_frobenius_prime_inputs o)
theorem exists_homogeneously_dense_coordinate_projection (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.InducedHomFamilyExists :=
  FinitenessBranchBridge.stabilizer_induced_hom_family (zero_free_region_and_frobenius_prime_inputs o)
theorem explicit_stabilizer_constants (o : Hypotheses) : PureShimuraBounds2.EffectiveStabilizerBounds.explicitStabilizerConstants :=
  PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers.effective_stabilizer_bounds_assembly (projective_theta_image_invariance2 o) (chart_bound_scale o) (zero_locus_component_degree_bound o) (subvariety_union_hcontrol_sum o) (graded_algebra_degree_and_linear_dependence o) (exists_homogeneously_dense_coordinate_projection o) (theta_base_existence o) (theta_algebraicity_from_torsion o) (polynomial_perturbation_bounds o) (frame_product_expansion_norm_bounds o) (defining_ideals_and_dimension_in_imported_models o)
theorem siegel_kernel_span_bound (o : Hypotheses) : PureShimura2.W.siegelKernelSpanBound :=
  FinitenessBranchBridge.witness_bound_aux (zero_free_region_and_frobenius_prime_inputs o)
theorem modular_form_space_axioms (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.ModularFormSpaceAxioms :=
  FinitenessBranchBridge.three_term_stabilizer_input (zero_free_region_and_frobenius_prime_inputs o)
theorem double_cover_with_small_boundary (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.DoubleCoverWithSmallBoundary S :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.explicit_elimination_assembly (projective_theta_image_invariance2 o) (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (siegel_kernel_span_bound o) (modular_form_space_axioms o) S
theorem auxiliary_dimension_witness_bound (o : Hypotheses) : PureShimuraBounds2.EffectiveStabilizerBounds.AuxiliaryDimensionWitnessBound :=
  PureShimura2.LinearGroup.HeightBoundedSubspaces.twisted_torsion_fiber_bound
theorem reduction_stabilizer_bound (o : Hypotheses) : PureShimuraBounds2.EffectiveStabilizerBounds.reductionStabilizerBound :=
  PureShimura2.GeometricPointStabilizers.bigN.small_nonvanishing_point_exists
theorem integral_vector_bounds_from_definability (o : Hypotheses) : PureShimuraBounds2.Ackermann2.IntegralVectorBoundsFromDefinability :=
  PureShimuraBounds2.Ackermann2.PolynomialGrowthEstimates.uniform_integral_vector_bound
theorem definable_basic_sets_at_period_points_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.DefinableBasicSetsAtPeriodPoints F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.auxiliaryBound_scale (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem uniform_integral_vector_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.EffectiveBounds3.uniformIntegralVectorBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (integral_vector_bounds_from_definability o) (hxPolar^[1] F) (ground_iterated_scale g 1) ((definable_basic_sets_at_period_points_at_iterated_scale o).at g l 1)
theorem uniform_theta_chart_analytic_bounds_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 10) fun F => PureShimuraBounds2.ValuationMatrixBounds.UniformThetaChartAnalyticBounds F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3.jacobianBound_scale (defining_matrix_height_bound3 o) (F := (hxPolar^[10] F)) (S := S) (ground_iterated_scale g 10) ((scheme_level_unit_jacobian_minor o S n).at g l 10) ((scheme_level_frame_determinant_bounds o S n).at g l 10) ((scheme_level_dimension_ultraproduct o S n).at g l 10) ((charts_exist_and_bounded_at_iterated_scale o).at g l 10) ((quadratic_form_growth_at_period_points_at_iterated_scale o).at g l 10)
theorem uniform_separating_forms_bound_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 11) fun F => PureShimuraBounds2.EffectiveBounds3.UniformSeparatingFormsBound S F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveBounds3.uniform_stabilizer_witness_bound (complex_automorphism_extension_and_independent_tuples o) (polynomial_perturbation_bounds o) (explicit_stabilizer_constants o) (core_uniform_point_stabilizer_bound o) (auxiliary_dimension_witness_bound o) (reduction_stabilizer_bound o) (exists_bounded_stabilizer_constant o) (F := (hxPolar^[11] F)) (S := S) (ground_iterated_scale g 11) ((of_groundRelation n).at g l 11) ((coordinate_growth_bounds_at_iterated_scale o).at g l 11) ((charts_exist_and_bounded_at_iterated_scale o).at g l 11) ((quadratic_form_growth_at_period_points_at_iterated_scale o).at g l 11) ((uniform_integral_vector_bound_at_iterated_scale o).at g l 11) ((scheme_level_growth_prop o S n).at g l 11) ((uniform_theta_chart_analytic_bounds_at_iterated_scale o S n).at g l 11)
theorem theta_comparison_of_bounded_reps (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.thetaComparisonOfDegreeBounds S :=
  PureShimuraBounds2.EffectiveStabilizerBounds.seq2 (sample_domain_and_coordinate_expansion o) S
theorem theta_witness_bounds_of_comparison (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.consequencesOfThetaComparison S :=
  PureShimuraBounds2.EffectiveStabilizerBounds.derive_theta_comparison_consequences (chart_bound_scale o) S
theorem uniform_dimension_witness_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 0) fun F => PureShimuraBounds2.X.uniformDimensionWitnessBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.WeightedTensor.model_bridge_growth_bound (sample_domain_and_coordinate_expansion o) (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem derivation_extends (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.derivationExtends :=
  FinitenessBranchBridge.valuation_chart_input (zero_free_region_and_frobenius_prime_inputs o)
theorem chart_ball_jacobian_det_bound (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.ChartBallJacobianDetBound :=
  FinitenessBranchBridge.finiteness_base_input (zero_free_region_and_frobenius_prime_inputs o)
theorem zero_tube_volume_bound (o : Hypotheses) : PureShimura2.W.zeroTubeVolumeBound :=
  FinitenessBranchBridge.w_comparison_input (zero_free_region_and_frobenius_prime_inputs o)
theorem covering_map_of_local_compact_orbit_representatives (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.PeriodRepresentationOfChartBounds :=
  FinitenessBranchBridge.period_repr_of_chart_bounds (zero_free_region_and_frobenius_prime_inputs o)
theorem dense_transverse_linear_maps (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.DenseTransverseLinearMaps :=
  FinitenessBranchBridge.valuation_period_input (zero_free_region_and_frobenius_prime_inputs o)
theorem scaled_orbit_set_from_spanning_sections (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.SubdataAndModularForms.thetaFrameFromSpanningSections S :=
  FinitenessBranchBridge.pow_div_scheme_input (zero_free_region_and_frobenius_prime_inputs o) S
theorem equivariant_pullback_local_powers_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.W.RationalImageAndCanonicalHeightBound S :=
  FinitenessBranchBridge.w_scheme_input (zero_free_region_and_frobenius_prime_inputs o) S
theorem uniform_auxiliary_coordinate_data_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) : AtIteratedScale 6 (784 + 0) fun F => PureShimuraBounds2.X.uniformAuxiliaryCoordinateData F S :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.CoreInputAssembly.scheme_bound_of_auxiliary_inputs (combined_projection_and_profile_inputs o) (prime_zero_locus_nonvanishing_dense o) (derivation_extends o) (chart_ball_jacobian_det_bound o) (equivariant_basis_change_jacobian_pullback o) (zero_tube_volume_bound o) (covering_map_of_local_compact_orbit_representatives o) (dense_transverse_linear_maps o) S (scaled_orbit_set_from_spanning_sections o S) (equivariant_pullback_local_powers_bound o S) (hxPolar^[0] F) (ground_iterated_scale g 0)
theorem stabilizer_witness_bounds_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 784) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.stabilizerWitnessBounds F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.witness_bounds_of_inputs (F := (hxPolar^[784] F)) (S := S) (theta_comparison_of_bounded_reps o S) (theta_witness_bounds_of_comparison o S) (ground_iterated_scale g 784) ((of_groundRelation n).at g l 784) ((uniform_dimension_witness_bound_at_iterated_scale o).at g l 784) ((uniform_auxiliary_coordinate_data_at_iterated_scale o S).at g l 784) ((sub_family_stable_at_iterated_scale o).at g l 784)
theorem uniform_double_cover_bound_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 785) fun F => PureShimuraBounds2.X.DoubleCoverWithSmallBoundary F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.joint_consequence_of_inputs (F := (hxPolar^[785] F)) (S := S) (explicit_stabilizer_constants o) (double_cover_with_small_boundary o S) (ground_iterated_scale g 785) ((of_groundRelation n).at g l 785) ((uniform_separating_forms_bound_at_iterated_scale o S n).at g l 785) ((stabilizer_witness_bounds_at_iterated_scale o S n).at g l 785)
theorem factorial_bound_for_modular_nonmembership (o : Hypotheses) : PureShimuraBounds2.EffectiveBounds3.factorialSpanModulusBound :=
  PureShimuraBounds2.EffectiveBounds3.IntegralSpansAndAdjointDegrees.tailWittPolynomial
theorem degree_bound_for_generic_spectrum_polynomial (o : Hypotheses) : PureShimuraBounds2.EffectiveBounds3.adjointPolynomialDegreeBound :=
  PureShimuraBounds2.EffectiveBounds3.IntegralSpansAndAdjointDegrees.adjoint_polynomial_degree_bound
theorem root_decomposition_exists (o : Hypotheses) : PureShimura2.EffectiveLieBound.ComponentProjectionExists :=
  FinitenessBranchBridge.padic_valuation_base (zero_free_region_and_frobenius_prime_inputs o)
theorem projection_stabilizer_bound (o : Hypotheses) : PureShimuraBounds2.EffectiveStabilizerBounds.projectionStabilizerBound :=
  PureShimura2.GeometricPointStabilizers.SpectrumMaximizingElements.explicit_spectrum_assembly (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (lie_domain_transport_by_isomorphism o) (root_decomposition_exists o)
theorem root_mem_lie_subalgebra_of_integral_span (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.SubgroupClosureAndRationality :=
  FinitenessBranchBridge.subgroup_closure_rationality (zero_free_region_and_frobenius_prime_inputs o)
theorem residue_power_lifting2 (o : Hypotheses) : PureShimura2.PadicLevelBounds.ResiduePowerLifting :=
  FinitenessBranchBridge.residue_power_lifting2 (zero_free_region_and_frobenius_prime_inputs o)
theorem arithmetic_group_facts (o : Hypotheses) : PureShimura2.PadicLevelBounds.arithmeticGroupFacts :=
  FinitenessBranchBridge.projection_bounds_lift (zero_free_region_and_frobenius_prime_inputs o)
theorem simple_domain_stabilizer_bound (o : Hypotheses) : PureShimuraBounds2.EffectiveStabilizerBounds.simpleDomainStabilizerBound :=
  PureShimura2.PadicLevelBounds.CellAssignment.effective_stabilizer_core_bound (root_mem_lie_subalgebra_of_integral_span o) (residue_power_lifting2 o) (arithmetic_group_facts o)
theorem modular_form_pullback (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.ModularFormPullback :=
  FinitenessBranchBridge.point_stabilizer_base_input (zero_free_region_and_frobenius_prime_inputs o)
theorem uniform_restricted_stabilizer_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.uniformRestrictedStabilizerBound S :=
  PureShimura2.GeometricPointStabilizers.PullbackFixedSpaces.effective_stabilizer_scheme_bound (projective_theta_image_invariance2 o) (chart_bound_scale o) (theta_base_existence o) (theta_algebraicity_from_torsion o) (frame_product_expansion_norm_bounds o) (defining_ideals_and_dimension_in_imported_models o) (modular_form_pullback o) (zero_locus_component_degree_bound o) S
theorem uniform_projection_and_span_exponent_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound :=
  PureShimura2.LinearGroup.HeightBoundedSubspaces.integral_descent_of_height_bounds
theorem stabilizer_frame_step_four (o : Hypotheses) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.mainStatement F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.hDist7 (F := (hxPolar^[4] F)) (uniform_projection_and_span_exponent_bound o) (exists_bounded_stabilizer_constant o) (auxiliary_dimension_witness_bound o) (reduction_stabilizer_bound o) (core_uniform_point_stabilizer_bound o) (ground_iterated_scale g 4) ((uniform_reduction_family_bound_at_iterated_scale o).at g l 4) ((uniform_integral_vector_bound_at_iterated_scale o).at g l 4)
theorem exists_family_of_theta_data (o : Hypotheses) : ZilberPinkReduction.ThetaFamiliesExistForAllData :=
  FinitenessBranchBridge.rank_structure (zero_free_region_and_frobenius_prime_inputs o)
theorem uniform_restricted_stabilizer_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 784) fun F => PureShimuraBounds2.X.uniformRestrictedStabilizerBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => Nonempty.elim (exists_family_of_theta_data o) fun S => PureShimuraBounds2.EffectiveStabilizerBounds.uniform_bound_of_inputs (F := (hxPolar^[784] F)) (S := S) (complex_automorphism_extension_and_independent_tuples o) (factorial_bound_for_modular_nonmembership o) (degree_bound_for_generic_spectrum_polynomial o) (projection_stabilizer_bound o) (simple_domain_stabilizer_bound o) (uniform_restricted_stabilizer_bound o S) (ground_iterated_scale g 784) ((stabilizer_frame_step_four o).at g l 784) ((uniform_auxiliary_coordinate_data_at_iterated_scale o S).at g l 784)
theorem uniform_theta_transport_bound_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 785 fun F => PureShimuraBounds2.X.uniformThetaTransportBound F S :=
  fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.hkBound7 (F := (hxPolar^[785] F)) (S := S) ((stabilizer_witness_bounds_at_iterated_scale o S n).at g l 785)
theorem uniform_prime_reduction_witness_bound_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 807) fun F => PureShimuraBounds2.X.UniformPrimeReductionWitnessBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.QuantitativeReduction.iterated_reduction_of_segment_bounds (bounded_reduction_witnesses_from_frobenius o) (zeta_and_frobenius_bounds o) (absolute_constants_bounded_at_large_scale o) (F := (hxPolar^[807] F)) (S := S) (ground_iterated_scale g 807) (PureShimuraBounds2.J.hMulBound7.at g l 807) ((of_groundRelation n).at g l 807) ((has_uniform_reduction_data_at_iterated_scale o S n).at g l 807) ((uniform_representation_data_transfer_at_iterated_scale o).at g l 807) ((uniform_double_cover_bound_at_iterated_scale o S n).at g l 807) ((uniform_restricted_stabilizer_bound_at_iterated_scale o).at g l 807) ((uniform_theta_transport_bound_at_iterated_scale o S n).at g l 807) ((galois_equiv_theta_ratios_at_iterated_scale o S n).at g l 807)
theorem parameter_bounds_setup_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 808 fun F => PureShimuraBounds2.X.transfersDomainBound F S :=
  fun F g l => PureShimuraBounds2.J.transfers_domain_bound (F := (hxPolar^[808] F)) (S := S) (uniform_prime_for_subspace_points o) (ground_iterated_scale g 808) ((of_groundRelation n).at g l 808) ((frame_x_effective_conductor_inertia_bound o S n).at g l 808) ((uniform_prime_reduction_witness_bound_at_iterated_scale o S n).at g l 808)
theorem padic_frobenius_lift_exists (o : Hypotheses) : PureShimura2.PadicFrobeniusLift.CoordinateDenominatorBound :=
  FinitenessBranchBridge.bridge_domain_consequence (zero_free_region_and_frobenius_prime_inputs o)
theorem effective_conductor_inertia_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound :=
  FinitenessBranchBridge.effective_conductor_inertia_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem torus_decomposition_facts (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.TorusDecompositionFacts :=
  FinitenessBranchBridge.three_term_base_input (zero_free_region_and_frobenius_prime_inputs o)
theorem exists_rational_sl_two_frame_of_cell_projection (o : Hypotheses) : PureShimura2.LinearGroup.HeightSizeComparisons :=
  FinitenessBranchBridge.height_size_comparison (zero_free_region_and_frobenius_prime_inputs o)
theorem period_witness_bound_from_factorizations (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.PeriodWitnessBoundFromFactorizations S :=
  PureShimuraBounds2.EffectiveStabilizerBounds.assemble_reconstruction_input (torus_decomposition_facts o) (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (minimal_lie_domain_properties o) (lie_domain_transport_by_isomorphism o) (integral_scaling_height_bound2 o) (galois_correspondence_inv_and_level_equivariance o) (aux_generator_field o) (minimal_lie_domain_galois_transport o) (paired_coordinates_cut_out_by_torsion o) (paired_correspondences_of_theta_families o) (bounded_symplectic_diagonalization3 o) (exists_rational_sl_two_frame_of_cell_projection o) (valuation_matrix_bounds3 o) S
theorem bounded_embedding_without_period_rep_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 5 fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedEmbeddingWithoutPeriodRep F :=
  fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.nonperiodic_case_of_period_bounds (F := (hxPolar^[5] F)) ((period_representation_bounds_at_iterated_scale o).at g l 5)
theorem bounded_factorization_on_minimal_spaces_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (1 + 5) fun F => PureShimuraBounds2.EffectiveBounds3.boundedFactorizationOnMinimalSpaces F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveBounds3.DomainPointBounds.copyIndex (F := (hxPolar^[5] F)) (ground_iterated_scale g 5) ((linear_system_height_bound_at_iterated_scale o).at g l 5) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (minimal_lie_domain_properties o) (bounded_symplectic_diagonalization3 o) (hermitian_points_have_domain_lifts o) ((bounded_irreducible_decomp_central_kernel_at_iterated_scale o).at g l 5) ((bounded_embedding_without_period_rep_at_iterated_scale o).at g l 5) ((rational_subspace_height_bounds_at_iterated_scale o).at g l 5)
theorem homomorphism_bound_from_theta_pairs (o : Hypotheses) : PureShimuraBounds2.Ackermann2.homomorphismBoundFromThetaPairs :=
  PureShimura2.Top.KernelBound.homogeneous_trans
theorem uniform_homomorphism_bound_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 0) fun F => PureShimuraBounds2.Ackermann2.UniformHomomorphismBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (homomorphism_bound_from_theta_pairs o) (integral_descent_theta_lift o) (hxPolar^[0] F) S (ground_iterated_scale g 0) ((of_groundRelation n).at g l 0)
theorem left_ker_transport_along_center (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.frameTransportUnderBasisChange :=
  FinitenessBranchBridge.point_stabilizer_aux_input (zero_free_region_and_frobenius_prime_inputs o)
theorem coordinate_stabilizer_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.coordinateStabilizerBound S :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.translate_counting_assembly (projective_theta_image_invariance2 o) (polynomial_growth_subalgebra_and_slash_invariance o) (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (left_ker_transport_along_center o) S
theorem theta_correspondence_local_powers (o : Hypotheses) : PureShimura2.LinearGroup.PointMorphisms :=
  FinitenessBranchBridge.aux_generator_point_morphisms (zero_free_region_and_frobenius_prime_inputs o)
theorem intertwining_transfer_of_local_compatibility (o : Hypotheses) : PureShimura2.LinearGroup.Transfer4 :=
  FinitenessBranchBridge.aux_generator_estimate (zero_free_region_and_frobenius_prime_inputs o)
theorem ad_kernel_galois_transfer (o : Hypotheses) : PureShimura2.LinearGroup.ChartVariationExists :=
  FinitenessBranchBridge.aux_generator_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem scheme_stabilizer_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.schemeStabilizerBound S :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.explicit_counting_assembly (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (minimal_lie_domain_properties o) (lie_domain_transport_by_isomorphism o) (algebraic_integer_galois2 o) (galois_correspondence_inv_and_level_equivariance o) (theta_correspondence_local_powers o) (minimal_lie_domain_galois_transport o) (self_correspondence_preserves_minimal_lie o) (bounded_symplectic_diagonalization3 o) (intertwining_transfer_of_local_compatibility o) (paired_correspondences_of_theta_families o) (ad_kernel_galois_transfer o) (valuation_matrix_bounds3 o) S
theorem theta_difference_locally_surjective (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.LevelSubgroupEtaleReduction :=
  FinitenessBranchBridge.point_stabilizer_structure_input (zero_free_region_and_frobenius_prime_inputs o)
theorem combined_stabilizer_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.combinedStabilizerBound S :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.explicit_local_expansion_assembly (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (holomorphic_function_axioms o) (theta_difference_locally_surjective o) S
theorem uniform_combined_stabilizer_witness_bound_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 786) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.UniformCombinedStabilizerWitnessBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.combined_witness_bounds (F := (hxPolar^[786] F)) (S := S) (explicit_stabilizer_constants o) (coordinate_stabilizer_bound o S) (scheme_stabilizer_bound o S) (combined_stabilizer_bound o S) (ground_iterated_scale g 786) ((of_groundRelation n).at g l 786) ((stabilizer_frame_step_four o).at g l 786) ((uniform_auxiliary_coordinate_data_at_iterated_scale o S).at g l 786) ((uniform_double_cover_bound_at_iterated_scale o S n).at g l 786)
theorem framework_implies_tower_bounds (o : Hypotheses) : PureShimuraBounds2.Setup6.frameworkImpliesTowerBounds :=
  PureShimuraBounds2.Setup6.combined_trace_descent_consequences
theorem quadratic_projection_bound (o : Hypotheses) : PureShimura2.QuadraticProjectionBound :=
  FinitenessBranchBridge.quadratic_projection_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem polynomial_bounds_for_projection_and_subspace_operations (o : Hypotheses) : PureShimura2.LinearGroup.BlockStatementFamily :=
  FinitenessBranchBridge.aux_generator_comparison (zero_free_region_and_frobenius_prime_inputs o)
theorem exists_bounded_single_tower_constant (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.Setup6.SingleTowerConstantBound S :=
  ((framework_implies_tower_bounds o) (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (minimal_lie_domain_properties o) (lie_domain_transport_by_isomorphism o) (adapted_polynomial_basis2 o) (quadratic_projection_bound o) (polynomial_bounds_for_projection_and_subspace_operations o) (padic_frobenius_lift_exists o) (effective_conductor_inertia_bound o) (exists_bounded_stabilizer_constant o) S (scheme_padic_comparison o S) (scheme_binary_valuation o S) (torus_decomposition_facts o)).1
theorem uniform_killing_projection_exponent_bound_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 808) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.UniformKillingProjectionExponentBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.derive_uniform_subspace_bound (F := (hxPolar^[808] F)) (S := S) (absolute_constants_bounded_at_large_scale o) (exists_bounded_single_tower_constant o S) (ground_iterated_scale g 808) ((parameter_bounds_setup_at_iterated_scale o S n).at g l 808)
theorem paired_subspace_witness_from_tower_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.PairedSubspaceWitnessFromTowerBounds S :=
  PureShimuraBounds2.EffectiveStabilizerBounds.derive_paired_subspace_bound (field_degree_bound_from_finite_galois_orbit o) (level_membership_and_equivariance_of_automorphisms o) (energy_valuation_bounds o) (minimal_lie_domain_properties o) (algebraic_integer_galois2 o) (galois_correspondence_inv_and_level_equivariance o) (valuation_matrix_bounds3 o) (stabilizer_fixes_centralizer_mod_level o) (self_correspondence_preserves_minimal_lie o) (correspondence_commutes_with_centralizer o) S
theorem uniform_point_stabilizer_bound (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.uniformPointStabilizerBound :=
  FinitenessBranchBridge.point_stabilizer_common_input (zero_free_region_and_frobenius_prime_inputs o)
theorem left_ker_subgroup_index_bound (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.ChartPointLiftsAlongMorphism :=
  FinitenessBranchBridge.three_term_aux_input (zero_free_region_and_frobenius_prime_inputs o)
theorem uniform_paired_domain_bound_at_iterated_scale (o : Hypotheses) : AtIteratedScale 8 (2 + 784) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.uniformPairedDomainBound F :=
  .intStep 2 (fun G => (hxPolar (hxPolar G))) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => Nonempty.elim (exists_family_of_theta_data o) fun S => PureShimuraBounds2.EffectiveStabilizerBounds.paired_domain_bound_of_theta_data (F := (hxPolar^[784] F)) (S := S) (torus_decomposition_facts o) (uniform_point_stabilizer_bound o) (approx_padic_nilpotent_exp o) (minimal_lie_domain_properties o) (complex_automorphism_extension_and_independent_tuples o) (projective_theta_image_invariance2 o) (left_ker_subgroup_index_bound o) (modular_form_space_axioms o) (explicit_stabilizer_constants o) (ground_iterated_scale g 784) (PureShimuraBounds2.J.hMulBound7.at g l 784) ((stabilizer_frame_step_four o).at g l 784) ((uniform_auxiliary_coordinate_data_at_iterated_scale o S).at g l 784)
theorem analytic_dimension_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.analyticDimensionBound S :=
  PureShimuraBounds2.EffectiveStabilizerBounds.C.derive_analytic_dimension_bound (complex_automorphism_extension_and_independent_tuples o) (projective_theta_image_invariance2 o) (hermitian_kernel_and_chart_properties o) (chart_bound_scale o) (local_weak_special_charts o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) S
theorem valuation_decay_exponent_bound (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.ValuationDecayExponentBound :=
  FinitenessBranchBridge.periodic_set_base_input (zero_free_region_and_frobenius_prime_inputs o)
theorem adapted_point_transfer_by_galois_compatibility (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.AdaptedPointTransferByGaloisCompatibility :=
  FinitenessBranchBridge.periodic_set_aux_input (zero_free_region_and_frobenius_prime_inputs o)
theorem conjugate_modular_form_transfer (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.ConjugateModularFormTransfer :=
  FinitenessBranchBridge.periodic_set_structure_input (zero_free_region_and_frobenius_prime_inputs o)
theorem automorphic_form_integral_descent (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.integralHomogeneousDescent :=
  FinitenessBranchBridge.periodic_set_common_input (zero_free_region_and_frobenius_prime_inputs o)
theorem approx_closure_conjugate_preimage (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.transferAcrossDomain :=
  FinitenessBranchBridge.periodic_set_data (zero_free_region_and_frobenius_prime_inputs o)
theorem integral_relation_pullback_via_chart_witness (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.FaithfulEmbeddingsFromColumns :=
  FinitenessBranchBridge.periodic_set_atom_input (zero_free_region_and_frobenius_prime_inputs o)
theorem indexed_scheme_stabilizer_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.indexedSchemeStabilizerBound S :=
  PureShimuraBounds2.EffectiveStabilizerBounds.C.derive_indexed_scheme_bound (valuation_decay_exponent_bound o) (adapted_point_transfer_by_galois_compatibility o) (conjugate_modular_form_transfer o) (automorphic_form_integral_descent o) (approx_closure_conjugate_preimage o) (integral_relation_pullback_via_chart_witness o) S
theorem numerical_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (784 + 0) fun F => PureShimuraBounds2.X.NumericalBounds F :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((PureShimuraBounds2.CoreInputAssembly.w0 (combined_projection_and_profile_inputs o) (hxPolar^[0] F) (ground_iterated_scale g 0)).2).1
theorem x_aux_frame_784 (o : Hypotheses) : AtIteratedScale 6 (784 + 0) fun F => PureShimuraBounds2.X.RankStatement F :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (PureShimuraBounds2.CoreInputAssembly.w0 (combined_projection_and_profile_inputs o) (hxPolar^[0] F) (ground_iterated_scale g 0)).1
theorem uniform_auxiliary_chart_bounds_at_iterated_scale (o : Hypotheses) : AtIteratedScale 6 (784 + 0) fun F => PureShimuraBounds2.X.uniformAuxiliaryChartBounds F :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((PureShimuraBounds2.CoreInputAssembly.w0 (combined_projection_and_profile_inputs o) (hxPolar^[0] F) (ground_iterated_scale g 0)).2).2
theorem indexed_scheme_stabilizer_witness_bound_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 785) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.IndexedSchemeStabilizerWitnessBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.derive_indexed_scheme_bound (F := (hxPolar^[785] F)) (S := S) (analytic_dimension_bound o S) (indexed_scheme_stabilizer_bound o S) (ground_iterated_scale g 785) ((numerical_bounds_at_iterated_scale o).at g l 785) ((x_aux_frame_784 o).at g l 785) ((uniform_auxiliary_chart_bounds_at_iterated_scale o).at g l 785) ((stabilizer_witness_bounds_at_iterated_scale o S n).at g l 785)
theorem first_joint_witness_of_stabilizer_and_support (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.FirstJointWitnessFromStabilizerAndSupport S :=
  PureShimura2.GeometricPointStabilizers.linear_descent_of_trivial_torsion_fiber3 S
theorem bounded_field_point_existence_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 1) fun F => PureShimuraBounds2.EffectiveBounds3.boundedFieldPointExistence S F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.bounded_field_point_existence (F := (hxPolar^[1] F)) (S := S) (ground_iterated_scale g 1) ((of_groundRelation n).at g l 1) ((generic_bounded_point_at_iterated_scale o).at g l 1)
theorem uniform_first_joint_witness_bound_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 787) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.UniformFirstJointWitnessBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.first_joint_of_inputs (F := (hxPolar^[787] F)) (S := S) (auxiliary_dimension_witness_bound o) (first_joint_witness_of_stabilizer_and_support o S) (ground_iterated_scale g 787) ((stabilizer_frame_step_four o).at g l 787) ((uniform_combined_stabilizer_witness_bound_at_iterated_scale o S n).at g l 787) ((bounded_field_point_existence_at_iterated_scale o S n).at g l 787)
theorem exists_bounded_paired_tower_constant (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.Setup6.PairedTowerConstantBound S :=
  ((framework_implies_tower_bounds o) (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (minimal_lie_domain_properties o) (lie_domain_transport_by_isomorphism o) (adapted_polynomial_basis2 o) (quadratic_projection_bound o) (polynomial_bounds_for_projection_and_subspace_operations o) (padic_frobenius_lift_exists o) (effective_conductor_inertia_bound o) (exists_bounded_stabilizer_constant o) S (scheme_padic_comparison o S) (scheme_binary_valuation o S) (torus_decomposition_facts o)).2
theorem uniform_indexed_paired_tower_bound_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 808) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.UniformIndexedPairedTowerBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.derive_indexed_subspace_pair_bound (F := (hxPolar^[808] F)) (S := S) (absolute_constants_bounded_at_large_scale o) (exists_bounded_paired_tower_constant o S) (ground_iterated_scale g 808) ((parameter_bounds_setup_at_iterated_scale o S n).at g l 808) ((stabilizer_frame_step_four o).at g l 808)
theorem uniform_paired_subspace_bound_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 809) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.uniformPairedSubspaceBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.derive_uniform_paired_subspace_bound (F := (hxPolar^[809] F)) (S := S) (paired_subspace_witness_from_tower_bounds o S) (ground_iterated_scale g 809) ((uniform_paired_domain_bound_at_iterated_scale o).at g l 809) ((indexed_scheme_stabilizer_witness_bound_at_iterated_scale o S n).at g l 809) ((uniform_first_joint_witness_bound_at_iterated_scale o S n).at g l 809) ((uniform_indexed_paired_tower_bound_at_iterated_scale o S n).at g l 809)
theorem uniform_period_witness_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 810) fun F => PureShimuraBounds2.X.uniformPeriodWitnessBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.derive_uniform_period_witness_bound (F := (hxPolar^[810] F)) (S := S) (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (period_witness_bound_from_factorizations o S) (ground_iterated_scale g 810) ((bounded_factorization_on_minimal_spaces_at_iterated_scale o).at g l 810) ((rational_subspace_height_bounds_at_iterated_scale o).at g l 810) ((stabilizer_frame_step_four o).at g l 810) ((uniform_homomorphism_bound_at_iterated_scale o S n).at g l 810) ((uniform_combined_stabilizer_witness_bound_at_iterated_scale o S n).at g l 810) ((uniform_killing_projection_exponent_bound_at_iterated_scale o S n).at g l 810) ((uniform_paired_subspace_bound_at_iterated_scale o S n).at g l 810)
theorem uniform_auxiliary_constants_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 811) fun F => PureShimuraBounds2.X.uniformPeriodConsequence F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.uniform_period_consequence2 (F := (hxPolar^[811] F)) (S := S) (padic_frobenius_lift_exists o) (effective_conductor_inertia_bound o) (absolute_constants_bounded_at_large_scale o) (ground_iterated_scale g 811) ((of_groundRelation n).at g l 811) ((uniform_period_witness_bound o S n).at g l 811)
theorem open_set_constant_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 812) fun F => PureShimuraBounds2.Ackermann2.DomainConstantBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.UniformConstantBounds.exit (k_bounded_primitive_element o) (core_trace_descent_bounds o) (uniform_cell_assignment_bound o) (F := (hxPolar^[812] F)) (S := S) (siegel_and_galois_representation_inputs o S) (ground_iterated_scale g 812) ((bounded_valuation_duality_at_iterated_scale o).at g l 812) ((parameter_bounds_setup_at_iterated_scale o S n).at g l 812) ((uniform_auxiliary_constants_bound o S n).at g l 812)
theorem uniform_kernel_level_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 813) fun F => PureShimuraBounds2.uniformKernelLevelBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (integral_descent_kernel_level o) (integral_descent_bounded_product_datum o) (integral_descent_compatible_lift o) (integral_descent_theta_lift o) (hxPolar^[813] F) S (ground_iterated_scale g 813) ((of_groundRelation n).at g l 813) ((bounded_affine_subspace_lift_at_iterated_scale o).at g l 813) ((uniform_reduction_family_bound_at_iterated_scale o).at g l 813) ((open_set_constant_bound o S n).at g l 813)
theorem three_circles_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ThreeCirclesBound :=
  FinitenessBranchBridge.three_circles_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem integer_lattice_cramer_bounds (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.IntegerLatticeCramerBounds :=
  Siegel2.uniformHeightOrSubspace.integer_lattice_cramer_bounds_holds
theorem recursive_bound_spec2 (o : Hypotheses) : PureShimura2.FunctionalTranscendence.recursive_bound_spec :=
  FinitenessBranchBridge.recursive_bound_spec2 (zero_free_region_and_frobenius_prime_inputs o)
theorem maximal_fiber_locus_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.OrderDiscriminantBound :=
  FinitenessBranchBridge.uniform_height_subspace_input (zero_free_region_and_frobenius_prime_inputs o)
theorem polynomial_root_bound_and_separation (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TorsionReductionRigidity :=
  FinitenessBranchBridge.uniform_height_torsion_rigidity (zero_free_region_and_frobenius_prime_inputs o)
theorem line_restriction_poly_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.uniformDimensionWitnessBound :=
  FinitenessBranchBridge.uniform_height_subspace_aux (zero_free_region_and_frobenius_prime_inputs o)
theorem small_parameter_nonvanishing (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SmallParameterNonvanishing :=
  FinitenessBranchBridge.uniform_height_subspace_fact (zero_free_region_and_frobenius_prime_inputs o)
theorem good_slice_base_point_exists (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GoodSliceBasePointExists :=
  Siegel2.uniformHeightOrSubspace.bounded_constant_of_reduction_inputs (maximal_fiber_locus_bound o) (polynomial_root_bound_and_separation o) (line_restriction_poly_bound o) (small_parameter_nonvanishing o)
theorem segment_near_pair_chain_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ProductModelCriterion :=
  FinitenessBranchBridge.subspace_frame_bound_input (zero_free_region_and_frobenius_prime_inputs o)
theorem thickening_near_pair_chain_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.DiagonalJoinBound :=
  Siegel2.uniformHeightOrSubspace.separated_sets_step_bound (segment_near_pair_chain_bound o)
theorem induced_hom_family_exists2 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.InducedHomFamilyExists :=
  FinitenessBranchBridge.induced_hom_family_exists2 (zero_free_region_and_frobenius_prime_inputs o)
theorem graded_family_auxiliary_data (o : Hypotheses) : PureShimura2.FinitenessEstimates.GradedFamilyAuxiliaryData :=
  FinitenessBranchBridge.graded_family_auxiliary_data (zero_free_region_and_frobenius_prime_inputs o)
theorem defining_primes_and_injective_chart_derivatives (o : Hypotheses) : PureShimura2.FunctionalTranscendence.UniformBounds2 :=
  FinitenessBranchBridge.chart_uniform_bounds (zero_free_region_and_frobenius_prime_inputs o)
theorem poly_analytic_implicit_function (o : Hypotheses) : Siegel2.AnalyticUniformization.ArithmeticComputability :=
  FinitenessBranchBridge.lie_analytic_dvd_input (zero_free_region_and_frobenius_prime_inputs o)
theorem point_map_injective (o : Hypotheses) : PureShimura2.FunctionalTranscendence.PointMapInjective :=
  FinitenessBranchBridge.point_map_injective (zero_free_region_and_frobenius_prime_inputs o)
theorem level_four_periodic_vectors_fixed (o : Hypotheses) : PureShimura2.FunctionalTranscendence.LevelFourPeriodicVectorsFixed :=
  FinitenessBranchBridge.level_four_periodic_vectors_fixed (zero_free_region_and_frobenius_prime_inputs o)
theorem frobenius_degree_input (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.hMulBound6 :=
  FinitenessBranchBridge.frobenius_degree_input (zero_free_region_and_frobenius_prime_inputs o)
theorem minpoly_lift_bound (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.MinpolyLiftBound :=
  FinitenessBranchBridge.atom_filtration (zero_free_region_and_frobenius_prime_inputs o)
theorem extend_hom_along_integral (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ResiduePowerLifting :=
  FinitenessBranchBridge.box_aux_index_ext (zero_free_region_and_frobenius_prime_inputs o)
theorem binary_field (o : Hypotheses) : ThetaMatrixArithmetic.BinaryField :=
  FinitenessBranchBridge.binary_field (zero_free_region_and_frobenius_prime_inputs o)
theorem vanishing_criterion (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.vanishingCriterion :=
  FinitenessBranchBridge.atom_star (zero_free_region_and_frobenius_prime_inputs o)
theorem small_relation_transfer (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SmallRelationTransfer :=
  Siegel2.uniformHeightOrSubspace.I.lattice_kernel_generators_bound (frobenius_degree_input o) (vanishing_criterion o)
theorem mul_s2_condition (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.hErrorNonneg2 :=
  FinitenessBranchBridge.mul_s2_condition (zero_free_region_and_frobenius_prime_inputs o)
theorem minpoly_discriminant_bound (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.OrderDiscriminantBound :=
  FinitenessBranchBridge.additional_joint_input_proof2 (zero_free_region_and_frobenius_prime_inputs o)
theorem bounded_defining_polynomials_exist (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedDefiningPolynomialsExist :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.integral_poly_degree_exponent_bound (mul_s2_condition o) (minpoly_lift_bound o) (minpoly_discriminant_bound o)
theorem integral_specialization_continuity (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedRationalInteriorBall :=
  FinitenessBranchBridge.paired_row_sections (zero_free_region_and_frobenius_prime_inputs o)
theorem generated_field_degree_bound (o : Hypotheses) : PureShimura2.H.GeneratedFieldDegreeBound :=
  FinitenessBranchBridge.height_comparison_input (zero_free_region_and_frobenius_prime_inputs o)
theorem homogeneous_height_comparison3 (o : Hypotheses) : PureShimura2.H.HomogeneousHeightComparison :=
  FinitenessBranchBridge.homogeneous_height_comparison3 (zero_free_region_and_frobenius_prime_inputs o)
theorem separation_of_generated_field_elements (o : Hypotheses) : PureShimura2.H.AuxiliaryVanishing :=
  FinitenessBranchBridge.height_estimate_input (zero_free_region_and_frobenius_prime_inputs o)
theorem parabolic_cusp_limit_or_monodromy (o : Hypotheses) : PureShimura2.H.TaggedLimitProperty :=
  FinitenessBranchBridge.height_regularity_fact (zero_free_region_and_frobenius_prime_inputs o)
theorem translation_bound_and_submodule_implication (o : Hypotheses) : PureShimura2.H.TranslationBoundsAndSubmoduleCriterion :=
  FinitenessBranchBridge.height_statement_fact (zero_free_region_and_frobenius_prime_inputs o)
theorem embedding_valuation_equidistribution (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.EmbeddingValuationEquidistribution :=
  FinitenessBranchBridge.rescale_unit (zero_free_region_and_frobenius_prime_inputs o)
theorem algebraic_function_has_exp_order (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder :=
  FinitenessBranchBridge.joint_index_input (zero_free_region_and_frobenius_prime_inputs o)
theorem generic_point_with_cusp_valuation (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GenericPointWithCuspValuation :=
  FinitenessBranchBridge.joint_rescale_input (zero_free_region_and_frobenius_prime_inputs o)
theorem quotient_density_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.QuotientDensityBound :=
  FinitenessBranchBridge.rounded_average (zero_free_region_and_frobenius_prime_inputs o)
theorem union_density_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UnionDensityBound :=
  FinitenessBranchBridge.joint_rounding_input (zero_free_region_and_frobenius_prime_inputs o)
theorem shear_to_const_leading_term (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ShearToMonicLeadingTerm :=
  Siegel2.FrobeniusProjectiveFiltration.implies_of_gridZeros (frobenius_degree_input o)
theorem lift_polynomial_root_through_integral_specialization (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.GlobalSections2 :=
  FinitenessBranchBridge.global_sections_projective_height (zero_free_region_and_frobenius_prime_inputs o)
theorem equalizer_valuation_bound (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.EqualizerValuationBound :=
  Siegel2.FrobeniusInputs.generic_point_models_of_inputs (frobenius_degree_input o) (lift_polynomial_root_through_integral_specialization o) (minpoly_lift_bound o)
theorem integral_polynomial_bounds_under_roots_and_cancellation (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.HeightBoundStatement4 :=
  Siegel2.FrobeniusProjectiveFiltration.kernel_test_polynomials_of_models (lift_polynomial_root_through_integral_specialization o) (mul_s2_condition o)
theorem exists_imported_model_with_explicit_bounds (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ExplicitModelExistence :=
  Siegel2.FrobeniusProjectiveFiltration.Height3.explicit_model_existence (frobenius_degree_input o) (shear_to_const_leading_term o) (lift_polynomial_root_through_integral_specialization o) (integral_polynomial_bounds_under_roots_and_cancellation o)
theorem exists_explicit_model_with_generator_multiple (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ExplicitModelWithGenerator :=
  Siegel2.FrobeniusProjectiveFiltration.explicit_model_with_generator (frobenius_degree_input o) (shear_to_const_leading_term o) (minpoly_lift_bound o) (equalizer_valuation_bound o) (exists_imported_model_with_explicit_bounds o)
theorem exists_small_integral_kernel_vector (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.IntegerKernelVectorBound :=
  Siegel2.FrobeniusProjectiveFiltration.integer_kernel_vector_bound
theorem algebraic_independence_and_reflection_under_inversion (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.InverseVariableReflection :=
  Siegel2.FrobeniusProjectiveFiltration.inverse_variable_reflection
theorem small_primitive_element (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.SmallPrimitiveElement :=
  Siegel2.FrobeniusProjectiveFiltration.BoxAuxIndex.exists_scalar_mul_integral_poly
theorem derivation_extends_from_basis (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.derivationExtends :=
  Siegel2.FrobeniusProjectiveFiltration.BoxAuxIndex.exists_derivation_of_transcendence_basis3
theorem derivation_operator_equalizer_bound (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ExplicitDerivationDiscriminantBound :=
  Siegel2.ValuationGaloisDescent.uniform_exponent_of_derivative_bounds (mul_s2_condition o) (minpoly_lift_bound o)
theorem explicit_small_valuation_element (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ExplicitSmallValuationElement :=
  Siegel2.FrobeniusProjectiveFiltration.assemble_chain_from_inputs (frobenius_degree_input o) (mul_s2_condition o) (exists_small_integral_kernel_vector o) (algebraic_independence_and_reflection_under_inversion o) (extend_hom_along_integral o) (integral_polynomial_bounds_under_roots_and_cancellation o) (equalizer_valuation_bound o) (small_primitive_element o) (minpoly_discriminant_bound o) (derivation_extends_from_basis o) (derivation_operator_equalizer_bound o)
theorem valuation_transfer (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.valuationTransfer :=
  FinitenessBranchBridge.frobenius_relation_consequence (zero_free_region_and_frobenius_prime_inputs o)
theorem model_eval_valuation_and_norm_bounds (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds :=
  FinitenessBranchBridge.frobenius_atom_consequence (zero_free_region_and_frobenius_prime_inputs o)
theorem prime_sum_height_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PrimeSumHeightBound :=
  FinitenessBranchBridge.uniform_height_inertia_component (zero_free_region_and_frobenius_prime_inputs o)
theorem automorphism_matching_integral_homs (o : Hypotheses) : PureShimura2.H.ExtendAutomorphismMatchingValuation :=
  FinitenessBranchBridge.height_auxiliary_identity (zero_free_region_and_frobenius_prime_inputs o)
theorem theta_embed_galois_compatibility (o : Hypotheses) : PureShimura2.H.GaloisConjugationStatement :=
  FinitenessBranchBridge.height_bound_auxiliary (zero_free_region_and_frobenius_prime_inputs o)
theorem theta_equations (o : Hypotheses) : PureShimura2.H.ThetaEquations :=
  FinitenessBranchBridge.height_combined_input (zero_free_region_and_frobenius_prime_inputs o)
theorem specialization_slot_orbit_rigidity (o : Hypotheses) : PureShimura2.H.SlotPermutationRigidity :=
  FinitenessBranchBridge.height_secondary_input (zero_free_region_and_frobenius_prime_inputs o)
theorem inertia_transfer_between_valuations (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CartanConjugacy :=
  FinitenessBranchBridge.integral_conjugate (zero_free_region_and_frobenius_prime_inputs o)
theorem bounded_field_extension_statement (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement :=
  FinitenessBranchBridge.bounded_field_extension_statement (zero_free_region_and_frobenius_prime_inputs o)
theorem kummer_inertia_root_generation_of_hypotheses (o : Hypotheses) : PureShimura2.H.KummerInertiaRootGeneration :=
  FinitenessBranchBridge.height_auxiliary_bound (zero_free_region_and_frobenius_prime_inputs o)
theorem difference_coefficient_valuation_bound (o : Hypotheses) : PureShimura2.H.DifferenceCoefficientValuationBound :=
  FinitenessBranchBridge.height_bound_input (zero_free_region_and_frobenius_prime_inputs o)
theorem bounded_common_field_extension3 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedCommonFieldExtension :=
  FinitenessBranchBridge.bounded_common_field_extension3 (zero_free_region_and_frobenius_prime_inputs o)
theorem cell_commutation_for_all_schemes (o : Hypotheses) : PureShimura2.H.CellCommutationForAllSchemes :=
  FinitenessBranchBridge.height_auxiliary_input (zero_free_region_and_frobenius_prime_inputs o)
theorem algebraic_relation_height_bound (o : Hypotheses) : PureShimuraBounds2.H.algebraicRelationHeightBound :=
  PureShimuraBounds2.H.everyAtom.htBound6 (period_chart_openness_and_exponential_automorphisms o) (domain_automorphism_properties o) (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (minimal_lie_domain_properties o) (three_circles_bound o) (integer_lattice_cramer_bounds o) (recursive_bound_spec2 o) (good_slice_base_point_exists o) (thickening_near_pair_chain_bound o) (induced_hom_family_exists2 o) (graded_family_auxiliary_data o) (chart_bound_scale o) (defining_primes_and_injective_chart_derivatives o) (poly_analytic_implicit_function o) (point_map_injective o) (level_four_periodic_vectors_fixed o) (frobenius_degree_input o) (minpoly_lift_bound o) (extend_hom_along_integral o) (binary_field o) (small_relation_transfer o) (bounded_defining_polynomials_exist o) (integral_specialization_continuity o) (generated_field_degree_bound o) (homogeneous_height_comparison3 o) (separation_of_generated_field_elements o) (parabolic_cusp_limit_or_monodromy o) (translation_bound_and_submodule_implication o) (embedding_valuation_equidistribution o) (algebraic_function_has_exp_order o) (generic_point_with_cusp_valuation o) (quotient_density_bound o) (union_density_bound o) (exists_explicit_model_with_generator_multiple o) (explicit_small_valuation_element o) (vanishing_criterion o) (valuation_transfer o) (model_eval_valuation_and_norm_bounds o) (prime_sum_height_bound o) (automorphism_matching_integral_homs o) (theta_embed_galois_compatibility o) (complex_automorphism_extension_and_independent_tuples o) (effective_conductor_inertia_bound o) (theta_equations o) (specialization_slot_orbit_rigidity o) (inertia_transfer_between_valuations o) (bounded_field_extension_statement o) (kummer_inertia_root_generation_of_hypotheses o) (difference_coefficient_valuation_bound o) (bounded_common_field_extension3 o) (cell_commutation_for_all_schemes o) (galois_transport_of_lie_domains o) (stabilizer_fixes_centralizer_mod_level o)
theorem uniform_theta_self_bound_from_self_pairs (o : Hypotheses) : PureShimuraBounds2.Ackermann2.uniformBoundFromThetaSelfPairs :=
  PureShimura2.Top.KernelBound.closed_iff_common_zero_locus
theorem theta_bound_from_scaled_self_pairs (o : Hypotheses) : PureShimuraBounds2.Ackermann2.thetaBoundFromScaledSelfPairs :=
  PureShimuraBounds2.Ackermann2.ThetaRatiosAndUnitValues.theta_self_bound_of_lattice_index (vanishing_ideal_minimal_prime_and_generator_bounds o)
theorem uniform_bounded_theta_chart_equations (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 0) fun F => PureShimuraBounds2.Ackermann2.uniformThetaSelfBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (uniform_theta_self_bound_from_self_pairs o) (theta_bound_from_scaled_self_pairs o) (hxPolar^[0] F) S (ground_iterated_scale g 0) ((of_groundRelation n).at g l 0)
theorem integral_size_of_imported_inputs (o : Hypotheses) : PureShimuraBounds2.Z.integralSizeOfImportedInputs :=
  PureShimuraBounds2.Z.ThetaGraphInputTransfer.integral_size_of_representatives
theorem analytic_projection_sections (o : Hypotheses) : PureShimura2.G.AnalyticProjectionSections :=
  FinitenessBranchBridge.galois_transfer_fact (zero_free_region_and_frobenius_prime_inputs o)
theorem transcendence_degree_comparison (o : Hypotheses) : PureShimura2.G.TranscendenceDegreeComparison :=
  FinitenessBranchBridge.galois_branch_fact (zero_free_region_and_frobenius_prime_inputs o)
theorem analytic_uniformization (o : Hypotheses) : PureShimura2.AnalyticUniformization :=
  FinitenessBranchBridge.analytic_uniformization (zero_free_region_and_frobenius_prime_inputs o)
theorem projective_height_laws_and_weighted_bound (o : Hypotheses) : MixedShimura2.Special2.GlobalSections2 :=
  FinitenessBranchBridge.optimal_subvarieties_fact (zero_free_region_and_frobenius_prime_inputs o)
theorem exponential_decay_from_grid_zeros (o : Hypotheses) : Siegel2.F.hMulBound6 :=
  FinitenessBranchBridge.exponential_decay_from_grid_zeros (zero_free_region_and_frobenius_prime_inputs o)
theorem analytic_inverse_of_injective_derivative (o : Hypotheses) : Siegel2.AnalyticUniformization.InverseFunctionTheorem2 :=
  FinitenessBranchBridge.lie_analytic_extension (zero_free_region_and_frobenius_prime_inputs o)
theorem integral_scaling_height_bound4 (o : Hypotheses) : ThetaMatrixArithmetic.IntegralScalingHeightBound :=
  FinitenessBranchBridge.integral_scaling_height_bound4 (zero_free_region_and_frobenius_prime_inputs o)
theorem binary_polynomial (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.BinaryPolynomial2 :=
  Siegel2.FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.two_pow_mono
theorem tangent_frame_height_bound_with_exponential_tower (o : Hypotheses) : ZilberPink3.H.LinearFormsHeightBound (GrowthBounds.slotDegree 20) :=
  ZilberPink3.G.discriminant_bound_twenty (frobenius_degree_input o)
theorem compatibility_conditions_of_hypotheses (o : Hypotheses) : PureShimuraBounds2.Z.everyAtom.CompatibilityConditions :=
  ⟨(projective_theta_image_invariance2 o), (chart_bound_scale o), (side_factor_family o), (defining_matrix_height_bound3 o), (analytic_projection_sections o), (transcendence_degree_comparison o), (analytic_uniformization o), (galois_transport_of_equivariant_basis_changes o), (paired_correspondences_of_theta_families o), (projective_height_laws_and_weighted_bound o), (exponential_decay_from_grid_zeros o), (complex_automorphism_extension_and_independent_tuples o), (automorphisms_of_complex_tuples_and_conjugate_orbits o), (holomorphic_transcendence_degree_rules o), (analytic_inverse_of_injective_derivative o), (effective_conductor_inertia_bound o), (field_degree_bound_from_finite_galois_orbit o), (integral_scaling_height_bound4 o), (frobenius_degree_input o), (binary_polynomial o), (mul_s2_condition o), (tangent_frame_height_bound_with_exponential_tower o)⟩
theorem integral_height_bound_from_bad_primes (o : Hypotheses) : PureShimuraBounds2.Z.ThetaRatioHeightBound :=
  PureShimuraBounds2.Z.everyAtom.budget (compatibility_conditions_of_hypotheses o)
theorem imported_inputs_of_representatives (o : Hypotheses) : PureShimuraBounds2.Z.importedInputsOfRepresentatives :=
  PureShimuraBounds2.Z.ThetaGraphInputTransfer.fixesLowVectors_iff_dvd
theorem summable_weight_series_for_period_points (o : Hypotheses) : AtIteratedScale 6 (1 + 1) fun F => PureShimuraBounds2.ValuationMatrixBounds.SummableGramOverCongruence F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.rowProfile.convolveMatrix (projective_theta_image_invariance2 o) (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((coordinate_growth_bounds_at_iterated_scale o).at g l 1) ((quadratic_form_growth_at_period_points_at_iterated_scale o).at g l 1)
theorem theta_weighted_product_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 10) fun F => PureShimuraBounds2.ValuationMatrixBounds.ThetaDecayBeatsPolynomial F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3.normalization_scale (F := (hxPolar^[10] F)) (S := S) (projective_theta_image_invariance2 o) (ground_iterated_scale g 10) ((scheme_level_dimension_ultraproduct o S n).at g l 10) ((scheme_level_frame_determinant_bounds o S n).at g l 10)
theorem uniform_bounded_data (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (1 + 11) fun F => PureShimuraBounds2.Z.uniformImportedInputs F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (imported_inputs_of_representatives o) (hxPolar^[11] F) S (ground_iterated_scale g 11) ((of_groundRelation n).at g l 11) ((domain_projection_congruence_bounds_at_iterated_scale o).at g l 11) ((coordinate_growth_bounds_at_iterated_scale o).at g l 11) ((charts_exist_and_bounded_at_iterated_scale o).at g l 11) ((summable_weight_series_for_period_points o).at g l 11) ((theta_weighted_product_bound o S n).at g l 11) ((scheme_level_power_growth_bound o S n).at g l 11) ((uniform_theta_chart_analytic_bounds_at_iterated_scale o S n).at g l 11) ((bounded_congruence_reps_at_period_points_at_iterated_scale o).at g l 11)
theorem integral_size_monotone_subadditive (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.J.MonotoneInScale fun F => PureShimuraBounds2.Z.uniformIntegralSizeFromHeight F S :=
  PureShimuraBounds2.J.scheme_field_estimate_mono S
theorem uniform_integral_size_from_height (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 14 1 fun F => PureShimuraBounds2.Z.uniformIntegralSizeFromHeight F S :=
  .of_composed_self_iterate (m := 13) (i := 12) (integral_size_monotone_subadditive o S) 1 1 (fun G => (hxPolar (PureShimuraBounds2.integerLogHeight (hxPolar G)))) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (integral_size_of_imported_inputs o) (integral_height_bound_from_bad_primes o) (hxPolar^[12] F) S (ground_iterated_scale g 12) ((uniform_bounded_data o S n).at g l 12)
theorem inertia_finiteness2 (o : Hypotheses) : PureShimura2.F.InertiaFiniteness :=
  FinitenessBranchBridge.inertia_finiteness2 (zero_free_region_and_frobenius_prime_inputs o)
theorem independent_form_count_bound (o : Hypotheses) : PureShimura2.F.IndependentFormCountBound :=
  FinitenessBranchBridge.finiteness_degree_family (zero_free_region_and_frobenius_prime_inputs o)
theorem exists_local_differential_model (o : Hypotheses) : PureShimura2.heightSubmodule.ExistsLocalDifferentialModel :=
  FinitenessBranchBridge.height_submodule_bridge (zero_free_region_and_frobenius_prime_inputs o)
theorem finite_coset_representatives (o : Hypotheses) : PureShimura2.heightSubmodule.FiniteCosetRepresentatives :=
  FinitenessBranchBridge.height_submodule_final (zero_free_region_and_frobenius_prime_inputs o)
theorem twisted_wronskian_automorphy (o : Hypotheses) : PureShimura2.heightSubmodule.TwistedWronskianAutomorphy :=
  FinitenessBranchBridge.height_submodule_comparison (zero_free_region_and_frobenius_prime_inputs o)
theorem domain_size_bound_transfer (o : Hypotheses) : PureShimura2.heightSubmodule.BoundedLocalDataPrimes :=
  FinitenessBranchBridge.height_submodule_basis (zero_free_region_and_frobenius_prime_inputs o)
theorem nonempty_box_output_index (o : Hypotheses) : PureShimura2.heightSubmodule.WitnessOfCongruenceData :=
  FinitenessBranchBridge.height_submodule_input (zero_free_region_and_frobenius_prime_inputs o)
theorem torsion_reduction_rigidity2 (o : Hypotheses) : PureShimura2.heightSubmodule.TorsionReductionRigidity :=
  FinitenessBranchBridge.torsion_reduction_rigidity2 (zero_free_region_and_frobenius_prime_inputs o)
theorem uniform_small_prime_level_structure_at_iterated_scale (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 (5 + 800) fun F => PureShimuraBounds2.X.uniformCoordinateSystemBound F S :=
  .intStep 5 (fun G => (hxPolar (hxPolar (hxPolar^[3] G)))) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.H.everyAtom.scheme_bound_of_valuation_and_height (hermitian_domain_parametrization_properties o) (period_domain_compatibility o) (projective_theta_image_invariance2 o) (level_membership_and_equivariance_of_automorphisms o) (bounded_wronskian_power_expansion2 o) (wronskian_nonvanishing o) (wronskian_galois_equivariance o) (aux_generator_special_linear o) (paired_correspondences_of_theta_families o) (galois_transport_of_equivariant_basis_changes o) (integral_relation_over_theta_coordinates o) (holomorphic_function_axioms o) (polynomial_perturbation_bounds o) (lie_domain_transport_by_isomorphism o) (special_point_countability_and_density o) (chart_bound_scale o) (F := (hxPolar^[800] F)) (S := S) (complex_automorphism_extension_and_independent_tuples o) (automorphisms_of_complex_tuples_and_conjugate_orbits o) (theta_base_existence o) (orbit_density_on_subvarieties o) (inertia_finiteness2 o) (period_chart_openness_and_exponential_automorphisms o) (polynomial_growth_subalgebra_and_slash_invariance o) (independent_form_count_bound o) (galois_correspondence_inv_and_level_equivariance o) (exists_local_differential_model o) (finite_coset_representatives o) (exists_monic_weighted_homogeneous_product o) (twisted_wronskian_automorphy o) (domain_size_bound_transfer o) (nonempty_box_output_index o) (torsion_reduction_rigidity2 o) (ground_iterated_scale g 800) ((of_groundRelation n).at g l 800) ((generic_bounded_point_at_iterated_scale o).at g l 800) ((bounded_form_and_independent_expansion_at_iterated_scale o).at g l 800) ((canonical_theta_value_bounds_at_iterated_scale o S n).at g l 800) ((wronskian_power_representation_at_iterated_scale o S n).at g l 800)
theorem uniform_scheme_period_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 14 (1 + 814) fun F => PureShimuraBounds2.X.uniformSchemePeriodBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.J.hBounds2 (F := (hxPolar^[814] F)) (S := S) (ground_iterated_scale g 814) ((of_groundRelation n).at g l 814) ((quadratic_form_growth_at_period_points_at_iterated_scale o).at g l 814) ((coordinate_growth_bounds_at_iterated_scale o).at g l 814) ((analytic_disc_comparison_at_iterated_scale o).at g l 814) ((scheme_level_growth_prop o S n).at g l 814) ((uniform_bounded_theta_chart_equations o S n).at g l 814) ((uniform_kernel_level_bound o S n).at g l 814) ((uniform_integral_size_from_height o S n).at g l 814) ((uniform_small_prime_level_structure_at_iterated_scale o S n).at g l 814)
theorem uniform_height_or_subspace (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 14 (1 + 815) fun F => PureShimuraBounds2.uniformHeightOrSubspace F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.J.ht (F := (hxPolar^[815] F)) (S := S) (algebraic_relation_height_bound o) (ground_iterated_scale g 815) ((uniform_scheme_period_bound o S n).at g l 815)
theorem uniform_descent_of_aux_bounds (o : Hypotheses) : PureShimuraBounds2.Ackermann2.uniformDescentFromAuxiliaryBounds :=
  PureShimura2.LinearGroup.CoordinateAgreement.uniform_descent_from_aux
theorem aux_generator_auxiliary (o : Hypotheses) : PureShimura2.LinearGroup.hMulLe17 :=
  FinitenessBranchBridge.aux_generator_auxiliary (zero_free_region_and_frobenius_prime_inputs o)
theorem dimension_descent_of_finite_family (o : Hypotheses) : PureShimuraBounds2.Ackermann2.dimensionDescentFromFiniteFamily :=
  PureShimura2.LinearGroup.CoordinateAgreement.descent_framework_assembly (level_membership_and_equivariance_of_automorphisms o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (minimal_lie_domain_properties o) (lie_domain_transport_by_isomorphism o) (bounded_symplectic_diagonalization3 o) (galois_correspondence_inv_and_level_equivariance o) (exists_rational_sl_two_frame_of_cell_projection o) (aux_generator_auxiliary o) (valuation_matrix_bounds3 o) (partner_descent_and_kernel_test_bounds o)
theorem uniform_dimension_descent (o : Hypotheses) (S : PureShimura2.Scheme2) : AtIteratedScale 6 (1 + 4) fun F => PureShimuraBounds2.uniformDimensionDescent F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (uniform_descent_of_aux_bounds o) (dimension_descent_of_finite_family o) (hxPolar^[4] F) S (ground_iterated_scale g 4) ((uniform_reduction_family_bound_at_iterated_scale o).at g l 4) ((uniform_integral_vector_bound_at_iterated_scale o).at g l 4)
theorem kernel_height_and_descent_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 14 816 fun F => PureShimuraBounds2.sourceThreeBounds F :=
  fun F g l => PureShimuraBounds2.Ackermann2.admissible_of_index (F := (hxPolar^[816] F)) (S := S) n.2 ((uniform_kernel_level_bound o S n).at g l 816) ((uniform_height_or_subspace o S n).at g l 816) ((uniform_dimension_descent o S).at g l 816)
theorem poly_torsion_level_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : AtIteratedScale 14 (1 + 816) fun F => PureShimuraBounds2.sourceTorsionLevel F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (source_torsion_level_from_three_bounds o) (hxPolar^[816] F) (scaled_pair_bound_of_family_equation.at g l 816) ((kernel_height_and_descent_bounds o S n).at g l 816)
theorem closure_and_type_invariance_of_arithmetic_compatible_forms (o : Hypotheses) : PureShimuraBounds2.K.polynomialClosureProperties ℂ :=
  PureShimuraBounds2.J.complex_right_base_supplement
theorem imported_model_with_auxiliary_bounds (o : Hypotheses) : AtIteratedScale 13 (1 + 0) fun F => PureShimuraBounds2.PeriodCoordinatesSatisfyDomain F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.F.period_model_of_bounded_equations (level_membership_and_equivariance_of_automorphisms o) (local_structure_of_adapted_frames o) (holomorphic_function_axioms o) (period_coordinate_topology o) (numerical_bounds2 o) (automorphic_closed_set_criterion2 o) (k_algebraic_height_properties o) (k_bounded_primitive_element o) (closure_and_type_invariance_of_arithmetic_compatible_forms o) (vanishing_ideal_minimal_prime_and_generator_bounds o) (hxPolar^[0] F) (scaled_pair_bound_of_family_equation.at g l 0)
theorem ackermann_component_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : PureShimuraBounds2.AckermannComponentBoundsForm :=
  use 14 fun F e g l => (automorphic_zilber_pink_reduction2 o) (bounded_auxiliary_polynomial_exists o) (iteration_count_bound_holds o) (component_bounds_from_periods o) (transfer_component_bounds_between_subgroups o) (transfer_of_imported_models_and_coordinate_bounds o) (hxPolar^[817] F) ⟨⟨scaled_pair_bound_of_family_equation.at g l 817, iterated_base_le_ack_eighteen e 817⟩, (core_implication_chain o), ((bounded_hermitian_domain_point_at_iterated_scale o).at g l 817), ((scheme_level_arithmetic_form_bounds o S n).at g l 817), ((poly_torsion_level_bound o S n).at g l 817)⟩ ((imported_model_with_auxiliary_bounds o).at g l 817)
theorem automorphic_zilber_pink_reduction (o : Hypotheses) : PureShimuraBounds2.AutomorphicZilberPinkReduction :=
  PureShimuraBounds2.F.TowerBounds.adjoin_eq_top_of_tower_generators
theorem special_structure_spec (o : Hypotheses) : PureShimuraBounds2.F.SpecialStructureSpec :=
  PureShimuraBounds2.F.everyAtom.toFamily2 (zero_free_region_and_frobenius_prime_inputs o)
theorem optimal_finiteness_bound_of_theta_inputs (o : Hypotheses) : PureShimuraBounds2.F.OptimalFinitenessFromThetaBounds :=
  PureShimuraBounds2.F.everyAtom.survives (zero_free_region_and_frobenius_prime_inputs o)
theorem combined_explicit_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : PureShimuraBounds2.CombinedExplicitBoundsForm :=
  use 14 fun F e g l => ((automorphic_zilber_pink_reduction o) (special_structure_spec o) (optimal_finiteness_bound_of_theta_inputs o) (transfer_of_imported_models_and_coordinate_bounds o) (hxPolar^[817] F) ⟨⟨scaled_pair_bound_of_family_equation.at g l 817, iterated_base_le_ack_eighteen e 817⟩, (core_implication_chain o), ((bounded_hermitian_domain_point_at_iterated_scale o).at g l 817), ((scheme_level_arithmetic_form_bounds o S n).at g l 817), ((poly_torsion_level_bound o S n).at g l 817)⟩ ((imported_model_with_auxiliary_bounds o).at g l 817)).1
theorem bounded_coordinates_exist (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : PureShimuraBounds2.BoundedCoordinatesExist :=
  use 14 fun F e g l => ((automorphic_zilber_pink_reduction o) (special_structure_spec o) (optimal_finiteness_bound_of_theta_inputs o) (transfer_of_imported_models_and_coordinate_bounds o) (hxPolar^[817] F) ⟨⟨scaled_pair_bound_of_family_equation.at g l 817, iterated_base_le_ack_eighteen e 817⟩, (core_implication_chain o), ((bounded_hermitian_domain_point_at_iterated_scale o).at g l 817), ((scheme_level_arithmetic_form_bounds o S n).at g l 817), ((poly_torsion_level_bound o S n).at g l 817)⟩ ((imported_model_with_auxiliary_bounds o).at g l 817)).2
theorem galois_closed_descent (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.galoisClosedDescent :=
  FinitenessBranchBridge.key_consistency (zero_free_region_and_frobenius_prime_inputs o)
theorem theta_closed_iff_polynomial_growth_closed_and_invariant (o : Hypotheses) : PureShimura2.CharacterizationStatement :=
  FinitenessBranchBridge.local_expansion_closure (zero_free_region_and_frobenius_prime_inputs o)
theorem closed_set_criterion_for_level_subgroups (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AnalyticFrameCoordinates :=
  FinitenessBranchBridge.local_analytic_frame_coordinates (zero_free_region_and_frobenius_prime_inputs o)
theorem uniform_from_core (o : Hypotheses) : PureShimuraBounds2.G.uniformFromCore :=
  PureShimuraBounds2.G.top (theta_height_parallelogram_bounds4 o) (model_dimension_formula o) (galois_closed_descent o) (level_membership_and_equivariance_of_automorphisms o) (lie_domain_transport_by_isomorphism o) (theta_closed_iff_polynomial_growth_closed_and_invariant o) (automorphic_closed_set_criterion2 o) (local_structure_of_adapted_frames o) (closed_set_criterion_for_level_subgroups o) (holomorphic_function_axioms o) (theta_algebraicity_from_torsion o) (k_bounded_primitive_element o)
theorem minimal_subspace_span_bound (o : Hypotheses) : PureShimuraBounds2.G.MinimalSubspaceSpanBound :=
  PureShimura2.FiniteCoords.PeriodDomainPowers.relation_consequence_of_bounds
theorem bounded_denominator (o : Hypotheses) : PureShimuraBounds2.G.BoundedDenominator :=
  PureShimura2.FiniteCoords.PeriodDomainPowers.boundedDenominator_holds2
theorem transfer_across_domain2 (o : Hypotheses) : PureShimuraBounds2.G.transferAcrossDomain :=
  PureShimuraBounds2.G.sigma_equivariant
theorem imported_two_variety_statement (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : PureShimuraBounds2.importedTwoVarietyStatement :=
  use 14 fun F e g l => (uniform_from_core o) (special_structure_spec o) (optimal_finiteness_bound_of_theta_inputs o) (minimal_subspace_span_bound o) (bounded_denominator o) (transfer_across_domain2 o) (hxPolar^[817] F) ⟨⟨scaled_pair_bound_of_family_equation.at g l 817, iterated_base_le_ack_eighteen e 817⟩, (core_implication_chain o), ((bounded_hermitian_domain_point_at_iterated_scale o).at g l 817), ((scheme_level_arithmetic_form_bounds o S n).at g l 817), ((poly_torsion_level_bound o S n).at g l 817)⟩ ((imported_model_with_auxiliary_bounds o).at g l 817)
theorem counting_and_height_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : PureShimuraBounds2.CountingAndHeightBounds :=
  PureShimuraBounds2.G.closing_condition (bounded_equation_environment o) (ackermann_component_bounds o S n)
theorem uniform_point_coordinate_bounds (o : Hypotheses) : PureShimuraBounds2.UniformPointCoordinateBounds :=
  PureShimuraBounds2.HeightSizeComparisons.everyAtom.explicit_constants_form2 (zero_free_region_and_frobenius_prime_inputs o) (bounded_frame_cover_from_theta_support o)
theorem explicit_bounds_and_two_variety_inputs (o : Hypotheses) : PureShimuraBounds2.J.ExplicitBoundsAndTwoVarietyInputs :=
  (exists_choice_with_source (core_implication_chain o)).elim fun S n => ⟨(ackermann_component_bounds o S n), (combined_explicit_bounds o S n), (bounded_coordinates_exist o S n), (imported_two_variety_statement o S n), (counting_and_height_bounds o S n), (uniform_point_coordinate_bounds o)⟩

theorem top : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds → PureShimuraBounds2.J.ExplicitBoundsAndTwoVarietyInputs := fun h => explicit_bounds_and_two_variety_inputs ⟨h⟩
end TwoVarietyReduction
