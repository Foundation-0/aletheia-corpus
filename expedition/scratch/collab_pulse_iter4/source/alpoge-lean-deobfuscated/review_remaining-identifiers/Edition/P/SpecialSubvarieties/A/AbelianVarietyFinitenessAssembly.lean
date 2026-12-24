/- Reading edition
Combines hypotheses on zeta zeros and Frobenius primes with intermediate height, torsion,
uniformization and reduction results to derive conditional finiteness estimates.
-/

import P.Siegel.D.DiscriminantPrimeFactorBound
import P.Siegel.T.ThetaEmbeddingLevelStructure
import P.Siegel.H.HolomorphicRegularityAlgebraicLocus
import P.Siegel.C.CountingGermPairsFromMatrices
import P.Siegel.M.MultivariateSchwarzInterpolationBound
import P.Siegel.A.AlgebraicIndependenceFromInjectiveDerivative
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
import P.Siegel.C.CountableAlgClosedSpecialization
import P.Siegel.G.GroupSaturationOfClosedSets
import P.Siegel.B.BoundedDegreeAlgebraicSpecialization
import P.Siegel.C.CorrespondenceTransferOfClosedSets
import P.Siegel.A.ArithmeticActionLemmas
import P.MixedShimura.A.AlgebraicGermAndMatrixSpanReductions
import P.MixedShimura.P.PolynomialBoundsAndArithmeticDescent
import P.PureShimura.C.CuspNeighbourhoodLowerBounds
import P.PureShimura.C.CuspFactorCountingAssembly
import P.PureShimura.L.LocalChartsAndFormSpaces
import P.PureShimura.P.PointCountConsequences
import P.PureShimura.S.SideFactorAndBoundedFormInputs
import P.PureShimura.A.AdmissibleDiscsAndLatticeDescent
import P.PureShimura.T.TensorOperationsOnPolarizedVariations
import P.PureShimura.M.MinimalLieSpanAndRationalMatrixCasts
import P.PureShimura.D.DischargedHypothesesAssembly
import P.PureShimura.C.ChartAndCompatibilityAssembly
import P.PureShimura.I.IntegralIsometryRigidityAssembly
import P.PureShimura.T.ThetaChartImmersionAndAlgebraicity
import P.PureShimura.A.AdjointEigenspacesAndAnalyticCharts
import P.PureShimura.P.PrimeHeightDimensionBounds
import P.PureShimura.D.DerivationFlowTranscendence
import P.PureShimura.P.ProjectiveChartPlacementData
import P.PureShimura.P.ProjectionLocusAlgebraicity
import P.PureShimura.L.LocalHolomorphicFlowExistence
import P.PureShimura.G.GraphSubalgebraRelations
import P.PureShimura.A.AlgebraicDependenceAndAnalyticSections
import P.PureShimura.C.CountableClosedCoversOfSubvarieties
import P.PureShimura.M.MonodromyStableSubspaces
import P.PureShimura.G.GaloisTransportOfWeakSpecialSets
import P.PureShimura.P.PowersAlgebraicNumbersAndAssemblies
import P.PureShimura.M.MainMatchingTheoremAssembly
import P.PureShimura.G.GraphSubspacesOfProductDomains
import P.PureShimura.M.MatchingStatementAssembly
import P.PureShimura.P.ProductModularFormSlices
import P.PureShimura.P.PositiveDefiniteNormComparisons
import P.PureShimura.F.FullRankThetaSelection
import P.PureShimura.C.ChevalleyStatementsAssembly
import P.SpecialSubvarieties.I.IntegralityAndGradedGrowthTransfers
import P.SpecialSubvarieties.Z.ZilberPinkArithmeticInputProjections
import P.SpecialSubvarieties.S.SharedConclusionFromLatticeInputs
import P.PureShimura.C.ComplexifiedAdjointKillingIdentities
import P.PureShimura.C.ComplexifiedCartanSpanStructure
import P.PureShimura.E.EtaleLiftingReduction
import P.PureShimura.U.UnramifiedClosureLocalData
import P.PureShimura.F.FrobeniusWeightCompatibilityAssembly
import P.PureShimura.E.EigenbasisTorsionReductionRigidity
import P.PureShimura.E.EquivariantProjectionLatticeLift
import P.PureShimura.S.SlTwoDomainMovesAndWeightShifts
import P.PureShimura.R.RepresentationFixedPartsAndTypeAFrames
import P.PureShimura.M.MinusculeWeightsClassicalTypes
import P.PureShimura.C.ChartReductionAtGoodPrimes
import P.PureShimura.M.ModelProjectionFromScaledCover
import P.PureShimura.E.EtaleSeparationAndInvariantIntegrality
import P.PureShimura.A.AnalyticQuotientExtension
import P.PureShimura.G.GaloisTwistOfWeightedFunctionField
import P.PureShimura.C.CayleyTransformAndExponentialClosure
import P.PureShimura.T.ThetaBaseFiltrationAssembly
import P.PureShimura.I.IsotropicLinesInSmallQuadraticSpaces
import P.PureShimura.A.ApproximationAndValuationCompactness
import P.PureShimura.I.IntegralDenominatorsForReductions
import P.PureShimura.G.GaloisLiftsOfInvariantFunctions
import P.PureShimura.R.ResidueFieldAlgebraicityModP
import P.PureShimura.D.DegreeSpansAndFinitePointReduction
import P.PureShimura.J.JacobianDeterminantTransformationLaw
import P.PureShimura.A.AssemblyOfMainArithmeticInputs
import P.PureShimura.R.RankOneLiftsIsotropicModPSquared
import P.PureShimura.V.ValuationFieldDegreeUniformBounds
import P.PureShimura.E.EigenbasisAutomorphyAndHolomorphy
import P.PureShimura.L.LocalizedSubringsAndIntegralClosure
import P.PureShimura.D.DerivationsAndPBasesInCharP
import P.PureShimura.S.StructureConstantLieAlgebraSl2Basis
import P.PureShimura.A.AlgebraicDenominatorClearing
import P.PureShimura.F.FrobeniusLiftOrbitBounds
import P.PureShimura.F.FrobeniusFixingAlgebraicNumbers
import P.PureShimura.U.UnconditionalDescentAndReduction
import P.PureShimura.T.TermModelEquivalenceTransfer
import P.PureShimura.S.SchemeAssemblyFromDescentInputs
import P.PureShimura.P.PolynomialRingEqualityFactorization
import P.PureShimura.B.BlockCongruenceCrossProducts
import P.PureShimura.K.KillingFormCongruenceSpanning
import P.PureShimura.N.NilpotentFamilyPrimeCriterion
import P.PureShimura.V.ValuationAndHomogeneityToolkit
import P.PureShimura.U.UniformResiduesAndUnitValuedSections
import P.PureShimura.V.VanishingPropagationAssembly
import P.PureShimura.L.LevelSubgroupEtaleAssemblyProof
import P.PureShimura.O.OvergroupPropertyTransfer
import P.PureShimura.F.FiniteResidueAndRationalityDescent
import P.PureShimura.N.NilpotentAdjointPreimages
import P.PureShimura.U.UnramifiedSplitPrimeExistence
import P.PureShimura.T.ThetaCoordinateTransferAlongAffineMaps
import P.PureShimura.P.PrimePowerLevelAndCongruenceData
import P.PureShimura.L.LinearCoefficientOfPowersAssembly
import P.PureShimura.G.GaloisLevelCongruenceViaCentralizers
import P.PureShimura.F.FixedPointGaloisCompatibility
import P.PureShimura.L.LiftedPointWithPiExpansionAssembly
import P.PureShimura.G.GeneralPositionDescentIntertwining
import P.PureShimura.C.CongruenceLevelHelperLemmas
import P.PureShimura.A.AlmostAllPrimesCombinators
import P.PureShimura.D.DivisibilityModuloUniformizer
import P.PureShimura.H.HolomorphicSectionsAndCoordinateDerivatives
import P.PureShimura.S.SpreadingSmoothnessOverValuations
import P.PureShimura.G.GaloisStableTorusAndTripleBlocks
import P.PureShimura.A.AnalyticFromIntegralQuotient
import P.PureShimura.V.ValuationCriterionForCoordinateRings
import P.PureShimura.P.PowerSeriesChartsAndReduction
import P.PureShimura.H.HomogenizedInvariantsAndAssembly
import P.PureShimura.M.MainTheoremAssemblyHelpers
import P.PureShimura.R.ReducedThetaConjugationData
import P.PureShimura.Q.QuadraticExtensionBoundAssembly
import P.PureShimura.I.InseparableIndependenceAndCommonCharts
import P.PureShimura.C.ConditionalTorsionAssembly
import P.PureShimura.T.TranslationAutomorphismsOfFunctionRing
import P.PureShimura.S.SecondAuxiliaryIndexFromFirst
import P.PureShimura.E.EtaleFinitenessOfLocalizedInclusions
import P.PureShimura.A.AckermannBoundAssembly
import P.PureShimura.C.ChartPointsAndPointMorphisms
import P.PureShimura.E.EtaleChartExtensionsModuloP
import P.PureShimura.A.ArithmeticChartsAndFieldEmbeddingTransfer
import P.PureShimura.H.HeckeOrbitCosetFinitenessAssembly
import P.PureShimura.S.SupportingConditionsAssembly
import P.PureShimura.V.ValuativeUnitsAndChannelTransport
import P.PureShimura.I.InertiaFinitenessViaLocalCharts
import P.PureShimura.V.ValuationCompatibleAutomorphisms
import P.PureShimura.H.HomogeneousElementsAndFormCharacterization
import P.PureShimura.E.EtaleFinitenessFromDerivationCoordinates
import P.PureShimura.T.ThetaRatioIntegralityAndMainAssembly
import P.PureShimura.I.IntegralClosureOfEtaleLocalization
import P.PureShimura.R.ResidueFieldsAndGlobalChartLifting
import P.PureShimura.A.AnalyticContinuationOfEtalePoints
import P.PureShimura.S.StabilizerGeneratorsAndEtaleJoins
import P.PureShimura.F.FiniteSpecializationFamiliesAtGoodPrimes
import P.PureShimura.A.AdjointKernelProjectorTransfer
import P.PureShimura.D.DescentOfChartMorphismsAlongInjections
import P.SpecialSubvarieties.F.FinitenessBranchExistenceConsequence
import P.PureShimura.P.PAdicSeparationAndAlgebraicApproximation
import P.PureShimura.C.CountingThroughAnalyticArcs
import P.PureShimura.S.SplitGadgetEigenvalueNodes
import P.PureShimura.S.SiegelBoundsAndThetaContinuation
import P.PureShimura.D.DegenerationStatementAssembly
import P.PureShimura.R.RationalSubspaceInvarianceUnderSlices
import P.PureShimura.O.OrbitTransitivityDischarge
import P.PureShimura.R.RealRootedInterpolationApproximation
import P.PureShimura.P.ProductDatumSubspaceLevels
import P.PureShimura.F.FieldGrowthTransferAssembly
import P.PureShimura.C.CoordinateFieldGrowthViaAlgebraicRelations
import P.PureShimura.A.AutomorphismComponentClosedness
import P.PureShimura.T.ThetaSizeAndDependencyAssembly

set_option autoImplicit false
namespace AbelianFinitenessAssembly

structure AssemblyInputs : Prop where
  primeCount : AnalyticNumberTheoryInputs.UniformDedekindZetaZeroFreeRegion
  frobPrime : AnalyticNumberTheoryInputs.BoundedFrobeniusPrime

theorem domain_automorphism_properties2 (_o : AssemblyInputs) : Siegel2.F.domainAutomorphismProperties :=
  Siegel2.F.complex_extensions_and_independence
theorem domain_automorphism_consequence (o : AssemblyInputs) : Siegel2.F.GaloisTransitivity :=
  Siegel2.F.complex_automorphism_toolkit (domain_automorphism_properties2 o)
theorem level_three_special_set_spec (_o : AssemblyInputs) : Siegel2.F.LevelThreeSpecialSetSpec :=
  Siegel2.F.generic_extension_of_finite_type
theorem bounded_degree_specialization (o : AssemblyInputs) : Siegel2.F.BoundedDegreeSpecialization :=
  Siegel2.F.specialize_to_bounded_degree (level_three_special_set_spec o)
theorem theta_height_parallelogram_bounds2 (_o : AssemblyInputs) : Siegel2.F.hNPos4 :=
  Siegel2.F.noetherian_dimension_theory
theorem f_auxiliary_input (_o : AssemblyInputs) : Siegel2.F.HasPairedFlagTransfer :=
  Siegel2.F.correspondence_transfer
theorem quotient_by_group_transfer (o : AssemblyInputs) : Siegel2.F.QuotientByGroupTransfer :=
  Siegel2.F.invariant_closed_structure_transfer (theta_height_parallelogram_bounds2 o)
theorem f_basic_fact (_o : AssemblyInputs) : Siegel2.F.OperatorAnticommutators :=
  Siegel2.F.irreducible_prime_ideal_correspondence
theorem adjoint_pairs (o : AssemblyInputs) : Siegel2.F.AdjointPairs :=
  Siegel2.F.prime_ideal_trdeg_properties (level_three_special_set_spec o)
theorem adjoint_pairs_consequence (o : AssemblyInputs) : Siegel2.F.ModelDimensionFormula :=
  Siegel2.F.dimension_equals_transcendence_degree (adjoint_pairs o) (f_basic_fact o)
theorem domain_extra_fact (_o : AssemblyInputs) : Siegel2.F.ProductExpansionNormBounds :=
  Siegel2.F.field_of_definition_properties
theorem f_auxiliary_fact (_o : AssemblyInputs) : Siegel2.F.hMulBound6 :=
  Siegel2.F.defining_ideal_field_descent
theorem f_base_frame_consequence (o : AssemblyInputs) : Siegel2.F.GenericPointOverCountable :=
  Siegel2.F.generic_point_of_domain_automorphisms (domain_automorphism_properties2 o)
theorem f_adjoint_consequence (o : AssemblyInputs) : Siegel2.F.BinaryPolynomial2 :=
  Siegel2.F.generic_point_existence (adjoint_pairs o) (f_basic_fact o) (adjoint_pairs_consequence o) (f_auxiliary_fact o) (f_base_frame_consequence o)
theorem dyadic_theta_dependence3 (o : AssemblyInputs) : Siegel2.F.hErrorNonneg2 :=
  Siegel2.F.special_conjugation_invariance (theta_height_parallelogram_bounds2 o) (f_auxiliary_input o) (adjoint_pairs_consequence o) (domain_extra_fact o) (f_adjoint_consequence o)
theorem unramified_discriminant (o : AssemblyInputs) : Siegel2.F.hRate2 :=
  Siegel2.F.countable_algClosed_specialization (theta_height_parallelogram_bounds2 o) (adjoint_pairs o) (f_basic_fact o) (adjoint_pairs_consequence o) (f_adjoint_consequence o) (dyadic_theta_dependence3 o)
theorem dyadic_theta_dependence_property (_o : AssemblyInputs) : Siegel2.ThetaAndLieBounds.ValuationBoundStatement :=
  Siegel2.ThetaAndLieBounds.dyadic_theta_dependence2
theorem imported_paired_row_product (_o : AssemblyInputs) : ThetaMatrixArithmetic.pairedRowProduct :=
  MixedShimura2.PointedDifferentialAlgebra.paired_row_product_of_base_input
theorem uniform_height_or_subspace_relation (_o : AssemblyInputs) : Siegel2.uniformHeightOrSubspace.FieldEnlargementBound :=
  Siegel2.ValuationGaloisDescent.evalRight
theorem transcendence_automorphism_bound (o : AssemblyInputs) : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound :=
  Siegel2.ValuationGaloisDescent.x_of_ground_relation_and_m (domain_automorphism_properties2 o)
theorem f_lie_input (_o : AssemblyInputs) : PureShimura2.F.CanonicalHeights2 :=
  PureShimura2.L.canonical_heights_holds3
theorem lie_primary_property (_o : AssemblyInputs) : PureShimura2.Lie.Comparison2 :=
  PureShimura2.L.cayley_param_bijection
theorem lie_secondary_property (_o : AssemblyInputs) : PureShimura2.Lie.PeriodDomainCompatibility :=
  PureShimura2.L.lie_domain_chart_structure
theorem n_side_bounded_frobenius_prime (_o : AssemblyInputs) : PureShimura2.N.BoundedFrobeniusPrime :=
  PureShimura2.L.bounded_frobenius_prime_holds
theorem normal_domain_automorphism_properties (_o : AssemblyInputs) : PureShimura2.N.domainAutomorphismProperties :=
  PureShimura2.L.domain_automorphism_properties3
theorem lie_frame_property (o : AssemblyInputs) : PureShimura2.F.SpecialLieStructure :=
  PureShimura2.L.polynomial_perturbation_bounds_hold (lie_primary_property o) (lie_secondary_property o) (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o)
theorem lie_frame_bound (o : AssemblyInputs) : PureShimura2.F.SubvarietyBasicProperties :=
  PureShimura2.L.energy_valuation_bounds_hold (lie_primary_property o) (lie_secondary_property o) (n_side_bounded_frobenius_prime o)
theorem f_lie_frame_consequence (o : AssemblyInputs) : PureShimura2.F.MinimalLieDomainProperties :=
  PureShimura2.L.minimalLieDomain_of_inputs (lie_primary_property o) (lie_secondary_property o) (lie_frame_property o) (lie_frame_bound o)
theorem f_lie_consequence (o : AssemblyInputs) : PureShimura2.F.BlockLieProducts :=
  PureShimura2.L.block_lie_products_hold (lie_primary_property o) (lie_secondary_property o) (lie_frame_property o)
theorem f_lie_fact (_o : AssemblyInputs) : PureShimura2.F.LieDomainTransportByIsomorphism :=
  PureShimura2.L.lie_domain_transport_by_isomorphism2
theorem lie_frame_derived (o : AssemblyInputs) : PureShimura2.F.SpecialPointCountabilityAndDensity :=
  PureShimura2.L.special_points_countable_dense (lie_primary_property o) (lie_secondary_property o)
theorem period_topology_implication (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.PeriodTopologyImplication :=
  PureShimura2.HasLocalProductExpansion.chartBound_scale
theorem local_expansion_seed (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.FrameBoundImplication :=
  PureShimura2.HasLocalProductExpansion.height_condition_of_subgroup_vanishing
theorem local_expansion_lie_step (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.LocalStructureStatement :=
  local_expansion_seed o (lie_primary_property o) (lie_secondary_property o)
theorem local_product_expansion_exists (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.PeriodCoordinateTopology :=
  period_topology_implication o (lie_primary_property o) (lie_secondary_property o) (local_expansion_lie_step o)
theorem base_auxiliary_fact (_o : AssemblyInputs) : Siegel2.WeightedMaximum :=
  Siegel2.weighted_maximum_estimate
theorem transcendence_reduction_input (_o : AssemblyInputs) : Siegel2.TraceBoundedConjugatesInSet :=
  Siegel2.integer_entries_bounded_by_trace
theorem finiteness_reduction (o : AssemblyInputs) : PureShimura2.QuadraticProjectionBound :=
  PureShimura2.R.conjugated_structure_bound (transcendence_reduction_input o)
theorem prime_filtration_exists (o : AssemblyInputs) : PureShimura2.F.FiniteCompatibleSubspacesAtLevel :=
  PureShimura2.PrimeFiltrationFamily.find (finiteness_reduction o)
theorem prime_filtration_family_bound (o : AssemblyInputs) : PureShimura2.F.FiniteTranslatesMeetingReducedSet :=
  PureShimura2.PrimeFiltrationFamily.finiteTranslatesMeetingReducedSet_of_inputs (base_auxiliary_fact o) (f_lie_input o) (lie_frame_property o) (lie_frame_bound o) (f_lie_fact o) (prime_filtration_exists o)
theorem prime_filtration_consequence (o : AssemblyInputs) : PureShimura2.F.LocalFinitenessAndTranslateLifting :=
  PureShimura2.PrimeFiltrationFamily.local_finiteness_of_translates2 (f_lie_input o) (lie_frame_bound o) (f_lie_fact o) (local_product_expansion_exists o) (prime_filtration_family_bound o)
theorem algebraic_locus_from_holomorphic_regularity (_o : AssemblyInputs) : Siegel2.AlgebraicLocusFromHolomorphicRegularity :=
  Siegel2.Relations2.algebraic_locus_of_holomorphic2
theorem holomorphic_implies_cont_diff_one (_o : AssemblyInputs) : Siegel2.HolomorphicImpliesContDiffOne :=
  Siegel2.holomorphic_contDiffOn_one
theorem algebraic_locus_of_holomorphic (o : AssemblyInputs) : Siegel2.AlgebraicLocusFromLocalCharts :=
  algebraic_locus_from_holomorphic_regularity o (holomorphic_implies_cont_diff_one o)
theorem dominates_nine_ack_iterates2 (_o : AssemblyInputs) : Siegel2.DominatesNineAckIterates :=
  Siegel2.coordinates_algebraically_independent
theorem local_expansion_base_step (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.HolomorphicAxiomsImplication :=
  PureShimura2.HasLocalProductExpansion.holomorphic_axioms_of_frame
theorem local_expansion_auxiliary_bound2 (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.HolomorphicFunctionAxioms :=
  local_expansion_base_step o (local_expansion_lie_step o) (local_product_expansion_exists o)
theorem local_expansion_base (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.LocalChartsImplication :=
  PureShimura2.HasLocalProductExpansion.local_chart_from_base
theorem local_expansion_lie_consequence (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.LocalWeakSpecialCharts :=
  local_expansion_base o (lie_primary_property o) (lie_secondary_property o) (lie_frame_property o) (local_expansion_lie_step o) (local_product_expansion_exists o)
theorem local_separation_from_inputs (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.ImpliesLocalLogApproximation :=
  PureShimura2.HasLocalProductExpansion.implies_local_log_approximation
theorem local_product_expansion_consequence (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.LocalLogApproximationAndSeparation :=
  local_separation_from_inputs o (local_product_expansion_exists o)
theorem entrywise_y_condition (_o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.finitenessFromInputs :=
  PureShimura2.EntrywiseAnalyticAt.Y.finiteness_branch_holds2
theorem lie_basic_property (_o : AssemblyInputs) : PureShimura2.Lie.AnalyticFrameCoordinates :=
  PureShimura2.L.analytic_frame_coordinates_exist
theorem lie_galois_equiv_theta_ratios (_o : AssemblyInputs) : PureShimura2.Lie.GaloisEquivThetaRatios :=
  PureShimura2.L.galois_equiv_theta_ratios
theorem entrywise_analytic_primary_input (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.ProjectiveThetaImageInvariance :=
  PureShimura2.EntrywiseAnalyticAt.P.projective_theta_invariance_holds (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (lie_primary_property o) (lie_secondary_property o) (lie_basic_property o) (lie_galois_equiv_theta_ratios o)
theorem optimal_uniformization_quotient (_o : AssemblyInputs) : MixedShimura2.AnalyticUniformization.AnalyticityAndNormalSums :=
  MixedShimura2.AnalyticUniformization.Q.analyticity_and_normal_sums
theorem branch_period_coordinate_topology (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.PeriodCoordinateTopology :=
  PureShimura2.FunctionalTranscendence.MatrixAnalyticity.chartBound_scale (lie_primary_property o) (lie_secondary_property o) (optimal_uniformization_quotient o)
theorem entrywise_p_property (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.automorphicFormsClosure :=
  PureShimura2.EntrywiseAnalyticAt.P.automorphic_forms_closure_holds (entrywise_analytic_primary_input o) (branch_period_coordinate_topology o) (f_lie_input o)
theorem entrywise_analytic_secondary (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.HasPermutationExpansion :=
  PureShimura2.EntrywiseAnalyticAt.P.permutation_expansion_holds (entrywise_analytic_primary_input o) (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (lie_primary_property o) (branch_period_coordinate_topology o) (f_lie_input o)
theorem entrywise_y_input (_o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.frameCoverFromInputs :=
  PureShimura2.EntrywiseAnalyticAt.Y.local_chart_assembly_holds
theorem transcendence_extra_input (_o : AssemblyInputs) : Siegel2.AdaptedPolynomialBasis :=
  Siegel2.Relations2.adapted_polynomial_basis3
theorem transcendence_aux_input (_o : AssemblyInputs) : Siegel2.GramDeterminantBounds :=
  Siegel2.gram_bounds
theorem base_supporting_fact (_o : AssemblyInputs) : Siegel2.ReducedBoundProperties :=
  Siegel2.dominance_closure_properties
theorem preliminary_reduction (o : AssemblyInputs) : PureShimura2.AdaptedPolynomialBasis :=
  PureShimura2.R.cartan_embedding (transcendence_extra_input o) (transcendence_aux_input o) (base_supporting_fact o) (transcendence_reduction_input o)
theorem chart_analyticity_implication (_o : AssemblyInputs) : PureShimura2.N.ChartAnalyticityImplication :=
  PureShimura2.N.HolomorphicSliceChart.relfinrank_bounds_of_orbit_card
theorem n_side_consequence (o : AssemblyInputs) : PureShimura2.N.AdaptedValuationEstimates :=
  chart_analyticity_implication o (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o)
theorem entrywise_n_consequence (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.localSliceParametrization :=
  PureShimura2.N.RationalSubspaceInvariance.rational_subspace_slice_result (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (n_side_consequence o) (lie_frame_property o)
theorem entrywise_p_consequence (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.poincareSeriesConvergence :=
  PureShimura2.EntrywiseAnalyticAt.P.poincare_series_converges (entrywise_analytic_primary_input o) (branch_period_coordinate_topology o)
theorem entrywise_y_consequence (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.SideFactorFamily :=
  PureShimura2.EntrywiseAnalyticAt.Y.guardedPhi (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (n_side_consequence o) (entrywise_analytic_primary_input o)
theorem entrywise_n_property (_o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.ultrafilterCuspApproach :=
  PureShimura2.N.NilpotentOrbitDegeneration.degeneration_result
theorem entrywise_g_consequence (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.cuspFactorCountingBound :=
  PureShimura2.EntrywiseAnalyticAt.G.cusp_factor_counting_bound_holds (lie_primary_property o) (lie_secondary_property o) (normal_domain_automorphism_properties o) (entrywise_analytic_primary_input o)
theorem entrywise_analytic_bound (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.finiteCover :=
  PureShimura2.EntrywiseAnalyticAt.B.finite_cusp_cover_of_inputs (lie_primary_property o) (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (f_lie_input o) (entrywise_analytic_primary_input o) (entrywise_p_property o) (entrywise_p_consequence o) (entrywise_y_consequence o) (entrywise_n_property o) (entrywise_n_consequence o) (entrywise_g_consequence o)
theorem eventual_frame_cover (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.GradedAlgebraRealization :=
  entrywise_y_input o (preliminary_reduction o) (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (n_side_consequence o) (entrywise_n_consequence o) (f_lie_input o) (lie_frame_property o) (lie_frame_bound o) (f_lie_fact o) (prime_filtration_family_bound o) (entrywise_analytic_primary_input o) (entrywise_p_property o) (entrywise_analytic_bound o) (entrywise_y_consequence o)
theorem transcendence_base_input (_o : AssemblyInputs) : Siegel2.AnalyticRigidity :=
  Siegel2.jacobian_transfer2
theorem entrywise_finitely_generated (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.finiteDimensionalGradedPieces :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.graded_pieces_finite_of_jacobian (transcendence_base_input o)
theorem f_entrywise_consequence (o : AssemblyInputs) : PureShimura2.F.IndependentFormCountBound :=
  entrywise_y_condition o (lie_frame_property o) (entrywise_p_property o) (entrywise_analytic_secondary o) (eventual_frame_cover o) (entrywise_finitely_generated o)
theorem prime_filtration_refinement_step (o : AssemblyInputs) : PureShimura2.F.ThetaQuotientDependence :=
  PureShimura2.PrimeFiltrationFamily.chart_dependence_of_dimension_bound (f_entrywise_consequence o)
theorem prime_filtration_assembly2 (o : AssemblyInputs) : PureShimura2.ThetaAlgebraicityFromTorsion :=
  PureShimura2.PrimeFiltrationFamily.curve_valuation_ratio_cases (algebraic_locus_of_holomorphic o) (dominates_nine_ack_iterates2 o) (adjoint_pairs o) (f_basic_fact o) (adjoint_pairs_consequence o) (f_lie_input o) (lie_frame_property o) (lie_frame_bound o) (f_lie_fact o) (prime_filtration_consequence o) (local_product_expansion_exists o) (local_expansion_auxiliary_bound2 o) (local_expansion_lie_consequence o) (local_product_expansion_consequence o) (prime_filtration_refinement_step o)
theorem prime_filtration_consequence2 (o : AssemblyInputs) : PureShimura2.F.LevelThreeSpecialSetDescription :=
  PureShimura2.PrimeFiltrationFamily.special_set_spec_of_lie_geometry (f_lie_input o) (lie_frame_property o) (lie_frame_bound o) (f_lie_fact o) (prime_filtration_assembly2 o)
theorem entrywise_b_consequence (o : AssemblyInputs) : PureShimura2.UniformGenusBound :=
  PureShimura2.EntrywiseAnalyticAt.B.uniform_genus_bound_of_auxiliaries (entrywise_n_property o)
theorem n_side_count_bound (_o : AssemblyInputs) : PureShimura2.N.DefinabilityImpliesCounting :=
  PureShimura2.N.HeightCounting.count2
theorem count_bound_holds (_o : AssemblyInputs) : Siegel2.Count2.GermCountingHypothesis :=
  Siegel2.Count2.exists_related_germ_pair
theorem n_side_slice3 (_o : AssemblyInputs) : PureShimura2.N.LocalChartFromStructure :=
  PureShimura2.N.NilpotentOrbitSlice.slice
theorem n_side_slice_consequence (o : AssemblyInputs) : PureShimura2.N.LocalUnipotentChart :=
  n_side_slice3 o (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (n_side_consequence o)
theorem normal_extra_fact (_o : AssemblyInputs) : PureShimura2.N.spanCondition :=
  PureShimura2.N.ThetaExtension.rowSchedule
theorem n_side_auxiliary2 (_o : AssemblyInputs) : PureShimura2.N.ThetaAnalyticContinuation :=
  PureShimura2.N.ThetaExtension.projection_bounds
theorem primary_estimate_combined (o : AssemblyInputs) : PureShimura2.CountingImpliesAnalyticArc :=
  n_side_count_bound o (count_bound_holds o) (adjoint_pairs_consequence o) (normal_domain_automorphism_properties o) (n_side_consequence o) (n_side_slice_consequence o) (normal_extra_fact o) (n_side_auxiliary2 o)
theorem uniformization_noetherian_dimension_theory (_o : AssemblyInputs) : Siegel2.AnalyticUniformization.hNPos4 :=
  Siegel2.AnalyticUniformization.noetherian_dimension_theory
theorem base_auxiliary_lemma (_o : AssemblyInputs) : Siegel2.HolomorphicTranscendenceDegreeRules :=
  Siegel2.AnalyticInputs2.holomorphic_trdeg_rules
theorem branch_uniformization_from_inputs (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.UniformizationFromInputs :=
  PureShimura2.FunctionalTranscendence.uniformization_from_inputs (uniformization_noetherian_dimension_theory o) (base_auxiliary_lemma o)
theorem branch_auxiliary_property (_o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.NormalizedEvaluationBound :=
  PureShimura2.FunctionalTranscendence.normalized_evaluation_bound
theorem secondary_branch_condition (_o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.ImplicitDataFromFrame :=
  PureShimura2.FunctionalTranscendence.implicit_derivative_data_exists
theorem branch_elementary_fact (_o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.SectionDataFromImplicit :=
  PureShimura2.FunctionalTranscendence.ray_agreement_data_exists
theorem uniform_level_bound2 (_o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.uniformLevelBound :=
  PureShimura2.FunctionalTranscendence.uniform_level_bound_holds
theorem component_extra_fact (_o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.CommutatorSpanFromKey :=
  PureShimura2.FunctionalTranscendence.commutator_span_proof
theorem analytic_uniformization_base (_o : AssemblyInputs) : Siegel2.AnalyticUniformization.hNeg :=
  Siegel2.AnalyticUniformization.place_extension
theorem analytic_uniformization_aux (_o : AssemblyInputs) : Siegel2.AnalyticUniformization.MatrixInvDetDerivative :=
  Siegel2.AnalyticUniformization.matrix_inv_det_deriv_holds
theorem component_secondary_fact (_o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.ChainReduction :=
  PureShimura2.FunctionalTranscendence.change_support_weight_bound
theorem uniformization_adjoint_pairs (_o : AssemblyInputs) : Siegel2.AnalyticUniformization.AdjointPairs :=
  PureShimura2.FunctionalTranscendence.adjoint_pairs2
theorem analytic_uniformization_extra (_o : AssemblyInputs) : Siegel2.AnalyticUniformization.IntegralLatticeBasisExists :=
  Siegel2.AnalyticUniformization.lattice_basis_proof
theorem branch_auxiliary_fact (_o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.SubharmonicConstancy2 :=
  PureShimura2.FunctionalTranscendence.bounded_slope_constancy
theorem branch_supporting_fact (_o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.mainStatement :=
  PureShimura2.FunctionalTranscendence.critical_constancy
theorem branch_analytic_step (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.KeyVanishingStatement :=
  component_secondary_fact o (analytic_uniformization_base o) (uniformization_adjoint_pairs o) (analytic_uniformization_extra o) (branch_auxiliary_fact o) (branch_supporting_fact o)
theorem branch_lie_analytic_step (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.CommutatorSpanStatement :=
  component_extra_fact o (analytic_uniformization_base o) (analytic_uniformization_aux o) (branch_analytic_step o)
theorem branch_reduction_main (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.ChartVariationFromInputs :=
  PureShimura2.FunctionalTranscendence.AdmissibleDiscs.reduction_main2 (analytic_uniformization_base o)
theorem analytic_uniformization_auxiliary_bound (_o : AssemblyInputs) : Siegel2.AnalyticUniformization.SchwarzPickUpperHalfPlane :=
  Siegel2.AnalyticUniformization.schwarz_pick_upper_half_plane_proof
theorem entrywise_matrix_height_consequence (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.polynomialGrowthOfAnalyticDiscs :=
  PureShimura2.FunctionalTranscendence.BoundedDomainChart.exists_scalar_of_commute (lie_primary_property o) (lie_secondary_property o) (optimal_uniformization_quotient o) (analytic_uniformization_auxiliary_bound o)
theorem component_count_bound (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.ChartVariationExists :=
  branch_reduction_main o (entrywise_matrix_height_consequence o)
theorem branch_reduction_step (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.CanonicalHeightBoundForInducedHom :=
  PureShimura2.FunctionalTranscendence.degree_le_of_bounded_shear (f_lie_input o) (f_lie_frame_consequence o) (branch_lie_analytic_step o) (component_count_bound o)
theorem branch_top_consequence (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.uniformFromCore :=
  PureShimura2.FunctionalTranscendence.top (f_lie_frame_consequence o) (lie_primary_property o) (lie_secondary_property o)
theorem branch_reduction_auxiliary (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.AdmissibilityAlongDisc :=
  PureShimura2.FunctionalTranscendence.AdmissibleDiscs.admissibility_along_disc (branch_period_coordinate_topology o)
theorem component_lie_bound (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.UniformBoundsFromInputs :=
  PureShimura2.FunctionalTranscendence.span_le2 (lie_primary_property o)
theorem optimal_uniformization_primary (_o : AssemblyInputs) : MixedShimura2.AnalyticUniformization.NonvanishingLocusConnected :=
  MixedShimura2.AnalyticUniformization.P.nonvanishing_locus_preconnected
theorem optimal_analytic_uniformization (_o : AssemblyInputs) : MixedShimura2.AnalyticUniformization.ThetaRatioClosureStatement :=
  MixedShimura2.AnalyticUniformization.theta_ratio_closure
theorem defining_matrix_height_bound4 (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.DefiningMatrixHeightBound :=
  PureShimura2.FunctionalTranscendence.BoundedDomainChart.nat_mod2 (lie_primary_property o) (lie_secondary_property o) (lie_basic_property o) (optimal_uniformization_quotient o)
theorem component_optimal_bound (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.UniformBounds2 :=
  component_lie_bound o (optimal_uniformization_primary o) (optimal_analytic_uniformization o) (defining_matrix_height_bound4 o)
theorem branch_assembly_criterion (_o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.FrameChartFromInputs :=
  PureShimura2.FunctionalTranscendence.frame_chart_exists
theorem analytic_uniformization_r_bound (_o : AssemblyInputs) : Siegel2.AnalyticUniformization.hPos13 :=
  Siegel2.AnalyticUniformization.R.theta_translate_norm_bounds3
theorem entrywise_analytic_primary (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.existsEquivariantMatrixForm :=
  PureShimura2.EntrywiseAnalyticAt.P.equivariant_matrix_form_of_hyps (entrywise_analytic_primary_input o) (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (lie_primary_property o) (branch_period_coordinate_topology o) (f_lie_input o)
theorem branch_matrix_consequence (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.BoundedWronskianPowerExpansion :=
  PureShimura2.FunctionalTranscendence.WronskianJacobian.bounded_wronskian_power_expansion (lie_primary_property o) (lie_secondary_property o) (defining_matrix_height_bound4 o)
theorem analytic_uniformization_holds2 (_o : AssemblyInputs) : Siegel2.AnalyticUniformization.existsTranscendenceBasis :=
  Siegel2.AnalyticUniformization.transcendence_basis_exists
theorem analytic_uniformization_auxiliary (_o : AssemblyInputs) : Siegel2.AnalyticUniformization.existsSeparableSystem :=
  Siegel2.AnalyticUniformization.radical_polynomial_family_exists
theorem exists_lift_to_zariski_closure (_o : AssemblyInputs) : Siegel2.AnalyticUniformization.pairedRowProduct :=
  Siegel2.AnalyticUniformization.zariski_closure_fibre_lift_proof
theorem analytic_uniformization_r_property (_o : AssemblyInputs) : Siegel2.AnalyticUniformization.BinaryField :=
  Siegel2.AnalyticUniformization.R.binaryField_holds
theorem component_aux_fact (_o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.IntegralScalingHeightBound :=
  PureShimura2.FunctionalTranscendence.integral_scaling_height
theorem component_combined_bound (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.SliceSubvarietyAndDimension :=
  PureShimura2.FunctionalTranscendence.exists_poly_eval_ne_zero (analytic_uniformization_holds2 o) (analytic_uniformization_auxiliary o) (exists_lift_to_zariski_closure o) (analytic_uniformization_r_property o) (component_aux_fact o)
theorem branch_main_assembly (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.FrameChartExistence :=
  branch_assembly_criterion o (analytic_uniformization_base o) (analytic_uniformization_aux o) (analytic_uniformization_r_bound o) (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (entrywise_analytic_primary o) (defining_matrix_height_bound4 o) (branch_matrix_consequence o) (component_combined_bound o)
theorem analytic_uniformization2 (o : AssemblyInputs) : PureShimura2.AnalyticUniformization :=
  branch_uniformization_from_inputs o (branch_period_coordinate_topology o) (branch_auxiliary_property o) (secondary_branch_condition o) (branch_elementary_fact o) (uniform_level_bound2 o) (branch_reduction_step o) (branch_top_consequence o) (branch_reduction_auxiliary o) (component_optimal_bound o) (branch_main_assembly o)
theorem transcendence_secondary_input (_o : AssemblyInputs) : Siegel2.existsUnitJacobianMinor :=
  Siegel2.AnalyticInputs2.polynomial_relations_of_derivations
theorem transcendence_bound_from_tangent_kernel (o : AssemblyInputs) : Siegel2.TranscendenceBoundFromTangentKernel :=
  Siegel2.AnalyticInputs2.tangent_kernel_trdeg_bound (transcendence_secondary_input o) (base_auxiliary_lemma o)
theorem height_size_comparisons2 (o : AssemblyInputs) : PureShimura2.F.HeightSizeComparisons :=
  PureShimura2.negStep.zilber_pink_main (transcendence_bound_from_tangent_kernel o) (lie_frame_property o) (lie_frame_bound o) (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o)
theorem algebraic_size_bounds (o : AssemblyInputs) : PureShimura2.F.hMulLe17 :=
  PureShimura2.negStep.special_closure_of_analytic_curve (lie_frame_property o) (f_lie_consequence o) (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (prime_filtration_assembly2 o) (analytic_uniformization2 o) (adjoint_pairs o) (f_basic_fact o) (adjoint_pairs_consequence o) (theta_height_parallelogram_bounds2 o) (prime_filtration_consequence2 o) (height_size_comparisons2 o)
theorem negative_step_bound (o : AssemblyInputs) : PureShimura2.AdaptedValuationEstimates :=
  PureShimura2.negStep.main_of_inputs10 (lie_frame_property o) (lie_frame_bound o) (f_lie_consequence o) (prime_filtration_assembly2 o) (preliminary_reduction o) (entrywise_b_consequence o) (finiteness_reduction o) (primary_estimate_combined o) (prime_filtration_consequence2 o) (algebraic_size_bounds o)
theorem point_bounds_auxiliary (_o : AssemblyInputs) : PureShimura2.LinearGroup.SchemeSpecializationReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.transcendence_assembly
theorem point_bounds_from_uniform (_o : AssemblyInputs) : PureShimura2.LinearGroup.GaloisTransportReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.main_descent_assembly
theorem level_three_stabilizer_fixes_lie_center (o : AssemblyInputs) : PureShimura2.F.hTwoLeC :=
  PureShimura2.TranscendenceData.level_three_stabilizer_fixes_lie_center_of_inputs (f_lie_input o) (lie_frame_property o) (f_lie_frame_consequence o) (f_lie_fact o)
theorem aux_generator_frobenius_norm (_o : AssemblyInputs) : PureShimura2.LinearGroup.FrobeniusNorm :=
  PureShimura2.LinearGroup.inverse_matching_holds
theorem aux_generator_field (_o : AssemblyInputs) : PureShimura2.LinearGroup.K :=
  PureShimura2.LinearGroup.k
theorem local_product_expansion_aux2 (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.ClosedCriterionImplication :=
  PureShimura2.HasLocalProductExpansion.hPrimeCase
theorem local_expansion_initial (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.ClosedSetReduction :=
  PureShimura2.HasLocalProductExpansion.closed_iff_and_separation
theorem local_expansion_property (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.GrowthBoundImplication :=
  PureShimura2.HasLocalProductExpansion.discriminant_estimates_le_bound
theorem local_product_expansion_basis (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.NumericalBounds :=
  local_expansion_property o (f_lie_input o) (entrywise_analytic_primary_input o) (local_expansion_lie_step o)
theorem local_expansion_main_bound (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.AutomorphicClosedSetCriterion :=
  local_expansion_initial o (f_lie_input o) (local_product_expansion_exists o) (local_expansion_auxiliary_bound2 o) (local_product_expansion_basis o)
theorem main_auxiliary_bound (o : AssemblyInputs) : PureShimura2.CharacterizationStatement :=
  local_product_expansion_aux2 o (f_lie_input o) (local_expansion_main_bound o)
theorem uniform_statement_consequence (o : AssemblyInputs) : PureShimura2.LinearGroup.PointMorphisms :=
  PureShimura2.LinearGroup.UniformStatement.pre_finiteness_statement_holds (main_auxiliary_bound o) (aux_generator_frobenius_norm o)
theorem finitely_generated_of_degree (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.PeakingApproximationHypothesis :=
  PureShimura2.EntrywiseAnalyticAt.P.local_approx_holds (entrywise_analytic_primary_input o) (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (lie_primary_property o) (branch_period_coordinate_topology o) (f_lie_input o)
theorem embedding_correspondence_criterion (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.boundedFormsVanishAtCusps :=
  PureShimura2.EntrywiseAnalyticAt.Y.orbit_statement_holds (normal_domain_automorphism_properties o) (entrywise_analytic_primary_input o)
theorem entrywise_y_assembly (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.Y.FiniteCuspCover :=
  PureShimura2.EntrywiseAnalyticAt.Y.finite_cusp_cover_holds (preliminary_reduction o) (normal_domain_automorphism_properties o) (f_lie_input o) (f_lie_fact o) (prime_filtration_family_bound o) (entrywise_analytic_primary_input o) (entrywise_p_property o) (entrywise_analytic_bound o)
theorem finitely_generated_of_degree_y (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover :=
  PureShimura2.EntrywiseAnalyticAt.Y.finitely_generated_of_cusp_cover (entrywise_y_assembly o)
theorem entrywise_stabilizes (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.stabilizes :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.boundedMeasurable_holds (algebraic_locus_of_holomorphic o) (level_three_special_set_spec o) (dominates_nine_ack_iterates2 o) (entrywise_finitely_generated o)
theorem finitely_generated_of_degree_analytic (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.homogeneousCoordinateModelExists :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.coordinate_model_of_stabilization (algebraic_locus_of_holomorphic o) (entrywise_finitely_generated o) (entrywise_stabilizes o)
theorem finitely_generated_of_degree_main (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.ThetaBaseWithDivisibleWeight :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.theta_base_of_structural_inputs (n_side_bounded_frobenius_prime o) (f_lie_input o) (lie_frame_property o) (branch_period_coordinate_topology o) (defining_matrix_height_bound4 o) (branch_matrix_consequence o) (entrywise_p_property o) (finitely_generated_of_degree o) (entrywise_y_consequence o) (embedding_correspondence_criterion o) (eventual_frame_cover o) (finitely_generated_of_degree_y o) (finitely_generated_of_degree_analytic o)
theorem finitely_generated_degree_consequence (o : AssemblyInputs) : PureShimura2.ThetaBaseExistence :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.base_proof (finitely_generated_of_degree_main o)
theorem correspondence_preserves_closed_sets (o : AssemblyInputs) : PureShimura2.LinearGroup.CorrespondencePreservesClosedSets :=
  PureShimura2.LinearGroup.UniformStatement.trace_height_bound (f_auxiliary_input o) (main_auxiliary_bound o) (aux_generator_frobenius_norm o)
theorem local_product_expansion_extra (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.TransferFromEqualityExpansion :=
  PureShimura2.HasLocalProductExpansion.stepIndex
theorem component_bounds_transfer2 (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.ComponentBoundsTransfer :=
  local_product_expansion_extra o (f_lie_input o)
theorem diagonal_absolute_value_estimates3 (o : AssemblyInputs) : PureShimura2.LinearGroup.DiagonalAbsoluteValueEstimates :=
  PureShimura2.LinearGroup.UniformStatement.slotLabels (finitely_generated_degree_consequence o) (main_auxiliary_bound o) (prime_filtration_assembly2 o) (f_lie_fact o) (prime_filtration_consequence o) (component_bounds_transfer2 o) (aux_generator_frobenius_norm o)
theorem component_base_fact (_o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.FinalBranchFromInputs :=
  PureShimura2.FunctionalTranscendence.final_branch_from_inputs
theorem branch_basic_fact (_o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.ZeroProductOnConnectedCover :=
  PureShimura2.FunctionalTranscendence.analytic_product_zero_dichotomy
theorem connected_prime_locus (o : AssemblyInputs) : PureShimura2.FunctionalTranscendence.ConnectedPrimeLocusLift :=
  PureShimura2.FunctionalTranscendence.connected_prime_locus_lift_holds (algebraic_locus_of_holomorphic o)
theorem prime_filtration_family (o : AssemblyInputs) : PureShimura2.PrimeFiltrationFamily :=
  component_base_fact o (branch_period_coordinate_topology o) (defining_matrix_height_bound4 o) (optimal_analytic_uniformization o) (branch_basic_fact o) (connected_prime_locus o) (branch_reduction_step o) (component_optimal_bound o)
theorem general_position_density (o : AssemblyInputs) : PureShimura2.F.GeneralPositionDensity :=
  PureShimura2.PrimeFiltrationFamily.generalPosition_of_inputs (f_lie_input o) (lie_frame_bound o) (f_lie_fact o) (local_product_expansion_exists o) (prime_filtration_consequence o)
theorem aux_generator_uniform_statement (o : AssemblyInputs) : PureShimura2.LinearGroup.ValuativeCertificate :=
  PureShimura2.LinearGroup.UniformStatement.widthFactor (lie_frame_property o) (f_lie_frame_consequence o) (level_three_stabilizer_fixes_lie_center o) (aux_generator_frobenius_norm o)
theorem uniform_statement_main (o : AssemblyInputs) : PureShimura2.LinearGroup.growthStatement :=
  PureShimura2.LinearGroup.UniformStatement.hPowerLower2 (finitely_generated_degree_consequence o) (main_auxiliary_bound o) (prime_filtration_family o) (prime_filtration_assembly2 o) (f_lie_frame_consequence o) (general_position_density o) (local_expansion_auxiliary_bound2 o) (aux_generator_frobenius_norm o) (correspondence_preserves_closed_sets o) (diagonal_absolute_value_estimates3 o) (aux_generator_uniform_statement o)
theorem minimal_lie_domain_galois_transport (o : AssemblyInputs) : PureShimura2.LinearGroup.MinimalLieDomainGaloisTransport :=
  PureShimura2.LinearGroup.UniformStatement.height_bound_of_offdiag (finitely_generated_degree_consequence o) (prime_filtration_assembly2 o) (lie_frame_property o) (lie_frame_bound o) (f_lie_frame_consequence o) (f_lie_fact o) (prime_filtration_consequence o) (level_three_stabilizer_fixes_lie_center o) (aux_generator_field o) (aux_generator_frobenius_norm o) (correspondence_preserves_closed_sets o) (diagonal_absolute_value_estimates3 o) (uniform_statement_main o)
theorem aux_generator_uniform_points (_o : AssemblyInputs) : PureShimura2.LinearGroup.InertiaFinitenessReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.galois_reduction_assembly
theorem aux_generator_basic2 (_o : AssemblyInputs) : PureShimura2.LinearGroup.Transfer4 :=
  PureShimura2.LinearGroup.hIgnore
theorem bounded_symplectic_diagonalization4 (_o : AssemblyInputs) : PureShimura2.LinearGroup.BoundedSymplecticDiagonalization :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.exists_iterated_contraction
theorem aux_generator_subfamily (_o : AssemblyInputs) : PureShimura2.LinearGroup.ProductDatumExists :=
  PureShimura2.LinearGroup.isChartPlace.posDef_succ_smul_sub_of_form_le
theorem chart_place_property (o : AssemblyInputs) : PureShimura2.LinearGroup.productCompat :=
  PureShimura2.LinearGroup.isChartPlace.integerLogHeight (n_side_bounded_frobenius_prime o) (f_lie_input o)
theorem linear_group_bounded_entries (o : AssemblyInputs) : PureShimura2.LinearGroup.BoundedEntries :=
  PureShimura2.LinearGroup.SubmoduleModel.pm (chart_place_property o)
theorem chart_place_consequence (o : AssemblyInputs) : PureShimura2.LinearGroup.ProductClosedSetsViaThetaProducts :=
  PureShimura2.LinearGroup.isChartPlace.product_theta_base_assembly (n_side_bounded_frobenius_prime o) (entrywise_analytic_primary_input o) (f_lie_input o) (finitely_generated_degree_consequence o) (main_auxiliary_bound o)
theorem aux_generator_size_bound (o : AssemblyInputs) : PureShimura2.LinearGroup.hasSizeBound :=
  PureShimura2.LinearGroup.SubmoduleModel.componentInterval (aux_generator_subfamily o) (linear_group_bounded_entries o) (chart_place_consequence o) (aux_generator_frobenius_norm o)
theorem aux_generator_condition (_o : AssemblyInputs) : PureShimura2.LinearGroup.MatrixTransportAxioms :=
  PureShimura2.LinearGroup.pair_matching_compatibility
theorem aux_generator_reduction_holds (_o : AssemblyInputs) : PureShimura2.LinearGroup.LinearLeafMapIntoTarget :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.reduction_holds
theorem product_compatibility3 (_o : AssemblyInputs) : PureShimura2.LinearGroup.ProductCompatibility3 :=
  PureShimura2.LinearGroup.isChartPlace.productCompatibility_holds
theorem aux_generator_contraction (o : AssemblyInputs) : PureShimura2.LinearGroup.PairedLeafTransport :=
  PureShimura2.LinearGroup.SubmoduleModel.evalGraphClosure (aux_generator_frobenius_norm o) (minimal_lie_domain_galois_transport o) (aux_generator_reduction_holds o) (product_compatibility3 o)
theorem submodule_system_property (_o : AssemblyInputs) : PureShimura2.LinearGroup.IsogenyImageLevelCompatibility :=
  PureShimura2.LinearGroup.SubmoduleModel.mul_eq_smul_one_of_reverse
theorem projective_height_laws2 (o : AssemblyInputs) : PureShimura2.LinearGroup.ProjectiveHeightLaws :=
  PureShimura2.LinearGroup.SubmoduleModel.height_properties_of_number_field_eq (aux_generator_frobenius_norm o) (aux_generator_condition o) (bounded_symplectic_diagonalization4 o) (aux_generator_reduction_holds o) (aux_generator_contraction o) (submodule_system_property o)
theorem aux_generator_basic (_o : AssemblyInputs) : PureShimura2.LinearGroup.RootMultiplicativeSeparation :=
  PureShimura2.LinearGroup.RootMultiplicativeCharacters.ratIndicator
theorem special_point_fixing_automorphism2 (o : AssemblyInputs) : PureShimura2.LinearGroup.SpecialPointFixingAutomorphism :=
  PureShimura2.LinearGroup.SpecialPointFixing.shiftOverlap (aux_generator_basic o)
theorem aux_generator_count_bound (o : AssemblyInputs) : PureShimura2.LinearGroup.ChartVariationExists :=
  PureShimura2.LinearGroup.CoordinateAgreement.reduction_main2 (aux_generator_frobenius_norm o) (aux_generator_basic2 o) (projective_height_laws2 o) (special_point_fixing_automorphism2 o)
theorem wronskian_nonvanishing (o : AssemblyInputs) : PureShimura2.LinearGroup.WronskianNonvanishing :=
  PureShimura2.LinearGroup.Ab.finiteness_main (lie_primary_property o) (lie_secondary_property o) (lie_frame_property o)
theorem wronskian_galois_equivariance (o : AssemblyInputs) : PureShimura2.LinearGroup.WronskianGaloisEquivariance :=
  PureShimura2.LinearGroup.FunctionalRelations.disjoint_center (n_side_bounded_frobenius_prime o) (lie_frame_property o) (entrywise_p_property o) (f_entrywise_consequence o) (defining_matrix_height_bound4 o) (branch_matrix_consequence o) (aux_generator_frobenius_norm o)
theorem aux_generator_special_linear2 (o : AssemblyInputs) : PureShimura2.LinearGroup.SL :=
  PureShimura2.LinearGroup.Ab.certificateBoxes (lie_primary_property o) (lie_secondary_property o) (entrywise_analytic_primary_input o) (branch_period_coordinate_topology o) (defining_matrix_height_bound4 o) (submodule_system_property o)
theorem abelian_auxiliary_assembly (o : AssemblyInputs) : PureShimura2.LinearGroup.GaloisEquivarianceOfCharpoly :=
  PureShimura2.LinearGroup.Ab.jacobian_det_ne_zero_of_relations (entrywise_analytic_primary_input o) (branch_period_coordinate_topology o) (f_lie_input o) (aux_generator_frobenius_norm o) (wronskian_nonvanishing o) (wronskian_galois_equivariance o) (aux_generator_special_linear2 o)
theorem aux_generator_uniform_bound (o : AssemblyInputs) : PureShimura2.LinearGroup.GeneralFrobAndReductionSpec :=
  PureShimura2.LinearGroup.CoordinateAgreement.reduction_chain_assembly (aux_generator_frobenius_norm o) (aux_generator_basic2 o) (aux_generator_size_bound o) (projective_height_laws2 o) (special_point_fixing_automorphism2 o) (abelian_auxiliary_assembly o)
theorem aux_reduction_assembly (o : AssemblyInputs) : PureShimura2.F.InertiaFiniteness :=
  aux_generator_uniform_points o (aux_generator_frobenius_norm o) (aux_generator_field o) (aux_generator_basic2 o) (bounded_symplectic_diagonalization4 o) (aux_generator_size_bound o) (aux_generator_count_bound o) (aux_generator_uniform_bound o)
theorem uniform_point_bounds (o : AssemblyInputs) : PureShimura2.GaloisTransportOfLieDomains :=
  point_bounds_from_uniform o (lie_frame_property o) (lie_frame_bound o) (f_lie_frame_consequence o) (f_lie_consequence o) (lie_frame_derived o) (level_three_stabilizer_fixes_lie_center o) (aux_generator_frobenius_norm o) (aux_generator_field o) (uniform_statement_consequence o) (minimal_lie_domain_galois_transport o) (aux_reduction_assembly o)
theorem level_three_special_set (o : AssemblyInputs) : PureShimura2.LevelThreeSpecialSetSpec :=
  point_bounds_auxiliary o (domain_automorphism_consequence o) (domain_extra_fact o) (f_lie_input o) (f_lie_consequence o) (f_lie_fact o) (lie_frame_derived o) (prime_filtration_exists o) (prime_filtration_consequence2 o) (local_expansion_auxiliary_bound2 o) (preliminary_reduction o) (prime_filtration_assembly2 o) (uniform_point_bounds o)
theorem placement_structure_derived (o : AssemblyInputs) : PureShimura2.G.SpecialClosureCountableCover :=
  PureShimura2.PrimeFiltrationFamily.lie_domain_cover_of_algebraicity (f_adjoint_consequence o) (f_lie_input o) (lie_frame_bound o) (f_lie_fact o) (prime_filtration_assembly2 o)
theorem placement_comparison_derived (o : AssemblyInputs) : PureShimura2.G.GeometryFromTransportAndInverse :=
  PureShimura2.G.interp (adjoint_pairs o) (f_basic_fact o) (adjoint_pairs_consequence o) (theta_height_parallelogram_bounds2 o) (base_auxiliary_lemma o)
theorem placement_base_input (_o : AssemblyInputs) : PureShimura2.G.FlowBoundFromFactorization :=
  PureShimura2.G.flow_dimension_from_factorization
theorem placement_auxiliary_input (_o : AssemblyInputs) : PureShimura2.G.HolomorphicFlowExists :=
  PureShimura2.G.HolomorphicFlow.ode_mem_invariant
theorem placement_structure_refined (o : AssemblyInputs) : PureShimura2.G.TranscendenceData :=
  PureShimura2.G.FactorizationProof2.coordinateTransformDerivatives (adjoint_pairs o) (f_auxiliary_fact o)
theorem placement_from_base_input (o : AssemblyInputs) : PureShimura2.G.zariskiLimit :=
  placement_base_input o (domain_automorphism_properties2 o) (placement_auxiliary_input o) (placement_structure_refined o)
theorem invariant_placement_size (o : AssemblyInputs) : PureShimura2.G.HasInvariantPlacementSize :=
  PureShimura2.G.hgZero2 (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (entrywise_analytic_primary o) (defining_matrix_height_bound4 o) (branch_matrix_consequence o)
theorem placement_size_consequence (o : AssemblyInputs) : PureShimura2.G.AnalyticCurveStatement :=
  PureShimura2.FunctionalTranscendence.filteredWindow (adjoint_pairs o) (f_basic_fact o) (adjoint_pairs_consequence o) (analytic_uniformization_auxiliary o) (exists_lift_to_zariski_closure o) (analytic_uniformization_r_property o) (component_aux_fact o) (optimal_analytic_uniformization o) (branch_period_coordinate_topology o) (component_optimal_bound o)
theorem analytic_charts (o : AssemblyInputs) : PureShimura2.G.AnalyticProjectionSections :=
  PureShimura2.AdjointCharts.analytic_charts_of_domain_properties (lie_frame_property o) (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (n_side_consequence o)
theorem arc_bound_from_adjoint_charts (o : AssemblyInputs) : PureShimura2.G.TranscendenceDegreeComparison :=
  PureShimura2.AdjointCharts.arc_bound_of_chart_properties (base_auxiliary_lemma o) (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o)
theorem bounded_seminorm_kernel_generators (o : AssemblyInputs) : PureShimura2.G.BoundedSeminormKernelGenerators :=
  PureShimura2.G.GraphRelations.rel (n_side_bounded_frobenius_prime o) (entrywise_analytic_primary_input o) (f_lie_input o) (finitely_generated_degree_consequence o) (prime_filtration_assembly2 o)
theorem placement_from_comparison (o : AssemblyInputs) : PureShimura2.G.FinitenessStatement2 :=
  placement_comparison_derived o (placement_from_base_input o) (branch_period_coordinate_topology o) (invariant_placement_size o) (placement_size_consequence o) (analytic_charts o) (arc_bound_from_adjoint_charts o) (bounded_seminorm_kernel_generators o) (placement_structure_derived o) (analytic_uniformization2 o) (prime_filtration_assembly2 o) (f_lie_input o) (f_lie_fact o)
theorem aux_generator_extra (_o : AssemblyInputs) : PureShimura2.LinearGroup.DominatingRationalVectorExists :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.exists_point5
theorem aux_generator_property (_o : AssemblyInputs) : PureShimura2.LinearGroup.HeightSizeComparisons :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.zilber_pink_main
theorem integral_scaling_height_bound3 (_o : AssemblyInputs) : PureShimura2.LinearGroup.IntegralScalingHeightBound :=
  PureShimura2.LinearGroup.hCombined3
theorem point_bounds_from_uniform2 (o : AssemblyInputs) : PureShimura2.LinearGroup.SelfCorrespondencePreservesLeafSpace :=
  PureShimura2.LinearGroup.CoordinateAgreement.self_correspondence_preserves_leaves (integral_scaling_height_bound3 o) (lie_frame_property o) (aux_generator_frobenius_norm o) (aux_generator_field o) (uniform_statement_consequence o) (minimal_lie_domain_galois_transport o)
theorem point_bounds_from_factorization (o : AssemblyInputs) : PureShimura2.LinearGroup.hMulLe17 :=
  PureShimura2.LinearGroup.CoordinateAgreement.special_closure_of_analytic_curve (level_three_stabilizer_fixes_lie_center o) (aux_generator_frobenius_norm o) (aux_generator_field o) (aux_generator_basic2 o) (uniform_statement_consequence o) (minimal_lie_domain_galois_transport o) (aux_generator_size_bound o) (aux_generator_count_bound o) (point_bounds_from_uniform2 o)
theorem aux_generator_fact (_o : AssemblyInputs) : PureShimura2.LinearGroup.BlockStatementFamily :=
  PureShimura2.LinearGroup.HeightBoundedSubspaces.scaleChain
theorem transcendence_primary_input (_o : AssemblyInputs) : Siegel2.WeightedSlTwoNormEstimate :=
  Siegel2.inverse_weighted_coercivity
theorem aux_generator_preliminary (o : AssemblyInputs) : PureShimura2.LinearGroup.IntertwinerEntryBound :=
  PureShimura2.LinearGroup.EffectiveHeightBounds4.standardProductBasis (transcendence_primary_input o) (base_supporting_fact o) (transcendence_reduction_input o)
theorem aux_generator_reduction_consequence (o : AssemblyInputs) : PureShimura2.LinearGroup.hBetaLe5 :=
  PureShimura2.LinearGroup.EffectiveHeightBounds4.hEstimate13 (finiteness_reduction o) (f_lie_input o) (lie_frame_property o) (lie_frame_bound o) (f_lie_frame_consequence o) (f_lie_fact o) (bounded_symplectic_diagonalization4 o) (aux_generator_fact o) (aux_generator_preliminary o)
theorem paired_row_bound (o : AssemblyInputs) : PureShimura2.LinearGroup.ValuationMatrixBounds :=
  PureShimura2.LinearGroup.CoordinateAgreement.zilber_pink_of_orthogonal_to_both (imported_paired_row_product o)
theorem point_bounds_lie_consequence (o : AssemblyInputs) : PureShimura2.LinearGroup.StepDescentProperty :=
  PureShimura2.LinearGroup.CoordinateAgreement.all_statements_of_orthogonal_to_both (f_lie_input o) (lie_frame_property o) (f_lie_frame_consequence o) (f_lie_fact o)
theorem aux_generator_relation_axioms (o : AssemblyInputs) : PureShimura2.LinearGroup.relationAxioms :=
  PureShimura2.LinearGroup.EffectiveHeightBounds4.both_finiteness_of_orthogonality (preliminary_reduction o) (finiteness_reduction o) (f_lie_input o) (lie_frame_bound o) (f_lie_fact o) (aux_generator_fact o) (point_bounds_lie_consequence o)
theorem local_product_expansion_secondary (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.AnalyticClosedComparisonImplication :=
  PureShimura2.HasLocalProductExpansion.left_supplement_of_base
theorem local_expansion_refinement (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.AnalyticFrameCoordinates :=
  local_product_expansion_secondary o (f_lie_input o) (local_expansion_lie_step o) (local_expansion_auxiliary_bound2 o)
theorem local_product_expansion_fact (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.HomogeneousComparisonImplication :=
  PureShimura2.HasLocalProductExpansion.height_bound_of_coordinate_selection
theorem local_expansion_pairing (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.BoundedRepresentativesImplication :=
  PureShimura2.HasLocalProductExpansion.localPairing
theorem local_product_expansion_basic (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.TranscendenceBoundImplication :=
  PureShimura2.HasLocalProductExpansion.exists_lift_embedding
theorem local_product_expansion_estimate2 (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.WeakSpecialTranscendenceBound :=
  local_product_expansion_basic o (adjoint_pairs o) (f_basic_fact o) (adjoint_pairs_consequence o) (lie_frame_property o) (prime_filtration_assembly2 o)
theorem local_expansion_integrality (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.IntegralityOverThetaRing :=
  PureShimura2.HasLocalProductExpansion.int
theorem local_expansion_integral_step (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.AlgebraicRelationProperty :=
  local_expansion_integrality o (f_lie_input o) (local_expansion_auxiliary_bound2 o) (local_product_expansion_basis o)
theorem local_expansion_auxiliary (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.IntegralExtensionPreservesRank :=
  PureShimura2.HasLocalProductExpansion.monic_relation_dim_transfer
theorem local_expansion_main (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.boundedRepresentatives :=
  local_expansion_pairing o (algebraic_locus_of_holomorphic o) (f_lie_input o) (lie_frame_property o) (lie_frame_bound o) (prime_filtration_consequence o) (component_bounds_transfer2 o) (local_product_expansion_exists o) (local_expansion_auxiliary_bound2 o) (local_product_expansion_basis o) (local_expansion_lie_consequence o) (local_product_expansion_consequence o) (local_product_expansion_estimate2 o) (local_expansion_integral_step o) (local_expansion_auxiliary o)
theorem local_expansion_assembly (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.HomogeneousHeightComparison :=
  local_product_expansion_fact o (f_lie_input o) (lie_frame_property o) (local_product_expansion_basis o) (local_expansion_main_bound o) (local_expansion_main o)
theorem mixed_shimura_reduction (_o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.mixedShimuraReduction :=
  PureShimura2.HasLocalProductExpansion.intStep
theorem successor_step (o : AssemblyInputs) : Siegel2.F.ApproximateQuadraticFormPrinciple :=
  Siegel2.F.special_defect_principle (theta_height_parallelogram_bounds2 o)
theorem local_expansion_frame_consequence (o : AssemblyInputs) : PureShimura2.HasLocalProductExpansion.HoldsForArithmeticSubgroups :=
  (mixed_shimura_reduction o (theta_height_parallelogram_bounds2 o) (successor_step o) (quotient_by_group_transfer o) (adjoint_pairs_consequence o) (f_adjoint_consequence o) (f_lie_input o) (lie_frame_property o) (f_lie_fact o) (prime_filtration_assembly2 o) (main_auxiliary_bound o) (component_bounds_transfer2 o) (local_expansion_auxiliary_bound2 o) (local_expansion_main_bound o) (local_expansion_refinement o) (local_expansion_assembly o)).1 (finitely_generated_degree_consequence o)
theorem top_paired_row_bound (o : AssemblyInputs) : PureShimura2.Top.RelativeScaledBasisBound :=
  PureShimura2.Top.CoordinateFieldGrowth.eval2 (f_base_frame_consequence o) (domain_automorphism_consequence o) (imported_paired_row_product o)
theorem submodule_system_consequence (o : AssemblyInputs) : PureShimura2.LinearGroup.positiveRepresentationTraceBounds :=
  PureShimura2.LinearGroup.SubmoduleModel.leftLeaf (domain_automorphism_consequence o) (domain_extra_fact o) (lie_frame_bound o) (f_lie_consequence o) (lie_frame_derived o) (aux_reduction_assembly o) (local_expansion_auxiliary_bound2 o) (finitely_generated_degree_consequence o) (main_auxiliary_bound o) (prime_filtration_assembly2 o) (chart_place_consequence o) (product_compatibility3 o)
theorem top_contraction_bound (o : AssemblyInputs) : PureShimura2.Top.HeightTransfer4 :=
  PureShimura2.Top.FieldGrowthTransfer.degree4 (top_paired_row_bound o) (lie_frame_derived o) (aux_generator_subfamily o) (chart_place_property o) (product_compatibility3 o) (bounded_symplectic_diagonalization4 o) (submodule_system_consequence o)
theorem top_shared_consequence (o : AssemblyInputs) : PureShimura2.Top.kernelBoundTransfer :=
  PureShimura2.Top.ProductDatumLevels.main_theorem6 (preliminary_reduction o) (finiteness_reduction o) (f_lie_input o) (lie_frame_property o) (f_lie_fact o)
theorem translation_invariant_size_aux (_o : AssemblyInputs) : PureShimura2.hasTranslationInvariantSize.FixingEndomorphismProperties :=
  PureShimura2.hasTranslationInvariantSize.fixing_endomorphism_properties_hold
theorem translation_size_consequence (o : AssemblyInputs) : PureShimura2.ZilberPinkStatement2.maximalAtypicalReduction :=
  PureShimura2.ZilberPinkStatement2.maximal_atypical_reduction_holds (domain_automorphism_properties2 o) (domain_automorphism_consequence o) (bounded_degree_specialization o) (theta_height_parallelogram_bounds2 o) (f_auxiliary_input o) (quotient_by_group_transfer o) (f_basic_fact o) (adjoint_pairs_consequence o) (domain_extra_fact o) (f_adjoint_consequence o) (dyadic_theta_dependence3 o) (unramified_discriminant o) (dyadic_theta_dependence_property o) (imported_paired_row_product o) (uniform_height_or_subspace_relation o) (transcendence_automorphism_bound o) (f_lie_input o) (lie_frame_property o) (lie_frame_bound o) (f_lie_frame_consequence o) (f_lie_consequence o) (f_lie_fact o) (lie_frame_derived o) (prime_filtration_consequence o) (prime_filtration_consequence2 o) (preliminary_reduction o) (finiteness_reduction o) (prime_filtration_assembly2 o) (negative_step_bound o) (level_three_special_set o) (main_auxiliary_bound o) (placement_structure_derived o) (placement_from_comparison o) (aux_generator_frobenius_norm o) (aux_generator_extra o) (aux_generator_property o) (point_bounds_from_factorization o) (aux_generator_reduction_consequence o) (paired_row_bound o) (point_bounds_lie_consequence o) (aux_generator_relation_axioms o) (component_bounds_transfer2 o) (local_expansion_auxiliary_bound2 o) (local_expansion_main_bound o) (local_expansion_refinement o) (local_expansion_assembly o) (local_expansion_frame_consequence o) (top_contraction_bound o) (top_shared_consequence o) (translation_invariant_size_aux o)
theorem core_hypothesis (o : AssemblyInputs) : AnalyticNumberTheoryInputs.UniformDedekindZetaZeroFreeRegion :=
  o.primeCount
theorem bounded_frobenius_prime2 (o : AssemblyInputs) : AnalyticNumberTheoryInputs.BoundedFrobeniusPrime :=
  o.frobPrime
theorem zeta_and_frobenius_bounds (o : AssemblyInputs) : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds :=
  ⟨(core_hypothesis o), (bounded_frobenius_prime2 o)⟩
theorem bounded_frobenius_prime_of_zilber_pink (o : AssemblyInputs) : PureShimura2.E.BoundedFrobeniusPrime :=
  ZilberPinkReduction.bounded_frobenius_prime (zeta_and_frobenius_bounds o)
theorem auxiliary_base_fact (_o : AssemblyInputs) : PureShimura2.PadicFrobeniusLift.CoordinateDenominatorBound :=
  PureShimura2.PadicFrobeniusLift.sum_product_of_injective_placement
theorem top_base_fact (_o : AssemblyInputs) : PureShimura2.Top.affineSubspaceLiftFromInputs :=
  PureShimura2.Top.U.affineLift_of_inputs
theorem lie_bounded_full_frame_exists (o : AssemblyInputs) : PureShimura2.Lie.boundedFullFrameExists :=
  PureShimura2.LT.fix_advice (lie_frame_derived o) (domain_automorphism_properties2 o)
theorem top_lie_transfer (o : AssemblyInputs) : PureShimura2.Top.rationalEmbeddingExtension :=
  PureShimura2.LT.A.matrix_ext_of_dot_mul_vec (domain_automorphism_consequence o)
theorem lie_residue_power_lifting (o : AssemblyInputs) : PureShimura2.Lie.ResiduePowerLifting :=
  PureShimura2.Top.residuePowerLifting (top_lie_transfer o)
theorem finiteness_lie_branch_holds (_o : AssemblyInputs) : PureShimura2.Lie.MinusculeAbelianDichotomy :=
  PureShimura2.Lie.minuscule_abelian_dichotomy
theorem top_uniform_bound (o : AssemblyInputs) : PureShimura2.Top.boundedQuotientFamily :=
  PureShimura2.Top.U.exists_scaled_trace_projection (lie_primary_property o)
theorem top_aux_fact (_o : AssemblyInputs) : PureShimura2.Top.boundedAbelianFrameLift :=
  PureShimura2.LT.M.framework_result_of_typeA
theorem top_bounded_common_field_extension (_o : AssemblyInputs) : PureShimura2.Top.boundedCommonFieldExtension :=
  PureShimura2.Top.RealRootApproximation.hundred_le_lam
theorem block_diagonal_factorization3 (_o : AssemblyInputs) : PureShimura2.Top.BlockDiagonalFactorization :=
  PureShimura2.Top.U.pairing5
theorem lie_move_property (_o : AssemblyInputs) : PureShimura2.Lie.boundedWeightRealization :=
  PureShimura2.LT.A.move
theorem dimension_ultraproduct2 (o : AssemblyInputs) : PureShimura2.Top.DimensionUltraproduct :=
  PureShimura2.Top.U.up (lie_primary_property o) (top_lie_transfer o) (lie_move_property o)
theorem dimension_top_assembly (o : AssemblyInputs) : PureShimura2.Top.boundedAffineSubspaceLift :=
  top_base_fact o (lie_primary_property o) (lie_secondary_property o) (lie_bounded_full_frame_exists o) (lie_residue_power_lifting o) (finiteness_lie_branch_holds o) (top_uniform_bound o) (top_aux_fact o) (top_bounded_common_field_extension o) (block_diagonal_factorization3 o) (dimension_ultraproduct2 o)
theorem lattice_model_property (_o : AssemblyInputs) : PureShimura2.LatticeModel.LevelSubgroupEtaleReduction :=
  PureShimura2.LatticeModel.level_subgroup_etale_reduction_holds
theorem lattice_model_aux2 (_o : AssemblyInputs) : PureShimura2.LatticeModel.boundedFiberWitnesses :=
  PureShimura2.LatticeModel.bounded_fiber_witnesses_holds
theorem unique_frobenius_lift (_o : AssemblyInputs) : PureShimura2.LatticeModel.UniqueFrobeniusLift :=
  PureShimura2.IsPrimrecBoundedIndex.hasActiveRole
theorem lattice_model_aux_bound (_o : AssemblyInputs) : PureShimura2.LatticeModel.TransportNaturalUnderChartMaps :=
  PureShimura2.IsPrimrecBoundedIndex.exists_aux_bound_of_ack_estimates
theorem lattice_model_basic2 (_o : AssemblyInputs) : PureShimura2.LatticeModel.HasInvariantPlacementSize :=
  PureShimura2.IsPrimrecBoundedIndex.hgZero2
theorem lattice_model_auxiliary (o : AssemblyInputs) : PureShimura2.LatticeModel.frobeniusLiftsExist :=
  PureShimura2.LatticeModel.Witness.frobeniusLift_package_of_inputs (unique_frobenius_lift o) (lattice_model_aux_bound o) (lattice_model_basic2 o)
theorem lattice_parameter_fiber (_o : AssemblyInputs) : PureShimura2.LatticeModel.factorization3 :=
  PureShimura2.IsPrimrecBoundedIndex.parameterFiber
theorem frobenius_weight_compatibility (o : AssemblyInputs) : PureShimura2.hasTranslationInvariantSize.FrobeniusWeightCompatibility :=
  PureShimura2.hasTranslationInvariantSize.hTransfer5 (lattice_model_property o) (lattice_model_aux2 o) (f_lie_input o) (level_three_stabilizer_fixes_lie_center o) (aux_generator_frobenius_norm o) (translation_invariant_size_aux o) (lattice_model_auxiliary o) (unique_frobenius_lift o) (lattice_model_aux_bound o) (lattice_parameter_fiber o) (lattice_model_basic2 o)
theorem weight_structure_input (_o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.MainStatement5 :=
  PureShimura2.isBoundedMeasurable2.main_theorem_holds
theorem factorization_data_consequence (o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.LevelThreeActsFreely :=
  PureShimura2.Lattice3.IsRelated2.of_algebraic_integer_galois (level_three_stabilizer_fixes_lie_center o)
theorem point_count_hypotheses2 (o : AssemblyInputs) : PureShimura2.FrobeniusNorm.G.PointCountHypotheses :=
  PureShimura2.Lattice3.IsRelated2.hyperUltrafilter (lie_primary_property o) (lie_secondary_property o) (entrywise_analytic_primary_input o) (branch_period_coordinate_topology o) (defining_matrix_height_bound4 o) (lie_frame_property o) (f_lie_fact o) (lie_frame_derived o) (aux_reduction_assembly o) (factorization_data_consequence o) (domain_automorphism_consequence o) (branch_matrix_consequence o) (wronskian_nonvanishing o) (wronskian_galois_equivariance o) (entrywise_p_property o) (f_entrywise_consequence o) (component_bounds_transfer2 o) (local_expansion_main_bound o) (aux_generator_size_bound o) (projective_height_laws2 o)
theorem frobenius_norm_group_consequence (o : AssemblyInputs) : PureShimura2.FrobeniusNorm.modelInputsFromAnalyticInputs :=
  PureShimura2.FrobeniusNorm.G.mainTheorem_of_pointCount (point_count_hypotheses2 o)
theorem frobenius_norm_base_input (_o : AssemblyInputs) : PureShimura2.FrobeniusNorm.ExistsFieldConstruction :=
  PureShimura2.FrobeniusNorm.W.bigraded_power_criterion
theorem frobenius_norm_g_property (_o : AssemblyInputs) : PureShimura2.FrobeniusNorm.analyticDivisionProperty :=
  PureShimura2.FrobeniusNorm.G.exists_complex_compatible_form
theorem frobenius_norm_g_bound (o : AssemblyInputs) : PureShimura2.FrobeniusNorm.ComponentBoundsAssembly :=
  PureShimura2.FrobeniusNorm.G.component_bounds_assembly (lie_primary_property o) (lie_secondary_property o) (branch_period_coordinate_topology o) (defining_matrix_height_bound4 o)
theorem matrix_structure_derived (o : AssemblyInputs) : PureShimura2.MatrixGroup.ExistsJointDomainModels :=
  (frobenius_norm_group_consequence o (frobenius_norm_base_input o) (frobenius_norm_g_property o) (frobenius_norm_g_bound o)).1
theorem reduction_denominator_bound2 (_o : AssemblyInputs) : PureShimura2.MatrixGroup.ReductionDenominatorBound :=
  PureShimura2.MatrixGroup.importedConstantZero.patchState
theorem full_model_reduction_above2 (o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.FullModelReductionAbove :=
  PureShimura2.Lattice3.IsRelated2.full_model_reduction_of_tower (reduction_denominator_bound2 o)
theorem pair_model_basic (_o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.explicitStabilizerConstants :=
  PureShimura2.isBoundedMeasurable2.linear_combination_not_torsion
theorem pair_model_property3 (_o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.KummerInertiaRootGeneration :=
  PureShimura2.isBoundedMeasurable2.pairModel_property
theorem reduction_base_fact (_o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.ReductionTransferUnderTranslation :=
  PureShimura2.isBoundedMeasurable2.scaled_translate_of_good_reduction
theorem reduction_aux_fact (_o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.LevelTransport :=
  PureShimura2.isBoundedMeasurable2.hkBound6
theorem reduction_extra_fact (_o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.ModelProjectionProperties :=
  PureShimura2.isBoundedMeasurable2.model_projection_properties
theorem frobenius_norm_b_bound (o : AssemblyInputs) : PureShimura2.FrobeniusNorm.ModularFormStatement :=
  PureShimura2.FrobeniusNorm.B.frobenius_norm_assembly (domain_automorphism_consequence o) (lie_frame_property o) (lie_frame_derived o) (aux_reduction_assembly o) (local_expansion_auxiliary_bound2 o) (frobenius_norm_g_bound o)
theorem frobenius_norm_b_property (_o : AssemblyInputs) : PureShimura2.FrobeniusNorm.invariantIntegralityAtPrimes :=
  PureShimura2.FrobeniusNorm.B.invariant_integrality_holds
theorem frobenius_norm_b_consequence (o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.ReductionMatchesSubfamily :=
  PureShimura2.FrobeniusNorm.B.chart_assembly_holds (frobenius_norm_b_bound o) (frobenius_norm_b_property o)
theorem submodule_system_fact (_o : AssemblyInputs) : PureShimura2.LinearGroup.PairedTransportReduction :=
  PureShimura2.LinearGroup.SubmoduleModel.solveDeterminedBy
theorem aux_contraction_assembly (o : AssemblyInputs) : PureShimura2.GaloisTransportOfHomomorphisms :=
  submodule_system_fact o (f_lie_frame_consequence o) (aux_generator_frobenius_norm o) (aux_generator_field o) (aux_generator_basic2 o) (aux_generator_condition o) (bounded_symplectic_diagonalization4 o) (aux_generator_reduction_holds o) (aux_generator_size_bound o) (aux_generator_contraction o) (aux_generator_count_bound o) (aux_generator_uniform_bound o)
theorem bounded_weight_realization2 (o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.boundedWeightRealization :=
  PureShimura2.isBoundedMeasurable2.move (aux_contraction_assembly o)
theorem weight_realization_auxiliary (_o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.SpecialResiduesFromInputs :=
  PureShimura2.isBoundedMeasurable2.special_residues_of_inputs
theorem uniform_point_bounds_aux (_o : AssemblyInputs) : PureShimura2.LinearGroup.PositiveFormRigidityReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.chart_reduction_assembly
theorem uniform_point_bounds_assembly (o : AssemblyInputs) : PureShimura2.StabilizerFixesCentralizerModLevel :=
  uniform_point_bounds_aux o (integral_scaling_height_bound3 o) (aux_generator_frobenius_norm o) (aux_generator_basic2 o) (bounded_symplectic_diagonalization4 o) (aux_generator_size_bound o) (aux_generator_count_bound o)
theorem weight_realization_consequence (o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.TranscendenceStatement :=
  PureShimura2.isBoundedMeasurable2.exists_root_of_pow_eq (bounded_symplectic_diagonalization4 o)
theorem reduction_combined_step (o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.SpecialPointsUniformResidues :=
  weight_realization_auxiliary o (domain_automorphism_consequence o) (lie_frame_derived o) (aux_reduction_assembly o) (factorization_data_consequence o) (uniform_point_bounds_assembly o) (weight_realization_consequence o)
theorem weight_comparison_input (_o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.GoodReductionResiduesFromInputs :=
  PureShimura2.isBoundedMeasurable2.good_reduction_residues_of_inputs
theorem pair_model_star (_o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.vanishingCriterion :=
  PureShimura2.isBoundedMeasurable2.star
theorem pair_model_fact (_o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.ModelTransitionBounds :=
  PureShimura2.isBoundedMeasurable2.exists_bounded_algebraic_lift
theorem pair_model_auxiliary (_o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.Level3GaloisActionLift :=
  PureShimura2.isBoundedMeasurable2.level3_galois_action_lift
theorem weight_comparison_derived (o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.GoodReductionLevelWitness :=
  weight_comparison_input o (domain_automorphism_consequence o) (aux_reduction_assembly o) (lie_frame_derived o) (matrix_structure_derived o) (full_model_reduction_above2 o) (pair_model_basic o) (pair_model_property3 o) (pair_model_star o) (pair_model_fact o) (reduction_extra_fact o) (pair_model_auxiliary o) (reduction_combined_step o)
theorem weight_filtration_input (_o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.LevelWitnessFromInputs :=
  PureShimura2.isBoundedMeasurable2.level_witness_of_inputs
theorem weight_filtration_auxiliary (_o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.SimilitudeSquaringFromInputs :=
  PureShimura2.isBoundedMeasurable2.similitude_valuation_squaring
theorem height_preliminary_consequence (o : AssemblyInputs) : PureShimura2.H.FiniteSiegelCellCover :=
  PureShimura2.EntrywiseAnalyticAt.G.bound_of_adapted_basis_and_cusp (preliminary_reduction o) (entrywise_n_property o)
theorem height_z_consequence (o : AssemblyInputs) : PureShimura2.H.PowerGrowthBound :=
  PureShimura2.Z.everyAtom.dependsOn (entrywise_analytic_primary_input o) (branch_period_coordinate_topology o) (entrywise_y_consequence o) (height_preliminary_consequence o)
theorem z_log_bound (_o : AssemblyInputs) : PureShimura2.Z.stabilizes :=
  PureShimura2.Z.logT.boundedMeasurable_holds
theorem pair_model_log_bound (o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.stabilizes :=
  ZilberPinkReduction.boundedMeasurable_holds (z_log_bound o)
theorem z_side_condition (_o : AssemblyInputs) : PureShimura2.Z.BoundedQuotientIntegralOver :=
  PureShimura2.Z.A.bounded_quotient_integral
theorem zilber_pink_reduction_step (o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.BoundedQuotientIntegralOver :=
  ZilberPinkReduction.bounded_quotient_integral (z_side_condition o)
theorem pair_model_assembly (o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.BoundedPolynomialForIntegrality :=
  PureShimura2.isBoundedMeasurable2.pow_bound_le_counting_bound (f_auxiliary_fact o) (f_base_frame_consequence o) (zilber_pink_reduction_step o)
theorem weight_generation_derived (o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.SimilitudeValuationSquaring :=
  weight_filtration_auxiliary o (height_z_consequence o) (pair_model_log_bound o) (matrix_structure_derived o) (pair_model_fact o) (pair_model_assembly o) (reduction_extra_fact o)
theorem weight_generation_refined (o : AssemblyInputs) : PureShimura2.isBoundedMeasurable2.LevelWitnessToGoodReduction :=
  weight_filtration_input o (domain_automorphism_consequence o) (bounded_weight_realization2 o) (weight_generation_derived o)
theorem good_reduction_and_hecke_bounds2 (o : AssemblyInputs) (S : PureShimura2.Scheme2) : PureShimura2.normProduct.GoodReductionAndHeckeBounds S :=
  weight_structure_input o (domain_automorphism_consequence o) (lie_frame_derived o) (factorization_data_consequence o) (matrix_structure_derived o) (full_model_reduction_above2 o) (pair_model_basic o) (pair_model_property3 o) (reduction_base_fact o) (reduction_aux_fact o) (reduction_extra_fact o) (frobenius_norm_b_consequence o) (bounded_weight_realization2 o) (reduction_combined_step o) (weight_comparison_derived o) (weight_generation_refined o) S
theorem frobenius_norm_derived_bound (o : AssemblyInputs) : PureShimura2.FrobeniusNorm.ExistsThetaCoordModel :=
  (frobenius_norm_group_consequence o (frobenius_norm_base_input o) (frobenius_norm_g_property o) (frobenius_norm_g_bound o)).2
theorem scheme_frobenius_norm_consequence (o : AssemblyInputs) (S : PureShimura2.Scheme2) : PureShimura2.normalizationMatrix.ExistsAlgebraicRepresentative S :=
  PureShimura2.Lattice3.IsRelated2.scheme_condition_of_galois_inputs (S := S) (domain_automorphism_consequence o) (lie_frame_derived o) (aux_reduction_assembly o)
theorem torsion_structure_input (_o : AssemblyInputs) : PureShimura2.Lattice3.LevelEtaleMainAssembly :=
  PureShimura2.Lattice3.level_etale_main_assembly
theorem torsion_weight_consequence (o : AssemblyInputs) : PureShimura2.Lattice3.isBoundedMeasurable2.ModelTransitionBounds :=
  PureShimura2.Lattice3.IsRelated2.exists_bounded_algebraic_lift (pair_model_fact o)
theorem prime_to_p_torsion_generation6 (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.PrimeToPTorsionGeneration :=
  PureShimura2.ModPFrobenius.residue_kernel_eq_ideal
theorem mod_p_good_point_statement (o : AssemblyInputs) : PureShimura2.ModPFrobenius.GoodPointStatement :=
  PureShimura2.ModPFrobenius.P.inj (prime_to_p_torsion_generation6 o)
theorem lattice_aux_fact (_o : AssemblyInputs) : PureShimura2.Lattice3.EtaleChartUpwardClosed :=
  PureShimura2.Lattice3.SpanProof.property_transfers_to_overgroup
theorem valuation_reduction_input (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.GoodReductionBound2 :=
  PureShimura2.isBoundedMeasurable2.intervalGrading
theorem theta_coordinate_structure (o : AssemblyInputs) : PureShimura2.hwLe.DeriveLocalFrobLiftFromOrbit :=
  PureShimura2.hwLe.hecke_bound_of_good_reduction (valuation_reduction_input o)
theorem valuation_secondary_input (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.totalVGram :=
  PureShimura2.isBoundedMeasurable2.binaryEncode
theorem torsion_galois_equiv_theta_ratios (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.GaloisEquivThetaRatios :=
  PureShimura2.ModPFrobenius.assemble_height_witness_bound
theorem lattice_p_auxiliary (_o : AssemblyInputs) : PureShimura2.Lattice3.integral_of_bounded_denominator_powers :=
  PureShimura2.Lattice3.P.integral_of_bounded_multiples
theorem lattice_p_statement (_o : AssemblyInputs) : PureShimura2.Lattice3.expansion_coeff_algebraic_and_equivariant :=
  PureShimura2.Lattice3.P.jet_algebraic_and_equivariant_holds
theorem hw_le_theta_parallelogram_bounds (o : AssemblyInputs) : PureShimura2.hwLe.hNPos4 :=
  PureShimura2.hwLe.quintic_arith_bound (valuation_secondary_input o) (prime_to_p_torsion_generation6 o) (mod_p_good_point_statement o) (torsion_galois_equiv_theta_ratios o) (lattice_p_auxiliary o) (lattice_p_statement o)
theorem theta_height_base_input (_o : AssemblyInputs) : PureShimura2.hwLe.CanonicalHeightsToModelHecke :=
  PureShimura2.hwLe.hbIntegrable
theorem theta_height_auxiliary_input (_o : AssemblyInputs) : PureShimura2.hwLe.HeckeCosetBoundAssembly :=
  PureShimura2.hwLe.natSmulCancels.hecke_coset_count_bound_holds
theorem lattice_base_fact2 (_o : AssemblyInputs) : PureShimura2.Lattice3.BoundedWeightEigenbasis :=
  PureShimura2.Lattice3.TorusWeightDecomposition.progression2
theorem conditional_rational_torsion_bound (o : AssemblyInputs) : PureShimura2.Lattice3.ConditionalRationalTorsionBound :=
  PureShimura2.PairingBoxLowerBound.tor (lattice_base_fact2 o)
theorem lattice_automorphism_bound (o : AssemblyInputs) : PureShimura2.Lattice3.DiagonalTorsionMultiplicative :=
  PureShimura2.Lattice3.TorusWeightDecomposition.diagonal_torsion_from_weights (domain_automorphism_consequence o)
theorem lie_family_structure_derived (o : AssemblyInputs) : PureShimura2.SquareMatrix3.HeckeCosetCountBound :=
  theta_height_auxiliary_input o (n_side_bounded_frobenius_prime o) (conditional_rational_torsion_bound o) (lattice_base_fact2 o) (lattice_automorphism_bound o)
theorem theta_height_consequence (o : AssemblyInputs) : PureShimura2.hwLe.ModelHeckeCosetBound :=
  theta_height_base_input o (f_lie_input o) (lie_family_structure_derived o)
theorem theta_valuation_input (_o : AssemblyInputs) : PureShimura2.hwLe.ChartAnalyticityImplication :=
  PureShimura2.hwLe.natSmulCancels.relfinrank_bounds_of_orbit_card
theorem hw_le_consequence (o : AssemblyInputs) : PureShimura2.SquareMatrix3.ExistsComplexFrobLift :=
  PureShimura2.hwLe.natSmulCancels.exists_uniform_period_probe (domain_automorphism_properties2 o)
theorem torsion_comparison_input (_o : AssemblyInputs) : PureShimura2.Lattice3.UnramifiedAndSplitPrimeBound :=
  PureShimura2.Lattice3.X.unramified_split_prime_bound_holds
theorem torsion_comparison_derived (o : AssemblyInputs) : PureShimura2.Lattice3.SpecialPointGaloisTriviality :=
  PureShimura2.Lattice3.GoodParams.galois_level_statement_of_inputs (domain_automorphism_consequence o) (lie_frame_derived o) (aux_reduction_assembly o) (level_three_stabilizer_fixes_lie_center o)
theorem theta_adapted_valuation_estimates (o : AssemblyInputs) : PureShimura2.hwLe.AdaptedValuationEstimates :=
  theta_valuation_input o (aux_generator_frobenius_norm o) (aux_contraction_assembly o) (lie_family_structure_derived o) (hw_le_consequence o) (torsion_comparison_input o) (torsion_comparison_derived o) (lattice_base_fact2 o)
theorem scale_factor_abelian_lie (o : AssemblyInputs) : PureShimura2.scaleFactor5.LocalChartsExist :=
  PureShimura2.scaleFactor5.Ab.local_charts_exist_of_realization (lie_primary_property o) (lie_secondary_property o) (branch_period_coordinate_topology o)
theorem scale_factor_bound2 (o : AssemblyInputs) : PureShimura2.scaleFactor5.ChartThetaCompatibility :=
  (PureShimura2.scaleFactor5.charts_and_compatibility_of_hypotheses (domain_automorphism_properties2 o) (domain_automorphism_consequence o) (f_auxiliary_fact o) (adjoint_pairs o) (transcendence_primary_input o) (base_supporting_fact o) (transcendence_reduction_input o) (lie_primary_property o) (lie_secondary_property o) (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (n_side_consequence o) (f_lie_input o) (lie_frame_property o) (f_lie_frame_consequence o) (lie_frame_derived o) (level_three_stabilizer_fixes_lie_center o) (prime_filtration_consequence o) (entrywise_analytic_primary_input o) (entrywise_p_property o) (entrywise_analytic_primary o) (finitely_generated_of_degree_main o) (branch_period_coordinate_topology o) (defining_matrix_height_bound4 o) (component_bounds_transfer2 o) (local_expansion_main_bound o) (local_product_expansion_estimate2 o) (preliminary_reduction o) (finitely_generated_degree_consequence o) (prime_filtration_family o) (prime_filtration_assembly2 o)).2
theorem scale_factor_combined (o : AssemblyInputs) : PureShimura2.scaleFactor5.GenusTransferExists :=
  PureShimura2.scaleFactor5.ChartAssembly.canon2 (scale_factor_abelian_lie o) (scale_factor_bound2 o)
theorem lie_family_bound_derived (o : AssemblyInputs) : PureShimura2.SquareMatrix3.ActionPreservesClass :=
  PureShimura2.Lattice3.IsRelated2.scheme_property_of_descent_choice (scale_factor_combined o) (fun S => (good_reduction_and_hecke_bounds2 o S))
theorem torsion_family_consequence (o : AssemblyInputs) : PureShimura2.Lattice3.ModelChartReductionBridge :=
  PureShimura2.FrobeniusNorm.B.model_chart_reduction_bridge_holds (domain_automorphism_consequence o) (lie_frame_derived o) (aux_reduction_assembly o) (frobenius_norm_b_bound o) (frobenius_norm_b_property o) (matrix_structure_derived o) (reduction_denominator_bound2 o) (pair_model_fact o) (reduction_extra_fact o) (pair_model_basic o) (pair_model_property3 o)
theorem lattice_expansion_bound (o : AssemblyInputs) : PureShimura2.Lattice3.BaseCaseAndSquaring :=
  PureShimura2.Lattice3.ForwardStep2.lie_statement_of_inputs (f_lie_input o) (lie_frame_bound o) (f_lie_frame_consequence o) (level_three_stabilizer_fixes_lie_center o) (bounded_symplectic_diagonalization4 o) (local_product_expansion_exists o)
theorem lattice_derived_bound (o : AssemblyInputs) : PureShimura2.Lattice3.CongruenceSubgroupLevelData :=
  PureShimura2.Lattice3.GoodParams.congruence_level_data_holds (lattice_base_fact2 o) (lattice_expansion_bound o)
theorem lattice_pair_model_property2 (o : AssemblyInputs) : PureShimura2.Lattice3.isBoundedMeasurable2.KummerInertiaRootGeneration :=
  PureShimura2.Lattice3.IsRelated2.pairModel_property (pair_model_property3 o)
theorem lattice_hk_bound2 (o : AssemblyInputs) : PureShimura2.Lattice3.isBoundedMeasurable2.LevelTransport :=
  PureShimura2.Lattice3.IsRelated2.hkBound6 (reduction_aux_fact o)
theorem lattice_projective_bound (o : AssemblyInputs) : PureShimura2.Lattice3.integral_expansion_and_rigid_ring_maps :=
  PureShimura2.Lattice3.P.etale_integrality_holds (mod_p_good_point_statement o)
theorem torsion_weight_estimate (o : AssemblyInputs) : PureShimura2.Lattice3.CoprimeSimilitudeZpowersSpec :=
  PureShimura2.Lattice3.GoodParams.coprime_similitude_spec_holds (lattice_pair_model_property2 o) (lattice_hk_bound2 o) (lattice_projective_bound o) (torsion_family_consequence o) (lattice_derived_bound o)
theorem torsion_weight_estimate_refined (o : AssemblyInputs) : PureShimura2.Lattice3.LocalFrobLiftFromOrbit :=
  theta_coordinate_structure o (hw_le_theta_parallelogram_bounds o) (theta_height_consequence o) (theta_adapted_valuation_estimates o) (lie_family_bound_derived o) (torsion_family_consequence o) (lattice_derived_bound o) (torsion_weight_estimate o)
theorem torsion_auxiliary_structure (_o : AssemblyInputs) : PureShimura2.Lattice3.GeneralFrobReductionAssembly :=
  PureShimura2.Lattice3.GeneralPos.reduction_chain_assembly
theorem height_submodule_consequence (o : AssemblyInputs) : PureShimura2.heightSubmodule.ExistsWronskianGaloisScalar :=
  PureShimura2.heightSubmodule.P.levelProduct (domain_automorphism_consequence o) (lie_primary_property o) (lie_secondary_property o) (entrywise_analytic_primary_input o) (f_lie_input o) (lie_frame_property o) (branch_matrix_consequence o) (wronskian_nonvanishing o) (wronskian_galois_equivariance o) (aux_generator_special_linear2 o)
theorem galois_equiv_theta_ratios4 (o : AssemblyInputs) : PureShimura2.H.GaloisEquivThetaRatios :=
  PureShimura2.heightSubmodule.P.norm2 (lie_primary_property o) (lie_secondary_property o) (entrywise_analytic_primary_input o) (branch_period_coordinate_topology o) (wronskian_nonvanishing o) (aux_generator_size_bound o) (projective_height_laws2 o) (height_submodule_consequence o)
theorem aux_generator_auxiliary2 (_o : AssemblyInputs) : PureShimura2.LinearGroup.LeafIsExpOrbit :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.orbit_eq_exp_image
theorem entrywise_analytic_consequence (o : AssemblyInputs) : PureShimura2.EntrywiseAnalyticAt.integralityFromGrowthBound :=
  PureShimura2.isBoundedMeasurable2.entrywise_analytic_of_bounded_quotient (zilber_pink_reduction_step o)
theorem norm_product_consequence (o : AssemblyInputs) : PureShimura2.normProduct.allAuxiliaryInputs :=
  ⟨(main_auxiliary_bound o), ⟨(prime_filtration_family o), ⟨(prime_filtration_assembly2 o), ⟨(uniform_point_bounds o), ⟨(aux_contraction_assembly o), ⟨(uniform_point_bounds_assembly o), ⟨(level_three_special_set o), ⟨(height_z_consequence o), ⟨(galois_equiv_theta_ratios4 o), ⟨(aux_generator_subfamily o), ⟨(aux_generator_size_bound o), ⟨(aux_generator_contraction o), ⟨(submodule_system_consequence o), ⟨(bounded_symplectic_diagonalization4 o), ⟨(aux_generator_auxiliary2 o), ⟨(aux_generator_reduction_holds o), (entrywise_analytic_consequence o)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem torsion_norm_estimate (o : AssemblyInputs) : PureShimura2.Lattice3.ExistsBoundedSubdomainData :=
  PureShimura2.Lattice3.ForwardStep2.bounded_subspace_datum (lie_frame_property o) (f_lie_frame_consequence o) (bounded_symplectic_diagonalization4 o)
theorem scale_factor_fact2 (_o : AssemblyInputs) : PureShimura2.scaleFactor5.ApproximatingTranslateExists :=
  PureShimura2.scaleFactor5.LimitFixedSubfields.approximatingTranslateExists
theorem scale_factor_auxiliary (o : AssemblyInputs) : PureShimura2.scaleFactor5.AlgebraicIdempotentExists :=
  PureShimura2.scaleFactor5.SpanProjection.algebraicIdempotentExists_of_approximatingTranslate (scale_factor_fact2 o)
theorem scale_factor_property (_o : AssemblyInputs) : PureShimura2.scaleFactor5.CompactProjectionLaws :=
  PureShimura2.scaleFactor5.SpanProjection.flip_conjugate_holds
theorem torsion_coordinate_consequence (o : AssemblyInputs) : PureShimura2.Lattice3.BasepointFrobInertiaAssembly :=
  PureShimura2.Lattice3.Q.main_reduction_assembly3 (scale_factor_auxiliary o) (scale_factor_property o)
theorem aux_generator_count_assembly (o : AssemblyInputs) : PureShimura2.LinearGroup.CorrespondenceCommutesWithCentralizer :=
  PureShimura2.LinearGroup.IntegralAdjointCasts.special_point_assembly (integral_scaling_height_bound3 o) (aux_generator_frobenius_norm o) (aux_generator_basic2 o) (aux_generator_size_bound o) (aux_generator_count_bound o) (lie_frame_derived o)
theorem valuation_aux_fact (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.ExistsBoundedBaseRep :=
  PureShimura2.ModPFrobenius.exists_torus_data
theorem torsion_geometry_base_input (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.reduction13 :=
  PureShimura2.ModPFrobenius.P.main_chain_of_components
theorem torsion_geometry_comparison_input (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.exists_uniform_integral_denominator :=
  PureShimura2.ModPFrobenius.GateVarIndex.cond2
theorem torsion_geometry_auxiliary_input (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.VanishingSetReductionBound :=
  PureShimura2.ModPFrobenius.vanishing_set_reduction_bound
theorem torsion_basic_fact (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.existsUnitJacobianMinor :=
  PureShimura2.ModPFrobenius.polynomial_relations_of_derivations
theorem valuation_base_input (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.uniformGeneralTypeBound :=
  PureShimura2.ModPFrobenius.uniform_general_type_bound3
theorem torsion_auxiliary_fact (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.p_basis_of_dual_derivations :=
  PureShimura2.ModPFrobenius.pBasis_criterion
theorem torsion_main_assembly (o : AssemblyInputs) : PureShimura2.ModPFrobenius.RetractionForLocalCharts :=
  (((((((((PureShimura2.ModPFrobenius.P.expTower (valuation_reduction_input o) (valuation_secondary_input o) (prime_to_p_torsion_generation6 o) (torsion_basic_fact o) (valuation_base_input o) (torsion_auxiliary_fact o) (torsion_galois_equiv_theta_ratios o)).2).2).2).2).2).2).2).2).2
theorem torsion_p_assembly (o : AssemblyInputs) : PureShimura2.ModPFrobenius.correspondence_integrality_and_places :=
  PureShimura2.ModPFrobenius.P.generatorInAdjoin (valuation_reduction_input o) (valuation_secondary_input o) (prime_to_p_torsion_generation6 o) (torsion_basic_fact o) (valuation_base_input o)
theorem valuation_derived_bound (o : AssemblyInputs) : PureShimura2.ModPFrobenius.valuationTransfer :=
  PureShimura2.ModPFrobenius.IsBetweenAt.isBetweenAt_of_affine (torsion_p_assembly o) (valuation_base_input o)
theorem valuation_lower_bound2 (o : AssemblyInputs) : PureShimura2.ModPFrobenius.ValuationLowerBound2 :=
  (((((PureShimura2.ModPFrobenius.P.expTower (valuation_reduction_input o) (valuation_secondary_input o) (prime_to_p_torsion_generation6 o) (torsion_basic_fact o) (valuation_base_input o) (torsion_auxiliary_fact o) (torsion_galois_equiv_theta_ratios o)).2).2).2).2).1
theorem projected_transport_bound (o : AssemblyInputs) : PureShimura2.ModPFrobenius.ProjectedTransportBound :=
  PureShimura2.ModPFrobenius.IsRelated2.exists_supported_translate_relation (valuation_reduction_input o) (valuation_derived_bound o) (valuation_lower_bound2 o)
theorem valuation_curve_bound (o : AssemblyInputs) : PureShimura2.ModPFrobenius.AdjointBasisCongruenceSpan :=
  PureShimura2.ModPFrobenius.BoundedIntegralPresentations.main_statement_of_theta_inputs (finitely_generated_degree_consequence o) (prime_filtration_family o) (prime_filtration_assembly2 o) (prime_filtration_consequence o) (f_lie_frame_consequence o)
theorem torsion_auxiliary_statement (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.isotropic_rank_one_pair_orthogonal_mod_sq :=
  PureShimura2.ModPFrobenius.cross_isotropic_mod_sq
theorem secondary_input_basic (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.isotropic_lines_card_le_succ :=
  PureShimura2.ModPFrobenius.isotropic_vectors_dim_three
theorem torsion_geometry_derived_bound (o : AssemblyInputs) : PureShimura2.ModPFrobenius.RepSubgroupConjAndIndex :=
  PureShimura2.hwLe.natSmulCancels.repSubgroupConjAndIndex_of_eigenbasis (integral_scaling_height_bound3 o) (valuation_curve_bound o) (torsion_auxiliary_statement o) (secondary_input_basic o)
theorem torsion_field_input (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.LimitStructureStatement :=
  PureShimura2.ModPFrobenius.valuation_compactness_and_bounds2
theorem pow_div_basic (_o : AssemblyInputs) : PureShimura2.SubdataAndModularForms.QuadraticFieldExtensionBound :=
  PureShimura2.SubdataAndModularForms.A.fourPermutations
theorem torsion_field_consequence (o : AssemblyInputs) : PureShimura2.ModPFrobenius.CentralizerOrbitVanishing :=
  PureShimura2.ModPFrobenius.AuxiliaryHypothesis.centralizerOrbitVanishing_of_inputs (domain_automorphism_consequence o) (lie_frame_derived o) (aux_reduction_assembly o) (n_side_bounded_frobenius_prime o) (pow_div_basic o) (lattice_base_fact2 o)
theorem valuation_input_combined (o : AssemblyInputs) : PureShimura2.ModPFrobenius.torus_fixed_point_tangent_eigenvalues :=
  PureShimura2.ModPFrobenius.EigenbasisAutomorphyHolomorphy.torsion_statement_of_inputs (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (entrywise_analytic_primary_input o)
theorem torsion_diagonal_absolute_values (o : AssemblyInputs) : PureShimura2.ModPFrobenius.DiagonalAbsoluteValueEstimates :=
  torsion_geometry_base_input o (reduction_denominator_bound2 o) (valuation_secondary_input o) (torsion_geometry_comparison_input o) (torsion_geometry_auxiliary_input o) (torsion_main_assembly o) (projected_transport_bound o) (torsion_geometry_derived_bound o) (torsion_field_input o) (torsion_field_consequence o) (valuation_input_combined o)
theorem valuation_projective_input (o : AssemblyInputs) : PureShimura2.ModPFrobenius.HolomorphicCoordinateHeightComparison :=
  PureShimura2.ModPFrobenius.P.composeLeft (mod_p_good_point_statement o)
theorem lattice_witt_pair_coordinates (o : AssemblyInputs) : PureShimura2.Lattice3.frobenius_lift_of_scaled_point :=
  PureShimura2.Lattice3.PowerSeriesExpansions.main_of_good_point_and_comparison (mod_p_good_point_statement o) (valuation_projective_input o)
theorem projection_automorphism_input (o : AssemblyInputs) : PureShimura2.MatrixGroup.EtaleCriterionStatement :=
  PureShimura2.isBoundedMeasurable2.stable_of_hypotheses (domain_automorphism_consequence o)
theorem lattice_projection_bound2 (o : AssemblyInputs) : PureShimura2.Lattice3.hasFamilySizeWithAdvice :=
  PureShimura2.Lattice3.P.hZero5 (projection_automorphism_input o) (mod_p_good_point_statement o)
theorem projection_bound_input (o : AssemblyInputs) : PureShimura2.MatrixGroup.FrameChartExistence :=
  PureShimura2.MatrixGroup.IntegralSpecialization2.frame_chart_exists (valuation_reduction_input o)
theorem lattice_projection_composite (o : AssemblyInputs) : PureShimura2.Lattice3.factorial_power_intertwined_mod_subgroup :=
  PureShimura2.Lattice3.P.twisted_minor_bound_holds (projection_bound_input o) (mod_p_good_point_statement o)
theorem torsion_chart_estimate (o : AssemblyInputs) : PureShimura2.Lattice3.GaloisActionLevelCongruence :=
  PureShimura2.Lattice3.GoodParams.galois_level_congruence_holds (scale_factor_auxiliary o) (aux_generator_count_assembly o) (valuation_reduction_input o) (lattice_derived_bound o)
theorem lattice_auxiliary_consequence (o : AssemblyInputs) : PureShimura2.Lattice3.CentralizerSimilitudeCongr :=
  PureShimura2.Lattice3.KillingCongruence.similitude_congr_of_span (valuation_curve_bound o)
theorem torsion_chart_bound_refined (o : AssemblyInputs) : PureShimura2.Lattice3.BasepointFrobInertiaSpec :=
  torsion_coordinate_consequence o (aux_generator_frobenius_norm o) (aux_generator_count_assembly o) (matrix_structure_derived o) (lattice_pair_model_property2 o) (valuation_reduction_input o) (mod_p_good_point_statement o) (valuation_aux_fact o) (torsion_diagonal_absolute_values o) (lattice_witt_pair_coordinates o) (lattice_projection_bound2 o) (lattice_projection_composite o) (conditional_rational_torsion_bound o) (torsion_comparison_input o) (torsion_comparison_derived o) (lattice_base_fact2 o) (lattice_automorphism_bound o) (lattice_derived_bound o) (torsion_chart_estimate o) (lattice_auxiliary_consequence o)
theorem torsion_chart_auxiliary_input (_o : AssemblyInputs) : PureShimura2.Lattice3.BasepointSplitReductionAssembly :=
  PureShimura2.Lattice3.polynomialGrowthLiftSubring.fixed_point_statement_of_inputs
theorem torsion_p_property (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.UniformConstantsImplication :=
  PureShimura2.ModPFrobenius.P.parameterCoord
theorem eight_block_hom_decomposition (o : AssemblyInputs) : PureShimura2.Lattice3.SimultaneousDiagonalization :=
  PureShimura2.Lattice3.PowerSeriesExpansions.norm_charpoly_root_le (torsion_p_property o) (valuation_reduction_input o)
theorem lattice_normal_aux2 (_o : AssemblyInputs) : PureShimura2.Lattice3.div_prime_integral_of_galois_fixed :=
  PureShimura2.Lattice3.N.exists_homogeneous_criterion
theorem torsion_p_fact (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.DensePeriodSubspaceIsTop :=
  PureShimura2.ModPFrobenius.P.sub2
theorem lattice_reduction_holds (_o : AssemblyInputs) : PureShimura2.Lattice3.LinearLeafMapIntoTarget :=
  PureShimura2.Lattice3.P.reduction_holds
theorem lattice_p_fact (_o : AssemblyInputs) : PureShimura2.Lattice3.integral_closure_graded_description :=
  PureShimura2.Lattice3.P.integral_subring_characterization_holds
theorem lattice_normal_bound (_o : AssemblyInputs) : PureShimura2.Lattice3.exists_canonical_frobenius_evaluation :=
  PureShimura2.Lattice3.N.main_assembly4
theorem lattice_witt_composite (o : AssemblyInputs) : PureShimura2.Lattice3.exists_lifted_point_with_pi_expansion :=
  PureShimura2.Lattice3.PowerSeriesExpansions.goodReduction_of_hypotheses (torsion_p_property o) (valuation_reduction_input o) (valuation_secondary_input o) (torsion_p_fact o) (lattice_reduction_holds o) (lattice_p_statement o) (lattice_p_fact o) (lattice_normal_bound o)
theorem lattice_witt_bound (o : AssemblyInputs) : PureShimura2.Lattice3.SymplecticValuationCriterion :=
  PureShimura2.Lattice3.PowerSeriesExpansions.statement_of_lifted_pi_expansion (valuation_reduction_input o) (lattice_p_statement o) (lattice_witt_composite o)
theorem lattice_pair_model_consequence (o : AssemblyInputs) : PureShimura2.Lattice3.FrobLiftConjugatesGenerators :=
  PureShimura2.isBoundedMeasurable2.algebraic_transfer (aux_contraction_assembly o)
theorem torsion_frobenius_estimate (o : AssemblyInputs) : PureShimura2.Lattice3.TorusSimilitudePadicApprox :=
  PureShimura2.hwLe.natSmulCancels.torus_similitude_padic_approx_holds (valuation_aux_fact o)
theorem torsion_reduction_estimate (o : AssemblyInputs) : PureShimura2.Lattice3.BasepointSplitReductionSpec :=
  torsion_chart_auxiliary_input o (f_lie_input o) (aux_generator_frobenius_norm o) (aux_contraction_assembly o) (uniform_point_bounds_assembly o) (matrix_structure_derived o) (lattice_hk_bound2 o) (valuation_reduction_input o) (mod_p_good_point_statement o) (valuation_aux_fact o) (valuation_input_combined o) (torsion_diagonal_absolute_values o) (lattice_p_statement o) (lattice_projective_bound o) (lattice_witt_pair_coordinates o) (lattice_projection_bound2 o) (eight_block_hom_decomposition o) (lattice_normal_aux2 o) (lattice_witt_bound o) (conditional_rational_torsion_bound o) (lattice_pair_model_consequence o) (torsion_comparison_input o) (torsion_comparison_derived o) (lattice_base_fact2 o) (lattice_automorphism_bound o) (lattice_derived_bound o) (torsion_frobenius_estimate o) (torsion_chart_bound_refined o)
theorem torsion_general_frob_and_reduction (o : AssemblyInputs) : PureShimura2.Lattice3.GeneralFrobAndReductionSpec :=
  torsion_auxiliary_structure o (norm_product_consequence o) (lie_frame_property o) (minimal_lie_domain_galois_transport o) (torsion_comparison_input o) (torsion_comparison_derived o) (lattice_base_fact2 o) (lattice_automorphism_bound o) (torsion_norm_estimate o) (torsion_chart_bound_refined o) (torsion_reduction_estimate o)
theorem torsion_reduction_auxiliary (_o : AssemblyInputs) : PureShimura2.Lattice3.PrimePowerOrbitAssembly :=
  PureShimura2.Lattice3.prime_power_orbit_assembly
theorem torsion_p_auxiliary (_o : AssemblyInputs) : PureShimura2.ModPFrobenius.boundedCoordinateWitness :=
  PureShimura2.ModPFrobenius.P.exceptionRateNNReal
theorem lattice_torsion_consequence (o : AssemblyInputs) : PureShimura2.Lattice3.lower_of_linear_coeff_vanishing :=
  PureShimura2.Lattice3.SpanProof.targetNode (prime_to_p_torsion_generation6 o) (torsion_p_auxiliary o) (torsion_p_fact o) (mod_p_good_point_statement o)
theorem lattice_full_model_reduction_above (o : AssemblyInputs) : PureShimura2.Lattice3.isBoundedMeasurable2.FullModelReductionAbove :=
  PureShimura2.Lattice3.IsRelated2.full_model_reduction_transfer (full_model_reduction_above2 o)
theorem lattice_composite_bound (o : AssemblyInputs) : PureShimura2.Lattice3.TangentExpressionsSpanAll :=
  PureShimura2.Lattice3.Reduction25.reduction_statement_of_inputs (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (n_side_consequence o) (lie_frame_property o) (lie_frame_bound o) (lattice_full_model_reduction_above o) (torsion_p_property o)
theorem torsion_reduction_consequence (o : AssemblyInputs) : PureShimura2.Lattice3.SubspaceVanishingAssembly :=
  PureShimura2.Lattice3.Reduction25.reduction_of_canonical_inputs (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (n_side_consequence o) (f_lie_input o) (lattice_pair_model_property2 o) (lattice_projective_bound o)
theorem lattice_primary_bound (o : AssemblyInputs) : PureShimura2.Lattice3.exists_adapted_valuation_of_chart :=
  PureShimura2.Lattice3.P.framework_mem_of_intertwine (mod_p_good_point_statement o)
theorem lattice_etale_subgroup_invariants (o : AssemblyInputs) : PureShimura2.Lattice3.exists_etale_subgroup_with_invariants :=
  PureShimura2.Lattice3.P.integral_invariants_holds (projection_automorphism_input o) (mod_p_good_point_statement o)
theorem lattice_torsion_assembly (o : AssemblyInputs) : PureShimura2.Lattice3.nilpotent_family_prime_criterion :=
  PureShimura2.Lattice3.SpanProof.nilpotent_family_criterion_of_inputs (projection_bound_input o) (torsion_p_fact o) (mod_p_good_point_statement o) (lattice_etale_subgroup_invariants o)
theorem lattice_extra_bound (o : AssemblyInputs) : PureShimura2.Lattice3.BoundedSymplecticDiagonalization :=
  PureShimura2.Lattice3.SpanProof.exists_iterated_contraction (torsion_p_fact o)
theorem lattice_extension_transfers_reduction_props (_o : AssemblyInputs) : PureShimura2.Lattice3.extension_transfers_reduction_props :=
  PureShimura2.Lattice3.IsRelated2.exists_dual_derivations9
theorem modular_form_quadratic_field_bound (o : AssemblyInputs) : PureShimura2.keyEstimate.QuadraticFieldExtensionBound :=
  PureShimura2.keyEstimate.X.fourPermutations (integral_scaling_height_bound3 o) (valuation_curve_bound o) (torsion_auxiliary_statement o) (secondary_input_basic o) (torsion_geometry_derived_bound o) (conditional_rational_torsion_bound o)
theorem key_estimate (o : AssemblyInputs) : PureShimura2.keyEstimate.LowerOrPeriodicOrbit :=
  PureShimura2.keyEstimate.lower_or_periodic_of_auxiliary (mod_p_good_point_statement o) (lattice_p_statement o) (lattice_projective_bound o) (lattice_etale_subgroup_invariants o) (lattice_torsion_consequence o) (torsion_galois_equiv_theta_ratios o)
theorem key_estimate_auxiliary (o : AssemblyInputs) : PureShimura2.keyEstimate.hKDLeW :=
  PureShimura2.keyEstimate.dyadicScale (mod_p_good_point_statement o) (lattice_projective_bound o) (lattice_primary_bound o) (projection_bound_input o)
theorem theta_height_bound_of_generating_set (o : AssemblyInputs) : PureShimura2.keyEstimate.ThetaHeightBoundOfGeneratingSet :=
  PureShimura2.keyEstimate.den (key_estimate o) (key_estimate_auxiliary o)
theorem torsion_field_extension_consequence (o : AssemblyInputs) : PureShimura2.Lattice3.DynamicalSetting2 :=
  PureShimura2.keyEstimate.Assembly3.eq_of_points (torsion_diagonal_absolute_values o) (torsion_geometry_derived_bound o) (valuation_input_combined o) (valuation_derived_bound o) (conditional_rational_torsion_bound o) (modular_form_quadratic_field_bound o) (theta_height_bound_of_generating_set o) (torsion_weight_estimate o) (torsion_family_consequence o) (lattice_pair_model_property2 o)
theorem lattice_normal_fact (_o : AssemblyInputs) : PureShimura2.Lattice3.UnitSquareRootsGenerateFiniteField :=
  PureShimura2.Lattice3.N.unit_square_roots_finite_field
theorem lattice_residue_power_lifting (o : AssemblyInputs) : PureShimura2.Lattice3.ResiduePowerLifting :=
  PureShimura2.Lattice3.X.ext (valuation_aux_fact o) (lattice_normal_fact o) (lattice_base_fact2 o)
theorem torsion_residue_lifting_consequence (o : AssemblyInputs) : PureShimura2.Lattice3.ExistsExtensionHolomorphicIntegral :=
  PureShimura2.Lattice3.AdmissibleData3.equality_factorization_exists (point_count_hypotheses2 o) (frobenius_norm_g_property o)
theorem lattice_log_height_bound (o : AssemblyInputs) : PureShimura2.Lattice3.AffineSubdomainModelPullback :=
  PureShimura2.Lattice3.ProductCountability.period_map_of_bounded_extension (point_count_hypotheses2 o) (frobenius_norm_g_property o) (frobenius_norm_b_bound o) (aux_generator_subfamily o) (chart_place_property o) (product_compatibility3 o) (bounded_symplectic_diagonalization4 o) (submodule_system_consequence o) (torsion_residue_lifting_consequence o)
theorem torsion_level_structure_derived (o : AssemblyInputs) : PureShimura2.Lattice3.AllSubspacesVanishingSpec :=
  torsion_reduction_consequence o (matrix_structure_derived o) (lattice_full_model_reduction_above o) (torsion_weight_consequence o) (valuation_reduction_input o) (torsion_p_property o) (torsion_p_fact o) (mod_p_good_point_statement o) (valuation_aux_fact o) (torsion_field_input o) (lattice_p_statement o) (lattice_primary_bound o) (lattice_torsion_assembly o) (lattice_extra_bound o) (lattice_extension_transfers_reduction_props o) (torsion_field_extension_consequence o) (torsion_family_consequence o) (lattice_base_fact2 o) (lattice_derived_bound o) (torsion_norm_estimate o) (lattice_residue_power_lifting o) (lattice_log_height_bound o) (torsion_weight_estimate o)
theorem torsion_level_structure_refined (o : AssemblyInputs) : PureShimura2.Lattice3.GeneralPrimePowerOrbit :=
  torsion_reduction_auxiliary o (torsion_weight_consequence o) (valuation_reduction_input o) (torsion_p_fact o) (mod_p_good_point_statement o) (lattice_torsion_consequence o) (torsion_family_consequence o) (lattice_base_fact2 o) (lattice_derived_bound o) (lattice_composite_bound o) (torsion_weight_estimate o) (torsion_level_structure_derived o)
theorem torsion_level_reduction_input (_o : AssemblyInputs) : PureShimura2.Lattice3.LevelSubgroupEtaleAssembly :=
  PureShimura2.Lattice3.level_subgroup_etale_assembly
theorem torsion_level_subgroup_etale_reduction (o : AssemblyInputs) : PureShimura2.Lattice3.LevelSubgroupEtaleReduction :=
  torsion_level_reduction_input o (torsion_weight_consequence o) (mod_p_good_point_statement o) (lattice_projection_bound2 o) (conditional_rational_torsion_bound o) (torsion_weight_estimate_refined o) (torsion_family_consequence o) (torsion_comparison_input o) (lattice_base_fact2 o) (lattice_automorphism_bound o) (lattice_derived_bound o) (torsion_general_frob_and_reduction o) (torsion_level_structure_refined o)
theorem torsion_etale_reduction_consequence (o : AssemblyInputs) : PureShimura2.Lattice3.DiagonalTorsionFromInverse :=
  PureShimura2.Lattice3.Q.diagonal_torsion_from_inverse (scale_factor_auxiliary o) (scale_factor_property o) (aux_generator_count_assembly o)
theorem torsion_level_bound (o : AssemblyInputs) : PureShimura2.Lattice3.DerivationKernelReduction :=
  PureShimura2.Lattice3.Reduction25.derivation_kernel_of_local_constancy (f_lie_input o)
theorem torsion_level_bound_refined (o : AssemblyInputs) : PureShimura2.Lattice3.DerivationKernelCondition :=
  torsion_level_bound o (matrix_structure_derived o) (torsion_weight_consequence o) (lattice_projective_bound o) (lattice_p_fact o) (lattice_torsion_assembly o) (torsion_family_consequence o) (lattice_base_fact2 o) (lattice_derived_bound o) (torsion_weight_estimate o) (torsion_level_structure_derived o) (torsion_level_structure_refined o) (torsion_level_subgroup_etale_reduction o)
theorem torsion_level_comparison (o : AssemblyInputs) : PureShimura2.Lattice3.SplitPrimeHeckeAssembly :=
  PureShimura2.Lattice3.Q.local_galois_assembly (scale_factor_auxiliary o) (scale_factor_property o)
theorem lattice_projective_property (_o : AssemblyInputs) : PureShimura2.Lattice3.exists_translate_compatible_reduction :=
  PureShimura2.Lattice3.P.exists_good_translate_holds
theorem lattice_primary_property (o : AssemblyInputs) : PureShimura2.Lattice3.FrobeniusLiftingProperty :=
  PureShimura2.Lattice3.P.period_matrices_of_integral_pairing (mod_p_good_point_statement o)
theorem torsion_level_estimate (o : AssemblyInputs) : PureShimura2.Lattice3.SplitPrimeAllLevelHeckeSpec :=
  torsion_level_comparison o (aux_generator_frobenius_norm o) (aux_generator_count_assembly o) (matrix_structure_derived o) (lattice_pair_model_property2 o) (torsion_weight_consequence o) (valuation_reduction_input o) (mod_p_good_point_statement o) (lattice_p_fact o) (lattice_primary_bound o) (lattice_projective_property o) (lattice_primary_property o) (torsion_family_consequence o) (torsion_comparison_input o) (torsion_comparison_derived o) (lattice_base_fact2 o) (lattice_derived_bound o) (torsion_chart_estimate o) (torsion_general_frob_and_reduction o) (torsion_weight_estimate o) (torsion_level_subgroup_etale_reduction o)
theorem torsion_level_estimate_refined (o : AssemblyInputs) : PureShimura2.Lattice3.LocalLiftFrameAssembly :=
  PureShimura2.Lattice3.Q.final_reduction_assembly (scale_factor_auxiliary o) (scale_factor_property o)
theorem torsion_level_derived_bound (o : AssemblyInputs) : PureShimura2.Lattice3.LocalLiftToCongruenceFrame :=
  torsion_level_estimate_refined o (aux_generator_frobenius_norm o) (aux_generator_count_assembly o) (valuation_reduction_input o) (torsion_p_fact o) (mod_p_good_point_statement o) (lattice_p_fact o) (lattice_projective_property o) (lattice_primary_property o) (torsion_family_consequence o) (torsion_comparison_input o) (torsion_comparison_derived o) (lattice_base_fact2 o) (lattice_derived_bound o) (torsion_chart_estimate o) (torsion_general_frob_and_reduction o) (torsion_level_subgroup_etale_reduction o)
theorem torsion_level_assembly (o : AssemblyInputs) : PureShimura2.Lattice3.BoundedDiagonalTorsion :=
  torsion_etale_reduction_consequence o (aux_generator_frobenius_norm o) (matrix_structure_derived o) (torsion_weight_consequence o) (valuation_reduction_input o) (torsion_p_fact o) (mod_p_good_point_statement o) (lattice_primary_bound o) (conditional_rational_torsion_bound o) (torsion_weight_estimate_refined o) (torsion_family_consequence o) (torsion_comparison_input o) (torsion_comparison_derived o) (lattice_base_fact2 o) (lattice_automorphism_bound o) (torsion_general_frob_and_reduction o) (torsion_level_structure_refined o) (torsion_level_bound_refined o) (torsion_level_estimate o) (torsion_level_derived_bound o)
theorem scheme_torsion_consequence (o : AssemblyInputs) (S : PureShimura2.Scheme2) : PureShimura2.normalizationMatrix.ExistsSplitFrobModelLift S :=
  torsion_structure_input o (torsion_weight_consequence o) (mod_p_good_point_statement o) (lattice_aux_fact o) (torsion_weight_estimate_refined o) (torsion_family_consequence o) (torsion_comparison_input o) (lattice_base_fact2 o) (lattice_automorphism_bound o) (lattice_derived_bound o) (torsion_general_frob_and_reduction o) (torsion_weight_estimate o) (torsion_level_structure_refined o) (torsion_level_subgroup_etale_reduction o) (torsion_level_assembly o) S (good_reduction_and_hecke_bounds2 o S)
theorem theta_uniformity_input (_o : AssemblyInputs) : PureShimura2.hwLe.DeriveLevelThreeFrobCorresp :=
  PureShimura2.hwLe.huSpec3
theorem theta_uniform_bounds (o : AssemblyInputs) : PureShimura2.hwLe.UniformBounds2 :=
  PureShimura2.hwLe.span_le2 (valuation_reduction_input o) (valuation_secondary_input o) (prime_to_p_torsion_generation6 o) (mod_p_good_point_statement o)
theorem torsion_uniformity_consequence (o : AssemblyInputs) : PureShimura2.Lattice3.lift_preserves_integral_frob_congruence :=
  PureShimura2.Lattice3.P.of_eqOn (mod_p_good_point_statement o)
theorem theta_uniformity_derived (o : AssemblyInputs) : PureShimura2.hwLe.FrobeniusCongruenceOrbitLift :=
  PureShimura2.hwLe.frobenius_orbit_lift_of_inputs (valuation_reduction_input o) (prime_to_p_torsion_generation6 o) (mod_p_good_point_statement o) (lattice_projective_bound o) (torsion_uniformity_consequence o)
theorem theta_coordinate_comparison_input (_o : AssemblyInputs) : PureShimura2.hwLe.ProjectorRealizationFromExt :=
  PureShimura2.hwLe.degree_closure_realization
theorem theta_coordinate_comparison (o : AssemblyInputs) : PureShimura2.hwLe.BoundedProjectorRealization :=
  theta_coordinate_comparison_input o (f_lie_input o) (aux_generator_frobenius_norm o) (aux_contraction_assembly o) (uniform_point_bounds_assembly o) (lie_family_structure_derived o) (torsion_comparison_input o) (torsion_comparison_derived o) (lattice_base_fact2 o) (lattice_automorphism_bound o)
theorem theta_coordinate_auxiliary_input (_o : AssemblyInputs) : PureShimura2.hwLe.Level3OrbitRelationCriterion :=
  PureShimura2.hwLe.level3_orbit_relation_criterion_holds
theorem theta_coordinate_estimate (o : AssemblyInputs) : PureShimura2.hwLe.Level3FrobFrameAssembly :=
  PureShimura2.hwLe.reduction_step3 (scale_factor_auxiliary o) (scale_factor_property o)
theorem theta_coordinate_estimate_refined (o : AssemblyInputs) : PureShimura2.hwLe.Level3FrobFrameTransfer :=
  theta_coordinate_estimate o (f_lie_input o) (aux_generator_frobenius_norm o) (aux_generator_count_assembly o) (torsion_family_consequence o) (torsion_comparison_input o) (torsion_comparison_derived o) (lattice_base_fact2 o) (lattice_derived_bound o) (torsion_chart_estimate o) (torsion_general_frob_and_reduction o) (torsion_level_subgroup_etale_reduction o)
theorem lie_family_estimate (o : AssemblyInputs) : PureShimura2.SquareMatrix3.ModThreeReduction :=
  theta_uniformity_input o (torsion_weight_consequence o) (mod_p_good_point_statement o) (theta_uniform_bounds o) (theta_uniformity_derived o) (theta_height_consequence o) (theta_coordinate_comparison o) (theta_coordinate_auxiliary_input o) (theta_coordinate_estimate_refined o) (torsion_weight_estimate_refined o) (torsion_family_consequence o) (torsion_comparison_input o) (lattice_base_fact2 o) (lattice_derived_bound o) (torsion_weight_estimate o) (torsion_general_frob_and_reduction o) (torsion_level_structure_refined o) (torsion_level_subgroup_etale_reduction o)
theorem arithmetic_structure_derived (o : AssemblyInputs) : PureShimura2.extendLie.renamingAwayTransfer :=
  PureShimura2.extendLie.agreeOff (aux_generator_count_assembly o)
theorem arithmetic_structure_input (_o : AssemblyInputs) : PureShimura2.extendLie.FormCharacterization :=
  PureShimura2.extendLie.formCharacterization_holds
theorem arithmetic_structure_auxiliary (_o : AssemblyInputs) : PureShimura2.extendLie.FirstAuxIndex :=
  PureShimura2.extendLie.DegreeProjectionAndEtale.leading_block_matrix_bound
theorem arithmetic_comparison_derived (o : AssemblyInputs) : PureShimura2.extendLie.transferAcrossDomain :=
  PureShimura2.extendLie.sigma_equivariant (aux_contraction_assembly o)
theorem arithmetic_comparison_refined (o : AssemblyInputs) : PureShimura2.extendLie.SecondAuxIndex :=
  PureShimura2.extendLie.alpha_vanishes_on_grade_two (arithmetic_structure_auxiliary o) (arithmetic_comparison_derived o) (galois_equiv_theta_ratios4 o) (frobenius_norm_b_bound o)
theorem arithmetic_comparison_input (_o : AssemblyInputs) : PureShimura2.extendLie.EtaleReductionAndChartTransfer :=
  PureShimura2.extendLie.DegreeProjectionAndEtale.etale_reduction_and_chart_transfer
theorem height_descent_base_input (_o : AssemblyInputs) : PureShimura2.matrixSubring2.transformedGrowthSumAssembly :=
  PureShimura2.matrixSubring2.P.transformed_growth_sum_holds
theorem local_height_bound_from_regularity (_o : AssemblyInputs) : PureShimura2.matrixSubring2.AlgebraicRelationProperty :=
  PureShimura2.matrixSubring2.P.int
theorem height_descent_comparison_input (_o : AssemblyInputs) : PureShimura2.matrixSubring2.PolynomialBoundOfLogDescent :=
  PureShimura2.matrixSubring2.P.dual_apply_sum_mul_eval
theorem height_descent_auxiliary_input (_o : AssemblyInputs) : PureShimura2.matrixSubring2.boundedFrameMatrixFromSmoothness :=
  PureShimura2.matrixSubring2.boundedFrame_from_smoothness_holds
theorem finite_growth_algebra_aux (_o : AssemblyInputs) : PureShimura2.FiniteGrowthAlgebra.FrobeniusTwistedSurjectivity :=
  PureShimura2.FiniteGrowthAlgebra.frobeniusTwistedSurjectivity_holds
theorem height_descent_rational_torsion_bound (_o : AssemblyInputs) : PureShimura2.matrixSubring2.ConditionalRationalTorsionBound :=
  PureShimura2.matrixSubring2.FinitenessStatement.tor
theorem height_descent_torsion_input (_o : AssemblyInputs) : PureShimura2.matrixSubring2.smoothEtaleNeighborhoodExists :=
  PureShimura2.matrixSubring2.smooth_etale_neighborhood_holds
theorem height_descent_torsion_consequence (o : AssemblyInputs) : PureShimura2.matrixSubring2.BoundedFrameMatrixExists :=
  height_descent_auxiliary_input o (finite_growth_algebra_aux o) (height_descent_rational_torsion_bound o) (height_descent_torsion_input o)
theorem height_descent_field_input (_o : AssemblyInputs) : PureShimura2.matrixSubring2.DiscreteValueAndLogHeightBounds :=
  PureShimura2.matrixSubring2.discrete_value_height_bounds_holds
theorem height_descent_coordinate_input (_o : AssemblyInputs) : PureShimura2.matrixSubring2.jetCombinationExtension :=
  PureShimura2.matrixSubring2.exists_chart_algebra_containing
theorem height_descent_field_auxiliary (_o : AssemblyInputs) : PureShimura2.matrixSubring2.DomainPointsHaveHermitianLifts :=
  PureShimura2.matrixSubring2.chart_points_realized_holds
theorem scale_factor_abelian (o : AssemblyInputs) : PureShimura2.scaleFactor5.ChartAnalyticityLaws :=
  PureShimura2.scaleFactor5.Ab.eq_zero_of_eventually_zero_convex (branch_period_coordinate_topology o) (defining_matrix_height_bound4 o)
theorem scale_factor_number_field (o : AssemblyInputs) : PureShimura2.scaleFactor5.valuationModelCriterion :=
  PureShimura2.scaleFactor5.ChartVectorFieldCalculus.valuation_criterion_of_bound (normal_domain_automorphism_properties o) (n_side_bounded_frobenius_prime o) (defining_matrix_height_bound4 o)
theorem torsion_level_from_three_bounds (o : AssemblyInputs) : PureShimura2.scaleFactor5.torsionLevelFromThreeBounds :=
  PureShimura2.scaleFactor5.ChartVectorFieldCalculus.hcLe2 (normal_domain_automorphism_properties o) (n_side_bounded_frobenius_prime o) (n_side_consequence o)
theorem height_descent_field_consequence (o : AssemblyInputs) : PureShimura2.matrixSubring2.ChartDerivations2 :=
  PureShimura2.matrixSubring2.ModelTranslations.core_statements_holds (scale_factor_abelian o) (scale_factor_number_field o) (torsion_level_from_three_bounds o) (entrywise_analytic_primary_input o) (entrywise_analytic_secondary o)
theorem height_descent_field_refinement (o : AssemblyInputs) : PureShimura2.matrixSubring2.BoundedLocalDataPrimes :=
  PureShimura2.matrixSubring2.bounded_local_data_primes_of_inputs (wronskian_nonvanishing o) (domain_automorphism_consequence o) (lie_frame_derived o) (aux_reduction_assembly o)
theorem height_descent_relation_input (_o : AssemblyInputs) : PureShimura2.matrixSubring2.SpanCongruenceBound :=
  PureShimura2.matrixSubring2.P.height_bound_of_growth_and_placement
theorem height_descent_relation_consequence (o : AssemblyInputs) : PureShimura2.matrixSubring2.DerivationFromBoundedRelations :=
  PureShimura2.matrixSubring2.P.jets (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (height_descent_relation_input o)
theorem height_descent_image_input (_o : AssemblyInputs) : PureShimura2.matrixSubring2.EffectiveBoundStatement :=
  PureShimura2.matrixSubring2.P.vanishing_of_lattice_translates
theorem scale_factor_frame_bound (o : AssemblyInputs) : PureShimura2.scaleFactor5.SpecialPointStructure2 :=
  PureShimura2.scaleFactor5.SpecialPointStructure.special_point_properties_hold (domain_automorphism_consequence o) (f_lie_input o) (f_lie_frame_consequence o) (lie_frame_derived o) (level_three_stabilizer_fixes_lie_center o)
theorem height_descent_image_estimate (o : AssemblyInputs) : PureShimura2.matrixSubring2.specialPointJetAlgebraicity :=
  PureShimura2.matrixSubring2.P.localStatement_of (height_descent_image_input o) (height_descent_relation_consequence o) (scale_factor_frame_bound o)
theorem height_descent_image_auxiliary (_o : AssemblyInputs) : PureShimura2.matrixSubring2.polynomialClosureProperties :=
  PureShimura2.matrixSubring2.P.right_base_of_compatible_forms
theorem height_descent_image_refinement (o : AssemblyInputs) : PureShimura2.matrixSubring2.rowVanishingFromSpecialPoints :=
  PureShimura2.matrixSubring2.P.frame_projection_entries (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (lie_frame_derived o) (height_descent_image_auxiliary o)
theorem rational_image_and_height_bound2 (o : AssemblyInputs) : PureShimura2.matrixSubring2.RationalImageAndCanonicalHeightBound :=
  PureShimura2.matrixSubring2.P.embed2 (height_descent_field_input o) (height_descent_relation_consequence o) (height_descent_image_estimate o) (height_descent_image_refinement o)
theorem prime_to_p_torsion_generation (o : AssemblyInputs) : PureShimura2.matrixSubring2.PrimeToPTorsionGeneration :=
  PureShimura2.matrixSubring2.P.gen (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (height_descent_field_input o) (height_descent_relation_consequence o) (rational_image_and_height_bound2 o)
theorem height_descent_generation_input (_o : AssemblyInputs) : PureShimura2.matrixSubring2.semisimpleGradingNormalForm :=
  PureShimura2.matrixSubring2.semisimple_grading_normal_form_holds
theorem finite_growth_algebra_basic (_o : AssemblyInputs) : PureShimura2.FiniteGrowthAlgebra.BoundedSeminormKernelGenerators :=
  PureShimura2.FiniteGrowthAlgebra.kernel_generators
theorem bounded_common_field_extension5 (_o : AssemblyInputs) : PureShimura2.FiniteGrowthAlgebra.boundedCommonFieldExtension :=
  PureShimura2.FiniteGrowthAlgebra.boundedCommonFieldExtension_holds
theorem finite_growth_algebra_extra (_o : AssemblyInputs) : PureShimura2.FiniteGrowthAlgebra.BruhatDecomposition :=
  PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex.bruhat_decomposition_holds
theorem finite_growth_algebra_property (_o : AssemblyInputs) : PureShimura2.FiniteGrowthAlgebra.domainAutomorphismProperties :=
  PureShimura2.FiniteGrowthAlgebra.domain_automorphism_properties3
theorem invariants_separate_cartan_orbits (_o : AssemblyInputs) : PureShimura2.FiniteGrowthAlgebra.InvariantsSeparateCartanOrbits :=
  PureShimura2.FiniteGrowthAlgebra.invariant_separation_holds
theorem height_descent_growth_consequence (o : AssemblyInputs) : PureShimura2.matrixSubring2.existsInvariantPolynomials :=
  PureShimura2.LatticeModel.Reduction25.analytic_function_field_of_inputs (finite_growth_algebra_basic o) (bounded_common_field_extension5 o) (finite_growth_algebra_extra o) (finite_growth_algebra_property o) (invariants_separate_cartan_orbits o)
theorem height_descent_growth_refined (o : AssemblyInputs) : PureShimura2.matrixSubring2.RectangleKernelExistence :=
  PureShimura2.matrixSubring2.FinitenessStatement.exists_twisted_conjugate2 (height_descent_generation_input o) (height_descent_growth_consequence o)
theorem bounded_coordinate_descent (o : AssemblyInputs) : PureShimura2.matrixSubring2.LocalStructureStatement :=
  PureShimura2.matrixSubring2.P.height_condition_of_subgroup_vanishing (n_side_bounded_frobenius_prime o) (normal_domain_automorphism_properties o) (height_descent_relation_consequence o)
theorem coordinate_descent_auxiliary (_o : AssemblyInputs) : PureShimura2.matrixSubring2.BoundedThetaSetupExists :=
  PureShimura2.matrixSubring2.bounded_theta_setup_exists3
theorem coordinate_descent_consequence (o : AssemblyInputs) : PureShimura2.matrixSubring2.SemisimpleTorsionApproximation :=
  PureShimura2.matrixSubring2.P.tau2 (domain_automorphism_consequence o) (lie_frame_derived o) (height_descent_field_input o) (height_descent_comparison_input o) (height_descent_relation_consequence o) (coordinate_descent_auxiliary o) (bounded_coordinate_descent o)
theorem coordinate_descent_refined (o : AssemblyInputs) : PureShimura2.matrixSubring2.equivariantFrameComparison :=
  PureShimura2.matrixSubring2.P.hkm2 (normal_domain_automorphism_properties o) (height_descent_field_input o) (height_descent_relation_consequence o)
theorem coordinate_descent_assembly (o : AssemblyInputs) : PureShimura2.matrixSubring2.ExpansionWitness :=
  height_descent_base_input o (scale_factor_abelian_lie o) (special_point_fixing_automorphism2 o) (local_height_bound_from_regularity o) (height_descent_comparison_input o) (height_descent_torsion_consequence o) (height_descent_field_input o) (height_descent_coordinate_input o) (height_descent_field_auxiliary o) (height_descent_field_consequence o) (height_descent_field_refinement o) (prime_to_p_torsion_generation o) (height_descent_growth_refined o) (bounded_coordinate_descent o) (coordinate_descent_consequence o) (coordinate_descent_refined o)
theorem arithmetic_descent_consequence (o : AssemblyInputs) : PureShimura2.extendLie.hFamilyBound2 :=
  PureShimura2.matrixSubring2.EtaleSubringBounds.ack_iterate_bound (coordinate_descent_assembly o) (height_descent_field_auxiliary o)
theorem scheme_descent_consequence (o : AssemblyInputs) (S : PureShimura2.Scheme2) : PureShimura2.extendLie.firstStageValue S :=
  PureShimura2.extendLie.ThetaModelValuation.thetaPowerProducts (S := S) (full_model_reduction_above2 o) (pair_model_property3 o) (pair_model_star o) (reduction_extra_fact o) (pair_model_auxiliary o) (valuation_secondary_input o) (torsion_weight_estimate o) (torsion_comparison_derived o) (lattice_base_fact2 o) (arithmetic_structure_derived o) (arithmetic_structure_input o) (arithmetic_structure_auxiliary o) (arithmetic_comparison_refined o) (arithmetic_comparison_input o) (arithmetic_descent_consequence o) (frobenius_norm_b_property o) (good_reduction_and_hecke_bounds2 o S)
theorem holomorphic_coordinate_height_bound (_o : AssemblyInputs) : PureShimura2.extendLie.HolomorphicCoordinateHeightComparison :=
  PureShimura2.extendLie.R.composeLeft
theorem arithmetic_basis_input (_o : AssemblyInputs) : PureShimura2.extendLie.PeriodRepresentationOfChartBounds :=
  PureShimura2.extendLie.R.cast_val_of_dvd
theorem arithmetic_basis_auxiliary (_o : AssemblyInputs) : PureShimura2.extendLie.existsWeightZeroQuotient :=
  PureShimura2.extendLie.R.exists_etale_coord_derivations
theorem arithmetic_generation_input (_o : AssemblyInputs) : PureShimura2.extendLie.EtaleCoordinateProperties :=
  PureShimura2.extendLie.R.etale_coordinate_ring_properties
theorem arithmetic_generation_auxiliary (_o : AssemblyInputs) : PureShimura2.extendLie.AnalyticEtaleLifting :=
  PureShimura2.extendLie.EtaleAnalyticContinuation.imp_of_const
theorem arithmetic_gram_input (_o : AssemblyInputs) : PureShimura2.extendLie.HenselianLifting :=
  PureShimura2.extendLie.R.hElim2
theorem arithmetic_gram_auxiliary (_o : AssemblyInputs) : PureShimura2.extendLie.MixedArithmeticStatement :=
  PureShimura2.extendLie.point2
theorem gram_determinant_generation_bounds (o : AssemblyInputs) : PureShimura2.extendLie.GramDeterminantAndGenerationBounds :=
  PureShimura2.extendLie.HeightBoundStatement3.reg2 (local_height_bound_from_regularity o)
theorem arithmetic_gram_consequence (o : AssemblyInputs) : PureShimura2.extendLie.galoisConjugationCompatibility :=
  PureShimura2.extendLie.HeightBoundStatement3.commute_conj_iff (local_height_bound_from_regularity o) (arithmetic_comparison_derived o)
theorem height_descent_chart_realization (_o : AssemblyInputs) : PureShimura2.matrixSubring2.FrameChartExistence :=
  PureShimura2.matrixSubring2.P.frame_chart_exists
theorem arithmetic_chart_consequence (o : AssemblyInputs) : PureShimura2.extendLie.discLiftingCriterion :=
  PureShimura2.extendLie.HeightBoundStatement3.hGlb (holomorphic_coordinate_height_bound o) (arithmetic_basis_input o) (arithmetic_basis_auxiliary o) (arithmetic_generation_input o) (arithmetic_generation_auxiliary o) (arithmetic_gram_input o) (arithmetic_gram_auxiliary o) (gram_determinant_generation_bounds o) (arithmetic_gram_consequence o) (height_descent_chart_realization o)
theorem arithmetic_chart_auxiliary (_o : AssemblyInputs) : PureShimura2.extendLie.UniversalLiftExists :=
  PureShimura2.extendLie.R.torsion_bound_of_projection_inputs
theorem arithmetic_chart_estimate (o : AssemblyInputs) : PureShimura2.extendLie.SpecializationStatement2 :=
  PureShimura2.extendLie.R.finiteness_consequence_of_existence (hw_le_consequence o)
theorem arithmetic_chart_estimate_refined (o : AssemblyInputs) : PureShimura2.extendLie.chartDataProperties :=
  PureShimura2.extendLie.pointAtSix.valuation_point_comparison_holds (arithmetic_chart_estimate o) (arithmetic_gram_auxiliary o) (arithmetic_chart_auxiliary o)
theorem arithmetic_chart_derived_bound (o : AssemblyInputs) : PureShimura2.extendLie.chartAlgebraExistence :=
  PureShimura2.extendLie.PadicChartDescent.residue_agreement_statement_of_inputs (arithmetic_basis_auxiliary o) (arithmetic_generation_input o) (arithmetic_chart_auxiliary o) (arithmetic_gram_input o) (arithmetic_gram_auxiliary o) (height_descent_chart_realization o)
theorem height_descent_morphism_input (_o : AssemblyInputs) : PureShimura2.matrixSubring2.frameTransitionCompatibility :=
  PureShimura2.matrixSubring2.P.transport_compatibility_assembly
theorem arithmetic_morphism_consequence (o : AssemblyInputs) : PureShimura2.extendLie.chartMorphismUniqueness :=
  PureShimura2.extendLie.PadicChartDescent.exists_congruence_elt_of_activity (arithmetic_basis_auxiliary o) (arithmetic_generation_input o) (arithmetic_chart_auxiliary o) (height_descent_chart_realization o) (height_descent_morphism_input o)
theorem arithmetic_point_morphisms (o : AssemblyInputs) : PureShimura2.extendLie.PointMorphisms :=
  PureShimura2.extendLie.ArithmeticComputability.pre_finiteness_statement_holds (arithmetic_chart_auxiliary o) (arithmetic_chart_estimate o) (arithmetic_gram_auxiliary o) (arithmetic_gram_consequence o) (arithmetic_chart_estimate_refined o) (arithmetic_chart_derived_bound o) (arithmetic_morphism_consequence o)
theorem arithmetic_quotient_input (_o : AssemblyInputs) : PureShimura2.extendLie.ModularApproximation :=
  PureShimura2.extendLie.R.exists_pow_eval_lower_bound
theorem arithmetic_bounded_quotient_family (_o : AssemblyInputs) : PureShimura2.extendLie.boundedQuotientFamily :=
  PureShimura2.extendLie.isAdmissible.exists_scaled_trace_projection
theorem arithmetic_ground_relation (o : AssemblyInputs) : PureShimura2.extendLie.FieldEnlargementBound :=
  PureShimura2.extendLie.evalRight (arithmetic_bounded_quotient_family o) (arithmetic_generation_input o)
theorem arithmetic_uniform_general_type_bound (o : AssemblyInputs) : PureShimura2.extendLie.uniformGeneralTypeBound :=
  PureShimura2.extendLie.level2 (arithmetic_ground_relation o) (arithmetic_bounded_quotient_family o) (arithmetic_generation_input o)
theorem arithmetic_quotient_consequence (o : AssemblyInputs) : PureShimura2.extendLie.lowRankChartStability :=
  PureShimura2.extendLie.pointAtSix.assemble_translate_framework (arithmetic_generation_input o) (arithmetic_basis_auxiliary o) (arithmetic_quotient_input o) (arithmetic_comparison_derived o) (gram_determinant_generation_bounds o) (arithmetic_gram_consequence o) (arithmetic_uniform_general_type_bound o)
theorem arithmetic_galois_input (_o : AssemblyInputs) : PureShimura2.extendLie.PushoutProperties :=
  PureShimura2.extendLie.R.pushout_with_derivations_exists
theorem arithmetic_galois_auxiliary (_o : AssemblyInputs) : PureShimura2.extendLie.LiftingStatement5 :=
  PureShimura2.extendLie.R.push
theorem arithmetic_reduction_consequence (o : AssemblyInputs) : PureShimura2.extendLie.exists_canonical_frobenius_evaluation :=
  PureShimura2.extendLie.pointAtSix.main_assembly4 (arithmetic_generation_input o) (holomorphic_coordinate_height_bound o) (arithmetic_galois_input o) (arithmetic_galois_auxiliary o) (arithmetic_gram_input o) (arithmetic_basis_input o) (arithmetic_gram_auxiliary o) (arithmetic_uniform_general_type_bound o)
theorem arithmetic_galois_consequence (o : AssemblyInputs) : PureShimura2.extendLie.ChartAdmissibilityStatement :=
  PureShimura2.extendLie.PadicChartDescent.hom_isSaturated (arithmetic_chart_auxiliary o) (arithmetic_bounded_quotient_family o) (arithmetic_chart_estimate_refined o)
theorem arithmetic_algebraic_integer_galois (o : AssemblyInputs) : PureShimura2.extendLie.hTwoLeC :=
  PureShimura2.extendLie.ArithmeticComputability.finiteness_statement_holds (height_descent_chart_realization o) (arithmetic_basis_auxiliary o) (arithmetic_generation_input o) (arithmetic_chart_auxiliary o) (arithmetic_gram_input o) (arithmetic_quotient_consequence o) (arithmetic_chart_estimate_refined o) (arithmetic_reduction_consequence o) (arithmetic_chart_derived_bound o) (arithmetic_morphism_consequence o) (arithmetic_galois_consequence o)
theorem arithmetic_relative_scaled_basis (o : AssemblyInputs) : PureShimura2.extendLie.RelativeScaledBasisBound :=
  PureShimura2.extendLie.pointAtSix.eval2 (arithmetic_generation_input o) (arithmetic_basis_auxiliary o) (arithmetic_quotient_input o) (arithmetic_galois_auxiliary o) (arithmetic_chart_estimate o) (arithmetic_comparison_derived o) (arithmetic_gram_auxiliary o) (gram_determinant_generation_bounds o)
theorem arithmetic_scaled_basis_consequence (o : AssemblyInputs) : PureShimura2.extendLie.FieldEmbeddingTransfer :=
  PureShimura2.extendLie.ArithmeticComputability.finiteness_branch_of_auxiliary_results (arithmetic_generation_input o) (arithmetic_galois_auxiliary o) (arithmetic_chart_auxiliary o) (arithmetic_gram_input o) (gram_determinant_generation_bounds o) (arithmetic_quotient_consequence o) (arithmetic_relative_scaled_basis o) (arithmetic_reduction_consequence o) (arithmetic_chart_derived_bound o) (arithmetic_morphism_consequence o)
theorem arithmetic_absolute_value_input (_o : AssemblyInputs) : PureShimura2.extendLie.ConstantsOfCompletion :=
  PureShimura2.extendLie.R.approxClosure_isSystem
theorem arithmetic_diagonal_absolute_values (o : AssemblyInputs) : PureShimura2.extendLie.DiagonalAbsoluteValueEstimates :=
  PureShimura2.extendLie.ChartAmalgamation.slotLabels (arithmetic_basis_auxiliary o) (arithmetic_generation_input o) (arithmetic_chart_auxiliary o) (arithmetic_gram_input o) (arithmetic_absolute_value_input o) (arithmetic_gram_auxiliary o) (gram_determinant_generation_bounds o) (arithmetic_chart_estimate_refined o) (arithmetic_relative_scaled_basis o) (arithmetic_reduction_consequence o) (arithmetic_chart_derived_bound o) (arithmetic_morphism_consequence o) (arithmetic_galois_consequence o)
theorem arithmetic_valuative_certificate (o : AssemblyInputs) : PureShimura2.extendLie.ValuativeCertificate :=
  PureShimura2.extendLie.PadicChartDescent.widthFactor (arithmetic_basis_auxiliary o) (arithmetic_generation_input o) (arithmetic_chart_auxiliary o) (arithmetic_generation_auxiliary o) (height_descent_chart_realization o) (arithmetic_galois_consequence o)
theorem arithmetic_valuation_auxiliary (_o : AssemblyInputs) : PureShimura2.extendLie.heckeOperatorAxioms :=
  PureShimura2.extendLie.hKindsBound
theorem arithmetic_valuation_consequence (o : AssemblyInputs) : PureShimura2.extendLie.projectiveValuationBound :=
  PureShimura2.extendLie.ExtendStep.theorem_of_points_transfer (arithmetic_gram_auxiliary o) (arithmetic_comparison_derived o)
theorem arithmetic_certificate_consequence (o : AssemblyInputs) : PureShimura2.extendLie.growthStatement :=
  PureShimura2.extendLie.ExtendStep.hPowerLower2 (arithmetic_galois_input o) (arithmetic_basis_auxiliary o) (arithmetic_generation_input o) (arithmetic_chart_auxiliary o) (arithmetic_valuation_auxiliary o) (arithmetic_comparison_derived o) (arithmetic_gram_auxiliary o) (gram_determinant_generation_bounds o) (arithmetic_gram_consequence o) (arithmetic_valuation_consequence o) (arithmetic_galois_consequence o)
theorem arithmetic_certificate_refined (o : AssemblyInputs) : PureShimura2.extendLie.ConjugateSubvarietyExistence :=
  PureShimura2.extendLie.ArithmeticComputability.hLowerBound6 (arithmetic_generation_input o) (arithmetic_chart_auxiliary o) (arithmetic_gram_input o) (arithmetic_basis_input o) (arithmetic_galois_input o)
theorem arithmetic_inertia_input (_o : AssemblyInputs) : PureShimura2.extendLie.FiniteEtaleFromDerivations :=
  PureShimura2.extendLie.EtaleIntegralityCriteria.etale_finite_of_bounded_derivations
theorem arithmetic_inertia_auxiliary (_o : AssemblyInputs) : PureShimura2.extendLie.IntegralModelExtension :=
  PureShimura2.extendLie.IntegralClosureEtale.etale_localization_integral_closure_holds
theorem arithmetic_inertia_consequence (o : AssemblyInputs) : PureShimura2.extendLie.ConjugateSubvarietyRigidity :=
  PureShimura2.extendLie.ExtendCore.hC8Le (arithmetic_galois_consequence o) (arithmetic_valuation_auxiliary o) (arithmetic_comparison_derived o) (gram_determinant_generation_bounds o) (arithmetic_gram_consequence o) (arithmetic_galois_input o) (arithmetic_inertia_input o) (arithmetic_gram_auxiliary o) (arithmetic_chart_auxiliary o) (arithmetic_inertia_auxiliary o) (arithmetic_valuation_consequence o)
theorem arithmetic_inertia_finiteness (o : AssemblyInputs) : PureShimura2.extendLie.InertiaFiniteness :=
  PureShimura2.extendLie.ChartAmalgamation.inertia_of_inputs (arithmetic_generation_input o) (arithmetic_chart_auxiliary o) (arithmetic_basis_input o) (arithmetic_chart_estimate_refined o) (arithmetic_galois_consequence o)
theorem scheme_inertia_consequence (o : AssemblyInputs) (S : PureShimura2.Scheme2) : PureShimura2.normalizationMatrix.GradedFamilyAuxiliaryData S :=
  PureShimura2.extendLie.weightedColumnBlocks (S := S) (scheme_descent_consequence o S) (arithmetic_chart_consequence o) (arithmetic_point_morphisms o) (arithmetic_algebraic_integer_galois o) (arithmetic_scaled_basis_consequence o) (arithmetic_diagonal_absolute_values o) (arithmetic_valuative_certificate o) (arithmetic_certificate_consequence o) (arithmetic_certificate_refined o) (arithmetic_inertia_consequence o) (arithmetic_inertia_finiteness o) (mod_p_good_point_statement o)
theorem translation_invariant_size_base (_o : AssemblyInputs) : PureShimura2.hasTranslationInvariantSize.TorsionReductionRigidity :=
  PureShimura2.hasTranslationInvariantSize.torsion_reduction_rigidity_holds
theorem scheme_translation_size_consequence (o : AssemblyInputs) (S : PureShimura2.Scheme2) : PureShimura2.normalizationMatrix.ExistsFrobFrameOperator S :=
  PureShimura2.HeightCountStatement.squareInterp (aux_contraction_assembly o) (translation_invariant_size_base o) (translation_invariant_size_aux o) (mod_p_good_point_statement o) (torsion_family_consequence o) S
theorem section_statement_holds (o : AssemblyInputs) (S : PureShimura2.Scheme2) : PureShimura2.normProduct.existsUniformFamilyModel S :=
  PureShimura2.normalizationMatrix.scheme_finiteness_of_analytic_bounds (S := S) (good_reduction_and_hecke_bounds2 o S) (frobenius_norm_derived_bound o) (scheme_frobenius_norm_consequence o S) (scheme_torsion_consequence o S) (lie_family_estimate o) (scheme_inertia_consequence o S) (scheme_translation_size_consequence o S)
theorem norm_product_bounded_field_extension (o : AssemblyInputs) : PureShimura2.normProduct.boundedCommonFieldExtension :=
  PureShimura2.normProduct.RealRootApproximation.hundred_le_lam (domain_automorphism_consequence o)
theorem lattice_model_m_property (_o : AssemblyInputs) : PureShimura2.LatticeModel.PeriodCoordinatesSatisfyDomain :=
  PureShimura2.LatticeModel.M.model_bound_of_growth_and_coordinates
theorem lattice_model_main3 (o : AssemblyInputs) (S : PureShimura2.Scheme2) : PureShimura2.LatticeModel.hasUniformReductionData S :=
  PureShimura2.LatticeModel.environment_bound_of_lie_models (S := S) (section_statement_holds o S) (good_reduction_and_hecke_bounds2 o S) (norm_product_bounded_field_extension o) (lattice_model_aux2 o) (lattice_model_m_property o)
theorem zilber_pink_reduction2 (o : AssemblyInputs) : ZilberPinkReduction.ThetaFamiliesExistForAllData :=
  ZilberPinkReduction.rankStructure (scale_factor_combined o)
theorem maximal_atypical_finite_of_assembly_inputs (o : AssemblyInputs) : ZilberPinkReduction.hMulLe17 :=
  Nonempty.elim (zilber_pink_reduction2 o) fun S => ZilberPinkReduction.special_closure_of_analytic_curve (S := S) (translation_size_consequence o) (lie_frame_derived o) (bounded_frobenius_prime_of_zilber_pink o) (auxiliary_base_fact o) (dimension_top_assembly o) (frobenius_weight_compatibility o) (lattice_model_main3 o S)

theorem special_closure_of_analytic_curve (h : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds) : PureShimura2.maximalAtypicalFinite := maximal_atypical_finite_of_assembly_inputs ⟨h.zeroFreeRegion, h.ch⟩ ()
end AbelianFinitenessAssembly
