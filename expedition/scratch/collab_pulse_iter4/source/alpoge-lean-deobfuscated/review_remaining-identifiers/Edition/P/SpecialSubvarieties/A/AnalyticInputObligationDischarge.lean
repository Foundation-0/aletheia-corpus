/- Reading edition
Defines a hypothesis bundle for analytic number theory inputs and systematically
discharges intermediate obligations across the atypical framework, finiteness branch,
analytic uniformization, theta arithmetic, and height descent namespaces.
-/

import P.Siegel.M.ModerateGrowthSubalgebra
import P.Siegel.F.FibreInterpolationAndFinalBranch
import P.Siegel.C.CoverLieAndRepresentationAssembly
import P.Siegel.U.UniformizationCoveringSections
import P.Siegel.R.RealSpanRationalFunctionals
import P.Siegel.R.RationalProjectionOfInvariants
import P.Siegel.A.AdjointSpanLieSubalgebra
import P.Siegel.S.SymplecticLieSpanClosure
import P.Siegel.A.AnticommutantRankConstancy
import P.Siegel.R.RealMatrixEvaluationInjectivity
import P.Siegel.C.CommutatorNormalizationDescent
import P.Siegel.S.SolutionCoverOfMatchedLocus
import P.Siegel.L.LocalSolutionViaImplicitFunction
import P.Siegel.C.CompactFundamentalSetForSolutions
import P.Siegel.L.LocalBranchesCoverSolutions
import P.Siegel.C.ConnectedComponentStabilizerCover
import P.Siegel.A.AdjointRepresentationHodgeForm
import P.Siegel.B.BlockDiagonalRepresentationExtension
import P.Siegel.S.SiegelPointComplexStructure
import P.Siegel.S.SiegelSpaceActionWellDefined
import P.Siegel.S.SiegelActionCocycle
import P.Siegel.S.SiegelDomainAnalyticity
import P.Siegel.C.ComplexStructureDerivative
import P.Siegel.S.SchwarzPickEntryBounds
import P.Siegel.L.LogGramDetAnalyticAssembly
import P.Siegel.M.ModularActionInverseAndStripBound
import P.Siegel.C.ConstancyOfSupremumHeight
import P.Siegel.A.AnalyticSectionInLevelSet
import P.Siegel.L.LevelSetAnalyticCoordinates
import P.Siegel.Z.ZeroDivisorDichotomyOnSolutions
import P.Siegel.A.AnalyticSectionThroughClosedSet
import P.Siegel.T.ThetaPolynomialHomogenization
import P.Siegel.P.PrimeIdealOfIrreducibleThetaLocus
import P.Siegel.S.SymplecticPeriodLieAlgebra
import P.Siegel.A.AnalyticityOfExponentialSums
import P.Siegel.T.ThetaFunctionAnalyticity
import P.Siegel.T.ThetaGrowthBounds
import P.Siegel.R.RationalPointIdentityPrinciple
import P.Siegel.M.ModerateGrowthFunctionAlgebra
import P.Siegel.S.SiegelPointSizeBounds
import P.Siegel.T.ThetaCharacteristicPeriodicity
import P.Siegel.T.ThetaTransformationLaw
import P.Siegel.G.GradientNondegeneracyAssembly
import P.Siegel.A.AutomorphicMatrixLevelReduction
import P.Siegel.T.ThetaModularityFromAuxiliary
import P.Siegel.T.ThetaUniformizationAssemblyPart2
import P.Siegel.R.RatioImmersionOfThetaCoordinates
import P.Siegel.C.ConditionalResultsSummary
import P.Siegel.T.ThetaIdealAndGaloisConjugation
import P.Siegel.H.HolomorphicRegularityAlgebraicLocus
import P.Siegel.T.ThetaCharacteristicHeightBoundsPart2
import P.Siegel.B.BlockRestrictionAndSymplecticConjugation
import P.Siegel.C.CountingGermPairsFromMatrices
import P.Siegel.T.ThetaGaloisPropertySummary
import P.Siegel.C.ComplexReindexingOfIntegerPolynomials
import P.Siegel.V.ValuationsOverAlgebraicClosureExtensions
import P.Siegel.G.GaloisMatchingOfComplexEmbeddings
import P.Siegel.R.RealSpanTransportOfLieConditions
import P.Siegel.S.SpectralProjectionVanishing
import P.Siegel.C.CubicFactorIdentityProof
import P.Siegel.T.TorsionReductionRigidityProof
import P.Siegel.D.DensityBoundOverPartitionedUnions
import P.Siegel.I.IntegralAnalyticFunctionsOnHalfPlane
import P.Siegel.B.BoundedFieldExtensionProof
import P.Siegel.R.RootsOfUnityAndHeightAbsorption
import P.Siegel.S.SurjectiveQuotientDensity
import P.Siegel.P.ParameterSelectionInequalities
import P.Siegel.H.HarnackInequalityUpperHalfPlane
import P.Siegel.U.UpperHalfPlaneComparisonProof
import P.Siegel.S.SiegelQuadraticFormPolarization
import P.Siegel.C.ConjugationInvarianceOfData
import P.Siegel.T.ThreeCirclesZeroDecay
import P.Siegel.T.ThetaRatioIntegralityAndFieldBounds
import P.Siegel.L.LimitThetaRatiosAndProportionality
import P.Siegel.N.NonvanishingNearIntegerPoints
import P.Siegel.A.AlgebraicallyIndependentPointsDense
import P.Siegel.A.AlgebraicIndependenceFromInjectiveDerivative
import P.Siegel.T.ThetaConeClosureAndHolomorphicCharts
import P.Siegel.G.GeneralPositionDensityOfDomains
import P.Siegel.M.MinimalLieDomainProperties
import P.Siegel.D.DensityOfSpecialPointsInLoci
import P.Siegel.C.CountabilityOfSpecialPoints
import P.Siegel.G.GaloisLiftingToSingleLieDomainTranslates
import P.Siegel.F.FrobeniusArgumentAssembly
import P.Siegel.I.IntegerPolynomialCoefficientBounds
import P.Siegel.A.AlgebraicityOfLieDomainOrbits
import P.Siegel.G.GaloisIntegralityFromConjugationAction
import P.AdditionalResults.F.FixedVectorsForLevelFourMatrices
import P.AdditionalResults.D.DerivationsOfPolynomialRelations
import P.AdditionalResults.C.ConsequenceOfSecondAuxiliaryIndex
import P.Siegel.M.ModularFormThetaPowerComparison
import P.Siegel.A.AlgebraicThetaValuesAndFinalAssembly
import P.Siegel.T.TangentKernelTranscendenceBound
import P.Siegel.H.HolomorphicTranscendenceDegreeRules
import P.AdditionalResults.U.UniformGaussianThetaBound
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
import P.Siegel.P.PolynomialLatticeIndexBound
import P.Siegel.L.LocalSectionExtension
import P.AdditionalResults.I.IntegralScalingAtHeightBound
import P.MixedShimura.U.UltrafilterTransferOfJacobianBounds
import P.MixedShimura.L.LogJacobianBoundFromPointEstimates
import P.MixedShimura.N.NormalizedProjectiveHeightProperties
import P.MixedShimura.P.PolynomialBoundsAndArithmeticDescent
import P.MixedShimura.F.FrameEstimatesAndTorsionCompatibility
import P.PureShimura.C.CuspFactorCountingAssembly
import P.PureShimura.L.LocalChartsAndFormSpaces
import P.PureShimura.P.PointCountConsequences
import P.PureShimura.A.AdmissibleDiscsAndLatticeDescent
import P.PureShimura.D.DischargedHypothesesAssembly
import P.PureShimura.C.ChartAndCompatibilityAssembly
import P.PureShimura.P.PadicGaloisComparison
import P.PureShimura.U.UnipotentApproximationAssembly
import P.PureShimura.M.MasterInputConjunction
import P.PureShimura.I.IntegralIsometryRigidityAssembly
import P.PureShimura.T.ThetaChartImmersionAndAlgebraicity
import P.PureShimura.M.MonodromyStableSubspaces
import P.PureShimura.S.SubspaceMatchingFromInverseMatching
import P.PureShimura.M.MainMatchingTheoremAssembly
import P.PureShimura.M.MatchingStatementAssembly
import P.PureShimura.P.ProductModularFormSlices
import P.PureShimura.T.ThetaBasesToPermutationExpansion
import P.PureShimura.T.ThetaBaseExistenceForSiegelSpace
import P.PureShimura.C.CongruenceInvarianceFromAuxiliaryInputs
import P.PureShimura.C.ChevalleyStatementsAssembly
import P.PureShimura.B.BadPrimeModulusAssembly
import P.PureShimura.C.ChainSchwarzSubalgebraAssembly
import P.PureShimura.U.UnipotenceAndSpanAssembly
import P.PureShimura.I.IntegralSizeMonotonicity
import P.PureShimura.P.PeriodicMapUnipotence
import P.PureShimura.C.CellCommutationProof
import P.PureShimura.A.AlgebraicMatrixFunctionsAndLevels
import P.PureShimura.S.SourceBoundsAssembly
import P.PureShimura.C.CuspAsymptoticsAndValuations
import P.PureShimura.P.PeriodRepresentationConstruction
import P.PureShimura.G.GeneratedFieldValuationTransfer
import P.PureShimura.G.GaloisOrbitSpecializationPoints
import P.PureShimura.F.FactorialPowerBound
import P.PureShimura.H.HeightInputAssembly
import P.PureShimura.V.ValuationOrderBranchWitness
import P.PureShimura.E.EffectiveArithmeticNullstellensatz
import P.PureShimura.H.HomogeneousZeroEstimateProof
import P.PureShimura.B.BlockDiagonalizationAndFieldDescent
import P.PureShimura.C.CongruenceCosetRepresentatives
import P.PureShimura.T.TwistedWronskianCosetRigidity
import P.PureShimura.V.ValuationConjugationAndDescentAssembly
import P.PureShimura.W.WeightedPolynomialJetBoundsAndDescent
import P.PureShimura.W.WeightedHomogeneousOrbitPolynomial
import P.PureShimura.S.SpecialPointStabilizerConstruction
import P.PureShimura.S.SpecialPointDifferentialJetBounds
import P.PureShimura.T.ThetaGaloisTransform
import P.PureShimura.G.GeneratedFieldDegree
import P.PureShimura.O.OtherPrimeFamily
import P.PureShimura.S.SchemeClassFromZeroBound
import P.PureShimura.I.InertiaPrimeFamily
import P.PureShimura.T.TopLevelBranchAssembly
import P.SpecialSubvarieties.I.IntegralityAndGradedGrowthTransfers
import P.SpecialSubvarieties.F.FinitenessBranchTopConsequence
import P.SpecialSubvarieties.Z.ZilberPinkArithmeticInputProjections
import P.SpecialSubvarieties.S.SchemeExistenceAndZilberPinkConclusion
import P.PureShimura.F.FinalAssemblyOfPositiveTraceBounds
import P.PureShimura.G.GaloisTransportOfWittFamilies
import P.PureShimura.E.EigenvectorsOfPolynomialsInMatrix
import P.PureShimura.L.LocalTorusElementsWithBoundedDenominators
import P.PureShimura.I.InvariantConesUnderAdjointAction
import P.PureShimura.T.TranscendentalRatioDiscVariationAssembly
import P.PureShimura.S.SubalgebraGradientModelBounds
import P.PureShimura.C.CongruentToOneLiesInGroup
import P.PureShimura.B.BaseInputsAssembly
import P.PureShimura.S.StepDiscProximityAssembly
import P.PureShimura.G.GaloisInvariantMatrixUnitsAndDelta
import P.PureShimura.G.GaloisConjugatesOfEigenvalues
import P.PureShimura.S.SimultaneousTorusConjugationOfSemisimples
import P.PureShimura.T.TopLevelAssemblyOfMainInputs
import P.PureShimura.M.ModularFormsAndGaloisConjugateCurves
import P.PureShimura.P.PowerSeriesLiftsOfFrames
import P.PureShimura.U.UnipotentRankBoundsForLieMatrices
import P.PureShimura.K.KummerTowerOverUnramifiedField
import P.PureShimura.I.IsometricGaloisExtension
import P.PureShimura.U.UnramifiedClosureLocalData
import P.PureShimura.P.PAdicTorusApproximationByIsogenies
import P.PureShimura.A.AssemblyOfIsogenyChartAction
import P.PureShimura.A.AlgebraicApproximationOfTorusEntries
import P.PureShimura.C.ChartMapsAndEtaleDerivations
import P.PureShimura.W.WeightSpacesExponentialsAndTorusDescent
import P.PureShimura.N.NormalizerWeightPermutationIntegrality
import P.PureShimura.L.LogarithmicSizeBoundAssembly
import P.PureShimura.F.FrobeniusFixedConjugateData
import P.PureShimura.H.HeightBoundFromImportedInputs
import P.PureShimura.E.EvaluationsSeparatingLevelSubrings
import P.PureShimura.B.BoundedProjectionModuloSubspace
import P.PureShimura.S.StripDataFromPowerSeriesLifts
import P.PureShimura.A.AlgebraicElementsOfLevelRing
import P.PureShimura.A.ApproximationThroughFrobenius
import P.PureShimura.A.AmbientSpanBaseChange
import P.PureShimura.P.PadicEvaluationPropertiesProof
import P.PureShimura.W.WeightSpaceStableSubspaces
import P.PureShimura.A.AdaptedFramesAndExponentBounds
import P.PureShimura.W.WeightMinusOneEntriesAndHeights
import P.PureShimura.J.JetConditionsAsLinearSystems
import P.PureShimura.P.PPowerEigenvaluesAndMonomialConjugators
import P.PureShimura.M.ModularAlgebraicityAndGaloisLifts
import P.PureShimura.U.UnipotentExponentialAdicLifting
import P.PureShimura.P.ProofsOfAuxiliaryAnalyticStatements
import P.PureShimura.G.GaloisActionOnTranslateLoci
import P.PureShimura.S.SupremumValuationsOfRelatedTuples
import P.PureShimura.R.RootWordProductsAndBoundedSolutions
import P.PureShimura.P.PadicCurveLiftsAndTaylorExpansions
import P.PureShimura.P.PrimeToPSemisimpleAutomorphisms
import P.PureShimura.C.CongruenceLevelThreeTorsionRigidity
import P.PureShimura.F.FrobeniusWeightCompatibilityAssembly
import P.PureShimura.S.SpecialPointGaloisFieldAssembly
import P.PureShimura.C.CyclicUnitSubgroupsAndRootExtraction
import P.PureShimura.V.ValuationPowersOfRootsFiniteness
import P.PureShimura.A.AdjoinDegreeBoundRootExtraction
import P.PureShimura.M.MaximalTorusEigenweightsAndHeights
import P.PureShimura.P.PadicCongruenceAndEigenweightAssembly
import P.PureShimura.P.PolynomialPowerTorsionReduction
import P.PureShimura.E.EigenbasisTorsionReductionRigidity
import P.PureShimura.T.TopLevelAssembly
import P.PureShimura.T.ThetaFrameworkAssembly
import P.PureShimura.S.StructureConstantFrameEquations
import P.PureShimura.N.NonAbelianWeightKillingAssembly
import P.PureShimura.B.BoundedEquivalenceIndependentSpecialization
import P.PureShimura.F.FinitenessBranchAssemblyPart2
import P.PureShimura.C.CountingThroughAnalyticArcs
import P.PureShimura.S.SplitGadgetEigenvalueNodes
import P.PureShimura.S.SiegelBoundsAndThetaContinuation
import P.PureShimura.R.RationalSubspaceInvarianceUnderSlices
import P.PureShimura.M.ModelDescentAndMainBoundAssembly
import P.PureShimura.R.RealRootedInterpolationApproximation
import P.PureShimura.M.MainReductionAssembly
import P.PureShimura.C.CoordinateFieldGrowthViaAlgebraicRelations
import P.PureShimura.I.ImportedInputsAssembly
import P.PureShimura.V.VanishingOrderModulesNearOrigin
import P.PureShimura.G.GlobalFormFamilyConstruction
import P.PureShimura.P.PoincareSeriesConvergencePart2
import P.PureShimura.C.CongruenceInvarianceAndUniversalExponent
import P.PureShimura.S.SpanningFormsAndFinalAssembly
import P.PureShimura.N.NormalizedFormsAndDimensionCounting
import P.PureShimura.A.AdaptedProfileSchemeRestatement
import P.PureShimura.T.TaggedRowsPullbackAssembly
import P.PureShimura.A.AutomorphyFactorTransfer
import P.PureShimura.E.EmbeddingTransferOfIntegralStructures
import P.PureShimura.H.HeightTransportExponentBounds
import P.PureShimura.K.KillingFormIntegralityCongruence
import P.PureShimura.W.WeightedHomogeneousFormAssembly
import P.PureShimura.A.ApproximateSubspaceRankBound
import P.PureShimura.M.ModularFormWeightedNormAlgebra
import P.PureShimura.R.ReducedBasesAndDisplacementBounds
import P.PureShimura.H.HadamardDivisionWithBoundaryGrowth
import P.PureShimura.P.ProductOfLinearFormsLowerBound
import P.PureShimura.H.HolomorphicDivisionOfBoundedQuotients
import P.PureShimura.C.ComplexStructureAlgebraicBound
import P.PureShimura.B.BoundedSymplecticBasisOfProjector
import P.PureShimura.W.WronskianHeightParameterBounds
import P.SpecialSubvarieties.F.FinitenessBranchReduction
import P.PureShimura.G.GroundAlgebraRationalFibers
import P.PureShimura.I.IntegerLiftFromReduction
import P.PureShimura.U.UniformBoundFromParameterComposition
import P.PureShimura.C.ComplexStructureAssembly
import P.PureShimura.P.PowerScaledIntegralMatrices
import P.PureShimura.B.BoundedCommonMultipleAssembly
import P.PureShimura.I.IsogenyPeriodMatrixRelations
import P.PureShimura.C.CoveringMapCriterionFromSections
import P.PureShimura.P.PrimeZeroLocusDensityOverComplex
import P.PureShimura.C.ComplexFormalSmoothnessAndDerivations
import P.PureShimura.P.PeriodChartConstruction
import P.PureShimura.L.LogDerivativeValencyBound
import P.PureShimura.H.HolomorphicRatioAndLocalExpansion
import P.PureShimura.W.WronskianRatioProportionality
import P.PureShimura.R.RemezInequalityForPolynomials
import P.PureShimura.G.GaloisEquivarianceOfModels
import P.PureShimura.I.IntegralityOverConeRings
import P.PureShimura.D.DenseTransverseLinearProjections
import P.PureShimura.Z.ZeroSetTubeVolumeBound
import P.PureShimura.A.AnalyticChartTowerForPolynomials
import P.PureShimura.K.KroneckerThetaProducts
import P.PureShimura.E.EndomorphismCentralizerBounds
import P.PureShimura.G.GrowthClassesForPeriodForms
import P.PureShimura.P.ProjectiveHeightBoundsForModularForms
import P.PureShimura.A.AssemblyOfThetaAlgebraicityResult
import P.PureShimura.E.EquivariantConjugatorsAndPeriodAssembly
import P.PureShimura.P.PolynomialMatrixSquareRoots
import P.PureShimura.T.TraceDualDenominatorBounds
import P.PureShimura.T.ThetaSizeAndDependencyAssembly

set_option autoImplicit false
namespace FinitenessBranchBridge

structure Hypotheses : Prop where
  primeCount : AnalyticNumberTheoryInputs.UniformDedekindZetaZeroFreeRegion
  frobPrime : AnalyticNumberTheoryInputs.BoundedFrobeniusPrime

theorem base_frame_input (_o : Hypotheses) : Siegel2.F.domainAutomorphismProperties :=
  Siegel2.F.complex_extensions_and_independence
theorem height_bridge_frame_statement (_o : Hypotheses) : Siegel2.F.GaloisTransitivity :=
  PureShimura2.FrobeniusChartsAndTransfer.coordDiff.alpha_vanishes_on_grade_two
theorem theta_height_parallelogram_bounds4 (_o : Hypotheses) : Siegel2.F.hNPos4 :=
  Siegel2.F.noetherian_dimension_theory
theorem primary_structure_input (_o : Hypotheses) : Siegel2.F.LevelThreeSpecialSetSpec :=
  Siegel2.F.generic_extension_of_finite_type
theorem primary_structure_derived (o : Hypotheses) : Siegel2.F.AdjointPairs :=
  Siegel2.F.prime_ideal_trdeg_properties (primary_structure_input o)
theorem auxiliary_estimate_input (_o : Hypotheses) : Siegel2.F.OperatorAnticommutators :=
  Siegel2.F.irreducible_prime_ideal_correspondence
theorem combined_primary_estimate (o : Hypotheses) : Siegel2.F.ModelDimensionFormula :=
  Siegel2.F.dimension_equals_transcendence_degree (primary_structure_derived o) (auxiliary_estimate_input o)
theorem frame_product_expansion_norm_bounds (_o : Hypotheses) : Siegel2.F.ProductExpansionNormBounds :=
  Siegel2.F.field_of_definition_properties
theorem exponential_decay_from_grid_zeros (_o : Hypotheses) : Siegel2.F.hMulBound6 :=
  Siegel2.F.defining_ideal_field_descent
theorem generic_point_over_countable (o : Hypotheses) : Siegel2.F.GenericPointOverCountable :=
  Siegel2.F.generic_point_of_domain_automorphisms (base_frame_input o)
theorem binary_polynomial_input (o : Hypotheses) : Siegel2.F.BinaryPolynomial2 :=
  Siegel2.F.generic_point_existence (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (exponential_decay_from_grid_zeros o) (generic_point_over_countable o)
theorem paired_flag_transfer (_o : Hypotheses) : Siegel2.F.HasPairedFlagTransfer :=
  Siegel2.F.correspondence_transfer
theorem dyadic_theta_dependence4 (o : Hypotheses) : Siegel2.F.hErrorNonneg2 :=
  Siegel2.F.special_conjugation_invariance (theta_height_parallelogram_bounds4 o) (paired_flag_transfer o) (combined_primary_estimate o) (frame_product_expansion_norm_bounds o) (binary_polynomial_input o)
theorem frame_primary (o : Hypotheses) : Siegel2.F.BoundedDegreeSpecialization :=
  Siegel2.F.specialize_to_bounded_degree (primary_structure_input o)
theorem dyadic_dependence_extension2 (o : Hypotheses) : Siegel2.F.hProductNonneg2 :=
  Siegel2.F.special_extends_to_finite_fields (frame_primary o) (auxiliary_estimate_input o) (frame_product_expansion_norm_bounds o) (exponential_decay_from_grid_zeros o) (binary_polynomial_input o) (dyadic_theta_dependence4 o)
theorem frame_base_consequence (o : Hypotheses) : Siegel2.F.hFirstProduct2 :=
  Siegel2.F.special_algebraic_points_finite (height_bridge_frame_statement o) (dyadic_theta_dependence4 o)
theorem unramified_discriminant2 (o : Hypotheses) : Siegel2.F.hRate2 :=
  Siegel2.F.countable_algClosed_specialization (theta_height_parallelogram_bounds4 o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (binary_polynomial_input o) (dyadic_theta_dependence4 o)
theorem frame_primary_structure (o : Hypotheses) : Siegel2.F.OptimalFinitenessFromBounds :=
  Siegel2.F.main_finiteness_assembly (base_frame_input o) (height_bridge_frame_statement o) (theta_height_parallelogram_bounds4 o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (frame_product_expansion_norm_bounds o) (binary_polynomial_input o) (dyadic_theta_dependence4 o) (dyadic_dependence_extension2 o) (frame_base_consequence o) (unramified_discriminant2 o)
theorem aux_generator_point_bounds_aux (_o : Hypotheses) : PureShimura2.LinearGroup.SchemeSpecializationReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.transcendence_assembly
theorem canonical_heights_finiteness (_o : Hypotheses) : PureShimura2.F.CanonicalHeights2 :=
  PureShimura2.L.canonical_heights_holds3
theorem lie_comparison (_o : Hypotheses) : PureShimura2.Lie.Comparison2 :=
  PureShimura2.L.cayley_param_bijection
theorem lie_domain_fact (_o : Hypotheses) : PureShimura2.Lie.PeriodDomainCompatibility :=
  PureShimura2.L.lie_domain_chart_structure
theorem polynomial_perturbation_bounds (_o : Hypotheses) : PureShimura2.F.SpecialLieStructure :=
  PureShimura2.GeometricPointStabilizers.bigN.overflow_le_bucket_capacity
theorem finiteness_lie_consequence (o : Hypotheses) : PureShimura2.F.BlockLieProducts :=
  PureShimura2.L.block_lie_products_hold (lie_comparison o) (lie_domain_fact o) (polynomial_perturbation_bounds o)
theorem lie_domain_transport_by_isomorphism (_o : Hypotheses) : PureShimura2.F.LieDomainTransportByIsomorphism :=
  PureShimura2.L.lie_domain_transport_by_isomorphism2
theorem special_point_countability_and_density (_o : Hypotheses) : PureShimura2.F.SpecialPointCountabilityAndDensity :=
  PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity.frameworkInput
theorem prelim_reduction_input (_o : Hypotheses) : Siegel2.TraceBoundedConjugatesInSet :=
  Siegel2.integer_entries_bounded_by_trace
theorem quadratic_projection_bound (o : Hypotheses) : PureShimura2.QuadraticProjectionBound :=
  PureShimura2.R.conjugated_structure_bound (prelim_reduction_input o)
theorem primeFiltration_find (o : Hypotheses) : PureShimura2.F.FiniteCompatibleSubspacesAtLevel :=
  PureShimura2.PrimeFiltrationFamily.find (quadratic_projection_bound o)
theorem n_side_input (_o : Hypotheses) : PureShimura2.N.BoundedFrobeniusPrime :=
  PureShimura2.L.bounded_frobenius_prime_holds
theorem energy_valuation_bounds (o : Hypotheses) : PureShimura2.F.SubvarietyBasicProperties :=
  PureShimura2.L.energy_valuation_bounds_hold (lie_comparison o) (lie_domain_fact o) (n_side_input o)
theorem base_extra (_o : Hypotheses) : Siegel2.AlgebraicLocusFromHolomorphicRegularity :=
  Siegel2.Relations2.algebraic_locus_of_holomorphic2
theorem base_aux (_o : Hypotheses) : Siegel2.HolomorphicImpliesContDiffOne :=
  Siegel2.holomorphic_contDiffOn_one
theorem scheme_setting_applied (o : Hypotheses) : Siegel2.AlgebraicLocusFromLocalCharts :=
  base_extra o (base_aux o)
theorem base_core (_o : Hypotheses) : Siegel2.DominatesNineAckIterates :=
  Siegel2.coordinates_algebraically_independent
theorem localExpansion_term (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.PeriodTopologyImplication :=
  PureShimura2.HasLocalProductExpansion.chartBound_scale
theorem localExpansion_fourth (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.FrameBoundImplication :=
  PureShimura2.HasLocalProductExpansion.height_condition_of_subgroup_vanishing
theorem bounded_coordinate_descent2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalStructureStatement :=
  localExpansion_fourth o (lie_comparison o) (lie_domain_fact o)
theorem local_expansion_chart_bound (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.PeriodCoordinateTopology :=
  localExpansion_term o (lie_comparison o) (lie_domain_fact o) (bounded_coordinate_descent2 o)
theorem base_term (_o : Hypotheses) : Siegel2.WeightedMaximum :=
  Siegel2.weighted_maximum_estimate
theorem finite_translates_meeting_reduced_set (o : Hypotheses) : PureShimura2.F.FiniteTranslatesMeetingReducedSet :=
  PureShimura2.PrimeFiltrationFamily.finiteTranslatesMeetingReducedSet_of_inputs (base_term o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (primeFiltration_find o)
theorem local_finiteness_and_translate_lifting (o : Hypotheses) : PureShimura2.F.LocalFinitenessAndTranslateLifting :=
  PureShimura2.PrimeFiltrationFamily.local_finiteness_of_translates2 (canonical_heights_finiteness o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (local_expansion_chart_bound o) (finite_translates_meeting_reduced_set o)
theorem localExpansion_third (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HolomorphicAxiomsImplication :=
  PureShimura2.HasLocalProductExpansion.holomorphic_axioms_of_frame
theorem local_expansion_product (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HolomorphicFunctionAxioms :=
  localExpansion_third o (bounded_coordinate_descent2 o) (local_expansion_chart_bound o)
theorem local_product_expansion_aux (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalChartsImplication :=
  PureShimura2.HasLocalProductExpansion.local_chart_from_base
theorem local_expansion_closure_lemma2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalWeakSpecialCharts :=
  local_product_expansion_aux o (lie_comparison o) (lie_domain_fact o) (polynomial_perturbation_bounds o) (bounded_coordinate_descent2 o) (local_expansion_chart_bound o)
theorem localExpansion_hecke_reduction (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ImpliesLocalLogApproximation :=
  PureShimura2.HasLocalProductExpansion.implies_local_log_approximation
theorem localExpansion_holds (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalLogApproximationAndSeparation :=
  localExpansion_hecke_reduction o (local_expansion_chart_bound o)
theorem entrywiseAnalytic_core (_o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.finitenessFromInputs :=
  PureShimura2.EntrywiseAnalyticAt.Y.finiteness_branch_holds2
theorem domain_automorphism_properties (_o : Hypotheses) : PureShimura2.N.domainAutomorphismProperties :=
  PureShimura2.L.domain_automorphism_properties3
theorem analytic_frame_coordinates (_o : Hypotheses) : PureShimura2.Lie.AnalyticFrameCoordinates :=
  PureShimura2.L.analytic_frame_coordinates_exist
theorem lie_base (_o : Hypotheses) : PureShimura2.Lie.GaloisEquivThetaRatios :=
  PureShimura2.L.galois_equiv_theta_ratios
theorem projective_theta_image_invariance2 (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.ProjectiveThetaImageInvariance :=
  PureShimura2.EntrywiseAnalyticAt.P.projective_theta_invariance_holds (n_side_input o) (domain_automorphism_properties o) (lie_comparison o) (lie_domain_fact o) (analytic_frame_coordinates o) (lie_base o)
theorem uniformization_quotient (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.AnalyticityAndNormalSums :=
  MixedShimura2.AnalyticUniformization.Q.analyticity_and_normal_sums
theorem chart_bound_scale (o : Hypotheses) : PureShimura2.FunctionalTranscendence.PeriodCoordinateTopology :=
  PureShimura2.FunctionalTranscendence.MatrixAnalyticity.chartBound_scale (lie_comparison o) (lie_domain_fact o) (uniformization_quotient o)
theorem degree_height_comparison (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.automorphicFormsClosure :=
  PureShimura2.EntrywiseAnalyticAt.P.automorphic_forms_closure_holds (projective_theta_image_invariance2 o) (chart_bound_scale o) (canonical_heights_finiteness o)
theorem has_permutation_expansion (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.HasPermutationExpansion :=
  PureShimura2.EntrywiseAnalyticAt.P.permutation_expansion_holds (projective_theta_image_invariance2 o) (n_side_input o) (domain_automorphism_properties o) (lie_comparison o) (chart_bound_scale o) (canonical_heights_finiteness o)
theorem entrywise_analytic_auxiliary (_o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.frameCoverFromInputs :=
  PureShimura2.EntrywiseAnalyticAt.Y.local_chart_assembly_holds
theorem preliminary_consequence_input (_o : Hypotheses) : Siegel2.AdaptedPolynomialBasis :=
  Siegel2.Relations2.adapted_polynomial_basis3
theorem prelim_auxiliary_hypothesis (_o : Hypotheses) : Siegel2.GramDeterminantBounds :=
  Siegel2.gram_bounds
theorem prelim_reduction_hypothesis (_o : Hypotheses) : Siegel2.ReducedBoundProperties :=
  Siegel2.dominance_closure_properties
theorem adapted_polynomial_basis2 (o : Hypotheses) : PureShimura2.AdaptedPolynomialBasis :=
  PureShimura2.R.cartan_embedding (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o) (prelim_reduction_hypothesis o) (prelim_reduction_input o)
theorem nSide_statement_holds (_o : Hypotheses) : PureShimura2.N.ChartAnalyticityImplication :=
  PureShimura2.N.HolomorphicSliceChart.relfinrank_bounds_of_orbit_card
theorem adapted_valuation_estimates4 (o : Hypotheses) : PureShimura2.N.AdaptedValuationEstimates :=
  nSide_statement_holds o (n_side_input o) (domain_automorphism_properties o)
theorem entrywise_analytic_n_side (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.localSliceParametrization :=
  PureShimura2.N.RationalSubspaceInvariance.rational_subspace_slice_result (n_side_input o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o) (polynomial_perturbation_bounds o)
theorem entrywise_analytic_scale (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.poincareSeriesConvergence :=
  PureShimura2.EntrywiseAnalyticAt.P.poincare_series_converges (projective_theta_image_invariance2 o) (chart_bound_scale o)
theorem side_factor_family (_o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.SideFactorFamily :=
  PureShimura2.SubdataAndModularForms.H.guardedPhi
theorem entrywiseAnalytic_nSide (_o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.ultrafilterCuspApproach :=
  PureShimura2.N.NilpotentOrbitDegeneration.degeneration_result
theorem entrywise_analytic_projective (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.cuspFactorCountingBound :=
  PureShimura2.EntrywiseAnalyticAt.G.cusp_factor_counting_bound_holds (lie_comparison o) (lie_domain_fact o) (domain_automorphism_properties o) (projective_theta_image_invariance2 o)
theorem entrywise_analytic_degree_bound (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.finiteCover :=
  PureShimura2.EntrywiseAnalyticAt.B.finite_cusp_cover_of_inputs (lie_comparison o) (n_side_input o) (domain_automorphism_properties o) (canonical_heights_finiteness o) (projective_theta_image_invariance2 o) (degree_height_comparison o) (entrywise_analytic_scale o) (side_factor_family o) (entrywiseAnalytic_nSide o) (entrywise_analytic_n_side o) (entrywise_analytic_projective o)
theorem entrywiseAnalytic_main (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.GradedAlgebraRealization :=
  entrywise_analytic_auxiliary o (adapted_polynomial_basis2 o) (n_side_input o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o) (entrywise_analytic_n_side o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (finite_translates_meeting_reduced_set o) (projective_theta_image_invariance2 o) (degree_height_comparison o) (entrywise_analytic_degree_bound o) (side_factor_family o)
theorem jacobian_transfer (_o : Hypotheses) : Siegel2.AnalyticRigidity :=
  Siegel2.jacobian_transfer2
theorem entrywiseAnalytic_finitelyGenerated (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.finiteDimensionalGradedPieces :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.graded_pieces_finite_of_jacobian (jacobian_transfer o)
theorem finiteness_degree_family (o : Hypotheses) : PureShimura2.F.IndependentFormCountBound :=
  entrywiseAnalytic_core o (polynomial_perturbation_bounds o) (degree_height_comparison o) (has_permutation_expansion o) (entrywiseAnalytic_main o) (entrywiseAnalytic_finitelyGenerated o)
theorem finiteness_of_prime_filtration (o : Hypotheses) : PureShimura2.F.ThetaQuotientDependence :=
  PureShimura2.PrimeFiltrationFamily.chart_dependence_of_dimension_bound (finiteness_degree_family o)
theorem theta_algebraicity_from_torsion (o : Hypotheses) : PureShimura2.ThetaAlgebraicityFromTorsion :=
  PureShimura2.PrimeFiltrationFamily.curve_valuation_ratio_cases (scheme_setting_applied o) (base_core o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (local_finiteness_and_translate_lifting o) (local_expansion_chart_bound o) (local_expansion_product o) (local_expansion_closure_lemma2 o) (localExpansion_holds o) (finiteness_of_prime_filtration o)
theorem level_three_special_set_description (o : Hypotheses) : PureShimura2.F.LevelThreeSpecialSetDescription :=
  PureShimura2.PrimeFiltrationFamily.special_set_spec_of_lie_geometry (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (theta_algebraicity_from_torsion o)
theorem auxGenerator_pointBounds (_o : Hypotheses) : PureShimura2.LinearGroup.GaloisTransportReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.main_descent_assembly
theorem finiteness_input_fact2 (o : Hypotheses) : PureShimura2.F.MinimalLieDomainProperties :=
  PureShimura2.L.minimalLieDomain_of_inputs (lie_comparison o) (lie_domain_fact o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o)
theorem algebraic_integer_galois2 (o : Hypotheses) : PureShimura2.F.hTwoLeC :=
  PureShimura2.TranscendenceData.level_three_stabilizer_fixes_lie_center_of_inputs (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o)
theorem aux_generator_base_input (_o : Hypotheses) : PureShimura2.LinearGroup.FrobeniusNorm :=
  PureShimura2.LinearGroup.inverse_matching_holds
theorem aux_generator_field (_o : Hypotheses) : PureShimura2.LinearGroup.K :=
  PureShimura2.LinearGroup.k
theorem localExpansion_aux (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ClosedCriterionImplication :=
  PureShimura2.HasLocalProductExpansion.hPrimeCase
theorem local_product_expansion_base (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ClosedSetReduction :=
  PureShimura2.HasLocalProductExpansion.closed_iff_and_separation
theorem localExpansion_fifth (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.GrowthBoundImplication :=
  PureShimura2.HasLocalProductExpansion.discriminant_estimates_le_bound
theorem numerical_bounds2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.NumericalBounds :=
  localExpansion_fifth o (canonical_heights_finiteness o) (projective_theta_image_invariance2 o) (bounded_coordinate_descent2 o)
theorem automorphic_closed_set_criterion2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AutomorphicClosedSetCriterion :=
  local_product_expansion_base o (canonical_heights_finiteness o) (local_expansion_chart_bound o) (local_expansion_product o) (numerical_bounds2 o)
theorem local_expansion_closure (o : Hypotheses) : PureShimura2.CharacterizationStatement :=
  localExpansion_aux o (canonical_heights_finiteness o) (automorphic_closed_set_criterion2 o)
theorem aux_generator_point_morphisms (o : Hypotheses) : PureShimura2.LinearGroup.PointMorphisms :=
  PureShimura2.LinearGroup.UniformStatement.pre_finiteness_statement_holds (local_expansion_closure o) (aux_generator_base_input o)
theorem defining_matrix_height_bound3 (o : Hypotheses) : PureShimura2.FunctionalTranscendence.DefiningMatrixHeightBound :=
  PureShimura2.FunctionalTranscendence.BoundedDomainChart.nat_mod2 (lie_comparison o) (lie_domain_fact o) (analytic_frame_coordinates o) (uniformization_quotient o)
theorem bounded_wronskian_power_expansion2 (o : Hypotheses) : PureShimura2.FunctionalTranscendence.BoundedWronskianPowerExpansion :=
  PureShimura2.FunctionalTranscendence.WronskianJacobian.bounded_wronskian_power_expansion (lie_comparison o) (lie_domain_fact o) (defining_matrix_height_bound3 o)
theorem peaking_approximation_hypothesis (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.PeakingApproximationHypothesis :=
  PureShimura2.EntrywiseAnalyticAt.P.local_approx_holds (projective_theta_image_invariance2 o) (n_side_input o) (domain_automorphism_properties o) (lie_comparison o) (chart_bound_scale o) (canonical_heights_finiteness o)
theorem entrywise_analytic_embedding_criterion (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.boundedFormsVanishAtCusps :=
  PureShimura2.EntrywiseAnalyticAt.Y.orbit_statement_holds (domain_automorphism_properties o) (projective_theta_image_invariance2 o)
theorem finite_cusp_cover_entrywise (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.Y.FiniteCuspCover :=
  PureShimura2.EntrywiseAnalyticAt.Y.finite_cusp_cover_holds (adapted_polynomial_basis2 o) (domain_automorphism_properties o) (canonical_heights_finiteness o) (lie_domain_transport_by_isomorphism o) (finite_translates_meeting_reduced_set o) (projective_theta_image_invariance2 o) (degree_height_comparison o) (entrywise_analytic_degree_bound o)
theorem finitely_generated_from_family (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover :=
  PureShimura2.EntrywiseAnalyticAt.Y.finitely_generated_of_cusp_cover (finite_cusp_cover_entrywise o)
theorem entrywiseAnalytic_scheme (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.stabilizes :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.boundedMeasurable_holds (scheme_setting_applied o) (primary_structure_input o) (base_core o) (entrywiseAnalytic_finitelyGenerated o)
theorem entrywiseAnalytic_scheme_finitelyGenerated (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.homogeneousCoordinateModelExists :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.coordinate_model_of_stabilization (scheme_setting_applied o) (entrywiseAnalytic_finitelyGenerated o) (entrywiseAnalytic_scheme o)
theorem theta_base_with_divisible_weight (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.ThetaBaseWithDivisibleWeight :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.theta_base_of_structural_inputs (n_side_input o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (chart_bound_scale o) (defining_matrix_height_bound3 o) (bounded_wronskian_power_expansion2 o) (degree_height_comparison o) (peaking_approximation_hypothesis o) (side_factor_family o) (entrywise_analytic_embedding_criterion o) (entrywiseAnalytic_main o) (finitely_generated_from_family o) (entrywiseAnalytic_scheme_finitelyGenerated o)
theorem finitely_generated_base (o : Hypotheses) : PureShimura2.ThetaBaseExistence :=
  PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.base_proof (theta_base_with_divisible_weight o)
theorem auxGenerator_uniform_combined (o : Hypotheses) : PureShimura2.LinearGroup.CorrespondencePreservesClosedSets :=
  PureShimura2.LinearGroup.UniformStatement.trace_height_bound (paired_flag_transfer o) (local_expansion_closure o) (aux_generator_base_input o)
theorem localExpansion_prelim (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.TransferFromEqualityExpansion :=
  PureShimura2.HasLocalProductExpansion.stepIndex
theorem component_bounds_transfer (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ComponentBoundsTransfer :=
  localExpansion_prelim o (canonical_heights_finiteness o)
theorem auxGenerator_uniform_local (o : Hypotheses) : PureShimura2.LinearGroup.DiagonalAbsoluteValueEstimates :=
  PureShimura2.LinearGroup.UniformStatement.slotLabels (finitely_generated_base o) (local_expansion_closure o) (theta_algebraicity_from_torsion o) (lie_domain_transport_by_isomorphism o) (local_finiteness_and_translate_lifting o) (component_bounds_transfer o) (aux_generator_base_input o)
theorem levelBound_base (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.FinalBranchFromInputs :=
  PureShimura2.FunctionalTranscendence.final_branch_from_inputs
theorem optimalSubvarieties_uniformization (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.ThetaRatioClosureStatement :=
  MixedShimura2.AnalyticUniformization.theta_ratio_closure
theorem chart_auxiliary_fact (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.ZeroProductOnConnectedCover :=
  PureShimura2.FunctionalTranscendence.analytic_product_zero_dichotomy
theorem level_from_scheme (o : Hypotheses) : PureShimura2.FunctionalTranscendence.ConnectedPrimeLocusLift :=
  PureShimura2.FunctionalTranscendence.connected_prime_locus_lift_holds (scheme_setting_applied o)
theorem level_input (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.CommutatorSpanFromKey :=
  PureShimura2.FunctionalTranscendence.commutator_span_proof
theorem analyticUniformization_holds (_o : Hypotheses) : Siegel2.AnalyticUniformization.hNeg :=
  Siegel2.AnalyticUniformization.place_extension
theorem uniformization_input2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.MatrixInvDetDerivative :=
  Siegel2.AnalyticUniformization.matrix_inv_det_deriv_holds
theorem level_extra (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.ChainReduction :=
  PureShimura2.FunctionalTranscendence.change_support_weight_bound
theorem uniformization_chart_compat (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointPairs :=
  PureShimura2.FunctionalTranscendence.adjoint_pairs2
theorem uniformization_extra (_o : Hypotheses) : Siegel2.AnalyticUniformization.IntegralLatticeBasisExists :=
  Siegel2.AnalyticUniformization.lattice_basis_proof
theorem chart_auxiliary_identity (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.SubharmonicConstancy2 :=
  PureShimura2.FunctionalTranscendence.bounded_slope_constancy
theorem chart_base_fact (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.mainStatement :=
  PureShimura2.FunctionalTranscendence.critical_constancy
theorem chart_main_statement (o : Hypotheses) : PureShimura2.FunctionalTranscendence.KeyVanishingStatement :=
  level_extra o (analyticUniformization_holds o) (uniformization_chart_compat o) (uniformization_extra o) (chart_auxiliary_identity o) (chart_base_fact o)
theorem level_uniformization_input (o : Hypotheses) : PureShimura2.FunctionalTranscendence.CommutatorSpanStatement :=
  level_input o (analyticUniformization_holds o) (uniformization_input2 o) (chart_main_statement o)
theorem level_uniformization_bridge (o : Hypotheses) : PureShimura2.FunctionalTranscendence.ChartVariationFromInputs :=
  PureShimura2.FunctionalTranscendence.AdmissibleDiscs.reduction_main2 (analyticUniformization_holds o)
theorem uniformization_optimal_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.SchwarzPickUpperHalfPlane :=
  Siegel2.AnalyticUniformization.schwarz_pick_upper_half_plane_proof
theorem polynomial_growth_of_analytic_discs (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.polynomialGrowthOfAnalyticDiscs :=
  PureShimura2.FunctionalTranscendence.BoundedDomainChart.exists_scalar_of_commute (lie_comparison o) (lie_domain_fact o) (uniformization_quotient o) (uniformization_optimal_input o)
theorem levelBound_holds (o : Hypotheses) : PureShimura2.FunctionalTranscendence.ChartVariationExists :=
  level_uniformization_bridge o (polynomial_growth_of_analytic_discs o)
theorem level_combined (o : Hypotheses) : PureShimura2.FunctionalTranscendence.CanonicalHeightBoundForInducedHom :=
  PureShimura2.FunctionalTranscendence.degree_le_of_bounded_shear (canonical_heights_finiteness o) (finiteness_input_fact2 o) (level_uniformization_input o) (levelBound_holds o)
theorem level_from_lie (o : Hypotheses) : PureShimura2.FunctionalTranscendence.UniformBoundsFromInputs :=
  PureShimura2.FunctionalTranscendence.span_le2 (lie_comparison o)
theorem uniformization_projective (_o : Hypotheses) : MixedShimura2.AnalyticUniformization.NonvanishingLocusConnected :=
  MixedShimura2.AnalyticUniformization.P.nonvanishing_locus_preconnected
theorem chart_uniform_bounds (o : Hypotheses) : PureShimura2.FunctionalTranscendence.UniformBounds2 :=
  level_from_lie o (uniformization_projective o) (optimalSubvarieties_uniformization o) (defining_matrix_height_bound3 o)
theorem prime_filtration_family_exists (o : Hypotheses) : PureShimura2.PrimeFiltrationFamily :=
  levelBound_base o (chart_bound_scale o) (defining_matrix_height_bound3 o) (optimalSubvarieties_uniformization o) (chart_auxiliary_fact o) (level_from_scheme o) (level_combined o) (chart_uniform_bounds o)
theorem primeFiltration_refined (o : Hypotheses) : PureShimura2.F.GeneralPositionDensity :=
  PureShimura2.PrimeFiltrationFamily.generalPosition_of_inputs (canonical_heights_finiteness o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (local_expansion_chart_bound o) (local_finiteness_and_translate_lifting o)
theorem auxGenerator_uniform_statement (o : Hypotheses) : PureShimura2.LinearGroup.ValuativeCertificate :=
  PureShimura2.LinearGroup.UniformStatement.widthFactor (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (algebraic_integer_galois2 o) (aux_generator_base_input o)
theorem aux_generator_growth_statement (o : Hypotheses) : PureShimura2.LinearGroup.growthStatement :=
  PureShimura2.LinearGroup.UniformStatement.hPowerLower2 (finitely_generated_base o) (local_expansion_closure o) (prime_filtration_family_exists o) (theta_algebraicity_from_torsion o) (finiteness_input_fact2 o) (primeFiltration_refined o) (local_expansion_product o) (aux_generator_base_input o) (auxGenerator_uniform_combined o) (auxGenerator_uniform_local o) (auxGenerator_uniform_statement o)
theorem minimal_lie_domain_galois_transport (o : Hypotheses) : PureShimura2.LinearGroup.MinimalLieDomainGaloisTransport :=
  PureShimura2.LinearGroup.UniformStatement.height_bound_of_offdiag (finitely_generated_base o) (theta_algebraicity_from_torsion o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o) (local_finiteness_and_translate_lifting o) (algebraic_integer_galois2 o) (aux_generator_field o) (aux_generator_base_input o) (auxGenerator_uniform_combined o) (auxGenerator_uniform_local o) (aux_generator_growth_statement o)
theorem auxGenerator_uniform_holds (_o : Hypotheses) : PureShimura2.LinearGroup.InertiaFinitenessReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.galois_reduction_assembly
theorem aux_generator_estimate (_o : Hypotheses) : PureShimura2.LinearGroup.Transfer4 :=
  PureShimura2.LinearGroup.hIgnore
theorem bounded_symplectic_diagonalization3 (_o : Hypotheses) : PureShimura2.LinearGroup.BoundedSymplecticDiagonalization :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.exists_iterated_contraction
theorem auxGenerator_auxiliary (_o : Hypotheses) : PureShimura2.LinearGroup.ProductDatumExists :=
  PureShimura2.LinearGroup.isChartPlace.posDef_succ_smul_sub_of_form_le
theorem aux_generator_chart_place_canonical (o : Hypotheses) : PureShimura2.LinearGroup.productCompat :=
  PureShimura2.LinearGroup.isChartPlace.integerLogHeight (n_side_input o) (canonical_heights_finiteness o)
theorem auxGenerator_submodule_system (o : Hypotheses) : PureShimura2.LinearGroup.BoundedEntries :=
  PureShimura2.LinearGroup.SubmoduleModel.pm (aux_generator_chart_place_canonical o)
theorem aux_generator_chart_place (o : Hypotheses) : PureShimura2.LinearGroup.ProductClosedSetsViaThetaProducts :=
  PureShimura2.LinearGroup.isChartPlace.product_theta_base_assembly (n_side_input o) (projective_theta_image_invariance2 o) (canonical_heights_finiteness o) (finitely_generated_base o) (local_expansion_closure o)
theorem size_bound (o : Hypotheses) : PureShimura2.LinearGroup.hasSizeBound :=
  PureShimura2.LinearGroup.SubmoduleModel.componentInterval (auxGenerator_auxiliary o) (auxGenerator_submodule_system o) (aux_generator_chart_place o) (aux_generator_base_input o)
theorem auxGenerator_direct (_o : Hypotheses) : PureShimura2.LinearGroup.MatrixTransportAxioms :=
  PureShimura2.LinearGroup.pair_matching_compatibility
theorem auxGenerator_bound_variant (_o : Hypotheses) : PureShimura2.LinearGroup.LinearLeafMapIntoTarget :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.reduction_holds
theorem paired_coordinates_cut_out_by_torsion (_o : Hypotheses) : PureShimura2.LinearGroup.ProductCompatibility3 :=
  PureShimura2.LinearGroup.isChartPlace.productCompatibility_holds
theorem auxGenerator_subspace_system (o : Hypotheses) : PureShimura2.LinearGroup.PairedLeafTransport :=
  PureShimura2.LinearGroup.SubmoduleModel.evalGraphClosure (aux_generator_base_input o) (minimal_lie_domain_galois_transport o) (auxGenerator_bound_variant o) (paired_coordinates_cut_out_by_torsion o)
theorem aux_generator_base (_o : Hypotheses) : PureShimura2.LinearGroup.IsogenyImageLevelCompatibility :=
  PureShimura2.LinearGroup.SubmoduleModel.mul_eq_smul_one_of_reverse
theorem number_field_height_props (o : Hypotheses) : PureShimura2.LinearGroup.ProjectiveHeightLaws :=
  PureShimura2.LinearGroup.SubmoduleModel.height_properties_of_number_field_eq (aux_generator_base_input o) (auxGenerator_direct o) (bounded_symplectic_diagonalization3 o) (auxGenerator_bound_variant o) (auxGenerator_subspace_system o) (aux_generator_base o)
theorem auxGenerator_basic_holds (_o : Hypotheses) : PureShimura2.LinearGroup.RootMultiplicativeSeparation :=
  PureShimura2.LinearGroup.RootMultiplicativeCharacters.ratIndicator
theorem special_point_fixing_automorphism (o : Hypotheses) : PureShimura2.LinearGroup.SpecialPointFixingAutomorphism :=
  PureShimura2.LinearGroup.SpecialPointFixing.shiftOverlap (auxGenerator_basic_holds o)
theorem aux_generator_statement (o : Hypotheses) : PureShimura2.LinearGroup.ChartVariationExists :=
  PureShimura2.LinearGroup.CoordinateAgreement.reduction_main2 (aux_generator_base_input o) (aux_generator_estimate o) (number_field_height_props o) (special_point_fixing_automorphism o)
theorem aux_generator_input_fact (o : Hypotheses) : PureShimura2.LinearGroup.WronskianNonvanishing :=
  PureShimura2.LinearGroup.Ab.finiteness_main (lie_comparison o) (lie_domain_fact o) (polynomial_perturbation_bounds o)
theorem aux_generator_reduction (o : Hypotheses) : PureShimura2.LinearGroup.WronskianGaloisEquivariance :=
  PureShimura2.LinearGroup.FunctionalRelations.disjoint_center (n_side_input o) (polynomial_perturbation_bounds o) (degree_height_comparison o) (finiteness_degree_family o) (defining_matrix_height_bound3 o) (bounded_wronskian_power_expansion2 o) (aux_generator_base_input o)
theorem aux_generator_special_linear (o : Hypotheses) : PureShimura2.LinearGroup.SL :=
  PureShimura2.LinearGroup.Ab.certificateBoxes (lie_comparison o) (lie_domain_fact o) (projective_theta_image_invariance2 o) (chart_bound_scale o) (defining_matrix_height_bound3 o) (aux_generator_base o)
theorem auxGenerator_abelian (o : Hypotheses) : PureShimura2.LinearGroup.GaloisEquivarianceOfCharpoly :=
  PureShimura2.LinearGroup.Ab.jacobian_det_ne_zero_of_relations (projective_theta_image_invariance2 o) (chart_bound_scale o) (canonical_heights_finiteness o) (aux_generator_base_input o) (aux_generator_input_fact o) (aux_generator_reduction o) (aux_generator_special_linear o)
theorem auxGenerator_setup_holds (o : Hypotheses) : PureShimura2.LinearGroup.GeneralFrobAndReductionSpec :=
  PureShimura2.LinearGroup.CoordinateAgreement.reduction_chain_assembly (aux_generator_base_input o) (aux_generator_estimate o) (size_bound o) (number_field_height_props o) (special_point_fixing_automorphism o) (auxGenerator_abelian o)
theorem inertia_finiteness2 (o : Hypotheses) : PureShimura2.F.InertiaFiniteness :=
  auxGenerator_uniform_holds o (aux_generator_base_input o) (aux_generator_field o) (aux_generator_estimate o) (bounded_symplectic_diagonalization3 o) (size_bound o) (aux_generator_statement o) (auxGenerator_setup_holds o)
theorem galois_transport_of_lie_domains (o : Hypotheses) : PureShimura2.GaloisTransportOfLieDomains :=
  auxGenerator_pointBounds o (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (finiteness_lie_consequence o) (special_point_countability_and_density o) (algebraic_integer_galois2 o) (aux_generator_base_input o) (aux_generator_field o) (aux_generator_point_morphisms o) (minimal_lie_domain_galois_transport o) (inertia_finiteness2 o)
theorem finiteness_branch_fact (o : Hypotheses) : PureShimura2.LevelThreeSpecialSetSpec :=
  aux_generator_point_bounds_aux o (height_bridge_frame_statement o) (frame_product_expansion_norm_bounds o) (canonical_heights_finiteness o) (finiteness_lie_consequence o) (lie_domain_transport_by_isomorphism o) (special_point_countability_and_density o) (primeFiltration_find o) (level_three_special_set_description o) (local_expansion_product o) (adapted_polynomial_basis2 o) (theta_algebraicity_from_torsion o) (galois_transport_of_lie_domains o)
theorem finiteness_branch_statement (o : Hypotheses) : PureShimura2.UniformGenusBound :=
  PureShimura2.EntrywiseAnalyticAt.B.uniform_genus_bound_of_auxiliaries (entrywiseAnalytic_nSide o)
theorem nSide_card_bound (_o : Hypotheses) : PureShimura2.N.DefinabilityImpliesCounting :=
  PureShimura2.N.HeightCounting.count2
theorem count_base (_o : Hypotheses) : Siegel2.Count2.GermCountingHypothesis :=
  Siegel2.Count2.exists_related_germ_pair
theorem n_side_slice2 (_o : Hypotheses) : PureShimura2.N.LocalChartFromStructure :=
  PureShimura2.N.NilpotentOrbitSlice.slice
theorem nSide_composite_holds (o : Hypotheses) : PureShimura2.N.LocalUnipotentChart :=
  n_side_slice2 o (n_side_input o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o)
theorem nSide_count_statement (_o : Hypotheses) : PureShimura2.N.spanCondition :=
  PureShimura2.N.ThetaExtension.rowSchedule
theorem n_side_auxiliary (_o : Hypotheses) : PureShimura2.N.ThetaAnalyticContinuation :=
  PureShimura2.N.ThetaExtension.projection_bounds
theorem finitenessBranch_count (o : Hypotheses) : PureShimura2.CountingImpliesAnalyticArc :=
  nSide_card_bound o (count_base o) (combined_primary_estimate o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o) (nSide_composite_holds o) (nSide_count_statement o) (n_side_auxiliary o)
theorem analytic_uniformization_lemma (_o : Hypotheses) : Siegel2.AnalyticUniformization.hNPos4 :=
  Siegel2.AnalyticUniformization.noetherian_dimension_theory
theorem holomorphic_transcendence_degree_rules (_o : Hypotheses) : Siegel2.HolomorphicTranscendenceDegreeRules :=
  Siegel2.AnalyticInputs2.holomorphic_trdeg_rules
theorem chart_of_uniformization (o : Hypotheses) : PureShimura2.FunctionalTranscendence.UniformizationFromInputs :=
  PureShimura2.FunctionalTranscendence.uniformization_from_inputs (analytic_uniformization_lemma o) (holomorphic_transcendence_degree_rules o)
theorem level_term (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.NormalizedEvaluationBound :=
  PureShimura2.FunctionalTranscendence.normalized_evaluation_bound
theorem level_principal (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.ImplicitDataFromFrame :=
  PureShimura2.FunctionalTranscendence.implicit_derivative_data_exists
theorem chart_auxiliary_base (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.SectionDataFromImplicit :=
  PureShimura2.FunctionalTranscendence.ray_agreement_data_exists
theorem uniformLevelBound_base (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.uniformLevelBound :=
  PureShimura2.FunctionalTranscendence.uniform_level_bound_holds
theorem chart_top_statement (o : Hypotheses) : PureShimura2.FunctionalTranscendence.uniformFromCore :=
  PureShimura2.FunctionalTranscendence.top (finiteness_input_fact2 o) (lie_comparison o) (lie_domain_fact o)
theorem chart_statement_of_scale (o : Hypotheses) : PureShimura2.FunctionalTranscendence.AdmissibilityAlongDisc :=
  PureShimura2.FunctionalTranscendence.AdmissibleDiscs.admissibility_along_disc (chart_bound_scale o)
theorem level_variant (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.FrameChartFromInputs :=
  PureShimura2.FunctionalTranscendence.frame_chart_exists
theorem uniformization_regularity (_o : Hypotheses) : Siegel2.AnalyticUniformization.hPos13 :=
  Siegel2.AnalyticUniformization.R.theta_translate_norm_bounds3
theorem entrywise_analytic_bridge (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.existsEquivariantMatrixForm :=
  PureShimura2.EntrywiseAnalyticAt.P.equivariant_matrix_form_of_hyps (projective_theta_image_invariance2 o) (n_side_input o) (domain_automorphism_properties o) (lie_comparison o) (chart_bound_scale o) (canonical_heights_finiteness o)
theorem uniformization_level_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.existsTranscendenceBasis :=
  Siegel2.AnalyticUniformization.transcendence_basis_exists
theorem uniformization_core (_o : Hypotheses) : Siegel2.AnalyticUniformization.existsSeparableSystem :=
  Siegel2.AnalyticUniformization.radical_polynomial_family_exists
theorem zariski_closure_fibre_lift (_o : Hypotheses) : Siegel2.AnalyticUniformization.pairedRowProduct :=
  Siegel2.AnalyticUniformization.zariski_closure_fibre_lift_proof
theorem uniformization_residue (_o : Hypotheses) : Siegel2.AnalyticUniformization.BinaryField :=
  Siegel2.AnalyticUniformization.R.binaryField_holds
theorem level_aux (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.IntegralScalingHeightBound :=
  PureShimura2.FunctionalTranscendence.integral_scaling_height
theorem level_from_uniformization (o : Hypotheses) : PureShimura2.FunctionalTranscendence.SliceSubvarietyAndDimension :=
  PureShimura2.FunctionalTranscendence.exists_poly_eval_ne_zero (uniformization_level_input o) (uniformization_core o) (zariski_closure_fibre_lift o) (uniformization_residue o) (level_aux o)
theorem level_main (o : Hypotheses) : PureShimura2.FunctionalTranscendence.FrameChartExistence :=
  level_variant o (analyticUniformization_holds o) (uniformization_input2 o) (uniformization_regularity o) (n_side_input o) (domain_automorphism_properties o) (entrywise_analytic_bridge o) (defining_matrix_height_bound3 o) (bounded_wronskian_power_expansion2 o) (level_from_uniformization o)
theorem analytic_uniformization (o : Hypotheses) : PureShimura2.AnalyticUniformization :=
  chart_of_uniformization o (chart_bound_scale o) (level_term o) (level_principal o) (chart_auxiliary_base o) (uniformLevelBound_base o) (level_combined o) (chart_top_statement o) (chart_statement_of_scale o) (chart_uniform_bounds o) (level_main o)
theorem base_statement (_o : Hypotheses) : Siegel2.existsUnitJacobianMinor :=
  Siegel2.AnalyticInputs2.polynomial_relations_of_derivations
theorem transcendence_bound_from_tangent_kernel2 (o : Hypotheses) : Siegel2.TranscendenceBoundFromTangentKernel :=
  Siegel2.AnalyticInputs2.tangent_kernel_trdeg_bound (base_statement o) (holomorphic_transcendence_degree_rules o)
theorem frame_nSide_holds (o : Hypotheses) : PureShimura2.F.HeightSizeComparisons :=
  PureShimura2.negStep.zilber_pink_main (transcendence_bound_from_tangent_kernel2 o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (n_side_input o) (domain_automorphism_properties o)
theorem frame_negStep_holds (o : Hypotheses) : PureShimura2.F.hMulLe17 :=
  PureShimura2.negStep.special_closure_of_analytic_curve (polynomial_perturbation_bounds o) (finiteness_lie_consequence o) (n_side_input o) (domain_automorphism_properties o) (theta_algebraicity_from_torsion o) (analytic_uniformization o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (theta_height_parallelogram_bounds4 o) (level_three_special_set_description o) (frame_nSide_holds o)
theorem finitenessBranch_main (o : Hypotheses) : PureShimura2.AdaptedValuationEstimates :=
  PureShimura2.negStep.main_of_inputs10 (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_lie_consequence o) (theta_algebraicity_from_torsion o) (adapted_polynomial_basis2 o) (finiteness_branch_statement o) (quadratic_projection_bound o) (finitenessBranch_count o) (level_three_special_set_description o) (frame_negStep_holds o)
theorem localExpansion_core (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.mixedShimuraReduction :=
  PureShimura2.HasLocalProductExpansion.intStep
theorem approximate_quadratic_form_principle2 (o : Hypotheses) : Siegel2.F.ApproximateQuadraticFormPrinciple :=
  Siegel2.F.special_defect_principle (theta_height_parallelogram_bounds4 o)
theorem height_bridge_theta_consequence (o : Hypotheses) : Siegel2.F.QuotientByGroupTransfer :=
  Siegel2.F.invariant_closed_structure_transfer (theta_height_parallelogram_bounds4 o)
theorem localExpansion_extra (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AnalyticClosedComparisonImplication :=
  PureShimura2.HasLocalProductExpansion.left_supplement_of_base
theorem local_analytic_frame_coordinates (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AnalyticFrameCoordinates :=
  localExpansion_extra o (canonical_heights_finiteness o) (bounded_coordinate_descent2 o) (local_expansion_product o)
theorem localExpansion_seed (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HomogeneousComparisonImplication :=
  PureShimura2.HasLocalProductExpansion.height_bound_of_coordinate_selection
theorem localExpansion_variant (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.BoundedRepresentativesImplication :=
  PureShimura2.HasLocalProductExpansion.localPairing
theorem localExpansion_base (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.TranscendenceBoundImplication :=
  PureShimura2.HasLocalProductExpansion.exists_lift_embedding
theorem local_expansion_valuation (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.WeakSpecialTranscendenceBound :=
  localExpansion_base o (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (polynomial_perturbation_bounds o) (theta_algebraicity_from_torsion o)
theorem local_product_expansion_int (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.IntegralityOverThetaRing :=
  PureShimura2.HasLocalProductExpansion.int
theorem local_height_bound_from_regularity2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AlgebraicRelationProperty :=
  local_product_expansion_int o (canonical_heights_finiteness o) (local_expansion_product o) (numerical_bounds2 o)
theorem localExpansion_second (_o : Hypotheses) : PureShimura2.HasLocalProductExpansion.IntegralExtensionPreservesRank :=
  PureShimura2.HasLocalProductExpansion.monic_relation_dim_transfer
theorem bounded_representatives (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.boundedRepresentatives :=
  localExpansion_variant o (scheme_setting_applied o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (local_finiteness_and_translate_lifting o) (component_bounds_transfer o) (local_expansion_chart_bound o) (local_expansion_product o) (numerical_bounds2 o) (local_expansion_closure_lemma2 o) (localExpansion_holds o) (local_expansion_valuation o) (local_height_bound_from_regularity2 o) (localExpansion_second o)
theorem localExpansion_main (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HomogeneousHeightComparison :=
  localExpansion_seed o (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (numerical_bounds2 o) (automorphic_closed_set_criterion2 o) (bounded_representatives o)
theorem finitenessBranch_lower (o : Hypotheses) : PureShimura2.ProjectiveTransfer :=
  (localExpansion_core o (theta_height_parallelogram_bounds4 o) (approximate_quadratic_form_principle2 o) (height_bridge_theta_consequence o) (combined_primary_estimate o) (binary_polynomial_input o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (lie_domain_transport_by_isomorphism o) (theta_algebraicity_from_torsion o) (local_expansion_closure o) (component_bounds_transfer o) (local_expansion_product o) (automorphic_closed_set_criterion2 o) (local_analytic_frame_coordinates o) (localExpansion_main o)).2
theorem point_bounds_from_uniform_fact (_o : Hypotheses) : PureShimura2.LinearGroup.uniformDescentFromAuxiliaryBounds :=
  PureShimura2.LinearGroup.CoordinateAgreement.uniform_descent_from_aux_bounds
theorem auxGenerator_auxiliary_bound (_o : Hypotheses) : PureShimura2.LinearGroup.DominatingRationalVectorExists :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.exists_point5
theorem height_size_comparison (_o : Hypotheses) : PureShimura2.LinearGroup.HeightSizeComparisons :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.zilber_pink_main
theorem integral_scaling_height_bound2 (_o : Hypotheses) : PureShimura2.LinearGroup.IntegralScalingHeightBound :=
  PureShimura2.LinearGroup.hCombined3
theorem aux_generator_bound (o : Hypotheses) : PureShimura2.LinearGroup.SelfCorrespondencePreservesLeafSpace :=
  PureShimura2.LinearGroup.CoordinateAgreement.self_correspondence_preserves_leaves (integral_scaling_height_bound2 o) (polynomial_perturbation_bounds o) (aux_generator_base_input o) (aux_generator_field o) (aux_generator_point_morphisms o) (minimal_lie_domain_galois_transport o)
theorem aux_generator_auxiliary (o : Hypotheses) : PureShimura2.LinearGroup.hMulLe17 :=
  PureShimura2.LinearGroup.CoordinateAgreement.special_closure_of_analytic_curve (algebraic_integer_galois2 o) (aux_generator_base_input o) (aux_generator_field o) (aux_generator_estimate o) (aux_generator_point_morphisms o) (minimal_lie_domain_galois_transport o) (size_bound o) (aux_generator_statement o) (aux_generator_bound o)
theorem aux_generator_comparison (_o : Hypotheses) : PureShimura2.LinearGroup.BlockStatementFamily :=
  PureShimura2.LinearGroup.HeightBoundedSubspaces.scaleChain
theorem prelim_scaling_input (_o : Hypotheses) : Siegel2.WeightedSlTwoNormEstimate :=
  Siegel2.inverse_weighted_coercivity
theorem auxGenerator_prelim_reduction (o : Hypotheses) : PureShimura2.LinearGroup.IntertwinerEntryBound :=
  PureShimura2.LinearGroup.EffectiveHeightBounds4.standardProductBasis (prelim_scaling_input o) (prelim_reduction_hypothesis o) (prelim_reduction_input o)
theorem aux_generator_quadratic_projection (o : Hypotheses) : PureShimura2.LinearGroup.hBetaLe5 :=
  PureShimura2.LinearGroup.EffectiveHeightBounds4.hEstimate13 (quadratic_projection_bound o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o) (bounded_symplectic_diagonalization3 o) (aux_generator_comparison o) (auxGenerator_prelim_reduction o)
theorem theta_paired_row_product (_o : Hypotheses) : ThetaMatrixArithmetic.pairedRowProduct :=
  MixedShimura2.PointedDifferentialAlgebra.paired_row_product_of_base_input
theorem valuation_matrix_bounds3 (o : Hypotheses) : PureShimura2.LinearGroup.ValuationMatrixBounds :=
  PureShimura2.LinearGroup.CoordinateAgreement.zilber_pink_of_orthogonal_to_both (theta_paired_row_product o)
theorem aux_generator_matrix_fact (o : Hypotheses) : PureShimura2.LinearGroup.StepDescentProperty :=
  PureShimura2.LinearGroup.CoordinateAgreement.all_statements_of_orthogonal_to_both (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o)
theorem auxGenerator_reduction (o : Hypotheses) : PureShimura2.LinearGroup.relationAxioms :=
  PureShimura2.LinearGroup.EffectiveHeightBounds4.both_finiteness_of_orthogonality (adapted_polynomial_basis2 o) (quadratic_projection_bound o) (canonical_heights_finiteness o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (aux_generator_comparison o) (aux_generator_matrix_fact o)
theorem effective_companion_assembly (o : Hypotheses) : ZilberPinkReduction.UniformDimensionDescentAllSchemes :=
  ZilberPinkReduction.uniform_dimension_descent_all_schemes (point_bounds_from_uniform_fact o) (adapted_polynomial_basis2 o) (quadratic_projection_bound o) (canonical_heights_finiteness o) (lie_domain_transport_by_isomorphism o) (aux_generator_base_input o) (auxGenerator_auxiliary_bound o) (height_size_comparison o) (aux_generator_auxiliary o) (aux_generator_quadratic_projection o) (valuation_matrix_bounds3 o) (aux_generator_matrix_fact o) (auxGenerator_reduction o)
theorem auxGenerator_pointBounds_holds (_o : Hypotheses) : PureShimura2.LinearGroup.LevelThreeDescriptionReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.framework_assembly
theorem branch_auxiliary_statement (_o : Hypotheses) : Siegel2.ThetaAndLieBounds.ValuationBoundStatement :=
  Siegel2.ThetaAndLieBounds.dyadic_theta_dependence2
theorem aux_flag_consequence (o : Hypotheses) : PureShimura2.TorsionBoundReduction :=
  auxGenerator_pointBounds_holds o (branch_auxiliary_statement o) (level_three_special_set_description o) (aux_generator_matrix_fact o)
theorem zilberPink_reduction_holds (o : Hypotheses) : ZilberPinkReduction.ZilberPinkOfUniformBounds :=
  ZilberPinkReduction.zilber_pink_reduction_of_hypotheses (frame_primary_structure o) (finiteness_branch_fact o) (finitenessBranch_main o) (finitenessBranch_lower o) (effective_companion_assembly o) (aux_flag_consequence o)
theorem finiteness_top_base_input (_o : Hypotheses) : PureShimura2.Top.reductionImpliesMain :=
  PureShimura2.Top.MainReduction4.reduction_implies_main
theorem finiteness_top_aux_input (_o : Hypotheses) : PureShimura2.Top.affineSubspaceLiftFromInputs :=
  PureShimura2.Top.U.affineLift_of_inputs
theorem finiteness_lie_derived_bound (o : Hypotheses) : PureShimura2.Lie.boundedFullFrameExists :=
  PureShimura2.LT.fix_advice (special_point_countability_and_density o) (base_frame_input o)
theorem finiteness_top_derived_bound (o : Hypotheses) : PureShimura2.Top.rationalEmbeddingExtension :=
  PureShimura2.LT.A.matrix_ext_of_dot_mul_vec (height_bridge_frame_statement o)
theorem finiteness_lie_residue_power_lifting (o : Hypotheses) : PureShimura2.Lie.ResiduePowerLifting :=
  PureShimura2.Top.residuePowerLifting (finiteness_top_derived_bound o)
theorem finiteness_lie_base_input (_o : Hypotheses) : PureShimura2.Lie.MinusculeAbelianDichotomy :=
  PureShimura2.Lie.minuscule_abelian_dichotomy
theorem finiteness_top_lifting_step (o : Hypotheses) : PureShimura2.Top.boundedQuotientFamily :=
  PureShimura2.Top.U.exists_scaled_trace_projection (lie_comparison o)
theorem finiteness_top_struct_input (_o : Hypotheses) : PureShimura2.Top.boundedAbelianFrameLift :=
  PureShimura2.LT.M.framework_result_of_typeA
theorem finiteness_top_domain_input (_o : Hypotheses) : PureShimura2.Top.boundedCommonFieldExtension :=
  PureShimura2.Top.RealRootApproximation.hundred_le_lam
theorem finiteness_top_orbit_input (_o : Hypotheses) : PureShimura2.Top.BlockDiagonalFactorization :=
  PureShimura2.Top.U.pairing5
theorem finiteness_lie_bounded_weight (_o : Hypotheses) : PureShimura2.Lie.boundedWeightRealization :=
  PureShimura2.LT.A.move
theorem finiteness_top_weight_consequence (o : Hypotheses) : PureShimura2.Top.DimensionUltraproduct :=
  PureShimura2.Top.U.up (lie_comparison o) (finiteness_top_derived_bound o) (finiteness_lie_bounded_weight o)
theorem finiteness_top_aux_consequence (o : Hypotheses) : PureShimura2.Top.boundedAffineSubspaceLift :=
  finiteness_top_aux_input o (lie_comparison o) (lie_domain_fact o) (finiteness_lie_derived_bound o) (finiteness_lie_residue_power_lifting o) (finiteness_lie_base_input o) (finiteness_top_lifting_step o) (finiteness_top_struct_input o) (finiteness_top_domain_input o) (finiteness_top_orbit_input o) (finiteness_top_weight_consequence o)
theorem finiteness_top_orbit_consequence (o : Hypotheses) : PureShimura2.Top.RelativeScaledBasisBound :=
  PureShimura2.Top.CoordinateFieldGrowth.eval2 (generic_point_over_countable o) (height_bridge_frame_statement o) (theta_paired_row_product o)
theorem finiteness_aux_gen_consequence (o : Hypotheses) : PureShimura2.LinearGroup.positiveRepresentationTraceBounds :=
  PureShimura2.LinearGroup.SubmoduleModel.leftLeaf (height_bridge_frame_statement o) (frame_product_expansion_norm_bounds o) (energy_valuation_bounds o) (finiteness_lie_consequence o) (special_point_countability_and_density o) (inertia_finiteness2 o) (local_expansion_product o) (finitely_generated_base o) (local_expansion_closure o) (theta_algebraicity_from_torsion o) (aux_generator_chart_place o) (paired_coordinates_cut_out_by_torsion o)
theorem finiteness_top_assembly_bound (o : Hypotheses) : PureShimura2.Top.HeightTransfer4 :=
  PureShimura2.Top.FieldGrowthTransfer.degree4 (finiteness_top_orbit_consequence o) (special_point_countability_and_density o) (auxGenerator_auxiliary o) (aux_generator_chart_place_canonical o) (paired_coordinates_cut_out_by_torsion o) (bounded_symplectic_diagonalization3 o) (finiteness_aux_gen_consequence o)
theorem finiteness_top_final_consequence (o : Hypotheses) : PureShimura2.Top.kernelBoundTransfer :=
  PureShimura2.Top.ProductDatumLevels.main_theorem6 (adapted_polynomial_basis2 o) (quadratic_projection_bound o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (lie_domain_transport_by_isomorphism o)
theorem coeff_norm_holds (_o : Hypotheses) : Siegel2.coefficientNorm2 :=
  Siegel2.complex_structure_properties
theorem local_uniformization2 (_o : Hypotheses) : Siegel2.LocalUniformization :=
  Siegel2.local_uniformization
theorem polynomial_perturbation_bounds2 (_o : Hypotheses) : Siegel2.SpecialLieStructure :=
  Siegel2.projection_structure_bounds
theorem energy_valuation_bounds2 (_o : Hypotheses) : Siegel2.SubvarietyBasicProperties :=
  Siegel2.locus_structure_properties
theorem minimal_lie_domain_properties2 (_o : Hypotheses) : Siegel2.MinimalLieDomainProperties :=
  Siegel2.minimal_lie_domain_properties
theorem block_lie_products (_o : Hypotheses) : Siegel2.BlockLieProducts :=
  Siegel2.block_lie_products_holds
theorem lie_domain_transport_by_iso (_o : Hypotheses) : Siegel2.LieDomainTransportByIsomorphism :=
  Siegel2.lie_domain_transport
theorem atypical_estimates (_o : Hypotheses) : Siegel2.hCoordBounds :=
  Siegel2.estimates3
theorem lattice_index_bound2 (o : Hypotheses) : Siegel2.LatticeIndexBound :=
  Siegel2.lattice_index_bound (coeff_norm_holds o) (atypical_estimates o) (polynomial_perturbation_bounds2 o)
theorem reduced_metric_complex_bounds (_o : Hypotheses) : Siegel2.placesFour :=
  Siegel2.reduced_metric_and_complex_structure_bounds
theorem atypical_branch (_o : Hypotheses) : Siegel2.ThetaBaseExistence :=
  Siegel2.Relations2.main_statement_holds2
theorem atypical_aux (_o : Hypotheses) : Siegel2.GaloisThetaTwist :=
  Siegel2.Relations2.galois_conjugate_theta
theorem atypical_reduction (o : Hypotheses) : Siegel2.NormalizedThetaGaloisExistence :=
  Siegel2.GaloisActionOnDomainPoints.normalized_galois_theta_existence (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_branch o) (atypical_aux o)
theorem galois_inverse_commutant (o : Hypotheses) : Siegel2.GaloisInverseAndCommutantTransport :=
  Siegel2.GaloisActionOnDomainPoints.galois_inverse_and_commutant (coeff_norm_holds o)
theorem dyadic_torsion_bound_reduction (_o : Hypotheses) : Siegel2.ThetaAndLieBounds.TorsionBoundReduction :=
  Siegel2.ThetaAndLieBounds.framework_assembly
theorem dyadic_theta_transfer (o : Hypotheses) : Siegel2.ThetaAndLieBounds.PeriodMatrixStructure :=
  Siegel2.ThetaAndLieBounds.T.hDoubleG (coeff_norm_holds o) (atypical_estimates o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (block_lie_products o)
theorem dyadic_dependence_base_input (_o : Hypotheses) : Siegel2.ThetaAndLieBounds.kernelLevelFromProductAndThetaBounds :=
  Siegel2.ThetaAndLieBounds.kernelLevel_proof
theorem D_one_le_D_holds (o : Hypotheses) : Siegel2.ThetaAndLieBounds.ThetaHolomorphicAtIdentity :=
  Siegel2.ThetaAndLieBounds.dist2 (coeff_norm_holds o)
theorem theta_standard_rational2 (o : Hypotheses) : Siegel2.ThetaAndLieBounds.ThetaStandardAndRational :=
  Siegel2.ThetaAndLieBounds.theta_standard_rational (coeff_norm_holds o) (atypical_branch o) (D_one_le_D_holds o)
theorem dyadic_matrix_aux_input (_o : Hypotheses) : Siegel2.ThetaAndLieBounds.ThetaSymplecticStatement :=
  Siegel2.ThetaAndLieBounds.two_pow_d_le_D
theorem theta_matrix_base_input (_o : Hypotheses) : ThetaMatrixArithmetic.ThetaScalingInvariance :=
  ThetaMatrixArithmetic.cast_finrank_pos
theorem theta_matrix_struct_input (_o : Hypotheses) : ThetaMatrixArithmetic.ThetaBoundsFromHalfPeriods :=
  ThetaMatrixArithmetic.D.last_stage_size_bound
theorem theta_matrix_optimal_input (_o : Hypotheses) : ThetaMatrixArithmetic.EffectiveLieBound :=
  MixedShimura2.MixedArithmeticBounds.padic_valuation_comparison
theorem atypical_height (o : Hypotheses) : Siegel2.GaloisCompositionAndLevelFourAction :=
  Siegel2.GaloisActionOnDomainPoints.galois_composition_and_level_four (coeff_norm_holds o) (prelim_auxiliary_hypothesis o)
theorem theta_matrix_translation_rules (_o : Hypotheses) : ThetaMatrixArithmetic.FirstAuxIndex :=
  ThetaMatrixArithmetic.translation_rules_hold
theorem theta_matrix_level_four_fixed (o : Hypotheses) : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed :=
  ThetaMatrixArithmetic.ComponentCoverFromAction (theta_matrix_translation_rules o)
theorem dyadic_level_four_consequence (o : Hypotheses) : Siegel2.ThetaAndLieBounds.hOneLe11 :=
  Siegel2.ThetaAndLieBounds.complex_rho_grade_one_blocks (atypical_branch o) (atypical_reduction o) (atypical_height o) (theta_standard_rational2 o) (theta_matrix_level_four_fixed o)
theorem isometry_congr_id_mod_four (_o : Hypotheses) : ThetaMatrixArithmetic.hFirstFamily :=
  ThetaMatrixArithmetic.hAtZero3
theorem hodge_decomposition (o : Hypotheses) : Siegel2.ThetaAndLieBounds.HodgeDecomposition :=
  Siegel2.ThetaAndLieBounds.complex_rho_grade_two_blocks (coeff_norm_holds o) (galois_inverse_commutant o) (isometry_congr_id_mod_four o)
theorem atypical_galois_transport_reduction (_o : Hypotheses) : Siegel2.GaloisTransportReduction :=
  Siegel2.CongruenceAndGaloisLifting.conj
theorem atypical_core (_o : Hypotheses) : Siegel2.ThetaLevelExistenceFromReduction :=
  Siegel2.level_structure_existence
theorem atypical_finite (_o : Hypotheses) : Siegel2.FirstAuxIndex :=
  Siegel2.translation_rules_hold
theorem atypical_assembly (o : Hypotheses) : Siegel2.FrobeniusGradingExists :=
  atypical_core o (atypical_branch o) (preliminary_consequence_input o) (atypical_finite o)
theorem siegel_action_wd (_o : Hypotheses) : Siegel2.AnalyticUniformization.hLambdaBounds :=
  Siegel2.AnalyticUniformization.siegel_action_properties
theorem uniformization_base (_o : Hypotheses) : Siegel2.AnalyticUniformization.ActionCocycleFromCalculus :=
  Siegel2.AnalyticUniformization.action_cocycle_from_calculus
theorem uniformization_step (o : Hypotheses) : Siegel2.AnalyticUniformization.ActionCocycleIdentities :=
  uniformization_base o (analyticUniformization_holds o)
theorem aux_index_holds (_o : Hypotheses) : Siegel2.SecondAuxIndex :=
  Siegel2.theta_level_group_properties
theorem atypical_extra (_o : Hypotheses) : Siegel2.ConeVanishingIdealPrimeDependence :=
  Siegel2.theta_cone_prime_and_dimension_bound
theorem atypical_other (_o : Hypotheses) : Siegel2.LocalLogApproximationAndSeparation :=
  Siegel2.local_log_approximation_separation
theorem uniformization_lift (_o : Hypotheses) : Siegel2.AnalyticUniformization.hOneLeJ :=
  Siegel2.AnalyticUniformization.complex_structure_of_siegel_point
theorem uniformization_core2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.SiegelAnalyticityFromInputs :=
  Siegel2.AnalyticUniformization.siegel_analyticity_proof
theorem uniformization_assembly (o : Hypotheses) : Siegel2.AnalyticUniformization.hJCube :=
  uniformization_core2 o (analyticUniformization_holds o) (uniformization_lift o) (siegel_action_wd o)
theorem uniformization_bound (_o : Hypotheses) : Siegel2.AnalyticUniformization.RealSpanRationalCriterion :=
  Siegel2.AnalyticUniformization.real_span_rational_criterion
theorem uniformization_finite (_o : Hypotheses) : Siegel2.AnalyticUniformization.MultiplicityBound :=
  Siegel2.AnalyticUniformization.rational_projection_preserves_invariance
theorem uniformization_extra2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.FinrankBoundFromInputs :=
  Siegel2.AnalyticUniformization.real_eval_linear_injective
theorem finrank_complex_image_bound (o : Hypotheses) : Siegel2.AnalyticUniformization.FinrankComplexImageBound :=
  uniformization_extra2 o (uniformization_lift o)
theorem exp_series_analyticity (_o : Hypotheses) : Siegel2.AnalyticUniformization.ExpSeriesAnalyticity :=
  Siegel2.AnalyticUniformization.exp_series_analyticity_proof
theorem theta_analytic_from_exp_series2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaAnalyticFromExpSeries :=
  Siegel2.AnalyticUniformization.theta_analytic_from_exp_series
theorem theta_growth_from_analytic2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaGrowthFromAnalytic :=
  Siegel2.AnalyticUniformization.theta_growth_from_analytic
theorem rational_vanishing_identity (_o : Hypotheses) : Siegel2.AnalyticUniformization.RationalVanishingIdentity :=
  Siegel2.AnalyticUniformization.analytic_eq_zero_of_vanish_on_rationals
theorem growth_subalgebra_from_action (_o : Hypotheses) : Siegel2.AnalyticUniformization.GrowthSubalgebraFromAction :=
  Siegel2.AnalyticUniformization.moderate_growth_subalgebra_exists
theorem size_bounds_from_inputs2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.SizeBoundsFromInputs :=
  Siegel2.AnalyticUniformization.size_bounds_from_inputs
theorem theta_char_periodicity (_o : Hypotheses) : Siegel2.AnalyticUniformization.periodicity :=
  Siegel2.AnalyticUniformization.coordinate_identity
theorem theta_transformation (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaTransformationFromInputs :=
  Siegel2.AnalyticUniformization.theta_transformation_proof
theorem gradient_nondegeneracy (_o : Hypotheses) : Siegel2.AnalyticUniformization.GradientNondegeneracyFromInputs :=
  Siegel2.AnalyticUniformization.gradient_nondegeneracy_from_inputs
theorem automorphic_matrix (_o : Hypotheses) : Siegel2.AnalyticUniformization.AutomorphicMatrixFromInputs :=
  Siegel2.AnalyticUniformization.automorphic_matrix_proof
theorem theta_modularity_from_aux2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaModularityFromAux :=
  Siegel2.AnalyticUniformization.theta_modularity_from_aux
theorem ratio_immersion (_o : Hypotheses) : Siegel2.AnalyticUniformization.RatioImmersionFromInputs :=
  Siegel2.AnalyticUniformization.ratio_immersion_proof
theorem uniformization_from_theta (_o : Hypotheses) : Siegel2.AnalyticUniformization.conjugationReduction :=
  Siegel2.AnalyticUniformization.uniformization_from_theta_proof
theorem period_lie_algebra (_o : Hypotheses) : Siegel2.AnalyticUniformization.PeriodLieAlgebraFromInputs :=
  Siegel2.AnalyticUniformization.period_lie_algebra_from_inputs
theorem theta_form_algebraicity (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaFormAlgebraicityFromInputs :=
  Siegel2.AnalyticUniformization.exists_nonzero_relation_of_inputs
theorem theta_form_construction (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaFormConstructionFromInputs :=
  Siegel2.AnalyticUniformization.theta_form_construction_proof
theorem admissible_algebra (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdmissibleAlgebraFromInputs :=
  Siegel2.AnalyticUniformization.arithmetic_bound_of_inputs
theorem action_derivative (_o : Hypotheses) : Siegel2.AnalyticUniformization.ActionDerivativeFromInputs :=
  Siegel2.AnalyticUniformization.action_derivative_from_inputs
theorem vector_frame (_o : Hypotheses) : Siegel2.AnalyticUniformization.VectorFrameFromInputs :=
  Siegel2.AnalyticUniformization.admissible_algebra_step_of_inputs
theorem canonical_form2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.CanonicalFormFromInputs :=
  Siegel2.AnalyticUniformization.admissible_function_result_of_inputs
theorem frame_chart (_o : Hypotheses) : Siegel2.AnalyticUniformization.FrameChartFromInputs :=
  Siegel2.AnalyticUniformization.frame_chart_proof
theorem theta_moderate_growth (o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaModerateGrowth :=
  ((Siegel2.AnalyticUniformization.frame_chart_and_uniformization_of_inputs (atypical_height o) (atypical_assembly o) (aux_index_holds o) (atypical_extra o) (atypical_other o) (analyticUniformization_holds o) (uniformization_lift o) (siegel_action_wd o) (uniformization_step o) (uniformization_assembly o) (uniformization_bound o) (uniformization_finite o) (finrank_complex_image_bound o) (uniformization_regularity o) (exp_series_analyticity o) (theta_analytic_from_exp_series2 o) (theta_growth_from_analytic2 o) (rational_vanishing_identity o) (growth_subalgebra_from_action o) (size_bounds_from_inputs2 o) (theta_char_periodicity o) (theta_transformation o) (gradient_nondegeneracy o) (automorphic_matrix o) (theta_modularity_from_aux2 o) (ratio_immersion o) (uniformization_from_theta o) (period_lie_algebra o) (theta_form_algebraicity o) (theta_form_construction o) (admissible_algebra o) (action_derivative o) (vector_frame o) (canonical_form2 o) (frame_chart o)).2).2
theorem exists_local_chart (o : Hypotheses) : Siegel2.AnalyticUniformization.ExistsLocalChart :=
  ((Siegel2.AnalyticUniformization.frame_chart_and_uniformization_of_inputs (atypical_height o) (atypical_assembly o) (aux_index_holds o) (atypical_extra o) (atypical_other o) (analyticUniformization_holds o) (uniformization_lift o) (siegel_action_wd o) (uniformization_step o) (uniformization_assembly o) (uniformization_bound o) (uniformization_finite o) (finrank_complex_image_bound o) (uniformization_regularity o) (exp_series_analyticity o) (theta_analytic_from_exp_series2 o) (theta_growth_from_analytic2 o) (rational_vanishing_identity o) (growth_subalgebra_from_action o) (size_bounds_from_inputs2 o) (theta_char_periodicity o) (theta_transformation o) (gradient_nondegeneracy o) (automorphic_matrix o) (theta_modularity_from_aux2 o) (ratio_immersion o) (uniformization_from_theta o) (period_lie_algebra o) (theta_form_algebraicity o) (theta_form_construction o) (admissible_algebra o) (action_derivative o) (vector_frame o) (canonical_form2 o) (frame_chart o)).2).1
theorem inverse_det_deriv (_o : Hypotheses) : Siegel2.AnalyticUniformization.InverseDetDerivFromCalculus :=
  Siegel2.AnalyticUniformization.inverse_det_deriv_from_calculus
theorem complex_structure_deriv_of_inputs (_o : Hypotheses) : Siegel2.AnalyticUniformization.ComplexStructureDerivFromInputs :=
  Siegel2.AnalyticUniformization.complex_structure_deriv_from_inputs
theorem adjoint_representation (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointRepresentationFromInputs :=
  Siegel2.AnalyticUniformization.adjoint_representation_exists
theorem block_diagonal_representation (_o : Hypotheses) : Siegel2.AnalyticUniformization.BlockDiagonalRepresentation :=
  Siegel2.AnalyticUniformization.block_diagonal_representation_exists
theorem projection_trace_nonneg (_o : Hypotheses) : Siegel2.AnalyticUniformization.ProjectionTraceNonneg :=
  Siegel2.AnalyticUniformization.projection_trace_nonneg_proof
theorem log_gram_det_laplacian_from_inputs (_o : Hypotheses) : Siegel2.AnalyticUniformization.prime_ideal_trdeg_properties :=
  Siegel2.AnalyticUniformization.log_gram_det_laplacian_pairs
theorem laplacian_basic_facts (_o : Hypotheses) : Siegel2.AnalyticUniformization.LaplacianBasicFacts :=
  Siegel2.AnalyticUniformization.laplacian_basic_facts_proof
theorem constancy_from_laplacian (_o : Hypotheses) : Siegel2.AnalyticUniformization.ConstancyFromLaplacianFacts :=
  Siegel2.AnalyticUniformization.constancy_of_slow_growth
theorem imag_bound_from_schwarz_pick2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.ImagBoundFromSchwarzPick :=
  Siegel2.AnalyticUniformization.imag_bound_from_schwarz_pick
theorem polynomial_complement_connected (_o : Hypotheses) : Siegel2.AnalyticUniformization.PolynomialComplementConnected :=
  Siegel2.AnalyticUniformization.polynomial_complement_connected_proof
theorem cover_surjective_from_connected (_o : Hypotheses) : Siegel2.AnalyticUniformization.CoverSurjectiveFromConnected :=
  Siegel2.AnalyticUniformization.H.preconnected_induction
theorem identity_principle_from_action (_o : Hypotheses) : Siegel2.AnalyticUniformization.IdentityPrincipleFromAction :=
  Siegel2.AnalyticUniformization.H.connected_extends
theorem covering_map_from_action (_o : Hypotheses) : Siegel2.AnalyticUniformization.CoveringMapFromAction :=
  Siegel2.AnalyticUniformization.H.uniformization_holds2
theorem lifting_from_covering_map (_o : Hypotheses) : Siegel2.AnalyticUniformization.LiftingFromCoveringMap :=
  Siegel2.AnalyticUniformization.H.lift_extends
theorem log_gram_det (_o : Hypotheses) : Siegel2.AnalyticUniformization.LogGramDetFromInputs :=
  Siegel2.AnalyticUniformization.log_gram_det_from_inputs
theorem cusp_log_bound (_o : Hypotheses) : Siegel2.AnalyticUniformization.CuspLogBoundFromInputs :=
  Siegel2.AnalyticUniformization.modular_action_main_assembly
theorem constancy_from_inputs (_o : Hypotheses) : Siegel2.AnalyticUniformization.ConstancyFromInputs :=
  Siegel2.AnalyticUniformization.heightSup_constant_proof
theorem analytic_level_section (_o : Hypotheses) : Siegel2.AnalyticUniformization.AnalyticLevelSection :=
  Siegel2.AnalyticUniformization.exists_analytic_section_in_level_set
theorem span_rigidity_of_inputs (_o : Hypotheses) : Siegel2.AnalyticUniformization.SpanRigidityFromInputs :=
  Siegel2.AnalyticUniformization.level_set_points_coincide
theorem lattice_invariance (_o : Hypotheses) : Siegel2.AnalyticUniformization.LatticeInvarianceFromInputs :=
  Siegel2.AnalyticUniformization.lattice_bound_on_cover
theorem adjoint_combination (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointCombinationFromInputs :=
  Siegel2.AnalyticUniformization.representation_bound_on_cover
theorem rational_lie_subalgebra_exists2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.RationalLieSubalgebraExists :=
  Siegel2.AnalyticUniformization.rational_lie_subalgebra_exists
theorem admissible_span (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdmissibleSpanFromInputs :=
  Siegel2.AnalyticUniformization.monodromy_lie_algebra_of_inputs
theorem canonical_height_bound_induced (o : Hypotheses) : Siegel2.AnalyticUniformization.CanonicalHeightBoundForInducedHom :=
  Siegel2.AnalyticUniformization.induced_hom_bound_of_inputs (analyticUniformization_holds o) (inverse_det_deriv o) (uniformization_lift o) (siegel_action_wd o) (uniformization_base o) (uniformization_core2 o) (complex_structure_deriv_of_inputs o) (adjoint_representation o) (block_diagonal_representation o) (projection_trace_nonneg o) (log_gram_det_laplacian_from_inputs o) (laplacian_basic_facts o) (constancy_from_laplacian o) (uniformization_optimal_input o) (imag_bound_from_schwarz_pick2 o) (polynomial_complement_connected o) (cover_surjective_from_connected o) (identity_principle_from_action o) (covering_map_from_action o) (lifting_from_covering_map o) (uniformization_extra o) (log_gram_det o) (cusp_log_bound o) (constancy_from_inputs o) (analytic_level_section o) (span_rigidity_of_inputs o) (lattice_invariance o) (adjoint_combination o) (uniformization_bound o) (uniformization_finite o) (rational_lie_subalgebra_exists2 o) (admissible_span o)
theorem minimality_from_inputs (_o : Hypotheses) : Siegel2.AnalyticUniformization.MinimalityFromInputs :=
  Siegel2.AnalyticUniformization.lie_subalgebra_bound_on_cover
theorem complex_structure_derivative (o : Hypotheses) : Siegel2.AnalyticUniformization.hMeetDist :=
  complex_structure_deriv_of_inputs o (analyticUniformization_holds o) (uniformization_lift o) (uniformization_assembly o)
theorem identity_principle (o : Hypotheses) : Siegel2.AnalyticUniformization.IdentityPrincipleOnCover :=
  identity_principle_from_action o (uniformization_step o)
theorem span_rigidity (o : Hypotheses) : Siegel2.AnalyticUniformization.DerivativeSpanRigidity :=
  span_rigidity_of_inputs o (uniformization_assembly o) (identity_principle o)
theorem uniformization_chart (_o : Hypotheses) : Siegel2.AnalyticUniformization.RealSpanLieClosure :=
  Siegel2.AnalyticUniformization.span_closed_bracket_and_symplectic
theorem uniformization_aux (_o : Hypotheses) : Siegel2.AnalyticUniformization.ConstantFinrankOnConnected :=
  Siegel2.AnalyticUniformization.finrank_anticommutant_constant_proof
theorem minimality_aux (_o : Hypotheses) : Siegel2.AnalyticUniformization.hFamilyBound2 :=
  Siegel2.AnalyticUniformization.derivation_descent_proof
theorem minimality (o : Hypotheses) : Siegel2.AnalyticUniformization.MinimalLieSubalgebraCriterion :=
  minimality_from_inputs o (uniformization_lift o) (uniformization_assembly o) (complex_structure_derivative o) (span_rigidity o) (uniformization_chart o) (uniformization_aux o) (minimality_aux o)
theorem solution_cover_of_inputs (_o : Hypotheses) : Siegel2.AnalyticUniformization.SolutionCoverFromInputs :=
  Siegel2.AnalyticUniformization.matched_locus_is_cover
theorem local_solution_from_implicit (_o : Hypotheses) : Siegel2.AnalyticUniformization.LocalSolutionFromImplicit :=
  Siegel2.AnalyticUniformization.matched_implicit_function_proof
theorem lie_analytic_dvd_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.ArithmeticComputability :=
  Siegel2.AnalyticUniformization.analytic_implicit_root_proof
theorem lie_analytic_extension (_o : Hypotheses) : Siegel2.AnalyticUniformization.InverseFunctionTheorem2 :=
  Siegel2.AnalyticUniformization.inverse_function_theorem_proof
theorem local_solution (o : Hypotheses) : Siegel2.AnalyticUniformization.PointMapInjective :=
  local_solution_from_implicit o (lie_analytic_dvd_input o) (lie_analytic_extension o)
theorem section_cover_of_inputs (_o : Hypotheses) : Siegel2.AnalyticUniformization.SectionCoverFromInputs :=
  Siegel2.AnalyticUniformization.local_branches_cover_proof
theorem compact_fundamental_set (_o : Hypotheses) : Siegel2.AnalyticUniformization.CompactFundamentalSet :=
  Siegel2.AnalyticUniformization.matched_compact_fundamental_set
theorem section_cover (o : Hypotheses) : Siegel2.AnalyticUniformization.FiniteLocalSectionCover :=
  section_cover_of_inputs o (local_solution o) (compact_fundamental_set o)
theorem solution_cover (o : Hypotheses) : Siegel2.AnalyticUniformization.PointMorphisms :=
  solution_cover_of_inputs o (uniformization_step o) (local_solution o) (section_cover o)
theorem component_cover_from_action (_o : Hypotheses) : Siegel2.AnalyticUniformization.ComponentCoverFromAction :=
  Siegel2.AnalyticUniformization.connected_component_covering
theorem component_cover2 (o : Hypotheses) : Siegel2.AnalyticUniformization.LevelFourPeriodicVectorsFixed :=
  component_cover_from_action o (uniformization_step o)
theorem uniformization_aux_alpha (_o : Hypotheses) : Siegel2.AnalyticUniformization.ZeroProductFromIdentityPrinciple :=
  Siegel2.AnalyticUniformization.analytic_zero_divisor_dichotomy
theorem uniformization_aux_beta (_o : Hypotheses) : Siegel2.AnalyticUniformization.LocalSectionFromInputs :=
  Siegel2.AnalyticUniformization.analytic_section_through_closed_set
theorem uniformization_aux_gamma (_o : Hypotheses) : Siegel2.AnalyticUniformization.FiberSurjectivityFromInputs :=
  Siegel2.AnalyticUniformization.algebraic_closure_step
theorem uniformization_aux_delta (_o : Hypotheses) : Siegel2.AnalyticUniformization.UniformizationReduction2 :=
  Siegel2.AnalyticUniformization.zero_locus_fibre_assembly
theorem uniformization_aux_epsilon (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaPolynomialCorrespondence :=
  Siegel2.AnalyticUniformization.ladder_compactness_holds
theorem uniformization_aux_zeta (_o : Hypotheses) : Siegel2.AnalyticUniformization.PrimeIdealRealizationFromInputs :=
  Siegel2.AnalyticUniformization.prime_ideal_realization
theorem uniformization_aux_eta (_o : Hypotheses) : Siegel2.AnalyticUniformization.FinalBranchFromInputs :=
  Siegel2.AnalyticUniformization.final_branch_from_inputs2
theorem atypical_main_theorem (o : Hypotheses) : Siegel2.PrimeFiltrationFamily :=
  Siegel2.AnalyticUniformization.prime_filtration_family_of_inputs (atypical_assembly o) (scheme_setting_applied o) (siegel_action_wd o) (uniformization_step o) (theta_moderate_growth o) (exists_local_chart o) (canonical_height_bound_induced o) (minimality o) (uniformization_level_input o) (uniformization_core o) (solution_cover o) (section_cover o) (polynomial_complement_connected o) (component_cover2 o) (identity_principle o) (uniformization_aux_alpha o) (zariski_closure_fibre_lift o) (uniformization_residue o) (uniformization_aux_beta o) (uniformization_aux_gamma o) (uniformization_aux_delta o) (uniformization_aux_epsilon o) (uniformization_aux_zeta o) (uniformization_aux_eta o)
theorem atypical_input_alpha (_o : Hypotheses) : Siegel2.SpecialPointCountabilityAndDensity :=
  Siegel2.special_points_dense
theorem atypical_input_beta (_o : Hypotheses) : Siegel2.SpecialPointsCountableRigid :=
  Siegel2.special_points_countable_and_degenerate
theorem galois_domain_action (o : Hypotheses) : Siegel2.GaloisSymplecticActionTransport :=
  Siegel2.GaloisActionOnDomainPoints.galois_symplectic_action_transport (coeff_norm_holds o) (prelim_auxiliary_hypothesis o)
theorem galois_orbit_conclusion (o : Hypotheses) : Siegel2.ArithmeticComputability :=
  Siegel2.CongruenceAndGaloisLifting.coe_coeff_ne_zero (prelim_auxiliary_hypothesis o) (galois_domain_action o) (galois_inverse_commutant o)
theorem integral_kernel_lifting (_o : Hypotheses) : Siegel2.IntegralKernelLifting :=
  Siegel2.CongruenceAndGaloisLifting.integral_kernel_lifting2
theorem field_embedding_transfer5 (o : Hypotheses) : Siegel2.FieldEmbeddingTransfer :=
  Siegel2.CongruenceAndGaloisLifting.finiteness_branch_of_auxiliary_results (integral_kernel_lifting o)
theorem local_finiteness_translate (_o : Hypotheses) : Siegel2.LocalFinitenessAndTranslateLifting :=
  Siegel2.local_finiteness_and_translate_lifting2
theorem gradient_stability2 (_o : Hypotheses) : Siegel2.hHost :=
  Siegel2.exists_holomorphic_locus_chart
theorem transcendence_derivations2 (_o : Hypotheses) : Siegel2.hFamily7 :=
  Siegel2.transcendence_derivations
theorem chart_pullback_immersion (_o : Hypotheses) : Siegel2.ChartPullbackAndThetaConeImmersion :=
  Siegel2.chart_pullback_and_cone_immersion
theorem projective_theta_invariance (o : Hypotheses) : Siegel2.ProjectiveThetaImageInvariance :=
  Siegel2.ThetaImageCone.projective_theta_image_invariance (scheme_setting_applied o)
theorem defining_matrix_height_bound5 (o : Hypotheses) : Siegel2.DefiningMatrixHeightBound :=
  Siegel2.AnalyticInputs2.consequence_of_second_aux_index (aux_index_holds o)
theorem lie_domain_algebraicity2 (o : Hypotheses) : Siegel2.LieDomainAlgebraicityAndIrreducibility :=
  Siegel2.AnalyticInputs2.lie_domain_algebraicity (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (aux_index_holds o) (gradient_stability2 o) (transcendence_derivations2 o) (atypical_extra o) (chart_pullback_immersion o) (base_core o) (projective_theta_invariance o) (defining_matrix_height_bound5 o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o)
theorem theta_translation_level_mono (_o : Hypotheses) : Siegel2.ThetaTranslationAndLevelMonotonicity :=
  Siegel2.CongruenceAndGaloisLifting.theta_translation_and_level_mono
theorem conjugate_exists_every_level (o : Hypotheses) : Siegel2.ConjugateExistenceAtEveryLevel :=
  Siegel2.GaloisActionOnDomainPoints.conjugate_existence_every_level (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_reduction o)
theorem point_morphisms (o : Hypotheses) : Siegel2.PointMorphisms :=
  Siegel2.CongruenceAndGaloisLifting.pre_finiteness_statement_holds (theta_translation_level_mono o) (conjugate_exists_every_level o) (galois_orbit_conclusion o)
theorem diagonal_abs_value_estimates (o : Hypotheses) : Siegel2.DiagonalAbsoluteValueEstimates :=
  Siegel2.CongruenceAndGaloisLifting.slotLabels (prelim_auxiliary_hypothesis o) (lie_domain_transport_by_iso o) (local_finiteness_translate o) (aux_index_holds o) (atypical_height o) (theta_translation_level_mono o) (lie_domain_algebraicity2 o) (point_morphisms o) (paired_flag_transfer o)
theorem general_position_density3 (_o : Hypotheses) : Siegel2.GeneralPositionDensity :=
  Siegel2.general_position_density2
theorem centralizer_transpose_constancy (_o : Hypotheses) : Siegel2.CentralizerTransposeConstancy :=
  Siegel2.hodge_conj_commutant_constant
theorem level_four_periodic_fixed (_o : Hypotheses) : Siegel2.LevelFourPeriodicVectorsFixed :=
  Siegel2.AnalyticInputs2.fixed_of_pow_mod_four
theorem algebraic_integer_galois3 (o : Hypotheses) : Siegel2.hTwoLeC :=
  Siegel2.AnalyticInputs2.algebraic_integer_galois_of_inputs (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (lie_domain_transport_by_iso o) (centralizer_transpose_constancy o) (level_four_periodic_fixed o)
theorem valuative_certificate3 (o : Hypotheses) : Siegel2.ValuativeCertificate :=
  Siegel2.CongruenceAndGaloisLifting.widthFactor (polynomial_perturbation_bounds2 o) (minimal_lie_domain_properties2 o) (galois_orbit_conclusion o) (algebraic_integer_galois3 o) (integral_kernel_lifting o) (field_embedding_transfer5 o)
theorem leaf_pullback_axiom (o : Hypotheses) : Siegel2.growthStatement :=
  Siegel2.CongruenceAndGaloisLifting.hPowerLower2 (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (general_position_density3 o) (aux_index_holds o) (atypical_height o) (lie_domain_algebraicity2 o) (point_morphisms o) (diagonal_abs_value_estimates o) (valuative_certificate3 o) (paired_flag_transfer o)
theorem supporting_conditions2 (o : Hypotheses) : Siegel2.ConjugateSubvarietyExistence :=
  Siegel2.CongruenceAndGaloisLifting.hLowerBound6 (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (lie_domain_transport_by_iso o) (local_finiteness_translate o) (lie_domain_algebraicity2 o) (galois_orbit_conclusion o) (point_morphisms o) (field_embedding_transfer5 o) (diagonal_abs_value_estimates o) (leaf_pullback_axiom o) (paired_flag_transfer o)
theorem eventual_form_representation4 (o : Hypotheses) : Siegel2.ConjugateSubvarietyRigidity :=
  Siegel2.CongruenceAndGaloisLifting.hC8Le (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (lie_domain_transport_by_iso o) (local_finiteness_translate o) (galois_orbit_conclusion o) (algebraic_integer_galois3 o) (field_embedding_transfer5 o) (leaf_pullback_axiom o)
theorem inertia_finiteness3 (o : Hypotheses) : Siegel2.InertiaFiniteness :=
  Siegel2.CongruenceAndGaloisLifting.inertia_of_inputs (galois_inverse_commutant o) (galois_orbit_conclusion o) (integral_kernel_lifting o)
theorem galois_transport_lie_domains (o : Hypotheses) : Siegel2.GaloisTransportOfLieDomains :=
  atypical_galois_transport_reduction o (atypical_assembly o) (atypical_main_theorem o) (local_uniformization2 o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (block_lie_products o) (atypical_input_alpha o) (atypical_input_beta o) (galois_orbit_conclusion o) (field_embedding_transfer5 o) (supporting_conditions2 o) (eventual_form_representation4 o) (inertia_finiteness3 o)
theorem valuation_field_models (o : Hypotheses) : Siegel2.ThetaAndLieBounds.ValuationFieldModels :=
  Siegel2.ThetaAndLieBounds.hComp10 (minimal_lie_domain_properties2 o) (galois_transport_lie_domains o) (theta_standard_rational2 o)
theorem two_le_shift (o : Hypotheses) : Siegel2.ThetaAndLieBounds.hTwoLeShift :=
  Siegel2.ThetaAndLieBounds.hComp11 (prelim_auxiliary_hypothesis o) (lie_domain_transport_by_iso o)
theorem galois_enclosure_with_lifts (_o : Hypotheses) : ThetaMatrixArithmetic.PointMorphisms :=
  ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts
theorem binary_field (o : Hypotheses) : ThetaMatrixArithmetic.BinaryField :=
  ThetaMatrixArithmetic.norm_lower_bound_of_conjugate_bounds (galois_enclosure_with_lifts o)
theorem uniformizer_order_bounds (o : Hypotheses) : Siegel2.ThetaAndLieBounds.IntegerRelationBound :=
  Siegel2.ThetaAndLieBounds.hSizeBound9 (reduced_metric_complex_bounds o) (binary_field o)
theorem theta_matrix_subvariety_input (_o : Hypotheses) : ThetaMatrixArithmetic.MatrixSubspaceSizeProperties :=
  MixedShimura2.MixedArithmeticBounds.matrix_space_polynomial_bounds
theorem projection_bound_from_matrix (_o : Hypotheses) : Siegel2.ProjectionBoundFromMatrixEstimates :=
  Siegel2.projection_bound_from_matrix_estimates
theorem quadratic_projection_bound2 (o : Hypotheses) : Siegel2.QuadraticProjectionBound :=
  projection_bound_from_matrix o (coeff_norm_holds o) (atypical_estimates o) (polynomial_perturbation_bounds2 o) (prelim_scaling_input o) (prelim_reduction_hypothesis o) (reduced_metric_complex_bounds o) (prelim_reduction_input o)
theorem theta_matrix_projection_input (_o : Hypotheses) : ThetaMatrixArithmetic.TraceOrthogonalAndProjectionBounds :=
  ThetaMatrixArithmetic.Z.hOneLeZ2
theorem dyadic_projection_consequence (o : Hypotheses) : Siegel2.ThetaAndLieBounds.FactorNormBound :=
  Siegel2.ThetaAndLieBounds.hGLe4 (polynomial_perturbation_bounds2 o) (quadratic_projection_bound2 o) (theta_matrix_projection_input o)
theorem dyadic_projection_refined (o : Hypotheses) : Siegel2.ThetaAndLieBounds.TorsionLevelPolynomialBound :=
  Siegel2.ThetaAndLieBounds.T.hDoubleBound (local_uniformization2 o) (block_lie_products o) (theta_standard_rational2 o) (theta_matrix_subvariety_input o) (dyadic_projection_consequence o) (dyadic_theta_transfer o)
theorem uniform_kernel_level_bound2 (o : Hypotheses) : Siegel2.ThetaAndLieBounds.uniformKernelLevelBound :=
  dyadic_dependence_base_input o (atypical_branch o) (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o) (polynomial_perturbation_bounds2 o) (minimal_lie_domain_properties2 o) (theta_standard_rational2 o) (dyadic_matrix_aux_input o) (theta_matrix_base_input o) (theta_matrix_struct_input o) (theta_matrix_optimal_input o) (dyadic_level_four_consequence o) (hodge_decomposition o) (valuation_field_models o) (two_le_shift o) (uniformizer_order_bounds o) (dyadic_theta_transfer o) (dyadic_projection_refined o)
theorem dyadic_uniform_descent_from_aux (_o : Hypotheses) : Siegel2.ThetaAndLieBounds.uniformDescentFromAuxiliaryBounds :=
  Siegel2.ThetaAndLieBounds.uniform_descent_from_aux_bounds
theorem stabilizer_finiteness (_o : Hypotheses) : Siegel2.SiegelCoordinateChart :=
  Siegel2.cayley_chart_properties
theorem subalgebra_gradient_models2 (_o : Hypotheses) : Siegel2.TangentSymplecticCorrespondence :=
  Siegel2.subalgebra_gradient_models
theorem galois_twist_scalars (_o : Hypotheses) : Siegel2.MemSubvarietyIffCoordInSlice :=
  Siegel2.mem_locus_iff_coordinate_mem_slice
theorem dyadic_height_size_comparisons (o : Hypotheses) : Siegel2.ThetaAndLieBounds.HeightSizeComparisons :=
  Siegel2.ThetaAndLieBounds.T.zilber_pink_main (coeff_norm_holds o) (atypical_estimates o) (polynomial_perturbation_bounds2 o) (stabilizer_finiteness o) (subalgebra_gradient_models2 o) (galois_twist_scalars o) (energy_valuation_bounds2 o)
theorem theta_matrix_adjoint_input (_o : Hypotheses) : ThetaMatrixArithmetic.baseKernel :=
  ThetaMatrixArithmetic.hK6
theorem dyadic_adjoint_pairs (_o : Hypotheses) : Siegel2.ThetaAndLieBounds.AdjointPairs :=
  Siegel2.ThetaAndLieBounds.T.k1_2
theorem dyadic_algebraic_size_bounds (o : Hypotheses) : Siegel2.ThetaAndLieBounds.hMulLe17 :=
  Siegel2.ThetaAndLieBounds.T.special_closure_of_analytic_curve (prelim_auxiliary_hypothesis o) (atypical_estimates o) (polynomial_perturbation_bounds2 o) (minimal_lie_domain_properties2 o) (lie_domain_transport_by_iso o) (galois_inverse_commutant o) (galois_transport_lie_domains o) (theta_matrix_adjoint_input o) (dyadic_adjoint_pairs o)
theorem dyadic_size_bounds_consequence (o : Hypotheses) : Siegel2.ThetaAndLieBounds.CentralizerConjugationBound :=
  Siegel2.ThetaAndLieBounds.T.conj_entry_bound_assembly (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (polynomial_perturbation_bounds2 o) (prelim_scaling_input o) (prelim_reduction_hypothesis o) (reduced_metric_complex_bounds o) (prelim_reduction_input o) (centralizer_transpose_constancy o)
theorem dyadic_size_bounds_refined (o : Hypotheses) : Siegel2.ThetaAndLieBounds.ProjectionFiberUnique :=
  Siegel2.ThetaAndLieBounds.T.unique_point_of_shared_frame (coeff_norm_holds o) (atypical_estimates o) (local_uniformization2 o) (energy_valuation_bounds2 o) (block_lie_products o)
theorem dyadic_torsion_values (o : Hypotheses) : Siegel2.ThetaAndLieBounds.hBetaLe5 :=
  Siegel2.ThetaAndLieBounds.T.hEstimate13 (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (lie_domain_transport_by_iso o) (reduced_metric_complex_bounds o) (prelim_reduction_input o) (quadratic_projection_bound2 o) (theta_standard_rational2 o) (theta_matrix_subvariety_input o) (dyadic_projection_consequence o) (dyadic_size_bounds_consequence o) (dyadic_size_bounds_refined o)
theorem dyadic_valuation_matrix_bounds (o : Hypotheses) : Siegel2.ThetaAndLieBounds.ValuationMatrixBounds :=
  Siegel2.ThetaAndLieBounds.T.zilber_pink_of_orthogonal_to_both (prelim_auxiliary_hypothesis o) (theta_standard_rational2 o) (theta_paired_row_product o)
theorem dyadic_complex_substitution_bounds (o : Hypotheses) : Siegel2.ThetaAndLieBounds.StepDescentProperty :=
  Siegel2.ThetaAndLieBounds.T.all_statements_of_orthogonal_to_both (coeff_norm_holds o) (local_uniformization2 o) (minimal_lie_domain_properties2 o)
theorem dyadic_kernel_test_level_bound (o : Hypotheses) : Siegel2.ThetaAndLieBounds.relationAxioms :=
  Siegel2.ThetaAndLieBounds.T.both_finiteness_of_orthogonality (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o) (local_uniformization2 o) (energy_valuation_bounds2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (theta_matrix_subvariety_input o) (two_le_shift o) (dyadic_projection_consequence o)
theorem dyadic_uniform_descent_consequence (o : Hypotheses) : Siegel2.ThetaAndLieBounds.uniformDimensionDescent :=
  dyadic_uniform_descent_from_aux o (atypical_branch o) (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o) (lie_domain_transport_by_iso o) (quadratic_projection_bound2 o) (dyadic_level_four_consequence o) (two_le_shift o) (dyadic_height_size_comparisons o) (dyadic_algebraic_size_bounds o) (dyadic_torsion_values o) (dyadic_valuation_matrix_bounds o) (dyadic_complex_substitution_bounds o) (dyadic_kernel_test_level_bound o)
theorem final_theorem_reduction (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.FinalTheoremReduction :=
  Siegel2.uniformHeightOrSubspace.height_bound4
theorem general_field_level_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.FrobeniusCharacterization :=
  Siegel2.Relations2.general_level_bound_of_input (atypical_finite o)
theorem theta_ratio_height_bound (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ThetaRatioHeightBound :=
  Siegel2.Relations2.uniform_height_bound
theorem uniformHeight_fieldBound (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.FieldEnlargementBound :=
  Siegel2.ValuationGaloisDescent.evalRight
theorem effective_conductor_inertia_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound :=
  Siegel2.ValuationGaloisDescent.x_of_ground_relation_and_m (base_frame_input o)
theorem main_step_reduction (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.MainStepReduction2 :=
  Siegel2.uniformHeightOrSubspace.AnalyticRigidity.height_gap_alternative_of_bounds
theorem scheme_class_reduction (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AuxReduction :=
  Siegel2.uniformHeightOrSubspace.AnalyticRigidity.final_assembly4
theorem frobenius_projective_filtration_fact (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ModelWithNormalizedGenerator :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.main2
theorem frobeniusFiltration_atom (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.AuxiliaryElementExists :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.horizontalPoints
theorem atom_star (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.vanishingCriterion :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.star
theorem frobenius_degree_input (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.hMulBound6 :=
  Siegel2.FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.weight_polynomial_matrix_bound
theorem uniformHeight_relation (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedSeminormKernelGenerators :=
  Siegel2.uniformHeightOrSubspace.I.rel (frobenius_degree_input o) (atom_star o)
theorem type_preserved_specialization (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TypePreservedUnderSpecialization :=
  Siegel2.uniformHeightOrSubspace.I.relation_transfer (uniformHeight_relation o)
theorem canonical_heights_reduction (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.MainReduction10 :=
  Siegel2.uniformHeightOrSubspace.level_bound
theorem siegel_product_reduction (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SiegelProductReduction :=
  Siegel2.IsKeyConsistent.doubling_compatibility_assembly
theorem block_diag_symplectic_embed (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BlockDiagonalSymplecticEmbedding :=
  Siegel2.IsKeyConsistent.blockDiag_package
theorem siegel_product_projections (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SiegelProductProjections :=
  siegel_product_reduction o (coeff_norm_holds o) (siegel_action_wd o) (uniformization_assembly o) (block_diag_symplectic_embed o)
theorem subspace_chart_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TaggedIndexAssembly :=
  Siegel2.uniformHeightOrSubspace.zilber_pink2
theorem cover_surjective_off_zero_locus (o : Hypotheses) : Siegel2.AnalyticUniformization.recursive_bound_spec :=
  cover_surjective_from_connected o (polynomial_complement_connected o)
theorem subspace_chart_norm_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ZeroEstimates :=
  Siegel2.uniformHeightOrSubspace.chain_field_results
theorem subspace_chart_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.FiberConnectivityAssembly :=
  Siegel2.uniformHeightOrSubspace.local_section_extension
theorem cover_is_covering_map (o : Hypotheses) : Siegel2.AnalyticUniformization.CoverIsCoveringMap :=
  covering_map_from_action o (uniformization_step o)
theorem subspace_discriminant_aux_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GenericJoinedTransferAssembly :=
  Siegel2.uniformHeightOrSubspace.generic_join_transfer
theorem uniform_height_subspace_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.OrderDiscriminantBound :=
  Siegel2.uniformHeightOrSubspace.generic_root_count_bound
theorem subspace_weight_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TranscendenceStatement :=
  Siegel2.uniformHeightOrSubspace.local_separation_of_slices
theorem subspace_weight_norm_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TracedHeightImplication :=
  Siegel2.uniformHeightOrSubspace.joined_in_thickening
theorem subspace_weight_scale_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.tracedHeight :=
  Siegel2.uniformHeightOrSubspace.path_and_homotopy_lifting
theorem subspace_weight_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LiftingStatement5 :=
  Siegel2.uniformHeightOrSubspace.avoiding_retraction_exists
theorem subspace_bounded_weight_realization (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedWeightRealization :=
  subspace_weight_norm_input o (subspace_weight_scale_input o) (subspace_weight_bound_input o)
theorem subspace_weight_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GenericDirectionJoinedTransfer :=
  subspace_discriminant_aux_input o (polynomial_complement_connected o) (uniform_height_subspace_input o) (subspace_weight_setup_input o) (subspace_bounded_weight_realization o)
theorem subspace_block_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BallComplementPreconnectedDense :=
  Siegel2.uniformHeightOrSubspace.complement_connected_dense
theorem subspace_block_aux_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LocalSectionJoinAssembly :=
  Siegel2.uniformHeightOrSubspace.local_section_joins_base
theorem subspace_block_derived_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LocalSectionJoinsBaseFiber :=
  subspace_block_aux_input o (subspace_weight_scale_input o) (uniform_height_subspace_input o)
theorem subspace_block_refined_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.preservesIntegerVectors :=
  subspace_chart_bound_input o (uniformization_assembly o) (cover_is_covering_map o) (subspace_weight_consequence o) (subspace_block_setup_input o) (subspace_block_derived_bound o)
theorem subspace_frame_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.MonodromyBoundedChainAssembly :=
  Siegel2.uniformHeightOrSubspace.monodromy_bounded_chain
theorem subspace_frame_norm_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.principalModelReductionFromInputs :=
  Siegel2.uniformHeightOrSubspace.principal_model_reduction
theorem subspace_frame_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ProductModelCriterion :=
  Siegel2.uniformHeightOrSubspace.straight_path_chain_bound
theorem subspace_frame_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ProductCompatibility4 :=
  subspace_frame_norm_input o (subspace_chart_norm_input o) (subspace_frame_bound_input o)
theorem subspace_family_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.mainImplication :=
  Siegel2.uniformHeightOrSubspace.assemble_height_transfer
theorem subspace_block_statement_family (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BlockStatementFamily :=
  subspace_family_setup_input o (subspace_chart_norm_input o)
theorem subspace_degree_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.DiscChainEncodingAssembly :=
  Siegel2.uniformHeightOrSubspace.disc_chain_encoding
theorem subspace_degree_norm_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LiftUniqueness :=
  Siegel2.uniformHeightOrSubspace.continuous_lift_unique
theorem subspace_degree_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ReductionImplication3 :=
  Siegel2.uniformHeightOrSubspace.analytic_disc_lift
theorem analytic_lifting_upper_half (o : Hypotheses) : Siegel2.AnalyticUniformization.AnalyticLiftingUpperHalfPlane :=
  lifting_from_covering_map o (uniformization_step o) (cover_is_covering_map o)
theorem subspace_degree_derived_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AnalyticLiftStatement :=
  subspace_degree_bound_input o (analytic_lifting_upper_half o)
theorem subspace_degree_refined_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PathChainDecomposition :=
  subspace_degree_setup_input o (siegel_action_wd o) (uniformization_assembly o) (subspace_degree_norm_input o) (subspace_degree_derived_bound o)
theorem subspace_degree_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedChartGeneration :=
  subspace_frame_setup_input o (siegel_action_wd o) (cover_is_covering_map o) (subspace_chart_norm_input o) (subspace_bounded_weight_realization o) (subspace_frame_consequence o) (subspace_block_statement_family o) (subspace_degree_refined_bound o)
theorem subspace_prime_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SiegelEstimatesReduction :=
  Siegel2.uniformHeightOrSubspace.gram_bound_holds
theorem subspace_prime_derived_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.heightComparison3 :=
  subspace_prime_setup_input o (coeff_norm_holds o) (prelim_auxiliary_hypothesis o)
theorem subspace_frobenius_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedPrimeChain :=
  Siegel2.uniformHeightOrSubspace.selectCoordinateBlock
theorem subspace_frobenius_aux_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.DiscDistortionReduction :=
  Siegel2.uniformHeightOrSubspace.haAux6
theorem subspace_frobenius_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.HarnackUpperHalfPlane :=
  Siegel2.uniformHeightOrSubspace.hA7
theorem subspace_frobenius_derived (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AnalyticDiscDistortion :=
  subspace_frobenius_aux_input o (uniformization_lift o) (siegel_action_wd o) (uniformization_assembly o) (subspace_frobenius_bound_input o)
theorem subspace_bounded_frobenius_prime (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedFrobeniusPrime :=
  subspace_frobenius_setup_input o (siegel_action_wd o) (uniformization_assembly o) (subspace_chart_norm_input o) (subspace_frobenius_derived o) (subspace_prime_derived_bound o)
theorem subspace_orbit_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.periodicCurveChain :=
  Siegel2.uniformHeightOrSubspace.periodStatement
theorem subspace_orbit_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UpperHalfPlaneComparisonReduction :=
  Siegel2.uniformHeightOrSubspace.haLower2
theorem subspace_orbit_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UpperHalfPlaneMapComparison :=
  subspace_orbit_bound_input o (subspace_frobenius_derived o) (subspace_prime_derived_bound o)
theorem subspace_level_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.HyperbolicityFromHeightBounds :=
  Siegel2.uniformHeightOrSubspace.wittVariables
theorem subspace_level_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CuspLimitReduction :=
  Siegel2.uniformHeightOrSubspace.remaining_condition
theorem subspace_level_derived_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PeriodicMapCuspLimit :=
  subspace_level_bound_input o (subspace_frobenius_derived o) (subspace_prime_derived_bound o)
theorem subspace_level_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.periodicCurveStatement :=
  subspace_orbit_setup_input o (siegel_action_wd o) (uniformization_assembly o) (subspace_prime_derived_bound o) (subspace_orbit_consequence o) (subspace_level_setup_input o) (subspace_level_derived_bound o)
theorem subspace_kernel_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.HeightReductionImplication :=
  Siegel2.uniformHeightOrSubspace.monoElt
theorem subspace_kernel_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.algebraicPeriodicity :=
  subspace_kernel_setup_input o (siegel_action_wd o) (uniformization_assembly o) (analytic_lifting_upper_half o) (subspace_degree_norm_input o)
theorem subspace_slice_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LocalFibreComparisonReduction :=
  Siegel2.uniformHeightOrSubspace.controlled_approx_of_same_point
theorem subspace_slice_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ApproximatingTranslateExists :=
  subspace_slice_setup_input o (siegel_action_wd o) (uniformization_assembly o) (subspace_frobenius_derived o) (subspace_prime_derived_bound o)
theorem induced_hom_family_exists2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.InducedHomFamilyExists :=
  Siegel2.uniformHeightOrSubspace.AlgIndepDensity.indicator2
theorem uniformHeight_base (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ParameterSelectionReduction :=
  Siegel2.uniformHeightOrSubspace.expansion_bound
theorem uniform_height_torsion_rigidity (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TorsionReductionRigidity :=
  Siegel2.uniformHeightOrSubspace.IntegerRelationBound.sector_and_auxiliary_inputs
theorem uniform_height_subspace_aux (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.uniformDimensionWitnessBound :=
  Siegel2.FrobeniusInputs.polynomial_coeff_estimate
theorem uniform_height_subspace_fact (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SmallParameterNonvanishing :=
  Siegel2.uniformHeightOrSubspace.nonvanishing_near_int_point
theorem uniformHeight_statement (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UniformStatement :=
  uniformHeight_base o (uniform_height_subspace_input o) (uniform_height_torsion_rigidity o) (uniform_height_subspace_aux o) (uniform_height_subspace_fact o)
theorem subspace_cover_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.mainChain :=
  Siegel2.IsKeyConsistent.diagonal_doubling_assembly
theorem subspace_cover_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LatticeStabilizerReduction :=
  Siegel2.IsKeyConsistent.bounded_rows_of_large_det_assembly
theorem adjoint_representation_exists2 (o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointRepresentationExists :=
  adjoint_representation o (analyticUniformization_holds o) (uniformization_lift o) (siegel_action_wd o) (uniformization_assembly o) (complex_structure_derivative o)
theorem subspace_cover_aux_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TensorSquareReduction :=
  Siegel2.IsKeyConsistent.tensor_polynomial_family_compat
theorem subspace_cover_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TensorSquareRepresentation :=
  subspace_cover_aux_input o (analyticUniformization_holds o) (uniformization_assembly o)
theorem log_gram_det_subharmonic (o : Hypotheses) : Siegel2.AnalyticUniformization.LogGramDetSubharmonicity :=
  log_gram_det o (analyticUniformization_holds o) (uniformization_assembly o) (uniformization_chart_compat o)
theorem subharmonic_envelope_constancy (_o : Hypotheses) : Siegel2.AnalyticUniformization.OperatorAnticommutators :=
  PureShimura2.FunctionalTranscendence.harmonic_constancy_criterion
theorem product_expansion_norm_bounds (o : Hypotheses) : Siegel2.AnalyticUniformization.ProductExpansionNormBounds :=
  imag_bound_from_schwarz_pick2 o (uniformization_optimal_input o)
theorem height_log_bound_near_cusp (o : Hypotheses) : Siegel2.AnalyticUniformization.HeightLogBoundNearCusp :=
  cusp_log_bound o (uniformization_step o) (analytic_lifting_upper_half o) (product_expansion_norm_bounds o)
theorem subharmonic_constancy (o : Hypotheses) : Siegel2.AnalyticUniformization.SubharmonicConstancy :=
  constancy_from_inputs o (cover_surjective_off_zero_locus o) (subharmonic_envelope_constancy o) (height_log_bound_near_cusp o)
theorem lattice_span_property (o : Hypotheses) : Siegel2.AnalyticUniformization.LatticeSpanProperty :=
  lattice_invariance o (uniformization_assembly o) (uniformization_extra o) (log_gram_det_subharmonic o) (subharmonic_constancy o) (analytic_level_section o) (span_rigidity o)
theorem subspace_symplectic_derived (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LatticeStabilizerOfDifferences :=
  subspace_cover_bound_input o (adjoint_representation_exists2 o) (subspace_cover_consequence o) (lattice_span_property o)
theorem subspace_symplectic_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.InvariantCenterReduction :=
  Siegel2.IsKeyConsistent.rigidity_bucket_assembly
theorem subspace_symplectic_diagonalization (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedSymplecticDiagonalization :=
  subspace_symplectic_setup_input o (uniformization_assembly o) (canonical_height_bound_induced o) (rational_lie_subalgebra_exists2 o) (polynomial_perturbation_bounds2 o)
theorem subspace_diagonal_derived_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GradedFamilyAuxiliaryData :=
  subspace_cover_setup_input o (siegel_action_wd o) (block_diag_symplectic_embed o) (siegel_product_projections o) (subspace_symplectic_derived o) (subspace_symplectic_diagonalization o)
theorem subspace_diagonal_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.uniformHeightBound :=
  subspace_chart_setup_input o (siegel_action_wd o) (uniformization_assembly o) (cover_surjective_off_zero_locus o) (subspace_chart_norm_input o) (subspace_block_refined_bound o) (subspace_degree_consequence o) (subspace_prime_derived_bound o) (subspace_bounded_frobenius_prime o) (subspace_level_consequence o) (subspace_kernel_consequence o) (subspace_slice_consequence o) (induced_hom_family_exists2 o) (uniformHeight_statement o) (siegel_product_projections o) (subspace_diagonal_derived_bound o)
theorem subspace_basis_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ShortWordNonvanishing :=
  Siegel2.uniformHeightOrSubspace.nonvanishing_short_word
theorem subspace_basis_norm_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CommonNonvanishingElement :=
  Siegel2.uniformHeightOrSubspace.common_nonvanishing_element
theorem subspace_basis_scale_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PositivityFromSlTwoFamily :=
  Siegel2.uniformHeightOrSubspace.scaled_adjoint_product_nonneg
theorem uniformHeight_core (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LatticeSpanDenominatorBound :=
  Siegel2.uniformHeightOrSubspace.blockMinGram
theorem subspace_basis_rank_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.QuadraticExtensionFromExt :=
  Siegel2.uniformHeightOrSubspace.fourPermutations
theorem subspace_basis_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.StabilizerFixesCentralizerModLevel :=
  Siegel2.uniformHeightOrSubspace.G.stabilizer_centralizer_inputs_hold
theorem subspace_matrix_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SpanCongruenceAssembly :=
  Siegel2.uniformHeightOrSubspace.height_bound_of_growth_and_placement
theorem subspace_matrix_norm_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GramTraceBound :=
  Siegel2.uniformHeightOrSubspace.hLiftCongr
theorem subspace_matrix_scale_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.HodgeFormAssembly :=
  Siegel2.uniformHeightOrSubspace.G.complex_structure_bound_step
theorem subspace_matrix_trace_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CellProjectionAssembly :=
  Siegel2.uniformHeightOrSubspace.G.lie_reduction_assembly
theorem subspace_matrix_rank_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CommutatorDivisorAssembly :=
  Siegel2.uniformHeightOrSubspace.G.polyBounded_stabilizer_main
theorem subspace_matrix_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GradedFamilyClosureAssembly :=
  Siegel2.uniformHeightOrSubspace.G.pairing_mem_span_conj
theorem subspace_vector_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.MainImplication7 :=
  Siegel2.uniformHeightOrSubspace.G.trace_duality_and_real_span
theorem subspace_vector_norm_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.evalReductionFromSupInf :=
  Siegel2.uniformHeightOrSubspace.G.conditional_main
theorem subspace_vector_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LieEnvelopeReduction :=
  Siegel2.uniformHeightOrSubspace.G.lieEnvelopeReduction_holds
theorem three_circles_bound (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ThreeCirclesBound :=
  Siegel2.uniformHeightOrSubspace.hScaledBound
theorem subspace_span_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ChainPropagationFromInputs :=
  Siegel2.uniformHeightOrSubspace.exists_const_smul_of_torsion_lifts
theorem subspace_span_norm_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CubicFactorIdentity :=
  Siegel2.uniformHeightOrSubspace.IntegerRelationBound.uniformizerBounds_holds
theorem subspace_span_rank_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GramFactorFromInputs :=
  Siegel2.uniformHeightOrSubspace.IntegerRelationBound.gram_factor_of_inputs
theorem subspace_span_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ManyZerosFromInputs :=
  Siegel2.uniformHeightOrSubspace.assemble_repeated_bound
theorem subspace_quotient_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.VanishingReduction :=
  Siegel2.uniformHeightOrSubspace.IntegerRelationBound.projection_vanishing_assembly
theorem subspace_quotient_norm_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ReductionToMain :=
  Siegel2.uniformHeightOrSubspace.IntegerRelationBound.effective_bound_assembly
theorem subspace_quotient_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TranslationCompatibilityFromInputs :=
  Siegel2.uniformHeightOrSubspace.conjugation_invariance
theorem subspace_residue_setup_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TwistedCongruenceFromInputs :=
  Siegel2.uniformHeightOrSubspace.G.oneUnitWitt
theorem subspace_residue_norm_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.FixedPointLiftFromInputs :=
  Siegel2.uniformHeightOrSubspace.G.main_theorem4
theorem subspace_residue_bound_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GeometryFromTransportAndInverse :=
  Siegel2.uniformHeightOrSubspace.interp
theorem canonical_height_prelim (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.FinitenessStatement2 :=
  Siegel2.uniformHeightOrSubspace.main_reduction_assembly (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (lattice_index_bound2 o) (siegel_action_wd o) (uniformization_assembly o) (siegel_product_projections o) (subspace_diagonal_consequence o) (subspace_chart_norm_input o) (subspace_frobenius_derived o) (subspace_prime_derived_bound o) (subspace_bounded_frobenius_prime o) (subspace_basis_setup_input o) (subspace_basis_norm_input o) (subspace_basis_scale_input o) (uniformHeight_core o) (subspace_basis_rank_input o) (subspace_basis_bound_input o) (subspace_matrix_setup_input o) (subspace_matrix_norm_input o) (subspace_matrix_scale_input o) (subspace_matrix_trace_input o) (subspace_matrix_rank_input o) (subspace_matrix_bound_input o) (subspace_vector_setup_input o) (subspace_vector_norm_input o) (subspace_vector_bound_input o) (three_circles_bound o) (subspace_span_setup_input o) (subspace_span_norm_input o) (subspace_span_rank_input o) (subspace_span_bound_input o) (subspace_quotient_setup_input o) (subspace_quotient_norm_input o) (subspace_quotient_bound_input o) (subspace_residue_setup_input o) (subspace_residue_norm_input o) (subspace_residue_bound_input o)
theorem box_aux_index_ext (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ResiduePowerLifting :=
  Siegel2.FrobeniusProjectiveFiltration.BoxAuxIndex.ext
theorem model_pair_construction (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ModelPairConstruction :=
  Siegel2.IsKeyConsistent.model_pair_construction_holds
theorem bounded_model_pairs_exist (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedModelPairsExist :=
  model_pair_construction o (siegel_action_wd o) (block_diag_symplectic_embed o) (siegel_product_projections o)
theorem key_consistency (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.galoisClosedDescent :=
  Siegel2.IsKeyConsistent.galois_fixed_locus_defined_over (height_bridge_frame_statement o)
theorem ten_pow_eight_le_T_holds (o : Hypotheses) : Siegel2.ThetaGaloisTransportAndAlgebraicity :=
  Siegel2.AnalyticInputs2.main_bound_of_component_statements (atypical_input_beta o) (theta_translation_level_mono o) (inertia_finiteness3 o) (height_bridge_frame_statement o)
theorem theta_equations (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ThetaEquations :=
  Siegel2.IsKeyConsistent.theta_bound_of_descent (key_consistency o) (ten_pow_eight_le_T_holds o)
theorem mul_s2_condition (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.hErrorNonneg2 :=
  Siegel2.FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.hStep16
theorem atom_filtration (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.MinpolyLiftBound :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.monic_relation_bound
theorem additional_joint_input_proof2 (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.OrderDiscriminantBound :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.additional_joint_input_proof
theorem uniformHeight_generators (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedDefiningMatrices :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.frameEquations (mul_s2_condition o) (atom_filtration o) (additional_joint_input_proof2 o)
theorem global_sections_projective_height (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.GlobalSections2 :=
  Siegel2.FrobeniusProjectiveFiltration.BoxAuxIndex.projective_height_properties
theorem paired_row_sections (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedRationalInteriorBall :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.exists_finite_valuation_conditions (global_sections_projective_height o)
theorem period_rep_chart_bounds (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PeriodRepresentationOfChartBounds :=
  Siegel2.uniformHeightOrSubspace.I.cast_val_of_dvd (prelim_auxiliary_hypothesis o) (aux_index_holds o) (siegel_action_wd o) (uniformization_step o) (lie_analytic_dvd_input o) (local_solution o) (component_cover2 o) (exists_local_chart o) (frobenius_degree_input o) (box_aux_index_ext o) (block_diag_symplectic_embed o) (siegel_product_projections o) (bounded_model_pairs_exist o) (theta_equations o) (uniformHeight_relation o) (uniformHeight_generators o) (paired_row_sections o)
theorem source_three_bounds2 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.sourceThreeBounds :=
  Siegel2.uniformHeightOrSubspace.R.admissible_of_index (prelim_auxiliary_hypothesis o) (frobenius_degree_input o) (atom_filtration o) (two_le_shift o) (uniformizer_order_bounds o)
theorem adapted_profile_scheme3 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AdaptedProfileScheme :=
  Siegel2.IsKeyConsistent.theta_quartic_relation_holds
theorem bounded_torsion_generators (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedGeneratorsOfTorsionField :=
  Siegel2.uniformHeightOrSubspace.R.hsu (adapted_profile_scheme3 o)
theorem jacobian_identity (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.jacobianIdentity :=
  Siegel2.IsKeyConsistent.projection_of_uniformization (theta_moderate_growth o)
theorem homogeneous_height_comparison4 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.HomogeneousHeightComparison :=
  Siegel2.uniformHeightOrSubspace.encodedChartWitness.homogeneousHeight_holds (identity_principle o) (uniformization_assembly o) (jacobian_identity o) (adapted_profile_scheme3 o) (box_aux_index_ext o)
theorem bounded_theta_action_matrices2 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedThetaActionMatrices :=
  Siegel2.FrobeniusInputs.bounded_theta_action_matrices (aux_index_holds o) (atypical_height o) (theta_translation_level_mono o)
theorem bounded_projector_realization4 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedProjectorRealization :=
  Siegel2.uniformHeightOrSubspace.encodedChartWitness.final_statement_of_inputs (scheme_setting_applied o) (exponential_decay_from_grid_zeros o) (uniformization_assembly o) (jacobian_identity o) (bounded_theta_action_matrices2 o) (prelim_auxiliary_hypothesis o)
theorem rescale_unit (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.EmbeddingValuationEquidistribution :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.rescaleUnit
theorem joint_index_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder :=
  Siegel2.uniformHeightOrSubspace.I.exists_growth_exponent
theorem joint_rescale_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GenericPointWithCuspValuation :=
  Siegel2.uniformHeightOrSubspace.I.exists_generic_valuation_point
theorem local_charts_cover_places2 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GaloisConjugationStatement :=
  Siegel2.IsKeyConsistent.local_charts_cover_places (prelim_auxiliary_hypothesis o) (atypical_height o)
theorem bounded_degree_alg_relations (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedDegreeAlgebraicRelations :=
  Siegel2.FrobeniusInputs.exists_theta_constant_bound (local_charts_cover_places2 o) (base_frame_input o) (theta_translation_level_mono o)
theorem auxiliary_vanishing (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AuxiliaryVanishing :=
  Siegel2.IsKeyConsistent.galois_fixed_theta_assembly (local_charts_cover_places2 o) (adapted_profile_scheme3 o) (bounded_torsion_generators o) (base_frame_input o)
theorem section_improvement_step (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ModularDerivationStatement :=
  Siegel2.uniformHeightOrSubspace.R.modularDerivation_holds (adapted_profile_scheme3 o) (jacobian_identity o)
theorem growth_prop_holds (o : Hypotheses) : Siegel2.growthProp :=
  Siegel2.reduced_level_structure_exists (prelim_auxiliary_hypothesis o) (reduced_metric_complex_bounds o) (aux_index_holds o)
theorem tagged_limit_property (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TaggedLimitProperty :=
  Siegel2.uniformHeightOrSubspace.R.ultralimitFiltration (prelim_auxiliary_hypothesis o) (adapted_profile_scheme3 o) (jacobian_identity o) (growth_prop_holds o) (joint_index_input o) (section_improvement_step o)
theorem uniformHeight_leftCommon (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.IndexBoundStatement :=
  Siegel2.uniformHeightOrSubspace.left_common_of_level_four_rigidity
theorem rounded_average (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.QuotientDensityBound :=
  Siegel2.uniformHeightOrSubspace.I.exists_rounded_average (uniformHeight_leftCommon o)
theorem joint_rounding_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UnionDensityBound :=
  Siegel2.uniformHeightOrSubspace.I.union_density_of_piece_bounds
theorem coordinate_denominator_bound2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CoordinateDenominatorBound :=
  Siegel2.uniformHeightOrSubspace.I.sum_product_of_injective_placement
theorem valuation_galois_descent (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.thetaRigidity :=
  Siegel2.ValuationGaloisDescent.theta_congruence_up_to_sign (adapted_profile_scheme3 o)
theorem unipotent_monodromy_congr (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UnipotentMonodromyCongruence :=
  Siegel2.uniformHeightOrSubspace.R.theta_matrix_congruence_shift (coeff_norm_holds o) (prelim_auxiliary_hypothesis o)
theorem local_structure (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LocalStructure3 :=
  Siegel2.uniformHeightOrSubspace.R.main_step (prelim_auxiliary_hypothesis o) (jacobian_identity o) (joint_index_input o) (section_improvement_step o) (bounded_theta_action_matrices2 o) (valuation_galois_descent o) (unipotent_monodromy_congr o)
theorem canonical_heights2 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CanonicalHeights2 :=
  canonical_heights_reduction o (canonical_height_prelim o) (period_rep_chart_bounds o) (source_three_bounds2 o) (bounded_torsion_generators o) (homogeneous_height_comparison4 o) (bounded_projector_realization4 o) (rescale_unit o) (joint_index_input o) (joint_rescale_input o) (bounded_degree_alg_relations o) (auxiliary_vanishing o) (section_improvement_step o) (tagged_limit_property o) (rounded_average o) (joint_rounding_input o) (bounded_theta_action_matrices2 o) (coordinate_denominator_bound2 o) (local_structure o) (siegel_action_wd o) (uniformization_step o) (cover_surjective_off_zero_locus o)
theorem frobeniusFiltration_base (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.uniformApprox :=
  Siegel2.FrobeniusProjectiveFiltration.integral_multiplier_exists
theorem relation_transfer_function_field (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.RelationTransferToFunctionField :=
  Siegel2.ValuationGaloisDescent.exists_finite_extension2 (bounded_torsion_generators o) (bounded_degree_alg_relations o) (frobeniusFiltration_base o) (adapted_profile_scheme3 o)
theorem frobenius_relation_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.valuationTransfer :=
  Siegel2.ValuationGaloisDescent.local_hull_descent_theorem (frobeniusFiltration_base o)
theorem frobenius_atom_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds :=
  ((((((Siegel2.ValuationGaloisDescent.all).2).2).2).2).2).1 (atom_filtration o) (frobenius_degree_input o)
theorem uniform_height_inertia_component (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PrimeSumHeightBound :=
  (((((Siegel2.ValuationGaloisDescent.all).2).2).2).2).1 (base_frame_input o)
theorem primitive_specializations_def (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedExistenceStatement :=
  Siegel2.uniformHeightOrSubspace.AnalyticRigidity.paired_common_condition_proof
theorem scheme_class_from_zero_bound2 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SchemeClassFromZeroBound :=
  scheme_class_reduction o (frobenius_projective_filtration_fact o) (frobeniusFiltration_atom o) (atom_star o) (type_preserved_specialization o) (canonical_heights2 o) (bounded_torsion_generators o) (bounded_degree_alg_relations o) (relation_transfer_function_field o) (frobenius_relation_consequence o) (frobenius_atom_consequence o) (uniform_height_inertia_component o) (primitive_specializations_def o)
theorem frobenius_input_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.orbitTransitivityUpToScale :=
  Siegel2.FrobeniusInputs.orbit_transitivity_of_common_extension (coeff_norm_holds o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (block_lie_products o) (galois_orbit_conclusion o) (hodge_decomposition o) (valuation_field_models o) (dyadic_theta_transfer o)
theorem frobenius_local_estimate (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.InertiaRelationAtAlgebraicPoint :=
  Siegel2.FrobeniusInputs.theta_galois_conclusion (local_charts_cover_places2 o) (frobenius_input_bound o) (galois_orbit_conclusion o) (atypical_height o) (adapted_profile_scheme3 o)
theorem frobenius_global_estimate (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.RamifiedDigitRelation :=
  Siegel2.FrobeniusInputs.frobenius_main_assembly (local_charts_cover_places2 o) (frobenius_input_bound o) (base_frame_input o) (adapted_profile_scheme3 o)
theorem integral_conjugate (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CartanConjugacy :=
  Siegel2.ValuationGaloisDescent.exists_integral_conjugate (base_frame_input o)
theorem bounded_common_field_extension3 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedCommonFieldExtension :=
  ((((Siegel2.ValuationGaloisDescent.all).2).2).2).1
theorem integral_scaling_height_bound4 (_o : Hypotheses) : ThetaMatrixArithmetic.IntegralScalingHeightBound :=
  ThetaMatrixArithmetic.exists_integral_scaling_height_bound
theorem bounded_field_extension_statement (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement :=
  Siegel2.uniformHeightOrSubspace.AnalyticRigidity.bounded_field_extension_holds (integral_scaling_height_bound4 o)
theorem main_step2 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PrimeSumHeightBound2 :=
  main_step_reduction o (scheme_class_from_zero_bound2 o) (frobenius_local_estimate o) (frobenius_global_estimate o) (integral_conjugate o) (bounded_common_field_extension3 o) (bounded_field_extension_statement o) (ten_pow_eight_le_T_holds o) (polynomial_perturbation_bounds2 o) (adapted_profile_scheme3 o)
theorem uniform_height_or_subspace2 (o : Hypotheses) : Siegel2.ThetaAndLieBounds.uniformHeightOrSubspace :=
  final_theorem_reduction o (general_field_level_bound o) (atypical_reduction o) (uniform_kernel_level_bound2 o) (theta_ratio_height_bound o) (uniformHeight_fieldBound o) (effective_conductor_inertia_bound o) (main_step2 o) (integral_scaling_height_bound4 o) (minimal_lie_domain_properties2 o)
theorem main_theorem9 (o : Hypotheses) : Siegel2.torsionLevelFromThreeBounds :=
  dyadic_torsion_bound_reduction o (dyadic_theta_transfer o) (branch_auxiliary_statement o) (uniform_kernel_level_bound2 o) (dyadic_uniform_descent_consequence o) (uniform_height_or_subspace2 o)
theorem bridge_frame_bound (_o : Hypotheses) : PureShimura2.Lie.CartanClassification :=
  PureShimura2.LT.cartan_matrix_classification
theorem bridge_frame_derived (o : Hypotheses) : PureShimura2.F.FieldEmbeddingTransfer :=
  PureShimura2.LinearGroup.subspace_matching_of_inverse (aux_generator_field o) (aux_generator_base_input o)
theorem bridge_frame_refined (_o : Hypotheses) : PureShimura2.LinearGroup.SiegelPairingReduction :=
  PureShimura2.LinearGroup.ResidueSubspaceFamily.torsion_card_eq_of_base_change
theorem bridge_frame_consequence (o : Hypotheses) : HermitianTransfer.DomainPointsHaveHermitianLifts :=
  HermitianTransfer.HermitianLiftConstruction.bilin_reduction (coeff_norm_holds o) (local_uniformization2 o) (energy_valuation_bounds2 o) (block_lie_products o) (gradient_stability2 o)
theorem bridge_chart_premise (o : Hypotheses) : HermitianTransfer.HermitianPointsHaveDomainLifts :=
  HermitianTransfer.ComplexStructureRigidity.jet_block_map_eq_top (coeff_norm_holds o) (local_uniformization2 o)
theorem bridge_chart_input (o : Hypotheses) : PureShimura2.LinearGroup.SiegelModelExists :=
  PureShimura2.LinearGroup.ResidueSubspaceFamily.exists_representation_and_projection (coeff_norm_holds o) (local_uniformization2 o) (bridge_frame_consequence o) (bridge_chart_premise o)
theorem bridge_chart_aux_input (o : Hypotheses) : PureShimura2.LinearGroup.GaloisConjugationStatement :=
  PureShimura2.LinearGroup.ResidueSubspaceFamily.theta_values_galois_transform (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (galois_orbit_conclusion o) (atypical_height o) (conjugate_exists_every_level o) (canonical_heights_finiteness o)
theorem bridge_chart_step_input (o : Hypotheses) : PureShimura2.LinearGroup.thetaClosedSetsProperty :=
  PureShimura2.LinearGroup.ThetaProductConstruction.eventual_combined_estimate (scheme_setting_applied o) (lie_comparison o) (lie_domain_fact o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (bounded_coordinate_descent2 o) (local_expansion_chart_bound o) (local_expansion_product o) (automorphic_closed_set_criterion2 o) (finitely_generated_base o) (local_expansion_valuation o) (local_height_bound_from_regularity2 o)
theorem bridge_chart_setup (o : Hypotheses) : PureShimura2.LinearGroup.thetaBaseProductProperty :=
  PureShimura2.LinearGroup.ThetaProductConstruction.product_theta_system (aux_generator_chart_place_canonical o)
theorem auxiliary_axiom_input (_o : Hypotheses) : Siegel2.ReductionTheoryFacts :=
  Siegel2.siegel_translation_and_compactness
theorem analytic_axiom_input (_o : Hypotheses) : Siegel2.ThetaBoundAboveImaginaryFloor :=
  Siegel2.AnalyticInputs2.theta_norm_uniform_bound
theorem derived_analytic_input (o : Hypotheses) : Siegel2.ModularAndThetaFormPowerComparison :=
  Siegel2.AnalyticInputs2.modular_theta_power_comparison (prelim_auxiliary_hypothesis o) (auxiliary_axiom_input o) (aux_index_holds o) (analytic_axiom_input o)
theorem bridge_chart_refined (o : Hypotheses) : HermitianTransfer.AnalyticFrameCoordinates :=
  HermitianTransfer.AnalyticFrames.left_supplement_of_base (bridge_frame_consequence o) (bridge_chart_premise o)
theorem bridge_chart_consequence (o : Hypotheses) : PureShimura2.LinearGroup.thetaBaseExistenceWithMatching :=
  PureShimura2.LinearGroup.ResidueSubspaceFamily.main_assembly3 (atypical_assembly o) (aux_index_holds o) (derived_analytic_input o) (atypical_other o) (theta_translation_level_mono o) (galois_orbit_conclusion o) (conjugate_exists_every_level o) (siegel_action_wd o) (theta_moderate_growth o) (bridge_chart_refined o) (bounded_coordinate_descent2 o) (canonical_heights_finiteness o)
theorem bridge_domain_premise (o : Hypotheses) : PureShimura2.LinearGroup.HasPermutationExpansion :=
  PureShimura2.LinearGroup.ThetaProductConstruction.hOrderAux (canonical_heights_finiteness o) (localExpansion_holds o) (auxGenerator_auxiliary o) (aux_generator_chart_place_canonical o) (auxGenerator_submodule_system o) (aux_generator_base_input o) (bridge_chart_step_input o) (bridge_chart_setup o) (bridge_chart_consequence o)
theorem bridge_domain_input (o : Hypotheses) : PureShimura2.GaloisTransportOfRealizations :=
  bridge_frame_refined o (aux_generator_base_input o) (aux_generator_field o) (auxGenerator_direct o) (auxGenerator_subspace_system o) (bridge_chart_input o) (bridge_chart_aux_input o) (bridge_domain_premise o)
theorem bridge_domain_aux_input (_o : Hypotheses) : PureShimura2.LinearGroup.PairedTransportReduction :=
  PureShimura2.LinearGroup.SubmoduleModel.solveDeterminedBy
theorem bridge_domain_step_input (o : Hypotheses) : PureShimura2.GaloisTransportOfHomomorphisms :=
  bridge_domain_aux_input o (finiteness_input_fact2 o) (aux_generator_base_input o) (aux_generator_field o) (aux_generator_estimate o) (auxGenerator_direct o) (bounded_symplectic_diagonalization3 o) (auxGenerator_bound_variant o) (size_bound o) (auxGenerator_subspace_system o) (aux_generator_statement o) (auxGenerator_setup_holds o)
theorem auxGenerator_point_term (_o : Hypotheses) : PureShimura2.LinearGroup.PositiveFormRigidityReduction :=
  PureShimura2.LinearGroup.CoordinateAgreement.chart_reduction_assembly
theorem aux_final_consequence (o : Hypotheses) : PureShimura2.StabilizerFixesCentralizerModLevel :=
  auxGenerator_point_term o (integral_scaling_height_bound2 o) (aux_generator_base_input o) (aux_generator_estimate o) (bounded_symplectic_diagonalization3 o) (size_bound o) (aux_generator_statement o)
theorem bridge_domain_setup (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.PlaceExistenceImplication :=
  PureShimura2.hasTranslationInvariantSize.frobenius_criterion
theorem bridge_domain_estimate (o : Hypotheses) : AnalyticNumberTheoryInputs.UniformDedekindZetaZeroFreeRegion :=
  o.primeCount
theorem bridge_domain_bound (o : Hypotheses) : AnalyticNumberTheoryInputs.BoundedFrobeniusPrime :=
  o.frobPrime
theorem bridge_domain_derived (o : Hypotheses) : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds :=
  ⟨(bridge_domain_estimate o), (bridge_domain_bound o)⟩
theorem bridge_domain_refined (o : Hypotheses) : PureShimura2.E.BoundedFrobeniusPrime :=
  ZilberPinkReduction.bounded_frobenius_prime (bridge_domain_derived o)
theorem bridge_domain_consequence (_o : Hypotheses) : PureShimura2.PadicFrobeniusLift.CoordinateDenominatorBound :=
  PureShimura2.PadicFrobeniusLift.sum_product_of_injective_placement
theorem bridge_orbit_premise (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.PlaceExistenceHypothesis :=
  bridge_domain_setup o (bridge_domain_refined o) (bridge_domain_consequence o)
theorem bridge_orbit_input (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.TorsionReductionRigidity :=
  PureShimura2.hasTranslationInvariantSize.torsion_reduction_rigidity_holds
theorem bridge_orbit_aux_input (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.FixingEndomorphismProperties :=
  PureShimura2.hasTranslationInvariantSize.fixing_endomorphism_properties_hold
theorem bridge_orbit_step_input (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds :=
  PureShimura2.hasTranslationInvariantSize.theta_torsion_bounds_hold2
theorem scale_factor_fact (o : Hypotheses) : PureShimura2.scaleFactor5.LocalChartsExist :=
  PureShimura2.scaleFactor5.Ab.local_charts_exist_of_realization (lie_comparison o) (lie_domain_fact o) (chart_bound_scale o)
theorem chart_theta_compatibility (o : Hypotheses) : PureShimura2.scaleFactor5.ChartThetaCompatibility :=
  (PureShimura2.scaleFactor5.charts_and_compatibility_of_hypotheses (base_frame_input o) (height_bridge_frame_statement o) (exponential_decay_from_grid_zeros o) (primary_structure_derived o) (prelim_scaling_input o) (prelim_reduction_hypothesis o) (prelim_reduction_input o) (lie_comparison o) (lie_domain_fact o) (n_side_input o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (special_point_countability_and_density o) (algebraic_integer_galois2 o) (local_finiteness_and_translate_lifting o) (projective_theta_image_invariance2 o) (degree_height_comparison o) (entrywise_analytic_bridge o) (theta_base_with_divisible_weight o) (chart_bound_scale o) (defining_matrix_height_bound3 o) (component_bounds_transfer o) (automorphic_closed_set_criterion2 o) (local_expansion_valuation o) (adapted_polynomial_basis2 o) (finitely_generated_base o) (prime_filtration_family_exists o) (theta_algebraicity_from_torsion o)).2
theorem scale_factor_bound (o : Hypotheses) : PureShimura2.scaleFactor5.GenusTransferExists :=
  PureShimura2.scaleFactor5.ChartAssembly.canon2 (scale_factor_fact o) (chart_theta_compatibility o)
theorem rank_structure (o : Hypotheses) : ZilberPinkReduction.ThetaFamiliesExistForAllData :=
  ZilberPinkReduction.rankStructure (scale_factor_bound o)
theorem bridge_orbit_setup (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.unipotentGrowth :=
  Nonempty.elim (rank_structure o) fun S => PureShimura2.hasTranslationInvariantSize.curve_point_gives_solution (S := S) (galois_transport_of_lie_domains o) (special_point_countability_and_density o)
theorem bridge_orbit_estimate (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.MainPadicAssembly :=
  PureShimura2.hasTranslationInvariantSize.main_padic_assembly_holds
theorem bridge_orbit_bound (_o : Hypotheses) : PureShimura2.LatticeModel.LevelSubgroupEtaleReduction :=
  PureShimura2.LatticeModel.EtaleLifting.levelSubgroupEtaleReduction_holds
theorem bridge_orbit_derived (_o : Hypotheses) : PureShimura2.LatticeModel.boundedFiberWitnesses :=
  PureShimura2.LatticeModel.bounded_fiber_witnesses_holds
theorem bridge_orbit_refined (_o : Hypotheses) : PureShimura2.LatticeModel.UniqueFrobeniusLift :=
  PureShimura2.IsPrimrecBoundedIndex.hasActiveRole
theorem bridge_orbit_consequence (_o : Hypotheses) : PureShimura2.LatticeModel.TransportNaturalUnderChartMaps :=
  PureShimura2.IsPrimrecBoundedIndex.exists_aux_bound_of_ack_estimates
theorem bridge_fiber_premise (_o : Hypotheses) : PureShimura2.LatticeModel.HasInvariantPlacementSize :=
  PureShimura2.IsPrimrecBoundedIndex.hgZero2
theorem bridge_fiber_input (o : Hypotheses) : PureShimura2.LatticeModel.frobeniusLiftsExist :=
  PureShimura2.LatticeModel.Witness.frobeniusLift_package_of_inputs (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o)
theorem bridge_fiber_aux_input (_o : Hypotheses) : PureShimura2.LatticeModel.factorization3 :=
  PureShimura2.IsPrimrecBoundedIndex.parameterFiber
theorem bridge_fiber_step_input (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.FrobeniusWeightCompatibility :=
  PureShimura2.hasTranslationInvariantSize.hTransfer5 (bridge_orbit_bound o) (bridge_orbit_derived o) (canonical_heights_finiteness o) (algebraic_integer_galois2 o) (aux_generator_base_input o) (bridge_orbit_aux_input o) (bridge_fiber_input o) (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_aux_input o) (bridge_fiber_premise o)
theorem height_auxiliary_statement (o : Hypotheses) : PureShimura2.H.FiniteSiegelCellCover :=
  PureShimura2.EntrywiseAnalyticAt.G.bound_of_adapted_basis_and_cusp (adapted_polynomial_basis2 o) (entrywiseAnalytic_nSide o)
theorem bridge_fiber_setup (o : Hypotheses) : PureShimura2.H.PowerGrowthBound :=
  PureShimura2.Z.everyAtom.dependsOn (projective_theta_image_invariance2 o) (chart_bound_scale o) (side_factor_family o) (height_auxiliary_statement o)
theorem bridge_fiber_estimate (_o : Hypotheses) : PureShimura2.Z.stabilizes :=
  PureShimura2.Z.logT.boundedMeasurable_holds
theorem bridge_fiber_bound (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.stabilizes :=
  ZilberPinkReduction.boundedMeasurable_holds (bridge_fiber_estimate o)
theorem ratio_integrality_input (_o : Hypotheses) : PureShimura2.Z.BoundedQuotientIntegralOver :=
  PureShimura2.Z.A.bounded_quotient_integral
theorem bridge_fiber_derived (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.BoundedQuotientIntegralOver :=
  ZilberPinkReduction.bounded_quotient_integral (ratio_integrality_input o)
theorem height_submodule_secondary (o : Hypotheses) : PureShimura2.heightSubmodule.ExistsWronskianGaloisScalar :=
  PureShimura2.heightSubmodule.P.levelProduct (height_bridge_frame_statement o) (lie_comparison o) (lie_domain_fact o) (projective_theta_image_invariance2 o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (bounded_wronskian_power_expansion2 o) (aux_generator_input_fact o) (aux_generator_reduction o) (aux_generator_special_linear o)
theorem bridge_fiber_refined (o : Hypotheses) : PureShimura2.H.GaloisEquivThetaRatios :=
  PureShimura2.heightSubmodule.P.norm2 (lie_comparison o) (lie_domain_fact o) (projective_theta_image_invariance2 o) (chart_bound_scale o) (aux_generator_input_fact o) (size_bound o) (number_field_height_props o) (height_submodule_secondary o)
theorem bridge_fiber_consequence (_o : Hypotheses) : PureShimura2.LinearGroup.LeafIsExpOrbit :=
  PureShimura2.LinearGroup.DomainOrbitGeometry.orbit_eq_exp_image
theorem bridge_level_premise (_o : Hypotheses) : PureShimura2.scaleFactor5.ApproximatingTranslateExists :=
  PureShimura2.scaleFactor5.LimitFixedSubfields.approximatingTranslateExists
theorem bridge_level_input (o : Hypotheses) : PureShimura2.scaleFactor5.AlgebraicIdempotentExists :=
  PureShimura2.scaleFactor5.SpanProjection.algebraicIdempotentExists_of_approximatingTranslate (bridge_level_premise o)
theorem bridge_level_aux_input (_o : Hypotheses) : PureShimura2.scaleFactor5.CompactProjectionLaws :=
  PureShimura2.scaleFactor5.SpanProjection.flip_conjugate_holds
theorem bridge_level_step_input (o : Hypotheses) : PureShimura2.LinearGroup.CorrespondenceCommutesWithCentralizer :=
  PureShimura2.LinearGroup.IntegralAdjointCasts.special_point_assembly (integral_scaling_height_bound2 o) (aux_generator_base_input o) (aux_generator_estimate o) (size_bound o) (aux_generator_statement o) (special_point_countability_and_density o)
theorem bridge_level_setup (o : Hypotheses) : PureShimura2.scaleFactor5.SpecialPointStructure2 :=
  PureShimura2.scaleFactor5.SpecialPointStructure.special_point_properties_hold (height_bridge_frame_statement o) (canonical_heights_finiteness o) (finiteness_input_fact2 o) (special_point_countability_and_density o) (algebraic_integer_galois2 o)
theorem bridge_level_estimate (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.FrobeniusTwistedSurjectivity :=
  PureShimura2.FiniteGrowthAlgebra.frobeniusTwistedSurjectivity_holds
theorem bridge_level_bound (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.BoundedSeminormKernelGenerators :=
  PureShimura2.FiniteGrowthAlgebra.kernel_generators
theorem bridge_level_derived (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.boundedCommonFieldExtension :=
  PureShimura2.FiniteGrowthAlgebra.boundedCommonFieldExtension_holds
theorem bridge_level_refined (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.BruhatDecomposition :=
  PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex.bruhat_decomposition_holds
theorem bridge_level_consequence (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.domainAutomorphismProperties :=
  PureShimura2.FiniteGrowthAlgebra.domain_automorphism_properties3
theorem bridge_filtration_premise (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.InvariantsSeparateCartanOrbits :=
  PureShimura2.FiniteGrowthAlgebra.invariant_separation_holds
theorem bridge_filtration_input (o : Hypotheses) : PureShimura2.scaleFactor5.ChartAnalyticityLaws :=
  PureShimura2.scaleFactor5.Ab.eq_zero_of_eventually_zero_convex (chart_bound_scale o) (defining_matrix_height_bound3 o)
theorem bridge_filtration_aux_input (o : Hypotheses) : PureShimura2.scaleFactor5.valuationModelCriterion :=
  PureShimura2.scaleFactor5.ChartVectorFieldCalculus.valuation_criterion_of_bound (domain_automorphism_properties o) (n_side_input o) (defining_matrix_height_bound3 o)
theorem bridge_filtration_step_input (o : Hypotheses) : PureShimura2.scaleFactor5.torsionLevelFromThreeBounds :=
  PureShimura2.scaleFactor5.ChartVectorFieldCalculus.hcLe2 (domain_automorphism_properties o) (n_side_input o) (adapted_valuation_estimates4 o)
theorem bridge_filtration_setup (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.normProduct.existsUniformFamilyModel S :=
  PureShimura2.FinitenessBranch.scheme_finiteness_of_analytic_bounds (S := S) (height_bridge_frame_statement o) (special_point_countability_and_density o) (algebraic_integer_galois2 o) (lie_comparison o) (lie_domain_fact o) (projective_theta_image_invariance2 o) (chart_bound_scale o) (defining_matrix_height_bound3 o) (polynomial_perturbation_bounds o) (lie_domain_transport_by_isomorphism o) (inertia_finiteness2 o) (bounded_wronskian_power_expansion2 o) (aux_generator_input_fact o) (aux_generator_reduction o) (degree_height_comparison o) (finiteness_degree_family o) (component_bounds_transfer o) (automorphic_closed_set_criterion2 o) (size_bound o) (number_field_height_props o) (local_expansion_product o) (bridge_domain_step_input o) (aux_final_consequence o) (bounded_symplectic_diagonalization3 o) (bridge_fiber_setup o) (bridge_fiber_bound o) (exponential_decay_from_grid_zeros o) (generic_point_over_countable o) (bridge_fiber_derived o) (canonical_heights_finiteness o) (n_side_input o) (aux_generator_base_input o) (base_frame_input o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (local_expansion_chart_bound o) (local_expansion_closure o) (prime_filtration_family_exists o) (theta_algebraicity_from_torsion o) (galois_transport_of_lie_domains o) (finiteness_branch_fact o) (bridge_fiber_refined o) (auxGenerator_auxiliary o) (auxGenerator_subspace_system o) (finiteness_aux_gen_consequence o) (bridge_fiber_consequence o) (auxGenerator_bound_variant o) (minimal_lie_domain_galois_transport o) (bridge_level_input o) (bridge_level_aux_input o) (bridge_level_step_input o) (integral_scaling_height_bound2 o) (finitely_generated_base o) (local_finiteness_and_translate_lifting o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o) (aux_generator_chart_place_canonical o) (paired_coordinates_cut_out_by_torsion o) (special_point_fixing_automorphism o) (scale_factor_fact o) (bridge_level_setup o) (bridge_level_estimate o) (bridge_level_bound o) (bridge_level_derived o) (bridge_level_refined o) (bridge_level_consequence o) (bridge_filtration_premise o) (bridge_filtration_input o) (bridge_filtration_aux_input o) (bridge_filtration_step_input o) (has_permutation_expansion o) (bridge_orbit_input o) (bridge_orbit_aux_input o)
theorem bridge_filtration_estimate (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.normProduct.GoodReductionAndHeckeBounds S :=
  PureShimura2.FinitenessBranch.good_reduction_and_hecke_bounds (S := S) (height_bridge_frame_statement o) (special_point_countability_and_density o) (algebraic_integer_galois2 o) (lie_comparison o) (lie_domain_fact o) (projective_theta_image_invariance2 o) (chart_bound_scale o) (defining_matrix_height_bound3 o) (polynomial_perturbation_bounds o) (lie_domain_transport_by_isomorphism o) (inertia_finiteness2 o) (bounded_wronskian_power_expansion2 o) (aux_generator_input_fact o) (aux_generator_reduction o) (degree_height_comparison o) (finiteness_degree_family o) (component_bounds_transfer o) (automorphic_closed_set_criterion2 o) (size_bound o) (number_field_height_props o) (local_expansion_product o) (bridge_domain_step_input o) (aux_final_consequence o) (bounded_symplectic_diagonalization3 o) (bridge_fiber_setup o) (bridge_fiber_bound o) (exponential_decay_from_grid_zeros o) (generic_point_over_countable o) (bridge_fiber_derived o)
theorem bridge_filtration_bound (o : Hypotheses) : PureShimura2.normProduct.boundedCommonFieldExtension :=
  PureShimura2.normProduct.RealRootApproximation.hundred_le_lam (height_bridge_frame_statement o)
theorem bridge_filtration_derived (_o : Hypotheses) : PureShimura2.LatticeModel.PeriodCoordinatesSatisfyDomain :=
  PureShimura2.LatticeModel.M.model_bound_of_growth_and_coordinates
theorem bridge_filtration_refined (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.LatticeModel.hasUniformReductionData S :=
  PureShimura2.LatticeModel.environment_bound_of_lie_models (S := S) (bridge_filtration_setup o S) (bridge_filtration_estimate o S) (bridge_filtration_bound o) (bridge_orbit_derived o) (bridge_filtration_derived o)
theorem bridge_filtration_consequence (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.hasTranslationInvariantSize.EigenDecomposition S :=
  bridge_orbit_estimate o (aux_final_consequence o) (bridge_orbit_input o) (bridge_orbit_aux_input o) (bridge_orbit_setup o) (bridge_fiber_step_input o) S (bridge_filtration_refined o S)
theorem bridge_reduction_premise (_o : Hypotheses) : PureShimura2.EffectiveLieBound.UnipotentCriterion :=
  PureShimura2.EffectiveLieBound.unipotent_criterion_holds
theorem bridge_reduction_input (o : Hypotheses) : PureShimura2.EffectiveLieBound.BoundedIndexNonvanishingSubgroup :=
  PureShimura2.EffectiveLieBound.polynomialNonvanishing_of_unipotent (bridge_reduction_premise o)
theorem bridge_reduction_aux_input (_o : Hypotheses) : PureShimura2.GeometricPointStabilizers.SpectrumCardAlgebraic :=
  PureShimura2.GeometricPointStabilizers.HasBoundedProjectiveCoords.spectrumCard
theorem bridge_reduction_step_input (o : Hypotheses) : PureShimura2.EffectiveLieBound.EffectiveBoundStatement :=
  PureShimura2.EffectiveLieBound.translate_zero_propagation_of_inputs (bridge_domain_refined o) (bridge_domain_consequence o) (uniformHeight_fieldBound o) (effective_conductor_inertia_bound o)
theorem bridge_reduction_setup (_o : Hypotheses) : PureShimura2.EffectiveLieBound.NumberFieldGaloisIndex :=
  PureShimura2.EffectiveLieBound.number_field_galois_facts
theorem bridge_reduction_estimate (_o : Hypotheses) : PureShimura2.EffectiveLieBound.LocalAlignmentMatrices :=
  PureShimura2.EffectiveLieBound.padic_galois_comparison_intertwiner
theorem bridge_reduction_bound (_o : Hypotheses) : PureShimura2.GeometricPointStabilizers.LogarithmExistence :=
  PureShimura2.GeometricPointStabilizers.padic_logVector_properties
theorem bridge_reduction_derived (_o : Hypotheses) : PureShimura2.EffectiveLieBound.CentralIdempotentDecomposition :=
  PureShimura2.EffectiveLieBound.primitiveIdempotents_holds
theorem bridge_reduction_refined (o : Hypotheses) : PureShimura2.EffectiveLieBound.CentralizerSeparabilityBound :=
  PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants.main_of_bounds (bridge_reduction_derived o)
theorem bridge_reduction_consequence (_o : Hypotheses) : PureShimura2.EffectiveLieBound.CompatibleSystemsExist :=
  PureShimura2.EffectiveLieBound.galois_rep_exists
theorem bridge_transfer_premise (_o : Hypotheses) : PureShimura2.Lie.PeriodRepresentationOfChartBounds :=
  PureShimura2.LT.M.period_rep_of_chart_bounds
theorem bridge_transfer_input (_o : Hypotheses) : PureShimura2.Lie.DefiningMatrixHeightBound :=
  PureShimura2.LT.M.defining_matrix_height_bound6
theorem bridge_transfer_aux_input (_o : Hypotheses) : PureShimura2.Lie.NormalizedKillingSubalgebraExists :=
  PureShimura2.LT.R.nonabelian_weight_set_killing
theorem bridge_transfer_step_input (o : Hypotheses) : PureShimura2.Lie.uniformThetaSelfBound :=
  PureShimura2.LT.valClosure (primary_structure_input o)
theorem bridge_transfer_setup (o : Hypotheses) : PureShimura2.E.ClassificationStatement :=
  PureShimura2.LT.bounded_equiv_of_indep_specialization (finiteness_lie_base_input o) (bridge_transfer_input o)
theorem bridge_transfer_estimate (_o : Hypotheses) : PureShimura2.E.ColumnTransferFromRankEmbeddings :=
  PureShimura2.E.Estimates31.column_transfer_from_rank_embeddings
theorem bridge_transfer_bound (o : Hypotheses) : PureShimura2.SubdataAndModularForms.positiveRepresentationTraceBounds :=
  PureShimura2.LieFrameReduction.positiveTraceBounds_holds (height_bridge_frame_statement o)
theorem bridge_transfer_derived (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.boundedAffineSubspaceLift :=
  PureShimura2.Top.U.nonperiodic_case_of_period_bounds (coeff_norm_holds o) (bridge_chart_premise o) (lie_comparison o) (finiteness_lie_derived_bound o) (bridge_transfer_premise o) (finiteness_lie_base_input o) (finiteness_top_domain_input o) (finiteness_top_derived_bound o) (finiteness_lie_bounded_weight o) (bridge_transfer_bound o)
theorem bridge_transfer_refined (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.E.FieldOfDefinitionTransfer S :=
  PureShimura2.Top.KernelBound.hMapEq12 (S := S) (finiteness_top_orbit_consequence o) (special_point_countability_and_density o) (auxGenerator_auxiliary o) (aux_generator_chart_place_canonical o) (paired_coordinates_cut_out_by_torsion o) (bounded_symplectic_diagonalization3 o) (finiteness_aux_gen_consequence o)
theorem bridge_transfer_consequence (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.E.MinimalStratumDescent S :=
  PureShimura2.Top.KernelBound.kernel_bound_of_inputs (S := S) (height_bridge_frame_statement o) (integral_scaling_height_bound2 o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (bounded_symplectic_diagonalization3 o) (aux_generator_base_input o) (aux_generator_field o) (auxGenerator_direct o) (minimal_lie_domain_galois_transport o) (size_bound o) (paired_coordinates_cut_out_by_torsion o) (auxGenerator_subspace_system o) (valuation_matrix_bounds3 o)
theorem bridge_framework_premise (_o : Hypotheses) : PureShimura2.SourceHypotheses.uniformPrimeForSubspacePoints :=
  PureShimura2.BinaryField.exists_small_odd_prime
theorem bridge_framework_input (_o : Hypotheses) : PureShimura2.LatticeModel.MainReductionStatement :=
  PureShimura2.LatticeModel.main_of_core
theorem bridge_framework_aux_input (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.GeneralFrobReductionAssembly :=
  PureShimura2.hasTranslationInvariantSize.main_assembly_holds2
theorem bridge_framework_step_input (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.InterpolationFromUnits :=
  PureShimura2.hasTranslationInvariantSize.interpolation_implies_bound
theorem bridge_framework_setup (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.VanishingSetReductionBound :=
  PureShimura2.hasTranslationInvariantSize.lagrangeInterpolant
theorem bridge_framework_estimate (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.AuxiliaryUnitFromRelations :=
  PureShimura2.hasTranslationInvariantSize.auxiliary_unit_construction_holds
theorem bridge_framework_bound (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.BoundedDegreeAlgebraicRelations :=
  PureShimura2.hasTranslationInvariantSize.number_field_criterion_holds
theorem bridge_framework_derived (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.AuxiliaryUnitConstruction :=
  bridge_framework_estimate o (bridge_framework_bound o)
theorem bridge_framework_refined (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.FrobeniusPolynomialInterpolation :=
  bridge_framework_step_input o (bridge_framework_setup o) (bridge_framework_derived o)
theorem bridge_framework_consequence (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.LatticeModel.GeneralFrobAndReductionSpec S :=
  bridge_framework_aux_input o (aux_generator_base_input o) (valuation_matrix_bounds3 o) (aux_final_consequence o) (bridge_orbit_input o) (bridge_orbit_aux_input o) (bridge_orbit_step_input o) (bridge_orbit_setup o) (bridge_framework_refined o) S (bridge_filtration_consequence o S)
theorem bridge_assembly_premise (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.TorsionRigidityReduction :=
  PureShimura2.hasTranslationInvariantSize.torsion_rigidity_reduction_holds
theorem bridge_assembly_input (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.RootExtractionImplication :=
  PureShimura2.hasTranslationInvariantSize.TorsionExponents.root_extraction_implication_holds
theorem bridge_assembly_aux_input (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.ExistsWronskianGaloisScalar :=
  PureShimura2.hasTranslationInvariantSize.TorsionExponents.levelProduct
theorem bridge_assembly_step_input (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.PolynomialRootExtraction :=
  bridge_assembly_input o (bridge_orbit_premise o) (bridge_framework_setup o) (bridge_assembly_aux_input o)
theorem bridge_assembly_setup (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.PadicTorsionExponentBound :=
  PureShimura2.hasTranslationInvariantSize.TorsionExponents.activeTorusProduct
theorem bridge_assembly_estimate (o : Hypotheses) : PureShimura2.LatticeModel.TranscendenceStatement :=
  bridge_assembly_premise o (bridge_orbit_aux_input o) (bridge_assembly_step_input o) (bridge_assembly_setup o)
theorem bridge_assembly_bound (_o : Hypotheses) : PureShimura2.LatticeModel.PowerSeriesLiftProperties :=
  PureShimura2.LatticeModel.AuxiliaryHypothesis.power_series_lift_properties
theorem bridge_assembly_derived (o : Hypotheses) : PureShimura2.LatticeModel.UniqueFrobeniusPowerSeriesExtension :=
  PureShimura2.LatticeModel.TriBits.frobenius_power_series_extension (bridge_orbit_refined o) (bridge_fiber_aux_input o) (bridge_fiber_premise o) (bridge_assembly_bound o)
theorem bridge_assembly_consequence (o : Hypotheses) : PureShimura2.LatticeModel.FrobeniusGaugeHorizontality :=
  PureShimura2.LatticeModel.AuxiliaryHypothesis.delta5 (bridge_fiber_aux_input o)
theorem lattice_model_of_abelian_variety (o : Hypotheses) : PureShimura2.LatticeModel.PairIterationProperties :=
  PureShimura2.LatticeModel.TriBits.transcendenceRank2 (bridge_assembly_bound o)
theorem lattice_model_aux (_o : Hypotheses) : PureShimura2.LatticeModel.UniversalLiftExists :=
  PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts.torsion_bound_of_projection_inputs
theorem lattice_model_input2 (o : Hypotheses) : PureShimura2.LatticeModel.StripDataExists :=
  PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts.pieceRange (bridge_assembly_bound o) (lattice_model_aux o) (bridge_orbit_derived o)
theorem lattice_model_step (o : Hypotheses) : PureShimura2.LatticeModel.StripFiltrationProperties :=
  PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts.recoversCoordinates_of_inputs (bridge_assembly_bound o) (bridge_orbit_derived o)
theorem lattice_model_reduction2 (o : Hypotheses) : PureShimura2.LatticeModel.StripAlgebraicBoundedness :=
  PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts.norm_conj_eq (bridge_orbit_derived o)
theorem lattice_model_consequence (o : Hypotheses) : PureShimura2.LatticeModel.ResiduePowerLifting :=
  PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts.ext (bridge_assembly_bound o) (bridge_orbit_derived o)
theorem lattice_model_statement (o : Hypotheses) : PureShimura2.LatticeModel.AlgebraicChartLiftExists :=
  PureShimura2.LatticeModel.TriBits.norm_exp_div_two_mul (bridge_orbit_refined o) (bridge_fiber_aux_input o) (bridge_fiber_premise o) (bridge_assembly_bound o) (lattice_model_step o) (lattice_model_reduction2 o) (lattice_model_consequence o)
theorem finite_growth_aux (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.JordanSl2Decomposition :=
  PureShimura2.FiniteGrowthAlgebra.evalSup.jordan_sl2_decomposition
theorem lattice_model_base (_o : Hypotheses) : PureShimura2.LatticeModel.UnipotentGeneratedTorusAction :=
  PureShimura2.LatticeModel.UnipotentWeightBounds.coordStepRel_spec
theorem lattice_model_prelim (_o : Hypotheses) : PureShimura2.LatticeModel.WiringOfKernelAndAutomorphism :=
  PureShimura2.LatticeModel.B.hkLe3
theorem lattice_model_comparison (o : Hypotheses) : PureShimura2.LatticeModel.Wiring2 :=
  lattice_model_prelim o (bridge_level_bound o) (bridge_level_consequence o)
theorem theta_descent_nested_statement (o : Hypotheses) : PureShimura2.scaleFactor5.RationalProjection2.spanCondition :=
  PureShimura2.scaleFactor5.RationalProjection2.rowSchedule (finitely_generated_base o) (prime_filtration_family_exists o) (theta_algebraicity_from_torsion o) (local_finiteness_and_translate_lifting o) (finiteness_input_fact2 o)
theorem estimates_upper_branch (o : Hypotheses) : PureShimura2.E.ArithmeticElementsLiftToSiegel :=
  PureShimura2.E.TorsionApproximation.approximate_nilpotent_ad_exp (theta_descent_nested_statement o) (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o)
theorem finite_growth_reduction (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.IwasawaDecomposition :=
  PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex.iwasawa_decomposition
theorem lattice_model_branch_b (o : Hypotheses) : PureShimura2.LatticeModel.B.TorsionCongruenceHypothesis :=
  PureShimura2.LatticeModel.B.torus_scaling_assembly (bridge_level_bound o) (bridge_level_consequence o) (finite_growth_reduction o) (estimates_upper_branch o) (bridge_filtration_derived o)
theorem lattice_model_transfer (o : Hypotheses) : PureShimura2.LatticeModel.compatibleLevelsExist :=
  PureShimura2.LatticeModel.B.group_compatibility_of_lifts (finite_growth_aux o) (lattice_model_base o) (lattice_model_comparison o) (bridge_filtration_derived o) (estimates_upper_branch o) (lattice_model_branch_b o)
theorem lattice_model_basic (_o : Hypotheses) : PureShimura2.LatticeModel.congruenceBaseChangeInvariance :=
  PureShimura2.LatticeModel.X.exists_poincare_approximants
theorem finiteness_branch_input (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.IntegralLiftsFromUnitDet :=
  PureShimura2.hasTranslationInvariantSize.exists_frobenius_compatible_eval (bridge_orbit_bound o) (bridge_orbit_derived o)
theorem finite_growth_lower_bound (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.TwistedCentralizerDenominatorBound :=
  PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex.twisted_centralizer_denominator_bound
theorem finite_growth_regularity (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.GramDeterminantAndGenerationBounds :=
  PureShimura2.FiniteGrowthAlgebra.gram_generation_bounds
theorem function_estimate_input (o : Hypotheses) : PureShimura2.FrobeniusChartsAndTransfer.coordDiff.LocalRingLiftAxioms :=
  PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits.localization_statement_of_count_bound (bridge_orbit_derived o)
theorem auxiliary_function_estimate (o : Hypotheses) : PureShimura2.FrobeniusChartsAndTransfer.coordDiff.LocalIntegrality2 :=
  PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits.auxiliary_bound_of_function_estimate (height_bridge_frame_statement o) (function_estimate_input o)
theorem estimate_of_abelian_variety (o : Hypotheses) : PureShimura2.FrobeniusChartsAndTransfer.ExistenceStatement :=
  PureShimura2.FrobeniusChartsAndTransfer.coordDiff.intervalProjection2 (bridge_orbit_derived o) (function_estimate_input o) (auxiliary_function_estimate o)
theorem heights_of_abelian_variety (o : Hypotheses) : PureShimura2.FrobeniusChartsAndTransfer.heightsStatementFromUniform :=
  PureShimura2.FrobeniusChartsAndTransfer.coordDiff.framework_main_of_theta (bridge_orbit_derived o)
theorem lattice_model_estimate (o : Hypotheses) : PureShimura2.LatticeModel.RetractionForLocalCharts :=
  (PureShimura2.FrobeniusChartsAndTransfer.top (bridge_orbit_derived o) (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_assembly_derived o) (bridge_assembly_consequence o) (bridge_assembly_bound o) (lattice_model_of_abelian_variety o) (lattice_model_input2 o) (lattice_model_statement o) (bridge_fiber_input o) (lattice_model_transfer o) (lattice_model_basic o) (bridge_filtration_derived o) (lattice_model_base o) (lattice_model_comparison o) (finiteness_branch_input o) (bridge_level_bound o) (bridge_level_consequence o) (bridge_level_estimate o) (finite_growth_lower_bound o) (finite_growth_regularity o) (finite_growth_aux o) (height_bridge_frame_statement o) (estimate_of_abelian_variety o) (heights_of_abelian_variety o)).1
theorem finite_growth_of_abelian_variety (o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.orbitTransitivityUpToScale :=
  PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex.orbit_transitivity_of_common_extension (bridge_level_derived o)
theorem cartan_double_coset_refinement (_o : Hypotheses) : PureShimura2.PadicFrobeniusLift.CartanDoubleCosetRefinement :=
  PureShimura2.FiniteGrowthAlgebra.holomorphic_factorization_holds
theorem quantitative_aux (_o : Hypotheses) : PureShimura2.PadicFrobeniusLift.PolynomialDeformationToTorus :=
  PureShimura2.FiniteGrowthAlgebra.polynomial_lift_holds
theorem lattice_model_intermediate (o : Hypotheses) : PureShimura2.LatticeModel.transcendentalRatioDiscVariation :=
  PureShimura2.LatticeModel.Reduction25.arithmetic_action_preserves_curve (bridge_orbit_derived o) (finite_growth_reduction o) (finite_growth_of_abelian_variety o) (cartan_double_coset_refinement o) (quantitative_aux o)
theorem lattice_model_branch_a (o : Hypotheses) : PureShimura2.LatticeModel.A.IsogenyActsOnCharts :=
  PureShimura2.LatticeModel.B.isogenyActsOnCharts_of_inputs (finite_growth_aux o) (lattice_model_base o) (lattice_model_comparison o)
theorem lattice_model_specialization (o : Hypotheses) : PureShimura2.LatticeModel.AdaptedPolynomialBasis :=
  PureShimura2.LatticeModel.A.reduce2 (lattice_model_transfer o) (lattice_model_branch_a o) (bridge_orbit_derived o) (bridge_orbit_bound o) (bridge_fiber_input o) (bridge_fiber_aux_input o) (finite_growth_reduction o)
theorem lattice_model_application (o : Hypotheses) : PureShimura2.LatticeModel.tubeRelationProperties :=
  PureShimura2.LatticeModel.Witness.formRelation_main_properties (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_level_consequence o) (bridge_orbit_derived o) (lattice_model_specialization o)
theorem lattice_model_criterion (o : Hypotheses) : PureShimura2.LatticeModel.galoisConjugationProperties :=
  PureShimura2.LatticeModel.A.galoisConjugation_of_inputs (lattice_model_transfer o) (bridge_domain_step_input o)
theorem lattice_model_general (_o : Hypotheses) : PureShimura2.LatticeModel.CongruentToOneInGroup2 :=
  PureShimura2.LatticeModel.Reduction25.congruent_to_one_in_group
theorem lattice_model_implication (o : Hypotheses) : PureShimura2.LatticeModel.Level3FrobFrameTransfer :=
  PureShimura2.LatticeModel.X.level3_frob_transfer_of_inputs (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_orbit_derived o) (lattice_model_general o) (lattice_model_specialization o) (lattice_model_application o)
theorem lattice_model_result (o : Hypotheses) : PureShimura2.LatticeModel.congruenceTransferAlongCovers :=
  (PureShimura2.FrobeniusChartsAndTransfer.top (bridge_orbit_derived o) (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_assembly_derived o) (bridge_assembly_consequence o) (bridge_assembly_bound o) (lattice_model_of_abelian_variety o) (lattice_model_input2 o) (lattice_model_statement o) (bridge_fiber_input o) (lattice_model_transfer o) (lattice_model_basic o) (bridge_filtration_derived o) (lattice_model_base o) (lattice_model_comparison o) (finiteness_branch_input o) (bridge_level_bound o) (bridge_level_consequence o) (bridge_level_estimate o) (finite_growth_lower_bound o) (finite_growth_regularity o) (finite_growth_aux o) (height_bridge_frame_statement o) (estimate_of_abelian_variety o) (heights_of_abelian_variety o)).2
theorem lattice_model_conclusion (o : Hypotheses) : PureShimura2.LatticeModel.congruenceLiftsToTubes :=
  PureShimura2.LatticeModel.FinalAssembly4.lattice_model_main2 (bridge_orbit_refined o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (lattice_model_step o)
theorem lattice_model_base3 (_o : Hypotheses) : PureShimura2.LatticeModel.PairNormalizationExists :=
  PureShimura2.LatticeModel.TriBits.ord2
theorem lattice_model_input (o : Hypotheses) : PureShimura2.LatticeModel.TwistedIterateChartBound :=
  PureShimura2.LatticeModel.Reduction25.uniform_bound_of_inputs2 (lattice_model_of_abelian_variety o) (lattice_model_base3 o) (lattice_model_reduction2 o)
theorem lattice_model_reduction (o : Hypotheses) : PureShimura2.LatticeModel.TransitionExistenceStatement :=
  PureShimura2.LatticeModel.FinalAssembly4.bounded_quantifier_definability_of_inputs (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_orbit_derived o) (bridge_assembly_bound o) (bridge_assembly_derived o) (lattice_model_result o) (lattice_model_conclusion o) (lattice_model_step o) (lattice_model_input o) (lattice_model_general o) (bridge_level_consequence o) (lattice_model_application o) (bridge_orbit_bound o) (lattice_model_statement o)
theorem principal_model_input (o : Hypotheses) : PureShimura2.LatticeModel.ExistsUniqueTransitionStatement :=
  PureShimura2.LatticeModel.X.main_result (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_orbit_derived o) (bridge_assembly_bound o) (bridge_assembly_derived o) (lattice_model_result o) (lattice_model_conclusion o) (lattice_model_step o) (lattice_model_input o) (lattice_model_reduction o) (lattice_model_application o) (lattice_model_general o) (bridge_level_consequence o) (finite_growth_aux o) (lattice_model_base o) (lattice_model_comparison o)
theorem bounded_principal_model_reduction (o : Hypotheses) : PureShimura2.LatticeModel.ProductCompatibility4 :=
  PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts.eq_zero_of_zsmul_eq_zero (bridge_assembly_bound o)
theorem principal_model_bounds (o : Hypotheses) : PureShimura2.LatticeModel.stepDependsOnlyOnData :=
  PureShimura2.LatticeModel.FinalAssembly4.step_dependence_of_inputs (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_orbit_derived o) (bridge_assembly_bound o) (bridge_assembly_derived o) (lattice_model_aux o) (bounded_principal_model_reduction o)
theorem lattice_domain_reduction (o : Hypotheses) : PureShimura2.LatticeModel.FrobeniusStepPreservesCongruence :=
  PureShimura2.LatticeModel.Y.fiber_statement_of_base_inputs (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_level_consequence o) (bridge_orbit_derived o) (lattice_model_specialization o)
theorem transfer_across_domain (o : Hypotheses) : PureShimura2.LatticeModel.transferAcrossDomain :=
  PureShimura2.LatticeModel.FinalAssembly4.transfer_across_domain_assembly (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_orbit_derived o) (bridge_assembly_bound o) (bridge_assembly_derived o) (lattice_model_aux o) (lattice_model_application o) (lattice_domain_reduction o)
theorem lattice_domain_input (o : Hypotheses) : PureShimura2.LatticeModel.stepEquivariance :=
  PureShimura2.LatticeModel.X.step_equivariance_of_inputs2 (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_orbit_derived o) (bridge_assembly_bound o) (bridge_assembly_derived o) (lattice_model_result o) (lattice_model_conclusion o) (lattice_model_step o) (lattice_model_input o) (lattice_model_reduction o) (lattice_model_specialization o) (lattice_model_application o) (lattice_model_transfer o)
theorem lattice_model_transfer2 (o : Hypotheses) : PureShimura2.LatticeModel.stepGaloisCompatibility :=
  PureShimura2.LatticeModel.Y.field_construction_assembly (bridge_domain_step_input o) (aux_final_consequence o) (bridge_orbit_derived o) (bridge_assembly_bound o) (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (lattice_model_transfer o) (lattice_model_criterion o)
theorem lattice_model_setup (o : Hypotheses) : PureShimura2.LatticeModel.isogenyCompatibleStructures :=
  PureShimura2.LatticeModel.X.isogeny_compatible_of_inputs (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_orbit_derived o)
theorem lattice_model_comparison2 (o : Hypotheses) : PureShimura2.LatticeModel.forwardStepIntegrality :=
  PureShimura2.LatticeModel.X.forward_step_integrality_of_inputs (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_orbit_derived o) (bridge_assembly_bound o) (bridge_assembly_derived o) (lattice_model_result o) (lattice_model_conclusion o) (lattice_model_step o) (lattice_model_input o) (lattice_model_reduction o)
theorem theta_model_input (o : Hypotheses) : PureShimura2.LatticeModel.stepDiscProximity :=
  PureShimura2.LatticeModel.Y.step_disc_proximity_of_inputs (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_level_consequence o) (bridge_orbit_derived o) (lattice_model_specialization o) (bridge_assembly_bound o) (bridge_assembly_derived o) (bridge_assembly_consequence o) (lattice_model_of_abelian_variety o) (lattice_model_intermediate o) (lattice_model_input o) (lattice_model_step o) (bridge_filtration_derived o) (lattice_model_setup o) (lattice_model_basic o) (lattice_model_comparison2 o) (lattice_model_conclusion o) (transfer_across_domain o) (principal_model_bounds o)
theorem theta_setup_reduction (o : Hypotheses) : PureShimura2.LatticeModel.HasModel2 :=
  PureShimura2.LatticeModel.FinalAssembly4.final_statement_of_components (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_orbit_derived o) (lattice_model_estimate o) (lattice_model_input2 o) (lattice_model_intermediate o) (lattice_model_application o) (lattice_model_criterion o) (lattice_model_implication o) (principal_model_input o) (principal_model_bounds o) (transfer_across_domain o) (lattice_domain_input o) (lattice_model_transfer2 o) (theta_model_input o)
theorem bounded_theta_setup_exists (o : Hypotheses) : PureShimura2.LatticeModel.BoundedThetaSetupExists :=
  PureShimura2.LatticeModel.B.inner_frame_apply_eq_matrix_sum (finite_growth_aux o) (lattice_model_base o) (lattice_model_comparison o) (bridge_filtration_derived o)
theorem rational_image_input (o : Hypotheses) : PureShimura2.LatticeModel.ThetaBaseExistence :=
  PureShimura2.LatticeModel.base_proof (bridge_orbit_derived o) (bridge_fiber_input o) (bridge_fiber_aux_input o) (finiteness_branch_input o) (lattice_model_transfer o) (lattice_model_application o)
theorem rational_image_and_height_bound (o : Hypotheses) : PureShimura2.LatticeModel.RationalImageAndCanonicalHeightBound :=
  PureShimura2.LatticeModel.embed2 (lattice_model_transfer o) (lattice_model_specialization o) (lattice_model_application o) (lattice_model_criterion o) (bridge_filtration_derived o)
theorem canonical_height_input (o : Hypotheses) : PureShimura2.LatticeModel.infiniteCosetsOfNonSemisimple :=
  PureShimura2.LatticeModel.parallelogram_law (bridge_orbit_derived o)
theorem lattice_height_reduction (o : Hypotheses) : PureShimura2.LatticeModel.PigeonholeBound :=
  PureShimura2.LatticeModel.B.mem_ideal_of_weightedHomogeneous (finite_growth_aux o) (lattice_model_base o) (lattice_model_comparison o) (bridge_filtration_derived o) (lattice_model_specialization o) (lattice_model_criterion o)
theorem lattice_height_comparison (o : Hypotheses) : PureShimura2.LatticeModel.FrobeniusTwistSemisimple :=
  PureShimura2.LatticeModel.frobenius_twist_separable_of_inputs (canonical_height_input o) (theta_setup_reduction o) (lattice_model_transfer o) (lattice_model_specialization o) (lattice_model_application o) (lattice_model_criterion o) (rational_image_and_height_bound o) (lattice_height_reduction o)
theorem lattice_height_bounds (o : Hypotheses) : PureShimura2.LatticeModel.PigeonholeLatticeCollision :=
  PureShimura2.LatticeModel.B.collision_finiteness_assembled (finite_growth_aux o) (lattice_model_base o) (lattice_model_comparison o) (bridge_filtration_derived o) (lattice_model_specialization o) (lattice_model_criterion o)
theorem lattice_auxiliary_input (o : Hypotheses) : PureShimura2.LatticeModel.FrobeniusComponentsSemisimple :=
  PureShimura2.LatticeModel.gamma_components_separable_of_inputs (lattice_model_transfer o) (bounded_theta_setup_exists o) (lattice_model_specialization o) (rational_image_and_height_bound o) (lattice_height_bounds o)
theorem aux_lattice_consequence (o : Hypotheses) : PureShimura2.LatticeModel.TransportPreservesAdmissible :=
  PureShimura2.LatticeModel.transport_preserves_admissible (energy_valuation_bounds o) (finiteness_input_fact2 o) (aux_generator_bound o) (aux_final_consequence o)
theorem aux_model_consequence (o : Hypotheses) : PureShimura2.LatticeModel.PadicLogarithmGenerator :=
  PureShimura2.LatticeModel.A.hLogNonneg48 (bridge_reduction_bound o)
theorem aux_model_reduction (_o : Hypotheses) : PureShimura2.LatticeModel.FixedVectorsCommuteUnipotent :=
  PureShimura2.LatticeModel.RankBoundsUnderExp.theta_image_tagged_rank
theorem lattice_finiteness_input (o : Hypotheses) : PureShimura2.LatticeModel.AuxiliaryPrimeStatement :=
  PureShimura2.LatticeModel.one_le_Co (lattice_model_transfer o) (bounded_theta_setup_exists o) (lattice_model_specialization o) (rational_image_and_height_bound o) (lattice_height_reduction o) (lattice_auxiliary_input o) (aux_lattice_consequence o) (aux_final_consequence o) (aux_model_consequence o) (aux_model_reduction o) (bridge_orbit_aux_input o)
theorem triple_norm_limit (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.tripleNormLimit :=
  PureShimura2.FiniteGrowthAlgebra.borel_conjugacy_holds
theorem conditional_rational_torsion_bound2 (o : Hypotheses) : PureShimura2.LatticeModel.ConditionalRationalTorsionBound :=
  PureShimura2.BinaryField.tor (triple_norm_limit o) (bridge_orbit_derived o)
theorem lattice_torsion_reduction (_o : Hypotheses) : PureShimura2.LatticeModel.UnipotentGrowthReduction :=
  PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal.curve_point_gives_solution
theorem domain_point_input (_o : Hypotheses) : PureShimura2.LatticeModel.TowerExistenceReduction :=
  PureShimura2.LatticeModel.tower_existence_reduction_holds
theorem galois_action_on_domain_points (_o : Hypotheses) : PureShimura2.LatticeModel.GaloisActionOnDomainPoints :=
  PureShimura2.LatticeModel.galois_action_on_domain_points_holds
theorem lattice_joint_input (o : Hypotheses) : PureShimura2.LatticeModel.AdmissibleTowerExists :=
  domain_point_input o (bridge_orbit_derived o) (galois_action_on_domain_points o)
theorem lattice_comparison_input (_o : Hypotheses) : PureShimura2.LatticeModel.FieldEnlargementBound :=
  PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal.evalRight
theorem duplication_model_input (_o : Hypotheses) : PureShimura2.LatticeModel.GaloisEquivThetaRatios :=
  PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal.norm2
theorem duplication_model_height_lower (_o : Hypotheses) : PureShimura2.LatticeModel.DuplicationModelHeightLowerBound :=
  PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal.low
theorem level_bound_from_inputs (_o : Hypotheses) : PureShimura2.LatticeModel.levelBoundFromInputs :=
  PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal.exists_lattice_representative_of_frobenius_and_kummer
theorem pair_model_input (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.KummerInertiaRootGeneration :=
  PureShimura2.FiniteGrowthAlgebra.tame_twisted_conjugacy_holds
theorem uniform_level_bound (o : Hypotheses) : PureShimura2.LatticeModel.uniformLevelBound :=
  level_bound_from_inputs o (bridge_level_estimate o) (pair_model_input o)
theorem level_model_input (o : Hypotheses) : PureShimura2.LatticeModel.unipotentGrowth :=
  lattice_torsion_reduction o (lattice_joint_input o) (lattice_comparison_input o) (duplication_model_input o) (duplication_model_height_lower o) (uniform_level_bound o)
theorem joint_condition_reduction (_o : Hypotheses) : PureShimura2.LatticeModel.UniversalChartExists :=
  PureShimura2.LatticeModel.AuxiliaryHypothesis.exists_frobenius_power_series_model
theorem additional_joint_input3 (o : Hypotheses) : PureShimura2.LatticeModel.OrderDiscriminantBound :=
  PureShimura2.LatticeModel.Witness.additional_joint_input_proof (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_level_consequence o) (bridge_orbit_derived o) (lattice_model_specialization o) (joint_condition_reduction o) (bridge_assembly_derived o)
theorem lattice_level_reduction (o : Hypotheses) : PureShimura2.LatticeModel.SmallPointChartReduction :=
  PureShimura2.LatticeModel.Witness.weight4 (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_level_consequence o) (bridge_orbit_derived o) (lattice_model_specialization o) (bridge_assembly_consequence o)
theorem imported_model_input (_o : Hypotheses) : PureShimura2.LatticeModel.PrimeSubsetSelection :=
  PureShimura2.LatticeModel.B.exists_homogeneous_form2
theorem imported_model_from_level (o : Hypotheses) : PureShimura2.LatticeModel.FrobeniusStepStatement :=
  PureShimura2.LatticeModel.pass (level_model_input o) (lattice_model_transfer o) (lattice_model_specialization o) (lattice_model_application o) (lattice_model_criterion o) (additional_joint_input3 o) (lattice_level_reduction o) (imported_model_input o)
theorem gamma_orbit_input (_o : Hypotheses) : PureShimura2.LatticeModel.TorusFixesAndRegularElement :=
  PureShimura2.BinaryField.torus_fixing_statement
theorem orbit_model_input (o : Hypotheses) : PureShimura2.LatticeModel.InertiaAutoFixesIntegral :=
  PureShimura2.BinaryField.galois_statement_of_inputs (bridge_orbit_aux_input o)
theorem orbit_model_reduction (_o : Hypotheses) : PureShimura2.LatticeModel.RegularTorusCentralizer :=
  PureShimura2.BinaryField.eq_zero_of_trace_commute
theorem homogeneous_height_comparison (o : Hypotheses) : PureShimura2.LatticeModel.HomogeneousHeightComparison :=
  PureShimura2.LatticeModel.height_bound_of_coordinate_selection (bounded_theta_setup_exists o) (gamma_orbit_input o) (orbit_model_input o) (orbit_model_reduction o)
theorem theta_height_input (o : Hypotheses) : PureShimura2.LatticeModel.ThetaWithPolyHeightExists :=
  PureShimura2.LatticeModel.H.doubleLowerThreshold (bridge_orbit_aux_input o)
theorem theta_height_of_generating_set (o : Hypotheses) : PureShimura2.LatticeModel.ThetaHeightBoundOfGeneratingSet :=
  PureShimura2.LatticeModel.H.den (bridge_orbit_input o) (bridge_orbit_aux_input o)
theorem subalgebra_gradient_input (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.MainPadicAssembly :=
  PureShimura2.TangentSymplecticCorrespondence.Q.ord2 (theta_algebraicity_from_torsion o) (local_expansion_closure o) (lie_domain_transport_by_isomorphism o)
theorem gradient_model_input (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.FrameRigidityStatement :=
  PureShimura2.TangentSymplecticCorrespondence.Q.frameRigidity_of_inputs (adapted_valuation_estimates4 o) (chart_bound_scale o)
theorem equivariant_fiber_lift_exists (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.EquivariantFiberLiftExists :=
  PureShimura2.TangentSymplecticCorrespondence.Q.compatible_family_of_fiber_data (gradient_model_input o) (lie_domain_transport_by_isomorphism o)
theorem gradient_fiber_reduction (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.GroupTranslatesControlled :=
  PureShimura2.TangentSymplecticCorrespondence.Q.groupTranslatesControlled_proof
theorem gradient_factorization_input (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.ChartFillsSpecialLocus :=
  PureShimura2.TangentSymplecticCorrespondence.Q.chartFillsSpecialLocus_of_inputs (n_side_input o) (polynomial_perturbation_bounds o) (equivariant_fiber_lift_exists o)
theorem block_diagonal_factorization2 (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.BlockDiagonalFactorization :=
  PureShimura2.TangentSymplecticCorrespondence.Q.pairing5 (projective_theta_image_invariance2 o) (aux_generator_special_linear o) (local_expansion_product o)
theorem global_positivity_from_one_point (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.GlobalPositivityFromOnePoint :=
  PureShimura2.TangentSymplecticCorrespondence.T.scaled_adjoint_product_nonneg (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_level_consequence o) (bridge_orbit_derived o) (lattice_model_specialization o) (gradient_model_input o)
theorem subalgebra_positivity_input (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.PadicDiscPropagation :=
  PureShimura2.TangentSymplecticCorrespondence.T.mul_le_scaled_pow_add_comm (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_level_consequence o) (bridge_orbit_derived o) (lattice_model_specialization o) (gradient_model_input o) (bridge_assembly_consequence o)
theorem gradient_degree_input (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.ValuationDecayAssembly :=
  PureShimura2.TangentSymplecticCorrespondence.Q.exists_nonzero_control_one_of_inv_ht (local_expansion_product o)
theorem height_submodule_estimate (o : Hypotheses) : PureShimura2.heightSubmodule.AuxiliaryPolynomialExistence4 :=
  PureShimura2.heightSubmodule.Q.exists_weighted_orbit_polynomial (projective_theta_image_invariance2 o)
theorem norm_form_degree_bound (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.ThetaCoordinateCompatibility :=
  PureShimura2.TangentSymplecticCorrespondence.Q.height_degree_relation (projective_theta_image_invariance2 o) (aux_generator_special_linear o) (height_submodule_estimate o) (local_expansion_closure o)
theorem gradient_model_bounds (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.PadicEvaluationProperties :=
  PureShimura2.TangentSymplecticCorrespondence.evaluate4 (bridge_orbit_derived o)
theorem subalgebra_model_input (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.PoincareSeriesConvergence :=
  PureShimura2.TangentSymplecticCorrespondence.T.tensorEval (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_level_consequence o) (bridge_orbit_derived o) (lattice_model_specialization o) (gradient_model_input o) (norm_form_degree_bound o)
theorem gradient_model_comparison (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.LocalExpansionAssembly :=
  PureShimura2.TangentSymplecticCorrespondence.T.joinedRays (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_level_consequence o) (bridge_orbit_derived o) (lattice_model_specialization o)
theorem norm_form_model_input (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.ModularFunctionAlgebraicity :=
  PureShimura2.TangentSymplecticCorrespondence.Q.exists_separating_form (projective_theta_image_invariance2 o) (aux_generator_special_linear o) (height_submodule_estimate o) (algebraic_integer_galois2 o)
theorem norm_form_reduction (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.PowerSeriesSolutionUniqueness :=
  PureShimura2.TangentSymplecticCorrespondence.M.series_lift_unique
theorem norm_form_gradient_input (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.PowerSeriesSolutionExistence :=
  PureShimura2.TangentSymplecticCorrespondence.M.analytic_curve_lift (gradient_model_input o)
theorem gradient_model_reduction (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.PadicSolutionExistence :=
  PureShimura2.TangentSymplecticCorrespondence.local_lift_of_boundedFiberWitnesses (bridge_orbit_derived o)
theorem gradient_model_estimates (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.LinearRelationBound :=
  gradient_model_comparison o (lattice_model_specialization o) (lattice_model_application o) (bridge_fiber_input o) (gradient_model_input o) (norm_form_degree_bound o) (norm_form_model_input o) (norm_form_reduction o) (norm_form_gradient_input o) (gradient_model_reduction o) (gradient_model_bounds o) (global_positivity_from_one_point o) (subalgebra_model_input o)
theorem subalgebra_gradient_bounds (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.PadicValuationDecayBound :=
  gradient_degree_input o (lattice_model_specialization o) (gradient_model_input o) (norm_form_degree_bound o) (gradient_model_bounds o) (global_positivity_from_one_point o) (subalgebra_model_input o) (gradient_model_estimates o) (subalgebra_positivity_input o)
theorem subalgebra_gradient_reduction (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.HeckeValuationAssembly :=
  PureShimura2.TangentSymplecticCorrespondence.Q.hab2
theorem gradient_model_setup (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.HeckeCompatibilityAssembly :=
  PureShimura2.TangentSymplecticCorrespondence.Q.hUpper13 (auxGenerator_auxiliary o) (paired_coordinates_cut_out_by_torsion o) (aux_generator_chart_place_canonical o) (finiteness_aux_gen_consequence o) (finiteness_input_fact2 o)
theorem subalgebra_model_bounds (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.HeckeCompatibilityOfPoints :=
  gradient_model_setup o (gradient_model_input o) (norm_form_degree_bound o) (gradient_model_bounds o) (global_positivity_from_one_point o) (gradient_model_estimates o)
theorem gradient_model_consequence (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.HeckeOrbitValuationBound :=
  subalgebra_gradient_reduction o (lattice_model_specialization o) (gradient_model_input o) (block_diagonal_factorization2 o) (global_positivity_from_one_point o) (subalgebra_positivity_input o) (subalgebra_gradient_bounds o) (subalgebra_model_bounds o)
theorem gradient_factorization_consequence (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.PadicApproximationOfOrbits :=
  PureShimura2.TangentSymplecticCorrespondence.Q.energy_valuation_consequence (energy_valuation_bounds o) (finiteness_input_fact2 o) (algebraic_integer_galois2 o) (local_finiteness_and_translate_lifting o)
theorem second_joint_condition2 (o : Hypotheses) : PureShimura2.LatticeModel.EigenDecomposition :=
  subalgebra_gradient_input o (lattice_model_specialization o) (additional_joint_input3 o) (lattice_model_application o) (gradient_model_input o) (equivariant_fiber_lift_exists o) (gradient_fiber_reduction o) (gradient_factorization_input o) (block_diagonal_factorization2 o) (global_positivity_from_one_point o) (subalgebra_positivity_input o) (subalgebra_gradient_bounds o) (gradient_model_consequence o) (gradient_factorization_consequence o)
theorem lattice_model_core (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.LatticeModel.Core S :=
  ⟨(bridge_filtration_refined o S), ⟨(bridge_framework_consequence o S), ⟨(bridge_assembly_estimate o), ⟨(theta_setup_reduction o), ⟨(lattice_model_transfer o), ⟨(lattice_model_specialization o), ⟨(bounded_theta_setup_exists o), ⟨(rational_image_input o), ⟨(rational_image_and_height_bound o), ⟨(lattice_height_comparison o), ⟨(lattice_finiteness_input o), ⟨(conditional_rational_torsion_bound2 o), ⟨(imported_model_from_level o), ⟨(homogeneous_height_comparison o), ⟨(theta_height_input o), ⟨(gamma_orbit_input o), ⟨(theta_height_of_generating_set o), ⟨(second_joint_condition2 o), ⟨(lattice_model_application o), (aux_final_consequence o)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subalgebra_model_reduction (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.HeckeFinitenessAssembly :=
  PureShimura2.TangentSymplecticCorrespondence.Q.hNonneg6 (projective_theta_image_invariance2 o) (aux_generator_special_linear o)
theorem norm_form_degree_input (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.HeckeCosetFiniteness :=
  PureShimura2.TangentSymplecticCorrespondence.Q.finite_coset_representatives
theorem lattice_split_input (o : Hypotheses) : PureShimura2.LatticeModel.DigitBoundsExist :=
  subalgebra_model_reduction o (norm_form_degree_bound o) (norm_form_degree_input o)
theorem lattice_transport_input (o : Hypotheses) : PureShimura2.LatticeModel.UniformPigeonholeCollision :=
  PureShimura2.LatticeModel.B.main_assembly_of_inputs (finite_growth_aux o) (lattice_model_base o) (lattice_model_comparison o) (bridge_filtration_derived o) (lattice_model_specialization o) (lattice_model_criterion o)
theorem lattice_transport_reduction (o : Hypotheses) : PureShimura2.LatticeModel.DeltaBoundFromSubgroupCounting :=
  PureShimura2.LatticeModel.Reduction16.deltaBound_of_automorphisms (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o) (prelim_reduction_hypothesis o) (prelim_reduction_input o) (lattice_model_transfer o) (lattice_model_specialization o) (rational_image_and_height_bound o) (bridge_orbit_derived o) (lattice_transport_input o) (bounded_theta_setup_exists o) (bridge_orbit_aux_input o)
theorem uniform_auxiliary_prime_generators (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.PadicFrobeniusLift.uniformAuxiliaryPrimeGenerators S :=
  bridge_framework_input o S (lattice_model_core o S) (lattice_split_input o) (lattice_transport_reduction o)
theorem split_data_transport_reduction (_o : Hypotheses) : PureShimura2.LatticeModel.SplitDataTransportReduction :=
  PureShimura2.LatticeModel.contract2
theorem gradient_sampling_input (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.MainTheoremReduction :=
  PureShimura2.TangentSymplecticCorrespondence.Db.reduction_of_inputs (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_level_consequence o)
theorem rank_embeddings_from_sampling (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.RankEmbeddingsFromSampling :=
  PureShimura2.LatticeModel.Reduction25.reduction_lemma (bridge_transfer_bound o)
theorem rank_embedding_input (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.AdaptedChartExistence :=
  PureShimura2.TangentSymplecticCorrespondence.Q.adapted_chart_exists (triple_norm_limit o)
theorem gradient_auxiliary_input (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.WeightSupportKernelCharacterization :=
  PureShimura2.TangentSymplecticCorrespondence.Q.adapted_chart_statement_of_inputs (n_side_input o) (polynomial_perturbation_bounds o)
theorem gradient_auxiliary_reduction (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.ZariskiDenseSupportTransfer :=
  PureShimura2.TangentSymplecticCorrespondence.Q.polynomial_vanishing_compatLocus
theorem subalgebra_sampling_input (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.GaloisConjugateCurveStability :=
  PureShimura2.TangentSymplecticCorrespondence.M.galois_conjugate_curve_stability (gradient_model_input o) (norm_form_model_input o) (local_expansion_closure o) (aux_generator_base_input o)
theorem gradient_scheme_input (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.TangentSymplecticCorrespondence.GaloisStableSpecialFiber S :=
  PureShimura2.TangentSymplecticCorrespondence.GradientModel.galois_orbit_assembly (S := S) (galois_transport_of_lie_domains o) (aux_generator_bound o) (aux_final_consequence o) (theta_algebraicity_from_torsion o) (local_expansion_closure o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o) (local_finiteness_and_translate_lifting o) (theta_height_input o) (gradient_model_input o) (equivariant_fiber_lift_exists o) (gradient_factorization_input o) (rank_embedding_input o) (gradient_auxiliary_input o) (gradient_auxiliary_reduction o) (subalgebra_sampling_input o)
theorem subalgebra_model_consequence (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.BoundedFieldExtensionReduction :=
  PureShimura2.TangentSymplecticCorrespondence.GradientModel.affineHeight2 (n_side_input o)
theorem geometric_stabilizer_input (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.AnnihilatingPolyAssembly S :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.homogenized_relation_assembly (S := S) (projective_theta_image_invariance2 o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o)
theorem z_duplication_height_lower_bound (o : Hypotheses) : PureShimura2.Z.DuplicationModelHeightLowerBound :=
  PureShimura2.Z.everyAtom.low (projective_theta_image_invariance2 o) (chart_bound_scale o) (side_factor_family o)
theorem height_final_input (o : Hypotheses) : PureShimura2.H.ThetaRatioExponentialBounds :=
  PureShimura2.Z.everyAtom.theta_size_bound (projective_theta_image_invariance2 o) (chart_bound_scale o) (side_factor_family o)
theorem geometric_stabilizer_reduction (_o : Hypotheses) : PureShimura2.GeometricPointStabilizers.PerturbedGridNonvanishing :=
  PureShimura2.GeometricPointStabilizers.HasBoundedProjectiveCoords.exists_bounded_coeffs_det_ne_zero
theorem point_stabilizer_common_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.uniformPointStabilizerBound :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.uniform_point_stabilizer_bound (height_bridge_frame_statement o)
theorem scheme_stabilizer_input (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.SeparatingFormsExist2 S :=
  PureShimura2.GeometricPointStabilizers.bigN.combinedTensor (S := S) (base_frame_input o) (adapted_polynomial_basis2 o) (finiteness_branch_statement o) (quadratic_projection_bound o) (chart_bound_scale o) (defining_matrix_height_bound3 o) (projective_theta_image_invariance2 o) (z_duplication_height_lower_bound o) (height_final_input o) (geometric_stabilizer_reduction o) (point_stabilizer_common_input o)
theorem geometric_stabilizer_base (_o : Hypotheses) : PureShimura2.GeometricPointStabilizers.HomogeneousEliminationBound :=
  PureShimura2.GeometricPointStabilizers.ZeroEstimates2.hTelescoping
theorem periodic_set_scheme_input (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.AlgebraicIdempotentExists.ThetaComparisonAssembly S :=
  PureShimura2.AlgebraicIdempotentExists.Q.scheme_bounds_of_theta_comparison (S := S) (chart_bound_scale o)
theorem pow_div_base (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.boundedIntegralityClosure :=
  PureShimura2.W.BoundedIntegralClosure.bounded_integrality_closure
theorem eventual_periodicity_reduction (_o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.GaloisStableDenominatorBound :=
  PureShimura2.AlgebraicIdempotentExists.Q.bound_of_equivariant_integral
theorem theta_comparison_of_degree_bounds (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.thetaComparisonOfDegreeBounds :=
  PureShimura2.AlgebraicIdempotentExists.Q.seq2 (chart_bound_scale o) (polynomial_perturbation_bounds o) (eventual_periodicity_reduction o)
theorem periodic_set_atom_input (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.FaithfulEmbeddingsFromColumns :=
  PureShimura2.AlgebraicIdempotentExists.Q.pull (lie_comparison o) (lie_domain_fact o) (chart_bound_scale o)
theorem uniform_valuation_bounds_from_core (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.uniformFromCore :=
  ZilberPinkReduction.finiteness_consequence_of_top (chart_bound_scale o)
theorem model_valuation_lower_bound (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.ModelChartReductionBridge :=
  PureShimura2.ModelValuationsAndHeights.ModelChartBridge.model_chart_reduction_bridge_holds (lie_comparison o) (lie_domain_fact o) (chart_bound_scale o)
theorem adic_lift_extension (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.QuadraticFieldExtensionBound :=
  PureShimura2.SubdataAndModularForms.A.fourPermutations
theorem weight_basis_eigen_relation (o : Hypotheses) : PureShimura2.ModularFunctionBounds.BoundedThetaSetupExists :=
  (PureShimura2.WellFormed.inner_frame_apply_eq_matrix_sum (adic_lift_extension o)).1
theorem side_family_kernel_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.ModelDimensionFormula :=
  PureShimura2.SubdataAndModularForms.A.model_dimension_formula (projective_theta_image_invariance2 o) (chart_bound_scale o)
theorem numerical_bounds3 (o : Hypotheses) : PureShimura2.SubdataAndModularForms.NumericalBounds :=
  PureShimura2.GrowthHypothesis.discriminant_estimates_le_bound (side_family_kernel_input o)
theorem bounded_integral_kernel_statement (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.boundedIntegralKernelStatement :=
  PureShimura2.SubdataAndModularForms.bounded_integral_kernel2
theorem pow_div_numerical_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.cellCoverAssembly :=
  PureShimura2.SubdataAndModularForms.U.cell_cover_statement_holds (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o)
theorem pow_div_numerical_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.logGapApproximation :=
  PureShimura2.SubdataAndModularForms.log_gap_approximation
theorem model_height_descent_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.cellCoverExists :=
  pow_div_numerical_input o (numerical_bounds3 o) (pow_div_numerical_reduction o)
theorem linear_descent_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.cellEigenspaceBounds :=
  PureShimura2.SubdataAndModularForms.U.cell_eigenspace_bounds
theorem model_height_of_linear_descent (o : Hypotheses) : PureShimura2.SubdataAndModularForms.BoundTransferStatement :=
  PureShimura2.SubdataAndModularForms.H.subgroup_bound_of_coset_cover (linear_descent_reduction o)
theorem pow_div_model_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.ProductLowerBound :=
  PureShimura2.SubdataAndModularForms.bounded_frac_span_generators2
theorem pow_div_model_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.finiteCover :=
  PureShimura2.EntrywiseAnalyticAt.G.I.finite_cusp_cover_of_inputs (finitely_generated_base o) (polynomial_perturbation_bounds o) (chart_bound_scale o) (weight_basis_eigen_relation o) (numerical_bounds3 o) (bounded_integral_kernel_statement o) (model_height_descent_input o) (linear_descent_reduction o) (model_height_of_linear_descent o) (pow_div_model_reduction o)
theorem weight_basis_independent (o : Hypotheses) : PureShimura2.ModularFunctionBounds.LinearProjectiveEmbedding :=
  PureShimura2.ModularFunctionBounds.GradedRelations.mul_le_E_one (finitely_generated_base o) (bounded_representatives o) (local_height_bound_from_regularity2 o) (local_expansion_closure_lemma2 o) (ratio_integrality_input o) (polynomial_perturbation_bounds o) (local_expansion_valuation o)
theorem z_adapted_profile_scheme (o : Hypotheses) : PureShimura2.Z.AdaptedProfileScheme :=
  PureShimura2.Z.Lattice5.rankStructure (projective_theta_image_invariance2 o)
theorem adapted_profile_scheme (o : Hypotheses) : PureShimura2.SubdataAndModularForms.J.AdaptedProfileScheme :=
  PureShimura2.SubdataAndModularForms.J.rankStructure (z_adapted_profile_scheme o)
theorem aux_lie_frame_input (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.hadamardDivisionGrowth :=
  PureShimura2.SubdataAndModularForms.hadamard_division_growth
theorem pow_div_auxiliary_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.vanishingFunctionFromDivision :=
  PureShimura2.SubdataAndModularForms.ChartAmalgamation.vanishing_order_statement_holds
theorem pow_div_auxiliary_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.growthFunctionVanishingOnZeros :=
  pow_div_auxiliary_reduction o (aux_lie_frame_input o)
theorem pow_div_profile_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.poincareSeriesConverges :=
  PureShimura2.SubdataAndModularForms.BoundedReductionData.poincare_series_statement_holds (projective_theta_image_invariance2 o) (chart_bound_scale o)
theorem pow_div_chart_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.DerivationFromBoundedRelations :=
  PureShimura2.SubdataAndModularForms.J.jets (n_side_input o) (domain_automorphism_properties o) (lie_comparison o) (lie_domain_fact o) (analytic_frame_coordinates o) (canonical_heights_finiteness o) (projective_theta_image_invariance2 o) (chart_bound_scale o) (defining_matrix_height_bound3 o) (side_factor_family o) (finitely_generated_from_family o) (adapted_profile_scheme o) (aux_generator_input_fact o) (aux_lie_frame_input o) (finitely_generated_base o) (pow_div_auxiliary_input o) (pow_div_profile_input o)
theorem pow_div_local_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.holomorphicQuotientIsModular :=
  PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity.modular_form_division_statement (projective_theta_image_invariance2 o) (chart_bound_scale o) (height_auxiliary_statement o)
theorem scaled_chart_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.dimensionSquareBoundAssembly :=
  PureShimura2.SubdataAndModularForms.J.zero_count_dimension_bound (n_side_input o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (projective_theta_image_invariance2 o) (side_factor_family o) (entrywise_analytic_embedding_criterion o) (finitely_generated_from_family o) (jacobian_transfer o)
theorem adic_lift_paired_flag_transfer (o : Hypotheses) : PureShimura2.SubdataAndModularForms.HasPairedFlagTransfer :=
  PureShimura2.SubdataAndModularForms.A.translateWitt (projective_theta_image_invariance2 o) (chart_bound_scale o)
theorem local_charts_of_scaled_bounds2 (o : Hypotheses) : PureShimura2.SubdataAndModularForms.RankStatement :=
  PureShimura2.GrowthHypothesis.localCharts_of_scaled_bounds (side_family_kernel_input o)
theorem scaled_chart_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.EmbeddingConjugacy :=
  PureShimura2.SubdataAndModularForms.A.block_reduction
theorem local_chart_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.nearbyFixedPointAssembly :=
  PureShimura2.SubdataAndModularForms.U.core_statement_holds
theorem pow_div_chart_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.cellRespectsInvolutions :=
  PureShimura2.SubdataAndModularForms.U.cell_fixing_statement_holds
theorem pow_div_analytic_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.nearbyBoundedFixedPoint :=
  local_chart_reduction o (numerical_bounds3 o) (model_height_descent_input o) (pow_div_chart_reduction o)
theorem analytic_bound_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.quotientDecayAssembly :=
  PureShimura2.SubdataAndModularForms.H.exists_scaled_trace_projection_of_inputs
theorem real_tail_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.periodicDecayBound :=
  PureShimura2.SubdataAndModularForms.periodic_decay_bound
theorem effective_real_tail_bounds (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.effectiveRealTailBounds :=
  PureShimura2.SubdataAndModularForms.H.upperRay
theorem bounded_quotient_family (o : Hypotheses) : PureShimura2.SubdataAndModularForms.boundedQuotientFamily :=
  analytic_bound_reduction o (adic_lift_paired_flag_transfer o) (model_height_descent_input o) (pow_div_chart_reduction o) (linear_descent_reduction o) (real_tail_reduction o) (effective_real_tail_bounds o)
theorem quotient_family_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.genericPairAssembly :=
  PureShimura2.SubdataAndModularForms.E.auxNode
theorem pow_div_quotient_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.HeightFiniteness :=
  PureShimura2.SubdataAndModularForms.reduction_minima_of_basis (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o)
theorem pow_div_quotient_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.contractionFromAdmissibility :=
  PureShimura2.SubdataAndModularForms.E.center2
theorem pow_div_family_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.AdmissibilityAlongDisc :=
  PureShimura2.SubdataAndModularForms.admissibility_along_disc2
theorem pow_div_family_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.isotropicDecay :=
  pow_div_quotient_reduction o (adic_lift_extension o) (pow_div_family_reduction o)
theorem pow_div_bound_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.boundedUnitGenerators :=
  PureShimura2.BinaryField.exists_level_separating_family
theorem is_generic_pair (o : Hypotheses) : PureShimura2.W.IsGenericPair :=
  quotient_family_reduction o (adic_lift_paired_flag_transfer o) (side_family_kernel_input o) (adic_lift_extension o) (numerical_bounds3 o) (local_charts_of_scaled_bounds2 o) (pow_div_quotient_input o) (pow_div_family_input o) (pow_div_bound_reduction o)
theorem auxiliary_chart_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.peakFunctionAssembly :=
  PureShimura2.SubdataAndModularForms.peak_function_assembly_holds (projective_theta_image_invariance2 o) (chart_bound_scale o)
theorem auxiliary_chart_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.kernelSumAssembly :=
  PureShimura2.SubdataAndModularForms.kernel_sum_assembly
theorem uniform_chart_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.latticePointPackingBound :=
  PureShimura2.SubdataAndModularForms.lattice_packing_bound2
theorem uniform_auxiliary_chart_bounds (o : Hypotheses) : PureShimura2.SubdataAndModularForms.uniformAuxiliaryChartBounds :=
  auxiliary_chart_reduction o (side_family_kernel_input o) (numerical_bounds3 o) (uniform_chart_reduction o)
theorem analytic_cover_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.boundedBasisAndDisplacement :=
  PureShimura2.SubdataAndModularForms.bounded_basis_and_displacement_holds
theorem analytic_cover_data (o : Hypotheses) : PureShimura2.SubdataAndModularForms.LocalApproximation :=
  auxiliary_chart_input o (side_family_kernel_input o) (numerical_bounds3 o) (uniform_auxiliary_chart_bounds o) (analytic_cover_reduction o)
theorem small_point_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.pointCountingAssembly :=
  PureShimura2.SubdataAndModularForms.U.of_impl
theorem small_point_gap_and_counting (o : Hypotheses) : PureShimura2.SubdataAndModularForms.SmallPointGapAndCounting :=
  small_point_reduction o (numerical_bounds3 o) (analytic_cover_reduction o)
theorem coordinate_dependence_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.formDimensionSquareBound :=
  scaled_chart_input o (adic_lift_paired_flag_transfer o) (side_family_kernel_input o) (adic_lift_extension o) (numerical_bounds3 o) (local_charts_of_scaled_bounds2 o) (scaled_chart_reduction o) (pow_div_analytic_input o) (bounded_quotient_family o) (is_generic_pair o) (analytic_cover_data o) (small_point_gap_and_counting o)
theorem estimates_lower_branch (_o : Hypotheses) : PureShimura2.E.GlobalSections2 :=
  PureShimura2.E.projective_height_properties
theorem coordinate_dependence_transfer (o : Hypotheses) : PureShimura2.SubdataAndModularForms.coordinateDependenceTransfer :=
  PureShimura2.SubdataAndModularForms.J.dim (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (projective_theta_image_invariance2 o) (chart_bound_scale o) (height_submodule_estimate o) (finitely_generated_base o) (pow_div_model_input o) (weight_basis_independent o) (pow_div_chart_input o) (coordinate_dependence_input o) (estimates_lower_branch o)
theorem adic_lift_uniqueness (o : Hypotheses) : PureShimura2.SubdataAndModularForms.QuotientGrowthBound :=
  PureShimura2.SubdataAndModularForms.H.boundedCoannihilator (chart_bound_scale o) (defining_matrix_height_bound3 o) (finitely_generated_from_family o) (numerical_bounds3 o)
theorem bounded_section_span (o : Hypotheses) : PureShimura2.SubdataAndModularForms.boundedSectionSpan :=
  PureShimura2.SubdataAndModularForms.J.copyIndex (n_side_input o) (lie_comparison o) (lie_domain_fact o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (projective_theta_image_invariance2 o) (chart_bound_scale o) (finitely_generated_base o) (pow_div_model_input o) (weight_basis_independent o) (pow_div_chart_input o) (pow_div_local_input o) (coordinate_dependence_transfer o) (adic_lift_uniqueness o)
theorem auxiliary_norm_comparison (o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.invariantSubspaceClosed :=
  PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex.congruence_invariant_ideal_of_inputs (finitely_generated_base o) (theta_algebraicity_from_torsion o) (prime_filtration_family_exists o) (canonical_heights_finiteness o) (local_finiteness_and_translate_lifting o) (finiteness_input_fact2 o) (bounded_symplectic_diagonalization3 o)
theorem valuation_atom_input (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.everyAtom.Package :=
  ⟨(projective_theta_image_invariance2 o), (chart_bound_scale o), (defining_matrix_height_bound3 o), (finitely_generated_from_family o), (polynomial_perturbation_bounds o), (preliminary_consequence_input o), (prelim_auxiliary_hypothesis o), (auxiliary_norm_comparison o), (estimates_upper_branch o)⟩
theorem bounded_point_vanishing_criterion (o : Hypotheses) : PureShimura2.SubdataAndModularForms.boundedPointVanishingCriterion :=
  PureShimura2.ModelValuationsAndHeights.everyAtom.growthBound_scale (valuation_atom_input o) (analytic_cover_reduction o)
theorem div_mul_le_base2 (_o : Hypotheses) : PureShimura2.ModularFunctionBounds.boundedHeightBasisOfInputs :=
  PureShimura2.ModularFunctionBounds.GradedRelations.liftWittFamily
theorem div_mul_le_input (o : Hypotheses) : PureShimura2.ModularFunctionBounds.subdatumConstruction :=
  PureShimura2.ModularFunctionBounds.SameWeightHeightLe.hStepBound19 (polynomial_perturbation_bounds o) (bounded_symplectic_diagonalization3 o) (analytic_cover_reduction o) (bounded_integral_kernel_statement o) (small_point_gap_and_counting o) (pow_div_analytic_input o)
theorem div_mul_le_model_input (o : Hypotheses) : PureShimura2.ModularFunctionBounds.automorphyFactorPullback :=
  PureShimura2.ModularFunctionBounds.logDisc.adic_lift_theorem (projective_theta_image_invariance2 o) (side_family_kernel_input o) (weight_basis_eigen_relation o)
theorem div_mul_le_fiber_input (o : Hypotheses) : PureShimura2.ModularFunctionBounds.approximableRestriction :=
  PureShimura2.ModularFunctionBounds.logDisc.uniform_bound_assembly (analytic_cover_reduction o) (bounded_integral_kernel_statement o) (pow_div_analytic_input o)
theorem galois_weight_descent (o : Hypotheses) : PureShimura2.SubdataAndModularForms.FrobeniusChoiceStatement :=
  PureShimura2.SubdataAndModularForms.T.zeroShift (atypical_branch o)
theorem fiber_factorization (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.AuxiliaryPolynomialExistence4 :=
  PureShimura2.SubdataAndModularForms.fiber_factorization_holds
theorem binary_polynomial_degree_bound (_o : Hypotheses) : PureShimura2.BinaryPolynomial2.WeylCompleteReducibility :=
  PureShimura2.BinaryPolynomial2.W.weylElement
theorem div_mul_global_positivity (o : Hypotheses) : PureShimura2.ModularFunctionBounds.GlobalPositivityFromOnePoint :=
  PureShimura2.LT.A.Poly2.scaled_adjoint_product_nonneg (binary_polynomial_degree_bound o)
theorem div_mul_positivity_input (o : Hypotheses) : PureShimura2.ModularFunctionBounds.BoundedCenterConfiguration :=
  PureShimura2.ModularFunctionBounds.GaloisTransferData.reduction_framework_holds (numerical_bounds3 o) (pow_div_bound_reduction o)
theorem residue_basis_input (o : Hypotheses) : PureShimura2.ModularFunctionBounds.linearGrowth :=
  PureShimura2.ModularFunctionBounds.ScalarDescent.channelSide (pow_div_bound_reduction o) (div_mul_positivity_input o)
theorem residue_basis_reduction (_o : Hypotheses) : PureShimura2.ModularFunctionBounds.boundedResidueOfInputs :=
  PureShimura2.ModularFunctionBounds.SubmoduleModel.exists_int_lift_of_reduction
theorem bounded_residue_basis_degree (o : Hypotheses) : PureShimura2.ModularFunctionBounds.BoundedResidueBasisDegree :=
  residue_basis_reduction o (adic_lift_extension o) (numerical_bounds3 o) (analytic_cover_reduction o) (bounded_integral_kernel_statement o) (pow_div_analytic_input o) (weight_basis_eigen_relation o)
theorem div_mul_degree_input (o : Hypotheses) : PureShimura2.ModularFunctionBounds.rankDropBound :=
  PureShimura2.ModularFunctionBounds.ProjectionRank.rank_gap_of_global_positivity (div_mul_global_positivity o)
theorem div_mul_degree_reduction (_o : Hypotheses) : PureShimura2.ModularFunctionBounds.ClassificationStatement :=
  PureShimura2.ModularFunctionBounds.ComplexStructure.bounded_equiv_of_indep_specialization
theorem div_mul_residue_input (o : Hypotheses) : PureShimura2.ModularFunctionBounds.symplecticPeriodRealization :=
  PureShimura2.ModularFunctionBounds.exists_bounded_choice (fiber_factorization o)
theorem finiteness_branch_input3 (o : Hypotheses) : PureShimura2.CommutantLifting.UniformConjugatorBound :=
  PureShimura2.CommutantLifting.main_of_positivity_and_subdatum (div_mul_global_positivity o) (div_mul_le_input o)
theorem div_mul_model_bounds (o : Hypotheses) : PureShimura2.ModularFunctionBounds.boundedFieldConstruction :=
  PureShimura2.ModularFunctionBounds.WeightProof.symplecticPeriodLift_holds (weight_basis_eigen_relation o) (fiber_factorization o) (div_mul_global_positivity o) (residue_basis_input o) (bounded_residue_basis_degree o) (div_mul_degree_input o) (div_mul_degree_reduction o) (div_mul_residue_input o) (div_mul_positivity_input o) (finiteness_branch_input3 o)
theorem pow_div_descent_input (o : Hypotheses) : PureShimura2.SubdataAndModularForms.jacobianIdentity :=
  PureShimura2.SubdataAndModularForms.R.canonical_height_bound_proof (side_family_kernel_input o)
theorem adic_lift_continuation (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.ComplexStructureAlgebraicBound :=
  PureShimura2.SubdataAndModularForms.complex_structure_algebraic_bound
theorem fixed_point_approx_assembly (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.fixedPointApproxAssembly :=
  PureShimura2.SubdataAndModularForms.U.kernel_basis_statement_holds
theorem characterization_statement (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.CharacterizationStatement :=
  PureShimura2.GrowthHypothesis.hPrimeCase
theorem fixed_point_rational_approx (o : Hypotheses) : PureShimura2.SubdataAndModularForms.fixedPointRationalApprox :=
  fixed_point_approx_assembly o (numerical_bounds3 o) (analytic_cover_reduction o) (bounded_integral_kernel_statement o) (characterization_statement o)
theorem jacobian_power_representation (o : Hypotheses) : PureShimura2.ModularFunctionBounds.jacobianPowerRepresentation2 :=
  PureShimura2.SubdataAndModularForms.R.weight_basis_from_core_statements (side_family_kernel_input o) (preliminary_consequence_input o) (numerical_bounds3 o) (analytic_cover_reduction o) (bounded_integral_kernel_statement o) (adic_lift_continuation o) (pow_div_analytic_input o) (fixed_point_rational_approx o)
theorem box_column_height_assembly (o : Hypotheses) : PureShimura2.SubdataAndModularForms.BoxColumnHeightAssembly :=
  PureShimura2.SubdataAndModularForms.R.reduction_chain (side_family_kernel_input o) (preliminary_consequence_input o)
theorem period_map_properties_assembly (o : Hypotheses) : PureShimura2.SubdataAndModularForms.PeriodMapPropertiesAssembly :=
  PureShimura2.SubdataAndModularForms.R.torsion_branch_assembly (side_family_kernel_input o)
theorem period_map_properties (o : Hypotheses) : PureShimura2.SubdataAndModularForms.PeriodMapProperties :=
  period_map_properties_assembly o (preliminary_consequence_input o) (numerical_bounds3 o) (analytic_cover_reduction o) (bounded_integral_kernel_statement o)
theorem box_column_height_bound (o : Hypotheses) : PureShimura2.SubdataAndModularForms.BoxColumnHeightBound :=
  box_column_height_assembly o (numerical_bounds3 o) (analytic_cover_reduction o) (bounded_integral_kernel_statement o) (pow_div_analytic_input o) (fixed_point_rational_approx o) (adic_lift_continuation o) (period_map_properties o)
theorem theta_ratio_bound_of_inputs (_o : Hypotheses) : PureShimura2.ModularFunctionBounds.thetaRatioBoundOfInputs :=
  PureShimura2.SubdataAndModularForms.R.weight_basis_assembly
theorem theta_height_from_commuting_matrices (o : Hypotheses) : PureShimura2.SubdataAndModularForms.thetaHeightFromCommutingMatrices :=
  PureShimura2.SubdataAndModularForms.T.endomorphism_bound_assembly (atypical_branch o) (preliminary_consequence_input o) (atypical_reduction o) (uniform_height_or_subspace2 o)
theorem linear_descent_assembly (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.LinearDescentAssembly :=
  PureShimura2.SubdataAndModularForms.T.first_joint_of_inputs
theorem bounded_coordinate_witness (o : Hypotheses) : PureShimura2.SubdataAndModularForms.boundedCoordinateWitness :=
  PureShimura2.SubdataAndModularForms.T.exceptionRateNNReal (atypical_branch o)
theorem polynomial_matrix_square_root (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.polynomialMatrixSquareRoot :=
  PureShimura2.SubdataAndModularForms.PolynomialMatrixSquareRoots.exists_polynomial_square_root_matrix
theorem linear_descent_of_trivial_fiber (o : Hypotheses) : PureShimura2.SubdataAndModularForms.LinearDescentOfTrivialTorsionFiber :=
  linear_descent_assembly o (bounded_coordinate_witness o) (polynomial_matrix_square_root o)
theorem div_mul_integrality_input (o : Hypotheses) : PureShimura2.ModularFunctionBounds.thetaRatioHeightBound :=
  theta_ratio_bound_of_inputs o (analytic_cover_reduction o) (period_map_properties o) (theta_height_from_commuting_matrices o) (linear_descent_of_trivial_fiber o)
theorem adic_lift_analyticity (o : Hypotheses) : PureShimura2.SubdataAndModularForms.CongruenceLiftOfLevel :=
  PureShimura2.SubdataAndModularForms.R.hComparison7 (preliminary_consequence_input o) (analytic_cover_reduction o) (pow_div_analytic_input o)
theorem bounded_integrality_polynomial2 (o : Hypotheses) : PureShimura2.SubdataAndModularForms.BoundedPolynomialForIntegrality :=
  PureShimura2.SubdataAndModularForms.U.pow_bound_le_counting_bound (atypical_branch o) (preliminary_consequence_input o) (adapted_polynomial_basis2 o) (finiteness_branch_statement o) (adic_lift_analyticity o)
theorem weight_basis_rational (o : Hypotheses) : PureShimura2.ModularFunctionBounds.ProjectiveEmbeddingFromForms :=
  PureShimura2.ModularFunctionBounds.GradedRelations.projectiveEmbeddingFromForms_holds (finitely_generated_base o) (bounded_representatives o) (local_height_bound_from_regularity2 o) (local_expansion_closure_lemma2 o) (ratio_integrality_input o) (polynomial_perturbation_bounds o)
theorem theta_algebraicity_statement (o : Hypotheses) : PureShimura2.SubdataAndModularForms.U.thetaAlgebraicityStatement :=
  PureShimura2.SubdataAndModularForms.U.main_assembly5 (atypical_branch o) (preliminary_consequence_input o) (scheme_setting_applied o) (polynomial_perturbation_bounds o) (model_valuation_lower_bound o) (galois_weight_descent o) (adic_lift_analyticity o) (bounded_integrality_polynomial2 o) (weight_basis_rational o) (coordinate_dependence_transfer o) (pow_div_model_input o) (adic_lift_uniqueness o)
theorem chart_volume_assembly (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.chartVolumeAssembly :=
  PureShimura2.SubdataAndModularForms.chartVolumeAssembly_holds
theorem w_model_input (o : Hypotheses) : PureShimura2.W.LipschitzNormBound :=
  chart_volume_assembly o (side_family_kernel_input o) (numerical_bounds3 o) (local_charts_of_scaled_bounds2 o)
theorem div_mul_v_input (o : Hypotheses) : PureShimura2.ModularFunctionBounds.V.NonvanishingNeighborhoodExists :=
  PureShimura2.ModularFunctionBounds.V.nonvanishingNeighborhood_holds (projective_theta_image_invariance2 o) (polynomial_perturbation_bounds o) (side_family_kernel_input o) (numerical_bounds3 o) (pow_div_analytic_input o) (small_point_gap_and_counting o) (bounded_quotient_family o) (w_model_input o) (analytic_cover_data o)
theorem vanishing_at_small_points_criterion (o : Hypotheses) : PureShimura2.SubdataAndModularForms.vanishingAtSmallPointsCriterion :=
  PureShimura2.ModularFunctionBounds.V.bounded_from_nonvanishing (div_mul_v_input o) (fixed_point_rational_approx o)
theorem uniform_degree_bound_statement (o : Hypotheses) : PureShimura2.SubdataAndModularForms.U.uniformDegreeBoundStatement :=
  PureShimura2.SubdataAndModularForms.IsFreeSeparatingTheta.transportModel (atypical_assembly o) (aux_index_holds o) (polynomial_perturbation_bounds o) (projective_theta_image_invariance2 o) (degree_height_comparison o) (galois_weight_descent o) (bounded_coordinate_witness o) (adic_lift_analyticity o) (bounded_integrality_polynomial2 o) (theta_algebraicity_statement o) (coordinate_dependence_transfer o) (pow_div_local_input o) (vanishing_at_small_points_criterion o)
theorem adapted_valuation_estimates2 (o : Hypotheses) : PureShimura2.ModularFunctionBounds.GradedRelations.AdaptedValuationEstimates :=
  PureShimura2.ModularFunctionBounds.GradedRelations.relfinrank_bounds_of_orbit_card (adic_lift_extension o) (weight_basis_eigen_relation o) (small_point_gap_and_counting o) (pow_div_analytic_input o) (div_mul_positivity_input o)
theorem two_constant_disk_estimate (_o : Hypotheses) : PureShimura2.ModularFunctionBounds.TwoConstantDiskEstimate :=
  PureShimura2.ModularFunctionBounds.degree_blockSum_ge
theorem domain_model_transition_and_lift (_o : Hypotheses) : PureShimura2.ModularFunctionBounds.DomainModelTransitionAndLift :=
  PureShimura2.ModularFunctionBounds.GaloisTransferData.hEqOn
theorem div_mul_valuation_input (o : Hypotheses) : PureShimura2.ModularFunctionBounds.pointNormComparison :=
  PureShimura2.ModularFunctionBounds.maxComparison_of_inputs (adic_lift_paired_flag_transfer o) (side_family_kernel_input o) (scaled_chart_reduction o) (is_generic_pair o) (div_mul_positivity_input o) (domain_model_transition_and_lift o)
theorem div_mul_estimate_input (o : Hypotheses) : PureShimura2.ModularFunctionBounds.LargeWeightMultiplierExists :=
  PureShimura2.ModularFunctionBounds.V.hEquivEstimate (projective_theta_image_invariance2 o) (side_family_kernel_input o) (numerical_bounds3 o) (local_charts_of_scaled_bounds2 o) (two_constant_disk_estimate o) (pow_div_analytic_input o) (small_point_gap_and_counting o) (bounded_quotient_family o) (w_model_input o) (analytic_cover_data o) (div_mul_valuation_input o) (div_mul_positivity_input o)
theorem product_approx_of_approx (_o : Hypotheses) : PureShimura2.ModularFunctionBounds.productApproxOfApprox :=
  PureShimura2.ModularFunctionBounds.large_degree_of_universal_and_quotient
theorem pow_div_height_bounds (o : Hypotheses) : PureShimura2.SubdataAndModularForms.pairReduction :=
  PureShimura2.ModelValuationsAndHeights.everyAtom.orbit_cover (valuation_atom_input o) (analytic_cover_reduction o)
theorem pow_div_height_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.LocalIntegrality2 :=
  PureShimura2.SubdataAndModularForms.separately_near_holo_approx
theorem lift_statement (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.liftStatement :=
  PureShimura2.SubdataAndModularForms.invariant_measure_exists_of_closed
theorem twisted_fiber_reduction (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.kernelIntegralAssembly :=
  PureShimura2.SubdataAndModularForms.kernel_integral_assembly_holds
theorem twisted_fiber_of_height_bounds (o : Hypotheses) : PureShimura2.SubdataAndModularForms.TwistedTorsionFiberOfHeightBounds :=
  twisted_fiber_reduction o (side_family_kernel_input o) (adic_lift_extension o) (numerical_bounds3 o) (uniform_chart_reduction o)
theorem fiber_degree_constancy (o : Hypotheses) : PureShimura2.SubdataAndModularForms.FiberDegreeConstancy :=
  PureShimura2.HolomorphicDomainCharts.proj (projective_theta_image_invariance2 o) (chart_bound_scale o) (adic_lift_paired_flag_transfer o) (side_family_kernel_input o) (adic_lift_extension o) (numerical_bounds3 o) (local_charts_of_scaled_bounds2 o) (lift_statement o) (twisted_fiber_of_height_bounds o)
theorem w_fiber_input (o : Hypotheses) : PureShimura2.W.UniformApproximationBound2 :=
  PureShimura2.HolomorphicDomainCharts.uniform_approximation_bound (projective_theta_image_invariance2 o) (adic_lift_paired_flag_transfer o) (side_family_kernel_input o) (adic_lift_extension o) (numerical_bounds3 o) (local_charts_of_scaled_bounds2 o) (pow_div_height_reduction o) (fiber_degree_constancy o)
theorem approx_by_modular_form (o : Hypotheses) : PureShimura2.ModularFunctionBounds.approxByModularForm :=
  PureShimura2.ModularFunctionBounds.Std.standard_statement (projective_theta_image_invariance2 o) (adic_lift_paired_flag_transfer o) (side_family_kernel_input o) (adic_lift_extension o) (numerical_bounds3 o) (scaled_chart_reduction o) (weight_basis_eigen_relation o) (pow_div_height_bounds o) (fixed_point_rational_approx o) (w_fiber_input o) (div_mul_positivity_input o)
theorem product_approx_exp_decay (o : Hypotheses) : PureShimura2.ModularFunctionBounds.productApproxExpDecay :=
  product_approx_of_approx o (approx_by_modular_form o) (bounded_quotient_family o)
theorem zilber_pink (_o : Hypotheses) : PureShimura2.ModularFunctionBounds.ZilberPink3 :=
  PureShimura2.ModularFunctionBounds.rank_le_of_approximating
theorem projective_model_input (o : Hypotheses) : PureShimura2.ModularFunctionBounds.linearRelationOfSpan :=
  PureShimura2.ModularFunctionBounds.large_degree_of_inputs (projective_theta_image_invariance2 o) (coordinate_dependence_transfer o) (product_approx_exp_decay o) (div_mul_estimate_input o) (zilber_pink o)
theorem weight_basis_spanning (_o : Hypotheses) : PureShimura2.ModularFunctionBounds.HolomorphicDivision2 :=
  PureShimura2.ModularFunctionBounds.entireDivision_holds
theorem projective_inverse_input (o : Hypotheses) : PureShimura2.ModularFunctionBounds.ModularApproximation :=
  PureShimura2.ModularFunctionBounds.GradedRelations.exists_pow_eval_lower_bound (projective_theta_image_invariance2 o) (chart_bound_scale o) (polynomial_perturbation_bounds o) (adapted_valuation_estimates2 o) (pow_div_model_input o) (weight_basis_independent o) (coordinate_dependence_transfer o) (bounded_point_vanishing_criterion o) (div_mul_estimate_input o) (projective_model_input o) (weight_basis_spanning o)
theorem bounded_projective_inverse_polys (o : Hypotheses) : PureShimura2.ModularFunctionBounds.boundedProjectiveInversePolynomials :=
  PureShimura2.ModularFunctionBounds.GradedRelations.bounded_projective_inverse_polynomials (projective_theta_image_invariance2 o) (chart_bound_scale o) (polynomial_perturbation_bounds o) (adapted_valuation_estimates2 o) (coordinate_dependence_transfer o) (bounded_point_vanishing_criterion o) (projective_inverse_input o)
theorem bounded_seminorm_kernel_generators2 (_o : Hypotheses) : PureShimura2.W.BoundedSeminormKernelGenerators :=
  PureShimura2.W.Closure4.rel
theorem theta_span_induction_step (o : Hypotheses) : PureShimura2.SubdataAndModularForms.ThetaSpanInductionStep :=
  PureShimura2.ModularFunctionBounds.GradedRelations.tripleUltrafilter (prelim_auxiliary_hypothesis o) (polynomial_perturbation_bounds o) (galois_weight_descent o) (adic_lift_analyticity o) (bounded_integrality_polynomial2 o) (weight_basis_rational o) (coordinate_dependence_transfer o) (bounded_point_vanishing_criterion o) (bounded_projective_inverse_polys o) (bounded_seminorm_kernel_generators2 o)
theorem div_mul_projective_bounds (o : Hypotheses) : PureShimura2.ModularFunctionBounds.existsGradedFamily :=
  PureShimura2.ModularFunctionBounds.Ab.global_construction_of_inputs (div_mul_le_input o) (div_mul_le_model_input o) (div_mul_le_fiber_input o) (projective_theta_image_invariance2 o) (galois_weight_descent o) (weight_basis_eigen_relation o) (div_mul_model_bounds o) (pow_div_descent_input o) (jacobian_power_representation o) (box_column_height_bound o) (div_mul_integrality_input o) (uniform_degree_bound_statement o) (theta_span_induction_step o)
theorem div_mul_model_consequence (o : Hypotheses) : PureShimura2.ModularFunctionBounds.boundedHeightBasis :=
  div_mul_le_base2 o (div_mul_projective_bounds o) (bounded_projective_inverse_polys o)
theorem pow_div_scheme_input (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.SubdataAndModularForms.thetaFrameFromSpanningSections S :=
  PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity.xs2 (S := S) (height_bridge_frame_statement o) (inertia_finiteness2 o) (chart_bound_scale o) (bounded_wronskian_power_expansion2 o) (aux_generator_reduction o) (size_bound o) (number_field_height_props o) (pow_div_local_input o)
theorem uniformization_reduction (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.UniformizationReduction :=
  PureShimura2.ModelValuationsAndHeights.firstRadius.embed2 (height_bridge_frame_statement o) (key_consistency o) (algebraic_integer_galois2 o) (chart_bound_scale o)
theorem model_unit_jacobian_minor (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.existsUnitJacobianMinor :=
  PureShimura2.ModelValuationsAndHeights.PeriodChart.base_scale_input (projective_theta_image_invariance2 o) (chart_bound_scale o)
theorem w_scheme_input (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.W.RationalImageAndCanonicalHeightBound S :=
  uniformization_reduction o (model_valuation_lower_bound o) (model_unit_jacobian_minor o) (galois_transport_of_lie_domains o) (bridge_domain_step_input o) (finiteness_branch_fact o) S
theorem lambda_power_constancy_stage (_o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.LambdaPowerConstancyStage :=
  PureShimura2.ModelValuationsAndHeights.RationalPeriodMap.lam
theorem local_expansion_assembly (_o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.LocalExpansionAssembly :=
  PureShimura2.ModelValuationsAndHeights.local_expansion_assembly3
theorem w_model_estimates (o : Hypotheses) : PureShimura2.W.LinearRelationBound :=
  local_expansion_assembly o (model_valuation_lower_bound o)
theorem w_model_bounds (o : Hypotheses) : PureShimura2.W.existsGoodWronskianScalar :=
  lambda_power_constancy_stage o (model_valuation_lower_bound o) (adic_lift_uniqueness o) (w_model_estimates o)
theorem finite_set_ray_witness_stage (_o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.FiniteSetRayWitnessStage :=
  PureShimura2.ModelValuationsAndHeights.K.chart2
theorem model_valuation_upper_bound (_o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.PrimeZeroLocusOpenDense :=
  PureShimura2.ModelValuationsAndHeights.prime_zero_locus_open_dense
theorem period_repr_of_chart_bounds (_o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.PeriodRepresentationOfChartBounds :=
  PureShimura2.ModelValuationsAndHeights.covering_map_criterion
theorem valuation_period_input (_o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.DenseTransverseLinearMaps :=
  PureShimura2.ModelValuationsAndHeights.dense_transverse_linear_maps
theorem model_valuation_bounds (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.heightBound24 :=
  finite_set_ray_witness_stage o (finitely_generated_base o) (model_valuation_lower_bound o) (adic_lift_uniqueness o) (model_valuation_upper_bound o) (period_repr_of_chart_bounds o) (valuation_period_input o)
theorem domain_comparison_multiplier_stage (_o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.DomainComparisonMultiplierStage :=
  PureShimura2.ModelValuationsAndHeights.H.X.finiteness_branch_reduction
theorem valuation_chart_input (_o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.derivationExtends :=
  PureShimura2.ModelValuationsAndHeights.derivation_extension_to_complex
theorem finiteness_base_input (o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.ChartBallJacobianDetBound :=
  PureShimura2.ModelValuationsAndHeights.PeriodChart.period_chart_data_exists (projective_theta_image_invariance2 o) (chart_bound_scale o)
theorem w_model_reduction (_o : Hypotheses) : PureShimura2.W.logDerivValencyBound :=
  PureShimura2.W.log_deriv_valency_bound
theorem w_auxiliary_input (o : Hypotheses) : PureShimura2.W.analyticFiber :=
  PureShimura2.LT.A.AuxiliaryBounds.expTower (w_model_reduction o)
theorem w_comparison_input (_o : Hypotheses) : PureShimura2.W.zeroTubeVolumeBound :=
  PureShimura2.W.zero_tube_volume_bound
theorem w_auxiliary_reduction (_o : Hypotheses) : PureShimura2.W.remezPolynomialBound :=
  PureShimura2.W.remez_polynomial_bound
theorem w_model_consequence (o : Hypotheses) : PureShimura2.W.crossIntegralityBound :=
  domain_comparison_multiplier_stage o (finitely_generated_base o) (model_valuation_lower_bound o) (adic_lift_uniqueness o) (model_valuation_upper_bound o) (valuation_chart_input o) (finiteness_base_input o) (model_unit_jacobian_minor o) (w_auxiliary_input o) (w_comparison_input o) (w_auxiliary_reduction o) (w_model_reduction o) (model_valuation_bounds o)
theorem uniform_dimension_bound_stage (_o : Hypotheses) : PureShimura2.ModelValuationsAndHeights.UniformDimensionBoundStage :=
  PureShimura2.ModelValuationsAndHeights.upperThreshold.upper_companion
theorem uniform_dimension_witness_bound (o : Hypotheses) : PureShimura2.W.uniformDimensionWitnessBound :=
  uniform_dimension_bound_stage o (model_valuation_lower_bound o) (w_model_estimates o)
theorem div_mul_le_base (_o : Hypotheses) : PureShimura2.ModularFunctionBounds.LevelCongruenceCompatibility :=
  PureShimura2.ModularFunctionBounds.IntegralityLevel2.congruence_level_transfer
theorem div_mul_le_step (o : Hypotheses) : PureShimura2.ModularFunctionBounds.PullbackFormTransfer :=
  PureShimura2.ModularFunctionBounds.logDisc.automorphy_transfer_holds (projective_theta_image_invariance2 o) (side_family_kernel_input o) (weight_basis_eigen_relation o) (adapted_polynomial_basis2 o) (finite_translates_meeting_reduced_set o) (degree_height_comparison o) (entrywise_analytic_degree_bound o) (entrywise_analytic_n_side o) (side_factor_family o) (weight_basis_rational o) (div_mul_le_base o)
theorem pow_div_main (o : Hypotheses) : PureShimura2.SubdataAndModularForms.embeddingFactorizationBound :=
  PureShimura2.BinaryField.branchSelector (analytic_cover_reduction o) (bounded_integral_kernel_statement o) (div_mul_le_step o)
theorem div_mul_le_refined (o : Hypotheses) : PureShimura2.ModularFunctionBounds.nonvanishingAtTranslate :=
  PureShimura2.ModelValuationsAndHeights.everyAtom.approximation_from_nonvanishing (valuation_atom_input o) (analytic_cover_reduction o)
theorem cut_out_weight_bound (o : Hypotheses) : PureShimura2.ModularFunctionBounds.ExistsBoundedModularForm :=
  PureShimura2.ModularFunctionBounds.logDisc.exists_uniform_bound6 (projective_theta_image_invariance2 o) (side_family_kernel_input o) (weight_basis_eigen_relation o) (adapted_polynomial_basis2 o) (finite_translates_meeting_reduced_set o) (degree_height_comparison o) (entrywise_analytic_degree_bound o) (entrywise_analytic_n_side o) (side_factor_family o) (weight_basis_rational o) (div_mul_le_base o)
theorem model_projective_embedding_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.ModelValuationsAndHeights.ModelProjectiveEmbeddingBounds S :=
  uniform_valuation_bounds_from_core o S (model_valuation_lower_bound o) (bounded_section_span o) (bounded_point_vanishing_criterion o) (div_mul_model_consequence o) (pow_div_scheme_input o S) (w_scheme_input o S) (w_model_bounds o) (model_valuation_bounds o) (w_model_consequence o) (uniform_dimension_witness_bound o) (pow_div_main o) (div_mul_le_refined o) (cut_out_weight_bound o)
theorem pow_div_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.SubdataAndModularForms.ModelProjectiveEmbeddingBounds S :=
  PureShimura2.ModelValuationsAndHeights.model_embedding_bounds_to_lift (S := S) (model_projective_embedding_bounds o S)
theorem theta_height_under_hecke_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.ThetaHeightUnderHeckeBound S :=
  (periodic_set_scheme_input o S (pow_div_base o) (theta_comparison_of_degree_bounds o) (periodic_set_atom_input o) (pow_div_scheme o S)).2
theorem witness_bound_aux (_o : Hypotheses) : PureShimura2.W.siegelKernelSpanBound :=
  PureShimura2.W.CramerKernelSpan.hSizeBound18
theorem three_term_stabilizer_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.ModularFormSpaceAxioms :=
  PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers.sections_ground_relation_framework (projective_theta_image_invariance2 o) (chart_bound_scale o)
theorem double_cover_small_boundary (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.DoubleCoverWithSmallBoundary S :=
  geometric_stabilizer_input o S (scheme_stabilizer_input o S) (geometric_stabilizer_base o) (theta_height_under_hecke_bound o S) (witness_bound_aux o) (three_term_stabilizer_input o)
theorem stabilizers_scheme_aux (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.ModularPullbackAssembly S :=
  PureShimura2.GeometricPointStabilizers.PullbackFixedSpaces.uniform_bound_of_inputs (S := S) (projective_theta_image_invariance2 o) (chart_bound_scale o) (finitely_generated_base o) (theta_algebraicity_from_torsion o) (frame_product_expansion_norm_bounds o) (binary_polynomial_input o)
theorem stabilizers_base (_o : Hypotheses) : PureShimura2.GeometricPointStabilizers.SimpleStabilizerAssembly :=
  PureShimura2.PadicLevelBounds.CellAssignment.stabilizer_bound_implication
theorem modular_nonmembership_witness (_o : Hypotheses) : PureShimura2.GeometricPointStabilizers.ModularNonmembershipWitness :=
  PureShimura2.GeometricPointStabilizers.uniform_lattice_separation_modulus
theorem subgroup_closure_rationality (_o : Hypotheses) : PureShimura2.GeometricPointStabilizers.SubgroupClosureAndRationality :=
  PureShimura2.GeometricPointStabilizers.root_span_criterion
theorem reduction_stabilizer_bound (_o : Hypotheses) : PureShimura2.GeometricPointStabilizers.reductionStabilizerBound :=
  PureShimura2.GeometricPointStabilizers.bigN.main3
theorem padic_valuation_base (_o : Hypotheses) : PureShimura2.EffectiveLieBound.ComponentProjectionExists :=
  PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants.root_system_of_toral
theorem projection_stabilizer_bound (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.projectionStabilizerBound :=
  PureShimura2.GeometricPointStabilizers.SpectrumMaximizingElements.projectionStabilizerBound_of_hypotheses (height_bridge_frame_statement o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (lie_domain_transport_by_isomorphism o) (adapted_polynomial_basis2 o) (quadratic_projection_bound o) (reduction_stabilizer_bound o) (bridge_reduction_aux_input o) (padic_valuation_base o)
theorem projection_bounds_base (_o : Hypotheses) : PureShimura2.PadicLevelBounds.BoundedDenominatorStatement :=
  PureShimura2.PadicLevelBounds.exists_bounded_root_decomp
theorem projection_bounds_aux (_o : Hypotheses) : PureShimura2.PadicLevelBounds.FieldEnlargementBound :=
  PureShimura2.PadicLevelBounds.HasBoundedProjectiveCoords.evalRight
theorem projection_bounds_main (o : Hypotheses) : PureShimura2.PadicLevelBounds.reductionExistsStatement :=
  PureShimura2.PadicLevelBounds.CellAssignment.reduction_exists_of_domain_props (base_frame_input o)
theorem residue_power_lifting2 (_o : Hypotheses) : PureShimura2.PadicLevelBounds.ResiduePowerLifting :=
  PureShimura2.PadicLevelBounds.reduction_extension_holds
theorem projection_bounds_lift (_o : Hypotheses) : PureShimura2.PadicLevelBounds.arithmeticGroupFacts :=
  PureShimura2.PadicLevelBounds.AdelicCongruence.arithmetic_group_properties_hold
theorem simple_domain_stabilizer_bound (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.simpleDomainStabilizerBound :=
  stabilizers_base o (modular_nonmembership_witness o) (subgroup_closure_rationality o) (projection_stabilizer_bound o) (projection_bounds_base o) (projection_bounds_aux o) (projection_bounds_main o) (residue_power_lifting2 o) (projection_bounds_lift o)
theorem point_stabilizer_base_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.ModularFormPullback :=
  PureShimura2.GeometricPointStabilizers.TransportAssembly.residue_eq_zero_iff10 (lie_comparison o) (lie_domain_fact o) (projection_bounds_lift o) (adic_lift_paired_flag_transfer o) (projective_theta_image_invariance2 o) (degree_height_comparison o) (canonical_heights_finiteness o)
theorem krull_dimension_hyperplane (_o : Hypotheses) : PureShimura2.GeometricPointStabilizers.KrullDimensionHyperplane :=
  PureShimura2.GeometricPointStabilizers.HodgeDecomposition.dim_le_succ_of_minimal_prime_over_span
theorem point_stabilizer_descent_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.FiniteDegreeClosureCardBound :=
  PureShimura2.GeometricPointStabilizers.ZeroEstimates2.explicit_cardinality_bound_at_zero (theta_height_parallelogram_bounds4 o) (auxiliary_estimate_input o) (combined_primary_estimate o) (krull_dimension_hyperplane o)
theorem uniform_restricted_stabilizer (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.uniformRestrictedStabilizerBound :=
  Nonempty.elim (rank_structure o) fun S => stabilizers_scheme_aux o S (pow_div_scheme o S) (simple_domain_stabilizer_bound o) (point_stabilizer_base_input o) (point_stabilizer_descent_input o)
theorem algebraic_series_coeff_height_bound (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.AlgebraicSeriesCoeffHeightBound :=
  PureShimura2.TangentSymplecticCorrespondence.series_coeff_height_bound
theorem conjugate_pair_series_relation (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.ConjugatePairSeriesRelation :=
  PureShimura2.TangentSymplecticCorrespondence.M.conjugate_pair_relation_holds (gradient_model_input o)
theorem lift_coeff_height_bound (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.LiftCoeffHeightBound :=
  PureShimura2.TangentSymplecticCorrespondence.AuxiliaryHypothesis.embedding6
theorem support_equations_height_bound (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.SupportEquationsHeightBound :=
  PureShimura2.TangentSymplecticCorrespondence.AuxiliaryHypothesis.conjugator_height_bound
theorem bounded_field_extension (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.TangentSymplecticCorrespondence.boundedFieldExtensionStatement S :=
  subalgebra_model_consequence o S (double_cover_small_boundary o S) (uniform_restricted_stabilizer o) (theta_height_input o) (gradient_model_input o) (gradient_factorization_input o) (rank_embedding_input o) (gradient_auxiliary_input o) (algebraic_series_coeff_height_bound o) (conjugate_pair_series_relation o) (lift_coeff_height_bound o) (support_equations_height_bound o)
theorem cartan_conjugacy (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.CartanConjugacy :=
  PureShimura2.TangentSymplecticCorrespondence.exists_integral_conjugate
theorem bounded_bad_prime_product (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.BoundedBadPrimeProduct :=
  PureShimura2.TangentSymplecticCorrespondence.bad_prime_product_bound
theorem lattice_model_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.LatticeModel.AuxFieldAndModelExists S :=
  gradient_sampling_input o S (finiteness_top_orbit_consequence o) (bridge_level_bound o) (bridge_orbit_derived o) (bridge_fiber_input o) (bridge_fiber_aux_input o) (lattice_model_specialization o) (lattice_model_application o) (lattice_model_criterion o) (rank_embeddings_from_sampling o) (rank_embedding_input o) (gradient_scheme_input o S) (bounded_field_extension o S) (cartan_conjugacy o) (bounded_bad_prime_product o)
theorem auxiliary_scheme_reduction (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.AuxiliarySchemeReduction :=
  PureShimura2.TangentSymplecticCorrespondence.centralizerSet.main_of_inputs6 (base_frame_input o) (height_bridge_frame_statement o) (special_point_countability_and_density o) (inertia_finiteness2 o) (projective_theta_image_invariance2 o) (aux_generator_special_linear o) (model_valuation_lower_bound o) (theta_comparison_of_degree_bounds o)
theorem lattice_model_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.LatticeModel.ResidueBox S :=
  auxiliary_scheme_reduction o S (pow_div_scheme o S) (bridge_fiber_refined o) (bridge_domain_step_input o) (rank_embeddings_from_sampling o) (norm_form_degree_bound o)
theorem main_reduction_from_neatness (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.MainReductionFromNeatness :=
  PureShimura2.TangentSymplecticCorrespondence.Q.chart_assembly_proof
theorem coprime_torsion_kernel_criterion (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.CoprimeTorsionKernelCriterion :=
  PureShimura2.TangentSymplecticCorrespondence.exists_primeToP_semisimple_automorphism
theorem ad_kernel_invariant_under_lift (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.AdKernelInvariantUnderLift :=
  PureShimura2.TangentSymplecticCorrespondence.Db.continuous_quadraticForm (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_level_consequence o) (bridge_orbit_derived o) (lattice_model_specialization o) (coprime_torsion_kernel_criterion o) (bounded_theta_setup_exists o) (rational_image_and_height_bound o) (global_positivity_from_one_point o)
theorem power_support_from_inputs (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.PowerSupportFromInputs :=
  PureShimura2.TangentSymplecticCorrespondence.Db.hBlockEnd (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_aux_input o) (bridge_level_consequence o) (bridge_orbit_derived o) (lattice_model_specialization o) (adapted_polynomial_basis2 o) (primeFiltration_find o) (polynomial_perturbation_bounds o) (local_expansion_valuation o)
theorem bounded_wiring_exists (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.BoundedWiringExists :=
  PureShimura2.TangentSymplecticCorrespondence.T.wiring_construction (bridge_orbit_refined o) (bridge_orbit_consequence o) (bridge_fiber_premise o) (bridge_fiber_aux_input o) (bridge_level_consequence o) (bridge_orbit_derived o) (lattice_model_specialization o) (gradient_model_input o)
theorem algebraic_lipschitz_family_coincidence (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.AlgebraicLipschitzFamilyCoincidence :=
  PureShimura2.TangentSymplecticCorrespondence.hBalanced4
theorem lift_condition2 (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.liftCondition2 :=
  power_support_from_inputs o (lattice_model_transfer o) (rational_image_and_height_bound o) (lattice_model_application o) (bridge_fiber_premise o) (gradient_model_input o) (gradient_factorization_input o) (norm_form_degree_bound o) (gradient_model_bounds o) (global_positivity_from_one_point o) (gradient_model_estimates o) (bounded_wiring_exists o) (algebraic_lipschitz_family_coincidence o) (gradient_auxiliary_reduction o)
theorem unipotent_criterion (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.UnipotentCriterion :=
  PureShimura2.FiniteGrowthAlgebra.unipotentCriterion_holds (bridge_orbit_derived o) (finite_growth_regularity o)
theorem lattice_model_main (o : Hypotheses) : PureShimura2.LatticeModel.FrobeniusLevelReduction :=
  main_reduction_from_neatness o (bridge_level_bound o) (global_positivity_from_one_point o) (gradient_auxiliary_input o) (ad_kernel_invariant_under_lift o) (lift_condition2 o) (unipotent_criterion o)
theorem lattice_model_base2 (_o : Hypotheses) : PureShimura2.LatticeModel.TorusCentralizerInAdjoin :=
  PureShimura2.BinaryField.torsionPointsProof
theorem lattice_model_step2 (o : Hypotheses) : PureShimura2.LatticeModel.InverseTransportPreservesSpan :=
  PureShimura2.LatticeModel.B.inverseTransport_of_fixing (bridge_orbit_aux_input o)
theorem lattice_model_rank (o : Hypotheses) : PureShimura2.LatticeModel.TorusFixingProperty :=
  PureShimura2.LatticeModel.A.hTLeL (lattice_model_transfer o) (bounded_theta_setup_exists o) (gamma_orbit_input o) (lattice_model_base2 o) (lattice_model_step2 o) (aux_lattice_consequence o) (aux_final_consequence o) (bridge_orbit_aux_input o)
theorem small_torsion_element_exists (o : Hypotheses) : PureShimura2.LatticeModel.SmallTorsionElementExists :=
  PureShimura2.LatticeModel.A.small (lattice_model_transfer o) (bounded_theta_setup_exists o) (lattice_height_reduction o) (rational_image_and_height_bound o) (gamma_orbit_input o) (bridge_orbit_aux_input o) (theta_paired_row_product o) (effective_conductor_inertia_bound o) (uniformHeight_fieldBound o) (fun _ => (bridge_domain_refined o))
theorem lattice_model_height (o : Hypotheses) : PureShimura2.LatticeModel.ApproximatingTranslateExists :=
  PureShimura2.LatticeModel.B.hApproxBound2 (finite_growth_lower_bound o) (bridge_orbit_aux_input o)
theorem lattice_model_final (o : Hypotheses) : PureShimura2.LatticeModel.ReductionFromSubgroupCounting :=
  PureShimura2.LatticeModel.Reduction16.reduction_of_stabilizer_inputs (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o) (prelim_reduction_hypothesis o) (prelim_reduction_input o) (lattice_model_transfer o) (lattice_model_specialization o) (rational_image_and_height_bound o) (bridge_orbit_derived o) (lattice_transport_input o) (bounded_theta_setup_exists o) (aux_final_consequence o) (gamma_orbit_input o)
theorem lattice_model_scheme_aux (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.LatticeModel.BoundedSplitDataTransport S :=
  split_data_transport_reduction o S (lattice_model_core o S) (lattice_model_scheme o S) (lattice_model_bound o S) (lattice_model_main o) (lattice_model_rank o) (small_torsion_element_exists o) (lattice_model_height o) (lattice_model_final o)
theorem zero_branch_base (_o : Hypotheses) : PureShimura2.Z.DefiningIdealOfGaloisVanishing :=
  PureShimura2.Z.A.galois_invariant_mem_definingIdeal
theorem zero_branch_main (o : Hypotheses) : PureShimura2.Z.GaloisActionOnDomainPoints :=
  PureShimura2.Z.logT.is_galois_of_algebraic_alg_closed (number_field_height_props o) (size_bound o)
theorem zero_branch_bound (o : Hypotheses) : PureShimura2.Z.uniformGeneralTypeBound :=
  PureShimura2.Z.logT.level2 (projective_theta_image_invariance2 o) (chart_bound_scale o) (height_bridge_frame_statement o) (zero_branch_base o) (zero_branch_main o)
theorem height_torsion_base (o : Hypotheses) : PureShimura2.H.ConditionalRationalTorsionBound :=
  PureShimura2.H.SpecialPointTorsion.tor (base_frame_input o)
theorem binary_polynomial_homogeneous (_o : Hypotheses) : PureShimura2.BinaryPolynomial2.CartanConjugacy :=
  PureShimura2.BinaryPolynomial2.semisimple_conjugate_into_cartan
theorem finite_torsion_relation_lattices (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.FiniteTorsionRelationLattices :=
  PureShimura2.hasTranslationInvariantSize.TorsionExponents.types
theorem scheme_binary_reduction (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.SourceHypotheses.UnipotentClosureVanishing S :=
  PureShimura2.AdicBranch.everyAtom.hLe3 (S := S) (base_frame_input o) (height_bridge_frame_statement o) (box_aux_index_ext o) (bridge_domain_step_input o) (aux_final_consequence o) (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (integral_scaling_height_bound2 o) (bounded_symplectic_diagonalization3 o) (aux_generator_base_input o) (aux_generator_field o) (auxGenerator_direct o) (minimal_lie_domain_galois_transport o) (size_bound o) (paired_coordinates_cut_out_by_torsion o) (auxGenerator_subspace_system o) (valuation_matrix_bounds3 o) (zero_branch_bound o) (projective_theta_image_invariance2 o) (chart_bound_scale o) (height_torsion_base o) (finite_growth_aux o) (lie_comparison o) (finiteness_lie_derived_bound o) (finiteness_top_domain_input o) (finiteness_top_weight_consequence o) (finiteness_top_derived_bound o) (binary_polynomial_homogeneous o) (bridge_orbit_derived o) (bridge_framework_premise o) (bridge_orbit_premise o) (bridge_orbit_setup o) (bridge_orbit_input o) (bridge_orbit_aux_input o) (bridge_orbit_step_input o) (finite_torsion_relation_lattices o) (bridge_filtration_refined o S) (bridge_filtration_consequence o S) (uniform_auxiliary_prime_generators o S)
theorem galois_preserves_integer_steps (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.SourceHypotheses.GaloisPreservesIntegerSteps S :=
  PureShimura2.SourceHypotheses.restrictedStabilizer (S := S) (energy_valuation_bounds o) (finiteness_input_fact2 o) (aux_generator_bound o) (aux_final_consequence o)
theorem effective_conductor_inertia_bound_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.EffectiveConductorInertiaBound S :=
  PureShimura2.FinitenessBranch.x_of_ground_relation_and_m (S := S) (height_bridge_frame_statement o) (bridge_level_input o) (bridge_level_aux_input o) (aux_generator_base_input o) (bridge_level_step_input o) (lie_comparison o) (lie_domain_fact o) (projective_theta_image_invariance2 o) (chart_bound_scale o) (defining_matrix_height_bound3 o) (polynomial_perturbation_bounds o) (lie_domain_transport_by_isomorphism o) (special_point_countability_and_density o) (inertia_finiteness2 o) (algebraic_integer_galois2 o) (bounded_wronskian_power_expansion2 o) (aux_generator_input_fact o) (aux_generator_reduction o) (degree_height_comparison o) (finiteness_degree_family o) (component_bounds_transfer o) (automorphic_closed_set_criterion2 o) (size_bound o) (number_field_height_props o) (local_expansion_product o) (canonical_heights_finiteness o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (bounded_symplectic_diagonalization3 o) (local_expansion_chart_bound o) (local_expansion_closure o) (prime_filtration_family_exists o) (theta_algebraicity_from_torsion o) (galois_transport_of_lie_domains o) (bridge_domain_step_input o) (aux_final_consequence o) (finiteness_branch_fact o) (bridge_fiber_setup o) (bridge_fiber_refined o) (auxGenerator_auxiliary o) (auxGenerator_subspace_system o) (finiteness_aux_gen_consequence o) (bridge_fiber_consequence o) (auxGenerator_bound_variant o) (bridge_fiber_derived o) (minimal_lie_domain_galois_transport o) (integral_scaling_height_bound2 o) (finitely_generated_base o) (local_finiteness_and_translate_lifting o) (n_side_input o) (base_frame_input o) (bridge_fiber_bound o) (exponential_decay_from_grid_zeros o) (generic_point_over_countable o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o) (aux_generator_chart_place_canonical o) (paired_coordinates_cut_out_by_torsion o)
theorem pow_div_bound (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.heightSubmodule :=
  PureShimura2.SubdataAndModularForms.TraceDualIntegrality.weightedProductSum
theorem uniform_dedekind_zeta_zero_free_region (o : Hypotheses) : PureShimura2.UniformDedekindZetaZeroFreeRegion :=
  ZilberPinkReduction.dedekind_zero_free_region (bridge_domain_derived o)
theorem extension_scheme_base (_o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.E.DiscriminantBoundOfDefinition S :=
  PureShimura2.E.galoisDescent2.discriminant_bound_of_definition (S := S)
theorem extension_scheme_bound (_o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.E.unipotentGrowth S :=
  PureShimura2.E.galoisDescent2.curve_point_gives_solution (S := S)
theorem extension_base (_o : Hypotheses) : PureShimura2.E.LAdicDensity :=
  PureShimura2.E.LevelThreeApproximation.exists_finite_valuation_conditions
theorem extension_main (o : Hypotheses) : PureShimura2.E.SemisimpleTorsionApproximation :=
  PureShimura2.E.TorsionApproximation.tau2 (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o)
theorem ad_in_congruence_span (o : Hypotheses) : PureShimura2.EffectiveLieBound.A.adInCongruenceSpan :=
  Nonempty.elim (rank_structure o) fun S => PureShimura2.EffectiveLieBound.A.ad_in_congruence_span_holds (S := S) (finitely_generated_base o) (local_expansion_closure o) (prime_filtration_family_exists o) (theta_algebraicity_from_torsion o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o) (primeFiltration_refined o) (local_finiteness_and_translate_lifting o) (local_expansion_product o) (aux_generator_point_morphisms o) (algebraic_integer_galois2 o) (auxGenerator_uniform_local o)
theorem stabilizers_main (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.UnipotentApproximationInput :=
  PureShimura2.EffectiveLieBound.A.unipotent_approximation_input (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (ad_in_congruence_span o) (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o)
theorem scheme_padic_comparison (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.Ext S :=
  ⟨⟨(finiteness_lie_derived_bound o), ⟨(bridge_transfer_premise o), ⟨(bridge_transfer_input o), ⟨(bridge_transfer_aux_input o), ⟨(bridge_transfer_step_input o), ⟨(bridge_transfer_setup o), (bridge_transfer_estimate o)⟩⟩⟩⟩⟩⟩, ⟨(bridge_transfer_derived o), ⟨(bridge_transfer_refined o S), ⟨(bridge_transfer_consequence o S), (finiteness_top_lifting_step o)⟩⟩⟩, ⟨(bridge_framework_premise o), ⟨(uniform_auxiliary_prime_generators o S), ⟨(lattice_model_scheme_aux o S), ⟨(scheme_binary_reduction o S), ⟨(galois_preserves_integer_steps o S), (effective_conductor_inertia_bound_scheme o S)⟩⟩⟩⟩⟩, ⟨(pow_div_scheme o S), ⟨(bounded_section_span o), ⟨(pow_div_bound o), (pow_div_base o)⟩⟩⟩, ⟨(uniform_dedekind_zeta_zero_free_region o), ⟨(bridge_domain_refined o), ⟨(extension_scheme_base o S), ⟨(extension_scheme_bound o S), ⟨(extension_base o), ⟨(extension_main o), ⟨(estimates_upper_branch o), (stabilizers_main o)⟩⟩⟩⟩⟩⟩⟩⟩
theorem identity_principle_on_cover (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.IdentityPrincipleOnCover :=
  PureShimura2.FunctionalTranscendence.imported_height_input
theorem height_family_property (o : Hypotheses) : PureShimura2.H.SubvarietyAssembly.SubvarietyIrreducibleCore :=
  PureShimura2.H.SubvarietyAssembly.subvariety_core_of_inputs (analyticUniformization_holds o) (uniformization_input2 o) (chart_main_statement o) (levelBound_holds o) (chart_bound_scale o) (defining_matrix_height_bound3 o) (optimalSubvarieties_uniformization o) (identity_principle_on_cover o) (chart_auxiliary_fact o) (level_from_scheme o) (level_combined o) (chart_uniform_bounds o)
theorem finiteness_z_branch_statement (o : Hypotheses) : PureShimura2.Z.BoundedResidueBasisDegree :=
  PureShimura2.Z.logT.exists_int_lift_of_reduction (defining_matrix_height_bound3 o) (lie_analytic_extension o)
theorem zero_branch_aux (_o : Hypotheses) : PureShimura2.Z.TameAnalyticIsRational :=
  PureShimura2.Z.A.tame_analytic_is_rational
theorem sl2_triple_exp_identities (_o : Hypotheses) : PureShimura2.SubdataAndModularForms.sl2TripleExpIdentities :=
  PureShimura2.SubdataAndModularForms.M.nilpotent_exp_identities_proof
theorem stabilizers_nested (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.everyAtom.SegmentOutputs :=
  ⟨(base_frame_input o), ⟨(height_bridge_frame_statement o), ⟨(theta_height_parallelogram_bounds4 o), ⟨(primary_structure_derived o), ⟨(auxiliary_estimate_input o), ⟨(frame_product_expansion_norm_bounds o), ⟨(combined_primary_estimate o), ⟨(binary_polynomial_input o), ⟨(preliminary_consequence_input o), ⟨(coeff_norm_holds o), ⟨(prelim_auxiliary_hypothesis o), ⟨(uniformHeight_fieldBound o), ⟨(effective_conductor_inertia_bound o), ⟨(theta_paired_row_product o), ⟨(bridge_chart_premise o), ⟨(adapted_polynomial_basis2 o), ⟨(finiteness_branch_statement o), ⟨(quadratic_projection_bound o), ⟨(finitely_generated_base o), ⟨(local_expansion_closure o), ⟨(theta_algebraicity_from_torsion o), ⟨(prime_filtration_family_exists o), ⟨(bridge_domain_step_input o), ⟨(aux_final_consequence o), ⟨(canonical_heights_finiteness o), ⟨(polynomial_perturbation_bounds o), ⟨(energy_valuation_bounds o), ⟨(finiteness_input_fact2 o), ⟨(lie_domain_transport_by_isomorphism o), ⟨(special_point_countability_and_density o), ⟨(algebraic_integer_galois2 o), ⟨(inertia_finiteness2 o), ⟨(primeFiltration_find o), ⟨(finite_translates_meeting_reduced_set o), ⟨(local_finiteness_and_translate_lifting o), ⟨(primeFiltration_refined o), ⟨(lie_comparison o), ⟨(lie_domain_fact o), ⟨(n_side_input o), ⟨(domain_automorphism_properties o), ⟨(adapted_valuation_estimates4 o), ⟨(projective_theta_image_invariance2 o), ⟨(degree_height_comparison o), ⟨(side_factor_family o), ⟨(finite_cusp_cover_entrywise o), ⟨(entrywise_analytic_n_side o), ⟨(chart_bound_scale o), ⟨(defining_matrix_height_bound3 o), ⟨(bounded_wronskian_power_expansion2 o), ⟨(automorphic_closed_set_criterion2 o), ⟨(local_expansion_product o), ⟨(local_expansion_closure_lemma2 o), ⟨(scale_factor_fact o), ⟨(theta_descent_nested_statement o), ⟨(integral_scaling_height_bound2 o), ⟨(aux_generator_base_input o), ⟨(aux_generator_field o), ⟨(aux_generator_estimate o), ⟨(aux_generator_point_morphisms o), ⟨(minimal_lie_domain_galois_transport o), ⟨(paired_coordinates_cut_out_by_torsion o), ⟨(size_bound o), ⟨(number_field_height_props o), ⟨(bounded_symplectic_diagonalization3 o), ⟨(aux_generator_comparison o), ⟨(auxGenerator_prelim_reduction o), ⟨(aux_generator_statement o), ⟨(bridge_fiber_consequence o), ⟨(auxGenerator_auxiliary_bound o), ⟨(height_size_comparison o), ⟨(valuation_matrix_bounds3 o), ⟨(aux_generator_bound o), ⟨(bridge_level_step_input o), ⟨(aux_generator_input_fact o), ⟨(aux_generator_reduction o), ⟨(auxiliary_norm_comparison o), ⟨(height_final_input o), ⟨(height_family_property o), ⟨(z_duplication_height_lower_bound o), ⟨(finiteness_z_branch_statement o), ⟨(zero_branch_aux o), ⟨(ratio_integrality_input o), ⟨(bridge_domain_consequence o), ⟨(witness_bound_aux o), ⟨(adic_lift_paired_flag_transfer o), ⟨(side_family_kernel_input o), ⟨(numerical_bounds3 o), ⟨(uniform_auxiliary_chart_bounds o), ⟨(local_charts_of_scaled_bounds2 o), (sl2_triple_exp_identities o)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem scheme_binary_valuation (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.LAdicLieSpanContains S :=
  ((PureShimura2.GeometricPointStabilizers.everyAtom.all (S := S) (stabilizers_nested o) (model_projective_embedding_bounds o S) (scheme_padic_comparison o S)).2).1
theorem ext_implies_torus_decomposition (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.ExtImpliesTorusDecomposition S :=
  PureShimura2.GeometricPointStabilizers.R.main_of_lie_inputs (S := S) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (special_point_countability_and_density o) (bridge_chart_premise o)
theorem three_term_base_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.TorusDecompositionFacts :=
  Nonempty.elim (rank_structure o) fun S => ext_implies_torus_decomposition o S (scheme_padic_comparison o S)
theorem stabilizers_scheme_orbit (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.CombinedStabilizerFromInputs S :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.local_expansion_assembly2 (S := S) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (adapted_polynomial_basis2 o) (quadratic_projection_bound o) (aux_generator_comparison o) (local_expansion_product o)
theorem stabilizers_scheme_closed (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.CoordinateStabilizerFromInputs S :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.stabilizer_assembly (S := S) (projective_theta_image_invariance2 o) (degree_height_comparison o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (adapted_polynomial_basis2 o) (quadratic_projection_bound o)
theorem point_stabilizer_descent_aux (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.ThetaAdditionFormula :=
  PureShimura2.GeometricPointStabilizers.ZeroEstimates2.add (theta_height_parallelogram_bounds4 o) (combined_primary_estimate o)
theorem stabilizers_rational (_o : Hypotheses) : PureShimura2.GeometricPointStabilizers.BoundedDegreeAlgebraicRelations :=
  PureShimura2.GeometricPointStabilizers.HodgeDecomposition.indexWeight
theorem stabilizer_induced_hom_family (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.InducedHomFamilyExists :=
  PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers.algebraicIndependent_of_no_relations (finitely_generated_base o) (theta_algebraicity_from_torsion o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (polynomial_perturbation_bounds o)
theorem fixed_point_degree_sum_bound (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.FixedPointDegreeSumBound :=
  PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers.ext_fixes_invariant (projective_theta_image_invariance2 o) (chart_bound_scale o) (point_stabilizer_descent_input o) (point_stabilizer_descent_aux o) (stabilizers_rational o) (stabilizer_induced_hom_family o) (finitely_generated_base o) (theta_algebraicity_from_torsion o) (polynomial_perturbation_bounds o) (frame_product_expansion_norm_bounds o) (binary_polynomial_input o)
theorem point_stabilizer_aux_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.frameTransportUnderBasisChange :=
  PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers.trace_mul_neg (projective_theta_image_invariance2 o) (chart_bound_scale o) (defining_matrix_height_bound3 o) (side_factor_family o) (finite_cusp_cover_entrywise o) (entrywise_analytic_n_side o) (adapted_polynomial_basis2 o) (finitely_generated_base o) (theta_algebraicity_from_torsion o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (algebraic_integer_galois2 o) (finite_translates_meeting_reduced_set o) (local_finiteness_and_translate_lifting o) (primeFiltration_refined o) (bridge_fiber_consequence o) (auxiliary_estimate_input o) (finiteness_z_branch_statement o) (zero_branch_aux o) (ratio_integrality_input o) (stabilizers_rational o) (stabilizer_induced_hom_family o)
theorem stabilizers_finite_index (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.coordinateStabilizerBound :=
  Nonempty.elim (rank_structure o) fun S => stabilizers_scheme_closed o S (pow_div_scheme o S) (reduction_stabilizer_bound o) (point_stabilizer_common_input o) (fixed_point_degree_sum_bound o) (point_stabilizer_aux_input o)
theorem point_stabilizer_structure_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.LevelSubgroupEtaleReduction :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.levelSubgroupEtaleReduction_holds (n_side_input o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o) (polynomial_perturbation_bounds o) (scale_factor_fact o) (defining_matrix_height_bound3 o)
theorem duplication_model_height_lower_bound (_o : Hypotheses) : PureShimura2.GeometricPointStabilizers.DuplicationModelHeightLowerBound :=
  PureShimura2.GeometricPointStabilizers.HasBoundedProjectiveCoords.low
theorem denominator_height_bound (_o : Hypotheses) : PureShimura2.GeometricPointStabilizers.DenominatorHeightBound :=
  PureShimura2.GeometricPointStabilizers.HasBoundedProjectiveCoords.hse
theorem stabilizers_scheme_point (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.schemeStabilizerBound S :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.galois_slice_assembly (S := S) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o) (algebraic_integer_galois2 o) (aux_generator_base_input o) (aux_generator_point_morphisms o) (minimal_lie_domain_galois_transport o) (aux_generator_bound o) (adapted_polynomial_basis2 o) (quadratic_projection_bound o) (bounded_symplectic_diagonalization3 o) (aux_generator_comparison o) (auxGenerator_prelim_reduction o) (aux_generator_estimate o) (size_bound o) (aux_generator_statement o) (valuation_matrix_bounds3 o)
theorem stabilizers_scheme_degree (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.combinedStabilizerBound S :=
  stabilizers_scheme_orbit o S (stabilizers_finite_index o) (point_stabilizer_common_input o) (double_cover_small_boundary o S) (point_stabilizer_structure_input o) (duplication_model_height_lower_bound o) (denominator_height_bound o) (stabilizers_scheme_point o S)
theorem linear_descent_assembly_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.LinearDescentAssembly S :=
  PureShimura2.GeometricPointStabilizers.main_of_finiteness_inputs2 (S := S) (height_bridge_frame_statement o) (special_point_countability_and_density o) (inertia_finiteness2 o) (adapted_polynomial_basis2 o) (auxGenerator_prelim_reduction o)
theorem stabilizers_scheme_final (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.LinearDescentOfTrivialTorsionFiber S :=
  linear_descent_assembly_scheme o S (stabilizers_scheme_degree o S)
theorem stabilizers_norm (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.BoundTransferStatement :=
  PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers.subgroup_bound_of_coset_cover (projective_theta_image_invariance2 o) (chart_bound_scale o) (automorphic_closed_set_criterion2 o) (finitely_generated_base o)
theorem three_term_aux_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.ChartPointLiftsAlongMorphism :=
  PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers.main_bound_of_auxiliary_inputs (stabilizers_norm o) (stabilizers_rational o) (stabilizer_induced_hom_family o) (finitely_generated_base o) (theta_algebraicity_from_torsion o) (polynomial_perturbation_bounds o) (primeFiltration_refined o)
theorem stabilizers_final (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.uniformLevelBound :=
  Nonempty.elim (rank_structure o) fun S => PureShimura2.GeometricPointStabilizers.everyAtom.arithmetic_point_bound_of_theta_and_lie_inputs (S := S) (base_frame_input o) (projective_theta_image_invariance2 o) (finiteness_input_fact2 o) (estimates_upper_branch o) (three_term_base_input o) (point_stabilizer_common_input o) (fixed_point_degree_sum_bound o) (three_term_aux_input o) (three_term_stabilizer_input o) (projection_bounds_base o) (pow_div_scheme o S)
theorem extension_final (_o : Hypotheses) : PureShimura2.E.ArithmeticActionClosedSetCriterion :=
  PureShimura2.E.SmallIntegralKernel.small_integral_kernel_rank_bound
theorem modular_form_spanning_bound (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.modularFormSpanningBound :=
  PureShimura2.AlgebraicIdempotentExists.Q.chartsCombined (projective_theta_image_invariance2 o) (side_family_kernel_input o) (chart_bound_scale o) (numerical_bounds3 o) (uniform_auxiliary_chart_bounds o) (local_charts_of_scaled_bounds2 o)
theorem branch_scheme_base (_o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.Auxiliary56.stabilizerConclusionImplication S :=
  PureShimura2.AlgebraicIdempotentExists.Q.scheme_counting_bound (S := S)
theorem branch_scheme_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.Auxiliary56.consequencesOfThetaComparison S :=
  PureShimura2.AlgebraicIdempotentExists.Q.scheme_theta_comparison_consequences (S := S) (chart_bound_scale o) (theta_comparison_of_degree_bounds o) (model_projective_embedding_bounds o S)
theorem periodic_set_scheme (_o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.AlgebraicIdempotentExists.HeckeZeroFromIngredients S :=
  PureShimura2.AlgebraicIdempotentExists.Q.scheme_effective_galois_bound (S := S)
theorem periodic_set_base_input (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.ValuationDecayExponentBound :=
  PureShimura2.AlgebraicIdempotentExists.Q.orbitPoint (base_frame_input o)
theorem periodic_set_aux_input (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.AdaptedPointTransferByGaloisCompatibility :=
  PureShimura2.AlgebraicIdempotentExists.Q.hSmul3 (lie_comparison o) (lie_domain_fact o) (projective_theta_image_invariance2 o) (chart_bound_scale o) (defining_matrix_height_bound3 o) (bounded_wronskian_power_expansion2 o) (aux_generator_input_fact o) (aux_generator_reduction o)
theorem periodic_set_structure_input (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.ConjugateModularFormTransfer :=
  PureShimura2.AlgebraicIdempotentExists.Q.continuous_automorphy_det (projective_theta_image_invariance2 o) (chart_bound_scale o)
theorem periodic_set_common_input (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.integralHomogeneousDescent :=
  PureShimura2.AlgebraicIdempotentExists.Q.integral_homogeneous_descent_of_fin (projective_theta_image_invariance2 o) (chart_bound_scale o) (degree_height_comparison o) (polynomial_perturbation_bounds o)
theorem periodic_set_base (_o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.SchemeClassFromZeroBound :=
  PureShimura2.AlgebraicIdempotentExists.Q.weightLevelSet
theorem periodic_set_data (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.transferAcrossDomain :=
  PureShimura2.AlgebraicIdempotentExists.Q.sigma_equivariant (size_bound o) (number_field_height_props o)
theorem hecke_translate_zero_statement (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.AlgebraicIdempotentExists.HeckeTranslateZeroStatement S :=
  periodic_set_scheme o S (periodic_set_base_input o) (periodic_set_aux_input o) (periodic_set_structure_input o) (periodic_set_common_input o) (periodic_set_base o) (periodic_set_data o) (theta_height_under_hecke_bound o S)
theorem stabilizers_scheme_cover (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.indexedSchemeStabilizerBound S :=
  (PureShimura2.Auxiliary56.everyAtom.derive_indexed_scheme_bound (S := S) (base_frame_input o) (projective_theta_image_invariance2 o) (chart_bound_scale o) (local_expansion_closure_lemma2 o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (extension_final o) (modular_form_spanning_bound o) (branch_scheme_base o S) (branch_scheme_bound o S) (periodic_set_atom_input o) (hecke_translate_zero_statement o S)).1
theorem stabilizers_scheme_lift (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.StabilizerBoundImplication S :=
  PureShimura2.GeometricPointStabilizers.R.galois_level_bound_of_inputs (S := S) (theta_paired_row_product o) (canonical_heights_finiteness o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (algebraic_integer_galois2 o) (aux_generator_base_input o) (valuation_matrix_bounds3 o) (aux_final_consequence o) (aux_generator_bound o) (bridge_level_step_input o)
theorem stabilizers_scheme_rank (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.reductionToFiniteFamilyBounds S :=
  PureShimura2.GeometricPointStabilizers.R.cartan_embedding (S := S) (adapted_polynomial_basis2 o) (quadratic_projection_bound o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o) (primeFiltration_find o) (integral_scaling_height_bound2 o) (aux_generator_base_input o) (aux_generator_field o) (minimal_lie_domain_galois_transport o) (paired_coordinates_cut_out_by_torsion o) (size_bound o) (bounded_symplectic_diagonalization3 o) (aux_generator_comparison o) (auxGenerator_auxiliary_bound o) (height_size_comparison o) (valuation_matrix_bounds3 o) (bridge_chart_premise o)
theorem ext_implies_split_primes (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.EffectiveLieBound.ExtImpliesSplitPrimes S :=
  PureShimura2.EffectiveLieBound.B.main_statement_of_inputs4 (S := S) (fun _ => (bridge_reduction_step_input o)) (bridge_reduction_setup o) (bridge_reduction_input o) (bridge_reduction_aux_input o) (bridge_reduction_premise o) (bridge_reduction_bound o) (bridge_reduction_derived o)
theorem spectrum_card_tangent_bound (_o : Hypotheses) : PureShimura2.GeometricPointStabilizers.SpectrumCardTangentBound :=
  PureShimura2.GeometricPointStabilizers.HasBoundedProjectiveCoords.spectrumCard_bound_of_tangent_limit
theorem bounded_diagonal_torsion (o : Hypotheses) : PureShimura2.EffectiveLieBound.BoundedDiagonalTorsion :=
  PureShimura2.EffectiveLieBound.DiagonalTorsionFromInverse (finiteness_input_fact2 o)
theorem generic_element_is_strip (o : Hypotheses) : PureShimura2.EffectiveLieBound.GenericElementIsStrip :=
  PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants.kernel_split_of_minimal (finiteness_input_fact2 o) (bridge_reduction_derived o)
theorem top_element_maximizes_spectrum (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.EffectiveLieBound.TopElementMaximizesSpectrum S :=
  PureShimura2.EffectiveLieBound.B.extension_of_inputs (S := S) (fun _ => (bridge_reduction_step_input o)) (bridge_reduction_setup o) (bridge_reduction_input o) (bridge_reduction_aux_input o) (bridge_reduction_premise o) (bridge_reduction_bound o) (bridge_reduction_derived o) (bridge_reduction_estimate o) (scheme_padic_comparison o S)
theorem ext_implies_idempotent_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.EffectiveLieBound.ExtImpliesIdempotentBounds S :=
  PureShimura2.EffectiveLieBound.B.assembled_statement_of_inputs (S := S) (finiteness_input_fact2 o) (spectrum_card_tangent_bound o) (bridge_reduction_premise o) (bridge_reduction_bound o) (bridge_reduction_derived o) (bridge_reduction_estimate o) (bridge_reduction_refined o) (bounded_diagonal_torsion o) (generic_element_is_strip o) (fun _ => (top_element_maximizes_spectrum o S))
theorem prime_to_p_torsion_generation (o : Hypotheses) : PureShimura2.EffectiveLieBound.PrimeToPTorsionGeneration :=
  PureShimura2.EffectiveLieBound.prime_to_p_generation_holds (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (aux_generator_comparison o)
theorem strip_centralizer_structure (o : Hypotheses) : PureShimura2.EffectiveLieBound.StripCentralizerStructure :=
  PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants.centralizer_split_of_minimal (finiteness_input_fact2 o)
theorem fixed_vector_commutation (_o : Hypotheses) : PureShimura2.EffectiveLieBound.FixedVectorCommutation :=
  PureShimura2.EffectiveLieBound.weighted_simplex_statement
theorem bounded_split_prime_for_pairs (_o : Hypotheses) : PureShimura2.PadicLevelBounds.BoundedSplitPrimeForPairs :=
  PureShimura2.PadicLevelBounds.HasBoundedProjectiveCoords.main_statement_of_inputs4
theorem ext_implies_local_data_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.EffectiveLieBound.ExtImpliesLocalDataBounds S :=
  PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem.main_theorem8 (S := S) (prime_to_p_torsion_generation o) (strip_centralizer_structure o) (fixed_vector_commutation o) (bridge_reduction_bound o) (bridge_reduction_setup o) (bounded_diagonal_torsion o) (bounded_split_prime_for_pairs o)
theorem fixes_combined_offsets (o : Hypotheses) : PureShimura2.EffectiveLieBound.FixesCombinedOffsets :=
  PureShimura2.EffectiveLieBound.TransferLemmas.periodPoint2 (adapted_polynomial_basis2 o) (quadratic_projection_bound o)
theorem heights_statement_from_uniform (_o : Hypotheses) : PureShimura2.EffectiveLieBound.heightsStatementFromUniform :=
  PureShimura2.EffectiveLieBound.heights_statement_holds2
theorem nilpotent_bracket_exists (_o : Hypotheses) : PureShimura2.EffectiveLieBound.NilpotentBracketExists :=
  PureShimura2.EffectiveLieBound.A.nilpotent_bracket_of_nonabelian
theorem unipotent_conjugation_separation (o : Hypotheses) : PureShimura2.EffectiveLieBound.UnipotentConjugationSeparation :=
  PureShimura2.EffectiveLieBound.IsCheapDecodable.projection_conj_bound_of_inputs (bounded_split_prime_for_pairs o) (nilpotent_bracket_exists o)
theorem chart_analyticity_implication (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.EffectiveLieBound.ChartAnalyticityImplication S :=
  PureShimura2.EffectiveLieBound.IsCheapDecodable.relfinrank_bounds_of_orbit_card (S := S) (fixes_combined_offsets o) (heights_statement_from_uniform o) (unipotent_conjugation_separation o) (bridge_reduction_estimate o) (prime_to_p_torsion_generation o) (bounded_diagonal_torsion o)
theorem effective_lie_well_formed (_o : Hypotheses) : PureShimura2.EffectiveLieBound.WellFormed :=
  PureShimura2.EffectiveLieBound.wellFormed_holds
theorem frobenius_valuation_existence (_o : Hypotheses) : PureShimura2.EffectiveLieBound.FrobeniusValuationExistence :=
  PureShimura2.EffectiveLieBound.B.derivation_eq_fderiv_chart
theorem local_galois_twist_existence (o : Hypotheses) : PureShimura2.EffectiveLieBound.LocalGaloisTwistExistence :=
  PureShimura2.EffectiveLieBound.AuxiliaryBounds.level_input_of_grading (effective_lie_well_formed o) (bridge_reduction_step_input o) (bridge_reduction_setup o) (frobenius_valuation_existence o)
theorem effective_lie_local_integrality (_o : Hypotheses) : PureShimura2.EffectiveLieBound.LocalIntegrality2 :=
  PureShimura2.EffectiveLieBound.A.auxiliary_bound_of_function_estimate
theorem centralizer_conjugacy_under_perturbation (_o : Hypotheses) : PureShimura2.EffectiveLieBound.CentralizerConjugacyUnderPerturbation :=
  PureShimura2.EffectiveLieBound.A.centralizer_conjugation_statement
theorem galois_twist_normalization (o : Hypotheses) : PureShimura2.EffectiveLieBound.GaloisTwistNormalization :=
  PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent.finiteness_of_wellFormed (effective_lie_well_formed o)
theorem bounded_symplectic_diagonalization_lie (o : Hypotheses) : PureShimura2.EffectiveLieBound.BoundedSymplecticDiagonalization :=
  PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants.exists_iterated_contraction (finiteness_input_fact2 o)
theorem zeta_zeros_reduction (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.EffectiveLieBound.ZetaZerosReduction S :=
  PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent.main_of_inputs5 (S := S) (fun _ => (local_galois_twist_existence o)) (effective_lie_local_integrality o) (centralizer_conjugacy_under_perturbation o) (bridge_reduction_premise o) (galois_twist_normalization o) (effective_lie_well_formed o) (bridge_reduction_estimate o) (prime_to_p_torsion_generation o) (bounded_diagonal_torsion o) (fixes_combined_offsets o) (bounded_symplectic_diagonalization_lie o)
theorem tangent_rank_invariant (_o : Hypotheses) : PureShimura2.EffectiveLieBound.rankInvariant :=
  PureShimura2.EffectiveLieBound.tangent_rank_well_defined
theorem centralizer_conjugation_to_torus (_o : Hypotheses) : PureShimura2.EffectiveLieBound.CentralizerConjugationToTorus :=
  PureShimura2.EffectiveLieBound.A.subspace_conjugation_statement
theorem field_enlargement_reduction (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.EffectiveLieBound.FieldEnlargementReduction S :=
  PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent.evalRight (S := S) (fun _ => (bridge_reduction_step_input o)) (bridge_reduction_setup o) (frobenius_valuation_existence o) (bridge_reduction_premise o) (galois_twist_normalization o) (effective_lie_well_formed o) (bridge_reduction_estimate o) (prime_to_p_torsion_generation o) (bounded_diagonal_torsion o) (fixes_combined_offsets o) (tangent_rank_invariant o) (bounded_symplectic_diagonalization_lie o) (centralizer_conjugation_to_torus o) (projection_bounds_aux o)
theorem unit_orbit_finiteness (_o : Hypotheses) : PureShimura2.EffectiveLieBound.UnitOrbitFiniteness :=
  PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants.estimates_of_bounded_fibers
theorem discrete_value_and_log_height_bounds (o : Hypotheses) : PureShimura2.EffectiveLieBound.DiscreteValueAndLogHeightBounds :=
  PureShimura2.EffectiveLieBound.TorsionValuesFromExplicitBounds (bounded_split_prime_for_pairs o)
theorem uniform_period_bound_reduction (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.EffectiveLieBound.UniformPeriodBoundReduction S :=
  PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem.outputMatrix (S := S) (canonical_heights_finiteness o) (finiteness_input_fact2 o) (unit_orbit_finiteness o) (discrete_value_and_log_height_bounds o) (bridge_reduction_estimate o) (bridge_reduction_bound o) (effective_lie_well_formed o) (fixes_combined_offsets o) (bounded_symplectic_diagonalization_lie o) (bounded_diagonal_torsion o) (prime_to_p_torsion_generation o) (bounded_split_prime_for_pairs o)
theorem bounded_invariant_projector (o : Hypotheses) : PureShimura2.EffectiveLieBound.BoundedInvariantProjector :=
  PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants.consequence_of_common_and_shared (finiteness_input_fact2 o)
theorem effective_lie_main_implication (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.EffectiveLieBound.MainImplication7 S :=
  PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem.trace_duality_and_real_span (S := S) (extension_scheme_base o S) (bridge_reduction_setup o) (bridge_reduction_consequence o) (bounded_split_prime_for_pairs o) (bounded_invariant_projector o) (bounded_diagonal_torsion o) (bridge_reduction_bound o) (polynomial_perturbation_bounds o)
theorem extension_aux (_o : Hypotheses) : PureShimura2.E.PolynomialBoundOfLogDescent :=
  PureShimura2.E.dual_apply_sum_mul_eval
theorem effective_lie_second_assembly_reduction (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.EffectiveLieBound.SecondAssemblyReduction S :=
  PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem.rank_and_reduction_of_inputs (S := S) (extension_scheme_base o S) (bridge_reduction_setup o) (bridge_reduction_consequence o) (bounded_split_prime_for_pairs o) (extension_aux o)
theorem extension_scheme_main (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.E.uniformPeriodWitnessBound S :=
  PureShimura2.GeometricPointStabilizers.uniform_period_witness_bound_of_inputs (S := S) (scheme_padic_comparison o S) (three_term_base_input o) (stabilizers_scheme_degree o S) (stabilizers_scheme_final o S) (scheme_binary_valuation o S) (stabilizers_final o) (stabilizers_scheme_cover o S) (stabilizers_scheme_lift o S) (stabilizers_scheme_rank o S) (ext_implies_split_primes o S) (ext_implies_idempotent_bounds o S) (ext_implies_local_data_bounds o S) (chart_analyticity_implication o S) (zeta_zeros_reduction o S) (field_enlargement_reduction o S) (uniform_period_bound_reduction o S) (effective_lie_main_implication o S) (effective_lie_second_assembly_reduction o S)
theorem top_scheme_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.Top.DomainConstantBound S :=
  PureShimura2.BinaryPolynomial2.everyAtom.all (S := S) (height_bridge_frame_statement o) (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (lattice_index_bound2 o) (preliminary_consequence_input o) (prelim_scaling_input o) (prelim_reduction_hypothesis o) (reduced_metric_complex_bounds o) (prelim_reduction_input o) (atypical_branch o) (atypical_reduction o) (galois_inverse_commutant o) (main_theorem9 o) (theta_standard_rational2 o) (theta_matrix_level_four_fixed o) (theta_paired_row_product o) (bridge_frame_bound o) (finiteness_lie_base_input o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (special_point_countability_and_density o) (algebraic_integer_galois2 o) (bridge_frame_derived o) (bridge_domain_input o) (galois_transport_of_lie_domains o) (bridge_domain_step_input o) (aux_final_consequence o) (aux_generator_bound o) (bridge_chart_input o) (integral_scaling_height_bound2 o) (aux_generator_base_input o) (aux_generator_field o) (minimal_lie_domain_galois_transport o) (paired_coordinates_cut_out_by_torsion o) (size_bound o) (valuation_matrix_bounds3 o) (bounded_symplectic_diagonalization3 o) (number_field_height_props o) (bridge_domain_premise o) (bridge_chart_aux_input o) (finiteness_top_aux_consequence o) (bridge_orbit_premise o) (bridge_orbit_input o) (bridge_orbit_aux_input o) (bridge_orbit_step_input o) (bridge_orbit_setup o) (bridge_filtration_consequence o S) (bridge_reduction_input o) (bridge_reduction_aux_input o) (bridge_reduction_premise o) (fun _ => (bridge_reduction_step_input o)) (bridge_reduction_setup o) (bridge_reduction_estimate o) (bridge_reduction_bound o) (bridge_reduction_derived o) (bridge_reduction_refined o) (bridge_reduction_consequence o) (scheme_padic_comparison o S) (scheme_binary_valuation o S) (extension_scheme_main o S)
theorem uniform_kernel_level_bound (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.uniformKernelLevelBound S :=
  finiteness_top_base_input o (finiteness_top_aux_consequence o) (finiteness_top_assembly_bound o) (finiteness_top_final_consequence o) S (top_scheme_bound o S)
theorem height_encodedChart (_o : Hypotheses) : PureShimura2.H.FinalTheoremReduction :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.ht
theorem galois_transfer_fact (o : Hypotheses) : PureShimura2.G.AnalyticProjectionSections :=
  PureShimura2.AdjointCharts.analytic_charts_of_domain_properties (polynomial_perturbation_bounds o) (n_side_input o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o)
theorem galois_branch_fact (o : Hypotheses) : PureShimura2.G.TranscendenceDegreeComparison :=
  PureShimura2.AdjointCharts.arc_bound_of_chart_properties (holomorphic_transcendence_degree_rules o) (n_side_input o) (domain_automorphism_properties o)
theorem optimal_subvarieties_fact (o : Hypotheses) : MixedShimura2.Special2.GlobalSections2 :=
  MixedShimura2.Special2.projective_height_properties (bounded_field_extension_statement o)
theorem special_core (_o : Hypotheses) : MixedShimura2.Special2.K.LogJacobianHeightBound :=
  MixedShimura2.Special2.K.log_jacobian_height_bound
theorem derivation_height_statement (o : Hypotheses) : MixedShimura2.Special2.DerivationHeightStatement :=
  MixedShimura2.Special2.K.ultrafilter_bound_of_log_jacobian (optimal_subvarieties_fact o) (special_core o)
theorem optimal_subvarieties_statement (o : Hypotheses) : MixedShimura2.TaggedLimitProperty :=
  MixedShimura2.FieldDegreeStatement.generic_criterion_of_specs (generic_point_over_countable o) (primary_structure_input o)
theorem height_from_atom_expansion (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.H.ThetaRatioHeightBound S :=
  PureShimura2.Z.everyAtom.budget (S := S) (projective_theta_image_invariance2 o) (chart_bound_scale o) (side_factor_family o) (height_auxiliary_statement o) (defining_matrix_height_bound3 o) (bounded_wronskian_power_expansion2 o) (degree_height_comparison o) (galois_transfer_fact o) (galois_branch_fact o) (analytic_uniformization o) (number_field_height_props o) (size_bound o) (derivation_height_statement o) (optimal_subvarieties_fact o) (optimal_subvarieties_statement o) (uniformization_quotient o) (exponential_decay_from_grid_zeros o) (height_bridge_frame_statement o) (holomorphic_transcendence_degree_rules o) (lie_analytic_extension o) (key_consistency o) (effective_conductor_inertia_bound o) (uniformHeight_fieldBound o) (theta_paired_row_product o) (integral_scaling_height_bound4 o)
theorem height_uniform_fact (_o : Hypotheses) : PureShimura2.H.SchemeConclusionFromPrimeFamilies :=
  PureShimura2.H.U.prime_sum_height_bound_proof
theorem height_uniform_auxiliary (_o : Hypotheses) : PureShimura2.H.AuxReduction :=
  PureShimura2.H.U.final_assembly4
theorem height_auxiliary_identity (_o : Hypotheses) : PureShimura2.H.ExtendAutomorphismMatchingValuation :=
  PureShimura2.H.IsNoetherNormal.exists_aut_extending_agreement
theorem height_bound_auxiliary (_o : Hypotheses) : PureShimura2.H.GaloisConjugationStatement :=
  PureShimura2.H.ThetaGaloisAction.theta_values_galois_transform
theorem height_comparison_input (o : Hypotheses) : PureShimura2.H.GeneratedFieldDegreeBound :=
  PureShimura2.H.U.hs2 (height_bound_auxiliary o) (base_frame_input o)
theorem height_extension (_o : Hypotheses) : PureShimura2.H.MainReduction10 :=
  PureShimura2.H.E.level_bound
theorem main_assembly_reduction (_o : Hypotheses) : PureShimura2.FinitenessEstimates.MainAssemblyReduction :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.main_assembly_holds
theorem recursive_bound_spec2 (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.recursive_bound_spec :=
  PureShimura2.FunctionalTranscendence.imported_hodge_input
theorem analytic_disc_distortion_bound (_o : Hypotheses) : PureShimura2.H.AnalyticDiscDistortionBound :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.comparisonBound_scale
theorem encodedChart_estimate (_o : Hypotheses) : PureShimura2.FinitenessEstimates.AnalyticDiscChainCover :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.chartWithDiscriminant_holds
theorem encodedChart_extra (_o : Hypotheses) : PureShimura2.FinitenessEstimates.algebraicPeriodicity :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.monoElt
theorem encodedChart_base (_o : Hypotheses) : PureShimura2.FinitenessEstimates.heightComparison3 :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.gram_bound_holds
theorem encodedChart_bound (_o : Hypotheses) : PureShimura2.FinitenessEstimates.periodicCurveChain :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.periodStatement
theorem finiteness_estimates_chart_witness (_o : Hypotheses) : PureShimura2.FinitenessEstimates.PolyGrowthCongruentIsUnipotent :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.unique_up_to_congruence
theorem finiteness_estimates_of_canonical_heights (o : Hypotheses) : PureShimura2.FinitenessEstimates.periodicCurveStatement :=
  encodedChart_bound o (canonical_heights_finiteness o) (chart_bound_scale o) (analytic_disc_distortion_bound o) (encodedChart_base o) (finiteness_estimates_chart_witness o)
theorem finiteness_estimates_lie_analytic (o : Hypotheses) : PureShimura2.FinitenessEstimates.mainChain :=
  PureShimura2.FinitenessEstimates.VariationPullback.weightedColumnBlocks (analyticUniformization_holds o) (uniformization_input2 o) (levelBound_holds o)
theorem connected_cover_transcendence (o : Hypotheses) : PureShimura2.H.ConnectedCoverTranscendence :=
  PureShimura2.H.IsNoetherNormal.assembly_of_height_inputs (canonical_heights_finiteness o) (finiteness_input_fact2 o) (chart_bound_scale o) (level_uniformization_input o) (levelBound_holds o)
theorem graded_family_auxiliary_data (o : Hypotheses) : PureShimura2.FinitenessEstimates.GradedFamilyAuxiliaryData :=
  finiteness_estimates_lie_analytic o (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o) (algebraic_integer_galois2 o) (chart_bound_scale o) (polynomial_growth_of_analytic_discs o) (chart_main_statement o) (connected_cover_transcendence o)
theorem encodedChart_aux (_o : Hypotheses) : PureShimura2.FinitenessEstimates.QuadraticFieldExtensionBound :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.fourPermutations
theorem finiteness_estimates_encoded_witness (_o : Hypotheses) : PureShimura2.FinitenessEstimates.SpanCongruenceBound :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.height_bound_of_growth_and_placement
theorem finiteness_estimates_abelian_heights (o : Hypotheses) : PureShimura2.FinitenessEstimates.BoundedInvariantProjector :=
  PureShimura2.FinitenessEstimates.Ab.consequence_of_common_and_shared (canonical_heights_finiteness o)
theorem estimates_abelian_core (_o : Hypotheses) : PureShimura2.FinitenessEstimates.CoreDichotomyReduction :=
  PureShimura2.FinitenessEstimates.Ab.main_assembly2
theorem estimates_abelian_base (_o : Hypotheses) : PureShimura2.FinitenessEstimates.LatticeCommutantBound :=
  PureShimura2.FinitenessEstimates.Ab.polyBounded_stabilizer_main
theorem finitenessEstimates_canonical (o : Hypotheses) : PureShimura2.FinitenessEstimates.periodBound :=
  estimates_abelian_core o (canonical_heights_finiteness o) (encodedChart_base o) (finiteness_estimates_chart_witness o) (finiteness_estimates_encoded_witness o) (estimates_abelian_base o)
theorem estimates_compatibility_holds (_o : Hypotheses) : PureShimura2.FinitenessEstimates.LieEnvelopeReduction :=
  PureShimura2.FinitenessEstimates.Ab.lieEnvelopeReduction_holds
theorem height_defectIdeal (_o : Hypotheses) : PureShimura2.H.LatticeIndexBound :=
  PureShimura2.H.GradingEigenBounds.defectIdeal
theorem lieEnvelope_dimension (o : Hypotheses) : PureShimura2.FinitenessEstimates.LieEnvelopeDimensionCondition :=
  estimates_compatibility_holds o (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (finiteness_lie_consequence o) (finiteness_estimates_abelian_heights o) (height_defectIdeal o)
theorem encodedChart_witness (_o : Hypotheses) : PureShimura2.FinitenessEstimates.boundedPrimeChain :=
  PureShimura2.FinitenessEstimates.encodedChartWitness.selectCoordinateBlock
theorem finitenessEstimates_holds (o : Hypotheses) : PureShimura2.FinitenessEstimates.BoundedFrobeniusPrime :=
  encodedChart_witness o (analytic_disc_distortion_bound o) (encodedChart_base o)
theorem finitenessEstimates_abelian_holds (_o : Hypotheses) : PureShimura2.FinitenessEstimates.ReductionToMain :=
  PureShimura2.FinitenessEstimates.Ab.hNormSmul
theorem estimates_abelian_combined (o : Hypotheses) : PureShimura2.FinitenessEstimates.gramFH2 :=
  PureShimura2.FinitenessEstimates.Ab.exists_point_coord (chart_bound_scale o) (n_side_input o) (domain_automorphism_properties o)
theorem finiteness_estimates_abelian (_o : Hypotheses) : PureShimura2.FinitenessEstimates.VanishingReduction :=
  PureShimura2.FinitenessEstimates.Ab.vanishingReduction2
theorem finiteness_estimates_assembly (o : Hypotheses) : PureShimura2.FinitenessEstimates.VanishingPropagation :=
  finiteness_estimates_abelian o (canonical_heights_finiteness o) (uniformHeight_core o) (finiteness_estimates_encoded_witness o)
theorem estimates_main (o : Hypotheses) : PureShimura2.FinitenessEstimates.MainReduction3 :=
  finitenessEstimates_abelian_holds o (polynomial_perturbation_bounds o) (three_circles_bound o) (encodedChart_base o) (finitenessEstimates_holds o) (finiteness_estimates_abelian_heights o) (estimates_abelian_combined o) (finiteness_estimates_assembly o)
theorem height_recursive_input (o : Hypotheses) : PureShimura2.H.FinitenessStatement2 :=
  main_assembly_reduction o (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (lie_domain_transport_by_isomorphism o) (recursive_bound_spec2 o) (uniformHeight_statement o) (induced_hom_family_exists2 o) (analytic_disc_distortion_bound o) (encodedChart_estimate o) (encodedChart_extra o) (encodedChart_base o) (finiteness_estimates_of_canonical_heights o) (graded_family_auxiliary_data o) (encodedChart_aux o) (finiteness_estimates_encoded_witness o) (finiteness_estimates_abelian_heights o) (finitenessEstimates_canonical o) (lieEnvelope_dimension o) (finitenessEstimates_holds o) (estimates_main o)
theorem point_map_injective (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.PointMapInjective :=
  PureShimura2.FunctionalTranscendence.matched_implicit_function
theorem level_four_periodic_vectors_fixed (_o : Hypotheses) : PureShimura2.FunctionalTranscendence.LevelFourPeriodicVectorsFixed :=
  PureShimura2.FunctionalTranscendence.component_cover
theorem height_combined_input (o : Hypotheses) : PureShimura2.H.ThetaEquations :=
  PureShimura2.H.U.exists_polynomial_simple_root (key_consistency o)
theorem period_representation_of_chart_bounds3 (o : Hypotheses) : PureShimura2.H.PeriodRepresentationOfChartBounds :=
  PureShimura2.H.E.cast_val_of_dvd (chart_bound_scale o) (chart_uniform_bounds o) (lie_analytic_dvd_input o) (point_map_injective o) (level_four_periodic_vectors_fixed o) (frobenius_degree_input o) (box_aux_index_ext o) (height_combined_input o) (uniformHeight_relation o) (uniformHeight_generators o) (paired_row_sections o)
theorem height_growth_prop (o : Hypotheses) : PureShimura2.H.growthProp :=
  PureShimura2.H.ThetaGaloisAction.zero_add_shift_eq_mixed_add_zero (height_final_input o)
theorem height_growth_of_frobenius (o : Hypotheses) : PureShimura2.H.sourceThreeBounds :=
  PureShimura2.H.E.admissible_of_index (frobenius_degree_input o) (atom_filtration o) (binary_field o) (height_growth_prop o)
theorem homogeneous_height_comparison3 (o : Hypotheses) : PureShimura2.H.HomogeneousHeightComparison :=
  PureShimura2.H.E.height_bound_of_coordinate_selection (chart_auxiliary_fact o) (local_expansion_product o) (box_aux_index_ext o) (scheme_setting_applied o) (exponential_decay_from_grid_zeros o)
theorem height_principal (_o : Hypotheses) : PureShimura2.H.PrimeAvoidanceFiniteness :=
  PureShimura2.H.AuxiliaryAlgebra.noether_normalization2
theorem height_from_principal (o : Hypotheses) : PureShimura2.H.residueSeparationFromInputs :=
  PureShimura2.H.SpecializationSeparation.linear_combination_not_torsion (height_principal o)
theorem height_secondary_input (o : Hypotheses) : PureShimura2.H.SlotPermutationRigidity :=
  PureShimura2.H.ConjugateThetaCoordinates.card_ringHom_le_finrank2 (height_bridge_frame_statement o) (degree_height_comparison o)
theorem height_term (_o : Hypotheses) : PureShimura2.H.PolynomialGrowthBound2 :=
  PureShimura2.H.EffectiveNullstellensatz4.bound_of_combined_polynomial_families
theorem height_combined_estimate (o : Hypotheses) : PureShimura2.H.explicitStabilizerConstants :=
  height_from_principal o (height_combined_input o) (height_secondary_input o) (height_term o)
theorem height_estimate_input (o : Hypotheses) : PureShimura2.H.AuxiliaryVanishing :=
  PureShimura2.H.U.generated_field_separation_holds (height_bound_auxiliary o) (base_frame_input o) (height_combined_estimate o)
theorem height_regularity_fact (o : Hypotheses) : PureShimura2.H.TaggedLimitProperty :=
  PureShimura2.H.E.ultralimitFiltration (local_expansion_product o) (height_growth_prop o) (joint_index_input o)
theorem height_statement_fact (o : Hypotheses) : PureShimura2.H.TranslationBoundsAndSubmoduleCriterion :=
  PureShimura2.H.E.main_step (local_expansion_product o) (joint_index_input o)
theorem canonical_heights_holds2 (o : Hypotheses) : PureShimura2.H.CanonicalHeights2 :=
  height_extension o (height_recursive_input o) (period_representation_of_chart_bounds3 o) (height_growth_of_frobenius o) (height_comparison_input o) (homogeneous_height_comparison3 o) (height_estimate_input o) (height_regularity_fact o) (height_statement_fact o) (rescale_unit o) (joint_index_input o) (joint_rescale_input o) (rounded_average o) (joint_rounding_input o) (recursive_bound_spec2 o)
theorem height_atom_bound (o : Hypotheses) : PureShimura2.H.SchemeClassFromZeroBound :=
  height_uniform_auxiliary o (frobenius_projective_filtration_fact o) (frobeniusFiltration_atom o) (atom_star o) (uniformHeight_relation o) (frobenius_relation_consequence o) (frobenius_atom_consequence o) (uniform_height_inertia_component o) (height_auxiliary_identity o) (height_comparison_input o) (canonical_heights_holds2 o)
theorem height_unit (_o : Hypotheses) : PureShimura2.H.inertiaPrimeFamilyFromInputs :=
  PureShimura2.H.U.main_of_theta
theorem residueSubspaceFamily_true (o : Hypotheses) : PureShimura2.H.ResidueSubspaceFamily true :=
  height_unit o (height_bound_auxiliary o) (height_combined_estimate o) (integral_conjugate o) (bounded_field_extension_statement o)
theorem height_unit_base2 (_o : Hypotheses) : PureShimura2.H.otherPrimeFamilyFromInputs :=
  PureShimura2.H.U.other_prime_family
theorem noetherNormal_holds (_o : Hypotheses) : PureShimura2.H.TowerCompletionExists :=
  PureShimura2.H.IsNoetherNormal.statement_holds
theorem height_bridge_fact (_o : Hypotheses) : PureShimura2.H.ValuationSeparationAssembly :=
  PureShimura2.H.LocalExpansionGalois.jacobson_etale_lifts_localize
theorem height_auxiliary_bound (_o : Hypotheses) : PureShimura2.H.KummerInertiaRootGeneration :=
  PureShimura2.H.AuxiliaryAlgebra.pairModel_property
theorem height_bound_input (_o : Hypotheses) : PureShimura2.H.DifferenceCoefficientValuationBound :=
  PureShimura2.H.IsNoetherNormal.factorial_coeff_valuation_small
theorem noetherNormal_nSide (_o : Hypotheses) : PureShimura2.N.InertiaAutomorphismRoot :=
  PureShimura2.H.IsNoetherNormal.key_lemma_holds
theorem height_shift_combined (o : Hypotheses) : PureShimura2.H.jacobsonEtaleLiftsUnderLocalization :=
  height_bridge_fact o (height_bound_auxiliary o) (height_secondary_input o) (height_combined_estimate o) (height_auxiliary_identity o) (height_auxiliary_bound o) (height_bound_input o) (noetherNormal_nSide o)
theorem residueSubspaceFamily_false (o : Hypotheses) : PureShimura2.H.ResidueSubspaceFamily false :=
  height_unit_base2 o (height_principal o) (height_combined_input o) (noetherNormal_holds o) (height_shift_combined o) (bounded_common_field_extension3 o) (bounded_field_extension_statement o)
theorem height_auxiliary_input (_o : Hypotheses) : PureShimura2.H.CellCommutationForAllSchemes :=
  PureShimura2.H.CellCommutation.isActiveSlot
theorem heightSubmodule_mainImplication (_o : Hypotheses) : PureShimura2.heightSubmodule.mainImplication :=
  PureShimura2.heightSubmodule.ValuationConjugation.block_statements_of_torsion_inputs
theorem height_base_holds (o : Hypotheses) : PureShimura2.H.levelBoundFromInputs :=
  PureShimura2.H.LevelBoundAlgebraic.level_bound_of_automorphisms_and_theta_base (base_frame_input o) (canonical_heights_finiteness o) (finitely_generated_base o)
theorem height_bridge_statement (o : Hypotheses) : PureShimura2.H.OrbitDensityOnSubvarieties :=
  PureShimura2.H.SubvarietyAssembly.main_of_subvariety_core (n_side_input o) (energy_valuation_bounds o) (theta_algebraicity_from_torsion o) (local_finiteness_and_translate_lifting o) (height_family_property o)
theorem uniformLevelBound_holds (o : Hypotheses) : PureShimura2.H.uniformLevelBound :=
  height_base_holds o (lie_comparison o) (lie_domain_fact o) (n_side_input o) (domain_automorphism_properties o) (height_bridge_statement o)
theorem height_principal_variant (_o : Hypotheses) : PureShimura2.H.LargePrimeDividesPolyValue :=
  PureShimura2.H.AuxiliaryAlgebra.paired_common_condition_proof
theorem height_submodule_torsion (o : Hypotheses) : PureShimura2.heightSubmodule.scaledIntegralityTransitivity :=
  PureShimura2.heightSubmodule.SpecialPointStabilizer.algebraic_of_fiber_relation (height_torsion_base o) (height_principal_variant o)
theorem height_submodule_final (o : Hypotheses) : PureShimura2.heightSubmodule.FiniteCosetRepresentatives :=
  PureShimura2.heightSubmodule.E.exists_coset_representatives4 (bounded_symplectic_diagonalization3 o) (algebraic_integer_galois2 o)
theorem height_submodule_basis (_o : Hypotheses) : PureShimura2.heightSubmodule.BoundedLocalDataPrimes :=
  PureShimura2.heightSubmodule.E.main_theorem8
theorem height_submodule_input (_o : Hypotheses) : PureShimura2.heightSubmodule.WitnessOfCongruenceData :=
  PureShimura2.heightSubmodule.E.component2
theorem height_submodule_comparison (o : Hypotheses) : PureShimura2.heightSubmodule.TwistedWronskianAutomorphy :=
  PureShimura2.heightSubmodule.P.bounded_growth (lie_comparison o) (lie_domain_fact o) (projective_theta_image_invariance2 o) (canonical_heights_finiteness o) (bounded_wronskian_power_expansion2 o) (aux_generator_special_linear o)
theorem torsion_reduction_rigidity2 (o : Hypotheses) : PureShimura2.heightSubmodule.TorsionReductionRigidity :=
  PureShimura2.heightSubmodule.Q.twisted_wronskian_coset_rigidity (projective_theta_image_invariance2 o) (aux_generator_input_fact o) (bounded_symplectic_diagonalization3 o)
theorem heightSubmodule_extension (_o : Hypotheses) : PureShimura2.heightSubmodule.AnnihilatingPolyAssembly :=
  PureShimura2.heightSubmodule.E.joint_consequence_of_inputs
theorem height_submodule_auxiliary (_o : Hypotheses) : PureShimura2.heightSubmodule.HomogeneousZeroEstimate :=
  PureShimura2.heightSubmodule.ExpansionCoefficientBounds.homogeneous_zero_estimate
theorem heightSubmodule_chart (_o : Hypotheses) : PureShimura2.heightSubmodule.HeightBoundedSubspaces :=
  PureShimura2.heightSubmodule.encodedChartWitness.trace_bound_theorem
theorem height_submodule_bridge (o : Hypotheses) : PureShimura2.heightSubmodule.ExistsLocalDifferentialModel :=
  PureShimura2.heightSubmodule.Q.exists_local_differential_model (projective_theta_image_invariance2 o) (defining_matrix_height_bound3 o)
theorem heightSubmodule_holds (o : Hypotheses) : PureShimura2.heightSubmodule.SpecialPointExpandingStabilizer :=
  PureShimura2.heightSubmodule.SpecialPointStabilizer.special_point_expanding_stabilizer (height_torsion_base o) (height_principal_variant o)
theorem heightSubmodule_chart_base (_o : Hypotheses) : PureShimura2.heightSubmodule.SimultaneousDiagonalization :=
  PureShimura2.heightSubmodule.encodedChartWitness.norm_charpoly_root_le
theorem heightSubmodule_coefficient_bound (_o : Hypotheses) : PureShimura2.heightSubmodule.DifferentialJetSizeBound :=
  PureShimura2.heightSubmodule.ExpansionCoefficientBounds.differential_jet_size_bound
theorem heightSubmodule_coefficients (_o : Hypotheses) : PureShimura2.heightSubmodule.WronskianJetSizeBound :=
  PureShimura2.heightSubmodule.ExpansionCoefficientBounds.wronskian_jet_size_bound
theorem height_submodule_primary (o : Hypotheses) : PureShimura2.heightSubmodule.auxiliaryConstruction :=
  PureShimura2.heightSubmodule.P.matrix_point_norm_two_sided (height_bridge_frame_statement o) (lie_comparison o) (lie_domain_fact o) (projective_theta_image_invariance2 o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (special_point_countability_and_density o) (inertia_finiteness2 o) (bounded_wronskian_power_expansion2 o) (aux_generator_input_fact o) (aux_generator_reduction o) (aux_generator_special_linear o) (size_bound o) (number_field_height_props o) (height_submodule_bridge o) (heightSubmodule_holds o) (heightSubmodule_chart_base o) (heightSubmodule_coefficient_bound o) (heightSubmodule_coefficients o)
theorem height_submodule_degree (o : Hypotheses) : PureShimura2.heightSubmodule.DoubleCoverWithSmallBoundary :=
  heightSubmodule_extension o (n_side_input o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (finiteness_degree_family o) (degree_height_comparison o) (projective_theta_image_invariance2 o) (height_submodule_auxiliary o) (heightSubmodule_chart o) (height_submodule_final o) (height_submodule_estimate o) (height_submodule_comparison o) (height_submodule_primary o)
theorem height_bound_for_set (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.H.uniformCoordinateSystemBound S :=
  heightSubmodule_mainImplication o (canonical_heights_finiteness o) (special_point_countability_and_density o) (chart_bound_scale o) (projective_theta_image_invariance2 o) (aux_generator_base_input o) (size_bound o) (number_field_height_props o) (uniformLevelBound_holds o) (height_submodule_torsion o) (height_submodule_final o) (height_submodule_basis o) (height_submodule_input o) (height_submodule_secondary o) (height_submodule_comparison o) (torsion_reduction_rigidity2 o) (height_submodule_degree o) S
theorem companion_branch_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.uniformHeightOrSubspace S :=
  PureShimura2.FinitenessEstimates.hFourLe4 (S := S) (height_encodedChart o) (fun S => (height_from_atom_expansion o S)) (height_uniform_fact o) (polynomial_perturbation_bounds o) (effective_conductor_inertia_bound o) (height_atom_bound o) (residueSubspaceFamily_true o) (residueSubspaceFamily_false o) (height_auxiliary_input o) (galois_transport_of_lie_domains o) (aux_final_consequence o) (fun S => (height_bound_for_set o S)) (uniform_kernel_level_bound o S)
theorem uniformZilberPink_of_hypotheses (o : Hypotheses) : ZilberPinkReduction.UniformZilberPink :=
  Nonempty.elim (rank_structure o) fun S => ZilberPinkReduction.uniform_zilber_pink_of_reduction (S := S) (zilberPink_reduction_holds o) (uniform_kernel_level_bound o S) (companion_branch_scheme o S)

theorem hEstimate13 : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds → PureShimura2.ZilberPink2 := fun h => uniformZilberPink_of_hypotheses ⟨h.zeroFreeRegion, h.ch⟩ ()
end FinitenessBranchBridge
