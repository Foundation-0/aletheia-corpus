/- Reading edition
Packages the chain of implications between auxiliary propositions and the full collection
of auxiliary results, then combines the implications with base existence and Galois
transport inputs to obtain every result.
-/

import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

structure AuxiliaryImplications : Prop where
  coefficientNormInput : Siegel2.coefficientNorm2
  gramDeterminantBounds : Siegel2.coefficientNorm2 → Siegel2.GramDeterminantBounds
  estimates : Siegel2.hCoordBounds
  localUniformization : Siegel2.coefficientNorm2 → Siegel2.hCoordBounds → Siegel2.LocalUniformization
  polynomialPerturbationBounds : Siegel2.coefficientNorm2 → Siegel2.hCoordBounds → Siegel2.SpecialLieStructure
  gradientInput : Siegel2.SiegelCoordinateChart
  subalgebraGradientModels : Siegel2.coefficientNorm2 → Siegel2.hCoordBounds → Siegel2.SpecialLieStructure → Siegel2.SiegelCoordinateChart → Siegel2.TangentSymplecticCorrespondence
  valuationInput4 : Siegel2.TangentDoublingPolynomial
  gradientValuationEstimates : Siegel2.coefficientNorm2 → Siegel2.hCoordBounds → Siegel2.SpecialLieStructure → Siegel2.SiegelCoordinateChart → Siegel2.TangentSymplecticCorrespondence → Siegel2.TangentDoublingPolynomial → Siegel2.MemSubvarietyIffCoordInSlice
  energyValuationBounds : Siegel2.coefficientNorm2 → Siegel2.hCoordBounds → Siegel2.SpecialLieStructure → Siegel2.SiegelCoordinateChart → Siegel2.TangentSymplecticCorrespondence → Siegel2.MemSubvarietyIffCoordInSlice → Siegel2.SubvarietyBasicProperties
  uniformEnergyEstimates : Siegel2.coefficientNorm2 → Siegel2.hCoordBounds → Siegel2.LocalUniformization → Siegel2.SpecialLieStructure → Siegel2.SubvarietyBasicProperties → Siegel2.MinimalLieDomainProperties
  blockLieProducts : Siegel2.coefficientNorm2 → Siegel2.hCoordBounds → Siegel2.LocalUniformization → Siegel2.SpecialLieStructure → Siegel2.TangentSymplecticCorrespondence → Siegel2.SubvarietyBasicProperties → Siegel2.BlockLieProducts
  localGramBounds : Siegel2.coefficientNorm2 → Siegel2.GramDeterminantBounds → Siegel2.hCoordBounds → Siegel2.LocalUniformization → Siegel2.LieDomainTransportByIsomorphism
  blockPerturbationEstimates : Siegel2.coefficientNorm2 → Siegel2.hCoordBounds → Siegel2.SpecialLieStructure → Siegel2.BlockLieProducts → Siegel2.TorsionCriterion
  gradientEnergyEstimates : Siegel2.coefficientNorm2 → Siegel2.GramDeterminantBounds → Siegel2.hCoordBounds → Siegel2.SiegelCoordinateChart → Siegel2.TangentSymplecticCorrespondence → Siegel2.MemSubvarietyIffCoordInSlice → Siegel2.SubvarietyBasicProperties → Siegel2.SubvarietyContainsLines
  uniformBlockEstimates : Siegel2.coefficientNorm2 → Siegel2.hCoordBounds → Siegel2.LocalUniformization → Siegel2.SpecialLieStructure → Siegel2.SiegelCoordinateChart → Siegel2.TangentSymplecticCorrespondence → Siegel2.MemSubvarietyIffCoordInSlice → Siegel2.SubvarietyBasicProperties → Siegel2.BlockLieProducts → Siegel2.SpecialPointCountabilityAndDensity
  blockComparison : Siegel2.coefficientNorm2 → Siegel2.hCoordBounds → Siegel2.LocalUniformization → Siegel2.TangentSymplecticCorrespondence → Siegel2.SubvarietyBasicProperties → Siegel2.BlockLieProducts → Siegel2.SpecialPointsCountableRigid
  weightedSlTwoNormEstimate : Siegel2.WeightedSlTwoNormEstimate
  weightedMaximum : Siegel2.WeightedSlTwoNormEstimate → Siegel2.WeightedMaximum
  substitutionInput : Siegel2.ReducedBoundProperties
  weightedNormConsequences : Siegel2.WeightedSlTwoNormEstimate → Siegel2.placesFour
  substitutionInvariance : Siegel2.WeightedSlTwoNormEstimate → Siegel2.WeightedMaximum → Siegel2.ReducedBoundProperties → Siegel2.TraceBoundedConjugatesInSet
  substitutionEstimates : Siegel2.coefficientNorm2 → Siegel2.hCoordBounds → Siegel2.SpecialLieStructure → Siegel2.WeightedSlTwoNormEstimate → Siegel2.ReducedBoundProperties → Siegel2.placesFour → Siegel2.TraceBoundedConjugatesInSet → Siegel2.QuadraticProjectionBound
  orbitClosedness : Siegel2.coefficientNorm2 → Siegel2.GramDeterminantBounds → Siegel2.ReducedBoundProperties → Siegel2.placesFour → Siegel2.TraceBoundedConjugatesInSet → Siegel2.FinitenessStatement
  tangentLift : Siegel2.ReductionTheoryFacts
  perturbationComparison : Siegel2.hCoordBounds → Siegel2.SpecialLieStructure → Siegel2.QuadraticProjectionBound → Siegel2.FiniteCompatibleSubspacesAtLevel
  orbitDistance : Siegel2.coefficientNorm2 → Siegel2.hCoordBounds → Siegel2.CentralizerTransposeConstancy
  orbitComparison : Siegel2.coefficientNorm2 → Siegel2.GramDeterminantBounds → Siegel2.hCoordBounds → Siegel2.LocalUniformization → Siegel2.SpecialLieStructure → Siegel2.SubvarietyBasicProperties → Siegel2.LieDomainTransportByIsomorphism → Siegel2.placesFour → Siegel2.TraceBoundedConjugatesInSet → Siegel2.CentralizerTransposeConstancy → Siegel2.FiniteCompatibleSubspacesAtLevel → Siegel2.FiniteTranslatesMeetingReducedSet
  tangentEnergyEstimates : Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.LieDomainTransportByIsomorphism → Siegel2.ReductionTheoryFacts → Siegel2.FiniteTranslatesMeetingReducedSet → Siegel2.LocalFinitenessAndTranslateLifting
  tangentComparison : Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.LieDomainTransportByIsomorphism → Siegel2.ReductionTheoryFacts → Siegel2.LocalFinitenessAndTranslateLifting → Siegel2.GeneralPositionDensity
  iterationInput : Siegel2.HolomorphicImpliesContDiffOne
  iterationBounds : Siegel2.HolomorphicImpliesContDiffOne → Siegel2.AlgebraicLocusFromLocalCharts
  firstAuxIndex : Siegel2.placesFour → Siegel2.FirstAuxIndex
  adaptedBasisEstimates : Siegel2.ThetaBaseExistence → Siegel2.AdaptedPolynomialBasis → Siegel2.FirstAuxIndex → Siegel2.FrobeniusGradingExists
  secondAuxIndex : Siegel2.GramDeterminantBounds → Siegel2.SecondAuxIndex
  gradientStability : Siegel2.SiegelCoordinateChart → Siegel2.TangentSymplecticCorrespondence → Siegel2.MemSubvarietyIffCoordInSlice → Siegel2.hHost
  transcendenceDerivations : Siegel2.hFamily7
  derivationDescent : Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.LieDomainTransportByIsomorphism → Siegel2.SubvarietyContainsLines → Siegel2.ReductionTheoryFacts → Siegel2.FiniteTranslatesMeetingReducedSet → Siegel2.SecondAuxIndex → Siegel2.hFamilyBound2
  dependenceInput : Siegel2.HolomorphicCircleSamplingBound
  dependenceEstimates : Siegel2.HolomorphicCircleSamplingBound → Siegel2.AnalyticRigidity
  secondIndexEstimates : Siegel2.SecondAuxIndex → Siegel2.ChartPullbackAndThetaConeImmersion
  coordinateDependenceTransfer2 : Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.SecondAuxIndex → Siegel2.hHost → Siegel2.hFamily7 → Siegel2.hFamilyBound2 → Siegel2.AnalyticRigidity → Siegel2.ChartPullbackAndThetaConeImmersion → Siegel2.coordinateDependenceTransfer
  coordinateDependence : Siegel2.hHost → Siegel2.hFamily7 → Siegel2.ChartPullbackAndThetaConeImmersion → Siegel2.coordinateDependenceTransfer → Siegel2.ConeVanishingIdealPrimeDependence
  localLogApproxAndSeparation : Siegel2.GramDeterminantBounds → Siegel2.ReductionTheoryFacts → Siegel2.SecondAuxIndex → Siegel2.LocalLogApproximationAndSeparation
  projectiveThetaImageInvariance : Siegel2.AlgebraicLocusFromLocalCharts → Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.LocalFinitenessAndTranslateLifting → Siegel2.SecondAuxIndex → Siegel2.hHost → Siegel2.ConeVanishingIdealPrimeDependence → Siegel2.ChartPullbackAndThetaConeImmersion → Siegel2.LocalLogApproximationAndSeparation → Siegel2.ProjectiveThetaImageInvariance
  dominatesNineAckIterates : Siegel2.HolomorphicImpliesContDiffOne → Siegel2.DominatesNineAckIterates
  adjointInput : Siegel2.F.LevelThreeSpecialSetSpec
  adjointPairs : Siegel2.F.LevelThreeSpecialSetSpec → Siegel2.F.AdjointPairs
  exponentialDecayFromGridZeros : Siegel2.F.hMulBound6
  domainAutomorphismProperties2 : Siegel2.F.domainAutomorphismProperties
  automorphismEstimates : Siegel2.F.domainAutomorphismProperties → Siegel2.F.GaloisTransitivity
  automorphismConsequences : Siegel2.F.domainAutomorphismProperties → Siegel2.F.GenericPointOverCountable
  adjointEstimates : Siegel2.F.LevelThreeSpecialSetSpec → Siegel2.F.BoundedDegreeSpecialization
  thetaHeightParallelogramBounds : Siegel2.F.hNPos4
  approximateQuadraticFormPrinciple : Siegel2.F.hNPos4 → Siegel2.F.ApproximateQuadraticFormPrinciple
  pairedFlagTransfer : Siegel2.F.HasPairedFlagTransfer
  thetaHeightEstimates : Siegel2.F.hNPos4 → Siegel2.F.QuotientByGroupTransfer
  operatorAnticommutators : Siegel2.F.OperatorAnticommutators
  adjointOperatorEstimates : Siegel2.F.AdjointPairs → Siegel2.F.OperatorAnticommutators → Siegel2.F.ModelDimensionFormula
  dyadicInput : Siegel2.F.ProductExpansionNormBounds
  binaryPolynomial : Siegel2.F.AdjointPairs → Siegel2.F.OperatorAnticommutators → Siegel2.F.ModelDimensionFormula → Siegel2.F.hMulBound6 → Siegel2.F.GenericPointOverCountable → Siegel2.F.BinaryPolynomial2
  dyadicThetaDependence : Siegel2.F.hNPos4 → Siegel2.F.HasPairedFlagTransfer → Siegel2.F.ModelDimensionFormula → Siegel2.F.ProductExpansionNormBounds → Siegel2.F.BinaryPolynomial2 → Siegel2.F.hErrorNonneg2
  dyadicDependenceExtension : Siegel2.F.BoundedDegreeSpecialization → Siegel2.F.OperatorAnticommutators → Siegel2.F.ProductExpansionNormBounds → Siegel2.F.hMulBound6 → Siegel2.F.BinaryPolynomial2 → Siegel2.F.hErrorNonneg2 → Siegel2.F.hProductNonneg2
  automorphismDependence : Siegel2.F.GaloisTransitivity → Siegel2.F.hErrorNonneg2 → Siegel2.F.hFirstProduct2
  dyadicHeightEstimates : Siegel2.F.hNPos4 → Siegel2.F.AdjointPairs → Siegel2.F.OperatorAnticommutators → Siegel2.F.ModelDimensionFormula → Siegel2.F.BinaryPolynomial2 → Siegel2.F.hErrorNonneg2 → Siegel2.F.hRate2
  dyadicDependenceConsequences : Siegel2.F.domainAutomorphismProperties → Siegel2.F.GaloisTransitivity → Siegel2.F.hNPos4 → Siegel2.F.AdjointPairs → Siegel2.F.OperatorAnticommutators → Siegel2.F.ModelDimensionFormula → Siegel2.F.ProductExpansionNormBounds → Siegel2.F.BinaryPolynomial2 → Siegel2.F.hErrorNonneg2 → Siegel2.F.hProductNonneg2 → Siegel2.F.hFirstProduct2 → Siegel2.F.hRate2 → Siegel2.F.OptimalFinitenessFromBounds
  theta_translation_level_mono2 : Siegel2.GramDeterminantBounds → Siegel2.ThetaTranslationAndLevelMonotonicity
  matrixHeightBounds : Siegel2.SecondAuxIndex → Siegel2.DefiningMatrixHeightBound
  thetaInvarianceConsequences : Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.SecondAuxIndex → Siegel2.hHost → Siegel2.hFamily7 → Siegel2.ConeVanishingIdealPrimeDependence → Siegel2.ChartPullbackAndThetaConeImmersion → Siegel2.DominatesNineAckIterates → Siegel2.ProjectiveThetaImageInvariance → Siegel2.DefiningMatrixHeightBound → Siegel2.F.AdjointPairs → Siegel2.F.OperatorAnticommutators → Siegel2.F.ModelDimensionFormula → Siegel2.LieDomainAlgebraicityAndIrreducibility
  arithmetic_computability2 : Siegel2.GramDeterminantBounds → Siegel2.GaloisSymplecticActionTransport → Siegel2.GaloisInverseAndCommutantTransport → Siegel2.ArithmeticComputability
  point_morphisms2 : Siegel2.ThetaTranslationAndLevelMonotonicity → Siegel2.ConjugateExistenceAtEveryLevel → Siegel2.ArithmeticComputability → Siegel2.PointMorphisms
  galoisInput : Siegel2.LevelFourPeriodicVectorsFixed
  algebraicIntegerGalois : Siegel2.coefficientNorm2 → Siegel2.GramDeterminantBounds → Siegel2.hCoordBounds → Siegel2.SubvarietyBasicProperties → Siegel2.MinimalLieDomainProperties → Siegel2.LieDomainTransportByIsomorphism → Siegel2.CentralizerTransposeConstancy → Siegel2.LevelFourPeriodicVectorsFixed → Siegel2.hTwoLeC
  integral_kernel_lifting_holds : Siegel2.IntegralKernelLifting
  field_embedding_transfer6 : Siegel2.hCoordBounds → Siegel2.IntegralKernelLifting → Siegel2.FieldEmbeddingTransfer
  diagonal_absolute_value_estimates4 : Siegel2.GramDeterminantBounds → Siegel2.LieDomainTransportByIsomorphism → Siegel2.LocalFinitenessAndTranslateLifting → Siegel2.SecondAuxIndex → Siegel2.GaloisCompositionAndLevelFourAction → Siegel2.ThetaTranslationAndLevelMonotonicity → Siegel2.LieDomainAlgebraicityAndIrreducibility → Siegel2.PointMorphisms → Siegel2.F.HasPairedFlagTransfer → Siegel2.DiagonalAbsoluteValueEstimates
  valuative_certificate4 : Siegel2.GramDeterminantBounds → Siegel2.hCoordBounds → Siegel2.LocalUniformization → Siegel2.SpecialLieStructure → Siegel2.MinimalLieDomainProperties → Siegel2.ArithmeticComputability → Siegel2.hTwoLeC → Siegel2.IntegralKernelLifting → Siegel2.FieldEmbeddingTransfer → Siegel2.ValuativeCertificate
  leaf_pullback_axiom2 : Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.MinimalLieDomainProperties → Siegel2.GeneralPositionDensity → Siegel2.SecondAuxIndex → Siegel2.GaloisCompositionAndLevelFourAction → Siegel2.DefiningMatrixHeightBound → Siegel2.LieDomainAlgebraicityAndIrreducibility → Siegel2.PointMorphisms → Siegel2.DiagonalAbsoluteValueEstimates → Siegel2.ValuativeCertificate → Siegel2.F.HasPairedFlagTransfer → Siegel2.growthStatement
  supporting_conditions3 : Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.MinimalLieDomainProperties → Siegel2.LieDomainTransportByIsomorphism → Siegel2.LocalFinitenessAndTranslateLifting → Siegel2.SecondAuxIndex → Siegel2.LieDomainAlgebraicityAndIrreducibility → Siegel2.ArithmeticComputability → Siegel2.PointMorphisms → Siegel2.FieldEmbeddingTransfer → Siegel2.DiagonalAbsoluteValueEstimates → Siegel2.growthStatement → Siegel2.F.HasPairedFlagTransfer → Siegel2.ConjugateSubvarietyExistence
  eventual_form_representation5 : Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.MinimalLieDomainProperties → Siegel2.LieDomainTransportByIsomorphism → Siegel2.LocalFinitenessAndTranslateLifting → Siegel2.ArithmeticComputability → Siegel2.hTwoLeC → Siegel2.FieldEmbeddingTransfer → Siegel2.growthStatement → Siegel2.ConjugateSubvarietyRigidity
  inertia_finiteness4 : Siegel2.hCoordBounds → Siegel2.LocalUniformization → Siegel2.GaloisInverseAndCommutantTransport → Siegel2.ArithmeticComputability → Siegel2.IntegralKernelLifting → Siegel2.InertiaFiniteness
  final_assembly5 : Siegel2.FrobeniusGradingExists → Siegel2.PrimeFiltrationFamily → Siegel2.LocalUniformization → Siegel2.SubvarietyBasicProperties → Siegel2.MinimalLieDomainProperties → Siegel2.BlockLieProducts → Siegel2.SpecialPointCountabilityAndDensity → Siegel2.SpecialPointsCountableRigid → Siegel2.ArithmeticComputability → Siegel2.FieldEmbeddingTransfer → Siegel2.ConjugateSubvarietyExistence → Siegel2.ConjugateSubvarietyRigidity → Siegel2.InertiaFiniteness → Siegel2.GaloisTransportOfLieDomains
  comparisonConsequences : Siegel2.SpecialPointsCountableRigid → Siegel2.ThetaTranslationAndLevelMonotonicity → Siegel2.InertiaFiniteness → Siegel2.F.GaloisTransitivity → Siegel2.ThetaGaloisTransportAndAlgebraicity
  blockEnergyComparison : Siegel2.GramDeterminantBounds → Siegel2.LocalUniformization → Siegel2.SubvarietyBasicProperties → Siegel2.BlockLieProducts → Siegel2.LieDomainTransportByIsomorphism → Siegel2.SecondAuxIndex → Siegel2.LieDomainAlgebraicityAndIrreducibility → Siegel2.LevelThreeSpecialSetDescription
  blockHeightEstimates : Siegel2.coefficientNorm2 → Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.BlockLieProducts → Siegel2.LieDomainTransportByIsomorphism → Siegel2.SpecialPointCountabilityAndDensity → Siegel2.FiniteCompatibleSubspacesAtLevel → Siegel2.SecondAuxIndex → Siegel2.LieDomainAlgebraicityAndIrreducibility → Siegel2.F.ProductExpansionNormBounds → Siegel2.GaloisTransportOfLieDomains → Siegel2.ThetaGaloisTransportAndAlgebraicity → Siegel2.LevelThreeSpecialSetDescription → Siegel2.ThetaSpecialSetSpecification
  existsUnitJacobianMinor2 : Siegel2.existsUnitJacobianMinor
  jacobianInput2 : Siegel2.HolomorphicTranscendenceDegreeRules
  jacobianMinorEstimates : Siegel2.existsUnitJacobianMinor → Siegel2.HolomorphicTranscendenceDegreeRules → Siegel2.TranscendenceBoundFromTangentKernel
  blockGradientEstimates : Siegel2.coefficientNorm2 → Siegel2.hCoordBounds → Siegel2.SpecialLieStructure → Siegel2.SiegelCoordinateChart → Siegel2.TangentSymplecticCorrespondence → Siegel2.BlockLieProducts → Siegel2.SliceAndProjectionIdentities
  jacobianGradientComparison : Siegel2.SiegelCoordinateChart → Siegel2.TangentSymplecticCorrespondence → Siegel2.MemSubvarietyIffCoordInSlice → Siegel2.TranscendenceBoundFromTangentKernel → Siegel2.HolomorphicTranscendenceDegreeRules → Siegel2.SliceAndProjectionIdentities → Siegel2.HeightSizeComparisons
  thetaOperatorEstimates : Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.BlockLieProducts → Siegel2.SecondAuxIndex → Siegel2.DefiningMatrixHeightBound → Siegel2.LieDomainAlgebraicityAndIrreducibility → Siegel2.F.AdjointPairs → Siegel2.F.OperatorAnticommutators → Siegel2.F.ModelDimensionFormula → Siegel2.F.hNPos4 → Siegel2.LevelThreeSpecialSetDescription → Siegel2.HeightSizeComparisons → Siegel2.hMulLe17
  torsionValues : Siegel2.GramDeterminantBounds → Siegel2.LieDomainTransportByIsomorphism → Siegel2.SecondAuxIndex → Siegel2.F.HasPairedFlagTransfer → Siegel2.LevelThreeSpecialSetDescription → Siegel2.hBetaLe5
  torsionConsequences : Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.BlockLieProducts → Siegel2.LieDomainTransportByIsomorphism → Siegel2.TorsionCriterion → Siegel2.QuadraticProjectionBound → Siegel2.SecondAuxIndex → Siegel2.LevelThreeSpecialSetDescription → Siegel2.hMulLe17 → Siegel2.hBetaLe5 → Siegel2.ValuationMatrixBounds
  tangentInput3 : Siegel2.ThetaBoundAboveImaginaryFloor
  tangentIndexEstimates : Siegel2.GramDeterminantBounds → Siegel2.ReductionTheoryFacts → Siegel2.SecondAuxIndex → Siegel2.ThetaBoundAboveImaginaryFloor → Siegel2.ModularAndThetaFormPowerComparison
  thetaImageConsequences : Siegel2.coefficientNorm2 → Siegel2.BlockLieProducts → Siegel2.SecondAuxIndex → Siegel2.ProjectiveThetaImageInvariance → Siegel2.BoundedThetaFormZeroLocusClosed
  integralFractionGeneratorBounds2 : Siegel2.GramDeterminantBounds → Siegel2.integralFractionGeneratorBounds
  fractionGeneratorEstimates : Siegel2.GramDeterminantBounds → Siegel2.SecondAuxIndex → Siegel2.F.ProductExpansionNormBounds → Siegel2.ModularAndThetaFormPowerComparison → Siegel2.BoundedThetaFormZeroLocusClosed → Siegel2.integralFractionGeneratorBounds → Siegel2.ModularClosedIffThetaClosedSaturated
  quadraticHeightConsequences : Siegel2.coefficientNorm2 → Siegel2.GramDeterminantBounds → Siegel2.BlockLieProducts → Siegel2.SecondAuxIndex → Siegel2.DefiningMatrixHeightBound → Siegel2.LieDomainAlgebraicityAndIrreducibility → Siegel2.F.ModelDimensionFormula → Siegel2.F.hNPos4 → Siegel2.F.ApproximateQuadraticFormPrinciple → Siegel2.F.QuotientByGroupTransfer → Siegel2.LevelThreeSpecialSetDescription → Siegel2.ModularClosedIffThetaClosedSaturated → Siegel2.FinitenessTransferToModularForms

structure AuxiliaryResults15 : Prop where
  hCoefficientNorm : Siegel2.coefficientNorm2
  hLTwo : Siegel2.GramDeterminantBounds
  hEstimates2 : Siegel2.hCoordBounds
  hLocalUniformization : Siegel2.LocalUniformization
  perturbBounds : Siegel2.SpecialLieStructure
  hGradientInput : Siegel2.SiegelCoordinateChart
  hSubalgebraGradientModels : Siegel2.TangentSymplecticCorrespondence
  hValuationInput4 : Siegel2.TangentDoublingPolynomial
  hGradientValuation : Siegel2.MemSubvarietyIffCoordInSlice
  levelProperty : Siegel2.SubvarietyBasicProperties
  hUniformEnergy : Siegel2.MinimalLieDomainProperties
  hStabilizer : Siegel2.BlockLieProducts
  hRouting2 : Siegel2.LieDomainTransportByIsomorphism
  auxInput9 : Siegel2.TorsionCriterion
  hGradientEnergy : Siegel2.SubvarietyContainsLines
  hUniformBlock : Siegel2.SpecialPointCountabilityAndDensity
  hBlockComparison : Siegel2.SpecialPointsCountableRigid
  hWeightedSlTwoNorm : Siegel2.WeightedSlTwoNormEstimate
  hWeightedMaximum : Siegel2.WeightedMaximum
  hSubstitutionInput : Siegel2.ReducedBoundProperties
  hWeightedNormConsequences : Siegel2.placesFour
  hSubstitutionInvariance : Siegel2.TraceBoundedConjugatesInSet
  basicInput2 : Siegel2.QuadraticProjectionBound
  hOrbitClosedness : Siegel2.FinitenessStatement
  hTangentLift : Siegel2.ReductionTheoryFacts
  hPerturbationComparison : Siegel2.FiniteCompatibleSubspacesAtLevel
  hOrbitDistance : Siegel2.CentralizerTransposeConstancy
  hBaseBound7 : Siegel2.FiniteTranslatesMeetingReducedSet
  hSecondBound9 : Siegel2.LocalFinitenessAndTranslateLifting
  hThirdBound3 : Siegel2.GeneralPositionDensity
  hAckSource : Siegel2.HolomorphicImpliesContDiffOne
  hMonomialLift : Siegel2.AlgebraicLocusFromLocalCharts
  hFirstAux6 : Siegel2.FirstAuxIndex
  thetaInput : Siegel2.FrobeniusGradingExists
  hSecondAux2 : Siegel2.SecondAuxIndex
  hGradientStability : Siegel2.hHost
  hTranscDerivations : Siegel2.hFamily7
  hDerivationDescent : Siegel2.hFamilyBound2
  hPreDescent : Siegel2.HolomorphicCircleSamplingBound
  hPolyInput2 : Siegel2.AnalyticRigidity
  hZeroEstimate : Siegel2.ChartPullbackAndThetaConeImmersion
  hCoordTransfer : Siegel2.coordinateDependenceTransfer
  hBlockDependence : Siegel2.ConeVanishingIdealPrimeDependence
  hLocalLogApprox : Siegel2.LocalLogApproximationAndSeparation
  hThetaInvariance : Siegel2.ProjectiveThetaImageInvariance
  hDominatesAck : Siegel2.DominatesNineAckIterates
  hField2 : Siegel2.F.LevelThreeSpecialSetSpec
  hAdjointPairs : Siegel2.F.AdjointPairs
  hScaledOrderBound : Siegel2.F.hMulBound6
  fieldTag : Siegel2.F.domainAutomorphismProperties
  hFieldTower : Siegel2.F.GaloisTransitivity
  hAdmissibleChoice : Siegel2.F.GenericPointOverCountable
  hFiniteImageEmbed : Siegel2.F.BoundedDegreeSpecialization
  hNSucc : Siegel2.F.hNPos4
  hApproxQuadForm : Siegel2.F.ApproximateQuadraticFormPrinciple
  hFixedTR : Siegel2.F.HasPairedFlagTransfer
  hFieldStep2 : Siegel2.F.QuotientByGroupTransfer
  hAnticommutators : Siegel2.F.OperatorAnticommutators
  hFieldInput : Siegel2.F.ModelDimensionFormula
  hBinaryInput : Siegel2.F.ProductExpansionNormBounds
  binaryTag : Siegel2.F.BinaryPolynomial2
  hDyadicTheta : Siegel2.F.hErrorNonneg2
  hDyadicExtension : Siegel2.F.hProductNonneg2
  hWeightQuintic : Siegel2.F.hFirstProduct2
  hRateBound2 : Siegel2.F.hRate2
  hFieldRate : Siegel2.F.OptimalFinitenessFromBounds
  hDegreeBound13 : Siegel2.ThetaTranslationAndLevelMonotonicity
  hEquivariant9 : Siegel2.DefiningMatrixHeightBound
  hMatrixHeight : Siegel2.LieDomainAlgebraicityAndIrreducibility
  hComputability : Siegel2.ArithmeticComputability
  hPointMorphisms : Siegel2.PointMorphisms
  hMulVecIdentity : Siegel2.LevelFourPeriodicVectorsFixed
  hIntegerGalois : Siegel2.hTwoLeC
  hGaloisInput2 : Siegel2.IntegralKernelLifting
  hEmbeddingTransfer : Siegel2.FieldEmbeddingTransfer
  hDiagAbsEstimates : Siegel2.DiagonalAbsoluteValueEstimates
  hValuativeCert : Siegel2.ValuativeCertificate
  hValuationInput5 : Siegel2.growthStatement
  hSupporting : Siegel2.ConjugateSubvarietyExistence
  hEventualForm : Siegel2.ConjugateSubvarietyRigidity
  hInertiaFinite : Siegel2.InertiaFiniteness
  hTNonneg6 : Siegel2.ThetaGaloisTransportAndAlgebraicity
  hContinuity : Siegel2.LevelThreeSpecialSetDescription
  hUnitJacobian : Siegel2.existsUnitJacobianMinor
  hScaleSum : Siegel2.HolomorphicTranscendenceDegreeRules
  hVanishingRank : Siegel2.TranscendenceBoundFromTangentKernel
  hPowerBound12 : Siegel2.SliceAndProjectionIdentities
  hHeightSizeCompare : Siegel2.HeightSizeComparisons
  auxDatum : Siegel2.hMulLe17
  torsionValues2 : Siegel2.hBetaLe5
  hValuationMatrix : Siegel2.ValuationMatrixBounds
  hTripleForm : Siegel2.ThetaBoundAboveImaginaryFloor
  hThetaExtension : Siegel2.ModularAndThetaFormPowerComparison
  hIdealSheaf : Siegel2.BoundedThetaFormZeroLocusClosed
  hFractionGenBounds : Siegel2.integralFractionGeneratorBounds
  extraInput2 : Siegel2.ModularClosedIffThetaClosedSaturated
  hFinalBound7 : Siegel2.FinitenessTransferToModularForms

theorem auxiliary_results_of_implications (o : AuxiliaryImplications) (hSetup : ThetaBaseExistence) (hAdaptedBasis2 : AdaptedPolynomialBasis) (hWeightInput3 : GaloisSymplecticActionTransport) (hInverseTransport : GaloisInverseAndCommutantTransport) (hLevelFourAction : GaloisCompositionAndLevelFourAction) (hExtraInput2 : ConjugateExistenceAtEveryLevel) :
    AuxiliaryResults15 :=
  have hLBound : Siegel2.coefficientNorm2 := o.coefficientNormInput
  have hL2 : Siegel2.GramDeterminantBounds := o.gramDeterminantBounds hLBound
  have hCubeLower : Siegel2.hCoordBounds := o.estimates
  have hFourthLe : Siegel2.LocalUniformization := o.localUniformization hLBound hCubeLower
  have hLogBound : Siegel2.SpecialLieStructure := o.polynomialPerturbationBounds hLBound hCubeLower
  have hLogDouble : Siegel2.SiegelCoordinateChart := o.gradientInput
  have hLSeven : Siegel2.TangentSymplecticCorrespondence := o.subalgebraGradientModels hLBound hCubeLower hLogBound hLogDouble
  have hSubalgInput : Siegel2.TangentDoublingPolynomial := o.valuationInput4
  have hLBoundAux : Siegel2.MemSubvarietyIffCoordInSlice := o.gradientValuationEstimates hLBound hCubeLower hLogBound hLogDouble hLSeven hSubalgInput
  have hLargeAux : Siegel2.SubvarietyBasicProperties := o.energyValuationBounds hLBound hCubeLower hLogBound hLogDouble hLSeven hLBoundAux
  have hDerivedStep : Siegel2.MinimalLieDomainProperties := o.uniformEnergyEstimates hLBound hCubeLower hFourthLe hLogBound hLargeAux
  have hDerivedSeven : Siegel2.BlockLieProducts := o.blockLieProducts hLBound hCubeLower hFourthLe hLogBound hLSeven hLargeAux
  have hLTwoFourth : Siegel2.LieDomainTransportByIsomorphism := o.localGramBounds hLBound hL2 hCubeLower hFourthLe
  have hLogBoundAux : Siegel2.TorsionCriterion := o.blockPerturbationEstimates hLBound hCubeLower hLogBound hDerivedSeven
  have hLargeDerived : Siegel2.SubvarietyContainsLines := o.gradientEnergyEstimates hLBound hL2 hCubeLower hLogDouble hLSeven hLBoundAux hLargeAux
  have hCombinedBound : Siegel2.SpecialPointCountabilityAndDensity := o.uniformBlockEstimates hLBound hCubeLower hFourthLe hLogBound hLogDouble hLSeven hLBoundAux hLargeAux hDerivedSeven
  have hSevenDerived : Siegel2.SpecialPointsCountableRigid := o.blockComparison hLBound hCubeLower hFourthLe hLSeven hLargeAux hDerivedSeven
  have hS1 : Siegel2.WeightedSlTwoNormEstimate := o.weightedSlTwoNormEstimate
  have hS2 : Siegel2.WeightedMaximum := o.weightedMaximum hS1
  have hSFirst : Siegel2.ReducedBoundProperties := o.substitutionInput
  have hSFour : Siegel2.placesFour := o.weightedNormConsequences hS1
  have hS5Lower : Siegel2.TraceBoundedConjugatesInSet := o.substitutionInvariance hS1 hS2 hSFirst
  have hSBounds : Siegel2.QuadraticProjectionBound := o.substitutionEstimates hLBound hCubeLower hLogBound hS1 hSFirst hSFour hS5Lower
  have hSCombined : Siegel2.FinitenessStatement := o.orbitClosedness hLBound hL2 hSFirst hSFour hS5Lower
  have hBaseFact : Siegel2.ReductionTheoryFacts := o.tangentLift
  have hSLift : Siegel2.FiniteCompatibleSubspacesAtLevel := o.perturbationComparison hCubeLower hLogBound hSBounds
  have hCubeAux : Siegel2.CentralizerTransposeConstancy := o.orbitDistance hLBound hCubeLower
  have hBaseStep2 : Siegel2.FiniteTranslatesMeetingReducedSet := o.orbitComparison hLBound hL2 hCubeLower hFourthLe hLogBound hLargeAux hLTwoFourth hSFour hS5Lower hCubeAux hSLift
  have hSecondStep2 : Siegel2.LocalFinitenessAndTranslateLifting := o.tangentEnergyEstimates hL2 hLargeAux hLTwoFourth hBaseFact hBaseStep2
  have hThirdStep2 : Siegel2.GeneralPositionDensity := o.tangentComparison hL2 hLargeAux hLTwoFourth hBaseFact hSecondStep2
  have hAckSourceAux : Siegel2.HolomorphicImpliesContDiffOne := o.iterationInput
  have hMonomialLiftAux : Siegel2.AlgebraicLocusFromLocalCharts := o.iterationBounds hAckSourceAux
  have hA1 : Siegel2.FirstAuxIndex := o.firstAuxIndex hSFour
  have hFirstAuxInput : Siegel2.FrobeniusGradingExists := o.adaptedBasisEstimates hSetup hAdaptedBasis2 hA1
  have hA2 : Siegel2.SecondAuxIndex := o.secondAuxIndex hL2
  have hLogLarge : Siegel2.hHost := o.gradientStability hLogDouble hLSeven hLBoundAux
  have hABase : Siegel2.hFamily7 := o.transcendenceDerivations
  have hAThird : Siegel2.hFamilyBound2 := o.derivationDescent hL2 hLargeAux hLTwoFourth hLargeDerived hBaseFact hBaseStep2 hA2
  have hPreDescentAux : Siegel2.HolomorphicCircleSamplingBound := o.dependenceInput
  have hAAux : Siegel2.AnalyticRigidity := o.dependenceEstimates hPreDescentAux
  have hEighthPower : Siegel2.ChartPullbackAndThetaConeImmersion := o.secondIndexEstimates hA2
  have hCoordTransferAux : Siegel2.coordinateDependenceTransfer := o.coordinateDependenceTransfer2 hL2 hLargeAux hA2 hLogLarge hABase hAThird hAAux hEighthPower
  have hEighthCombined : Siegel2.ConeVanishingIdealPrimeDependence := o.coordinateDependence hLogLarge hABase hEighthPower hCoordTransferAux
  have hLocalLog : Siegel2.LocalLogApproximationAndSeparation := o.localLogApproxAndSeparation hL2 hBaseFact hA2
  have hFinalA : Siegel2.ProjectiveThetaImageInvariance := o.projectiveThetaImageInvariance hMonomialLiftAux hL2 hLargeAux hSecondStep2 hA2 hLogLarge hEighthCombined hEighthPower hLocalLog
  have hFieldBase2 : Siegel2.DominatesNineAckIterates := o.dominatesNineAckIterates hAckSourceAux
  have hKBase : Siegel2.F.LevelThreeSpecialSetSpec := o.adjointInput
  have hK1 : Siegel2.F.AdjointPairs := o.adjointPairs hKBase
  have hP1 : Siegel2.F.hMulBound6 := o.exponentialDecayFromGridZeros
  have hTowerInput : Siegel2.F.domainAutomorphismProperties := o.domainAutomorphismProperties2
  have hTower : Siegel2.F.GaloisTransitivity := o.automorphismEstimates hTowerInput
  have hAdmissible13 : Siegel2.F.GenericPointOverCountable := o.automorphismConsequences hTowerInput
  have hImageEmbed : Siegel2.F.BoundedDegreeSpecialization := o.adjointEstimates hKBase
  have hN1 : Siegel2.F.hNPos4 := o.thetaHeightParallelogramBounds
  have hN2 : Siegel2.F.ApproximateQuadraticFormPrinciple := o.approximateQuadraticFormPrinciple hN1
  have hTR : Siegel2.F.HasPairedFlagTransfer := o.pairedFlagTransfer
  have hFieldStepAux : Siegel2.F.QuotientByGroupTransfer := o.thetaHeightEstimates hN1
  have hK2 : Siegel2.F.OperatorAnticommutators := o.operatorAnticommutators
  have hKCombined : Siegel2.F.ModelDimensionFormula := o.adjointOperatorEstimates hK1 hK2
  have hThree : Siegel2.F.ProductExpansionNormBounds := o.dyadicInput
  have hP2 : Siegel2.F.BinaryPolynomial2 := o.binaryPolynomial hK1 hK2 hKCombined hP1 hAdmissible13
  have hPFour : Siegel2.F.hErrorNonneg2 := o.dyadicThetaDependence hN1 hTR hKCombined hThree hP2
  have hPowConsequence : Siegel2.F.hProductNonneg2 := o.dyadicDependenceExtension hImageEmbed hK2 hThree hP1 hP2 hPFour
  have hTowerPow : Siegel2.F.hFirstProduct2 := o.automorphismDependence hTower hPFour
  have hFieldFinal : Siegel2.F.hRate2 := o.dyadicHeightEstimates hN1 hK1 hK2 hKCombined hP2 hPFour
  have hFieldRateAux : Siegel2.F.OptimalFinitenessFromBounds := o.dyadicDependenceConsequences hTowerInput hTower hN1 hK1 hK2 hKCombined hThree hP2 hPFour hPowConsequence hTowerPow hFieldFinal
  have hLTwoHeight : Siegel2.ThetaTranslationAndLevelMonotonicity := o.theta_translation_level_mono2 hL2
  have hDefHeight : Siegel2.DefiningMatrixHeightBound := o.matrixHeightBounds hA2
  have hMatHeight : Siegel2.LieDomainAlgebraicityAndIrreducibility := o.thetaInvarianceConsequences hL2 hLargeAux hA2 hLogLarge hABase hEighthCombined hEighthPower hFieldBase2 hFinalA hDefHeight hK1 hK2 hKCombined
  have hLTwoSum : Siegel2.ArithmeticComputability := o.arithmetic_computability2 hL2 hWeightInput3 hInverseTransport
  have hDegreeC : Siegel2.PointMorphisms := o.point_morphisms2 hLTwoHeight hExtraInput2 hLTwoSum
  have hCAux : Siegel2.LevelFourPeriodicVectorsFixed := o.galoisInput
  have hCTwoLe : Siegel2.hTwoLeC := o.algebraicIntegerGalois hLBound hL2 hCubeLower hLargeAux hDerivedStep hLTwoFourth hCubeAux hCAux
  have hGalois3 : Siegel2.IntegralKernelLifting := o.integral_kernel_lifting_holds
  have hGaloisCube : Siegel2.FieldEmbeddingTransfer := o.field_embedding_transfer6 hCubeLower hGalois3
  have hCPowBound : Siegel2.DiagonalAbsoluteValueEstimates := o.diagonal_absolute_value_estimates4 hL2 hLTwoFourth hSecondStep2 hA2 hLevelFourAction hLTwoHeight hMatHeight hDegreeC hTR
  have hCLeConsequence : Siegel2.ValuativeCertificate := o.valuative_certificate4 hL2 hCubeLower hFourthLe hLogBound hDerivedStep hLTwoSum hCTwoLe hGalois3 hGaloisCube
  have hCPowFinal : Siegel2.growthStatement := o.leaf_pullback_axiom2 hL2 hLargeAux hDerivedStep hThirdStep2 hA2 hLevelFourAction hDefHeight hMatHeight hDegreeC hCPowBound hCLeConsequence hTR
  have hCTrace : Siegel2.ConjugateSubvarietyExistence := o.supporting_conditions3 hL2 hLargeAux hDerivedStep hLTwoFourth hSecondStep2 hA2 hMatHeight hLTwoSum hDegreeC hGaloisCube hCPowBound hCPowFinal hTR
  have hCTwoTrace : Siegel2.ConjugateSubvarietyRigidity := o.eventual_form_representation5 hL2 hLargeAux hDerivedStep hLTwoFourth hSecondStep2 hLTwoSum hCTwoLe hGaloisCube hCPowFinal
  have hGaloisFourth : Siegel2.InertiaFiniteness := o.inertia_finiteness4 hCubeLower hFourthLe hInverseTransport hLTwoSum hGalois3
  have hDegreeTower : Siegel2.ThetaGaloisTransportAndAlgebraicity := o.comparisonConsequences hSevenDerived hLTwoHeight hGaloisFourth hTower
  have hHeightL : Siegel2.LevelThreeSpecialSetDescription := o.blockEnergyComparison hL2 hFourthLe hLargeAux hDerivedSeven hLTwoFourth hA2 hMatHeight
  have hStrictBase : Siegel2.existsUnitJacobianMinor := o.existsUnitJacobianMinor2
  have hFirstStrictBound : Siegel2.HolomorphicTranscendenceDegreeRules := o.jacobianInput2
  have hStrictStep : Siegel2.TranscendenceBoundFromTangentKernel := o.jacobianMinorEstimates hStrictBase hFirstStrictBound
  have hLogSevenBound : Siegel2.SliceAndProjectionIdentities := o.blockGradientEstimates hLBound hCubeLower hLogBound hLogDouble hLSeven hDerivedSeven
  have hStrictCombined : Siegel2.HeightSizeComparisons := o.jacobianGradientComparison hLogDouble hLSeven hLBoundAux hStrictStep hFirstStrictBound hLogSevenBound
  have hHeightSplit2 : Siegel2.hMulLe17 := o.thetaOperatorEstimates hL2 hLargeAux hDerivedSeven hA2 hDefHeight hMatHeight hK1 hK2 hKCombined hN1 hHeightL hStrictCombined
  have hTraceSplit : Siegel2.hBetaLe5 := o.torsionValues hL2 hLTwoFourth hA2 hTR hHeightL
  have hSplitBounds : Siegel2.ValuationMatrixBounds := o.torsionConsequences hL2 hLargeAux hDerivedSeven hLTwoFourth hLogBoundAux hSBounds hA2 hHeightL hHeightSplit2 hTraceSplit
  have hTriple4 : Siegel2.ThetaBoundAboveImaginaryFloor := o.tangentInput3
  have hSeventhSplit : Siegel2.ModularAndThetaFormPowerComparison := o.tangentIndexEstimates hL2 hBaseFact hA2 hTriple4
  have hThetaL : Siegel2.BoundedThetaFormZeroLocusClosed := o.thetaImageConsequences hLBound hDerivedSeven hA2 hFinalA
  have hFinalInput : Siegel2.integralFractionGeneratorBounds := o.integralFractionGeneratorBounds2 hL2
  have hFinalStep : Siegel2.ModularClosedIffThetaClosedSaturated := o.fractionGeneratorEstimates hL2 hA2 hThree hSeventhSplit hThetaL hFinalInput
  have hFinal10 : Siegel2.FinitenessTransferToModularForms := o.quadraticHeightConsequences hLBound hL2 hDerivedSeven hA2 hDefHeight hMatHeight hKCombined hN1 hN2 hFieldStepAux hHeightL hFinalStep
  ⟨hLBound, hL2, hCubeLower, hFourthLe, hLogBound, hLogDouble, hLSeven, hSubalgInput, hLBoundAux, hLargeAux, hDerivedStep, hDerivedSeven,
   hLTwoFourth, hLogBoundAux, hLargeDerived, hCombinedBound, hSevenDerived, hS1, hS2, hSFirst, hSFour, hS5Lower, hSBounds, hSCombined,
   hBaseFact, hSLift, hCubeAux, hBaseStep2, hSecondStep2, hThirdStep2, hAckSourceAux, hMonomialLiftAux, hA1, hFirstAuxInput, hA2, hLogLarge,
   hABase, hAThird, hPreDescentAux, hAAux, hEighthPower, hCoordTransferAux, hEighthCombined, hLocalLog, hFinalA, hFieldBase2, hKBase, hK1,
   hP1, hTowerInput, hTower, hAdmissible13, hImageEmbed, hN1, hN2, hTR, hFieldStepAux, hK2, hKCombined, hThree,
   hP2, hPFour, hPowConsequence, hTowerPow, hFieldFinal, hFieldRateAux, hLTwoHeight, hDefHeight, hMatHeight, hLTwoSum, hDegreeC, hCAux,
   hCTwoLe, hGalois3, hGaloisCube, hCPowBound, hCLeConsequence, hCPowFinal, hCTrace, hCTwoTrace, hGaloisFourth, hDegreeTower, hHeightL, hStrictBase,
   hFirstStrictBound, hStrictStep, hLogSevenBound, hStrictCombined, hHeightSplit2, hTraceSplit, hSplitBounds, hTriple4, hSeventhSplit, hThetaL, hFinalInput, hFinalStep,
   hFinal10⟩

theorem AuxiliaryResults15.curve_valuation_ratio_cases (f : AuxiliaryResults15) : ThetaAlgebraicityFromTorsion := SliceDimensionReduction f.thetaInput f.hMatrixHeight
theorem AuxiliaryResults15.conj (f : AuxiliaryResults15) (o : AuxiliaryImplications) (hFiltration8 : PrimeFiltrationFamily) : GaloisTransportOfLieDomains :=
  o.final_assembly5 f.thetaInput hFiltration8 f.hLocalUniformization f.levelProperty f.hUniformEnergy f.hStabilizer f.hUniformBlock f.hBlockComparison f.hComputability f.hEmbeddingTransfer f.hSupporting f.hEventualForm f.hInertiaFinite

theorem zilberPink2_of_auxiliary_implications (o : AuxiliaryImplications) (hSetup : ThetaBaseExistence) (hAdaptedBasis2 : AdaptedPolynomialBasis) (h1 : NormalizedThetaGaloisExistence) (h2 : GaloisSymplecticActionTransport) (h3 : GaloisInverseAndCommutantTransport) (h4 : GaloisCompositionAndLevelFourAction)
    (h5 : ConjugateExistenceAtEveryLevel) (hFiltration8 : AuxiliaryResults15 → PrimeFiltrationFamily) (hUniformization9 : AuxiliaryResults15 → AnalyticUniformization) (hC : AuxiliaryResults15 → CountingForFixedReductionConstant) (hX : AuxiliaryResults15 → GaloisTransportOfLieDomains → torsionLevelFromThreeBounds) :
    ZilberPink2 :=
  have f := auxiliary_results_of_implications o hSetup hAdaptedBasis2 h2 h3 h4 h5
  have hc := f.conj o (hFiltration8 f)
  eq_top_of_base_and_generator_mem hAdaptedBasis2 f.thetaInput h1 (hUniformization9 f) (hC f) (hX f hc) f.hEquivariant9 f.hContinuity
    (o.blockHeightEstimates f.hCoefficientNorm f.hLTwo f.levelProperty f.hStabilizer f.hRouting2 f.hUniformBlock f.hPerturbationComparison f.hSecondAux2 f.hMatrixHeight f.hBinaryInput hc f.hTNonneg6 f.hContinuity)
    f.hValuationMatrix f.hDyadicTheta f.hFieldRate f.hFinalBound7

end Siegel2
