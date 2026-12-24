/- Reading edition
Packages the preliminary height hypotheses and a frame of imported analytic and algebraic
inputs, and combines them to derive the kernel-level bound, dimension descent, and
conditional torsion level conclusion.
-/

import P.Siegel.D.DyadicThetaDependenceHypotheses

namespace Siegel2.ThetaAndLieBounds

structure PreliminaryHeightHypotheses : Prop where
  hA1 : ThetaMatrixArithmetic.FirstAuxIndex
  hA2 : ThetaMatrixArithmetic.SecondAuxIndex
  hGradient : ThetaMatrixArithmetic.SecondAuxIndex → ThetaMatrixArithmetic.hHost
  transcDerivations : ThetaMatrixArithmetic.hFamily7
  derivationDescent2 : ThetaMatrixArithmetic.hFamily7 → ThetaMatrixArithmetic.hFamilyBound2
  hB1 : ThetaMatrixArithmetic.hBOne
  hBLower2 : ThetaMatrixArithmetic.hMonoParams
  wittPairRing : ThetaMatrixArithmetic.hInitialBound3
  substSystem : ThetaMatrixArithmetic.SubstitutionDerivativeSystem
  annihilatorDescent : ThetaMatrixArithmetic.hBOne → ThetaMatrixArithmetic.hMonoParams → ThetaMatrixArithmetic.hInitialBound3 → ThetaMatrixArithmetic.SubstitutionDerivativeSystem → ThetaMatrixArithmetic.VanishingCombinationExists
  auxIndex2 : ThetaMatrixArithmetic.ArithmeticComputability
  hOneLe2 : ThetaMatrixArithmetic.PointMorphisms
  hMulVec4 : ThetaMatrixArithmetic.FirstAuxIndex → ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed
  recursiveBound2 : ThetaMatrixArithmetic.ArithmeticComputability → ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed → ThetaMatrixArithmetic.recursive_bound_spec
  hDPos3 : ThetaMatrixArithmetic.IdentityPrincipleOnCover
  auxChain : ThetaMatrixArithmetic.FirstAuxIndex → ThetaMatrixArithmetic.hHost → ThetaMatrixArithmetic.VanishingCombinationExists → ThetaMatrixArithmetic.PointMorphisms → ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed → ThetaMatrixArithmetic.recursive_bound_spec → ThetaMatrixArithmetic.IdentityPrincipleOnCover → ThetaMatrixArithmetic.hTwoLeC
  auxStep2 : ThetaMatrixArithmetic.FieldEmbeddingTransfer
  diagonalEstimates : ThetaMatrixArithmetic.FirstAuxIndex → ThetaMatrixArithmetic.hFamilyBound2 → ThetaMatrixArithmetic.DiagonalAbsoluteValueEstimates
  valuativeCert : ThetaMatrixArithmetic.FirstAuxIndex → ThetaMatrixArithmetic.ValuativeCertificate
  hDZeroInput : ThetaMatrixArithmetic.FirstAuxIndex → ThetaMatrixArithmetic.hTwoLeC → ThetaMatrixArithmetic.FieldEmbeddingTransfer → ThetaMatrixArithmetic.DiagonalAbsoluteValueEstimates → ThetaMatrixArithmetic.ValuativeCertificate → ThetaMatrixArithmetic.DualPairingDenominatorBound
  hD0 : ThetaMatrixArithmetic.FirstAuxIndex → ThetaMatrixArithmetic.ThetaScalingInvariance
  coreData : ThetaMatrixArithmetic.ThetaBoundsFromHalfPeriods
  tensorPower : ThetaMatrixArithmetic.ThetaTensorPowerProperties
  hR1 : ThetaMatrixArithmetic.hSizeBound8
  traceBounds : ThetaMatrixArithmetic.TraceOrthogonalAndProjectionBounds
  hZ2 : ThetaMatrixArithmetic.hSizeBound8 → ThetaMatrixArithmetic.TraceOrthogonalAndProjectionBounds → ThetaMatrixArithmetic.MatrixSubspaceSizeProperties
  hK0 : ThetaMatrixArithmetic.hSizeBound8 → ThetaMatrixArithmetic.baseKernel
  hEBoundAux : ThetaMatrixArithmetic.LieTraceDivisibilityBound
  termModel2 : ThetaMatrixArithmetic.hKPow
  euclideanPlane : ThetaMatrixArithmetic.ThetaTensorPowerProperties → ThetaMatrixArithmetic.hSizeBound8 → ThetaMatrixArithmetic.EuclideanPlane
  stabilizers : ThetaMatrixArithmetic.DualPairingDenominatorBound → ThetaMatrixArithmetic.ThetaTensorPowerProperties → ThetaMatrixArithmetic.GeometricPointStabilizers
  projectionBounds : ThetaMatrixArithmetic.ThetaTensorPowerProperties → ThetaMatrixArithmetic.hSizeBound8 → ThetaMatrixArithmetic.hKPow → ThetaMatrixArithmetic.hEAux7
  hEpsBound2 : ThetaMatrixArithmetic.ArithmeticComputability → ThetaMatrixArithmetic.TraceOrthogonalAndProjectionBounds → ThetaMatrixArithmetic.MatrixSubspaceSizeProperties → ThetaMatrixArithmetic.LieTraceDivisibilityBound → ThetaMatrixArithmetic.EuclideanPlane → ThetaMatrixArithmetic.GeometricPointStabilizers → ThetaMatrixArithmetic.hEAux7 → ThetaMatrixArithmetic.EffectiveLieBound
  hF0 : ThetaMatrixArithmetic.hFirstFamily
  hInput28 : ThetaMatrixArithmetic.PointMorphisms → ThetaMatrixArithmetic.pairedRowProduct
  binaryField : ThetaMatrixArithmetic.PointMorphisms → ThetaMatrixArithmetic.BinaryField
  hD1 : coefficientNorm2 → ThetaHolomorphicAtIdentity
  hTwoPowLe6 : coefficientNorm2 → ThetaBaseExistence → ThetaHolomorphicAtIdentity → ThetaStandardAndRational
  rootData5 : ThetaSymplecticStatement
  rhoBlocks : ThetaBaseExistence → NormalizedThetaGaloisExistence → GaloisCompositionAndLevelFourAction → ThetaStandardAndRational → ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed → hOneLe11
  galoisInverse : coefficientNorm2 → GaloisInverseAndCommutantTransport → ThetaMatrixArithmetic.hFirstFamily → HodgeDecomposition
  galoisTransport2 : MinimalLieDomainProperties → GaloisTransportOfLieDomains → ThetaStandardAndRational → ValuationFieldModels
  shiftBound2 : GramDeterminantBounds → LieDomainTransportByIsomorphism → hTwoLeShift
  hLeGFifth : placesFour → ThetaMatrixArithmetic.BinaryField → IntegerRelationBound
  factorBound : SpecialLieStructure → QuadraticProjectionBound → ThetaMatrixArithmetic.TraceOrthogonalAndProjectionBounds → FactorNormBound
  blockBound : coefficientNorm2 → hCoordBounds → LocalUniformization → SpecialLieStructure → SubvarietyBasicProperties → MinimalLieDomainProperties → BlockLieProducts → PeriodMatrixStructure
  hGEight : LocalUniformization → BlockLieProducts → ThetaStandardAndRational → ThetaMatrixArithmetic.MatrixSubspaceSizeProperties → FactorNormBound → PeriodMatrixStructure → TorsionLevelPolynomialBound
  heightCompare : coefficientNorm2 → hCoordBounds → SpecialLieStructure → SiegelCoordinateChart → TangentSymplecticCorrespondence → MemSubvarietyIffCoordInSlice → SubvarietyBasicProperties → HeightSizeComparisons
  hK1 : AdjointPairs
  galoisStep : GramDeterminantBounds → hCoordBounds → SpecialLieStructure → MinimalLieDomainProperties → LieDomainTransportByIsomorphism → GaloisInverseAndCommutantTransport → GaloisTransportOfLieDomains → ThetaMatrixArithmetic.baseKernel → AdjointPairs → hMulLe17
  reductionStep : coefficientNorm2 → GramDeterminantBounds → hCoordBounds → SpecialLieStructure → WeightedSlTwoNormEstimate → ReducedBoundProperties → placesFour → TraceBoundedConjugatesInSet → CentralizerTransposeConstancy → CentralizerConjugationBound
  energyStep2 : coefficientNorm2 → hCoordBounds → LocalUniformization → SubvarietyBasicProperties → BlockLieProducts → ProjectionFiberUnique
  mainStep3 : coefficientNorm2 → GramDeterminantBounds → hCoordBounds → LocalUniformization → SpecialLieStructure → SubvarietyBasicProperties → MinimalLieDomainProperties → LieDomainTransportByIsomorphism → placesFour → TraceBoundedConjugatesInSet → QuadraticProjectionBound → ThetaStandardAndRational → ThetaMatrixArithmetic.MatrixSubspaceSizeProperties → FactorNormBound → CentralizerConjugationBound → ProjectionFiberUnique → hBetaLe5
  gramStep : GramDeterminantBounds → ThetaStandardAndRational → ThetaMatrixArithmetic.pairedRowProduct → ValuationMatrixBounds
  lieDomainStep : coefficientNorm2 → LocalUniformization → MinimalLieDomainProperties → StepDescentProperty
  blockStep : AdaptedPolynomialBasis → GramDeterminantBounds → LocalUniformization → SubvarietyBasicProperties → BlockLieProducts → LieDomainTransportByIsomorphism → ThetaMatrixArithmetic.MatrixSubspaceSizeProperties → hTwoLeShift → FactorNormBound → relationAxioms
  auxFact : ValuationBoundStatement
  hCXAux : kernelLevelFromProductAndThetaBounds
  hCXBound : uniformDescentFromAuxiliaryBounds
  hCX : TorsionBoundReduction

structure Frame : Prop where
  hOneLeL4 : coefficientNorm2
  hL2 : GramDeterminantBounds
  estimates4 : hCoordBounds
  existsSubspace : LocalUniformization
  polyBounds : SpecialLieStructure
  hRangeBound9 : SiegelCoordinateChart
  hSizeBound43 : TangentSymplecticCorrespondence
  hLarge5 : MemSubvarietyIffCoordInSlice
  hEnergy4 : SubvarietyBasicProperties
  lift_spec4 : MinimalLieDomainProperties
  hFrameSpec2 : BlockLieProducts
  lieTransport : LieDomainTransportByIsomorphism
  hS1 : WeightedSlTwoNormEstimate
  nestedBound4 : ReducedBoundProperties
  reduction_exists2 : placesFour
  constBound : TraceBoundedConjugatesInSet
  hFieldInput9 : CentralizerTransposeConstancy
  hSBounds : QuadraticProjectionBound
  hSetup : ThetaBaseExistence
  reduction_const : AdaptedPolynomialBasis
  hLevel9 : NormalizedThetaGaloisExistence
  orbit_spec : GaloisInverseAndCommutantTransport
  hRealize : GaloisCompositionAndLevelFourAction
  hScaleBound20 : GaloisTransportOfLieDomains

theorem uniform_bounds_of_preliminary_hypotheses (h : PreliminaryHeightHypotheses) (f : Frame) : uniformKernelLevelBound ∧ uniformDimensionDescent ∧ (uniformHeightOrSubspace → torsionLevelFromThreeBounds) := by
  obtain ⟨hBase12, hGFourthInput, hInnerInput, hTFifthInput, hGSixInput, hFirstInput2, hFirstAux4, hFirstTail, hInnerStep, hGCubeInput, hInnerAux, hGFourthAux, hCubeInput, hCubeStep, hGFifthInput, hCubeAux3, hLastAux, hGSixAux, hCXInput, preliminary_consequence, hGOneInput, hGSqInput, hGOneAux, hGCubeAux⟩ := f
  have hAOne2 := h.hA1
  have hATwo := h.hA2
  have hAuxBound11 := h.hGradient hATwo
  have hAFour2 := h.transcDerivations
  have hProductBound19 := h.derivationDescent2 hAFour2
  have hBOne3 := h.hB1
  have hTwoLe9 := h.hBLower2
  have hProbBound3 := h.wittPairRing
  have hBSq3 := h.substSystem
  have hBBound5 := h.annihilatorDescent hBOne3 hTwoLe9 hProbBound3 hBSq3
  have hCNonneg5 := h.auxIndex2
  have hOneLe18 := h.hOneLe2
  have hCAux11 := h.hMulVec4 hAOne2
  have hCStep := h.recursiveBound2 hCNonneg5 hCAux11
  have hDPos5 := h.hDPos3
  have hCTwoLe2 := h.auxChain hAOne2 hAuxBound11 hBBound5 hOneLe18 hCAux11 hCStep hDPos5
  have hCLe9 := h.auxStep2
  have hCPowBound2 := h.diagonalEstimates hAOne2 hProductBound19
  have hDBound17 := h.valuativeCert hAOne2
  have hDZeroInput2 := h.hDZeroInput hAOne2 hCTwoLe2 hCLe9 hCPowBound2 hDBound17
  have hDZero4 := h.hD0 hAOne2
  have hDLower3 := h.coreData
  have hEInput := h.tensorPower
  have hROne2 := h.hR1
  have hOneLeZ3 := h.traceBounds
  have hZTwo := h.hZ2 hROne2 hOneLeZ3
  have hKZero2 := h.hK0 hROne2
  have hEBoundAux2 := h.hEBoundAux
  have hEBound13 := h.termModel2
  have hTwoLeE2 := h.euclideanPlane hEInput hROne2
  have hEThree2 := h.stabilizers hDZeroInput2 hEInput
  have hEAux11 := h.projectionBounds hEInput hROne2 hEBound13
  have hEpsBound12 := h.hEpsBound2 hCNonneg5 hOneLeZ3 hZTwo hEBoundAux2 hTwoLeE2 hEThree2 hEAux11
  have hFZero := h.hF0
  have hOneLeF3 := h.hInput28 hOneLe18
  have hNormSq8 := h.binaryField hOneLe18
  have hDOne3 := h.hD1 hBase12
  have hTwoPowLe7 := h.hTwoPowLe6 hBase12 hCXInput hDOne3
  have hBoundD2 := h.rootData5
  have hGOne3 := h.rhoBlocks hCXInput hGOneInput hGOneAux hTwoPowLe7 hCAux11
  have hGSq3 := h.galoisInverse hBase12 hGSqInput hFZero
  have hGCube4 := h.galoisTransport2 hGCubeInput hGCubeAux hTwoPowLe7
  have hGFourth2 := h.shiftBound2 hGFourthInput hGFourthAux
  have hLeGFifth2 := h.hLeGFifth hGFifthInput hNormSq8
  have hGSixEstimate2 := h.factorBound hGSixInput hGSixAux hOneLeZ3
  have hSevenLeG2 := h.blockBound hBase12 hInnerInput hTFifthInput hGSixInput hInnerStep hGCubeInput hInnerAux
  have hGEight2 := h.hGEight hTFifthInput hInnerAux hTwoPowLe7 hZTwo hGSixEstimate2 hSevenLeG2
  have hFirst11 := h.heightCompare hBase12 hInnerInput hGSixInput hFirstInput2 hFirstAux4 hFirstTail hInnerStep
  have hKOne := h.hK1
  have hUpperBound19 := h.galoisStep hGFourthInput hInnerInput hGSixInput hGCubeInput hGFourthAux hGSqInput hGCubeAux hKZero2 hKOne
  have hTCubeAux := h.reductionStep hBase12 hGFourthInput hInnerInput hGSixInput hCubeInput hCubeStep hGFifthInput hCubeAux3 hLastAux
  have hInnerBound3 := h.energyStep2 hBase12 hInnerInput hTFifthInput hInnerStep hInnerAux
  have hTCube2 := h.mainStep3 hBase12 hGFourthInput hInnerInput hTFifthInput hGSixInput hInnerStep hGCubeInput hGFourthAux hGFifthInput hCubeAux3 hGSixAux hTwoPowLe7 hZTwo hGSixEstimate2 hTCubeAux hInnerBound3
  have hFourLe8 := h.gramStep hGFourthInput hTwoPowLe7 hOneLeF3
  have hTFifth2 := h.lieDomainStep hBase12 hTFifthInput hGCubeInput
  have hTSixth2 := h.blockStep preliminary_consequence hGFourthInput hTFifthInput hInnerStep hInnerAux hGFourthAux hZTwo hGFourth2 hGSixEstimate2
  have hGLe7 := h.auxFact
  have e := h.hCXAux hCXInput preliminary_consequence hGFourthInput hGSixInput hGCubeInput hTwoPowLe7 hBoundD2 hDZero4 hDLower3 hEpsBound12 hGOne3 hGSq3 hGCube4 hGFourth2 hLeGFifth2 hSevenLeG2 hGEight2
  have t := h.hCXBound hCXInput preliminary_consequence hGFourthInput hGFourthAux hGSixAux hGOne3 hGFourth2 hFirst11 hUpperBound19 hTCube2 hFourLe8 hTFifth2 hTSixth2
  exact ⟨e, t, h.hCX hSevenLeG2 hGLe7 e t⟩

end Siegel2.ThetaAndLieBounds
