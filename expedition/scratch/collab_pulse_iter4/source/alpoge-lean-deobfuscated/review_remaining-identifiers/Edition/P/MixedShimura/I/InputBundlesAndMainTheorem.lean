/- Reading edition
Packages all reduction statements and external inputs into two bundles and states that
together they yield the four main conclusions plus minimal Lie data, minimality and
bounded relations.
-/

import Mathlib
import P.MixedShimura.E.EquivariantFrameFieldsInFunctionAlgebra
import P.MixedShimura.T.ThetaRatioBoundsAndChartCovers
import P.MixedShimura.T.TopLevelImplicationAssembly
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure JetIndex : Prop where
  hPAux4 : FiniteLiftFamilyFromInputs
  hPGrading : SubharmonicConstancyFromInputs
  hProjEmbed : UniformizationReduction
  hPEmbedStep : InvariantDescentFromInputs
  hBlockBase : HarmonicSublinearFromInputs
  hJoinStep : LiftGrowthBoundFromInputs
  hStep52 : HermitianLengthFromInputs
  hUniform13 : StandardRepsFromInputs
  hHT : FinalTheoremReduction
  hDZeroBase : MatrixCoefficientsFromInputs
  hLimitInput2 : ConstancyFromCoverInputs
  hTripleNormLimit : RepresentationProjectionFromInputs
  hSmallHeight : MonodromyMeansFromInputs
  hHeightTail : PeriodDifferenceSpanFromInputs
  hHeightMain : otherPrimeFamilyFromInputs
  hCore12 : TorsionPoints2
  hConstBase : FreezeCoefficientsFromAlgebra
  hDiscBound : MonodromyNormalizesFromInputs
  hAnalytic23 : BoundedDescendedSections
  hJAux8 : ShiftExistsFromInputs
  hHeightAux7 : InvariantProjectionFromInputs
  hHeightStep : InvariantCenterFromInputs
  hOrbitBase2 : CoboundaryModuloSubmodule
  hD0 : RationalDualityFromInputs
  hAuxBase : DifferenceSpanStableFromInputs
  hOneLeW4 : evalDegreeFromPairBounds
  hHeightCombine : InvariantFunctionalBoundFromInputs
  hAckSourceAux : HeisenbergVanishingFromInputs
  hPowDiv3 : NormalizedLiftFromInputs
  hConstStep : CountingToRelationsStep
  hConstMain : MainImplication4
  hRStep3 : CoordinateAnalyticityFromInputs
  hRBase : ThetaSubgroupExists
  hRDerived : CoordinateModelFromInputs
  hSymmBound : MinimalityFromInputs2
  hRBound11 : GermPropagationFromInputs
  hEntropy2 : TangentInLieFromInputs
  hDerivedBound : CongruenceCompatibilityFromInputs
  hEmbedBound : ConstantParametersFromInputs
  hCubeBound5 : CompatibleSymplecticFromInputs
  hStepBound6 : LogDerivativeUpperFromInputs
  hLogLower9 : InvariantCenterReduction
  hCubeLog : CommutingPartFromInputs
  hFourthBound2 : EvaluationMatchFromInputs
  hRootBound4 : UniformEvaluationFromInputs
  hRootOfPow : TranscendenceStatement
  hPFirst : NonvanishingLocusConnected
  hCMStatement : ThetaRatioClosureStatement
  hLink2 : GrowthAlgebraImplication
  hDerived8 : ThetaChartImplication
  hRJoint : ThetaInverseGrowthImplication
  hRSymm : CurveHeightBoundImplication
  hPHeight : AlgebraicDependenceImplication
  hCombined4 : AdmissibleAlgebraImplication
  hFinalStep : ThetaGradientImplication
  hStage7 : GradientMatrixImplication
  hPReduction : LocalizedChartExtension
  hQMain : AnalyticityAndNormalSums
  hPDisc : ChartReindexingImplication
  hPCount : DefiningPrimeImplication
  hEntropyBase2 : LinearFiberChangeCondition
  hQInput : PolynomialBezoutPreparation
  hQStep4 : AnalyticRingFromPreparation
  hGlobalInput : SplitTranscendenceBasisCondition
  hLocalInput2 : LocalAlgebraicityReduction
  hLocalAux7 : CoordinateInverseReduction
  hWInput : MatrixBasisFromAnalyticRing
  hCountStep2 : LocalConstancyFromAnalyticRing
  hQBound17 : DerivationKernelReduction
  hQCount : SpanPropagationReduction
  hTailInput : EvaluationRankAndConjugation
  hWBound7 : LocalParametrizationReduction
structure Ext : Prop where
  hDim3 : ActionCocycleIdentities
  hDimAux2 : AnalyticLiftingUpperHalfPlane
  recursiveBound2 : recursive_bound_spec
  hDPos3 : IdentityPrincipleOnCover
  hK2 : OperatorAnticommutators
  hEmbedInput : PolynomialComplementConnected
  hBlockInput : SchwarzPickUpperHalfPlane
  hJ1 : hOneLeJ
  hJ2 : hLambdaBounds
  hJLeCube : hJCube
  hUnitNondegenerate : hNeg
  hLambdaPowLeJ : hMeetDist
  hNorm9 : MatrixInvDetDerivative
  hKInput2 : IntegralLatticeBasisExists
  cliffordSums : LatticeSpanProperty
  hHeightInput4 : AdjointRepresentationExists
  hHeightAux10 : RealSpanRationalCriterion
  hA1Bound : RealSpanLieClosure
  hGradient : Siegel2.AnalyticUniformization.hHost
  hModelAux4 : MinimalLieSubalgebraCriterion
  hML2 : LieBlockAlgebraStatement
  hOptimalInput : JacobiGroupLiftStatement
  hL2 : GramDeterminantBounds
  hSymmetricInput : MixedCoordinateStatement
  lieTransport : LieDomainTransportByIsomorphism
  hMFourth : ComplexStructureEquivariance
  subvar : ConjugationTransportStatement
  subvarSpec : UnipotentDecompositionStatement
  hModelInput3 : CanonicalHeightBoundForInducedHom
  estimates4 : hCoordBounds
  hEnergy4 : SubvarietyBasicProperties
  hDerivedInput : Siegel2.hTwoLeC
  hNPos7 : hPos13
  polyBounds : SpecialLieStructure
  hOneLeL4 : coefficientNorm2
  hOptimal : MixedShimura2.hBOne
  hMatrixInput : MumfordTateAlgebraStatement
  hMLeB2 : isBoundedMeasurable2
  hDepth8 : uniformThetaSelfBound
  hJointInput3 : Siegel2.SecondAuxIndex
  hPartitionAux4 : existsTranscendenceBasis
  exists_polynomial_family : existsSeparableSystem
  exists_analytic_local_inverse : InverseFunctionTheorem2
  hStepInput3 : Siegel2.AnalyticUniformization.PointMorphisms
  hInput28 : pairedRowProduct
  binaryField : BinaryField
  hPart6 : IntegralScalingHeightBound
  hScaledBasis : RelativeScaledBasisBound
  hStepOne : ThetaAnalyticProperties
  hStepTwo : periodicity
  hStepThree : transformLaw
  hCountInput : ActionDerivativeFormula
  hMonomialLiftAux : AlgebraicLocusFromLocalCharts
  frobBase : unipotentGrowth
  hAnalyticInput7 : ThetaModerateGrowth
  hStepAux20 : Siegel2.AnalyticUniformization.LevelFourPeriodicVectorsFixed
  hBLower2 : hMonoParams
  hFinalInput3 : Siegel2.AnalyticUniformization.HeightSizeComparisons
  hN1 : hNPos4
  hInput29 : NormalizedEvaluationBound
  hPowInput : ImplicitDataFromFrame
  hPowAux2_2 : SectionDataFromImplicit
  hPowAux3_2 : SectionDataProperties
  hGrowth32 : BlockDerivativeFormula
  hPowStep : Siegel2.AnalyticUniformization.hBOne
  hAux40 : truncationTailBound
  hExtra4 : normSliceDecomposition
  hPartitionInput : WeaklySpecialLatticeStatement
  hFinal25 : ZeroLocusRealization
  hThirdInput : normSeminormProps
  hFourthInput : Siegel2.AnalyticUniformization.ArithmeticComputability
  hFifthInput : hSmulUnit
  algebraic : AnalyticCoveringStatement
  growth2 : DerivationFromBoundedRelations

theorem main_theorem_of_packages (r : JetIndex) (e : Ext) : (ClosedZeroLocusOfGrowthBound ∧ DiscTranscendenceStatement ∧ ExceptionalLocusStatement ∧ AnalyticChartCoverStatement) ∧ MinimalLieDataExists ∧ MinimalLieAlgebraLeast ∧ BoundedDegreeAlgebraicRelations :=
  have hQMain : AnalyticityAndNormalSums := r.hQMain
  have hCMStatement : ThetaRatioClosureStatement := r.hCMStatement
  have hLink2 : CompatibilityData := r.hLink2 e.hJLeCube e.hOptimal
  have hPFirst : NonvanishingLocusConnected := r.hPFirst
  have hDerived8 : ThetaChartExistence := r.hDerived8 e.hL2 e.hOptimalInput e.hSymmetricInput e.hMFourth e.hMatrixInput e.hDim3 e.hMLeB2 e.hDepth8 hPFirst hCMStatement hLink2
  have hRootOfPow : TranscendenceStatement := r.hRootOfPow
  have hPAux4 : FiniteLiftFamily := r.hPAux4 e.hDim3 e.hDimAux2
  have hProjEmbed : RationalImageAndCanonicalHeightBound := r.hProjEmbed e.hEmbedInput
  have hPEmbedStep : InvariantFunctionDescends := r.hPEmbedStep e.hDim3 e.hEmbedInput hPAux4 hProjEmbed
  have hPHeight : AlgebraicDependenceStatement2 := r.hPHeight e.hPartitionAux4 e.exists_polynomial_family e.exists_analytic_local_inverse e.hStepInput3 e.hInput28 e.binaryField e.hPart6 hRootOfPow hPEmbedStep
  have hPReduction : LocalizedChartExtension := r.hPReduction
  have hPCount : DefiningPrimeExistence := r.hPCount e.hMonomialLiftAux e.exists_analytic_local_inverse e.binaryField
  have hStep : ClosedZeroLocusOfGrowthBound := reduction_via_analytic_algebra e.hMLeB2 e.hNPos7 hQMain hCMStatement hLink2 hDerived8 hPHeight hPReduction hPCount
  have hRStep3 : GrowthDataFromUniform := r.hRStep3 e.hUnitNondegenerate e.hNorm9
  have hRBound11 : GermExistenceStatement := r.hRBound11 e.hJLeCube e.hDPos3 e.hMFourth hRStep3
  have hRJoint : ThetaInverseGrowth := r.hRJoint e.hJointInput3 e.hJ2 e.hDim3
  have hJoinStep : LiftGrowthBound := r.hJoinStep e.hJ1 e.hJ2 e.hJLeCube e.hBlockInput
  have hRSymm : BoundedGrowthProperty := r.hRSymm e.hSymmetricInput hJoinStep
  have hCombined4 : AdmissibleAlgebraExistence := r.hCombined4 e.hOptimal hPFirst hLink2 hRJoint hRSymm hPHeight
  have hFinalStep : ThetaTransformation := r.hFinalStep e.hScaledBasis e.hStepOne e.hStepTwo e.hStepThree
  have hStage7 : DetNonvanishing := r.hStage7 e.hL2 e.hOptimalInput e.hSymmetricInput e.hDim3 e.hCountInput e.hOptimal e.hMLeB2 hLink2 hFinalStep
  have hAux : InvariantDiscriminantExistence := frame_existence_consequence e.hDim3 e.hCountInput e.hNPos7
  have hPDisc : ChartReindexing := r.hPDisc e.hNPos7 hPReduction
  have hDerivedSpec : FiniteChartCover2 := finite_chart_cover_implication e.frobBase e.hOptimal e.hMLeB2 e.hAnalyticInput7 hLink2 hDerived8 hCombined4 hFinalStep hStage7 hAux hPDisc hPCount
  have hEntropyBase2 : LinearFiberChangeCondition := r.hEntropyBase2
  have hUniform13 : StandardRepresentations := r.hUniform13 e.hUnitNondegenerate e.hJ1 e.hJLeCube e.hLambdaPowLeJ
  have hHT : uniformHeightOrSubspace := r.hHT e.hJLeCube
  have hHeightTail : PeriodDifferenceInMonodromySpan := r.hHeightTail hUniform13 hHT e.cliffordSums
  have hHeightMain : ApproximationRationality := r.hHeightMain e.hHeightInput4 hUniform13 hHT e.hHeightAux10 hHeightTail
  have hDiscBound : MonodromyNormalizesLieAlgebra := r.hDiscBound e.hJ1 e.hJLeCube e.hA1Bound e.hGradient e.hModelAux4
  have hRBase : ThetaSubgroupExists := r.hRBase
  have hRDerived : CoordinateModelExists := r.hRDerived e.hL2 e.hOptimalInput e.hSymmetricInput e.hDim3 hJoinStep hRStep3 hRBase
  have hDZeroBase : boundedFrameRescaling := r.hDZeroBase hUniform13 hHT
  have hLimitInput2 : mainStatement := r.hLimitInput2 e.hDPos3
  have hTripleNormLimit : tripleNormLimit := r.hTripleNormLimit e.hUnitNondegenerate e.hNorm9 e.hJLeCube e.hKInput2 e.cliffordSums hLimitInput2
  have hSmallHeight : MonodromyHasMeans := r.hSmallHeight hHT hDZeroBase hTripleNormLimit
  have hAnalytic23 : BoundedDescendedSections := r.hAnalytic23
  have hOrbitBase2 : CoboundaryModuloSubmodule := r.hOrbitBase2
  have hJAux8 : ShiftExistsStatement := r.hJAux8 e.hJ1 hJoinStep
  have hPGrading : SubharmonicConstancy2 := r.hPGrading e.recursiveBound2 e.hDPos3 e.hK2 hPAux4
  have hStep52 : LocalPosDefDerivativeProperty := r.hStep52 e.hUnitNondegenerate
  have hHeightAux7 : InvariantSelfAdjointProjection := r.hHeightAux7 hUniform13 hHT hTripleNormLimit
  have hHeightStep : InvariantCenterExists := r.hHeightStep e.hUnitNondegenerate e.hJ1 e.hJLeCube e.hLambdaPowLeJ hPGrading hStep52 hLimitInput2 hHeightAux7
  have hCore12 : TorsionPoints2 := r.hCore12
  have hD0 : CoordinateAlgebraTraceOrthogonality := r.hD0 hCore12 hSmallHeight hOrbitBase2 hJAux8 hHeightStep
  have hAuxBase : DifferenceSpanStable := r.hAuxBase hLimitInput2 hHeightMain
  have hOneLeW4 : hWLe3 := r.hOneLeW4 hSmallHeight hAnalytic23 hOrbitBase2 hJAux8 hHeightStep hD0 hAuxBase
  have hBlockBase : HarmonicRealPartSublinear := r.hBlockBase e.hBlockInput
  have hHeightCombine : InvariantFunctionalBound := r.hHeightCombine e.hJ1 hHeightMain hHeightAux7
  have hAckSourceAux : HolomorphicImpliesContDiffOne := r.hAckSourceAux e.hUnitNondegenerate e.hJ1 e.hJLeCube hJoinStep hPGrading hBlockBase hLimitInput2 hHeightMain hHeightCombine
  have hPowDiv3 : hPowDiv2 := r.hPowDiv3 hSmallHeight hHeightMain hAnalytic23 hJAux8 hAckSourceAux
  have hConstBase : FreezeCoefficientsInModule := r.hConstBase hCore12
  have hConstStep : BoundedDegreeAlgebraicRelations := r.hConstStep hCore12 hConstBase
  have hConstMain : ModPSpanWitness := r.hConstMain e.hML2 e.hOptimalInput hCore12 hConstStep
  have hLStep : MinimalLieDataExists := minimal_lie_data_proof e.hL2 e.lieTransport e.hML2 e.hOptimalInput e.hSymmetricInput e.hMFourth e.subvar e.subvarSpec e.hDim3 e.hModelInput3 e.hModelAux4 hHeightMain hDiscBound hRDerived hOneLeW4 hPowDiv3 hConstMain
  have hDerivedBound : CommutationCriterion := r.hDerivedBound e.hL2 e.hEnergy4 e.lieTransport e.hDerivedInput e.hOptimalInput e.hSymmetricInput
  have hEmbedBound : ConstantParametersFromGrowth := r.hEmbedBound e.hUnitNondegenerate e.hNPos7 e.hDPos3 hPEmbedStep
  have hCubeBound5 : CompatibleFromConstantParams := r.hCubeBound5 e.estimates4 e.polyBounds e.hOptimalInput
  have hStepBound6 : LogDerivativesAreUpper := r.hStepBound6 e.hUnitNondegenerate e.hNorm9 e.hML2
  have hLogLower9 : BoundedSymplecticDiagonalization := r.hLogLower9 e.hOneLeL4 e.polyBounds
  have hCubeLog : CommutingPartExists := r.hCubeLog e.estimates4 e.polyBounds
  have hFourthBound2 : QualitativeReduction := r.hFourthBound2 e.hML2 e.hMFourth e.subvarSpec hLogLower9 hCubeLog
  have hRootBound4 : uniformFromCore := r.hRootBound4 e.hML2 e.hOptimalInput e.hMFourth e.subvar hFourthBound2
  have hMidStep : LieEnvelopeDimensionCondition := lie_envelope_reduction e.hUnitNondegenerate e.hStepInput3 e.hStepAux20 e.hBLower2 e.hFinalInput3 hEntropyBase2 hRootOfPow hLStep hDerivedBound hEmbedBound hCubeBound5 hStepBound6 hRootBound4
  have hDerivedBound2 : DiscTranscendenceStatement := reduced_main_assembly e.hN1 e.hInput29 e.hPowInput e.hPowAux2_2 e.hPowAux3_2 e.hGrowth32 e.hPowStep e.hAux40 e.hExtra4 e.hPartitionInput hRBound11 hDerivedSpec hMidStep
  have hTailStep : ConnectedPrimeLocusLift := prime_locus_lift_reduction e.hPartitionAux4 e.exists_polynomial_family e.hStepInput3 e.hStepAux20 e.hDPos3 e.hInput28 e.hPart6 e.hFinal25
  have hSymmBound : MinimalLieAlgebraLeast := r.hSymmBound e.hL2 e.estimates4 e.lieTransport e.hML2 e.hOptimalInput e.hMFourth e.subvar e.subvarSpec
  have hDerivedCondition : ExceptionalLocusStatement := subvariety_monodromy_assembly e.frobBase e.hMatrixInput e.hMLeB2 e.hDepth8 e.hDim3 hCMStatement hDerived8 hRootOfPow hTailStep hLStep hSymmBound
  have hEntropy2 : GaloisEquivarianceOfCharpoly := r.hEntropy2 e.hJLeCube e.hMFourth hRStep3
  have hQInput : PolynomialBezoutPreparation := r.hQInput
  have hQStep4 : AlgebraicAnalyticRingCondition := r.hQStep4 hQInput
  have hGlobalInput : SplitTranscendenceBasisCondition := r.hGlobalInput
  have hLocalInput2 : AlgebraicityUnderLocalCoordinates := r.hLocalInput2 e.exists_analytic_local_inverse
  have hWInput : AlgebraicMatrixBasisCondition := r.hWInput hQStep4
  have hCountStep2 : AnalyticFirstIntegralConstancy := r.hCountStep2 hQStep4
  have hQBound17 : DerivationKernelCondition := r.hQBound17 e.hUnitNondegenerate hQStep4 hCountStep2
  have hQCount : BlockVectorSpanPropagation := r.hQCount e.hUnitNondegenerate e.hNorm9 e.hNPos7 e.hThirdInput
  have hTailInput : EvaluationRankAndConjugation := r.hTailInput
  have hLocalAux7 : LocalCoordinateInverseCondition := r.hLocalAux7 e.hDim3 e.exists_analytic_local_inverse
  have hWBound7 : LocalParametrizationCondition := r.hWBound7 e.hUnitNondegenerate e.hNorm9 e.hFourthInput e.hFifthInput e.hAux40 hQInput hQStep4 hLocalAux7
  have hMainResult : AnalyticChartCoverStatement := final_reduction_assembly2 e.hL2 e.lieTransport e.hOptimalInput e.hMatrixInput e.subvar e.hPartitionInput e.algebraic e.growth2 e.frobBase e.hMLeB2 e.hNPos7 hRBound11 hEntropy2 hSymmBound hDerivedSpec hMidStep hQStep4 hGlobalInput hLocalInput2 hWInput hQBound17 hQCount hTailInput hWBound7
  ⟨⟨hStep, hDerivedBound2, hDerivedCondition, hMainResult⟩, hLStep, hSymmBound, hConstStep⟩

end MixedShimura2.AnalyticUniformization
