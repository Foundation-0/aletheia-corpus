/- Reading edition
Packages core, geometric, reduction and specialization hypotheses as structures, and
combines them with height inputs to prove weighted perturbation finiteness and the general
birational finiteness statement.
-/

import P.Varieties.R.ReductionAndSpecializationStatements

open SmoothHypersurfaces2 ProjectiveVarieties2.B

namespace ProjectiveVarieties2.D

structure CoreHypotheses : Prop extends DirectionsIncluded where
  patchData : LocalChartUnitExists
  finiteContainment : SmoothHypersurfaces2.FinitelyGenInertiaFiniteness
  additionLawsExistIff : W.SmoothnessLaws
  baseData5 : W.residualJacobianWitness

structure GeometricHypotheses : Prop extends ImportedFoundations where
  baseExport : chartIntegralityStatement
  szpiroExport : IntegralityCertificatesExist
  areaExport : GenericPointBaseChange
  periodExport : GenericPointExistence
  comparisonExport : GeneralTypeDescendsFromSpecialization
  fieldData5 : ExistsHypersurfaceModel
  twistExport : RelationSpreadsToSpecialization
  squarefreeExport : FinitelyManyDescentFields

structure ReductionInputs2 : Prop where
  combineInputs2 : CoreHypotheses → AlgebraicHeightComparison → BoundedHeightFiniteness3 → HeightBoundImpliesFiniteness
  baseCondition : CoreHypotheses → DyadicMatrixPairsDense
  initialData3 : CoreHypotheses → OrbitSpecializationFiniteness
  deriveCondition : CoreHypotheses → OrbitSpecializationFiniteness → FiniteCoveringPrinciple
  summand : CoreHypotheses → homogeneousIntegralSpan
  content : CoreHypotheses → homogeneousIntegralSpan → primeReductionContent
  proper : CoreHypotheses → SmoothOrbitRelationClosed
  ofOrbitClosed : CoreHypotheses → SmoothOrbitRelationClosed → residueGeneratorsClosed
  homogeneousGenerators : CoreHypotheses → generatorsDetermineSaturation
  ofSummand : CoreHypotheses → homogeneousIntegralSpan → residueGeneratorsLift
  idealWitnesses : CoreHypotheses → primeReductionContent → SmoothOrbitRelationClosed → generatorsDetermineSaturation → reductionGivesModelData
  assembleWitnesses : CoreHypotheses → homogeneousIntegralSpan → residueGeneratorsClosed → generatorsDetermineSaturation → residueGeneratorsLift → reductionGivesModelData → uniformDegreeModel
  fullBoxFactor : CoreHypotheses → DyadicMatrixPairsDense → formFamilyParametrization
  frameInput : CoreHypotheses → finiteOrbitSpecialization
  uniformFrameStep : CoreHypotheses → (∀ a, 0 < a → ExistsInvariantFormMetric a 0) → SmoothCanonicalClassExists → ProjectiveVarieties2.UniformFrameExistence → GenericHeightBoundHolds → ∀ a, 0 < a → coefficientControl a 0
  positivePairCriterion : CoreHypotheses → logTensorOfPotentialGoodReduction → FramedHeightBoundHolds → ∀ a b, 0 < a → 0 < b → coefficientControl a b
  linearReduction : CoreHypotheses → HeightBoundImpliesFiniteness → FiniteCoveringPrinciple → formFamilyParametrization → finiteOrbitSpecialization → formsFiniteUpToGL
  finiteStabilizer2 : CoreHypotheses → finiteStabilizer3
  scalarRigidity : CoreHypotheses → congruentRootIsScalar
  scalarReduction : CoreHypotheses → congruentRootIsScalar → galoisCocycleScalar
  stabilizerReduction2 : CoreHypotheses → finiteStabilizer3 → galoisCocycleScalar → finiteTwistsOverField
  linear : CoreHypotheses → uniformDegreeModel → formsFiniteUpToGL → finiteTwistsOverField → ∀ a b, 0 < a → coefficientControl a b → ProjectiveFiniteness.ControlledApproximation a b

structure SpecializationInputs : Prop where
  localData7 : GeometricHypotheses → LogTensorInversionBound → LogExpansionDescends
  localAction : GeometricHypotheses → DyadicMatrixPairsDense → genericFamilyParametrization
  pairData : GeometricHypotheses → homogeneousIntegralSpan → residueGeneratorsClosed → uniformGeneratorDegree
  baseData7 : GeometricHypotheses → uniformProjectionInFamilies
  assembleLocal : GeometricHypotheses → IntegralLogTensorExpansion → FramedHeightBoundHolds → HeightBoundImpliesFiniteness → FiniteCoveringPrinciple → genericFamilyParametrization → uniformGeneratorDegree → uniformProjectionInFamilies → finiteProjectionPolynomials
  components : GeometricHypotheses → BirationalFiniteness
  orbitData : GeometricHypotheses → primeReductionContent → centeredValuationExists
  closedOrbitData : GeometricHypotheses → primeReductionContent → SmoothOrbitRelationClosed → derivationsPreserveValuation
  globalData : GeometricHypotheses → uniqueValuationGeneralType
  auxData4 : GeometricHypotheses → inertiaAutomorphismTrivial
  assembleGlobal : GeometricHypotheses → centeredValuationExists → derivationsPreserveValuation → uniqueValuationGeneralType → inertiaAutomorphismTrivial → inertiaLiftsAgree
  toProjectiveFiniteness : GeometricHypotheses → finiteProjectionPolynomials → BirationalFiniteness → inertiaLiftsAgree → ProjectiveFiniteness.ImportedGeneralCase

theorem weightedPerturbation_of_inputs (o : CoreHypotheses) (q : ReductionInputs2) (hFirstInput : AlgebraicHeightComparison) (hSecondInput2 : BoundedHeightFiniteness3) :
    ∀ a b, 0 < a → coefficientControl a b → ProjectiveFiniteness.ControlledApproximation a b :=
  have hC9 := q.combineInputs2 o hFirstInput hSecondInput2
  have hBaseCondition3 := q.baseCondition o
  have hInitialData3 := q.initialData3 o
  have hDerivedCondition2 := q.deriveCondition o hInitialData3
  have hSummand2 := q.summand o
  have hContent := q.content o hSummand2
  have hAdmissible29 := q.proper o
  have hFromProper := q.ofOrbitClosed o hAdmissible29
  have hIdealInput := q.homogeneousGenerators o
  have hFromSummand := q.ofSummand o hSummand2
  have hIdealWitnesses := q.idealWitnesses o hContent hAdmissible29 hIdealInput
  have hIdealReduction := q.assembleWitnesses o hSummand2 hFromProper hIdealInput hFromSummand hIdealWitnesses
  have hBaseReduction := q.fullBoxFactor o hBaseCondition3
  have hFrameInput4 := q.frameInput o
  have hLinearReduction := q.linearReduction o hC9 hDerivedCondition2 hBaseReduction hFrameInput4
  have hStabilizerInput := q.finiteStabilizer2 o
  have hScalarRigidity := q.scalarRigidity o
  have hScalarReduction := q.scalarReduction o hScalarRigidity
  have hStabilizerReduction := q.stabilizerReduction2 o hStabilizerInput hScalarReduction
  have hLinear7 := q.linear o hIdealReduction hLinearReduction hStabilizerReduction
  hLinear7

theorem general_case_of_all_inputs (o : CoreHypotheses) (o' : GeometricHypotheses) (q : ReductionInputs2) (q' : SpecializationInputs) (hFirstInput : AlgebraicHeightComparison) (hSecondInput2 : BoundedHeightFiniteness3)
    (hGrowthExport : IntegralLogTensorExpansion) (hSpecializationInput : FramedHeightBoundHolds) : ProjectiveFiniteness.ImportedGeneralCase :=
  have hC9 := q.combineInputs2 o hFirstInput hSecondInput2
  have hBaseCondition3 := q.baseCondition o
  have hInitialData3 := q.initialData3 o
  have hDerivedCondition2 := q.deriveCondition o hInitialData3
  have hSummand2 := q.summand o
  have hContent := q.content o hSummand2
  have hAdmissible29 := q.proper o
  have hFromProper := q.ofOrbitClosed o hAdmissible29
  have hLocalAction := q'.localAction o' hBaseCondition3
  have hLocalSummand := q'.pairData o' hSummand2 hFromProper
  have hLocalInput5 := q'.baseData7 o'
  have hSpecialization4 := q'.assembleLocal o' hGrowthExport hSpecializationInput hC9 hDerivedCondition2 hLocalAction hLocalSummand hLocalInput5
  have hComponents5 := q'.components o'
  have hContentReduction := q'.orbitData o' hContent
  have hProperContent := q'.closedOrbitData o' hContent hAdmissible29
  have hComponentInput2 := q'.globalData o'
  have hComponentCompanion := q'.auxData4 o'
  have hComponentReduction := q'.assembleGlobal o' hContentReduction hProperContent hComponentInput2 hComponentCompanion
  have hResult := q'.toProjectiveFiniteness o' hSpecialization4 hComponents5 hComponentReduction
  hResult

end ProjectiveVarieties2.D
