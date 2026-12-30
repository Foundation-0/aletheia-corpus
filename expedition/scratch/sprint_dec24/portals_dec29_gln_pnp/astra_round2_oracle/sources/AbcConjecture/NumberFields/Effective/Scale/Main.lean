import AbcConjecture.NumberFields.Effective.Scale.Assembly
import AbcConjecture.NumberFields.Effective.Scale.Lemmas
import AbcConjecture.NumberFields.LiouvilleRule.Model
import AbcConjecture.NumberFields.Effective.Scale.ChainOfScales
import AbcConjecture.NumberFields.Effective.Scale.UnitInequalities
import AbcConjecture.NumberFields.Effective.Scale.CanonicalRepresentatives
import AbcConjecture.NumberFields.Effective.Scale.LevelStep
import AbcConjecture.NumberFields.Effective.Scale.CongruentLevel
import AbcConjecture.NumberFields.Effective.Scale.BoundedFiltrations
import AbcConjecture.NumberFields.Effective.Scale.RepresentativeMoves
import AbcConjecture.NumberFields.Effective.Scale.FamiliesOfExactConfigurations
import AbcConjecture.NumberFields.Effective.Scale.RepresentativeDistance
import AbcConjecture.NumberFields.Effective.Scale.ShearMove
import AbcConjecture.NumberFields.Effective.Scale.RepresentativeShear
import AbcConjecture.NumberFields.Effective.Scale.RepresentativeFrame
import AbcConjecture.NumberFields.Effective.Scale.FamilyMoves
import AbcConjecture.NumberFields.Effective.Scale.StepMove
import AbcConjecture.NumberFields.Effective.Scale.UpperBound
import AbcConjecture.NumberFields.Effective.Scale.IndexBound
import AbcConjecture.NumberFields.Effective.Scale.LevelCombinatorics
import AbcConjecture.NumberFields.Effective.Scale.ShearsOnFrame
import AbcConjecture.NumberFields.Effective.Scale.GramNorms
import AbcConjecture.NumberFields.Effective.Scale.GramFrameWeightsExtensionByZero
import AbcConjecture.NumberFields.Effective.Scale.ReferenceDataExists
import AbcConjecture.NumberFields.Effective.Scale.GoodPrimeExists
import AbcConjecture.NumberFields.Effective.Scale.TriangularSubstitutionProduct
import AbcConjecture.NumberFields.Effective.Scale.LatticeAtAuxiliaryPrime
import AbcConjecture.NumberFields.Effective.Scale.AuxiliaryLatticeIndependence
import AbcConjecture.NumberFields.Effective.Scale.AuxiliaryLatticeSlope
import AbcConjecture.NumberFields.Effective.Scale.AuxiliaryLatticeSemistability
import AbcConjecture.NumberFields.Effective.Scale.AuxiliaryLatticeLowerBound
import AbcConjecture.NumberFields.Effective.Scale.SmallIntegerPoints
import AbcConjecture.NumberFields.Effective.Scale.SlabPointOnRay
import AbcConjecture.NumberFields.Effective.Scale.AuxiliaryLatticeShear
import AbcConjecture.NumberFields.Effective.Scale.AdmissiblePointTranslations
import AbcConjecture.NumberFields.Effective.Scale.ShapedMove
import AbcConjecture.NumberFields.Effective.Scale.Frame
import AbcConjecture.NumberFields.Effective.Scale.StabiliserFixesSteps
import AbcConjecture.NumberFields.Effective.Scale.HeightLowerBound
import AbcConjecture.NumberFields.Effective.Scale.TightLevel
import AbcConjecture.NumberFields.Effective.Scale.RepresentativesExist
import AbcConjecture.NumberFields.Effective.Scale.TrackedSteps
import AbcConjecture.NumberFields.Effective.Scale.TrackedSumsMeets
import AbcConjecture.NumberFields.Effective.Scale.TrackedWords
import AbcConjecture.NumberFields.Effective.Scale.TrackedMovedSteps
import AbcConjecture.NumberFields.Effective.Scale.WordShaped
import AbcConjecture.NumberFields.Effective.Scale.SlabUpperBound
import AbcConjecture.NumberFields.Effective.Scale.Corner
import AbcConjecture.NumberFields.Effective.Scale.WordTwistedDegree
import AbcConjecture.NumberFields.Effective.Scale.AtomTight
import AbcConjecture.NumberFields.Effective.Scale.Congruence
import AbcConjecture.NumberFields.Effective.Scale.Liouville
import AbcConjecture.NumberFields.Effective.Scale.Reduction
import AbcConjecture.NumberFields.Effective.Scale.TemplateShape
import AbcConjecture.NumberFields.Effective.Scale.Numerators
import AbcConjecture.NumberFields.Effective.Scale.TemplateSlopeLaws
import AbcConjecture.NumberFields.Effective.Scale.SlopeLawsStandardScale
import AbcConjecture.NumberFields.Effective.Scale.VariableSizes
import AbcConjecture.NumberFields.Effective.Scale.ThresholdBounds

namespace AbcNumberFields.E.Scale

theorem stages : Stages where
  preBounds := preBoundsOf
  numsOfPre := numsOfPreOf
  hasKOfPre := hasKOfPreOf
  hasStepOfPre := hasStepOfPreOf
  hasConOfPre := hasConOfPreOf
  mildClosure := mildClosureOf_holds₂
  standardRepLaws₂ := stdRepMovesOf_holds₂
  famOfMove := famOfMoveOf
  rpDist := rpDistOf
  shearMove := shearMoveOf
  shearInvariance := rpShearOf
  stdRepFrame := rpFrameOf
  moveComposition₂ := moveCompositionOf_holds₂
  stepMove := stepMoveOf
  upperBound := upperBoundOf
  indexBound := indexBoundOf
  rungCombinatoricsOf₂ := rungFactsOf
  shearFacts := shearFactsOf
  gramFacts := gramFactsOf
  gramGain := gramGainOf
  referenceRepExists := refExistsOf
  goodExists := goodExistsOf
  ladderMove := ladderMoveOf
  latticeFacts := latticeFactsOf
  anchorFree := anchorFreeOf
  anchorSlope := anchorSlopeOf
  anchorTop := anchorTopOf
  anchorGain := anchorGainOf
  anchorSmall := anchorSmallOf
  anchorRay := anchorRayOf
  anchorShear := anchorShearOf
  anchorMoves := anchorMovesOf
  shapedMove := shapedMoveOf
  frameFacts := frameFactsOf
  fixFacts := fixFactsOf
  heightLower := heightLowerOf
  tightLevel := tightLevelOf
  valsExist := valsExistOf
  trackStep := trackStepOf
  trackOps := trackOpsOf
  trackWords := trackWordsOf
  trackVal := trackValOf
  wordShaped := wordShapedOf
  slabUpperBound := slabUpperOf
  corner := cornerOf
  wordTop := wordTopOf
  atomTight := atomTightOf
  congruence := congruenceOf
  liouville := liouvilleOf
  reduction := reductionOf
  templateShape := templateShapeOf
  numerators := numeratorsOf
  templateSlopeLaws := templateSlopeLawsOf_holds₂
  slopeLawsAtStdScale := slopeLawsAtStdScaleOf_holds₂
  sizeInequalities := sizeInequalitiesOf_holds₂
  threshold_condition_stage := thresholdConditionReduction_holds

theorem slopeLawsWith_holds : MachineQ.WordSlopeLawsWith preF := slopeLawsWith_of_stages G.modelExists scalePrerequisites_holds stages

theorem length_rule_mod_prime_preF : PreQ preF := MachineQ.length_rule_mod_prime_of_slope_laws preF slopeLawsWith_holds

end AbcNumberFields.E.Scale
