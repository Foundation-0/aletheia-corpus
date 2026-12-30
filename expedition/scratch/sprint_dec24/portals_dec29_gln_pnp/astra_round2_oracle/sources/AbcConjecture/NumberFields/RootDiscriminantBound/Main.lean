import AbcConjecture.NumberFields.RootDiscriminantBound.Assembly
import AbcConjecture.NumberFields.AllDegrees.SingleScale.MostPairs
import AbcConjecture.NumberFields.AllDegrees.SingleScale.NormsAndHouses
import AbcConjecture.NumberFields.AllDegrees.SingleScale.TransferToPairs
import AbcConjecture.NumberFields.AllDegrees.SingleScale.GramBounds
import AbcConjecture.NumberFields.AllDegrees.Slope.ExactPoints
import AbcConjecture.NumberFields.AllDegrees.SingleScale.RepresentativeMoves
import AbcConjecture.NumberFields.AllDegrees.SingleScale.ExactConfigurations
import AbcConjecture.NumberFields.AllDegrees.SingleScale.ApproximateBox
import AbcConjecture.NumberFields.AllDegrees.SingleScale.RepresentativeMetric
import AbcConjecture.NumberFields.AllDegrees.SingleScale.RepresentativeSum
import AbcConjecture.NumberFields.AllDegrees.SingleScale.FibreReduction
import AbcConjecture.NumberFields.AllDegrees.Slope.FibreRepresentative
import AbcConjecture.NumberFields.AllDegrees.SingleScale.ShapedFiltrations
import AbcConjecture.NumberFields.AllDegrees.SingleScale.SpreadDoubling
import AbcConjecture.NumberFields.AllDegrees.SingleScale.SymmetricDoubling
import AbcConjecture.NumberFields.AllDegrees.SingleScale.SymmetricSlopeBound
import AbcConjecture.NumberFields.AllDegrees.SingleScale.BusemannConcavity
import AbcConjecture.NumberFields.AllDegrees.SingleScale.RepresentativeDirectSum
import AbcConjecture.NumberFields.AllDegrees.SingleScale.HalfPointDistance
import AbcConjecture.NumberFields.AllDegrees.SingleScale.HalvingTreeBounds
import AbcConjecture.NumberFields.AllDegrees.SingleScale.PairsAboveLevel
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.Rounding
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.Basic
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.Sum
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.SharpFibre
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.RowRemoval
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.ShearedVariables
import AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.SpanningBasis
import AbcConjecture.NumberFields.RootDiscriminantBound.Frames.OrderWeights
import AbcConjecture.NumberFields.RootDiscriminantBound.Frames.AdaptedRows
import AbcConjecture.NumberFields.RootDiscriminantBound.Shears.RowExchange
import AbcConjecture.NumberFields.RootDiscriminantBound.Frames.PlaneExactPoints
import AbcConjecture.NumberFields.RootDiscriminantBound.Moves.ShortIntegerVectors
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.ShearCurve
import AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.AuxiliaryPrime
import AbcConjecture.NumberFields.RootDiscriminantBound.UpperBounds.TwistedHeightToHeight
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.FreeFibre
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.OrderExchange
import AbcConjecture.NumberFields.RootDiscriminantBound.Shears.SharpLifts
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.OrderLowering
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.IntegerDoubling
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.IntegerAllSizes
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.Tree
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.FlagDerivativeRemoval
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.Descent
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.BoundedFiltrations
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.Moves
import AbcConjecture.NumberFields.RootDiscriminantBound.Frames.Rows
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.SubfamilyExtension
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.TwoPointFrames
import AbcConjecture.NumberFields.RootDiscriminantBound.Moves.BoxMoves
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.Distances
import AbcConjecture.NumberFields.RootDiscriminantBound.Moves.VariableFamilies
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.Canonical
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.TranslateCurve
import AbcConjecture.NumberFields.RootDiscriminantBound.Shears.PrimePowerShear
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.IndependentCopy
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.DyadicSums
import AbcConjecture.NumberFields.RootDiscriminantBound.UpperBounds.FiltrationRay
import AbcConjecture.NumberFields.RootDiscriminantBound.Words.IndexBound
import AbcConjecture.NumberFields.RootDiscriminantBound.Scales.LevelCombinatorics
import AbcConjecture.NumberFields.RootDiscriminantBound.Shears.UnitriangularOnFrame
import AbcConjecture.NumberFields.RootDiscriminantBound.Frames.GramNorms
import AbcConjecture.NumberFields.RootDiscriminantBound.Frames.GramIncrement
import AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.ReferenceData
import AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.GoodPrimeExistence
import AbcConjecture.NumberFields.RootDiscriminantBound.Moves.UnitriangularProduct
import AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.AuxiliaryPrimeLattice
import AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.FrameIndependence
import AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.ReferenceLatticeIncrement
import AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.SlopeFunction
import AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.LatticeSemistability
import AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.LatticeIncrement
import AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.SmallIntegerPoints
import AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.SlabPointRay
import AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.SlabPointShear
import AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.AdmissibleMoves
import AbcConjecture.NumberFields.RootDiscriminantBound.Words.StabiliserFixed
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.HeightLowerBound
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.TightStep
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.ExistenceForAllWeights
import AbcConjecture.NumberFields.RootDiscriminantBound.Words.StepReduction
import AbcConjecture.NumberFields.RootDiscriminantBound.Words.TrackedSumsAndMeets
import AbcConjecture.NumberFields.RootDiscriminantBound.Words.TrackedLatticeWords
import AbcConjecture.NumberFields.RootDiscriminantBound.Words.MovedSteps
import AbcConjecture.NumberFields.RootDiscriminantBound.Words.ShapedLatticeWords
import AbcConjecture.NumberFields.RootDiscriminantBound.UpperBounds.SlabPoint
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.Corners
import AbcConjecture.NumberFields.RootDiscriminantBound.Words.TwistedDegreeBound
import AbcConjecture.NumberFields.RootDiscriminantBound.Words.AtomTightness
import AbcConjecture.NumberFields.RootDiscriminantBound.Words.DepthOneCongruence
import AbcConjecture.NumberFields.RootDiscriminantBound.Words.Liouville
import AbcConjecture.NumberFields.RootDiscriminantBound.Words.Reduction
import AbcConjecture.NumberFields.RootDiscriminantBound.Scales.TemplateShape
import AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.Numerators
import AbcConjecture.NumberFields.RootDiscriminantBound.SlopeLaws.AtBasePoint
import AbcConjecture.NumberFields.RootDiscriminantBound.Frames.Frame
import AbcConjecture.NumberFields.RootDiscriminantBound.SlopeLaws.StandardScale
import AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.Existence
import AbcConjecture.NumberFields.RootDiscriminantBound.Scales.AdmissibleLiftSizes
import AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.ScaleChain
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.UnitInequalities
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.BaseIntegerLifts
import AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.RemovalBounds
import AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.ScaleInequalities
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.OneVariable

namespace AbcNumberFields.DegreeFree.Layer.Bounded

theorem pairIntervalFacts_holds : PairIntervalFacts where
  pairCountingLawsOf := pairCountingLawsOf_holds
  houseFacts := houseFactsOf
  transfer := transferOf
  gramBounds := gramBoundsOf
  exactPointLawsOf := exactPointLawsOf_holds
  representativeMoveLawsOf := representativeMoveLawsOf_holds
  boxFacts := boxFactsOf
  scaleBox := scaleBoxOf
  repMetric := repMetricOf
  repSum := repSumOf
  fibreRed := fibreRedOf
  fibreRep := fibreRepOf
  shapedFiltrationLawsOf := shapedFiltrationLawsOf_holds
  spreadDouble := spreadDoubleOf
  symDouble := symDoubleOf
  slopeTop := slopeTopOf
  midpoint := midpointOf
  repBlock := repBlockOf
  halfLabels := halfLabelsOf
  leafBounds := leafBoundsOf
  windowExists := windowExistsOf

theorem stages : Stages where
  finish := finishOf
  liftBasic := liftBasicOf
  liftSum := liftSumOf
  liftSharp := liftSharpOf
  liftRemove := liftRemoveOf
  liftPush := liftPushOf
  existsSpanning := existsSpanningOf
  orderFacts := orderFactsOf
  adaptAt := adaptAtOf
  swapAt := swapAtOf
  planeExactPointsOf₂ := planeExactPointsOf_holds
  movesOf := movesOfOf
  fullCurve := fullCurveOf
  auxPrime := auxPrimeOf
  untwist := untwistOf
  liftSpread := liftSpreadOf
  liftGain := liftGainOf
  sharpBasic := sharpBasicOf
  liftLower := liftLowerOf
  intDouble := intDoubleOf
  intAll := intAllOf
  liftBuild := liftBuildOf
  liftStrip := liftStripOf
  liftDescend := liftDescendOf
  mildClosure := mildClosureOf_holds
  standardRepLaws₂ := stdRepMovesOf_holds
  rowFacts := rowFactsOf
  stdRepExtension := rpExtOf
  stdRepFrame := rpFrameOf
  boxMoves := boxMovesOf
  rpDist := rpDistOf
  moveComposition₂ := moveCompositionOf_holds
  hasK := hasKOf
  translateCurveRep := curveRpOf
  stepMove := stepMoveOf
  stdRepDoubling := rpDoubleOf
  copies := copiesOf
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
  mergeBound := mergeBoundOf
  anchorSlope := anchorSlopeOf
  anchorTop := anchorTopOf
  anchorGain := anchorGainOf
  anchorSmall := anchorSmallOf
  anchorRay := anchorRayOf
  anchorShear := anchorShearOf
  anchorMoves := anchorMovesOf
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
  templateSlopeLaws := templateSlopeLawsOf_holds
  frameFacts := frameFactsOf
  slopeLawsAtStdScale := slopeLawsAtStdScaleOf_holds
  paramsExist := paramsExistOf
  sizeInequalities := sizeInequalitiesOf_holds
  preBounds := preBoundsOf
  liftUnits := liftUnitsOf
  baseLifts := baseLiftsOf
  removalFits := removalFitsOf
  unitInequalities := ctxNumsOf
  contextLifts := ctxLiftsOf

end AbcNumberFields.DegreeFree.Layer.Bounded
