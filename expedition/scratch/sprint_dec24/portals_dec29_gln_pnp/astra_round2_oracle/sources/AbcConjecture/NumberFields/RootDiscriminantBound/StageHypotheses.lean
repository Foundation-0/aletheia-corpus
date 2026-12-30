import AbcConjecture.NumberFields.RootDiscriminantBound.UnitChoice

namespace AbcNumberFields.DegreeFree.Layer.Bounded

def FinishOf : Prop := PairCountingLaws → GramBounds → ExactPointLaws → RepresentativeMoveLaws → Finish
def LiftBasicOf : Prop := PairCountingLaws → ExactPointLaws → RepresentativeMoveLaws → BoxFacts → Finish → LiftBasic
def LiftSumOf : Prop := PairCountingLaws → Transfer → BoxFacts → RepBlock → Finish → LiftSum
def LiftSharpOf : Prop := PairCountingLaws → HouseFacts → ExactPointLaws → RepresentativeMoveLaws → BoxFacts → FibreRed → HalfLabels → Finish →
  LiftSharp
def LiftRemoveOf : Prop := PairCountingLaws → GramBounds → ExactPointLaws → RepresentativeMoveLaws → BoxFacts → RepSum → Finish → LiftRemove
def LiftPushOf : Prop := PairCountingLaws → RepresentativeMoveLaws → BoxFacts → ScaleBox → Finish → LiftPush
def ExistsSpanningOf : Prop := ExistsGoodBasis → ExistsSpanning
def OrderFactsOf : Prop := OrderFacts
def AdaptAtOf : Prop := OrderFacts → AdaptAt
def SwapAtOf : Prop := ExactPointLaws → OrderFacts → SwapAt
def PlaneExactPointsOf : Prop := ExactPointLaws → OrderFacts → PlaneExactPoints
def MovesOfOf : Prop := BoxFacts → MovesOf
def FullCurveOf : Prop := PairCountingLaws → FibreRep → OrderFacts → FullCurve
def AuxPrimeOf : Prop := PairCountingLaws → HouseFacts → RepresentativeMoveLaws → BoxFacts → RepMetric → GramBounds → SwapAt →
  FullCurve →
  AuxPrime
def UntwistOf : Prop := Untwist
def LiftSpreadOf : Prop := PairCountingLaws → HouseFacts → ExactPointLaws → RepresentativeMoveLaws → BoxFacts → RepMetric → GramBounds →
  HalfLabels → Finish → OrderFacts → PlaneExactPoints → FullCurve → AuxPrime → Untwist →
  LiftSpread
def LiftGainOf : Prop := PairCountingLaws → HouseFacts → RepresentativeMoveLaws → BoxFacts → RepMetric → GramBounds → Finish →
  OrderFacts → SwapAt → FullCurve → AuxPrime → Untwist →
  LiftGain
def SharpBasicOf : Prop := PairCountingLaws → RepresentativeMoveLaws → BoxFacts → Finish → LiftBasic → LiftSum → OrderFacts → AdaptAt →
  SharpBasic
def LiftLowerOf : Prop := HouseFacts → LiftBasic → LiftRemove → OrderFacts → MovesOf → LiftGain → SharpBasic → LiftLower
def IntDoubleOf : Prop := LiftBasic → LiftSum → LiftSharp → LiftRemove → LiftPush → IntDouble
def IntAllOf : Prop := LiftBasic → IntDouble → IntAll
def LiftBuildOf : Prop := LiftBasic → OrderFacts → MovesOf → LiftSpread → SharpBasic → LiftBuild
def LiftStripOf : Prop := LiftBuild → LiftLower → SharpBasic → LiftStrip
def LiftDescendOf : Prop := HouseFacts → OrderFacts → MovesOf → LiftGain → LiftLower → LiftStrip → SharpBasic →
  LiftDescend
def MildClosureOf : Prop := Transfer → MildFiltrationsClosed
def StandardRepLawsOf : Prop := PairCountingLaws → Transfer → ExactPointLaws → RepresentativeMoveLaws → ShapedFiltrationLaws → MildFiltrationsClosed → StandardRepLawsHold
def RowFactsOf : Prop := RowFacts
def StdRepExtensionOf : Prop := PairCountingLaws → ExactPointLaws → StandardRepLawsHold → RowFacts → StdRepExtendsToFamily
def StdRepFrameOf : Prop := StandardRepLawsHold → RowFacts → StdRepFrameBlocks
def BoxMovesOf : Prop := BoxFacts → BoxMoves
def StdRepGramDistOf : Prop := PairCountingLaws → GramBounds → RepresentativeMoveLaws → RepMetric → MildFiltrationsClosed → StandardRepGramForm
def MoveCompositionOf : Prop := MovesCompose
def HasKOf : Prop := PairCountingLaws → ExactPointLaws → RepresentativeMoveLaws → RepSum → RowFacts → CanonicalRepresentativesExist
def TranslateCurveRepOf : Prop := PairCountingLaws → HouseFacts → RepresentativeMoveLaws → FibreRep → CurveOfTranslatesRep
def StepMoveOf : Prop := PairCountingLaws → HouseFacts → StandardRepLawsHold → RowFacts → BoxMoves → StandardRepGramForm → CurveOfTranslatesRep → StepMove
def StdRepDoublingOf : Prop := PairCountingLaws → Transfer → RepresentativeMoveLaws → RepBlock → MildFiltrationsClosed → StdRepIndependentCopy
def CopiesOf : Prop := MildFiltrationsClosed → StandardRepLawsHold → BoxMoves → StandardRepGramForm → StdRepIndependentCopy → Copies
def UpperBoundOf : Prop := UpperBound
def IndexBoundOf : Prop := IndexBound
def RungCombinatoricsOf : Prop := RungCombinatorics
def ShearFactsOf : Prop := RungCombinatorics → ShearFacts
def GramFactsOf : Prop := GramBounds → RungCombinatorics → GramFacts
def GramGainOf : Prop := GramBounds → RungCombinatorics → GramFacts → GramGain
def ReferenceRepExistsOf : Prop := RungCombinatorics → CanonicalRepresentativesExist → StdRepExtendsToFamily → Copies → ExistsBoxesWithCanonicalReps
def GoodExistsOf : Prop := PairCountingLaws → Transfer → RungCombinatorics → MildFiltrationsClosed → StepMove → GoodExists
def LadderMoveOf : Prop := RungCombinatorics → MovesCompose → LadderMove
def LatticeFactsOf : Prop := RungCombinatorics → GramFacts → StandardRepLawsHold → BoxMoves → StandardRepGramForm → MovesCompose → LadderMove → LatticeFacts
def AnchorFreeOf : Prop := PairCountingLaws → RungCombinatorics → ShearFacts → BoxMoves → AnchorFree
def MergeBoundOf : Prop := Midpoint → GramFacts → MergeBound
def AnchorSlopeOf : Prop := LatticeFacts → MergeBound → AnchorSlope
def AnchorTopOf : Prop := ShapedFiltrationLaws → SlopeTop → MildFiltrationsClosed → LatticeFacts → AnchorFree → AnchorSlope → AnchorTop
def AnchorGainOf : Prop := RungCombinatorics → GramFacts → GramGain → StdRepExtendsToFamily → BoxMoves → StandardRepGramForm → AnchorGain
def AnchorSmallOf : Prop := RungCombinatorics → ShearFacts → BoxMoves → LatticeFacts → AnchorSmall
def AnchorRayOf : Prop := RungCombinatorics → GramFacts → StandardRepLawsHold → BoxMoves → StandardRepGramForm → AnchorRay
def AnchorShearOf : Prop := RungCombinatorics → StandardRepLawsHold → RowFacts → BoxMoves → StandardRepGramForm → AnchorShear
def AnchorMovesOf : Prop := RungCombinatorics → ShearFacts → BoxMoves → AnchorMoves
def FixFactsOf : Prop := ExactPointLaws → RowFacts → FixFacts
def HeightLowerOf : Prop := ShapedFiltrationLaws → RungCombinatorics → GramFacts → MildFiltrationsClosed → StandardRepLawsHold → BoxMoves → StandardRepGramForm → HeightLower
def TightLevelOf : Prop := ShapedFiltrationLaws → MildFiltrationsClosed → StandardRepLawsHold → TightLevel
def ValsExistOf : Prop := RungCombinatorics → GramFacts → CanonicalRepresentativesExist → StandardRepLawsHold → BoxMoves → StandardRepGramForm → MildFiltrationsClosed → TightLevel → ValsExist
def TrackStepOf : Prop := PairCountingLaws → ExactPointLaws → RepresentativeMoveLaws → MildFiltrationsClosed → TrackStep
def TrackOpsOf : Prop := PairCountingLaws → TrackOps
def TrackWordsOf : Prop := PairCountingLaws → RungCombinatorics → BoxMoves → TrackOps → TrackWords
def TrackValOf : Prop := StandardRepLawsHold → RowFacts → StdRepFrameBlocks → TrackStep → TrackOps → TrackVal
def WordShapedOf : Prop := PairCountingLaws → FixFacts → TrackWords → TrackVal → WordShaped
def SlabUpperBoundOf : Prop := ShapedFiltrationLaws → MildFiltrationsClosed → StandardRepLawsHold → WordShaped → UpperBound → UpperBoundAtSlabPoint
def CornerOf : Prop := GramBounds → RungCombinatorics → StandardRepLawsHold → RowFacts → BoxMoves → StandardRepGramForm → Corner
def WordTopOf : Prop := ShapedFiltrationLaws → MildFiltrationsClosed → RowFacts → WordShaped → WordTop
def AtomTightOf : Prop := RowFacts → TrackWords → TrackVal → AtomTight
def CongruenceOf : Prop := HouseFacts → MildFiltrationsClosed → StandardRepLawsHold → RowFacts → StdRepFrameBlocks → CurveOfTranslatesRep → HeightLower →
  TrackStep → TrackWords → TrackVal →
  Congruence
def LiouvilleOf : Prop := RungCombinatorics → StandardRepLawsHold → RowFacts → StdRepFrameBlocks → BoxMoves → StandardRepGramForm → IndexBound → WordShaped →
  UpperBoundAtSlabPoint → Corner →
  Liouville
def ReductionOf : Prop := PairCountingLaws → HouseFacts → RungCombinatorics → BoxMoves → TrackWords → TrackVal → Reduction
def TemplateShapeOf : Prop := TemplateShape
def NumeratorsOf : Prop := Numerators
def TemplateSlopeLawsOf : Prop := HouseFacts → TemplateShape → NormalisedTemplateSlopeLaws
def FrameFactsOf : Prop := RowFacts → FrameFacts
def SlopeLawsAtStdScaleOf : Prop := TemplateShape → Numerators → FrameFacts → AnchorExists → ValsExist → WordTop →
  AtomTight → Congruence → Liouville → Reduction → NormalisedTemplateSlopeLaws →
  SlopeLawsAtOneStdScale
def ParamsExistOf : Prop := ParamsExist
def SizeInequalitiesOf : Prop := LeafBounds → SizesAdmissible
def PreBoundsOf : Prop := PreBounds
def LiftUnitsOf : Prop := PreBounds → LiftUnits
def BaseLiftsOf : Prop := PairCount → SizesAdmissible → PreBounds → BaseLifts
def RemovalFitsOf : Prop := PreBounds → LiftUnits → BaseLifts → IntAll → RemovalFits
def UnitInequalitiesOf : Prop := HouseFacts → PreBounds → ScaleUnitInequalities
def ContextLiftsOf : Prop := PairCountingLaws → HouseFacts → RepresentativeMoveLaws → LiftBasic → LiftDescend → PreBounds → LiftUnits →
  BaseLifts → RemovalFits →
  ScaleVariableLifts

structure Stages : Prop where
  finish : FinishOf
  liftBasic : LiftBasicOf
  liftSum : LiftSumOf
  liftSharp : LiftSharpOf
  liftRemove : LiftRemoveOf
  liftPush : LiftPushOf
  existsSpanning : ExistsSpanningOf
  orderFacts : OrderFactsOf
  adaptAt : AdaptAtOf
  swapAt : SwapAtOf
  planeExactPointsOf₂ : PlaneExactPointsOf
  movesOf : MovesOfOf
  fullCurve : FullCurveOf
  auxPrime : AuxPrimeOf
  untwist : UntwistOf
  liftSpread : LiftSpreadOf
  liftGain : LiftGainOf
  sharpBasic : SharpBasicOf
  liftLower : LiftLowerOf
  intDouble : IntDoubleOf
  intAll : IntAllOf
  liftBuild : LiftBuildOf
  liftStrip : LiftStripOf
  liftDescend : LiftDescendOf
  mildClosure : MildClosureOf
  standardRepLaws₂ : StandardRepLawsOf
  rowFacts : RowFactsOf
  stdRepExtension : StdRepExtensionOf
  stdRepFrame : StdRepFrameOf
  boxMoves : BoxMovesOf
  rpDist : StdRepGramDistOf
  moveComposition₂ : MoveCompositionOf
  hasK : HasKOf
  translateCurveRep : TranslateCurveRepOf
  stepMove : StepMoveOf
  stdRepDoubling : StdRepDoublingOf
  copies : CopiesOf
  upperBound : UpperBoundOf
  indexBound : IndexBoundOf
  rungCombinatoricsOf₂ : RungCombinatoricsOf
  shearFacts : ShearFactsOf
  gramFacts : GramFactsOf
  gramGain : GramGainOf
  referenceRepExists : ReferenceRepExistsOf
  goodExists : GoodExistsOf
  ladderMove : LadderMoveOf
  latticeFacts : LatticeFactsOf
  anchorFree : AnchorFreeOf
  mergeBound : MergeBoundOf
  anchorSlope : AnchorSlopeOf
  anchorTop : AnchorTopOf
  anchorGain : AnchorGainOf
  anchorSmall : AnchorSmallOf
  anchorRay : AnchorRayOf
  anchorShear : AnchorShearOf
  anchorMoves : AnchorMovesOf
  fixFacts : FixFactsOf
  heightLower : HeightLowerOf
  tightLevel : TightLevelOf
  valsExist : ValsExistOf
  trackStep : TrackStepOf
  trackOps : TrackOpsOf
  trackWords : TrackWordsOf
  trackVal : TrackValOf
  wordShaped : WordShapedOf
  slabUpperBound : SlabUpperBoundOf
  corner : CornerOf
  wordTop : WordTopOf
  atomTight : AtomTightOf
  congruence : CongruenceOf
  liouville : LiouvilleOf
  reduction : ReductionOf
  templateShape : TemplateShapeOf
  numerators : NumeratorsOf
  templateSlopeLaws : TemplateSlopeLawsOf
  frameFacts : FrameFactsOf
  slopeLawsAtStdScale : SlopeLawsAtStdScaleOf
  paramsExist : ParamsExistOf
  sizeInequalities : SizeInequalitiesOf
  preBounds : PreBoundsOf
  liftUnits : LiftUnitsOf
  baseLifts : BaseLiftsOf
  removalFits : RemovalFitsOf
  unitInequalities : UnitInequalitiesOf
  contextLifts : ContextLiftsOf

end AbcNumberFields.DegreeFree.Layer.Bounded
