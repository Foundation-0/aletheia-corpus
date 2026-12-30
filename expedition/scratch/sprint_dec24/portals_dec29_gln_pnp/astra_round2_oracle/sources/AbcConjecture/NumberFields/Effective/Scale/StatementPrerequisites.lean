import AbcConjecture.NumberFields.Effective.Scale.WordStatement
import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement
import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement
import AbcConjecture.NumberFields.Effective.Representatives.Statement
import AbcConjecture.NumberFields.Effective.Fiber.Statement
import AbcConjecture.NumberFields.Effective.FiltrationSteps.Assembly
import AbcConjecture.NumberFields.Effective.SymmetryLemma.Statement
import AbcConjecture.NumberFields.Effective.Exact.StatementStages
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

structure ScalePrerequisites : Prop where
  var : VarTop
  world : SetupLemmas
  rep : Rep.RepresentativeLaws
  repNum : Rep.RepNum
  fib : Fiber.FiberLemmas
  fibNum : Fiber.FibNum
  steps : Steps.StepsLaws
  spread : Spread.SpreadLaws
  exact : Exact.Out
  words : MachineQ.WordsAdmissible

def SizesAdmissible : Prop := ∀ (n b C Q : ℕ) (c₀ J t : ℝ), Big n b C c₀ J t → 100 ≤ Q → n ≤ Q → (Q : ℝ) ^ 200 ≤ t →
  (∀ z ∈ szSet J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧ 100 * (n : ℝ) * (szSet J t Q).card ≤ t ^ 3
def ThresholdCondition : Prop := ∀ (n m : ℕ) (J : ℝ), n ≤ m → (preF m : ℝ) ≤ J →
  (AuxiliaryScaleConstant 2000 n : ℝ) ≤ J ∧ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ Real.log J ∧ (100 * m ^ 3) ^ 12 ≤ preF m

def PreBoundsOf : Prop := ScalePrerequisites → PreBounds
def NumsOfPreOf : Prop := ScalePrerequisites → PreBounds → NumsOfPre
def HasKOfPreOf : Prop := ScalePrerequisites → PreBounds → NumsOfPre → HasKOfPre
def HasStepOfPreOf : Prop := ScalePrerequisites → PreBounds → NumsOfPre → HasStepOfPre
def HasConOfPreOf : Prop := ScalePrerequisites → PreBounds → NumsOfPre → HasConOfPre
def MildClosureOf : Prop := ScalePrerequisites → MildFiltrationsClosed
def StandardRepLawsOf : Prop := ScalePrerequisites → MildFiltrationsClosed → EffectiveStandardRepLawsHold
def FamOfMoveOf : Prop := ScalePrerequisites → FamOfMove
def StdRepGramDistOf : Prop := ScalePrerequisites → MildFiltrationsClosed → EffectiveStandardRepGramForm
def ShearMoveOf : Prop := ScalePrerequisites → ShearMove
def ShearInvarianceReduction : Prop := ScalePrerequisites → RepresentativeShearInvariant
def StdRepFrameOf : Prop := ScalePrerequisites → RepresentativeShearInvariant → StdRepFrameBlocks
def MoveCompositionOf : Prop := ScalePrerequisites → EffectiveMovesCompose
def StepMoveOf : Prop := ScalePrerequisites → EffectiveStandardRepLawsHold → FamOfMove → EffectiveStandardRepGramForm → StepMove
def UpperBoundOf : Prop := ScalePrerequisites → UpperBound
def IndexBoundOf : Prop := ScalePrerequisites → IndexBound
def RungCombinatoricsOf : Prop := ScalePrerequisites → RungCombinatorics
def ShearFactsOf : Prop := ScalePrerequisites → RungCombinatorics → ShearFacts
def GramFactsOf : Prop := ScalePrerequisites → RungCombinatorics → GramFacts
def GramGainOf : Prop := ScalePrerequisites → RungCombinatorics → GramFacts → GramGain
def ReferenceRepExistsOf : Prop := ScalePrerequisites → RungCombinatorics → EffectiveStandardRepLawsHold → ExistsBoxesWithCanonicalReps
def GoodExistsOf : Prop := ScalePrerequisites → RungCombinatorics → MildFiltrationsClosed → StepMove → GoodExists
def LadderMoveOf : Prop := ScalePrerequisites → RungCombinatorics → EffectiveMovesCompose → LadderMove
def LatticeFactsOf : Prop := ScalePrerequisites → RungCombinatorics → GramFacts → EffectiveStandardRepLawsHold → FamOfMove → EffectiveStandardRepGramForm → EffectiveMovesCompose → LadderMove → LatticeFacts
def AnchorFreeOf : Prop := ScalePrerequisites → RungCombinatorics → ShearFacts → FamOfMove → AnchorFree
def AnchorSlopeOf : Prop := ScalePrerequisites → LatticeFacts → AnchorSlope
def AnchorTopOf : Prop := ScalePrerequisites → MildFiltrationsClosed → LatticeFacts → AnchorFree → AnchorSlope → AnchorTop
def AnchorGainOf : Prop := ScalePrerequisites → RungCombinatorics → GramFacts → GramGain → EffectiveStandardRepLawsHold → FamOfMove → EffectiveStandardRepGramForm → AnchorGain
def AnchorSmallOf : Prop := ScalePrerequisites → RungCombinatorics → ShearFacts → ShearMove → LatticeFacts → AnchorSmall
def AnchorRayOf : Prop := ScalePrerequisites → RungCombinatorics → GramFacts → EffectiveStandardRepLawsHold → FamOfMove → EffectiveStandardRepGramForm → AnchorRay
def AnchorShearOf : Prop := ScalePrerequisites → RungCombinatorics → EffectiveStandardRepLawsHold → FamOfMove → EffectiveStandardRepGramForm → RepresentativeShearInvariant → AnchorShear
def AnchorMovesOf : Prop := ScalePrerequisites → RungCombinatorics → ShearFacts → ShearMove → AnchorMoves
def ShapedMoveOf : Prop := ScalePrerequisites → ShapedMove
def FrameFactsOf : Prop := ScalePrerequisites → FrameFacts
def FixFactsOf : Prop := ScalePrerequisites → FrameFacts → FixFacts
def HeightLowerOf : Prop := ScalePrerequisites → RungCombinatorics → GramFacts → MildFiltrationsClosed → EffectiveStandardRepLawsHold → FamOfMove → EffectiveStandardRepGramForm → HeightLower
def TightLevelOf : Prop := ScalePrerequisites → MildFiltrationsClosed → EffectiveStandardRepLawsHold → TightLevel
def ValsExistOf : Prop := ScalePrerequisites → RungCombinatorics → GramFacts → EffectiveStandardRepLawsHold → FamOfMove → EffectiveStandardRepGramForm → MildFiltrationsClosed → TightLevel → ValsExist
def TrackStepOf : Prop := ScalePrerequisites → GramFacts → MildFiltrationsClosed → FrameFacts → TrackStep
def TrackOpsOf : Prop := ScalePrerequisites → TrackOps
def TrackWordsOf : Prop := ScalePrerequisites → RungCombinatorics → FamOfMove → TrackOps → TrackWords
def TrackValOf : Prop := ScalePrerequisites → EffectiveStandardRepLawsHold → StdRepFrameBlocks → TrackStep → TrackOps → TrackVal
def WordShapedOf : Prop := ScalePrerequisites → FixFacts → TrackWords → TrackVal → WordShaped
def SlabUpperBoundOf : Prop := ScalePrerequisites → MildFiltrationsClosed → EffectiveStandardRepLawsHold → WordShaped → UpperBound → UpperBoundAtSlabPoint
def CornerOf : Prop := ScalePrerequisites → RungCombinatorics → EffectiveStandardRepLawsHold → FamOfMove → EffectiveStandardRepGramForm → Corner
def WordTopOf : Prop := ScalePrerequisites → MildFiltrationsClosed → ShapedMove → WordShaped → WordTop
def AtomTightOf : Prop := ScalePrerequisites → TrackWords → TrackVal → AtomTight
def CongruenceOf : Prop := ScalePrerequisites → RungCombinatorics → GramFacts → MildFiltrationsClosed → EffectiveStandardRepLawsHold → StdRepFrameBlocks → HeightLower → TrackStep → TrackWords → TrackVal → Congruence
def LiouvilleOf : Prop := ScalePrerequisites → RungCombinatorics → EffectiveStandardRepLawsHold → StdRepFrameBlocks → FamOfMove → EffectiveStandardRepGramForm → IndexBound → WordShaped → UpperBoundAtSlabPoint → Corner → Liouville
def ReductionOf : Prop := ScalePrerequisites → RungCombinatorics → FamOfMove → TrackWords → TrackVal → Reduction
def TemplateShapeOf : Prop := ScalePrerequisites → TemplateShape
def NumeratorsOf : Prop := ScalePrerequisites → Numerators
def TemplateSlopeLawsOf : Prop := ScalePrerequisites → TemplateShape → Numerators → NormalisedTemplateSlopeLaws
def SlopeLawsAtStdScaleOf : Prop := ScalePrerequisites → TemplateShape → Numerators → FrameFacts → AnchorExists → ValsExist → WordTop → AtomTight → Congruence → Liouville → Reduction → NormalisedTemplateSlopeLaws → SlopeLawsAtOneStdScale
def SizeInequalitiesOf : Prop := ScalePrerequisites → SizesAdmissible
def ThresholdConditionReduction : Prop := ScalePrerequisites → ThresholdCondition

structure Stages : Prop where
  preBounds : PreBoundsOf
  numsOfPre : NumsOfPreOf
  hasKOfPre : HasKOfPreOf
  hasStepOfPre : HasStepOfPreOf
  hasConOfPre : HasConOfPreOf
  mildClosure : MildClosureOf
  standardRepLaws₂ : StandardRepLawsOf
  famOfMove : FamOfMoveOf
  rpDist : StdRepGramDistOf
  shearMove : ShearMoveOf
  shearInvariance : ShearInvarianceReduction
  stdRepFrame : StdRepFrameOf
  moveComposition₂ : MoveCompositionOf
  stepMove : StepMoveOf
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
  anchorSlope : AnchorSlopeOf
  anchorTop : AnchorTopOf
  anchorGain : AnchorGainOf
  anchorSmall : AnchorSmallOf
  anchorRay : AnchorRayOf
  anchorShear : AnchorShearOf
  anchorMoves : AnchorMovesOf
  shapedMove : ShapedMoveOf
  frameFacts : FrameFactsOf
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
  slopeLawsAtStdScale : SlopeLawsAtStdScaleOf
  sizeInequalities : SizeInequalitiesOf
  threshold_condition_stage : ThresholdConditionReduction

end AbcNumberFields.E.Scale
