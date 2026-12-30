import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.Effective.Scale.Assembly

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)

theorem anchorExists_of (rungs : RungCombinatorics) (ref : ExistsBoxesWithCanonicalReps) (good : GoodExists) (lat : LatticeFacts) (top : AnchorTop)
    (gain : AnchorGain) (small : AnchorSmall) (ray : AnchorRay) (shear : AnchorShear) (moves : AnchorMoves) :
    AnchorExists := by
  intro A n ι _ _ K dep τ hK sh cuts M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, ndvd, clean⟩ := good K dep τ hK.num sh R cuts M hc hM hM'
  obtain ⟨mx, mv, mv0, off⟩ := moves K dep τ hK.num sh R q m hq
  have r := rungs K dep τ hK.num sh
  refine ⟨⟨q, R.pt q m, R.F, sz K dep ∘ base K dep τ, fun l => m * rr K τ l, mv, hq.le,
    ((A.pl q).nu_ray_laws _ 0).2.1, R.confF, fun α => ⟨(r.kind.2 α ▸ (r.size (base K dep τ α)).1 :), (r.size _).2⟩, mx, mv0, fun z hz => (off z hz).2,
    (lat K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, gain K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, ndvd, fun ω hω hτ => ⟨R.referenceLattice q m ω, ((A.pl q).nu_ray_laws _ 0).2.1,
    ray K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      shear K dep τ hK.num sh R q m hq ω z _ supp (off z fun l I => (hz l I).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))).1⟩⟩

structure PairIntervalFacts : Prop where
  pairCountingLawsOf : PairCountingLawsOf₂
  houseFacts : HouseFactsOf
  transfer : TransferOf
  gramBounds : GramBoundsOf
  exactPointLawsOf : ExactPointLawsOf₂
  representativeMoveLawsOf : RepresentativeMoveLawsOf₂
  boxFacts : BoxFactsOf
  scaleBox : ScaleBoxOf
  repMetric : RepMetricOf
  repSum : RepSumOf
  fibreRed : FibreRedOf
  fibreRep : FibreRepOf
  shapedFiltrationLawsOf : ShapedFiltrationLawsOf₂
  spreadDouble : SpreadDoubleOf
  symDouble : SymDoubleOf
  slopeTop : SlopeTopOf
  midpoint : MidpointOf
  repBlock : RepBlockOf
  halfLabels : HalfLabelsOf
  leafBounds : LeafBoundsOf
  windowExists : WindowExistsOf

theorem slopeLaws_of (arith : ∃ A : Arith, FrobeniusLaw A) (extend : ExistsSharpDegree) (laws : NumberFieldModelLaws) (pairCount : PairCount)
    (existsGoodBasis : ExistsGoodBasis) (removal : ExistsRemovalData) (level : ExistsContinuedLevel) (kit : PairIntervalFacts)
    (st : Stages) : SlopeLaws := by
  have pairCountingLawsOf : PairCountingLaws := kit.pairCountingLawsOf pairCount
  have houseFacts : HouseFacts := kit.houseFacts
  have transfer : Transfer := kit.transfer pairCountingLawsOf
  have gramBounds : GramBounds := kit.gramBounds
  have exactPointLawsOf : ExactPointLaws := kit.exactPointLawsOf
  have representativeMoveLawsOf : RepresentativeMoveLaws := kit.representativeMoveLawsOf
  have boxFacts : BoxFacts := kit.boxFacts
  have scaleBox : ScaleBox := kit.scaleBox
  have repMetric : RepMetric := kit.repMetric pairCountingLawsOf transfer exactPointLawsOf
  have repSum : RepSum := kit.repSum pairCountingLawsOf transfer exactPointLawsOf representativeMoveLawsOf
  have fibreRed : FibreRed := kit.fibreRed pairCountingLawsOf houseFacts
  have fibreRep : FibreRep := kit.fibreRep pairCountingLawsOf exactPointLawsOf fibreRed
  have shapedFiltrationLawsOf : ShapedFiltrationLaws := kit.shapedFiltrationLawsOf pairCountingLawsOf transfer exactPointLawsOf
  have spreadDouble : SpreadDouble := kit.spreadDouble
  have symDouble : SymDouble := kit.symDouble pairCountingLawsOf transfer spreadDouble
  have slopeTop : SlopeTop := kit.slopeTop transfer symDouble
  have midpoint : Midpoint := kit.midpoint
  have repBlock : RepBlock := kit.repBlock exactPointLawsOf representativeMoveLawsOf
  have halfLabels : HalfLabels := kit.halfLabels
  have leafBounds : LeafBounds := kit.leafBounds
  have windowExists : WindowExists := kit.windowExists pairCount
  have finish : Finish := st.finish pairCountingLawsOf gramBounds exactPointLawsOf representativeMoveLawsOf
  have liftBasic : LiftBasic := st.liftBasic pairCountingLawsOf exactPointLawsOf representativeMoveLawsOf boxFacts finish
  have liftSum : LiftSum := st.liftSum pairCountingLawsOf transfer boxFacts repBlock finish
  have liftSharp : LiftSharp := st.liftSharp pairCountingLawsOf houseFacts exactPointLawsOf representativeMoveLawsOf boxFacts fibreRed halfLabels finish
  have liftRemove : LiftRemove := st.liftRemove pairCountingLawsOf gramBounds exactPointLawsOf representativeMoveLawsOf boxFacts repSum finish
  have liftPush : LiftPush := st.liftPush pairCountingLawsOf representativeMoveLawsOf boxFacts scaleBox finish
  have existsSpanning : ExistsSpanning := st.existsSpanning existsGoodBasis
  have orderFacts : OrderFacts := st.orderFacts
  have adaptAt : AdaptAt := st.adaptAt orderFacts
  have swapAt : SwapAt := st.swapAt exactPointLawsOf orderFacts
  have planeExactPointsOf₂ : PlaneExactPoints := st.planeExactPointsOf₂ exactPointLawsOf orderFacts
  have movesOf : MovesOf := st.movesOf boxFacts
  have fullCurve : FullCurve := st.fullCurve pairCountingLawsOf fibreRep orderFacts
  have auxPrime : AuxPrime := st.auxPrime pairCountingLawsOf houseFacts representativeMoveLawsOf boxFacts repMetric gramBounds swapAt fullCurve
  have untwist : Untwist := st.untwist
  have liftSpread : LiftSpread := st.liftSpread pairCountingLawsOf houseFacts exactPointLawsOf representativeMoveLawsOf boxFacts repMetric
    gramBounds halfLabels finish orderFacts planeExactPointsOf₂ fullCurve auxPrime untwist
  have liftGain : LiftGain := st.liftGain pairCountingLawsOf houseFacts representativeMoveLawsOf boxFacts repMetric gramBounds finish
    orderFacts swapAt fullCurve auxPrime untwist
  have sharpBasic : SharpBasic := st.sharpBasic pairCountingLawsOf representativeMoveLawsOf boxFacts finish liftBasic liftSum orderFacts adaptAt
  have liftLower : LiftLower := st.liftLower houseFacts liftBasic liftRemove orderFacts movesOf liftGain sharpBasic
  have intDouble : IntDouble := st.intDouble liftBasic liftSum liftSharp liftRemove liftPush
  have intAll : IntAll := st.intAll liftBasic intDouble
  have liftBuild : LiftBuild := st.liftBuild liftBasic orderFacts movesOf liftSpread sharpBasic
  have liftStrip : LiftStrip := st.liftStrip liftBuild liftLower sharpBasic
  have liftDescend : LiftDescend := st.liftDescend houseFacts orderFacts movesOf liftGain liftLower liftStrip
    sharpBasic
  have mildClosure : MildFiltrationsClosed := st.mildClosure transfer
  have standardRepLaws₂ : StandardRepLawsHold := st.standardRepLaws₂ pairCountingLawsOf transfer exactPointLawsOf representativeMoveLawsOf shapedFiltrationLawsOf mildClosure
  have rowFacts : RowFacts := st.rowFacts
  have stdRepExtension : StdRepExtendsToFamily := st.stdRepExtension pairCountingLawsOf exactPointLawsOf standardRepLaws₂ rowFacts
  have stdRepFrame : StdRepFrameBlocks := st.stdRepFrame standardRepLaws₂ rowFacts
  have boxMoves : BoxMoves := st.boxMoves boxFacts
  have rpDist : StandardRepGramForm := st.rpDist pairCountingLawsOf gramBounds representativeMoveLawsOf repMetric mildClosure
  have moveComposition₂ : MovesCompose := st.moveComposition₂
  have hasK : CanonicalRepresentativesExist := st.hasK pairCountingLawsOf exactPointLawsOf representativeMoveLawsOf repSum rowFacts
  have translateCurveRep : CurveOfTranslatesRep := st.translateCurveRep pairCountingLawsOf houseFacts representativeMoveLawsOf fibreRep
  have stepMove : StepMove := st.stepMove pairCountingLawsOf houseFacts standardRepLaws₂ rowFacts boxMoves rpDist translateCurveRep
  have stdRepDoubling : StdRepIndependentCopy := st.stdRepDoubling pairCountingLawsOf transfer representativeMoveLawsOf repBlock mildClosure
  have copies : Copies := st.copies mildClosure standardRepLaws₂ boxMoves rpDist stdRepDoubling
  have upperBound : UpperBound := st.upperBound
  have indexBound : IndexBound := st.indexBound
  have rungCombinatoricsOf₂ : RungCombinatorics := st.rungCombinatoricsOf₂
  have shearFacts : ShearFacts := st.shearFacts rungCombinatoricsOf₂
  have gramFacts : GramFacts := st.gramFacts gramBounds rungCombinatoricsOf₂
  have gramGain : GramGain := st.gramGain gramBounds rungCombinatoricsOf₂ gramFacts
  have referenceRepExists : ExistsBoxesWithCanonicalReps := st.referenceRepExists rungCombinatoricsOf₂ hasK stdRepExtension copies
  have goodExists : GoodExists := st.goodExists pairCountingLawsOf transfer rungCombinatoricsOf₂ mildClosure stepMove
  have ladderMove : LadderMove := st.ladderMove rungCombinatoricsOf₂ moveComposition₂
  have latticeFacts : LatticeFacts := st.latticeFacts rungCombinatoricsOf₂ gramFacts standardRepLaws₂ boxMoves rpDist moveComposition₂ ladderMove
  have anchorFree : AnchorFree := st.anchorFree pairCountingLawsOf rungCombinatoricsOf₂ shearFacts boxMoves
  have mergeBound : MergeBound := st.mergeBound midpoint gramFacts
  have anchorSlope : AnchorSlope := st.anchorSlope latticeFacts mergeBound
  have anchorTop : AnchorTop := st.anchorTop shapedFiltrationLawsOf slopeTop mildClosure latticeFacts anchorFree anchorSlope
  have anchorGain : AnchorGain := st.anchorGain rungCombinatoricsOf₂ gramFacts gramGain stdRepExtension boxMoves rpDist
  have anchorSmall : AnchorSmall := st.anchorSmall rungCombinatoricsOf₂ shearFacts boxMoves latticeFacts
  have anchorRay : AnchorRay := st.anchorRay rungCombinatoricsOf₂ gramFacts standardRepLaws₂ boxMoves rpDist
  have anchorShear : AnchorShear := st.anchorShear rungCombinatoricsOf₂ standardRepLaws₂ rowFacts boxMoves rpDist
  have anchorMoves : AnchorMoves := st.anchorMoves rungCombinatoricsOf₂ shearFacts boxMoves
  have fixFacts : FixFacts := st.fixFacts exactPointLawsOf rowFacts
  have heightLower : HeightLower := st.heightLower shapedFiltrationLawsOf rungCombinatoricsOf₂ gramFacts mildClosure standardRepLaws₂ boxMoves rpDist
  have tightLevel : TightLevel := st.tightLevel shapedFiltrationLawsOf mildClosure standardRepLaws₂
  have valsExist : ValsExist := st.valsExist rungCombinatoricsOf₂ gramFacts hasK standardRepLaws₂ boxMoves rpDist mildClosure tightLevel
  have trackStep : TrackStep := st.trackStep pairCountingLawsOf exactPointLawsOf representativeMoveLawsOf mildClosure
  have trackOps : TrackOps := st.trackOps pairCountingLawsOf
  have trackWords : TrackWords := st.trackWords pairCountingLawsOf rungCombinatoricsOf₂ boxMoves trackOps
  have trackVal : TrackVal := st.trackVal standardRepLaws₂ rowFacts stdRepFrame trackStep trackOps
  have wordShaped : WordShaped := st.wordShaped pairCountingLawsOf fixFacts trackWords trackVal
  have slabUpperBound : UpperBoundAtSlabPoint := st.slabUpperBound shapedFiltrationLawsOf mildClosure standardRepLaws₂ wordShaped upperBound
  have corner : Corner := st.corner gramBounds rungCombinatoricsOf₂ standardRepLaws₂ rowFacts boxMoves rpDist
  have wordTop : WordTop := st.wordTop shapedFiltrationLawsOf mildClosure rowFacts wordShaped
  have atomTight : AtomTight := st.atomTight rowFacts trackWords trackVal
  have congruence : Congruence := st.congruence houseFacts mildClosure standardRepLaws₂ rowFacts stdRepFrame translateCurveRep heightLower
    trackStep trackWords trackVal
  have liouville : Liouville := st.liouville rungCombinatoricsOf₂ standardRepLaws₂ rowFacts stdRepFrame boxMoves rpDist indexBound
    wordShaped slabUpperBound corner
  have reduction : Reduction := st.reduction pairCountingLawsOf houseFacts rungCombinatoricsOf₂ boxMoves trackWords trackVal
  have templateShape : TemplateShape := st.templateShape
  have numerators : Numerators := st.numerators
  have templateSlopeLaws : NormalisedTemplateSlopeLaws := st.templateSlopeLaws houseFacts templateShape
  have frameFacts : FrameFacts := st.frameFacts rowFacts
  have anchorExists : AnchorExists := anchorExists_of rungCombinatoricsOf₂ referenceRepExists goodExists latticeFacts anchorTop anchorGain
    anchorSmall anchorRay anchorShear anchorMoves
  have slopeLawsAtStdScale : SlopeLawsAtOneStdScale := st.slopeLawsAtStdScale templateShape numerators frameFacts anchorExists valsExist
    wordTop atomTight congruence liouville reduction templateSlopeLaws
  have paramsExist : ParamsExist := st.paramsExist
  have sizeInequalities : SizesAdmissible := st.sizeInequalities leafBounds
  have preBounds : PreBounds := st.preBounds
  have liftUnits : LiftUnits := st.liftUnits preBounds
  have baseLifts : BaseLifts := st.baseLifts pairCount sizeInequalities preBounds
  have removalFits : RemovalFits := st.removalFits preBounds liftUnits baseLifts intAll
  have unitInequalities : ScaleUnitInequalities := st.unitInequalities houseFacts preBounds
  have contextLifts : ScaleVariableLifts := st.contextLifts pairCountingLawsOf houseFacts representativeMoveLawsOf liftBasic liftDescend preBounds liftUnits
    baseLifts removalFits
  intro F _ _ T s m J hyp one hJ
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := nonempty_degree A₀
  obtain ⟨B, dg, sharp⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.Scale.order_le_of_hyp hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := paramsExist F T.n m J n0 nm hJ
  obtain ⟨G⟩ := removal F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := existsSpanning F
  obtain ⟨s₁, s₂⟩ := sizeInequalities F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, big, sizes, -, ξ, cont⟩ := level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : Host := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, ov⟩ := windowExists (A := A) S₀ ξ (laws A) (S₀.κ_nonneg.trans num.kap.2.1) cont
  have pre : Pre (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω := ⟨par, num, big, ov, sizes, sharp⟩
  exact slopeLawsAtStdScale (A := A) T (mkCtx S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨unitInequalities pre, (contextLifts pre).1, (contextLifts pre).2⟩ hyp one rfl tol

end AbcNumberFields.DegreeFree.Layer.Bounded
