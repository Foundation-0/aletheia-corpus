import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement
import AbcConjecture.NumberFields.Effective.NumericalConstants
import AbcConjecture.Foundations.Models.FiltrationModel
import AbcConjecture.Foundations.WittJets.ExactJets.Existence

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

theorem anchorExists_of (rungs : RungCombinatorics) (ref : ExistsBoxesWithCanonicalReps) (good : GoodExists) (lat : LatticeFacts) (top : AnchorTop)
    (gain : AnchorGain) (small : AnchorSmall) (ray : AnchorRay) (shear : AnchorShear) (moves : AnchorMoves) :
    AnchorExists := by
  intro A d n ι _ _ K dep τ hK sh cuts M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, ndvd, clean⟩ := good K dep τ hK sh R cuts M hc hM hM'
  obtain ⟨mx, mv, mv0, off⟩ := moves K dep τ hK.num sh R q m hq
  have r := rungs K dep τ hK.num sh
  have gap : ∀ β, (sz K dep ∘ base K dep τ) (β, true) + K.zX ≤ (sz K dep ∘ base K dep τ) (β, false) := fun β => by
    have e := r.size_rung β _ (r.effectiveRungBounds (G.Blk.l β)).2.1
    have hJ : 0 ≤ K.J := le_trans (by positivity) hK.num.J_ge
    have h₁ : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by positivity
    have h₂ : 0 ≤ (rr K τ (G.Blk.l β) : ℝ) * K.L := by unfold Ctx.L; positivity
    change K.zX + K.zX ≤ sz K dep (rung K dep β (rr K τ (G.Blk.l β)))
    linarith [hK.num.zs.2.2.2.1]
  refine ⟨⟨q, R.pt q m, R.F, sz K dep ∘ base K dep τ, fun l => m * rr K τ l, mv, hq.mem,
    ((A.pl q).nu_ray_laws _ 0).2.1, R.confF, fun α => r.size _, gap, mx, mv0, fun z hz => (off z hz).2,
    (lat K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, gain K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, ndvd, fun ω hω hτ => ⟨R.auxiliaryPrimeLattice q m ω, ((A.pl q).nu_ray_laws _ 0).2.1,
    ray K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      shear K dep τ hK.num sh R q m hq ω z _ supp (off z hz).1⟩⟩

theorem wordSlopeLawsAtScale_of_pre (kits : ScalePrerequisites) (st : Stages) {A : Arith} {d : Degree A} {T : Template} {S : Lev d T.n} {b C m Q' : ℕ}
    {J t : ℝ} {s : WittJets.Scale} (pre : Pre S b C J t (100 * m ^ 3)) (hyp : MachineQ.Hyp T s m)
    (tol : (100 * m ^ 3) ^ 12 ≤ Q') : MachineQ.WordSlopeLawsAtScale T s m Q' J := by
  have preBounds : PreBounds := st.preBounds kits
  have numsOfPre : NumsOfPre := st.numsOfPre kits preBounds
  have hasKOfPre : HasKOfPre := st.hasKOfPre kits preBounds numsOfPre
  have hasStepOfPre : HasStepOfPre := st.hasStepOfPre kits preBounds numsOfPre
  have hasConOfPre : HasConOfPre := st.hasConOfPre kits preBounds numsOfPre
  have mildClosure : MildFiltrationsClosed := st.mildClosure kits
  have standardRepLaws₂ : EffectiveStandardRepLawsHold := st.standardRepLaws₂ kits mildClosure
  have famOfMove : FamOfMove := st.famOfMove kits
  have rpDist : EffectiveStandardRepGramForm := st.rpDist kits mildClosure
  have shearMove : ShearMove := st.shearMove kits
  have shearInvariance : RepresentativeShearInvariant := st.shearInvariance kits
  have stdRepFrame : StdRepFrameBlocks := st.stdRepFrame kits shearInvariance
  have moveComposition₂ : EffectiveMovesCompose := st.moveComposition₂ kits
  have stepMove : StepMove := st.stepMove kits standardRepLaws₂ famOfMove rpDist
  have upperBound : UpperBound := st.upperBound kits
  have indexBound : IndexBound := st.indexBound kits
  have rungCombinatoricsOf₂ : RungCombinatorics := st.rungCombinatoricsOf₂ kits
  have shearFacts : ShearFacts := st.shearFacts kits rungCombinatoricsOf₂
  have gramFacts : GramFacts := st.gramFacts kits rungCombinatoricsOf₂
  have gramGain : GramGain := st.gramGain kits rungCombinatoricsOf₂ gramFacts
  have referenceRepExists : ExistsBoxesWithCanonicalReps := st.referenceRepExists kits rungCombinatoricsOf₂ standardRepLaws₂
  have goodExists : GoodExists := st.goodExists kits rungCombinatoricsOf₂ mildClosure stepMove
  have ladderMove : LadderMove := st.ladderMove kits rungCombinatoricsOf₂ moveComposition₂
  have latticeFacts : LatticeFacts := st.latticeFacts kits rungCombinatoricsOf₂ gramFacts standardRepLaws₂ famOfMove rpDist moveComposition₂ ladderMove
  have anchorFree : AnchorFree := st.anchorFree kits rungCombinatoricsOf₂ shearFacts famOfMove
  have anchorSlope : AnchorSlope := st.anchorSlope kits latticeFacts
  have anchorTop : AnchorTop := st.anchorTop kits mildClosure latticeFacts anchorFree anchorSlope
  have anchorGain : AnchorGain := st.anchorGain kits rungCombinatoricsOf₂ gramFacts gramGain standardRepLaws₂ famOfMove rpDist
  have anchorSmall : AnchorSmall := st.anchorSmall kits rungCombinatoricsOf₂ shearFacts shearMove latticeFacts
  have anchorRay : AnchorRay := st.anchorRay kits rungCombinatoricsOf₂ gramFacts standardRepLaws₂ famOfMove rpDist
  have anchorShear : AnchorShear := st.anchorShear kits rungCombinatoricsOf₂ standardRepLaws₂ famOfMove rpDist shearInvariance
  have anchorMoves : AnchorMoves := st.anchorMoves kits rungCombinatoricsOf₂ shearFacts shearMove
  have shapedMove : ShapedMove := st.shapedMove kits
  have frameFacts : FrameFacts := st.frameFacts kits
  have fixFacts : FixFacts := st.fixFacts kits frameFacts
  have heightLower : HeightLower := st.heightLower kits rungCombinatoricsOf₂ gramFacts mildClosure standardRepLaws₂ famOfMove rpDist
  have tightLevel : TightLevel := st.tightLevel kits mildClosure standardRepLaws₂
  have valsExist : ValsExist := st.valsExist kits rungCombinatoricsOf₂ gramFacts standardRepLaws₂ famOfMove rpDist mildClosure tightLevel
  have trackStep : TrackStep := st.trackStep kits gramFacts mildClosure frameFacts
  have trackOps : TrackOps := st.trackOps kits
  have trackWords : TrackWords := st.trackWords kits rungCombinatoricsOf₂ famOfMove trackOps
  have trackVal : TrackVal := st.trackVal kits standardRepLaws₂ stdRepFrame trackStep trackOps
  have wordShaped : WordShaped := st.wordShaped kits fixFacts trackWords trackVal
  have slabUpperBound : UpperBoundAtSlabPoint := st.slabUpperBound kits mildClosure standardRepLaws₂ wordShaped upperBound
  have corner : Corner := st.corner kits rungCombinatoricsOf₂ standardRepLaws₂ famOfMove rpDist
  have wordTop : WordTop := st.wordTop kits mildClosure shapedMove wordShaped
  have atomTight : AtomTight := st.atomTight kits trackWords trackVal
  have congruence : Congruence := st.congruence kits rungCombinatoricsOf₂ gramFacts mildClosure standardRepLaws₂ stdRepFrame heightLower trackStep trackWords trackVal
  have liouville : Liouville := st.liouville kits rungCombinatoricsOf₂ standardRepLaws₂ stdRepFrame famOfMove rpDist indexBound wordShaped slabUpperBound corner
  have reduction : Reduction := st.reduction kits rungCombinatoricsOf₂ famOfMove trackWords trackVal
  have templateShape : TemplateShape := st.templateShape kits
  have numerators : Numerators := st.numerators kits
  have templateSlopeLaws : NormalisedTemplateSlopeLaws := st.templateSlopeLaws kits templateShape numerators
  have anchorExists : AnchorExists := anchorExists_of rungCombinatoricsOf₂ referenceRepExists goodExists latticeFacts anchorTop anchorGain
    anchorSmall anchorRay anchorShear anchorMoves
  have slopeLawsAtStdScale : SlopeLawsAtOneStdScale := st.slopeLawsAtStdScale kits templateShape numerators frameFacts anchorExists valsExist wordTop atomTight congruence liouville reduction templateSlopeLaws
  exact slopeLawsAtStdScale T (mkCtx S b J t (100 * m ^ 3)) s m Q' ⟨numsOfPre _ _ _ _ _ _ pre, hasKOfPre _ _ _ _ _ _ pre,
    hasStepOfPre _ _ _ _ _ _ pre, hasConOfPre _ _ _ _ _ _ pre⟩ hyp rfl tol

theorem order_le_of_hyp {T : Template} {s : WittJets.Scale} {m : ℕ} (hyp : MachineQ.Hyp T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have m3 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

theorem slopeLawsWith_of_stages (model : ModelExists) (kits : ScalePrerequisites) (st : Stages) : MachineQ.WordSlopeLawsWith preF := by
  obtain ⟨mo⟩ := model
  obtain ⟨A⟩ := arith_of_model mo
  obtain ⟨d⟩ := nonempty_degree A
  intro T s m wf tau hk hA he hN hmN J hJ
  have hyp : MachineQ.Hyp T s m := ⟨wf, tau, hk, hA, he, hN, hmN⟩
  obtain ⟨nm, n0, hQ, nQ⟩ := order_le_of_hyp hyp
  obtain ⟨t₁, t₂, t₃⟩ := st.threshold_condition_stage kits T.n m J nm hJ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, eff, lev, -⟩ := kits.world
  obtain ⟨W, rfl, -⟩ := eff d 2000 2000 (Numerals.heightLaws_2000 d) (by norm_num) T.n J t₁
  obtain ⟨s₁, s₂⟩ := st.sizeInequalities kits T.n W.b W.C _ W.c₀ W.J W.t W.hBig hQ nQ t₂
  obtain ⟨S, num, sizes, c₀, -⟩ := lev W _ s₁ s₂
  exact wordSlopeLawsAtScale_of_pre kits st ⟨num, c₀ ▸ W.hBig, hQ, n0, nQ, t₂, sizes⟩ hyp t₃

end AbcNumberFields.E.Scale
