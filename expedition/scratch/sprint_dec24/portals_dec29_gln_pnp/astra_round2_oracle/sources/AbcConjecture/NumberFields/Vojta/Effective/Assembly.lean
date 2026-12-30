module
public import AbcConjecture.NumberFields.Vojta.Effective.Bound.Lemmas
public import AbcConjecture.NumberFields.Vojta.Effective.FrameInequality.Statement
public import AbcConjecture.NumberFields.Vojta.Effective.ProductFormula.PlaceClasses

@[expose] public section

namespace AbcNumberFields.V.EffectiveHeightInequalities
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem From.at {i : ℕ} (h : From G^[99 ^ i] P) (hG : Good G) (j : ℕ) (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.level_le hij)

theorem From.next {i : ℕ} (h : From G^[99 ^ i] P) (hG : Good G) (hi : i ≤ 99 := by norm_num) :
    From (jump G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.level_le_jump hi b).trans (h' b)

theorem Good.from_lift (hG : Good G) (i : ℕ) (h : ∀ G', Lift G^[99 ^ i] G' → P G') : From G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.lift_level i h')

theorem Good.from_jump (hG : Good G) (h : ∀ G', Jump 1 G^[99 ^ 0] G' → P G') : From (EffectiveHeightInequalities.jump G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

open Size in
theorem sizeLaws_of : LawsOf := by
  intro addMul rational count dependent relative root base cramer above quot span simple deriv norm relation lowest etale
    normal minpoly integral primitive G G' hG
  have h₀ := hG.1
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have am := h₀.from_lift 0 fun _ h => addMul _ _ h
  have co := h₀.from_lift 0 fun _ h => count _ _ h
  have de := h₀.from_lift 1 fun _ h => dependent _ _ h (am.at h₀ 1) (co.at h₀ 1)
  have ov := h₀.from_lift 2 fun _ h => relative _ _ h (de.at h₀ 2)
  have ra := h₁.from_jump fun _ h => rational _ _ h ((am.next h₀).at h₁ 0)
  have no := h₁.from_jump fun _ h => normal _ _ h ((am.next h₀).at h₁ 0) ((ov.next h₀).at h₁ 0)
  replace am := (am.next h₀).next h₁
  replace co := (co.next h₀).next h₁
  replace de := (de.next h₀).next h₁
  replace ov := (ov.next h₀).next h₁
  have ro := h₂.from_lift 0 fun _ h => root _ _ h
  have ba := h₂.from_lift 1 fun _ h => base _ _ h (ro.at h₂ 1)
  have cr := h₂.from_lift 0 fun _ h => cramer _ _ h (am.at h₂ 0) (ra.at h₂ 0)
  have ab := h₂.from_lift 1 fun _ h => above _ _ h (am.at h₂ 1) (cr.at h₂ 1)
  have qu := h₂.from_lift 2 fun _ h => quot _ _ h (ra.at h₂ 2) (de.at h₂ 2) (ba.at h₂ 2) (ab.at h₂ 2)
  have sp := h₂.from_lift 3 fun _ h =>
    span _ _ h (am.at h₂ 3) (ra.at h₂ 3) (de.at h₂ 3) (cr.at h₂ 3) (ab.at h₂ 3) (qu.at h₂ 3)
  have si := h₂.from_lift 0 fun _ h => simple _ _ h
  have dv := h₂.from_lift 1 fun _ h => deriv _ _ h (am.at h₂ 1) (ra.at h₂ 1) (si.at h₂ 1)
  have nm := h₂.from_lift 0 fun _ h => norm _ _ h (ra.at h₂ 0)
  have re := h₂.from_lift 0 fun _ h => relation _ _ h (co.at h₂ 0)
  have et := h₂.from_lift 1 fun _ h => etale _ _ h lowest (re.at h₂ 1)
  have it := h₂.from_lift 4 fun _ h => integral _ _ h minpoly (ra.at h₂ 4) (ov.at h₂ 4) (sp.at h₂ 4) (no.at h₂ 4)
  have pr := h₂.from_lift 0 fun _ h => primitive _ _ h (ra.at h₂ 0) (ov.at h₂ 0)
  exact ⟨(am.next h₂) _ hG.2, (ra.next h₂) _ hG.2, (de.next h₂) _ hG.2, (ov.next h₂) _ hG.2, (qu.next h₂) _ hG.2,
    (sp.next h₂) _ hG.2, (si.next h₂) _ hG.2, (dv.next h₂) _ hG.2, (nm.next h₂) _ hG.2, (et.next h₂) _ hG.2,
    (it.next h₂) _ hG.2, (pr.next h₂) _ hG.2⟩

open Gate in
theorem modelFrameBoundOfCalculus_of (tools : SharpDiscriminant.Rat.RationalSystemLocalFacts) (lattice : SharpDiscriminant.Core.IndependentOfNoShortDual)
    (prescribed : Rational.Prescribed) (denominator : Rational.CommonDenominator) (generic : Cover.GenericPoint)
    (fixed : Taylor.FixedPoint) (rootLift : Taylor.RootLift) (clear : Taylor.ClearRing) (ofLocal : Types.FormOfLocal)
    (localForms : ∀ (p : ℕ) [Fact p.Prime], SharpDiscriminant.Forms.LocalForms p (AbcFoundations.JetTheory.Kb p)) (choice : Types.ClassChoice)
    (height : QuotHeightOf) (wide : CalcOWideWithOf) (descent : DescentStepWithOf) (algebra : StagesAlgebraWithOf)
    (special : SpecializeBoundWithOf) (lattices : LatticesWithOf) (stages : StagesWithOf)
    (killable : FamilyRetractionWithReduction) (master : MasterOWithOf) (merge : MergeWithOf) (system : SystemExistsWithOf)
    (input : InputExistsWithOf) (assembly : BoundedAssemblyReduction) (jets : RootJetsWithOf) (trace : TraceFormWithOf)
    (weights : WeightSumWithOf) (base : BaseExistsWithOf) (descends : FormDescendsWithOf) (lifts : ConclusionAtLifts)
    (cover : CoverWithOf) (deform : DeformationWithOf) (taylor : ClassTaylorWithOf)
    (eliminate : AffineEliminationWithOf) (family : ClassFamilyWithOf) (universal : UniversalAlgebraWithOf)
    (classes : ClassCoverWithOf) (count : ClassCountOf) (forms : ModelFormsWithOf) (formula : ClassFormulaWithOf)
    (gate : ModelFrameBoundOfClassesWith) : ModelFrameBoundOfCalculus := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have wi := h₀.from_lift 0 fun _ h => wide _ _ h hc
  have ds := h₀.from_lift 0 fun _ h => descent _ _ h
  have al := h₀.from_lift 1 fun _ h => algebra tools _ _ h (ds.at h₀ 1)
  have sp := h₀.from_lift 0 fun _ h => special _ _ h
  have sh := h₀.from_lift 0 fun _ h => (lattices lattice _ _ h).2
  have st := h₁.from_jump fun _ h => stages prescribed _ _ h ((wi.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0)
    ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.from_jump fun _ h => jets _ _ h
  have ws := h₁.from_jump fun _ h => weights _ _ h
  have el := h₁.from_jump fun _ h => eliminate clear _ _ h
  have he := h₂.from_lift 0 fun _ h => height _ _ h
  have re := h₂.from_lift 0 fun _ h => (lattices lattice _ _ h).1
  have ki := h₂.from_lift 0 fun _ h => killable tools _ _ h
  have ma := h₂.from_lift 1 fun _ h => master _ _ h (ki.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have me := h₂.from_lift 1 fun _ h => merge prescribed denominator _ _ h (re.at h₂ 1)
  have sy := h₂.from_lift 0 fun _ h => system _ _ h
  have ip := h₂.from_lift 0 fun _ h => input tools _ _ h (sp.at h₂ 0)
  have ra := h₂.from_lift 2 fun _ h => assembly denominator _ _ h (ma.at h₂ 2) (me.at h₂ 2) (sy.at h₂ 2) (ip.at h₂ 2)
    (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.from_lift 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have ba := h₂.from_lift 0 fun _ h => base _ _ h
  have fd := h₂.from_lift 1 fun _ h => descends generic _ _ h (tr.at h₂ 1)
  have pf := h₂.from_lift 3 fun _ h => cover lifts _ _ h (ws.at h₂ 3) (ba.at h₂ 3) (fd.at h₂ 3) (ra.at h₂ 3)
  have df := h₂.from_lift 0 fun _ h => deform fixed rootLift _ _ h
  have ta := h₂.from_lift 1 fun _ h => taylor clear _ _ h (df.at h₂ 1)
  have fa := h₂.from_lift 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.from_lift 0 fun _ h => universal _ _ h
  have cc := h₂.from_lift 0 fun _ h => classes _ _ h
  have cn := h₂.from_lift 0 fun _ h => count _ _ h
  have fo := h₂.from_lift 1 fun _ h => forms ofLocal localForms _ _ h (un.at h₂ 1)
  have cf := h₂.from_lift 4 fun _ h => formula _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.from_lift 5 fun _ h => gate choice _ _ h (fo.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open Field in
theorem stepPart_of (dual : DualExists) (duals : Bertini.DualDerivations) (ext : Bertini.DerivationExt)
    (bertini : Bertini.LogBertini) (minor : Bertini.MinorNeZero) (columns : FrameModel.ColumnExchange)
    (free : FrameModel.FreeCoordinates) (covers : FrameModel.CoverSpecialises)
    (identities : FrameModel.IdentitiesSpecialise) (compare : Slow.FrameSumCompare) (height : QuotHeightOf)
    (tangent : TangentQuotOf) (lift : GenericLift) (etale : EtaleGeneric) (fibration : FibrationOfStateOf)
    (basis : TangentBasisOf) (point : PointWithOf) (rational : RationalHeightWithOf) (deriv : DerivWithOf)
    (generator : MonicGeneratorWithOf) (exchange : ExchangeRelationWithOf) (tree : FrameTreeCardOf)
    (model : ModelExistsWithOf) (gate : FrameBoundWithOf) (choice : ContractionChoiceOf) (root : RootBoundWithOf)
    (contraction : ContractionWithOf) (relation : SmallRelationWithOf) (step : StepWithOf) : StepPart := by
  intro G G' hG (la : From G^[99 ^ 0] _) (mg : From G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.from_lift 0 fun _ h => height _ _ h
  have ta := h₀.from_lift 0 fun _ h => tangent _ _ h
  have fi := h₀.from_lift 0 fun _ h => fibration dual lift etale _ _ h (la.at h₀ 0)
  have po := h₀.from_lift 0 fun _ h => point _ _ h (la.at h₀ 0)
  have rh := h₀.from_lift 1 fun _ h => rational _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.from_lift 0 fun _ h => deriv _ _ h (la.at h₀ 0)
  have ge := h₀.from_lift 0 fun _ h => generator _ _ h (la.at h₀ 0)
  have ex := h₀.from_lift 0 fun _ h => exchange _ _ h (la.at h₀ 0)
  have mo := h₀.from_lift 1 fun _ h =>
    model free covers identities (tree columns) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.from_lift 2 fun _ h => gate _ _ h (la.at h₀ 2) (mo.at h₀ 2) (mg.at h₀ 2)
  have ro := h₀.from_lift 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.from_lift 1 fun _ h =>
    contraction (choice duals ext) bertini minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (ro.at h₀ 1)
  have sr := h₀.from_lift 3 fun _ h => relation compare _ _ h (la.at h₀ 3) (rh.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.from_lift 4 fun _ h => step (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (fi.at h₀ 4) (po.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

open FrameVojtaInequalities in
theorem frameInequalityConsequences_of (dual : DualExists) (ext : Bertini.DerivationExt) (le : Slow.FrameSumLe)
    (euler : Gauss.BlocksWithoutFree) (sum : Charts.SumOverPlaces) (count : Charts.CountOverPlaces)
    (height : QuotHeightOf) (tangent : TangentQuotOf) (point : Field.PointWithOf)
    (rational : Field.RationalHeightWithOf) (frames : FramesWithOf) (quot : QuotFramesWithOf)
    (places : PlacesBoundWithOf) (homogenise : HomogeniseOf) (normal : NormalBoundWithOf) (keeps : NormalKeeps)
    (gauss : GaussWithOf) (terms : TermsWithOf) (integers : IntTermsWithOf) (zero : NoCommonZeroOf)
    (forms : FormsHeightOf) (hypersurface : HypersurfaceWithOf) (field : FieldFramesWithOf)
    (bounds : BoundsOfCoverWithOf) (vojtaDual : VojtaDualWithOf) (vojta : VojtaWithOf) : FrameInequalityConsequences := by
  intro G G' hG (la : From G^[99 ^ 0] _) (nv : From G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.from_lift 0 fun _ h => height _ _ h
  have ta := h₀.from_lift 0 fun _ h => tangent _ _ h
  have po := h₀.from_lift 0 fun _ h => point _ _ h (la.at h₀ 0)
  have rh := h₀.from_lift 1 fun _ h => rational _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.from_lift 1 fun _ h => frames le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (nv.at h₀ 1)
  have qf := h₀.from_lift 2 fun _ h => quot _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.from_lift 0 fun _ h => places _ _ h
  have ho := h₀.from_lift 0 fun _ h => homogenise _ _ h
  have nb := h₀.from_lift 3 fun _ h => normal euler _ _ h (qf.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.from_lift 4 fun _ h => gauss keeps _ _ h (nb.at h₀ 4)
  have te := h₀.from_lift 3 fun _ h => terms _ _ h (qf.at h₀ 3)
  have it := h₀.from_lift 4 fun _ h => integers _ _ h (te.at h₀ 4)
  have nz := h₀.from_lift 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have fh := h₀.from_lift 1 fun _ h => forms _ _ h (nz.at h₀ 1)
  have hy := h₀.from_lift 5 fun _ h => hypersurface _ _ h (fh.at h₀ 5) (ga.at h₀ 5)
  have ff := h₀.from_lift 2 fun _ h => field _ _ h (la.at h₀ 2) (rh.at h₀ 2) (fr.at h₀ 2)
  have bc := h₀.from_lift 0 fun _ h => bounds _ _ h (la.at h₀ 0)
  have vd := h₀.from_lift 3 fun _ h => vojtaDual sum count _ _ h (la.at h₀ 3) (po.at h₀ 3) (bc.at h₀ 3) (ff.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (te.next h₀) _ hG.2, (it.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    vojta dual ext _ ((vd.next h₀) _ hG.2)⟩

end AbcNumberFields.V.EffectiveHeightInequalities
