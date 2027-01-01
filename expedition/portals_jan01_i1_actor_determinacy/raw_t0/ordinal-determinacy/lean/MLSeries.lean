import MLGround

/-! Read the ordinal choices of the actual ground recursion and the
    actual generic at each stage. -/
namespace UniversalDet.MitchellChoice
noncomputable section
open ZFSet Forcing Iteration Order Limit.Packing
open Stages
variable {D W G M P R : Z} {i j κ σ : Ord}

def row (D : Z) (i : Ord) := (series D i).γ
def pre (D G : Z) (i : Ord) := extension D (G ∩ (series D i).P)

structure Actual (D W G : Z) : Prop where
  run : Run D
  zfc : ModelsZFC W
  sub : D ⊆ W
  ords : ∀ i : Ord, i.toZFSet ∈ W → i.toZFSet ∈ D
  given : ∃ M P R, Presented Construction.restoration M D G P R ∧
    CofinalCuts Construction.restoration D G P R ∧ W = extension D G

theorem existsActual {K : Z} {Ω : Cardinal.{0}} (j : Integration.Joint Ω D K W)
    (b : Limit.Basis D) : ∃ G, Actual D W G := by
  have w := j.construction.witness
  obtain ⟨M,G,P,R,cnt,v,c,h⟩ := w.presentation
  exact ⟨G,Stages.run b cnt,j.zfc,w.sub,w.ordinals,_,_,_,v,c,h⟩

namespace Actual
variable (a : Actual D W G)
include a

theorem stage (hi : i.toZFSet ∈ D) :
    Generic D (series D i).P (series D i).R (G ∩ (series D i).P) := by
  obtain ⟨M,P,R,u,_,_⟩ := a.given
  have p := a.run.process
  obtain ⟨x,y,_⟩ := p.fields hi
  have st := (p.stage_iff x y).mpr ⟨i,hi,rfl,rfl⟩
  exact (u.union.initial _ x _ y st).2.generic u.trans u.sep u.order
    (fun _ h => u.trans _ u.ground h) u.generic

theorem preSub (hi : i.toZFSet ∈ D) : pre D G i ⊆ W := by
  obtain ⟨M,P,R,u,c,h⟩ := a.given
  have p := (a.run.process.fields hi).1
  exact evaluations_subset (eval_extension _ _) a.zfc.1 a.sub
    (h.symm ▸ u.partial_mem c p)

theorem inc (h : j < i) (hi : i.toZFSet ∈ D) : row D j < row D i := by
  have hj := a.run.basis.model.trans _ hi (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  have next : (j+1).toZFSet ∈ D := by
    rw [Ordinal.toZFSet_add_one]
    exact a.run.basis.model.adjoin hj hj
  have lt := (a.run.built next).success.advances_at (a.run.built hj).success rfl
  rcases (succ_le_iff.mpr h).eq_or_lt with e|l
  · exact lt.trans_eq (congrArg (row D) e)
  · exact lt.trans_le ((a.run.built hi).success.above _ l)

theorem above (hi : i.toZFSet ∈ D) : i ≤ row D i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_contra! lt
    have hj := a.run.basis.model.trans _ hi (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
    exact (a.inc lt hi).not_ge (ih _ lt hj)

theorem chose (hi : i.toZFSet ∈ D) :
    StepOrdinal D (graphOn i.toZFSet (Recurrence.process rule D ∅)) i.toZFSet
      (series D i).P (series D i).R ∅ (row D i).toZFSet := by
  have r := a.run
  have d := r.layer hi
  obtain ⟨x,out,_⟩ := d.success r.basis r.real (fun _ h => (r.older hi _ h).success)
  have e := Recurrence.process_eq rule_code r.basis.model r.basis.model.empty (isOrdinal_toZFSet _)
    hi out.2.2.1 (d.record_unique out)
  have eq := ((r.built hi).record.symm.trans e)
  have q := out.2.2.2.1
  rw [← eq] at q
  obtain ⟨k,_,_,_,_,_,choice,_,_,t⟩ := q
  have v := (record_inj t).2.2.1
  exact v.symm ▸ choice

theorem first : Next D Ordinal.omega0 (row D 0) := by
  have zero : (0 : Ord).toZFSet ∈ D := by simpa using a.run.basis.model.empty
  have d := a.run.layer zero
  exact (Rows.next_iff (a.run.built zero).success.ctx.row).mp
    ((step_first d.toBackground d.tab rfl).mp (a.chose zero))

theorem limit (hi : i.toZFSet ∈ D) (lim : IsSuccLimit i) :
    ∃ σ, IsLUB (row D '' Set.Iio i) σ ∧ Rows.AtLimit (pre D G i) σ (row D i) := by
  have d := a.run.layer hi
  have m := a.run.basis.model
  have pos : 0 < i := bot_lt_iff_ne_bot.mpr (isSuccLimit_iff_of_orderBot.mp lim).1
  obtain ⟨σ,ub,hs⟩ := Frame.previous_sup (γ := row D) m pos
    (Stages.univ_mem m d.tab) (fun _ h => (d.tab.bounds m h).2.1)
  have dec := (step_limit d.toBackground d.tab lim ub hs).mp (a.chose hi)
  have b := a.run.built hi
  have c := b.success
  have g := a.stage hi
  have k := (Rows.decision_iff c.ctx.base c.top b.hom g hs c.ctx.row).mp dec
  exact ⟨_,ub,(Rows.limit_iff (c.ctx.base.ground g c.ctx.row)).mp k⟩

theorem covers (hi : (i+1).toZFSet ∈ D) (hk : κ.toZFSet ∈ D)
    (low : row D i < κ) (lt : κ < row D (i+1)) :
    ∃ f ∈ W, Approx.Surjects (row D i).toZFSet κ.toZFSet f := by
  have r := a.run
  have hj : (i+1+1).toZFSet ∈ D := by
    rw [Ordinal.toZFSet_add_one]
    exact r.basis.model.adjoin hi hi
  have d := r.layer hj
  have old := fun j h => (r.older hj j h).success
  obtain ⟨C,A,w,p,t,cuts,_⟩ := r.real d old
  have cut : ∀ h ∈ C.cuts, Stages.Cut D (series D) h := fun h hh => ((cuts h).mp hh).2
  have g : Frame.GenericOver A D (G ∩ (series D (i+1+1)).P) := by
    change Generic D C.poset A.relation _
    rw [p,t]
    exact a.stage hj
  have e := Frame.Levels.of_success cut old
  have h : i+1 < d.frame.endPt := lt_succ _
  have c := w.columns e g (fun j hj' => (old _ hj').adj j rfl)
    (fun j hj' => (old _ hj').advances_at (old j ((lt_succ _).trans hj')) rfl)
  have k := c.covers i h _ (rankIn_iff.mpr ⟨hk,(Ordinal.rank_toZFSet _).trans_lt lt⟩)
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr low⟩
  have sub := (r.legal.nested h hj).proj.sub
  have same : G ∩ (series D (i+1+1)).P ∩ (series D (i+1)).P = G ∩ (series D (i+1)).P := by
    ext x
    rw [mem_inter,mem_inter,mem_inter]
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,sub z.2⟩,z.2⟩⟩
  rw [w.earlier _ h,same] at k
  obtain ⟨f,hf,s⟩ := k
  exact ⟨f,a.preSub hi hf,s⟩

#print axioms first
#print axioms limit
#print axioms covers
end Actual
end
end UniversalDet.MitchellChoice
