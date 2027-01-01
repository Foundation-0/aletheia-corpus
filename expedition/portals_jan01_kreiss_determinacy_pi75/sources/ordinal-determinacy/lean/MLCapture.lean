import MLLevels

/-! Factor the actual successor and capture every subset of the row
    cardinal from the full restoration at that successor. -/
namespace UniversalDet.MitchellChoice
noncomputable section
open ZFSet Forcing Iteration Order Limit.Packing Stages
variable {D W G X : Z} {i j κ : Ord}

namespace Actual
variable (a : Actual D W G)
include a

theorem restrictStage (h : i < j) (hj : j.toZFSet ∈ D) :
    G ∩ (series D j).P ∩ (series D i).P = G ∩ (series D i).P := by
  have sub := (a.run.legal.nested h hj).proj.sub
  ext x
  rw [mem_inter,mem_inter,mem_inter]
  exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,sub z.2⟩,z.2⟩⟩

theorem later (hi : i.toZFSet ∈ D) (hx : X ∈ W) :
    ∃ j > i, j.toZFSet ∈ D ∧ X ∈ pre D G j := by
  have m := a.run.basis.model
  obtain ⟨M,P,R,u,_,eq⟩ := a.given
  obtain ⟨t,ht,e⟩ := (eval_extension _ _ _).mp (eq ▸ hx : X ∈ extension D G)
  have h : (t.rank + 1).toZFSet ∈ D := by
    rw [Ordinal.toZFSet_add_one]
    exact m.adjoin (m.rankOrdinal ht) (m.rankOrdinal ht)
  obtain ⟨A,ha,B,hb,k,r⟩ := u.union.cover _ (m.rank_mem h)
  obtain ⟨b,q,rfl,rfl⟩ := (a.run.process.stage_iff ha hb).mp k
  let j := max i b + 1
  have hj : j.toZFSet ∈ D := by
    have y : (max i b).toZFSet ∈ D := by
      rcases le_total i b with l|l
      · rwa [max_eq_right l]
      rwa [max_eq_left l]
    rw [show j = max i b + 1 from rfl,Ordinal.toZFSet_add_one]
    exact m.adjoin y y
  have s := (a.run.legal.nested (i := b) ((le_max_right i b).trans_lt (lt_succ _)) hj).proj.sub
  have agree : ∀ p ∈ rankIn D (t.rank+1), p ∈ G ∩ (series D j).P ↔ p ∈ G := by
    intro p hp
    rw [mem_inter]
    exact and_iff_left_of_imp (fun g => s (r p hp (u.generic.cond _ g)))
  refine ⟨j,(le_max_left i b).trans_lt (lt_succ _),hj,
    (eval_extension _ _ _).mpr ⟨t,ht,?_⟩⟩
  exact (val_restrict (rankIn_trans m.trans _) agree t (rankIn_iff.mpr ⟨ht,lt_succ _⟩)).trans e

theorem factor (hi : (i+1).toZFSet ∈ D) :
    Frame.TwoStep (pre D G i) (pre D G (i+1)) (row D i) (row D (i+1)) := by
  have r := a.run
  have d := r.layer hi
  have old := fun j h => (r.older hi j h).success
  obtain ⟨C,A,w,p,t,cuts,_⟩ := r.real d old
  have cut : ∀ h ∈ C.cuts, Stages.Cut D (series D) h := fun h hh => ((cuts h).mp hh).2
  have g : Frame.GenericOver A D (G ∩ (series D (i+1)).P) := by
    change Generic D C.poset A.relation _
    rw [p,t]
    exact a.stage hi
  have e := Frame.Levels.of_success cut old
  have low : i < d.frame.endPt := lt_succ _
  have k := w.allowed i low _ g
  rw [← w.earlier _ low,(r.built hi).success.adj i rfl] at k
  have h := Frame.terminal_factor w.pres r.basis.model (w.realized e) (w.tokens e)
    (b := i) rfl g (w.real g) ((w.early e g).fixed _ low _ (w.real g))
    (r.built hi).success.ctx.row k
  rw [w.earlier _ low,a.restrictStage (j := i + 1) (lt_succ _) hi] at h
  exact h

theorem shortSubset (hi : i.toZFSet ∈ D) (hk : κ.toZFSet ∈ D)
    (short : κ < row D i) (pos : 0 < κ) (hx : X ∈ W) (sub : X ⊆ κ.toZFSet) :
    X ∈ pre D G i := by
  obtain ⟨j,lt,hj,h⟩ := a.later hi hx
  have r := a.run
  have d := r.layer hj
  have old := fun k q => (r.older hj k q).success
  obtain ⟨C,A,w,p,t,cuts,_⟩ := r.real d old
  have cut : ∀ h ∈ C.cuts, Stages.Cut D (series D) h := fun h hh => ((cuts h).mp hh).2
  have g : Frame.GenericOver A D (G ∩ (series D j).P) := by
    change Generic D C.poset A.relation _
    rw [p,t]
    exact a.stage hj
  have e := Frame.Levels.of_success cut old
  have early := w.early e g
  have v := (Frame.quotient_distributive w.pres r.basis.model (w.realized e)
    (w.tokens e) lt g (w.real g) hk (fun _ hh => early.rank _ hh _)
    (fun _ hh b => short.trans (early.smaller _ hh _ b))
    (fun u hu => short.trans_eq (early.fixed _ lt u hu).symm)
    ((early.level _ lt).dc _ short)).2
  rw [w.earlier _ lt,a.restrictStage lt hj] at v
  have b := (r.built hi).success.ctx.base
  have m := b.zf (a.stage hi)
  have k := b.ground (a.stage hi) hk
  obtain ⟨f,hf,u,c⟩ := Lists.idle m k
  obtain ⟨y,hy,onto⟩ := Columns.total m k k ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr pos⟩ hf u c
  exact v _ k y hy onto X h sub

theorem capture (hi : i.toZFSet ∈ D) (hx : X ∈ W) (sub : X ⊆ (row D i).toZFSet) :
    X ∈ pre D G (i+1) := by
  have hj : (i+1).toZFSet ∈ D := by
    rw [Ordinal.toZFSet_add_one]
    exact a.run.basis.model.adjoin hi hi
  have b := (a.run.built hi).success
  exact a.shortSubset hj b.ctx.row (a.inc (lt_succ _) hj) (Ordinal.omega0_pos.trans
    (b.level _ (a.stage hi)).infinite) hx sub

#print axioms factor
#print axioms capture
end Actual
end
end UniversalDet.MitchellChoice
