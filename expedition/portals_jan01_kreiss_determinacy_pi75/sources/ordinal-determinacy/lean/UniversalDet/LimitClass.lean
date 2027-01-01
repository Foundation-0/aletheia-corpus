import UniversalDet.LimitExport

/-!
# The union of all set stages

The carrier and order are actual subsets of D in the outside
universe. A condition whose rank is below i belongs to the i-stage
by the ordinal indices of the literal pairs in its code. This bound
also covers all conditions in any member of D.
-/
namespace UniversalDet.Limit.Family
noncomputable section
open ZFSet Forcing Search.Code Iteration

def carrier (D : Z) (S : Stages.Series) :=
  D.sep fun p => ∃ i : Ord, i.toZFSet ∈ D ∧ p ∈ (S i).P

def relation (D : Z) (S : Stages.Series) :=
  D.sep fun z => ∃ i : Ord, i.toZFSet ∈ D ∧ z ∈ (S i).R

namespace System
variable {D p q : Z} {S : Stages.Series} {r : Recurrence.Rule} {i j : Ord}
    (w : System r D S)
include w

theorem condition : p ∈ carrier D S ↔ ∃ i : Ord, i.toZFSet ∈ D ∧ p ∈ (S i).P :=
  ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨by
    obtain ⟨_,hi,h⟩ := h
    exact w.model.trans _ (w.fields hi).1 h,h⟩⟩

theorem le : relates (relation D S) p q ↔
    ∃ i : Ord, i.toZFSet ∈ D ∧ relates (S i).R p q :=
  ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨by
    obtain ⟨_,hi,h⟩ := h
    exact w.model.trans _ (w.fields hi).2.1 h,h⟩⟩

theorem sub (hi : i.toZFSet ∈ D) : (S i).P ⊆ carrier D S :=
  fun _ hp => w.condition.mpr ⟨i,hi,hp⟩

theorem incl (hi : i.toZFSet ∈ D) (h : relates (S i).R p q) : relates (relation D S) p q :=
  w.le.mpr ⟨i,hi,h⟩

theorem domain : relation D S ⊆ prod (carrier D S) (carrier D S) := by
  intro z hz
  obtain ⟨i,hi,h⟩ := (mem_sep.mp hz).2
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp ((w.basic i hi).base.domain h)
  exact pair_mem_prod.mpr ⟨w.sub hi hx,w.sub hi hy⟩

theorem laws : Laws (carrier D S) (relation D S) := by
  refine ⟨w.domain,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,h⟩ := w.condition.mp hp
    exact w.incl hi ((w.basic i hi).base.refl p h)
  · intro p q t a b
    obtain ⟨i,hi,h⟩ := w.le.mp a
    obtain ⟨j,hj,k⟩ := w.le.mp b
    have oi := (w.basic i hi).base
    have oj := (w.basic j hj).base
    rcases lt_trichotomy i j with lt|eq|lt
    · obtain ⟨hp,hq⟩ := pair_mem_prod.mp (oi.domain h)
      exact w.incl hj (oj.trans _ _ _ ((w.nested _ _ lt hj).proj.incl _ hp _ hq h) k)
    · subst j; exact w.incl hi (oi.trans _ _ _ h k)
    · obtain ⟨hq,ht⟩ := pair_mem_prod.mp (oj.domain k)
      exact w.incl hi (oi.trans _ _ _ h ((w.nested _ _ lt hi).proj.incl _ hq _ ht k))

theorem reflects (hi : i.toZFSet ∈ D) (hp : p ∈ (S i).P) (hq : q ∈ (S i).P)
    (h : relates (relation D S) p q) : relates (S i).R p q := by
  obtain ⟨j,hj,k⟩ := w.le.mp h
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (w.nested _ _ lt hj).reflects _ hp _ hq k
  · exact eq.symm ▸ k
  · obtain ⟨a,b⟩ := pair_mem_prod.mp ((w.basic j hj).base.domain k)
    exact (w.nested _ _ lt hi).proj.incl _ a _ b k

theorem below (hi : i.toZFSet ∈ D) (hp : p ∈ carrier D S) (lt : p.rank < i) :
    p ∈ (S i).P := by
  obtain ⟨j,hj,k⟩ := w.condition.mp hp
  rcases lt_trichotomy i j with h|eq|h
  · have t : Stages.Tidy i.toZFSet p := by
      intro z hz
      obtain ⟨a,ha,x,rfl⟩ := (w.basic _ hj).tidy _ k _ hz
      obtain ⟨b,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      have hb := (Ordinal.rank_toZFSet _).symm.trans_lt (first_lower hz)
      exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (hb.trans lt),x,rfl⟩
    exact t.fixed ▸ (w.nested _ _ h hj).take _ k
  · exact eq.symm ▸ k
  · exact (w.nested _ _ h hi).proj.sub k

theorem later (hi : i.toZFSet ∈ D) (hp : p ∈ carrier D S) :
    ∃ j > i, j.toZFSet ∈ D ∧ p ∈ (S j).P := by
  obtain ⟨k,hk,h⟩ := w.condition.mp hp
  by_cases t : i < k
  · exact ⟨k,t,hk,h⟩
  · have hn : (i+1).toZFSet ∈ D := by rw [Ordinal.toZFSet_add_one]; exact w.model.adjoin hi hi
    exact ⟨_,Order.lt_succ i,hn,(w.nested _ _ ((le_of_not_gt t).trans_lt (Order.lt_succ i)) hn).proj.sub h⟩

theorem projection (hi : i.toZFSet ∈ D) :
    Projection (carrier D S) (relation D S) (S i).P (S i).R := by
  refine ⟨w.sub hi,fun _ _ _ _ => w.incl hi,?_⟩
  intro p hp
  obtain ⟨j,lt,hj,k⟩ := w.later hi hp
  have n := (w.nested _ _ lt hj).proj
  obtain ⟨a,ha,pa,low,lift⟩ := n.proj _ k
  refine ⟨a,ha,w.incl hj pa,fun _ hx h => low _ hx (w.reflects hj k (n.sub hx) h),?_⟩
  intro b hb ba
  obtain ⟨x,hx,xp,xb⟩ := lift b hb ba
  exact ⟨x,w.sub hj hx,w.incl hj xp,w.incl hj xb⟩

theorem union : UnionOrder (presentation w.code) D (carrier D S) (relation D S) := by
  refine ⟨w.model,sep_subset,fun _ hp _ hq => (w.le_iff hp hq).trans w.le.symm,?_,?_⟩
  · intro B hb
    have h := w.model.rankOrdinal hb
    obtain ⟨p,x,_⟩ := w.fields h
    exact ⟨_,p,_,x,(w.stage_iff p x).mpr ⟨_,h,rfl,rfl⟩,fun _ hu hp =>
      w.below h hp (rank_lt_of_mem hu)⟩
  · intro A ha B hb stage
    obtain ⟨i,hi,rfl,rfl⟩ := (w.stage_iff ha hb).mp stage
    exact ⟨(w.basic i hi).base,w.projection hi⟩

theorem closed : LiteralClosed D (carrier D S) (relation D S) := by
  intro f hf h
  have hi := w.model.rankOrdinal hf
  have k (n : ℕ) : (f n).val ∈ (S (playZ f).rank).P := by
    have hp : pair (natZ n) (f n).val ∈ playZ f := (seqZ_apply _ _ _).mpr rfl
    apply w.below hi (f n).property
    exact mem_vonNeumann.mp (snd_in (isTransitive_vonNeumann _) (mem_vonNeumann.mpr
      (rank_lt_of_mem hp)))
  let g : Play (Letter (S (playZ f).rank).P) := fun n => ⟨_,k n⟩
  obtain ⟨x,hx,u⟩ := (w.basic _ hi).closed g hf (fun i => w.reflects hi (k _) (k _) (h i))
  exact ⟨x,w.sub hi hx,fun n => w.incl hi (u n)⟩

end System
end
end UniversalDet.Limit.Family
