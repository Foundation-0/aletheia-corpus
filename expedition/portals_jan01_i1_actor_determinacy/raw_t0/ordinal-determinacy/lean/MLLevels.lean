import MLSeries

/-! No regular uncountable cardinal of the restoration is skipped.
    Weakly inaccessible cardinals occur precisely at their own index. -/
namespace UniversalDet.MitchellChoice
noncomputable section
open ZFSet Forcing Iteration Order Limit.Packing Stages
variable {W D G M : Z} {κ τ σ γ i j : Ord}

theorem nextBound (m : ModelsZF W) (s : M ⊆ W) (c : CardinalIn W κ)
    (lt : τ < κ) (n : Next M τ γ) : γ ≤ κ := by
  by_contra! h
  obtain ⟨f,hf,u,k⟩ := n.small _ h
  exact Lists.contra ⟨f,s hf,u,k⟩ m c lt

theorem limitBound (m : ModelsZF W) (s : M ⊆ W) (c : CardinalIn W κ)
    (lt : σ < κ) (n : Rows.AtLimit M σ γ) : γ ≤ κ := by
  rcases n with ⟨_,rfl⟩|⟨_,n⟩
  · exact lt.le
  exact nextBound m s c lt n

def LimitOfCardinals (W : Z) (κ : Ord) :=
  ∀ i < κ, ∃ j < κ, i < j ∧ CardinalIn W j

namespace Actual
variable (a : Actual D W G)
include a

theorem succBound (hi : (i+1).toZFSet ∈ D) (c : CardinalIn W κ)
    (lt : row D i < κ) : row D (i+1) ≤ κ := by
  by_contra! h
  exact c.2 _ lt (a.covers hi (a.ords _ c.1) lt h)

theorem hit (c : CardinalIn W κ) (reg : RegularBound W κ)
    (big : Ordinal.omega0 < κ) : ∃ i ≤ κ, row D i = κ := by
  have hk := a.ords _ c.1
  obtain ⟨i,⟨hi,l⟩,least⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : Ord → Ord → Prop)).has_min
      {b | b ≤ κ ∧ κ ≤ row D b} ⟨κ,le_rfl,a.above hk⟩
  have e : i.toZFSet ∈ D := by
    rcases hi.eq_or_lt with rfl|lt
    · exact hk
    exact a.run.basis.model.trans _ hk (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have low : ∀ j < i, row D j < κ := by
    intro j hj
    by_contra! bad
    exact least j ⟨(hj.trans_le hi).le,bad⟩ hj
  refine ⟨i,hi,le_antisymm ?_ l⟩
  rcases branch i with rfl|⟨b,rfl⟩|lim
  · exact nextBound a.zfc.1 a.sub c big a.first
  · exact a.succBound e c (low _ (lt_succ b))
  obtain ⟨σ,ub,t⟩ := a.limit e lim
  have le : σ ≤ κ := ub.2 (by rintro _ ⟨k,h,rfl⟩; exact (low k h).le)
  rcases le.eq_or_lt with rfl|lt
  · have r : RegularBound (pre D G i) σ :=
      fun _ h _ hf => reg _ h _ (a.preSub e hf)
    exact (t.resolve_right (fun y => y.1 r)).2.le
  exact limitBound a.zfc.1 (a.preSub e) c lt t

/-- The earlier levels really form a short function inside W. -/
theorem bounded (c : CardinalIn W κ) (reg : RegularBound W κ) (hi : i < κ)
    (below : ∀ j < i, row D j < κ) :
    ∃ β < κ, ∀ j < i, row D j ≤ β := by
  have m := a.run.basis.model
  have hk := a.ords _ c.1
  have e := m.trans _ hk (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi)
  have d := a.run.layer e
  let H := graphOn i.toZFSet (Recurrence.process rule D ∅)
  let T : Binary (Fin 1) := fun L v x y => Over L (v 0) x fun _ _ k _ _ => y = k
  have code : Definable T := by
    intro α f x y
    unfold T Over
    iterate 5 apply Expressible.bound
    apply Expressible.conj
    · apply Stages.at_code
    firstOrder
  let F := filterPairs (prod i.toZFSet κ.toZFSet) (T D ![H])
  have hf : F ∈ D := TA.internal_pairs m (m.product e hk) (@code) (v := ![H])
    (by intro b; fin_cases b; exact d.tab.mem)
  have atj (j : Ord) (hj : j < i) (y : Z) : pair j.toZFSet y ∈ F ↔ y = (row D j).toZFSet := by
    have eq := over_iff d.toBackground d.tab hj (fun _ _ k _ _ => y = k)
    constructor
    · exact fun h => eq.mp (pair_filterPairs.mp h).2
    rintro rfl
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hj,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (below _ hj)⟩,eq.mpr rfl⟩
  have fn : IsFunc i.toZFSet κ.toZFSet F := by
    refine ⟨sep_subset,?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨_,(atj j hj _).mpr rfl,fun y hy => (atj j hj y).mp hy⟩
  obtain ⟨β,hb,k⟩ := reg i hi F (a.sub hf) fn
  refine ⟨β,hb,?_⟩
  intro j hj
  have u := k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj) _ ((atj j hj _).mpr rfl)
  by_contra! bad
  exact mem_irrefl _ (u (Ordinal.toZFSet_mem_toZFSet_iff.mpr bad))

theorem exactIndex (c : CardinalIn W κ) (reg : RegularBound W κ)
    (big : Ordinal.omega0 < κ) (lim : LimitOfCardinals W κ) : row D κ = κ := by
  obtain ⟨i,hi,eq⟩ := a.hit c reg big
  rcases hi.eq_or_lt with rfl|lt
  · exact eq
  exfalso
  have e := a.run.basis.model.trans _ (a.ords _ c.1) (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have low : ∀ j < i, row D j < κ := fun _ h => (a.inc h e).trans_eq eq
  rcases branch i with rfl|⟨b,rfl⟩|l
  · obtain ⟨_,u,v,w⟩ := lim _ big
    exact u.not_ge (eq ▸ (nextBound a.zfc.1 a.sub w v a.first))
  · obtain ⟨_,u,v,w⟩ := lim _ (low _ (lt_succ b))
    exact u.not_ge (eq ▸ (a.succBound e w v))
  obtain ⟨β,hb,k⟩ := a.bounded c reg lt low
  obtain ⟨σ,ub,t⟩ := a.limit e l
  have le : σ ≤ β := ub.2 (by rintro _ ⟨j,h,rfl⟩; exact k j h)
  obtain ⟨_,u,v,w⟩ := lim _ (le.trans_lt hb)
  exact u.not_ge (eq ▸ (limitBound a.zfc.1 (a.preSub e) w v t))

#print axioms hit
#print axioms exactIndex
end Actual
end
end UniversalDet.MitchellChoice
