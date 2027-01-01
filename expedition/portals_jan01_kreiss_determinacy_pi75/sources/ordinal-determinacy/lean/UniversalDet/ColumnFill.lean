import UniversalDet.Column
import UniversalDet.Approximation

/-! Explicit totalization and restriction of a partial enumeration.
No choice is needed and the set being enumerated may be a proper
subset of the range. -/
namespace UniversalDet.Columns
open ZFSet Iteration
noncomputable section
variable {M I A f x y b p : Z} {γ δ : Ord}

def filled (I A f b : Z) := (prod I A).sep fun t =>
  ∃ i ∈ I, ∃ x ∈ A, t = pair i x ∧
    (pair i x ∈ f ∨ (x = b ∧ ¬ ∃ y ∈ A, pair i y ∈ f))

theorem filled_mem : pair x y ∈ filled I A f b ↔ x ∈ I ∧ y ∈ A ∧
    (pair x y ∈ f ∨ (y = b ∧ ¬ ∃ z ∈ A, pair x z ∈ f)) := by
  constructor
  · intro h
    obtain ⟨i,hi,z,hz,e,a⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨hi,hz,a⟩
  · exact fun h => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h.1,h.2.1⟩,_,h.1,_,h.2.1,rfl,h.2.2⟩

theorem filled_unique (u : UniqueValues f) : UniqueValues (filled I A f b) := by
  intro i x y hx hy
  obtain ⟨_,a,r|⟨rfl,r⟩⟩ := filled_mem.mp hx
  · obtain ⟨_,_,s|⟨_,s⟩⟩ := filled_mem.mp hy
    · exact u r s
    · exact (s ⟨x,a,r⟩).elim
  · obtain ⟨_,d,s|⟨eq,_⟩⟩ := filled_mem.mp hy
    · exact (r ⟨y,d,s⟩).elim
    · exact eq.symm

theorem total (m : ModelsZF M) (hi : I ∈ M) (ha : A ∈ M) (ne : A.Nonempty)
    (hf : f ∈ M) (u : UniqueValues f) (c : Iteration.Covers I A f) :
    ∃ t ∈ M, Approx.Surjects I A t := by
  obtain ⟨b,hb⟩ := ne
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ i ∈ v (some 0), ∃ x ∈ v (some 1), v none = pair i x ∧
        (pair i x ∈ v (some 2) ∨
        (x = v (some 3) ∧ ¬ ∃ y ∈ v (some 1), pair i y ∈ v (some 2)))) := by
    firstOrder
  have h : filled I A f b ∈ M := e.sep m (m.product hi ha) ![I,A,f,b] (by
    intro j; fin_cases j; exact hi; exact ha; exact hf; exact m.trans _ ha hb)
  refine ⟨_,h,⟨sep_subset,?_⟩,?_⟩
  · intro i hI
    have has : ∃ x, pair i x ∈ filled I A f b := by
      by_cases d : ∃ x ∈ A, pair i x ∈ f
      · obtain ⟨x,hx,k⟩ := d
        exact ⟨x,filled_mem.mpr ⟨hI,hx,.inl k⟩⟩
      · exact ⟨b,filled_mem.mpr ⟨hI,hb,.inr ⟨rfl,d⟩⟩⟩
    obtain ⟨x,hx⟩ := has
    exact ⟨x,hx,fun _ hy => filled_unique u hy hx⟩
  · intro x hx
    obtain ⟨i,hI,e⟩ := c x hx
    exact ⟨i,hI,filled_mem.mpr ⟨hI,hx,.inl e⟩⟩

theorem projection_uv (u : UniqueValues f) : UniqueValues (Approx.projection M I A f) := by
  intro i x y hx hy
  obtain ⟨_,_,_,r,z,_,rfl⟩ := pair_filterPairs.mp hx
  obtain ⟨_,_,_,s,w,_,rfl⟩ := pair_filterPairs.mp hy
  exact (pair_inj.mp (u r s)).1

theorem fresh (m : ModelsZF M) (card : CardinalIn M γ) (pos : 0 < γ)
    (hp : Good M γ δ p) {b : Z} (hb : b ∈ δ.toZFSet) (hd : δ.toZFSet ∈ M) :
    ∃ i ∈ γ.toZFSet, pair i b ∉ args p := by
  by_contra! nh
  obtain ⟨α,lt,F,hF,u,c⟩ := hp.2.2.1
  have hi := m.trans _ card.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have ne : γ.toZFSet.Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr pos⟩
  apply card.2 α lt
  apply total m hi card.1 ne (Approx.projection_internal m hi card.1 hF) (projection_uv u)
  intro i h
  obtain ⟨j,hj,r⟩ := c _ (nh i h)
  have k := m.trans _ hd hb
  exact ⟨j,hj,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hj,h⟩,
    _,m.ordered (m.trans _ card.1 h) k,r,b,k,rfl⟩⟩

end
end UniversalDet.Columns
