import UniversalDet.ResponseBound

/-!
# A uniform bound on all finite responses below a given ordinal

With total length fixed, induct on the number of remaining moves.
At the successor step the possible next letters are indexed by α.
Regularity first bounds that short family and then the ω-many arities.
-/
namespace UniversalDet.Response
noncomputable section
open ZFSet Companion
variable {W I g : Z} {κ α : Ord} {σ : Strategy (Letter κ.toZFSet)}

theorem append_sub (l : List (Letter I)) (a : Letter I) (p : posZ l ⊆ g)
    (z : pair (natZ l.length) a.val ∈ g) : posZ (l ++ [a]) ⊆ g := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := (posZ_mem_iff _ _).mp hy
  by_cases h : i < l.length
  · rw [List.getElem_append_left h]
    exact p (posZ_at _ _ h)
  have eq : i = l.length := by simp at hi; omega
  subst i
  simpa using z

theorem extensions (m : ModelsZF W) (b : Omega.Big W κ) (ha : α < κ)
    (hs : strategyZ σ ∈ W) (n r : ℕ) (l : List (Letter α.toZFSet)) (len : l.length + r = n) :
    ∃ β < κ, ∀ g ∈ W, IsFunc (natZ n) α.toZFSet g → posZ l ⊆ g →
      ∀ x ∈ κ.toZFSet, pair g x ∈ strategyZ σ → x ∈ β.toZFSet := by
  have sub := Limit.Packing.sub ha.le
  have a := b.low m ha
  induction r generalizing l with
  | zero =>
    have k := (σ (l.map (incl sub))).property
    obtain ⟨i,hi,t⟩ := Ordinal.mem_toZFSet_iff.mp k
    refine ⟨_,(b.limit m).succ_lt hi,?_⟩
    intro g _ fn p x _ e
    have f := posZ_isFunc l
    rw [Nat.add_zero] at len
    rw [len] at f
    rw [← from_subset f fn p,← same_pos sub l] at e
    rw [← (strategyZ_at _ _ _).mp e,← t]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ _)
  | succ r ih =>
    let R := nextBounds W α.toZFSet κ.toZFSet (strategyZ σ) (natZ n)
      (posZ l) (natZ l.length)
    have hr : R ∈ W := next_mem m a b.card.1 hs (natZ_mem m _)
      (posZ_internal m a l) (natZ_mem m _)
    have tot : ∀ x ∈ α.toZFSet, ∃ y ∈ κ.toZFSet, pair x y ∈ R := by
      intro x hx
      obtain ⟨δ,hδ,f⟩ := ih (l ++ [⟨x,hx⟩]) (by simp; omega)
      have d := Ordinal.toZFSet_mem_toZFSet_iff.mpr hδ
      refine ⟨_,d,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,d⟩,?_⟩⟩
      intro g hg fn p z
      exact f g hg fn (append_sub l ⟨x,hx⟩ (fun _ t => p _ t) z)
    obtain ⟨β,hβ,all⟩ := uniform m b ha hr tot
    refine ⟨β,hβ,?_⟩
    intro g hg fn p x hx e
    obtain ⟨v,hv,_⟩ := fn.2 _ (natZ_lt.mpr (show l.length < n by omega))
    obtain ⟨y,_,s,h⟩ := all v (pair_mem_prod.mp (fn.1 hv)).2
    exact s ((pair_filterPairs.mp h).2 _ hg fn (fun _ t => p t) hv x hx e)

theorem all_arities (m : ModelsZF W) (b : Omega.Big W κ) (ha : α < κ)
    (hs : strategyZ σ ∈ W) :
    ∃ β < κ, ∀ n ∈ omegaZ, Arity W α.toZFSet κ.toZFSet (strategyZ σ) n β.toZFSet := by
  let R := arities W α.toZFSet κ.toZFSet (strategyZ σ)
  have hr : R ∈ W := arities_mem m (b.low m ha) b.card.1 hs
  have tot : ∀ x ∈ omegaZ, ∃ y ∈ κ.toZFSet, pair x y ∈ R := by
    intro x hx
    obtain ⟨n,rfl⟩ := omegaZ_cases hx
    obtain ⟨δ,hδ,h⟩ := extensions m b ha hs n n [] (by simp)
    have d := Ordinal.toZFSet_mem_toZFSet_iff.mpr hδ
    refine ⟨_,d,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,d⟩,?_⟩⟩
    intro g hg f
    apply h _ hg f
    intro y hy
    obtain ⟨i,hi,_⟩ := (posZ_mem_iff _ _).mp hy
    exact (Nat.not_lt_zero _ hi).elim
  obtain ⟨β,hβ,t⟩ := uniform m b b.uncountable hr tot
  refine ⟨β,hβ,?_⟩
  intro n hn g hg fn x hx e
  obtain ⟨_,_,s,h⟩ := t _ hn
  exact s ((pair_filterPairs.mp h).2 _ hg fn _ hx e)

end
end UniversalDet.Response
