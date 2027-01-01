import Standard.Critical

namespace UniversalDet.Standard.RankMap
noncomputable section
open ZFSet Order
variable {η ζ κ : Ord} {j : Z → Z}

/-- No bijection from a smaller ordinal onto a critical point. Only a limit
source is needed to fit the graph of a counterexample. -/
theorem initial (e : RankMap η ζ j) (lim : IsSuccLimit η) (hk : κ < η)
    (move : MovesPast j κ κ) : κ.card.ord = κ := by
  refine (Cardinal.ord_card_le κ).eq_of_not_lt ?_
  intro h
  obtain ⟨f⟩ := (size_iff (A := κ.toZFSet)).mp (Ordinal.card_toZFSet κ)
  let A := κ.card.ord.toZFSet
  let F := ZFSet.range (fun i : A => pair i.val (f i).val)
  have sub : F ⊆ prod A κ.toZFSet := by
    intro z hz
    obtain ⟨i,rfl⟩ := mem_range.mp hz
    exact pair_mem_prod.mpr ⟨i.property,(f i).property⟩
  have uniq : UniqueValues F := by
    intro x y z a b
    obtain ⟨i,t⟩ := mem_range.mp a
    obtain ⟨l,s⟩ := mem_range.mp b
    obtain ⟨u,rfl⟩ := pair_inj.mp t
    obtain ⟨v,rfl⟩ := pair_inj.mp s
    rw [show i = l from Subtype.ext (u.trans v.symm)]
  have onto : ∀ y ∈ κ.toZFSet, ∃ x ∈ A, pair x y ∈ F := by
    intro y hy
    obtain ⟨i,hi⟩ := f.surjective ⟨y,hy⟩
    exact ⟨_,i.property,mem_range.mpr ⟨i,by rw [hi]⟩⟩
  have ha := ord_mem (h.trans hk)
  have hb := ord_mem hk
  have hf := mem_vonNeumann_of_subset sub (mem_vonNeumann.mpr
    (Iteration.rank_prod_lt lim (mem_vonNeumann.mp ha) (mem_vonNeumann.mp hb)))
  have u := isTransitive_vonNeumann η
  have v := isTransitive_vonNeumann ζ
  have code : Expressible (fun _ (r : Fin 3 → Z) =>
      ∀ y ∈ r 1, ∃ x ∈ r 0, pair x y ∈ r 2) := by firstOrder
  have high : ∀ y ∈ j κ.toZFSet, ∃ x ∈ j A, pair x y ∈ j F :=
    (code.transfer e u v ![A,κ.toZFSet,F] (by
      intro i; fin_cases i; exact ha; exact hb; exact hf)).mp onto
  obtain ⟨x,hx,k⟩ := high _ move.2
  have eq : j A = A := move.1 _ h
  rw [eq] at hx
  obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  let a : A := ⟨_,hx⟩
  have t : pair i.toZFSet (f a).val ∈ F := mem_range.mpr ⟨a,rfl⟩
  have r := e.entry u v hf t
  obtain ⟨b,hb',z⟩ := Ordinal.mem_toZFSet_iff.mp (f a).property
  rw [move.1 i (hi.trans h),← z,move.1 b hb'] at r
  exact hb'.ne (Ordinal.toZFSet_injective (e.unique u v hf uniq r k))

end
end UniversalDet.Standard.RankMap
