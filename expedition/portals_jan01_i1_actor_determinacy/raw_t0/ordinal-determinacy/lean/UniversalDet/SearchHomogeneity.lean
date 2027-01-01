import UniversalDet.SearchPerm

/-! Weak homogeneity in each transitive ground containing δ, with
a ground automorphism for each pair of conditions. -/
namespace UniversalDet.Search.Code.Collapse
noncomputable section
open ZFSet
local notation "P₂" => ZFSet.pair
variable {M p q : Z} {δ : Ord}

theorem finite_bound (hp : finite p) :
    ∃ k : ℕ, ∀ t ∈ p, (parse t).1 < k := by
  obtain ⟨l,hl⟩ := hp
  simp only [hl]
  clear hl
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨max ((parse x).1+1) k,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|e
    · exact Nat.lt_of_succ_le (le_max_left _ _)
    · exact lt_of_lt_of_le (h _ e) (le_max_right _ _)

theorem finite_union (hp : finite p) (hq : finite q) : finite (p ∪ q) := by
  obtain ⟨l,hl⟩ := hp
  obtain ⟨r,hr⟩ := hq
  exact ⟨l ++ r,by simp [hl,hr]⟩

theorem compatible (hp : LevyCondition δ p) (hq : LevyCondition δ q) :
    ∃ k, LevyCondition δ (act k p ∪ q) := by
  obtain ⟨k,bound⟩ := finite_bound (finite_union hp.1 hq.1)
  have apart {a x y : Z} (hx : P₂ a x ∈ act k p) (hy : P₂ a y ∈ q) : False := by
    obtain ⟨i,b,_,z,_,h1,e⟩ := shifted hp k hx
    obtain ⟨j,c,_,w,_,d⟩ := as_cell hq hy
    have lt := bound _ (mem_union.mpr (Or.inl h1))
    have lt' := bound _ (mem_union.mpr (Or.inr hy))
    rw [d,parse_cell] at lt'
    rw [parse_cell] at lt
    have eq := natZ_inj.mp (pair_inj.mp
      ((pair_inj.mp e).1.symm.trans (pair_inj.mp d).1)).1
    change i < k at lt
    change j < k at lt'
    rw [flipRow,ite_eq_left lt] at eq
    omega
  have h := act_valid hp k
  refine ⟨k,finite_union h.1 hq.1,?_,fun t ht =>
    (mem_union.mp ht).elim (h.2.2 t) (hq.2.2 t)⟩
  intro a x y hx hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact h.2.1 hx hy
  · exact (apart hx hy).elim
  · exact (apart hy hx).elim
  · exact hq.2.1 hx hy

theorem homogeneous (m : ModelsZF M) (hd : δ.toZFSet ∈ M) :
    Iteration.RelativeHomogeneous M (levy δ) (reverse (levy δ)) {∅} := by
  intro p hp q hq _
  obtain ⟨k,h⟩ := compatible (levy_mem.mp hp) (levy_mem.mp hq)
  have moved := levy_mem.mpr (act_valid (levy_mem.mp hp) k)
  have both := levy_mem.mpr h
  exact ⟨_,graph_in m hd k,permutes _ k,_,moved,pair_graphOn.mpr ⟨hp,rfl⟩,_,both,
    reverse_mem.mpr ⟨both,hq,fun _ z => mem_union.mpr (Or.inr z)⟩,
    reverse_mem.mpr ⟨both,moved,fun _ z => mem_union.mpr (Or.inl z)⟩⟩

theorem levy_order (m : ModelsZF M) (hd : δ.toZFSet ∈ M) :
    Forcing.Base M (levy δ) (reverse (levy δ)) :=
  ⟨m,reverse_order m (levy_in m hd)⟩

theorem top (δ : Ord) : (∅ : Z) ∈ levy δ ∧
    ∀ p ∈ levy δ, relates (reverse (levy δ)) p ∅ :=
  ⟨levy_mem.mpr (empty_valid _),fun _ h => reverse_mem.mpr
    ⟨h,levy_mem.mpr (empty_valid _),fun _ k => (notMem_empty _ k).elim⟩⟩

end
end UniversalDet.Search.Code.Collapse
