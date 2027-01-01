import Foundations.ReflectionClub

/-! Close a rank under one definable family of existential requests.
This is a statement about a fixed formula, with finite tuples of
arbitrary elements of that rank as arguments. -/
namespace UniversalDet.Foundations.Levy
noncomputable section
open ZFSet Order Limit.Hierarchy Block
variable {M : Z} {α β δ : Ord} {ι : Type} {P : Predicate (Fin 0) ι}

def requests (P : Predicate (Fin 0) ι) : Recurrence.Rule := fun M _ _ i j =>
  ∃ B ∈ M, Value M j B ∧ ∀ k ∈ i, ∀ A ∈ M, Value M k A → Collects P M Fin.elim0 A B

theorem requests_code [Fintype ι] (c : Described P) : Recurrence.Code (requests P) := by
  intro ν x f i j
  unfold requests
  apply Expressible.bound
  apply Expressible.conj (code_value _ _)
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (code_value _ _)
  refine Block.change (collects_code c Fin.elim0 none (some (some none))) ?_
  intro W v
  rw [show v ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Z) from funext fun k => k.elim0]
  rfl

theorem requests_down : Closing.Down (requests P) M ∅ ∅ := by
  rintro a b c le ⟨B,hb,l,h⟩
  refine ⟨_,hb,l,fun k hk => h k ?_⟩
  obtain ⟨i,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hk
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt.trans_le le)

theorem inclusion (le : α ≤ β) : rankIn M α ⊆ rankIn M β := by
  intro x h
  obtain ⟨k,t⟩ := rankIn_iff.mp h
  exact rankIn_iff.mpr ⟨k,t.trans_le le⟩

theorem requests_total [Fintype ι] (m : ModelsZF M) (c : Described P) :
    Closing.Total (requests P) M ∅ ∅ := by
  intro i hi
  obtain ⟨B,hb,h⟩ := collection m (m.rank_mem hi) c
    (show InModel M (Fin.elim0 : Fin 0 → Z) from fun i => i.elim0)
  obtain ⟨j,lt,u,hj⟩ := larger m hi (m.rankOrdinal hb)
  obtain ⟨r,v⟩ := built m hj
  refine ⟨j,lt,hj,_,r,v,?_⟩
  intro k hk A ha t z hz g
  obtain ⟨a,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hk
  obtain rfl := value_eq m.trans ha t
  obtain ⟨y,hy,e⟩ := h z (fun i => inclusion l.le (hz i)) g
  exact ⟨y,rankIn_iff.mpr ⟨m.trans _ hb hy,(rank_lt_of_mem hy).trans u⟩,e⟩

theorem bounded_tuple [Fintype ι] (lim : IsSuccLimit δ)
    {v : ι → Z} (hv : InModel (rankIn M δ) v) :
    ∃ β < δ, InModel (rankIn M β) v := by
  classical
  suffices ∀ s : Finset ι, ∃ β < δ, ∀ i ∈ s, v i ∈ rankIn M β by
    obtain ⟨β,lt,k⟩ := this Finset.univ
    exact ⟨β,lt,fun i => k i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,lim.bot_lt,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨β,l,u⟩ := ih
    obtain ⟨h,k⟩ := rankIn_iff.mp (hv i)
    refine ⟨_,max_lt l (lim.succ_lt k),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|t
    · exact inclusion (le_max_right _ _) (rankIn_iff.mpr ⟨h,lt_succ _⟩)
    exact inclusion (le_max_left _ _) (u j t)

theorem often_collects [Fintype ι] (m : ModelsZF M) (c : Described P) :
    Often M (fun δ => Collects P M Fin.elim0 (rankIn M δ) (rankIn M δ)) := by
  refine ⟨requests P,requests_code c,requests_total m c,requests_down,?_⟩
  intro δ hd lim w z hz g
  obtain ⟨a,l,h⟩ := bounded_tuple lim hz
  obtain ⟨b,t,B,hb,v,r⟩ := w _ (lim.succ_lt l)
  obtain rfl := value_eq m.trans hb v
  obtain ⟨k,q⟩ := built m (m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr l))
  obtain ⟨y,hy,e⟩ := r _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ a)) _ k q z h g
  exact ⟨y,inclusion t.le hy,e⟩

end
end UniversalDet.Foundations.Levy
