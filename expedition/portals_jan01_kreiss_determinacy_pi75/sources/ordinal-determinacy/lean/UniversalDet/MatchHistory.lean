import UniversalDet.Alternation

namespace UniversalDet
noncomputable section
open ZFSet
namespace Match
variable {X W I f g p : Z}

theorem agree (hf : IsFunc I X f) (hg : IsFunc I X g)
    (hp : UniqueValues p) (a : f ⊆ p) (b : g ⊆ p) : f = g := by
  have sub {r s : Z} (hr : IsFunc I X r) (hs : IsFunc I X s)
      (rsub : r ⊆ p) (ssub : s ⊆ p) : r ⊆ s := by
    intro z hz
    obtain ⟨i,hi,x,_,rfl⟩ := mem_prod.mp (hr.1 hz)
    obtain ⟨y,hy,_⟩ := hs.2 _ hi
    rw [hp (rsub hz) (ssub hy)]
    exact hy
  ext z
  exact ⟨@sub _ _ hf hg a b z, @sub _ _ hg hf b a z⟩

theorem history (x : Play (Letter X)) (n : ℕ) :
    IsFunc (natZ n) X (posZ (prefixAt x n)) := by
  simpa only [prefixAt, List.length_ofFn] using posZ_isFunc (prefixAt x n)

theorem history_mem (x : Play (Letter X)) (n : ℕ) (z : Z) :
    z ∈ posZ (prefixAt x n) ↔ ∃ i < n, z = pair (natZ i) (x i).val := by
  simp only [posZ_mem_iff, prefixAt, List.length_ofFn, List.getElem_ofFn, exists_prop]

/-- A witness to a finite play following the given two strategies. -/
def Certificate (W X s t zero n p c : Z) : Prop :=
  alt zero n c ∧ IsFunc n X p ∧ ∀ i ∈ n,
    ∃ r ∈ W, IsFunc i X r ∧ (∀ z ∈ r, z ∈ p) ∧ ∃ y ∈ X,
      pair i y ∈ p ∧ (i ∈ c → pair r y ∈ s) ∧ (¬ i ∈ c → pair r y ∈ t)

variable {s t : Strategy (Letter X)}

theorem cert_exists (m : ModelsZF W) (hx : X ∈ W) (s t : Strategy (Letter X))
    (n : ℕ) : Certificate W X (strategyZ s) (strategyZ t) (natZ 0) (natZ n)
      (posZ (prefixAt (against s t) n)) (ticks n) := by
  refine ⟨ticks_alt n,history _ _,?_⟩
  intro i hi
  obtain ⟨k,hk,rfl⟩ := natZ_cases hi
  let x := against s t
  refine ⟨_,posZ_internal m hx (prefixAt x k),history x k,?_,(x k).val,
    (x k).property,(history_mem x n _).mpr ⟨k,hk,rfl⟩,?_,?_⟩
  · intro z hz
    obtain ⟨l,hl,e⟩ := (history_mem x k z).mp hz
    exact (history_mem x n _).mpr ⟨l,hl.trans hk,e⟩
  · intro h
    have ht : turn k = .first := ite_eq_left ((ticks_iff k n).mp h).2
    exact (strategyZ_at s _ _).mpr (congrArg Subtype.val (against_first s t k ht).symm)
  · intro h
    have ht : turn k = .second := ite_eq_right fun e => h ((ticks_iff k n).mpr ⟨hk,e⟩)
    exact (strategyZ_at t _ _).mpr (congrArg Subtype.val (against_second s t k ht).symm)

theorem cert_entry {n : ℕ} {c : Z}
    (h : Certificate W X (strategyZ s) (strategyZ t) (natZ 0) (natZ n) p c)
    (i : ℕ) (hi : i < n) : pair (natZ i) (against s t i).val ∈ p := by
  have unique := (isFunc_iff.mp h.2.1).2.1
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨r,_,hr,sub,y,_,hy,fst,snd⟩ := h.2.2 _ (natZ_lt.mpr hi)
    have eq : r = posZ (prefixAt (against s t) i) := by
      apply agree hr (history _ _) unique (fun _ hz => sub _ hz)
      intro z hz
      obtain ⟨k,hk,rfl⟩ := (history_mem _ i z).mp hz
      exact ih k hk (hk.trans hi)
    subst r
    by_cases turnI : i % 2 = 0
    · have a := (strategyZ_at s _ _).mp (fst ((alt_iff h.1 i hi).mpr turnI))
      have b := against_first s t i (ite_eq_left turnI)
      rw [b,a]
      exact hy
    · have a := (strategyZ_at t _ _).mp (snd (fun e => turnI ((alt_iff h.1 i hi).mp e)))
      have b := against_second s t i (ite_eq_right turnI)
      rw [b,a]
      exact hy
end Match
end
end UniversalDet
