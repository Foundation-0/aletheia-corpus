import Erdos1183.Universal

/-!
Wording checks for the 1978 formulation, p. 39. We allow either
exact size or a lower bound on size, and either all colourings or
a partition into two nonempty classes. For each choice the order is
linear. There is no assertion that the four finite sequences coincide.
This is separate from the modern target checked in StatementReview.
-/
namespace OriginalReview
open Erdos1183 Finset Filter Asymptotics

private def pref (n k : ℕ) : Finset (Fin n) := univ.filter (fun x => x.val < k)

@[simp] private theorem mem_pref {n k} {x : Fin n} : x ∈ pref n k ↔ x.val < k := by
  simp [pref]

private theorem pref_mono (n : ℕ) : Monotone (pref n) :=
  fun _ _ h _ hx => mem_pref.mpr ((mem_pref.mp hx).trans_le h)

private theorem pref_lt {n i j} (h : i < j) (hj : j ≤ n) : pref n i < pref n j := by
  refine lt_of_le_not_ge (pref_mono n h.le) ?_
  intro h'
  let x : Fin n := ⟨i, h.trans_le hj⟩
  exact (Nat.lt_irrefl i) (mem_pref.mp (h' (mem_pref.mpr (show x.val < j from h))))

private theorem chain_size (n : ℕ) : ((range (n+1)).image (pref n)).card = n + 1 := by
  rw [card_image_iff.mpr, card_range]
  intro i hi j hj heq
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((pref_lt h (Nat.le_of_lt_succ (mem_range.mp hj))).ne heq)
  · exact h
  · exact False.elim ((pref_lt h (Nat.le_of_lt_succ (mem_range.mp hi))).ne heq.symm)

private theorem part_chain {n : ℕ} {𝓕 : Finset (Finset (Fin n))}
    (h : 𝓕 ⊆ (range (n+1)).image (pref n)) :
    IsSublattice (𝓕 : Set (Finset (Fin n))) := by
  have comp : ∀ s ∈ 𝓕, ∀ t ∈ 𝓕, s ≤ t ∨ t ≤ s := by
    intro s hs t ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp (h hs)
    obtain ⟨j, _, rfl⟩ := mem_image.mp (h ht)
    exact (le_total i j).imp (fun h => pref_mono n h) (fun h => pref_mono n h)
  constructor
  · intro s hs t ht
    rcases comp s hs t ht with hst|hts
    · rwa [sup_eq_right.mpr hst]
    · rwa [sup_eq_left.mpr hts]
  · intro s hs t ht
    rcases comp s hs t ht with hst|hts
    · rwa [inf_eq_left.mpr hst]
    · rwa [inf_eq_right.mpr hts]


/-- A subchain of a prescribed length is still closed under both operations. -/
theorem exact_chain (n : ℕ) (c : Finset (Fin n) → Bool) :
    ∃ L : Finset (Finset (Fin n)), L.card = (n+2)/2 ∧ IsMonochromatic c L ∧
      IsSublattice (L : Set (Finset (Fin n))) := by
  let s := (range (n+1)).image (pref n)
  have ht : s.card = n + 1 := chain_size n
  have decomp := card_filter_add_card_filter_not (s := s) (fun A => c A = true)
  by_cases h : (n+2)/2 ≤ (s.filter (fun A => c A = true)).card
  · obtain ⟨L,hL,k⟩ := exists_subset_card_eq h
    exact ⟨L,k,⟨true,fun _ ha => (mem_filter.mp (hL ha)).2⟩,
      part_chain (hL.trans (filter_subset _ _))⟩
  · have H : (n+2)/2 ≤ (s.filter (fun A => ¬ c A = true)).card := by omega
    obtain ⟨L,hL,k⟩ := exists_subset_card_eq H
    refine ⟨L,k,⟨false,?_⟩,part_chain (hL.trans (filter_subset _ _))⟩
    intro A ha
    simpa using (mem_filter.mp (hL ha)).2

/-- Only the positive dimensions are needed for the partition convention. -/
theorem can_split {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : Finset (Fin n) → Bool, Function.Surjective c := by
  let i : Fin n := ⟨0,hn⟩
  refine ⟨fun A => decide (i ∈ A),?_⟩
  intro b
  cases b
  · exact ⟨∅,by simp⟩
  · exact ⟨{i},by simp⟩

/-- A constant colouring leaves every family monochromatic. -/
theorem if_not_split {n : ℕ} (c : Finset (Fin n) → Bool) (h : ¬ Function.Surjective c)
    (L : Finset (Finset (Fin n))) : IsMonochromatic c L := by
  refine ⟨c ∅,?_⟩
  intro A _
  by_contra hne
  apply h
  intro b
  by_cases hb : c ∅ = b
  · exact ⟨∅,hb⟩
  · refine ⟨A,?_⟩
    revert hb hne
    cases c ∅ <;> cases c A <;> cases b <;> simp

def sizes (R : ℕ → ℕ → Prop) (both : Bool) (n : ℕ) : Set ℕ :=
  {m | ∀ c : Finset (Fin n) → Bool, (both = true → Function.Surjective c) →
    ∃ L : Finset (Finset (Fin n)), R m L.card ∧ IsMonochromatic c L ∧
      IsSublattice (L : Set (Finset (Fin n)))}

noncomputable def value (R : ℕ → ℕ → Prop) (both : Bool) (n : ℕ) : ℕ :=
  sSup (sizes R both n)

theorem upper {R : ℕ → ℕ → Prop} (hle : ∀ x y, R x y → x ≤ y)
    (both : Bool) {n : ℕ} (hn : 1 ≤ n) : sizes R both n ⊆ guaranteed n := by
  intro m h c
  by_cases hc : Function.Surjective c
  · obtain ⟨L,hs,hm,hl⟩ := h c (fun _ => hc)
    exact ⟨L,hle _ _ hs,hm,hl⟩
  · obtain ⟨d,hd⟩ := can_split hn
    obtain ⟨L,hs,_,hl⟩ := h d (fun _ => hd)
    exact ⟨L,hle _ _ hs,if_not_split c hc L,hl⟩

theorem comparison {R : ℕ → ℕ → Prop} (hrefl : ∀ x, R x x) (hle : ∀ x y, R x y → x ≤ y)
    (both : Bool) {n : ℕ} (hn : 1 ≤ n) :
    (n+2)/2 ≤ value R both n ∧ value R both n ≤ f n := by
  have hs : (n+2)/2 ∈ sizes R both n := by
    intro c _
    obtain ⟨L,he,hm,hl⟩ := exact_chain n c
    exact ⟨L,by rw [he]; exact hrefl _,hm,hl⟩
  have hsub := upper hle both hn
  exact ⟨le_csSup ((guaranteed_bounded n).mono hsub) hs,
    csSup_le ⟨_,hs⟩ (fun _ hm => f_lower (hsub hm))⟩

theorem growth {R : ℕ → ℕ → Prop} (hrefl : ∀ x, R x x) (hle : ∀ x y, R x y → x ≤ y)
    (both : Bool) :
    (fun n : ℕ => (value R both n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  obtain ⟨C,hC⟩ := linear_upper
  refine ⟨IsBigO.of_bound (↑(C*2) : ℝ) ?_, IsBigO.of_bound 2 ?_⟩
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h : value R both n ≤ C*2*n := by
      rw [Nat.mul_assoc]
      exact (comparison hrefl hle both hn).2.trans
        ((hC n).trans (Nat.mul_le_mul_left _ (by omega)))
    exact_mod_cast h
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h := (comparison hrefl hle both hn).1
    exact_mod_cast (show n ≤ 2 * value R both n by omega)

/-- Exact cardinality, with the choice of colour convention left free. -/
theorem prescribed (both : Bool) :
    (fun n : ℕ => (value Eq both n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) :=
  growth (R := Eq) (fun _ => rfl) (fun _ _ h => h.le) both

/-- At least the prescribed cardinality, including the surjective convention. -/
theorem at_least (both : Bool) :
    (fun n : ℕ => (value (· ≤ ·) both n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) :=
  growth (R := (· ≤ ·)) (fun _ => le_rfl) (fun _ _ h => h) both

#print axioms exact_chain
#print axioms comparison
#print axioms prescribed
#print axioms at_least
end OriginalReview

