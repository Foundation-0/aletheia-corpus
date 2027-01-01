import Erdos1183.Statement

namespace Erdos1183
open Finset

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

/-- Among all subsets in a maximal chain, take all those of the majority colour. -/
theorem chain_lower (n : ℕ) : (n+2)/2 ≤ f n := by
  apply f_lower
  intro c
  let s := (range (n+1)).image (pref n)
  have ht : s.card = n + 1 := chain_size n
  have decomp := card_filter_add_card_filter_not (s := s) (fun A => c A = true)
  by_cases h : (n+2)/2 ≤ (s.filter (fun A => c A = true)).card
  · exact ⟨_, h, ⟨true, fun _ hx => (mem_filter.mp hx).2⟩, part_chain (filter_subset _ _)⟩
  · refine ⟨s.filter (fun A => ¬ c A = true), ?_,
      ⟨false, fun A hA => ?_⟩, part_chain (filter_subset _ _)⟩
    · omega
    · simpa using (mem_filter.mp hA).2

theorem double_f (n : ℕ) : n + 1 ≤ 2 * f n := by
  have h := chain_lower n
  omega

end Erdos1183
