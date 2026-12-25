import Conjectures.GrekosTypicalOrder.ManyPairs

/-!
# Many surviving pairs for an arbitrary index of targets

Same as `exists_independent_many`, with targets indexed by an arbitrary type and a sum function.
-/

namespace GrekosTypicalOrder

open Finset Classical

/-- **Many surviving pairs.**  As `exists_independent_covering_ix`, but each target `s` keeps at
least `r s` pairs, provided its candidate set has `r s * G s` members. -/
theorem exists_independent_many_ix {ι : Type} (T : Finset ℕ) (Nb : ℕ → Finset ℕ) (Δ : ℕ)
    (hΔ : ∀ v ∈ T, ((Nb v).filter (fun x => x ∈ T)).card ≤ Δ)
    (hirr : ∀ v ∈ T, v ∉ Nb v)
    (hsymm : ∀ u ∈ T, ∀ v ∈ T, v ∈ Nb u → u ∈ Nb v)
    (Sums : Finset ι) (sm : ι → ℕ) (U : ι → Finset ℕ) (r G : ι → ℕ)
    (hU : ∀ s ∈ Sums, ∀ u ∈ U s, u ∈ T ∧ sm s - u ∈ T ∧ u < sm s - u ∧ sm s - u ∉ Nb u)
    (hcard : ∀ s ∈ Sums, r s * G s ≤ (U s).card)
    (hsum : ∑ s ∈ Sums, (r s : ℝ) *
      (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ (G s / (2 * (Δ + 1) ^ 2)) < 1) :
    ∃ I : Finset ℕ, I ⊆ T ∧ (∀ u ∈ I, ∀ v ∈ I, v ∉ Nb u) ∧
      ∀ s ∈ Sums, r s ≤ ((U s).filter (fun u => u ∈ I ∧ sm s - u ∈ I)).card := by
  have hex : ∀ s, ∃ f : ℕ → Finset ℕ, s ∈ Sums →
      ((∀ i < r s, f i ⊆ U s ∧ (f i).card = G s) ∧
        ∀ i < r s, ∀ j < r s, i ≠ j → Disjoint (f i) (f j)) := by
    intro s
    by_cases hs : s ∈ Sums
    · obtain ⟨f, hf⟩ := exists_disjoint_subsets (r s) (G s) (U s) (hcard s hs)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hs⟩
  choose f hf using hex
  let Idx : Finset (ι × ℕ) :=
    Sums.biUnion (fun s => (range (r s)).image (fun g => (s, g)))
  have hIdx : ∀ i, i ∈ Idx ↔ i.1 ∈ Sums ∧ i.2 < r i.1 := by
    intro i
    simp only [Idx, mem_biUnion, mem_image, mem_range]
    constructor
    · rintro ⟨s, hs, g, hg, rfl⟩; exact ⟨hs, hg⟩
    · rintro ⟨hs, hg⟩; exact ⟨i.1, hs, i.2, hg, rfl⟩
  have hsum' : ∑ i ∈ Idx, (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^
      (((fun i : ι × ℕ => f i.1 i.2) i).card / (2 * (Δ + 1) ^ 2)) < 1 := by
    have : ∑ i ∈ Idx, (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^
        (((fun i : ι × ℕ => f i.1 i.2) i).card / (2 * (Δ + 1) ^ 2)) =
        ∑ s ∈ Sums, (r s : ℝ) *
          (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ (G s / (2 * (Δ + 1) ^ 2)) := by
      simp only [Idx]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun s hs => ?_)
        rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
        rw [Finset.sum_congr rfl (g := fun _ => (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^
          (G s / (2 * (Δ + 1) ^ 2)))]
        · simp
        · intro g hg
          rw [(hf s hs).1 g (mem_range.1 hg) |>.2]
      · intro a _ b _ hab
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [mem_image, mem_range] at hx hx'
        obtain ⟨g, _, rfl⟩ := hx
        obtain ⟨g', _, h⟩ := hx'
        have h3 : a = b := (by simpa using h.symm : a = b ∧ g = g').1
        exact hab h3
    rw [this]; exact hsum
  obtain ⟨I, hIT, hIind, hIcov⟩ := exists_independent_covering_ix T Nb Δ hΔ hirr hsymm
    Idx (fun x => sm x.1) (fun i => f i.1 i.2) (by
      intro i hi u hu
      obtain ⟨h1, h2⟩ := (hIdx i).1 hi
      exact hU i.1 h1 u (((hf i.1 h1).1 i.2 h2).1 hu)) (by simpa using hsum')
  refine ⟨I, hIT, hIind, fun s hs => ?_⟩
  have hch : ∀ g ∈ range (r s), ∃ u ∈ f s g, u ∈ I ∧ sm s - u ∈ I := by
    intro g hg
    exact hIcov (s, g) ((hIdx _).2 ⟨hs, mem_range.1 hg⟩)
  choose! u hu using hch
  calc r s = (range (r s)).card := (card_range _).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn u
      · intro g hg
        have := hu g hg
        simp only [mem_coe, mem_filter]
        exact ⟨((hf s hs).1 g (mem_range.1 hg)).1 this.1, this.2⟩
      · intro g hg g' hg' h
        by_contra hne
        have h1 := (hu g hg).1
        have h2 := (hu g' hg').1
        rw [mem_coe] at hg hg'
        have := (hf s hs).2 g (mem_range.1 hg) g' (mem_range.1 hg') hne
        exact (Finset.disjoint_left.1 this h1) (by simpa [h] using h2)

end GrekosTypicalOrder
