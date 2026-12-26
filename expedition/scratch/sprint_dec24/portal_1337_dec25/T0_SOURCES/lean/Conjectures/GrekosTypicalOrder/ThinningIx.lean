import Conjectures.GrekosTypicalOrder.Thinning

/-!
# Thinning of a finite set of natural numbers, one pair per prescribed sum

A version of `Thinning.exists_independent_covering` phrased for a finite set `T ⊆ ℕ`, an
adjacency given by neighbour sets `Nb : ℕ → Finset ℕ`, and prescribed sums `s ∈ Sums`, each
with a finite set `U s` of "smaller members" `u` of candidate pairs `(u, s - u)`.

This is the form used for the tail of a residue class: `T` is a finite window of the class,
`Nb` records the sum, difference and single-vertex constraints of `pairs.md`, and `U s`
is the set of admissible pairs for the sum `s` (see `le_card_pairs_class` in `PairCount`
for how large `U s` is).
-/

namespace GrekosTypicalOrder

open Finset Classical

/-- **Thinning for natural numbers.**  Suppose, within `T`, the neighbour sets are symmetric,
irreflexive, of size at most `Δ`.  For each `s ∈ Sums` let `U s` be a set of `u` with
`u, s - u ∈ T`, `u < s - u` and `s - u ∉ Nb u`.  If
`∑ s ∈ Sums, (1 - 2^{-(2Δ+2)})^{⌊|U s| / (2(Δ+1)²)⌋} < 1`, there is an independent
`I ⊆ T` such that for every `s ∈ Sums` some `u ∈ U s` has `u ∈ I` and `s - u ∈ I`. -/
theorem exists_independent_covering_ix {ι : Type} (T : Finset ℕ) (Nb : ℕ → Finset ℕ) (Δ : ℕ)
    (hΔ : ∀ v ∈ T, ((Nb v).filter (fun x => x ∈ T)).card ≤ Δ)
    (hirr : ∀ v ∈ T, v ∉ Nb v)
    (hsymm : ∀ u ∈ T, ∀ v ∈ T, v ∈ Nb u → u ∈ Nb v)
    (Sums : Finset ι) (sm : ι → ℕ) (U : ι → Finset ℕ)
    (hU : ∀ s ∈ Sums, ∀ u ∈ U s, u ∈ T ∧ sm s - u ∈ T ∧ u < sm s - u ∧ sm s - u ∉ Nb u)
    (hsum : ∑ s ∈ Sums,
      (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ ((U s).card / (2 * (Δ + 1) ^ 2)) < 1) :
    ∃ I : Finset ℕ, I ⊆ T ∧ (∀ u ∈ I, ∀ v ∈ I, v ∉ Nb u) ∧
      ∀ s ∈ Sums, ∃ u ∈ U s, u ∈ I ∧ sm s - u ∈ I := by
  let Nb' : T → Finset T := fun v => (Nb v.1).subtype (fun x => x ∈ T)
  have hΔ' : ∀ v, (Nb' v).card ≤ Δ := by
    intro v; simp only [Nb', Finset.card_subtype]; exact hΔ v.1 v.2
  have hirr' : ∀ v, v ∉ Nb' v := by
    intro v h; simp only [Nb', mem_subtype] at h; exact hirr v.1 v.2 h
  have hsymm' : ∀ u v, v ∈ Nb' u → u ∈ Nb' v := by
    intro u v h; simp only [Nb', mem_subtype] at h ⊢; exact hsymm u.1 u.2 v.1 v.2 h
  let P : Sums → Finset (T × T) := fun i =>
    (U i.1).attach.image (fun u =>
      (⟨u.1, (hU i.1 i.2 u.1 u.2).1⟩, ⟨sm i.1 - u.1, (hU i.1 i.2 u.1 u.2).2.1⟩))
  have hPcard : ∀ i, (P i).card = (U i.1).card := by
    intro i
    simp only [P]
    rw [card_image_of_injective, card_attach]
    intro a b h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext h.1
  have hmemP : ∀ i, ∀ q ∈ P i, q.1.1 ∈ U i.1 ∧ q.2.1 = sm i.1 - q.1.1 := by
    intro i q hq
    simp only [P, mem_image, mem_attach, true_and] at hq
    obtain ⟨u, rfl⟩ := hq
    exact ⟨u.2, rfl⟩
  have hnadj : ∀ i, ∀ q ∈ P i, q.2 ∉ Nb' q.1 := by
    intro i q hq h
    obtain ⟨h1, h2⟩ := hmemP i q hq
    simp only [Nb', mem_subtype] at h
    rw [h2] at h
    exact (hU i.1 i.2 q.1.1 h1).2.2.2 h
  have hsum' : ∑ i : Sums, (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^
      ((P i).card / (2 * (Δ + 1) ^ 2)) < 1 := by
    simp only [hPcard]
    rw [Finset.sum_coe_sort Sums (fun s =>
      (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ ((U s).card / (2 * (Δ + 1) ^ 2)))]
    exact hsum
  obtain ⟨I', hI'ind, hI'cov⟩ :=
    Thinning.exists_independent_covering hΔ' hirr' hsymm' P hnadj (by
      intro i q hq q' hq' hne
      obtain ⟨h1, h2⟩ := hmemP i q hq
      obtain ⟨h1', h2'⟩ := hmemP i q' hq'
      have hlt := (hU i.1 i.2 q.1.1 h1).2.2.1
      have hlt' := (hU i.1 i.2 q'.1.1 h1').2.2.1
      have hne1 : q.1.1 ≠ q'.1.1 := by
        intro h; apply hne
        exact Prod.ext (Subtype.ext h) (Subtype.ext (by rw [h2, h2', h]))
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_insert, mem_singleton] at hx hx'
      rcases hx with hx | hx <;> rcases hx' with hx' | hx' <;>
        (have e := congrArg Subtype.val (hx.symm.trans hx'); omega)) hsum'
  refine ⟨I'.image Subtype.val, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.1 hx
    exact y.2
  · intro u hu v hv hvu
    obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
    obtain ⟨v', hv', rfl⟩ := mem_image.1 hv
    exact hI'ind u' hu' v' hv' (by simp only [Nb', mem_subtype]; exact hvu)
  · intro s hs
    obtain ⟨q, hq, h1, h2⟩ := hI'cov ⟨s, hs⟩
    obtain ⟨hu, hv⟩ := hmemP ⟨s, hs⟩ q hq
    refine ⟨q.1.1, hu, mem_image_of_mem _ h1, ?_⟩
    rw [← hv]; exact mem_image_of_mem _ h2

end GrekosTypicalOrder
