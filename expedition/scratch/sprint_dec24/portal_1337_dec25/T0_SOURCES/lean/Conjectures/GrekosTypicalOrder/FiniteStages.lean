import Conjectures.GrekosTypicalOrder.Limit

/-!
# Finite stages suffice

`Limit.lowerBoundBasis_of_stages` asks each stage `B j` to cover all `g ≥ N`.  Only `g ≤ M j`
is ever used, so each stage need only be a finite window: coverage of `[N, M j]` by three terms,
the gap `n j ≤ M j`, and agreement with the next stage below `M j`.  In particular no infinite
(rich) tails are needed, and the thinning lemma is only ever applied to finite windows of a fresh
full residue class (`ClassWindow.thin_class_window`).
-/

open Pointwise

namespace GrekosTypicalOrder

namespace Limit

variable {B : ℕ → Set ℕ} {M : ℕ → ℕ}

/-- **Limit lemma, finite stages.** As `lowerBoundBasis_of_stages`, but coverage is only
required for `N ≤ g ≤ M j`. -/
theorem lowerBoundBasis_of_finite_stages (hM : Monotone M) (hMu : ∀ L, ∃ j, L ≤ M j)
    (hext : ∀ j, ∀ x ≤ M j, x ∈ B (j + 1) ↔ x ∈ B j)
    (N : ℕ) (hcov : ∀ j, ∀ g, N ≤ g → g ≤ M j → g ∈ 3 • B j)
    (b : ℕ → ℕ) (hb : Function.Injective b) (κ n : ℕ → ℕ)
    (hκ : ∀ k, {j | κ j = k}.Infinite)
    (hbB : ∀ j, b (κ j) ∈ B j) (hbM : ∀ j, b (κ j) ≤ M j)
    (hn : ∀ j, n j ≤ M j) (hnj : ∀ j, j ≤ n j)
    (hgap : ∀ j, n j ∉ 4 • (B j \ {b (κ j)})) :
    LowerBoundBasis (limitSet B M) := by
  have hmem := fun {j x : ℕ} (hx : x ≤ M j) => mem_limitSet_iff hM hext hx
  constructor
  · refine ⟨N, fun g hg => ?_⟩
    obtain ⟨j, hj⟩ := hMu g
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_three.1 (hcov j _ hg hj)
    have h1 : x ≤ M j := by omega
    have h2 : y ≤ M j := by omega
    have h3 : z ≤ M j := by omega
    exact mem_three.2 ⟨x, (hmem h1).2 hx, y, (hmem h2).2 hy, z, (hmem h3).2 hz, rfl⟩
  · have hsub : Set.range b ⊆ {c | c ∈ limitSet B M ∧ ¬ Cofinite' (4 • (limitSet B M \ {c}))} := by
      rintro _ ⟨k, rfl⟩
      obtain ⟨j0, hj0⟩ := (hκ k).nonempty
      have hj0' : κ j0 = k := hj0
      refine ⟨⟨j0, ?_, ?_⟩, ?_⟩
      · rw [← hj0']; exact hbB j0
      · rw [← hj0']; exact hbM j0
      · rintro ⟨N', hN'⟩
        obtain ⟨j, hjk, hjN⟩ := (hκ k).exists_gt N'
        have hjk' : κ j = k := hjk
        have := hN' (n j) (by have := hnj j; omega)
        obtain ⟨x, hx, y, hy, z, hz, w, hw, hsum⟩ := mem_four.1 this
        have hnM := hn j
        have hx' : x ≤ M j := by omega
        have hy' : y ≤ M j := by omega
        have hz' : z ≤ M j := by omega
        have hw' : w ≤ M j := by omega
        apply hgap j
        rw [hjk']
        refine mem_four.2 ⟨x, ⟨(hmem hx').1 hx.1, hx.2⟩, y, ⟨(hmem hy').1 hy.1, hy.2⟩,
          z, ⟨(hmem hz').1 hz.1, hz.2⟩, w, ⟨(hmem hw').1 hw.1, hw.2⟩, hsum⟩
    exact (Set.infinite_range_of_injective hb).mono hsub

theorem S_three_eq_five_of_finite_stages (hM : Monotone M) (hMu : ∀ L, ∃ j, L ≤ M j)
    (hext : ∀ j, ∀ x ≤ M j, x ∈ B (j + 1) ↔ x ∈ B j)
    (N : ℕ) (hcov : ∀ j, ∀ g, N ≤ g → g ≤ M j → g ∈ 3 • B j)
    (b : ℕ → ℕ) (hb : Function.Injective b) (κ n : ℕ → ℕ)
    (hκ : ∀ k, {j | κ j = k}.Infinite)
    (hbB : ∀ j, b (κ j) ∈ B j) (hbM : ∀ j, b (κ j) ≤ M j)
    (hn : ∀ j, n j ≤ M j) (hnj : ∀ j, j ≤ n j)
    (hgap : ∀ j, n j ∉ 4 • (B j \ {b (κ j)})) :
    S 3 = 5 ∧ ∃ A : Set ℕ, order A ≤ 3 ∧ typicalOrder A = 5 :=
  S_three_eq_five_of_lowerBoundBasis
    ⟨_, lowerBoundBasis_of_finite_stages hM hMu hext N hcov b hb κ n hκ hbB hbM hn hnj hgap⟩

end Limit

end GrekosTypicalOrder
