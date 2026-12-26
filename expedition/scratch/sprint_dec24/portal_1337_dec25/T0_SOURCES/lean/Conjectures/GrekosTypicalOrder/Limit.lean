import Conjectures.GrekosTypicalOrder

/-!
# Passing to the limit in the lower-bound construction of `S(3) = 5`

This module formalizes the last step of `results/grekos-typical-order/lower.md`
("Passing to the limit"): from a sequence of finite-stage sets `B j`, with cutoffs `M j`,
that agree below the cutoffs, all cover `[N, ∞)` by three terms, and at stage `j` omit
a number `n j ≤ M j` from `4 • (B j \ {b (κ j)})`, one obtains `LowerBoundBasis A` for the
union `A` of the fixed segments `B j ∩ [0, M j]`.

It does **not** construct the stages (thinning lemma, change of modulus, gap
construction); those remain open in Lean.
-/

open Pointwise

namespace GrekosTypicalOrder

namespace Limit

variable {B : ℕ → Set ℕ} {M : ℕ → ℕ}

/-- The union of the fixed segments `B j ∩ [0, M j]`. -/
def limitSet (B : ℕ → Set ℕ) (M : ℕ → ℕ) : Set ℕ := {x | ∃ j, x ∈ B j ∧ x ≤ M j}

lemma segment_eq_of_le (hM : Monotone M)
    (hext : ∀ j, ∀ x ≤ M j, x ∈ B (j + 1) ↔ x ∈ B j) {i j : ℕ} (hij : i ≤ j) :
    ∀ x ≤ M i, x ∈ B j ↔ x ∈ B i := by
  induction j, hij using Nat.le_induction with
  | base => intro x _; exact Iff.rfl
  | succ j hij ih =>
    intro x hx
    rw [hext j x (hx.trans (hM hij)), ih x hx]

lemma mem_limitSet_iff (hM : Monotone M)
    (hext : ∀ j, ∀ x ≤ M j, x ∈ B (j + 1) ↔ x ∈ B j) {j x : ℕ} (hx : x ≤ M j) :
    x ∈ limitSet B M ↔ x ∈ B j := by
  constructor
  · rintro ⟨i, hi, hxi⟩
    rcases le_total i j with h | h
    · exact (segment_eq_of_le hM hext h x hxi).2 hi
    · exact (segment_eq_of_le hM hext h x hx).1 hi
  · exact fun h => ⟨j, h, hx⟩

/-- **Limit lemma.** Stages `B j` with cutoffs `M j` (unbounded, monotone) that agree below
the cutoffs, cover every `g ≥ N` by three terms, and at stage `j` omit `n j ≤ M j`
(with `j ≤ n j`) from the fourfold sumset after deleting the mark `b (κ j)`, where `b` is
injective and each mark index recurs infinitely often, give a `LowerBoundBasis`. -/
theorem lowerBoundBasis_of_stages (hM : Monotone M) (hMu : ∀ L, ∃ j, L ≤ M j)
    (hext : ∀ j, ∀ x ≤ M j, x ∈ B (j + 1) ↔ x ∈ B j)
    (N : ℕ) (hcov : ∀ j, ∀ g ≥ N, g ∈ 3 • B j)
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
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_three.1 (hcov j _ hg)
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

/-- The conclusion `S 3 = 5` from such a sequence of stages. -/
theorem S_three_eq_five_of_stages (hM : Monotone M) (hMu : ∀ L, ∃ j, L ≤ M j)
    (hext : ∀ j, ∀ x ≤ M j, x ∈ B (j + 1) ↔ x ∈ B j)
    (N : ℕ) (hcov : ∀ j, ∀ g ≥ N, g ∈ 3 • B j)
    (b : ℕ → ℕ) (hb : Function.Injective b) (κ n : ℕ → ℕ)
    (hκ : ∀ k, {j | κ j = k}.Infinite)
    (hbB : ∀ j, b (κ j) ∈ B j) (hbM : ∀ j, b (κ j) ≤ M j)
    (hn : ∀ j, n j ≤ M j) (hnj : ∀ j, j ≤ n j)
    (hgap : ∀ j, n j ∉ 4 • (B j \ {b (κ j)})) :
    S 3 = 5 ∧ ∃ A : Set ℕ, order A ≤ 3 ∧ typicalOrder A = 5 :=
  S_three_eq_five_of_lowerBoundBasis
    ⟨_, lowerBoundBasis_of_stages hM hMu hext N hcov b hb κ n hκ hbB hbM hn hnj hgap⟩

end Limit

end GrekosTypicalOrder
