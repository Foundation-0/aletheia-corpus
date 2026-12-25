import Conjectures.GrekosTypicalOrder.Generic

/-!
# Realization of the formal variables (`gap.md`, "Realizing the labels")

`m` small variables (indices `< m`), the variable `n` (index `m`) and `k` variables `u_j`
(indices `m + 1 + j`) near `num_j * n / den`.
-/

namespace GrekosTypicalOrder

open Finset

theorem realize (m k : ℕ) (Fam : Finset ((ℕ → ℤ) × ℤ))
    (hsupp : ∀ f ∈ Fam, ∀ j ≥ m + 1 + k, f.1 j = 0) (q : ℕ) (hq : 0 < q) (r : ℕ → ℕ)
    (J B den : ℕ) (num : ℕ → ℕ) :
    ∃ x : ℕ → ℕ, (∀ i < m + 1 + k, x i ≡ r i [MOD q]) ∧ (∀ i < m, J < x i ∧
        x i < J + 1 + q * (Fam.card + 1)) ∧
      B * (1 + ∑ i ∈ range m, x i) ≤ x m ∧
      (∀ j < k, num j * x m / den ≤ x (m + 1 + j) ∧
        x (m + 1 + j) < num j * x m / den + q * (Fam.card + 1)) ∧
      ∀ f ∈ Fam, evalForm (m + 1 + k) x f = 0 → (∀ i < m + 1 + k, f.1 i = 0) ∧ f.2 = 0 := by
  obtain ⟨x, hx, hf⟩ := generic_exists (m + 1 + k) Fam hsupp q hq r
    (fun i x => if i < m then J + 1 else if i = m then B * (1 + ∑ j ∈ range m, x j)
      else num (i - m - 1) * x m / den)
    (by
      intro i x y hxy
      by_cases h1 : i < m
      · simp [h1]
      · by_cases h2 : i = m
        · subst h2
          simp only [lt_irrefl, ite_false, ite_true]
          rw [Finset.sum_congr rfl (fun j hj => hxy j (Finset.mem_range.1 hj))]
        · have h3 : m < i := by omega
          simp only [h1, h2, ite_false]
          rw [hxy m h3])
  refine ⟨x, fun i hi => (hx i hi).1, fun i hi => ?_, ?_, fun j hj => ?_, hf⟩
  · have := (hx i (by omega)).2
    simp only [hi, ite_true] at this
    omega
  · have := (hx m (by omega)).2.1
    simpa using this
  · have := (hx (m + 1 + j) (by omega)).2
    have h1 : ¬ (m + 1 + j < m) := by omega
    have h2 : ¬ (m + 1 + j = m) := by omega
    simp only [h1, h2, ite_false] at this
    have e : m + 1 + j - m - 1 = j := by omega
    rw [e] at this
    exact this

end GrekosTypicalOrder
