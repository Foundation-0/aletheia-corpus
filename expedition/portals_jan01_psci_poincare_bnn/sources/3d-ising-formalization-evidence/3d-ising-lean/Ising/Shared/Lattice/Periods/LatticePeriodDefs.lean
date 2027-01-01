import Ising.Shared.Foundations.Prelude

/-!
# The lattice period of the simple cubic lattice: definitions

The closed walks of length `2n` on `ℤ³` are counted by `c_n = C(2n,n) a_n`, where
`a_n = ∑_k C(n,k)² C(2k,k)` is an Apéry-like (Franel-type) sequence. This file contains the
definitions and the elementary facts about them.

* `latticePeriodTerm n k = C(n,k)² C(2k,k)`: the summand of `a_n`;
* `latticePeriodA n = a_n` and `latticePeriodC n = c_n`;
* `latticePeriodA_eq_sum`: the sum defining `a_n` may be extended to any range containing
  `0, …, n`;
* `latticePeriodA_zero`, `latticePeriodA_one`, `latticePeriodC_zero`, `latticePeriodC_one`:
  the values `a_0 = 1`, `a_1 = 3`, `c_0 = 1`, `c_1 = 6`.
-/

namespace Ising3D

/-- The summand `f_n(k) = C(n,k)² C(2k,k)` of the Apéry-like sequence `a_n`. -/
def latticePeriodTerm (n k : ℕ) : ℕ := n.choose k ^ 2 * (2 * k).choose k

/-- The Apéry-like sequence `a_n = ∑_{k=0}^{n} C(n,k)² C(2k,k)`: `1, 3, 15, 93, 639, …`. -/
def latticePeriodA (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (2 * k).choose k

/-- The lattice period coefficients `c_n = C(2n,n) a_n` of the simple cubic lattice:
`1, 6, 90, 1860, 44730, …`. -/
def latticePeriodC (n : ℕ) : ℕ := (2 * n).choose n * latticePeriodA n

/-- The summand `f_n(k) = C(n,k)² C(2k,k)` vanishes for `k > n`. -/
theorem latticePeriodTerm_eq_zero {n k : ℕ} (h : n < k) : latticePeriodTerm n k = 0 := by
  rw [latticePeriodTerm, Nat.choose_eq_zero_of_lt h]
  simp

/-- `a_n = ∑_k f_n(k)` with `f_n(k) = C(n,k)² C(2k,k)`. -/
theorem latticePeriodA_eq_sum_term (n : ℕ) :
    latticePeriodA n = ∑ k ∈ Finset.range (n + 1), latticePeriodTerm n k := rfl

/-- The sum defining `a_n` may be extended to any range containing `0, …, n`:
`a_n = ∑_{k < M} C(n,k)² C(2k,k)` for `M ≥ n + 1`. -/
theorem latticePeriodA_eq_sum {n M : ℕ} (h : n + 1 ≤ M) :
    latticePeriodA n = ∑ k ∈ Finset.range M, latticePeriodTerm n k := by
  rw [latticePeriodA_eq_sum_term]
  refine Finset.sum_subset (Finset.range_mono h) fun k _ hk ↦ ?_
  exact latticePeriodTerm_eq_zero (by simpa using hk)

/-- `a_0 = 1`. -/
theorem latticePeriodA_zero : latticePeriodA 0 = 1 := by decide

/-- `a_1 = 3`. -/
theorem latticePeriodA_one : latticePeriodA 1 = 3 := by decide

/-- `c_0 = 1`. -/
theorem latticePeriodC_zero : latticePeriodC 0 = 1 := by decide

/-- `c_1 = 6`. -/
theorem latticePeriodC_one : latticePeriodC 1 = 6 := by decide

end Ising3D
