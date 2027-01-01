import Ising.Shared.Lattice.Periods.LatticePeriodDefs

/-!
# The three-term recurrences of the lattice period

The Apéry-like sequence `a_n = ∑_k C(n,k)² C(2k,k)` satisfies
`(n+1)² a_{n+1} = (10n² + 10n + 3) a_n - 9n² a_{n-1}`, proved here by creative telescoping.
With `f_N(k) = C(N,k)² C(2k,k)` and the (multiplied out) certificate
`G_N(k) = k³ (3k - 4N) f_N(k)`,

`G_N(k+1) - G_N(k) = N² (N² f_N(k) - (10N² - 10N + 3) f_{N-1}(k) + 9 (N-1)² f_{N-2}(k))`

for all `k ≥ 0` (`latticePeriodTerm_cert`, with `N = m + 2`); summing over `0 ≤ k ≤ N` the left
side telescopes to `G_N(N+1) - G_N(0) = 0`.

* `latticePeriodA_rec_succ`: the recurrence of `a_n`, in the form
  `(m+2)² a_{m+2} = (10(m+1)² + 10(m+1) + 3) a_{m+1} - 9(m+1)² a_m`;
* `latticePeriodC_rec_succ`: the recurrence of `c_n = C(2n,n) a_n`, in the form
  `(m+2)³ c_{m+2} - 2(2m+3)(10(m+2)² - 10(m+2) + 3) c_{m+1} + 36(m+1)(2m+3)(2m+1) c_m = 0`.
-/

namespace Ising3D

/-- `(k+1) C(n,k+1) = (n-k) C(n,k)` over `ℤ`, for all `k` (both sides vanish for `k ≥ n`). -/
theorem latticePeriod_choose_succ_right (n k : ℕ) :
    ((k : ℤ) + 1) * (n.choose (k + 1) : ℤ) = ((n : ℤ) - k) * (n.choose k : ℤ) := by
  rcases le_or_gt k n with h | h
  · have h1 := Nat.choose_succ_right_eq n k
    zify [h] at h1
    linear_combination h1
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]
    simp

/-- `(n+1) C(n,k) = (n+1-k) C(n+1,k)` over `ℤ`, for all `k` (both sides vanish for `k > n`). -/
theorem latticePeriod_choose_mul_succ (n k : ℕ) :
    ((n : ℤ) + 1) * (n.choose k : ℤ) = ((n : ℤ) + 1 - k) * ((n + 1).choose k : ℤ) := by
  rcases le_or_gt k (n + 1) with h | h
  · have h1 := Nat.choose_mul_succ_eq n k
    zify [h] at h1
    linear_combination h1
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_lt h)]
    simp

/-- `(k+1) C(2k+2,k+1) = 2(2k+1) C(2k,k)` over `ℤ`. -/
theorem latticePeriod_central_succ (k : ℕ) :
    ((k : ℤ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℤ) =
      2 * (2 * (k : ℤ) + 1) * ((2 * k).choose k : ℤ) := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  exact_mod_cast h

/-- **The telescoping certificate** for `f_N(k) = C(N,k)² C(2k,k)`, `N = m + 2`: with
`G_N(k) = k³ (3k - 4N) f_N(k)`,
`G_N(k+1) - G_N(k) = N² (N² f_N(k) - (10N² - 10N + 3) f_{N-1}(k) + 9 (N-1)² f_{N-2}(k))`.
After division by `f_N(k)` this is the polynomial identity
`2(2k+1)(N-k)²(3k+3-4N) - k³(3k-4N) = N⁴ - (10N²-10N+3)(N-k)² + 9(N-k)²(N-k-1)²`. -/
theorem latticePeriodTerm_cert (m k : ℕ) :
    ((k : ℤ) + 1) ^ 3 * (3 * ((k : ℤ) + 1) - 4 * ((m : ℤ) + 2)) *
        (latticePeriodTerm (m + 2) (k + 1) : ℤ) -
      (k : ℤ) ^ 3 * (3 * (k : ℤ) - 4 * ((m : ℤ) + 2)) * (latticePeriodTerm (m + 2) k : ℤ) =
    ((m : ℤ) + 2) ^ 2 * (((m : ℤ) + 2) ^ 2 * (latticePeriodTerm (m + 2) k : ℤ) -
      (10 * ((m : ℤ) + 2) ^ 2 - 10 * ((m : ℤ) + 2) + 3) * (latticePeriodTerm (m + 1) k : ℤ) +
      9 * ((m : ℤ) + 1) ^ 2 * (latticePeriodTerm m k : ℤ)) := by
  have e1 := latticePeriod_choose_succ_right (m + 2) k
  have e2 := latticePeriod_central_succ k
  have e3 := latticePeriod_choose_mul_succ (m + 1) k
  have e4 := latticePeriod_choose_mul_succ m k
  simp only [latticePeriodTerm]
  push_cast at e1 e3 e4 ⊢
  generalize (((m + 2).choose (k + 1) : ℕ) : ℤ) = A' at *
  generalize (((m + 2).choose k : ℕ) : ℤ) = A at *
  generalize (((m + 1).choose k : ℕ) : ℤ) = B at *
  generalize ((m.choose k : ℕ) : ℤ) = D at *
  generalize (((2 * (k + 1)).choose (k + 1) : ℕ) : ℤ) = c' at *
  generalize (((2 * k).choose k : ℕ) : ℤ) = c at *
  generalize (m : ℤ) = M at *
  generalize (k : ℤ) = K at *
  have h1 : (K + 1) ^ 3 * A' ^ 2 * c' = 2 * (2 * K + 1) * (M + 2 - K) ^ 2 * A ^ 2 * c := by
    linear_combination
      ((K + 1) * A' + (M + 2 - K) * A) * (K + 1) * c' * e1 + ((M + 2 - K) * A) ^ 2 * e2
  have h3 : (M + 2) ^ 2 * B ^ 2 = (M + 2 - K) ^ 2 * A ^ 2 := by
    linear_combination ((M + 2) * B + (M + 2 - K) * A) * e3
  have h4 : (M + 2) ^ 2 * (M + 1) ^ 2 * D ^ 2 = (M + 2 - K) ^ 2 * (M + 1 - K) ^ 2 * A ^ 2 := by
    linear_combination
      (M + 2) ^ 2 * ((M + 1) * D + (M + 1 - K) * B) * e4 + (M + 1 - K) ^ 2 * h3
  linear_combination (3 * (K + 1) - 4 * (M + 2)) * h1 +
    (10 * (M + 2) ^ 2 - 10 * (M + 2) + 3) * c * h3 - 9 * c * h4

/-- **The recurrence of the Apéry-like sequence** `a_n = ∑_k C(n,k)² C(2k,k)`, shifted so
that no subtraction occurs:
`(m+2)² a_{m+2} = (10(m+1)² + 10(m+1) + 3) a_{m+1} - 9(m+1)² a_m`. -/
theorem latticePeriodA_rec_succ (m : ℕ) :
    ((m : ℤ) + 2) ^ 2 * (latticePeriodA (m + 2) : ℤ) =
      (10 * ((m : ℤ) + 1) ^ 2 + 10 * ((m : ℤ) + 1) + 3) * (latticePeriodA (m + 1) : ℤ) -
        9 * ((m : ℤ) + 1) ^ 2 * (latticePeriodA m : ℤ) := by
  have htel := Finset.sum_range_sub (fun k : ℕ ↦ (k : ℤ) ^ 3 * (3 * (k : ℤ) - 4 * ((m : ℤ) + 2)) *
    (latticePeriodTerm (m + 2) k : ℤ)) (m + 3)
  have hend : latticePeriodTerm (m + 2) (m + 3) = 0 := latticePeriodTerm_eq_zero (by omega)
  simp only [Nat.cast_add, Nat.cast_one, latticePeriodTerm_cert, hend, mul_zero,
    CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    sub_zero] at htel
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at htel
  have h2 : (latticePeriodA (m + 2) : ℤ) =
      ∑ k ∈ Finset.range (m + 3), (latticePeriodTerm (m + 2) k : ℤ) := by
    rw [latticePeriodA_eq_sum (le_refl (m + 2 + 1))]
    push_cast
    rfl
  have h1 : (latticePeriodA (m + 1) : ℤ) =
      ∑ k ∈ Finset.range (m + 3), (latticePeriodTerm (m + 1) k : ℤ) := by
    rw [latticePeriodA_eq_sum (show m + 1 + 1 ≤ m + 3 by omega)]
    push_cast
    rfl
  have h0 : (latticePeriodA m : ℤ) =
      ∑ k ∈ Finset.range (m + 3), (latticePeriodTerm m k : ℤ) := by
    rw [latticePeriodA_eq_sum (show m + 1 ≤ m + 3 by omega)]
    push_cast
    rfl
  rw [← h2, ← h1, ← h0] at htel
  have hne : ((m : ℤ) + 2) ^ 2 ≠ 0 := by positivity
  have := (mul_eq_zero.1 htel).resolve_left hne
  linear_combination this

/-- `a_1 = 3 a_0`: the case `n = 0` of the recurrence of `a_n`. -/
theorem latticePeriodA_rec_zero : latticePeriodA 1 = 3 * latticePeriodA 0 := by decide

/-- **The recurrence of the lattice period coefficients** `c_n = C(2n,n) a_n`, shifted so that
no subtraction occurs:
`(m+2)³ c_{m+2} - 2(2m+3)(10(m+2)² - 10(m+2) + 3) c_{m+1} + 36(m+1)(2m+3)(2m+1) c_m = 0`. -/
theorem latticePeriodC_rec_succ (m : ℕ) :
    ((m : ℤ) + 2) ^ 3 * (latticePeriodC (m + 2) : ℤ) -
      2 * (2 * (m : ℤ) + 3) * (10 * ((m : ℤ) + 2) ^ 2 - 10 * ((m : ℤ) + 2) + 3) *
        (latticePeriodC (m + 1) : ℤ) +
      36 * ((m : ℤ) + 1) * (2 * (m : ℤ) + 3) * (2 * (m : ℤ) + 1) * (latticePeriodC m : ℤ) = 0 := by
  have e5 := latticePeriod_central_succ (m + 1)
  have e6 := latticePeriod_central_succ m
  have hrec := latticePeriodA_rec_succ m
  simp only [latticePeriodC]
  push_cast at e5 e6 ⊢
  linear_combination ((m : ℤ) + 2) ^ 2 * (latticePeriodA (m + 2) : ℤ) * e5 +
    2 * (2 * (m : ℤ) + 3) * ((2 * (m + 1)).choose (m + 1) : ℤ) * hrec -
    18 * (2 * (m : ℤ) + 3) * ((m : ℤ) + 1) * (latticePeriodA m : ℤ) * e6

/-- `c_1 = 6 c_0`: the case `N = 1` of the recurrence of `c_n`. -/
theorem latticePeriodC_rec_one : latticePeriodC 1 = 6 * latticePeriodC 0 := by decide

end Ising3D
