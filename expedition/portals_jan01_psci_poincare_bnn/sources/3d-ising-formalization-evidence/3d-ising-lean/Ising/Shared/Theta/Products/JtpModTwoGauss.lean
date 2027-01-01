import Ising.Shared.Foundations.Prelude

/-!
# Jacobi triple product: Gaussian binomial coefficients

Gaussian binomial coefficients `[n, j]_Q` at an element `Q` of an arbitrary commutative ring,
defined by the Pascal rule `[n+1, j+1]_Q = [n, j]_Q + Q^{j+1} [n, j+1]_Q`, together with the
three facts about them used in the proof of the Jacobi triple product (files `JtpModTwoFinite`,
`JtpModTwoMain`):

* `jtpModTwo_rothe` (**Rothe's identity**, the finite `q`-binomial theorem):
  `∏_{i < n} (1 - x Qⁱ) = Σ_{j ≤ n} (-1)ʲ Q^{j(j-1)/2} [n, j]_Q xʲ`;
* `jtpModTwo_gauss_mul_poch_dvd`: `[n, j]_Q (Q; Q)_j ≡ 1` modulo `Q^{n+1-j}` for `j ≤ n`, where
  `(Q; Q)_j = ∏_{i=1}^{j} (1 - Qⁱ)` is `jtpModTwoPoch`;
* `jtpModTwo_gauss_mul_poch_dvd_of_le`: hence `[n, j]_Q (Q; Q)_m ≡ 1` modulo `Qᵗ` as soon as
  `t ≤ n + 1 - j`, `t ≤ j + 1` and `t ≤ m + 1`.

No division is used: everything follows from the single Pascal rule above.
-/

open Finset

namespace Ising3D

variable {S : Type*} [CommRing S]

/-- Gaussian binomial coefficient `[n, j]_Q` at an element `Q` of a commutative ring: `[n, 0] = 1`,
`[0, j+1] = 0` and the Pascal rule `[n+1, j+1] = [n, j] + Q^{j+1} [n, j+1]`. -/
def jtpModTwoGauss (Q : S) : ℕ → ℕ → S
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => jtpModTwoGauss Q n j + Q ^ (j + 1) * jtpModTwoGauss Q n (j + 1)

/-- `[n, 0]_Q = 1`. -/
@[simp]
theorem jtpModTwoGauss_zero_right (Q : S) (n : ℕ) : jtpModTwoGauss Q n 0 = 1 := by
  cases n <;> rfl

/-- `[0, j+1]_Q = 0`. -/
@[simp]
theorem jtpModTwoGauss_zero_succ (Q : S) (j : ℕ) : jtpModTwoGauss Q 0 (j + 1) = 0 := rfl

/-- The Pascal rule `[n+1, j+1]_Q = [n, j]_Q + Q^{j+1} [n, j+1]_Q`. -/
theorem jtpModTwoGauss_succ_succ (Q : S) (n j : ℕ) :
    jtpModTwoGauss Q (n + 1) (j + 1) =
      jtpModTwoGauss Q n j + Q ^ (j + 1) * jtpModTwoGauss Q n (j + 1) := rfl

/-- `[n, j]_Q = 0` for `j > n`. -/
theorem jtpModTwoGauss_of_lt (Q : S) : ∀ n j : ℕ, n < j → jtpModTwoGauss Q n j = 0
  | 0, j + 1, _ => rfl
  | n + 1, j + 1, h => by
    rw [jtpModTwoGauss_succ_succ, jtpModTwoGauss_of_lt Q n j (by omega),
      jtpModTwoGauss_of_lt Q n (j + 1) (by omega), mul_zero, add_zero]

/-- The `q`-Pochhammer symbol `(Q; Q)_j = ∏_{i=1}^{j} (1 - Qⁱ)`. -/
def jtpModTwoPoch (Q : S) (j : ℕ) : S := ∏ i ∈ range j, (1 - Q ^ (i + 1))

/-- `(Q; Q)_0 = 1`. -/
@[simp]
theorem jtpModTwoPoch_zero (Q : S) : jtpModTwoPoch Q 0 = 1 := by
  simp [jtpModTwoPoch]

/-- `(Q; Q)_{j+1} = (Q; Q)_j (1 - Q^{j+1})`. -/
theorem jtpModTwoPoch_succ (Q : S) (j : ℕ) :
    jtpModTwoPoch Q (j + 1) = jtpModTwoPoch Q j * (1 - Q ^ (j + 1)) :=
  prod_range_succ _ _

/-- `(j+1)(j)/2 = j(j-1)/2 + j`, in terms of binomial coefficients. -/
theorem jtpModTwo_choose_two_succ (j : ℕ) : (j + 1).choose 2 = j.choose 2 + j := by
  rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right, add_comm]

/-- **Rothe's identity** (finite `q`-binomial theorem) in an arbitrary commutative ring:
`∏_{i < n} (1 - x Qⁱ) = Σ_{j ≤ n} (-1)ʲ Q^{j(j-1)/2} [n, j]_Q xʲ`. -/
theorem jtpModTwo_rothe (Q : S) (n : ℕ) (x : S) :
    ∏ i ∈ range n, (1 - x * Q ^ i) =
      ∑ j ∈ range (n + 1), (-1) ^ j * Q ^ j.choose 2 * jtpModTwoGauss Q n j * x ^ j := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h1 : ∏ i ∈ range n, (1 - x * Q ^ (i + 1)) = ∏ i ∈ range n, (1 - x * Q * Q ^ i) :=
      prod_congr rfl fun i _ ↦ by ring
    obtain ⟨f, hf⟩ : ∃ f : ℕ → S,
        f = fun j ↦ (-1) ^ j * Q ^ j.choose 2 * jtpModTwoGauss Q n j * (x * Q) ^ j := ⟨_, rfl⟩
    have h2 : ∑ j ∈ range (n + 1), f (j + 1) + f 0 = ∑ j ∈ range (n + 1), f j := by
      rw [← sum_range_succ' f (n + 1), sum_range_succ f (n + 1), hf]
      simp [jtpModTwoGauss_of_lt]
    have h0 : f 0 = 1 := by simp [hf]
    have key : ∀ j, (-1) ^ (j + 1) * Q ^ (j + 1).choose 2 * jtpModTwoGauss Q (n + 1) (j + 1) *
        x ^ (j + 1) = f (j + 1) - x * f j := by
      intro j
      simp only [hf, jtpModTwoGauss_succ_succ, jtpModTwo_choose_two_succ]
      ring
    rw [prod_range_succ', h1, ih (x * Q), sum_range_succ' _ (n + 1)]
    simp only [key, sum_sub_distrib, ← mul_sum]
    have h3 : ∑ j ∈ range (n + 1),
        (-1) ^ j * Q ^ j.choose 2 * jtpModTwoGauss Q n j * (x * Q) ^ j =
          ∑ j ∈ range (n + 1), f j := by rw [hf]
    rw [h3]
    simp only [pow_zero, Nat.choose_zero_succ, jtpModTwoGauss_zero_right, mul_one]
    rw [h0] at h2
    linear_combination -h2

/-- `[n, j]_Q (Q; Q)_j ≡ 1` modulo `Q^{n+1-j}` for `j ≤ n` (indeed
`[n, j]_Q (Q; Q)_j = ∏_{i=1}^{j} (1 - Q^{n-j+i})`). -/
theorem jtpModTwo_gauss_mul_poch_dvd (Q : S) :
    ∀ n j : ℕ, j ≤ n → Q ^ (n + 1 - j) ∣ jtpModTwoGauss Q n j * jtpModTwoPoch Q j - 1
  | n, 0, _ => by simp
  | 0, j + 1, h => by omega
  | n + 1, j + 1, h => by
    have e : jtpModTwoGauss Q (n + 1) (j + 1) * jtpModTwoPoch Q (j + 1) - 1 =
        (jtpModTwoGauss Q n j * jtpModTwoPoch Q j - 1) * (1 - Q ^ (j + 1)) +
          Q ^ (j + 1) * (jtpModTwoGauss Q n (j + 1) * jtpModTwoPoch Q (j + 1) - 1) := by
      rw [jtpModTwoGauss_succ_succ, jtpModTwoPoch_succ]
      ring
    rw [e, show n + 1 + 1 - (j + 1) = n + 1 - j by omega]
    refine dvd_add (Dvd.dvd.mul_right (jtpModTwo_gauss_mul_poch_dvd Q n j (by omega)) _) ?_
    rcases Nat.lt_or_ge j n with hjn | hjn
    · have h1 := mul_dvd_mul_left (Q ^ (j + 1)) (jtpModTwo_gauss_mul_poch_dvd Q n (j + 1) hjn)
      rw [← pow_add] at h1
      exact (pow_dvd_pow Q (by omega)).trans h1
    · exact Dvd.dvd.mul_right (pow_dvd_pow Q (by omega)) _

/-- `(Q; Q)_j ≡ (Q; Q)_i` modulo `Q^{i+1}` for `i ≤ j`. -/
theorem jtpModTwoPoch_sub_dvd (Q : S) (i j : ℕ) (hij : i ≤ j) :
    Q ^ (i + 1) ∣ jtpModTwoPoch Q j - jtpModTwoPoch Q i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have e : jtpModTwoPoch Q (j + 1) - jtpModTwoPoch Q i =
        jtpModTwoPoch Q j - jtpModTwoPoch Q i - Q ^ (j + 1) * jtpModTwoPoch Q j := by
      rw [jtpModTwoPoch_succ]
      ring
    rw [e]
    exact dvd_sub ih (Dvd.dvd.mul_right (pow_dvd_pow Q (by omega)) _)

/-- `[n, j]_Q (Q; Q)_m ≡ 1` modulo `Qᵗ` whenever `j ≤ n`, `t ≤ n + 1 - j`, `t ≤ j + 1` and
`t ≤ m + 1`: the Gaussian binomial coefficients tend `Q`-adically to `1 / (Q; Q)_∞`. -/
theorem jtpModTwo_gauss_mul_poch_dvd_of_le (Q : S) (n j m t : ℕ) (hj : j ≤ n)
    (h1 : t ≤ n + 1 - j) (h2 : t ≤ j + 1) (h3 : t ≤ m + 1) :
    Q ^ t ∣ jtpModTwoGauss Q n j * jtpModTwoPoch Q m - 1 := by
  have e : jtpModTwoGauss Q n j * jtpModTwoPoch Q m - 1 =
      jtpModTwoGauss Q n j * (jtpModTwoPoch Q m - jtpModTwoPoch Q j) +
        (jtpModTwoGauss Q n j * jtpModTwoPoch Q j - 1) := by ring
  rw [e]
  refine dvd_add (Dvd.dvd.mul_left ?_ _)
    ((pow_dvd_pow Q h1).trans (jtpModTwo_gauss_mul_poch_dvd Q n j hj))
  rcases Nat.le_total j m with hjm | hmj
  · exact (pow_dvd_pow Q h2).trans (jtpModTwoPoch_sub_dvd Q j m hjm)
  · rw [← neg_sub, dvd_neg]
    exact (pow_dvd_pow Q h3).trans (jtpModTwoPoch_sub_dvd Q m j hmj)

end Ising3D
