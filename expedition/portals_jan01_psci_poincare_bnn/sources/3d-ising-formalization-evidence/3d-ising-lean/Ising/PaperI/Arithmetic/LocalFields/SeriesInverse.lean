import Ising.Shared.Theta.CharacteristicTwo.Taylor

/-!
# The compositional inverse and its valuation bound (audit LOp2, LOp3)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:local`, l.3196-3206:

> Let `C(S) = Σ_{n ≥ 1} c_n S^n` be the compositional inverse satisfying `B(C(S)) = S`.
> Comparing coefficients gives `c_1 = b_1⁻¹` and
> `c_n = -b_1⁻¹ Σ_{i=2}^n b_i Σ_{n_1+⋯+n_i=n, n_j ≥ 1} c_{n_1} ⋯ c_{n_i}`.
> If `v(c_j) ≥ -(2j-1)η` for all `j < n`, then each summand satisfies
> `v(b_1⁻¹ b_i c_{n_1} ⋯ c_{n_i}) ≥ -η - Σ_k (2n_k - 1)η = -(2n - i + 1)η ≥ -(2n - 1)η`.
> By induction, the bound therefore holds for all `n`.

Here `B = Σ_{i ≥ 1} b_i T^i` has `v(b_i) ≥ 0` and `v(b_1) = η ≥ 0`. This file proves the
passage for an arbitrary valuation `v : Valuation K Γ₀` on a field (multiplicative notation:
`v(b_i) ≤ 1`, and "`v(c) ≥ -m η`" reads `v(c) · v(b_1)^m ≤ 1`):

* `combQX_inverse_coeff_one`, `combQX_inverse_coeff_rec`: the two displayed formulas, the inner
  sum over compositions being `[Sⁿ] C(S)^i` (`combQX_inverse_coeff_pow_eq_sum` expands it as the
  sum over `(n_1, …, n_i)` with `n_1 + ⋯ + n_i = n`; the terms with some `n_j = 0` vanish);
* `combQX_inverse_pow_bound`: `v([Sⁿ] C^i) ≥ -(2n - i)η` for `1 ≤ i ≤ n` (the estimate
  `-Σ_k (2n_k - 1)η` of the manuscript, summed over the compositions);
* `combQX_inverse_bound`: `v(c_n) ≥ -(2n - 1)η` for all `n ≥ 1`;
* `combQX_subst_inverse_bound` (LOp3, l.3214):
  `v([S^j] Σ_i h_i C(S)^i) ≥ -(2j - 1)η` when `v(h_i) ≥ 0`;
* `combQX_inverse_exists`: a compositional inverse `C` with `C(0) = 0` exists as soon as
  `b_1 ≠ 0` and `B(0) = 0` (Mathlib's `PowerSeries.substInv`).

Everything in this file is proved.
-/

set_option autoImplicit false

open PowerSeries

namespace Ising3D

section

variable {K : Type*} [Field K]

/-- `[Sⁿ] C(S)^i` as the sum over compositions (l.3199-3200):
`[Sⁿ] C^i = Σ_{n_1 + ⋯ + n_i = n} c_{n_1} ⋯ c_{n_i}` (Mathlib's `PowerSeries.coeff_pow`; when
`C(0) = 0` only the tuples with all `n_j ≥ 1` contribute). -/
theorem combQX_inverse_coeff_pow_eq_sum (Cs : K⟦X⟧) (i n : ℕ) :
    coeff n (Cs ^ i) =
      ∑ l ∈ (Finset.range i).finsuppAntidiag n, ∏ j ∈ Finset.range i, coeff (l j) Cs :=
  PowerSeries.coeff_pow i n Cs

/-- The coefficient of `Sⁿ`, `n ≥ 1`, in `B(C(S))`, split as in l.3197-3200:
`[S^{m+1}] B(C(S)) = Σ_{d < m} b_{d+2} [S^{m+1}] C^{d+2} + b_1 c_{m+1}`. -/
theorem combQX_inverse_coeff_subst (B Cs : K⟦X⟧) (hC0 : constantCoeff Cs = 0) (m : ℕ) :
    coeff (m + 1) (B.subst Cs) =
      ∑ d ∈ Finset.range m, coeff (d + 2) B * coeff (m + 1) (Cs ^ (d + 2)) +
        coeff 1 B * coeff (m + 1) Cs := by
  rw [modTwo_coeff_subst B Cs hC0, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, pow_one, zero_add]
  rw [show (1 : K⟦X⟧) = C (1 : K) from (map_one C).symm, coeff_C]
  simp

/-- **`c_1 = b_1⁻¹`** (l.3198), in the form `b_1 c_1 = 1`. -/
theorem combQX_inverse_coeff_one (B Cs : K⟦X⟧) (hC0 : constantCoeff Cs = 0)
    (hBC : B.subst Cs = X) : coeff 1 B * coeff 1 Cs = 1 := by
  have h := combQX_inverse_coeff_subst B Cs hC0 0
  rw [hBC] at h
  simpa using h.symm

/-- **The recursion for `c_n`, `n ≥ 2`** (l.3199-3200), in the form
`b_1 c_n = -Σ_{i=2}^n b_i [Sⁿ] C^i` (indices `n = m + 2`, `i = d + 2`). -/
theorem combQX_inverse_coeff_rec (B Cs : K⟦X⟧) (hC0 : constantCoeff Cs = 0)
    (hBC : B.subst Cs = X) (m : ℕ) :
    coeff 1 B * coeff (m + 2) Cs =
      -∑ d ∈ Finset.range (m + 1), coeff (d + 2) B * coeff (m + 2) (Cs ^ (d + 2)) := by
  have h := combQX_inverse_coeff_subst B Cs hC0 (m + 1)
  have hX : coeff (m + 1 + 1) (X : K⟦X⟧) = 0 := by simp [coeff_X]
  rw [hBC, hX] at h
  linear_combination -h

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- **The valuation estimate for the powers of the inverse series** (l.3202-3205): if
`B(C(S)) = S`, `C(0) = 0` and `v(b_i) ≥ 0` for all `i`, then for `1 ≤ i ≤ n`,
`v([Sⁿ] C^i) ≥ -(2n - i) η` with `η = v(b_1)`; multiplicatively
`v([Sⁿ] C^i · b_1^{2n-i}) ≤ 1`. -/
theorem combQX_inverse_pow_bound (B Cs : K⟦X⟧) (hC0 : constantCoeff Cs = 0)
    (hBC : B.subst Cs = X) (hb : ∀ i, v (coeff i B) ≤ 1) :
    ∀ n i : ℕ, 1 ≤ i → i ≤ n → v (coeff n (Cs ^ i) * coeff 1 B ^ (2 * n - i)) ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  -- the powers `i ≥ 2`, from the induction hypothesis
  have hge2 : ∀ i, 2 ≤ i → i ≤ n → v (coeff n (Cs ^ i) * coeff 1 B ^ (2 * n - i)) ≤ 1 := by
    intro i hi2 hin
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [pow_succ', coeff_mul, Finset.sum_mul]
    refine Valuation.map_sum_le v fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.1 with ha0 | ha0
    · rw [ha0, coeff_zero_eq_constantCoeff_apply, hC0, zero_mul, zero_mul, map_zero]
      exact zero_le_one
    rcases Nat.lt_or_ge x.2 i' with hb0 | hb0
    · rw [modTwo_coeff_pow_of_lt Cs hC0 hb0, mul_zero, zero_mul, map_zero]
      exact zero_le_one
    have e : coeff x.1 Cs * coeff x.2 (Cs ^ i') * coeff 1 B ^ (2 * n - (i' + 1)) =
        (coeff x.1 (Cs ^ 1) * coeff 1 B ^ (2 * x.1 - 1)) *
          (coeff x.2 (Cs ^ i') * coeff 1 B ^ (2 * x.2 - i')) := by
      rw [pow_one, show 2 * n - (i' + 1) = (2 * x.1 - 1) + (2 * x.2 - i') by omega, pow_add]
      ring
    rw [e, map_mul]
    exact mul_le_one' (IH x.1 (by omega) 1 le_rfl ha0) (IH x.2 (by omega) i' (by omega) hb0)
  -- the first power, from the coefficient recursion
  have h1 : 1 ≤ n → v (coeff n (Cs ^ 1) * coeff 1 B ^ (2 * n - 1)) ≤ 1 := by
    intro hn
    rw [pow_one]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h := combQX_inverse_coeff_one B Cs hC0 hBC
      rw [show 2 * (0 + 1) - 1 = 1 by rfl, pow_one, mul_comm, h, map_one]
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hrec := combQX_inverse_coeff_rec B Cs hC0 hBC m'
      have e : coeff (m' + 1 + 1) Cs * coeff 1 B ^ (2 * (m' + 1 + 1) - 1) =
          -∑ d ∈ Finset.range (m' + 1), coeff (d + 2) B *
            (coeff (m' + 1 + 1) (Cs ^ (d + 2)) *
              coeff 1 B ^ (2 * (m' + 1 + 1) - (d + 2))) * coeff 1 B ^ d := by
        have e1 : coeff (m' + 1 + 1) Cs * coeff 1 B ^ (2 * (m' + 1 + 1) - 1) =
            (coeff 1 B * coeff (m' + 2) Cs) * coeff 1 B ^ (2 * m' + 2) := by
          rw [show 2 * (m' + 1 + 1) - 1 = (2 * m' + 2) + 1 by omega, pow_succ]
          ring
        rw [e1, hrec, neg_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd' : d < m' + 1 := Finset.mem_range.mp hd
        rw [show 2 * m' + 2 = (2 * (m' + 1 + 1) - (d + 2)) + d by omega, pow_add]
        ring
      rw [e, Valuation.map_neg]
      refine Valuation.map_sum_le v fun d hd ↦ ?_
      have hd' : d < m' + 1 := Finset.mem_range.mp hd
      rw [v.map_mul, v.map_mul, v.map_pow]
      exact mul_le_one' (mul_le_one' (hb _) (hge2 (d + 2) (by omega) (by omega)))
        (pow_le_one₀ zero_le (hb 1))
  intro i hi1 hin
  rcases Nat.lt_or_ge i 2 with hi | hi
  · obtain rfl : i = 1 := by omega
    exact h1 hin
  · exact hge2 i hi hin

/-- **The bound for the compositional inverse** (LOp2, l.3202-3206): if `B(C(S)) = S`,
`C(0) = 0` and `v(b_i) ≥ 0` for all `i`, then `v(c_n) ≥ -(2n - 1) η` for every `n ≥ 1`, where
`η = v(b_1)`; multiplicatively `v(c_n) · v(b_1)^{2n-1} ≤ 1`. -/
theorem combQX_inverse_bound (B Cs : K⟦X⟧) (hC0 : constantCoeff Cs = 0)
    (hBC : B.subst Cs = X) (hb : ∀ i, v (coeff i B) ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    v (coeff n Cs) * v (coeff 1 B) ^ (2 * n - 1) ≤ 1 := by
  have h := combQX_inverse_pow_bound v B Cs hC0 hBC hb n 1 le_rfl hn
  rwa [pow_one, map_mul, map_pow] at h

/-- **The valuation bound after substitution of the inverse series** (LOp3, l.3214): if
`B(C(S)) = S`, `C(0) = 0`, `v(b_i) ≥ 0` and `H = Σ_i h_i T^i` has `v(h_i) ≥ μ` for all `i`,
then for `j ≥ 1`, `v([S^j] Σ_i h_i C(S)^i) ≥ μ + min_{1 ≤ i ≤ j} (-(2j - i)η) ≥ μ - (2j - 1)η`,
`η = v(b_1)`; multiplicatively `v([S^j] H(C(S))) · v(b_1)^{2j-1} ≤ M` when `v(h_i) ≤ M`. The
manuscript's case is `M = 1` (`v(h_i) ≥ 0`). -/
theorem combQX_subst_inverse_bound (B Cs H : K⟦X⟧) (hC0 : constantCoeff Cs = 0)
    (hBC : B.subst Cs = X) (hb : ∀ i, v (coeff i B) ≤ 1) (M : Γ₀)
    (hH : ∀ i, v (coeff i H) ≤ M) (j : ℕ) (hj : 1 ≤ j) :
    v (coeff j (H.subst Cs)) * v (coeff 1 B) ^ (2 * j - 1) ≤ M := by
  rw [← v.map_pow, ← v.map_mul, modTwo_coeff_subst H Cs hC0, Finset.sum_mul]
  refine Valuation.map_sum_le v fun d hd ↦ ?_
  have hd' : d < j + 1 := Finset.mem_range.mp hd
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · have h1 : coeff j (Cs ^ 0) = 0 := by
      rw [pow_zero, coeff_one]
      simp only [show j ≠ 0 by omega, ↓reduceIte]
    rw [h1, mul_zero, zero_mul, map_zero]
    exact zero_le
  · have e : coeff d H * coeff j (Cs ^ d) * coeff 1 B ^ (2 * j - 1) =
        coeff d H * ((coeff j (Cs ^ d) * coeff 1 B ^ (2 * j - d)) * coeff 1 B ^ (d - 1)) := by
      rw [show 2 * j - 1 = (2 * j - d) + (d - 1) by omega, pow_add]
      ring
    rw [e, v.map_mul, v.map_mul, v.map_pow]
    exact mul_le_of_le_of_le_one (hH d) (mul_le_one'
      (combQX_inverse_pow_bound v B Cs hC0 hBC hb j d hd0 (by omega))
      (pow_le_one₀ zero_le (hb 1)))

end

/-- **Existence of the compositional inverse** (l.3196): if `B(0) = 0` and `b_1 ≠ 0` there is
`C` with `C(0) = 0` and `B(C(S)) = S` (Mathlib's `PowerSeries.substInv`). -/
theorem combQX_inverse_exists {K : Type*} [Field K] (B : K⟦X⟧) (hB0 : constantCoeff B = 0)
    (hb1 : coeff 1 B ≠ 0) : ∃ Cs : K⟦X⟧, constantCoeff Cs = 0 ∧ B.subst Cs = X := by
  let _ : Invertible (coeff 1 B) := invertibleOfNonzero hb1
  exact ⟨B.substInv, PowerSeries.constantCoeff_substInv B, PowerSeries.subst_substInv_right B hB0⟩

end Ising3D
