import Ising.Shared.DifferentialEquations.Linear.ODEOnDisc

/-!
# A radius of convergence from an exponential coefficient bound
-/

namespace Ising3D

/-- The cubic `(2n+1)³` is dominated by `729 · 2ⁿ` for every natural number `n`. -/
theorem odd_cube_le_mul_two_pow (n : ℕ) : (2 * n + 1) ^ 3 ≤ 729 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 4 with hk | hk
    · interval_cases k <;> norm_num
    · have hstep : (2 * (k + 1) + 1) ^ 3 ≤ 2 * (2 * k + 1) ^ 3 := by
        nlinarith [mul_le_mul hk hk (by norm_num) (Nat.zero_le k)]
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      omega

/-- If the coefficients of a rational power series satisfy `|aₙ| ≤ 24 (2n+1)³ 100ⁿ`, its radius
of convergence is at least `1/200`. -/
theorem ofReal_le_radius_of_coeff_bound (P : PowerSeries ℚ)
    (h : ∀ n : ℕ, |((PowerSeries.coeff n P : ℚ) : ℝ)| ≤ 24 * (2 * n + 1) ^ 3 * 100 ^ n) :
    ENNReal.ofReal (1 / 200) ≤ (cSeries P).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num : (0 : ℝ) ≤ 1 / 200)]
  refine (cSeries P).le_radius_of_bound (24 * 729) fun n ↦ ?_
  rw [cSeries, FormalMultilinearSeries.ofScalars_norm, Complex.norm_ratCast, NNReal.coe_mk]
  have hcube : ((2 * n + 1 : ℕ) : ℝ) ^ 3 ≤ 729 * 2 ^ n := by
    exact_mod_cast odd_cube_le_mul_two_pow n
  push_cast at hcube
  have hpow : (100 : ℝ) ^ n * (1 / 200) ^ n * 2 ^ n = 1 := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have hpos : (0 : ℝ) ≤ (1 / 200) ^ n := by positivity
  calc |((PowerSeries.coeff n P : ℚ) : ℝ)| * (1 / 200) ^ n
      ≤ 24 * (2 * n + 1) ^ 3 * 100 ^ n * (1 / 200) ^ n := mul_le_mul_of_nonneg_right (h n) hpos
    _ ≤ 24 * (729 * 2 ^ n) * 100 ^ n * (1 / 200) ^ n := by gcongr
    _ = 24 * 729 * (100 ^ n * (1 / 200) ^ n * 2 ^ n) := by ring
    _ = 24 * 729 := by rw [hpow, mul_one]

end Ising3D
