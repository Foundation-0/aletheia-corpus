import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Definitions
import Ising.Shared.Analysis.Convergence.RadiusLeOne
import Ising.Shared.Pressure.Convergence.IsoCoeffBound
import Ising.Shared.Analysis.Convergence.RadiusOfBound
import Ising.Shared.Criticality.Susceptibility.GermMain

/-!
# The two high-temperature germs are G-series

* `ack_ising_lcmUpto_le` — `lcm(1, …, n) ≤ (4 e⁴)ⁿ` (Chebyshev's bound on `ψ`, from Mathlib);
* `ack_ising_gseries_isotropicSeries` — the isotropic series `p` is a G-series: its
  coefficients are geometrically bounded (`abs_coeff_isotropicSeries_le`) and `n · aₙ ∈ ℤ`
  (`exists_int_natCast_mul_coeff_isotropicSeries`), so `lcm(1, …, n)` is a common denominator
  of `a₀, …, aₙ`;
* `ack_ising_gseries_suscGerm` — the susceptibility germ is a G-series: integer coefficients
  bounded by `27 · 20^k`.

No coefficient of either series is evaluated.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- `lcm(1, …, n) ≤ (4 e⁴)ⁿ`, from Chebyshev's bound `ψ(x) ≤ (log 4 + 4) x`. -/
theorem ack_ising_lcmUpto_le (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ (4 * Real.exp 4) ^ n := by
  have hpos : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  have h1 : Real.log (Nat.lcmUpto n) ≤ (Real.log 4 + 4) * n := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  calc (Nat.lcmUpto n : ℝ) = Real.exp (Real.log (Nat.lcmUpto n)) :=
        (Real.exp_log hpos).symm
    _ ≤ Real.exp ((Real.log 4 + 4) * n) := Real.exp_le_exp.mpr h1
    _ = (4 * Real.exp 4) ^ n := by
        rw [mul_comm, Real.exp_natCast_mul, Real.exp_add, Real.exp_log (by norm_num)]

/-- `4 e⁴ ≤ 17496`. -/
theorem ack_ising_four_mul_exp_four_le : 4 * Real.exp 4 ≤ (17496 : ℝ) := by
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h5 : Real.exp 1 ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 4
  rw [h4]
  linarith

/-- Every `k` with `1 ≤ k ≤ n` divides `lcm(1, …, n)`. -/
theorem ack_ising_dvd_lcmUpto {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : k ∣ Nat.lcmUpto n :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hk, hkn⟩)

/-- **The isotropic high-temperature series is a G-series.** -/
theorem ack_ising_gseries_isotropicSeries : AckGSeries isotropicSeries := by
  obtain ⟨b, hb⟩ := exists_int_natCast_mul_coeff_isotropicSeries
  refine ⟨17496, fun n ↦ ⟨?_, Nat.lcmUpto n, Nat.lcmUpto_pos n, ?_, fun k hk ↦ ?_⟩⟩
  · -- the size of the coefficients
    have hcube : ((2 * n + 1 : ℕ) : ℝ) ^ 3 ≤ 729 * 2 ^ n := by
      exact_mod_cast odd_cube_le_mul_two_pow n
    push_cast at hcube
    have h200 : (200 : ℝ) ^ n ≤ 17496 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    calc |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)|
        ≤ 24 * (2 * n + 1) ^ 3 * 100 ^ n := abs_coeff_isotropicSeries_le n
      _ ≤ 24 * (729 * 2 ^ n) * 100 ^ n := by gcongr
      _ = 17496 * 200 ^ n := by
          rw [show (200 : ℝ) = 2 * 100 by norm_num, mul_pow]
          ring
      _ ≤ 17496 * 17496 ^ n := by gcongr
      _ = 17496 ^ (n + 1) := by ring
  · -- the size of the common denominator
    calc (Nat.lcmUpto n : ℝ) ≤ (4 * Real.exp 4) ^ n := ack_ising_lcmUpto_le n
      _ ≤ 17496 ^ n :=
          pow_le_pow_left₀ (by positivity) ack_ising_four_mul_exp_four_le n
      _ ≤ 17496 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  · -- `lcm(1, …, n)` clears the denominators of `a₀, …, aₙ`
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨0, ?_⟩
      have h0 : PowerSeries.coeff 0 isotropicSeries = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact constantCoeff_isotropicSeries
      rw [h0, mul_zero, Int.cast_zero]
    · obtain ⟨m, hm⟩ := ack_ising_dvd_lcmUpto hk0 hk
      refine ⟨(m : ℤ) * b k, ?_⟩
      rw [hm]
      push_cast
      rw [← hb k]
      ring

/-- **The high-temperature germ of the susceptibility is a G-series.** -/
theorem ack_ising_gseries_suscGerm : AckGSeries suscGerm := by
  refine ⟨27, fun n ↦ ⟨?_, 1, one_pos, ?_, fun k _ ↦ ?_⟩⟩
  · have h20 : (0 : ℝ) < (1 / 20) ^ n := by positivity
    have hb := suscGerm_coeff_bound n
    have h1 : |((PowerSeries.coeff n suscGerm : ℚ) : ℝ)| ≤ 27 * 20 ^ n := by
      have h2 : |((PowerSeries.coeff n suscGerm : ℚ) : ℝ)| =
          |((PowerSeries.coeff n suscGerm : ℚ) : ℝ)| * (1 / 20) ^ n * 20 ^ n := by
        rw [mul_assoc, ← mul_pow]
        norm_num
      rw [h2]
      gcongr
    have h27 : (20 : ℝ) ^ n ≤ 27 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    calc |((PowerSeries.coeff n suscGerm : ℚ) : ℝ)| ≤ 27 * 20 ^ n := h1
      _ ≤ 27 * 27 ^ n := by gcongr
      _ = 27 ^ (n + 1) := by ring
  · rw [Nat.cast_one]
    exact one_le_pow₀ (by norm_num)
  · obtain ⟨m, hm⟩ := suscGerm_coeff_int k
    exact ⟨m, by rw [hm, Nat.cast_one, one_mul]⟩

end Ising3D
