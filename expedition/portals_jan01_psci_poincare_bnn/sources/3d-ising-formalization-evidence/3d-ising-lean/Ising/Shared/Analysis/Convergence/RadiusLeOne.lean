import Ising.Shared.DifferentialEquations.Linear.ODEOnDisc
import Ising.Shared.Arithmetic.Integrality.EulerIntegral
import Ising.Shared.Analysis.PowerSeries.LogDerivative
import Ising.Shared.Isotropic.Coupling.NotAlgebraic

/-!
# The isotropic series has radius of convergence at most one
-/

open scoped Polynomial Topology

namespace Ising3D

/-- The numbers `n · aₙ` are integers, where `aₙ` are the coefficients of the isotropic series
(the coefficients of `t p'(t) = t E'(t) / E(t)`). -/
theorem exists_int_natCast_mul_coeff_isotropicSeries :
    ∃ b : ℕ → ℤ, ∀ n : ℕ, (n : ℚ) * PowerSeries.coeff n isotropicSeries = b n := by
  obtain ⟨E, hE, h⟩ := exp_isotropicSeries_integral
  obtain ⟨a, -, ha⟩ :=
    exists_logDerivative isotropicSeries constantCoeff_isotropicSeries E hE h
  refine ⟨fun n ↦ PowerSeries.coeff n a, fun n ↦ ?_⟩
  have hn := congrArg (PowerSeries.coeff n) ha
  rcases n with _ | n
  · simp at hn
    simp [← hn]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hn
    simpa [mul_comm] using hn

/-- The radius of convergence of the isotropic high-temperature series is at most `1`: the
numbers `n · aₙ` are integers, and the series is not a polynomial. -/
theorem radius_isotropicSeries_le_one : (cSeries isotropicSeries).radius ≤ 1 := by
  refine not_lt.1 fun hlt ↦ isotropicSeries_not_isAlgebraic ?_
  obtain ⟨b, hb⟩ := exists_int_natCast_mul_coeff_isotropicSeries
  obtain ⟨r, hr1, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  have hr1' : (1 : ℝ) < r := by exact_mod_cast hr1
  obtain ⟨C, -, hC⟩ := (cSeries isotropicSeries).norm_mul_pow_le_of_lt_radius hrR
  have ht : Filter.Tendsto (fun n : ℕ ↦ C * ((n : ℝ) ^ 1 / (r : ℝ) ^ n)) Filter.atTop
      (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hr1').const_mul C
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds one_pos))
  have hzero : ∀ n ≥ N, PowerSeries.coeff n isotropicSeries = 0 := by
    intro n hn
    set x : ℚ := PowerSeries.coeff n isotropicSeries with hx
    have hrn : (0 : ℝ) < (r : ℝ) ^ n := pow_pos (by linarith) n
    have hxC : |(x : ℝ)| * (r : ℝ) ^ n ≤ C := by
      have := hC n
      rwa [cSeries, FormalMultilinearSeries.ofScalars_norm, Complex.norm_ratCast] at this
    have hbn : |(b n : ℝ)| < 1 := by
      have hcast : ((b n : ℤ) : ℝ) = (n : ℝ) * (x : ℝ) := by
        exact_mod_cast (hb n).symm
      rw [hcast, abs_mul, Nat.abs_cast]
      calc (n : ℝ) * |(x : ℝ)| ≤ C * ((n : ℝ) ^ 1 / (r : ℝ) ^ n) := by
            rw [pow_one, mul_div_assoc', le_div_iff₀ hrn]
            calc (n : ℝ) * |(x : ℝ)| * (r : ℝ) ^ n = n * (|(x : ℝ)| * (r : ℝ) ^ n) := by
                  ring
              _ ≤ n * C := mul_le_mul_of_nonneg_left hxC (Nat.cast_nonneg n)
              _ = C * n := by ring
        _ < 1 := hN n hn
    have hb0 : b n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hbn)
    have hbx := hb n
    rw [hb0, Int.cast_zero, mul_eq_zero] at hbx
    rcases hbx with h0 | h0
    · have hn0 : n = 0 := by exact_mod_cast h0
      subst hn0
      rw [hx]
      simpa using constantCoeff_isotropicSeries
    · exact h0
  set q : ℂ[X] := PowerSeries.trunc N (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)
  have hpoly : PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries =
      algebraMap ℂ[X] (PowerSeries ℂ) q := by
    ext n
    rw [PowerSeries.algebraMap_apply', PowerSeries.coeff_map, PowerSeries.coeff_map,
      Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with h
    · simp
    · simp [hzero n (not_lt.1 h)]
  rw [hpoly]
  exact isAlgebraic_algebraMap q

end Ising3D
