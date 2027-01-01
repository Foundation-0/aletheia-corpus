import Ising.Shared.Analysis.PowerSeries.SeriesCalc
import Ising.Shared.Arithmetic.Integrality.GaussSeq
import Ising.Shared.Pressure.Convergence.IsoCoeffBound

/-!
# Geometric bounds for the series `κ`, `Ψ`, `E₀` and their `θ`-iterates
-/

namespace Ising3D

/-- `κ = artanh x` has bounded coefficients. -/
theorem geomBounded_artanhSeriesC : GeomBounded artanhSeriesC 10 := by
  refine ⟨1, 0, fun n ↦ ?_⟩
  rw [artanhSeriesC, artanhSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk, pow_zero,
    mul_one, one_mul]
  refine le_trans ?_ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))
  split_ifs with h
  · rw [eq_ratCast, Complex.norm_ratCast]
    obtain ⟨k, rfl⟩ := h
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]) (by positivity)
  · simp

/-- The pressure series `Ψ` has coefficients of size `O(n³ 10ⁿ)`. -/
theorem geomBounded_pressureSeriesC : GeomBounded pressureSeriesC 10 := by
  refine geomBounded_add (by norm_num) (geomBounded_C _ _ (by norm_num)) ⟨27, 3, fun N ↦ ?_⟩
  rw [pressureSeriesX, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs with hN
  · obtain ⟨n, rfl⟩ := hN
    rw [eq_ratCast, Complex.norm_ratCast, show (n + n) / 2 = n by omega]
    have ha := abs_coeff_isotropicSeries_le n
    have h3 : |((3 / ((n + n : ℕ) : ℚ) : ℚ) : ℝ)| ≤ 3 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · push_cast
        rw [abs_of_nonneg (by positivity)]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact div_le_self (by norm_num) (by linarith)
    have hp : (10 : ℝ) ^ (n + n) = 100 ^ n := by
      rw [← two_mul, pow_mul]
      norm_num
    have h1 : (1 : ℝ) ≤ (2 * n + 1) ^ 3 * 100 ^ n :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
        (one_le_pow₀ (by norm_num))
    calc |((3 / ((n + n : ℕ) : ℚ) + PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)|
        ≤ |((3 / ((n + n : ℕ) : ℚ) : ℚ) : ℝ)| +
            |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| := by
          rw [Rat.cast_add]
          exact abs_add_le _ _
      _ ≤ 3 + 24 * (2 * n + 1) ^ 3 * 100 ^ n := add_le_add h3 ha
      _ ≤ 27 * (((n + n : ℕ) : ℝ) + 1) ^ 3 * 10 ^ (n + n) := by
          rw [hp]
          push_cast
          nlinarith
  · simp only [map_zero, norm_zero]
    positivity

/-- `θ` commutes with the passage from rational to complex coefficients. -/
theorem thetaOp_map (f : PowerSeries ℚ) :
    thetaOp (PowerSeries.map (algebraMap ℚ ℂ) f) =
      PowerSeries.map (algebraMap ℚ ℂ) (thetaOp f) := by
  have hD : PowerSeries.derivative (PowerSeries.map (algebraMap ℚ ℂ) f) =
      PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.derivative f) := by
    ext n
    simp [PowerSeries.coeff_derivative]
  rw [thetaOp, thetaOp, hD, map_mul, map_sub, map_one, map_pow, PowerSeries.map_X]

/-- `θ Ψ = E₀`. -/
theorem thetaOp_pressureSeriesC :
    thetaOp pressureSeriesC = PowerSeries.map (algebraMap ℚ ℂ) energySeriesX := by
  rw [energySeriesX, ← thetaOp_map, pressureSeriesC, thetaOp, thetaOp, map_add,
    PowerSeries.derivative_C, zero_add]

/-- `θ^{i+1} Ψ = θ^i E₀`, the right side computed over `ℚ`. -/
theorem iterate_thetaOp_pressureSeriesC (i : ℕ) :
    (fun f : PowerSeries ℂ ↦ thetaOp f)^[i + 1] pressureSeriesC =
      PowerSeries.map (algebraMap ℚ ℂ) ((fun f : PowerSeries ℚ ↦ thetaOp f)^[i] energySeriesX) := by
  induction i with
  | zero => exact thetaOp_pressureSeriesC
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', thetaOp_map]

/-- Every `θ^i Ψ` is geometrically bounded. -/
theorem geomBounded_iterate_thetaOp_pressureSeriesC (i : ℕ) :
    GeomBounded ((fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC) 10 := by
  induction i with
  | zero => exact geomBounded_pressureSeriesC
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact geomBounded_thetaOp (by norm_num) ih

/-- Every `θ^i E₀` is geometrically bounded. -/
theorem geomBounded_iterate_thetaOp_energySeriesC (i : ℕ) :
    GeomBounded ((fun f : PowerSeries ℂ ↦ thetaOp f)^[i]
      (PowerSeries.map (algebraMap ℚ ℂ) energySeriesX)) 10 := by
  rw [← thetaOp_pressureSeriesC, ← Function.iterate_succ_apply]
  exact geomBounded_iterate_thetaOp_pressureSeriesC (i + 1)

end Ising3D
