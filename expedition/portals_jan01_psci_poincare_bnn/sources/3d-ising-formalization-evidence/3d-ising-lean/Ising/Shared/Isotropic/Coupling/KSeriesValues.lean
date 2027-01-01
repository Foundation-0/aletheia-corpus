import Ising.Shared.Analysis.PowerSeries.SeriesCalc
import Ising.Shared.Pressure.Convergence.IsoPressureSeries
import Ising.Shared.Isotropic.Coupling.KFormalDefs

/-!
# Values of the series `κ` and `Ψ` at `x = tanh K`
-/

namespace Ising3D

/-- A real `HasSum` for the real-cast coefficients of a rational series gives the corresponding
complex `HasSum` for the series with complex coefficients. -/
theorem hasSum_map_algebraMap_of_real {S : PowerSeries ℚ} {x s : ℝ}
    (h : HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n S : ℚ) : ℝ) * x ^ n) s) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.map (algebraMap ℚ ℂ) S) * (x : ℂ) ^ n)
      (s : ℂ) := by
  convert Complex.hasSum_ofReal.mpr h using 1
  funext n
  simp [PowerSeries.coeff_map]

/-- `log (1 + tanh K) - log (1 - tanh K) = 2K`. -/
theorem log_one_add_tanh_sub_log_one_sub_tanh (K : ℝ) :
    Real.log (1 + Real.tanh K) - Real.log (1 - Real.tanh K) = 2 * K := by
  have hc : 0 < Real.cosh K := Real.cosh_pos K
  have h1 : 1 + Real.tanh K = Real.exp K / Real.cosh K := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]
    field_simp
  have h2 : 1 - Real.tanh K = Real.exp (-K) / Real.cosh K := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh]
    field_simp
  rw [h1, h2, Real.log_div (Real.exp_pos K).ne' hc.ne', Real.log_div (Real.exp_pos _).ne' hc.ne',
    Real.log_exp, Real.log_exp]
  ring

/-- `-log (1 - tanh² K) = 2 log (cosh K)`. -/
theorem neg_log_one_sub_tanh_sq (K : ℝ) :
    -Real.log (1 - Real.tanh K ^ 2) = 2 * Real.log (Real.cosh K) := by
  have hc : 0 < Real.cosh K := Real.cosh_pos K
  have h : 1 - Real.tanh K ^ 2 = (Real.cosh K ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_sq']
    field_simp
    ring
  rw [h, Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- The real series `Σ κₙ xⁿ` sums to `(log (1 + x) - log (1 - x)) / 2` for `|x| < 1`. -/
theorem hasSum_artanhSeries_real {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n artanhSeries : ℚ) : ℝ) * x ^ n)
      ((Real.log (1 + x) - Real.log (1 - x)) / 2) := by
  have he : HasSum (fun k : ℕ ↦
      ((PowerSeries.coeff (2 * k) artanhSeries : ℚ) : ℝ) * x ^ (2 * k)) 0 := by
    convert hasSum_zero (α := ℝ) (β := ℕ) using 1
    funext k
    simp [artanhSeries]
  have ho : HasSum (fun k : ℕ ↦
      ((PowerSeries.coeff (2 * k + 1) artanhSeries : ℚ) : ℝ) * x ^ (2 * k + 1))
      ((Real.log (1 + x) - Real.log (1 - x)) / 2) := by
    convert (Real.hasSum_log_sub_log_of_abs_lt_one hx).div_const 2 using 1
    funext k
    simp [artanhSeries]
    ring
  have h := HasSum.even_add_odd
    (f := fun n : ℕ ↦ ((PowerSeries.coeff n artanhSeries : ℚ) : ℝ) * x ^ n) he ho
  rwa [zero_add] at h

/-- `artanh (tanh K) = K`: the series `κ` at `tanh K` sums to `K`. -/
theorem seriesSum_artanhSeriesC_tanh (K : ℝ) (hK : Real.tanh K ^ 2 < 1 / 100) :
    seriesSum artanhSeriesC ((Real.tanh K : ℝ) : ℂ) = (K : ℂ) := by
  have hx : |Real.tanh K| < 1 := (sq_lt_one_iff_abs_lt_one _).mp (by linarith)
  rw [seriesSum, artanhSeriesC,
    (hasSum_map_algebraMap_of_real (hasSum_artanhSeries_real hx)).tsum_eq,
    log_one_add_tanh_sub_log_one_sub_tanh]
  push_cast
  ring

/-- For `0 ≤ t < 1/100` the isotropic high-temperature series `Σ aₙ tⁿ` converges. -/
theorem summable_coeff_isotropicSeries_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 100) :
    Summable fun n : ℕ ↦ ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * t ^ n := by
  have hr : ‖100 * t‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have hs : Summable fun n : ℕ ↦ 24 * (27 * ((n : ℝ) ^ 3 * (100 * t) ^ n) + (100 * t) ^ n) :=
    (((summable_pow_mul_geometric_of_norm_lt_one 3 hr).mul_left 27).add
      (summable_geometric_of_lt_one (by positivity) (by linarith))).mul_left 24
  refine Summable.of_norm_bounded hs fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0 n)]
  have ha := abs_coeff_isotropicSeries_le n
  have hcube : (2 * (n : ℝ) + 1) ^ 3 ≤ 27 * (n : ℝ) ^ 3 + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : 2 * (n : ℝ) + 1 ≤ 3 * n := by linarith
      calc (2 * (n : ℝ) + 1) ^ 3 ≤ (3 * n) ^ 3 := by gcongr
        _ = 27 * (n : ℝ) ^ 3 := by ring
        _ ≤ 27 * (n : ℝ) ^ 3 + 1 := by linarith
  calc |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * t ^ n
      ≤ 24 * (2 * n + 1) ^ 3 * 100 ^ n * t ^ n := by gcongr
    _ ≤ 24 * (27 * (n : ℝ) ^ 3 + 1) * 100 ^ n * t ^ n := by gcongr
    _ = 24 * (27 * ((n : ℝ) ^ 3 * (100 * t) ^ n) + (100 * t) ^ n) := by
      rw [mul_pow]
      ring

/-- `Σ_{n} (3 / (2n)) tⁿ = -(3/2) log (1 - t)` for `0 ≤ t < 1` (the `n = 0` term is `0`). -/
theorem hasSum_three_div_two_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) :
    HasSum (fun n : ℕ ↦ 3 / ((2 * n : ℕ) : ℝ) * t ^ n) (-(3 / 2) * Real.log (1 - t)) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := t)
    (by rw [abs_of_nonneg ht0]; exact ht)).mul_left (3 / 2)
  have h2 : HasSum (fun n : ℕ ↦ 3 / ((2 * (n + 1) : ℕ) : ℝ) * t ^ (n + 1))
      (-(3 / 2) * Real.log (1 - t)) := by
    convert h using 1
    · funext n
      push_cast
      field_simp
    · ring
  convert HasSum.zero_add (f := fun n : ℕ ↦ 3 / ((2 * n : ℕ) : ℝ) * t ^ n) h2 using 1
  simp

/-- The real series `Σ Y₀,N x^N` sums to `-(3/2) log (1 - x²) + Σ aₙ x^{2n}` for
`x² < 1/100`. -/
theorem hasSum_pressureSeriesX_real {x : ℝ} (hx : x ^ 2 < 1 / 100) :
    HasSum (fun N : ℕ ↦ ((PowerSeries.coeff N pressureSeriesX : ℚ) : ℝ) * x ^ N)
      (-(3 / 2) * Real.log (1 - x ^ 2) +
        ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * (x ^ 2) ^ n) := by
  have ht0 : 0 ≤ x ^ 2 := sq_nonneg x
  have he : HasSum (fun k : ℕ ↦
      ((PowerSeries.coeff (2 * k) pressureSeriesX : ℚ) : ℝ) * x ^ (2 * k))
      (-(3 / 2) * Real.log (1 - x ^ 2) +
        ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * (x ^ 2) ^ n) := by
    convert (hasSum_three_div_two_mul_pow ht0 (by linarith)).add
      (summable_coeff_isotropicSeries_mul_pow ht0 hx).hasSum using 1
    funext k
    simp [pressureSeriesX, pow_mul]
    ring
  have ho : HasSum (fun k : ℕ ↦
      ((PowerSeries.coeff (2 * k + 1) pressureSeriesX : ℚ) : ℝ) * x ^ (2 * k + 1)) 0 := by
    convert hasSum_zero (α := ℝ) (β := ℕ) using 1
    funext k
    simp [pressureSeriesX]
  have h := HasSum.even_add_odd
    (f := fun N : ℕ ↦ ((PowerSeries.coeff N pressureSeriesX : ℚ) : ℝ) * x ^ N) he ho
  rwa [add_zero] at h

/-- The pressure series `Ψ` at `tanh K` sums to the physical pressure `ψ(K)`. -/
theorem seriesSum_pressureSeriesC_tanh (K : ℝ) (hK : Real.tanh K ^ 2 < 1 / 100) :
    seriesSum pressureSeriesC ((Real.tanh K : ℝ) : ℂ) = ((isoPressure K : ℝ) : ℂ) := by
  have h0 : HasSum (fun n : ℕ ↦
      PowerSeries.coeff n (PowerSeries.C (Real.log 2 : ℂ)) * ((Real.tanh K : ℝ) : ℂ) ^ n)
      (Real.log 2 : ℂ) := by
    convert hasSum_ite_eq 0 (Real.log 2 : ℂ) using 1
    funext n
    rw [PowerSeries.coeff_C]
    split_ifs with hn <;> simp [hn]
  have h1 := hasSum_map_algebraMap_of_real (hasSum_pressureSeriesX_real hK)
  rw [seriesSum, pressureSeriesC]
  refine HasSum.tsum_eq ?_
  convert h0.add h1 using 1
  · funext n
    rw [map_add, add_mul]
  · rw [isoPressure_eq_series K hK, ← Complex.ofReal_add]
    congr 1
    linarith [neg_log_one_sub_tanh_sq K]

end Ising3D
