import Ising.Shared.LowTemperature.Expansion.Bounds
import Ising.Shared.Foundations.CriticalPoint

/-!
# The low-temperature discriminator, physical side: statement C48 of `Challenge_full.lean`
-/

open Filter Topology

namespace Ising3D

/-- For `z > 0` and `x = exp (-z/2)`, the reduced pressure at `t = e^{-z}` splits into the
pressure remainder `ψ(K) - 3K` (with `K = artanh x`) and the main term `3 log (1 + x)`. -/
theorem reducedPressure_exp_neg_eq {z : ℝ} (hz : 0 < z) :
    reducedPressure (Real.exp (-z)) - 2 * Real.log 2 =
      (isoPressure (Real.artanh (Real.exp (-z / 2))) - 3 * Real.artanh (Real.exp (-z / 2))) +
        (3 * Real.log (1 + Real.exp (-z / 2)) - 3 * Real.log 2) := by
  have hx0 : 0 < Real.exp (-z / 2) := Real.exp_pos _
  have hx1 : Real.exp (-z / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsq : Real.exp (-z) = Real.exp (-z / 2) * Real.exp (-z / 2) := by
    rw [← Real.exp_add]
    ring_nf
  have hsqrt : Real.sqrt (Real.exp (-z)) = Real.exp (-z / 2) := by
    rw [hsq, Real.sqrt_mul_self hx0.le]
  have hK : Real.artanh (Real.exp (-z / 2)) =
      1 / 2 * (Real.log (1 + Real.exp (-z / 2)) - Real.log (1 - Real.exp (-z / 2))) := by
    rw [Real.artanh_eq_half_log ⟨by linarith, hx1.le⟩, Real.log_div (by linarith) (by linarith)]
  have hlog : Real.log (1 - Real.exp (-z)) =
      Real.log (1 - Real.exp (-z / 2)) + Real.log (1 + Real.exp (-z / 2)) := by
    rw [← Real.log_mul (by linarith) (by linarith), hsq]
    ring_nf
  unfold reducedPressure
  rw [hsqrt, hlog, hK]
  ring

/-- For `z > 0`, the pressure remainder `ψ(K) - 3K` at `K = artanh (exp (-z/2))` is at most
`z³/8`. -/
theorem isoPressure_sub_le_of_exp_neg {z : ℝ} (hz : 0 < z) :
    isoPressure (Real.artanh (Real.exp (-z / 2))) - 3 * Real.artanh (Real.exp (-z / 2)) ≤
      z ^ 3 / 8 := by
  have hx0 : 0 < Real.exp (-z / 2) := Real.exp_pos _
  have hx1 : Real.exp (-z / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hxz : 1 - Real.exp (-z / 2) ≤ z / 2 := by
    have := Real.add_one_le_exp (-z / 2)
    linarith
  have hK : Real.artanh (Real.exp (-z / 2)) =
      1 / 2 * (Real.log (1 + Real.exp (-z / 2)) - Real.log (1 - Real.exp (-z / 2))) := by
    rw [Real.artanh_eq_half_log ⟨by linarith, hx1.le⟩, Real.log_div (by linarith) (by linarith)]
  have hexp : Real.exp (-6 * Real.artanh (Real.exp (-z / 2))) =
      ((1 - Real.exp (-z / 2)) / (1 + Real.exp (-z / 2))) ^ 3 := by
    have h6 : -6 * Real.artanh (Real.exp (-z / 2)) = ((3 : ℕ) : ℝ) *
        Real.log ((1 - Real.exp (-z / 2)) / (1 + Real.exp (-z / 2))) := by
      rw [hK, Real.log_div (by linarith) (by linarith)]
      push_cast
      ring
    rw [h6, Real.exp_natCast_mul, Real.exp_log (div_pos (by linarith) (by linarith))]
  have hfrac : (1 - Real.exp (-z / 2)) / (1 + Real.exp (-z / 2)) ≤ z / 2 :=
    (div_le_self (by linarith) (by linarith)).trans hxz
  have hpow : ((1 - Real.exp (-z / 2)) / (1 + Real.exp (-z / 2))) ^ 3 ≤ (z / 2) ^ 3 :=
    pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hfrac 3
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < 1 + Real.exp (-6 * Real.artanh (Real.exp (-z / 2))) by positivity)
  have hup := isoPressure_le (Real.artanh (Real.exp (-z / 2)))
  rw [hexp] at hlog hup
  nlinarith

/-- **C48** (low-T discriminator, physical side): the low-temperature expansion of the physical
reduced free energy at `t → 1` has `z`-coefficient `-3/4`:
`p(e^{-z}) = 2 ln 2 - (3/4) z + o(z)`. -/
theorem reducedPressure_lowT_coefficient :
    Tendsto (fun z : ℝ ↦ (reducedPressure (Real.exp (-z)) - 2 * Real.log 2) / z)
      (𝓝[>] 0) (𝓝 (-3 / 4)) := by
  have hg : HasDerivAt (fun z : ℝ ↦ 3 * Real.log (1 + Real.exp (-z / 2))) (-3 / 4) 0 := by
    have h1 : HasDerivAt (fun z : ℝ ↦ -z / 2) (-1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.div_const 2
    have h4 := ((h1.exp.const_add 1).log (by positivity)).const_mul 3
    convert h4 using 1
    norm_num
  have hmain := hg.tendsto_slope_zero_right
  have hup : Tendsto (fun z : ℝ ↦ z ^ 2 / 8) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun z : ℝ ↦ z ^ 2 / 8) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2 / 8)) :=
      ((continuous_pow 2).div_const 8).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hrem : Tendsto (fun z : ℝ ↦ (isoPressure (Real.artanh (Real.exp (-z / 2))) -
      3 * Real.artanh (Real.exp (-z / 2))) / z) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact div_nonneg (sub_nonneg.mpr (three_mul_le_isoPressure _)) hz.le
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [div_le_iff₀ hz]
      have := isoPressure_sub_le_of_exp_neg hz
      nlinarith
  have hsum := hrem.add hmain
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [reducedPressure_exp_neg_eq hz]
  simp only [zero_add, smul_eq_mul, neg_zero, zero_div, Real.exp_zero]
  have hz' : z ≠ 0 := hz.ne'
  field_simp
  norm_num

end Ising3D
