import Ising.Shared.LowTemperature.Extensions.OneVar

/-!
# The low-temperature obstruction, supplements: corollary `lt:cor:slices`, analytic form

For `|q₀| < ρ` the function `u ↦ F(q₀, u)` is the sum of the slice series
`lowTC_slice q₀ = Σ_m a_m(q₀) u^m` on `|u| < ρ`, and `u ↦ exp F(q₀, u)` that of the
coefficientwise evaluation of `exp f` (`lowTX_DS1_slice`). An algebraic differential equation
over `ℂ(u)` for `u ↦ F(q₀, u)` on a disc then holds for the slice series formally
(`lowTX_aeval_eq_zero_of_onDisc`), which is excluded for transcendental `q₀` by
`lowTC_slice_not_ADE` and `lowTC_slice_not_ADEEuler`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- `u ↦ F(q₀, u)` is the sum of the slice series on `|u| < ρ`. -/
theorem lowTX_DS1_sliceF {q₀ : ℂ} (hq : ‖q₀‖ < lowTA_rho) :
    lowTX_DS1 (lowTC_slice q₀) (fun v ↦ lowTA_F (q₀, v)) lowTA_rho :=
  lowTX_DS1_slice lowTA_DSOn_F hq

/-- `u ↦ exp F(q₀, u)` is the sum of the slice of `exp f` on `|u| < ρ`. -/
theorem lowTX_DS1_slicePartition {q₀ : ℂ} (hq : ‖q₀‖ < lowTA_rho) :
    lowTX_DS1 (lowTC_evalSlice lowTC_partition q₀) (fun v ↦ Complex.exp (lowTA_F (q₀, v)))
      lowTA_rho :=
  lowTX_DS1_slice lowTX_DSOn_partition hq

/-- **Convergent slices.** For `|q₀|, |u| < ρ`, `F(q₀, u) = Σ_m a_m(q₀) u^m`. -/
theorem lowTX_hasSum_slice (q₀ v : ℂ) (hq : ‖q₀‖ < lowTA_rho) (hv : ‖v‖ < lowTA_rho) :
    HasSum (fun m : ℕ ↦ PowerSeries.coeff m (lowTC_slice q₀) * v ^ m) (lowTA_F (q₀, v)) :=
  (lowTX_DS1_sliceF hq v hv).2

/-- Analytic-to-formal transfer for the Euler derivative in one variable. -/
theorem lowTX_ADEEuler_of_onDisc {ψ : ℂ⟦X⟧} {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : lowTX_DS1 ψ g r) (hA : lowTX_ADEEulerOnDisc g r) : lowTC_SatisfiesADEEuler ψ := by
  obtain ⟨P, hP0, hP⟩ := hA
  exact ⟨P, hP0, lowTX_aeval_eq_zero_of_onDisc hr (lowTX_DS1_iterTheta h hr) P hP⟩

/-- Analytic-to-formal transfer for the ordinary derivative in one variable. -/
theorem lowTX_ADE_of_onDisc {ψ : ℂ⟦X⟧} {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : lowTX_DS1 ψ g r) (hA : lowTX_ADEOnDisc g r) : SatisfiesADE ψ := by
  obtain ⟨P, hP0, hP⟩ := hA
  exact ⟨P, hP0, lowTX_aeval_eq_zero_of_onDisc hr (lowTX_DS1_iterDeriv h hr) P hP⟩

/-- **Transcendental slices, analytic form.** -/
theorem lowTX_slice_not_ADEOnDisc (q₀ : ℂ) (hq : ‖q₀‖ < lowTA_rho) (htr : Transcendental ℚ q₀)
    (r : ℝ) (hr : 0 < r) (hrρ : r ≤ lowTA_rho) :
    ¬ lowTX_ADEOnDisc (fun v ↦ lowTA_F (q₀, v)) r ∧
      ¬ lowTX_ADEEulerOnDisc (fun v ↦ lowTA_F (q₀, v)) r :=
  ⟨fun h ↦ lowTC_slice_not_ADE q₀ htr
      (lowTX_ADE_of_onDisc hr (lowTX_DS1_mono (lowTX_DS1_sliceF hq) hrρ) h),
    fun h ↦ lowTC_slice_not_ADEEuler q₀ htr
      (lowTX_ADEEuler_of_onDisc hr (lowTX_DS1_mono (lowTX_DS1_sliceF hq) hrρ) h)⟩

end Ising3D
