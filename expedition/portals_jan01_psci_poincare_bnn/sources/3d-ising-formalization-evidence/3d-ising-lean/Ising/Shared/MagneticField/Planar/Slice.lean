import Ising.Shared.MagneticField.Planar.Main
import Ising.Shared.LowTemperature.Expansion.CorSlice

/-!
# The two-dimensional model in a field: slices at a transcendental field value

For `μ₀ ∈ ℂ` the slice `f(μ₀, w) = Σ_m B_m(μ₀) w^m` is the formal reduced pressure of the
square-lattice model at the fixed field value `e^{-2h} = μ₀`, as a series in `w = e^{-4K}`. For
every `μ₀` transcendental over `ℚ` it satisfies no algebraic differential equation over `ℂ(w)`.
The two field values at which the model has a closed form, `μ₀ = 1` (Onsager) and `μ₀ = -1`
(Lee and Yang), are algebraic.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The slice `f(μ₀, w) = Σ_m B_m(μ₀) w^m` of the formal reduced pressure of the square-lattice
model at the field value `e^{-2h} = μ₀`. -/
noncomputable def planeFld_slice (μ₀ : ℂ) : ℂ⟦X⟧ := lowTC_evalSlice planeFld_freeEnergy μ₀

/-- `[μ^a w^m] f = 0` for `a > ⌊m²/4⌋`. -/
theorem planeFld_coeff_van (m a : ℕ) (ha : lowT_d m < a) :
    MvPowerSeries.coeff (lowT_mono a m) planeFld_freeEnergy = 0 := by
  by_contra hne
  have := (planeFld_coeff_law.1 a m hne).2
  omega

/-- **Transcendental field values.** For every `μ₀ ∈ ℂ` transcendental over `ℚ`, the slice
`f(μ₀, w)` satisfies no algebraic differential equation in `d/dw` over `ℂ(w)`. -/
theorem planeFld_slice_not_ADE (μ₀ : ℂ) (hμ : Transcendental ℚ μ₀) :
    ¬ SatisfiesADE (planeFld_slice μ₀) :=
  lowTC_evalSlice_not_ADE _ lowT_d planeFld_coeff_van planeFld_not_ADEu μ₀ hμ

/-- **Transcendental field values, Euler convention.** The same for `θ = w d/dw`. -/
theorem planeFld_slice_not_ADEEuler (μ₀ : ℂ) (hμ : Transcendental ℚ μ₀) :
    ¬ lowTC_SatisfiesADEEuler (planeFld_slice μ₀) :=
  lowTC_evalSlice_not_ADEEuler _ lowT_d planeFld_coeff_van planeFld_not_ADEu μ₀ hμ

end Ising3D
