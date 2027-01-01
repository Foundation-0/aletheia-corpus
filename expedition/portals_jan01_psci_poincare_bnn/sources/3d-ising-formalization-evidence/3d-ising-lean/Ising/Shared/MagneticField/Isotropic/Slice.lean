import Ising.Shared.MagneticField.Isotropic.Main
import Ising.Shared.LowTemperature.Expansion.CorSlice

/-!
# The isotropic model in a field: slices at a transcendental field value

For `μ₀ ∈ ℂ` the slice `f(μ₀, w) = Σ_m B_m(μ₀) w^m` is the formal reduced pressure of the
isotropic model at the fixed field value `e^{-2h} = μ₀`, as a series in `w = e^{-4K}`. For every
`μ₀` transcendental over `ℚ` it satisfies no algebraic differential equation over `ℂ(w)`
(`lowTC_evalSlice_not_ADE`, the finite-minor specialisation argument). The value `μ₀ = 1`, zero
field, is algebraic and is not covered.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The slice `f(μ₀, w) = Σ_m B_m(μ₀) w^m` of the formal reduced pressure at the field value
`e^{-2h} = μ₀`. -/
noncomputable def isoFld_slice (μ₀ : ℂ) : ℂ⟦X⟧ := lowTC_evalSlice isoFld_freeEnergy μ₀

/-- `[μ^a w^m] f = 0` for `a > m²` (a crude form of `27 a² ≤ m³`). -/
theorem isoFld_coeff_van (m a : ℕ) (ha : m ^ 2 < a) :
    MvPowerSeries.coeff (lowT_mono a m) isoFld_freeEnergy = 0 := by
  by_contra hne
  have h27 := (isoFld_coeff_law.1 a m hne).2
  have h1 : m ^ 3 ≤ (m ^ 2) ^ 2 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · calc m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm (by norm_num)
        _ = (m ^ 2) ^ 2 := by ring
  have h2 : (m ^ 2) ^ 2 < a ^ 2 := Nat.pow_lt_pow_left ha (by norm_num)
  omega

/-- **Transcendental field values.** For every `μ₀ ∈ ℂ` transcendental over `ℚ`, the slice
`f(μ₀, w)` satisfies no algebraic differential equation in `d/dw` over `ℂ(w)`. -/
theorem isoFld_slice_not_ADE (μ₀ : ℂ) (hμ : Transcendental ℚ μ₀) :
    ¬ SatisfiesADE (isoFld_slice μ₀) :=
  lowTC_evalSlice_not_ADE _ (fun m ↦ m ^ 2) isoFld_coeff_van isoFld_not_ADEu μ₀ hμ

/-- **Transcendental field values, Euler convention.** The same for `θ = w d/dw`. -/
theorem isoFld_slice_not_ADEEuler (μ₀ : ℂ) (hμ : Transcendental ℚ μ₀) :
    ¬ lowTC_SatisfiesADEEuler (isoFld_slice μ₀) :=
  lowTC_evalSlice_not_ADEEuler _ (fun m ↦ m ^ 2) isoFld_coeff_van isoFld_not_ADEu μ₀ hμ

end Ising3D
