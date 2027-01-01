import Ising.Shared.MagneticField.Planar.Coefficients
import Ising.Shared.LowTemperature.DifferentialEquations.DegreeArgument
import Ising.Shared.LowTemperature.Expansion.Onsager

/-!
# The two-dimensional Ising model in a magnetic field: no algebraic differential equation in the
temperature variable, and no closed form of Onsager type

The square-lattice model with coupling `K` and field `h`, in the variables `μ = e^{-2h}` and
`w = e^{-4K}`. The formal reduced pressure `f(μ, w) = lim L^{-2} log Ξ_L` is `Σ_m B_m(μ) w^m`
with `deg B_m = ⌊m²/4⌋` exactly: the largest area enclosed by a boundary of `2m` bonds. Hence `f`
satisfies no algebraic differential equation in `w` over `ℂ(μ, w)` and is not of Onsager type.

At zero field (`μ = 1`) the model has Onsager's closed form, and at the imaginary field
`h = iπ/2` (`μ = -1`) the closed form of Lee and Yang. Both are specialisations of `μ` to an
algebraic number, which these statements do not reach.
-/

open Filter Topology

namespace Ising3D

/-- `f` satisfies no algebraic differential equation in `w` (Euler derivative). -/
theorem planeFld_not_ADEu :
    ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) planeFld_freeEnergy) := by
  refine lowT_not_ADEu_of_degree _ (fun a m h ↦ planeFld_coeff_law.1 a m ?_) (fun m hm ↦ ?_)
  · intro h0
    apply h
    rw [MvPowerSeries.coeff_map, h0, map_zero]
  · rw [MvPowerSeries.coeff_map, planeFld_coeff_law.2 m hm]
    split_ifs <;> norm_num

/-- **The two-dimensional model in a field, formal form.** The coefficient limit exists; the
coefficient of `w^m` is a polynomial in `μ` of degree exactly `⌊m²/4⌋` (`m ≥ 2`); and `f`
satisfies no algebraic differential equation in `w` over `ℂ(μ, w)`, for the Euler derivative
`w ∂/∂w` or the ordinary derivative `∂/∂w`. -/
theorem planeFld_formal_main :
    (∀ e : Fin 2 →₀ ℕ, Tendsto
        (fun L : ℕ ↦ ((MvPowerSeries.coeff e (planeFld_logXi L) / (L : ℚ) ^ 2 : ℚ) : ℝ)) atTop
        (𝓝 ((MvPowerSeries.coeff e planeFld_freeEnergy : ℚ) : ℝ))) ∧
      (∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) planeFld_freeEnergy ≠ 0 →
        2 ≤ m ∧ a ≤ lowT_d m) ∧
      (∀ m : ℕ, 2 ≤ m → MvPowerSeries.coeff (lowT_mono (lowT_d m) m) planeFld_freeEnergy =
        if Even m then 1 else 2) ∧
      ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) planeFld_freeEnergy) ∧
      ¬ lowT_SatisfiesADEuOrd (MvPowerSeries.map (algebraMap ℚ ℂ) planeFld_freeEnergy) :=
  ⟨planeFld_coeff_tendsto, planeFld_coeff_law.1, planeFld_coeff_law.2, planeFld_not_ADEu,
    fun h ↦ planeFld_not_ADEu (lowT_ADEu_of_ADEuOrd _ h)⟩

/-- **No Onsager-type formula for the two-dimensional model in a field.** The formal reduced
pressure `f(μ, w)`, `μ = e^{-2h}`, `w = e^{-4K}`, is not of Onsager type. -/
theorem planeFld_not_onsagerType :
    ¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) planeFld_freeEnergy) := fun h ↦
  planeFld_not_ADEu (lowTO_ADEu_of_ode (onsager_ode_of_type h 1))

/-- **No Onsager-type formula in `e^{-h}, e^{-2K}`.** -/
theorem planeFld_not_onsagerType_sqrt :
    ¬ OnsagerType (onsager_sq (MvPowerSeries.map (algebraMap ℚ ℂ) planeFld_freeEnergy)) :=
  fun h ↦ planeFld_not_ADEu (lowTO_ADEu_of_ode (onsager_ode_of_sq 1 (onsager_ode_of_type h 1)))

end Ising3D
