import Ising.Shared.LowTemperature.Expansion.Normalize
import Ising.Shared.LowTemperature.Expansion.Coeff
import Ising.Shared.LowTemperature.DifferentialEquations.DegreeArgument

/-!
# The low-temperature obstruction: the formal endpoint (`LT-FORMAL-MAIN`)

The formal reduced pressure `f(q, u)` of the plus-boundary Ising model on `ℤ³` with
`K_y = K_z`, `q = e^{-4K_x}`, `u = e^{-4K_⊥}`: the coefficient limit exists, `f` has the exact
coefficient law, and `f` satisfies no algebraic differential equation in `u` over `ℂ(q, u)`, for
either derivative convention.
-/

open Filter Topology

namespace Ising3D

/-- **Formal low-temperature obstruction.** -/
theorem lowT_formal_main :
    (∀ e : Fin 2 →₀ ℕ, Tendsto
        (fun L : ℕ ↦ ((MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ)) atTop
        (𝓝 ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℝ))) ∧
      (∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) lowT_freeEnergy ≠ 0 →
        2 ≤ m ∧ a ≤ lowT_d m) ∧
      (∀ m : ℕ, 2 ≤ m → MvPowerSeries.coeff (lowT_mono (lowT_d m) m) lowT_freeEnergy =
        if Even m then 1 else 2) ∧
      ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) ∧
      ¬ lowT_SatisfiesADEuOrd (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) := by
  have hND : ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) := by
    refine lowT_not_ADEu_of_degree _ (fun a m h ↦ lowT_coeff_law.1 a m ?_) (fun m hm ↦ ?_)
    · intro h0
      apply h
      rw [MvPowerSeries.coeff_map, h0, map_zero]
    · rw [MvPowerSeries.coeff_map, lowT_coeff_law.2 m hm]
      split_ifs <;> norm_num
  exact ⟨lowT_coeff_tendsto, lowT_coeff_law.1, lowT_coeff_law.2, hND,
    fun h ↦ hND (lowT_ADEu_of_ADEuOrd _ h)⟩

end Ising3D
