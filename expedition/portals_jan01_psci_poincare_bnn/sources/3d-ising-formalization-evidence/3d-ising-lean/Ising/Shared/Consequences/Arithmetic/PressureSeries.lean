import Ising.Shared.Pressure.Convergence.AnisoPressureSeries
import Ising.Shared.Consequences.Correlations.Corollaries

/-!
# The pressure as the sum of the high-temperature series: statement C5 of `Challenge_full.lean`
-/

namespace Ising3D

/-- **C5** (§0, "`ψ = h₀ + f` on the convergence domain"): for couplings `K_i ≥ 0` whose
`t_i = tanh² K_i` lie in `D₁` or one of its `S₃` images,
`ψ = ln 2 - ½ Σ_i ln(1 - t_i) + f(t_x, t_y, t_z)`; and in the isotropic case with `t ≤ 1/144`,
`ψ(K) = ln 2 - (3/2) ln(1 - t) + p(t)`. -/
theorem pressure_eq_elementary_add_htFreeEnergy :
    (∀ (σ : Equiv.Perm (Fin 3)) (K : Fin 3 → ℝ), (∀ i, 0 ≤ K i) →
      Real.tanh (K (σ 0)) ^ 2 ≤ 4 / 9 → Real.tanh (K (σ 1)) ^ 2 ≤ 1 / 1600 →
      Real.tanh (K (σ 2)) ^ 2 ≤ 1 / 5625 →
      pressure K 0 = Real.log 2 - 1 / 2 * ∑ i, Real.log (1 - Real.tanh (K i) ^ 2) +
        ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ) *
          ∏ i, (Real.tanh (K i) ^ 2) ^ m i) ∧
    ∀ K : ℝ, 0 ≤ K → Real.tanh K ^ 2 ≤ 1 / 144 →
      isoPressure K = Real.log 2 - 3 / 2 * Real.log (1 - Real.tanh K ^ 2) +
        ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * (Real.tanh K ^ 2) ^ n :=
  ⟨fun σ K _ h₀ h₁ h₂ ↦ pressure_eq_elementary_add_series_aniso σ K h₀ h₁ h₂,
    fun K hK ht ↦ isoPressure_eq_elementary_add_series K hK ht⟩

end Ising3D
