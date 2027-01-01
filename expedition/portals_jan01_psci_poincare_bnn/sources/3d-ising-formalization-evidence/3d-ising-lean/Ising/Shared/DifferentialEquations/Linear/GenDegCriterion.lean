import Ising.Shared.DifferentialEquations.Linear.GenDegBound
import Ising.Shared.LowTemperature.Expansion.Onsager
import Ising.Shared.LowTemperature.Expansion.CorSlice

/-!
# A general criterion: superlinear degrees exclude differential equations and closed forms

Let `G = Σ_m a_m(q) u^m` with `a_m ∈ ℂ[q]`. If the degrees `deg a_m` are not bounded by a linear
function of `m`, then `G` satisfies no algebraic differential equation in `u` over `ℂ(q, u)`
(`genDeg_not_ADEu_of_superlinear`, from the linear degree bound `genDeg_linear_bound`), hence is
not of Onsager type (`genDeg_not_onsagerType_of_superlinear`), and for rational coefficients its
slices at transcendental `q₀` satisfy no algebraic differential equation over `ℂ(u)`
(`genDeg_slice_not_ADE`).

The criterion does not mention a model. It applies whenever `q` marks a quantity of a
configuration (a volume, an area) that an isoperimetric inequality bounds by a superlinear
function of the quantity marked by `u` (a surface area, a perimeter), and the extremal
configurations are not cancelled: the low-temperature series of `LowTFormalMain`, the model in
a field of `IsoFldMain`, and its two-dimensional analogue of `PlaneFldMain` are instances.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- **Superlinear degrees exclude differential equations.** If `G = Σ_m a_m(q) u^m` has
polynomial coefficients and for every `A` some monomial `q^a u^m` of `G` has `a > A (m + 1)`,
then `G` satisfies no algebraic differential equation in `u` over `ℂ(q, u)`. -/
theorem genDeg_not_ADEu_of_superlinear (G : MvPowerSeries (Fin 2) ℂ)
    (hpoly : ∀ m : ℕ, ∃ D : ℕ, ∀ a : ℕ, D < a → MvPowerSeries.coeff (lowT_mono a m) G = 0)
    (hsup : ∀ A : ℕ, ∃ a m : ℕ, A * (m + 1) < a ∧
      MvPowerSeries.coeff (lowT_mono a m) G ≠ 0) :
    ¬ lowT_SatisfiesADEu G := by
  intro hADE
  obtain ⟨A, A₀, hb⟩ := genDeg_linear_bound G hpoly hADE
  obtain ⟨a, m, ha, hne⟩ := hsup (max A A₀)
  have h1 := hb a m hne
  have hA : A * m ≤ max A A₀ * m := Nat.mul_le_mul_right m (le_max_left _ _)
  have hA0 : A₀ ≤ max A A₀ := le_max_right _ _
  have h2 : max A A₀ * (m + 1) = max A A₀ * m + max A A₀ := by ring
  omega

/-- **Superlinear degrees exclude closed forms of Onsager type.** -/
theorem genDeg_not_onsagerType_of_superlinear (G : MvPowerSeries (Fin 2) ℂ)
    (hpoly : ∀ m : ℕ, ∃ D : ℕ, ∀ a : ℕ, D < a → MvPowerSeries.coeff (lowT_mono a m) G = 0)
    (hsup : ∀ A : ℕ, ∃ a m : ℕ, A * (m + 1) < a ∧
      MvPowerSeries.coeff (lowT_mono a m) G ≠ 0) :
    ¬ OnsagerType G := fun h ↦
  genDeg_not_ADEu_of_superlinear G hpoly hsup (lowTO_ADEu_of_ode (onsager_ode_of_type h 1))

/-- The hypotheses of the criterion pass from rational to complex coefficients. -/
theorem genDeg_map_hyp (G : MvPowerSeries (Fin 2) ℚ) (D : ℕ → ℕ)
    (hD : ∀ m a : ℕ, D m < a → MvPowerSeries.coeff (lowT_mono a m) G = 0)
    (hsup : ∀ A : ℕ, ∃ a m : ℕ, A * (m + 1) < a ∧
      MvPowerSeries.coeff (lowT_mono a m) G ≠ 0) :
    ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) G) := by
  refine genDeg_not_ADEu_of_superlinear _ (fun m ↦ ⟨D m, fun a ha ↦ ?_⟩) (fun A ↦ ?_)
  · rw [MvPowerSeries.coeff_map, hD m a ha, map_zero]
  · obtain ⟨a, m, ha, hne⟩ := hsup A
    refine ⟨a, m, ha, fun h0 ↦ hne ?_⟩
    rw [MvPowerSeries.coeff_map] at h0
    exact (algebraMap ℚ ℂ).injective (by rw [h0, map_zero])

/-- **Slices at transcendental parameters.** For `G ∈ ℚ[q][[u]]` with superlinear degrees and
`q₀ ∈ ℂ` transcendental over `ℚ`, the series `G(q₀, u)` satisfies no algebraic differential
equation over `ℂ(u)`. -/
theorem genDeg_slice_not_ADE (G : MvPowerSeries (Fin 2) ℚ) (D : ℕ → ℕ)
    (hD : ∀ m a : ℕ, D m < a → MvPowerSeries.coeff (lowT_mono a m) G = 0)
    (hsup : ∀ A : ℕ, ∃ a m : ℕ, A * (m + 1) < a ∧
      MvPowerSeries.coeff (lowT_mono a m) G ≠ 0)
    (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) : ¬ SatisfiesADE (lowTC_evalSlice G q₀) :=
  lowTC_evalSlice_not_ADE G D hD (genDeg_map_hyp G D hD hsup) q₀ hq₀

end Ising3D
