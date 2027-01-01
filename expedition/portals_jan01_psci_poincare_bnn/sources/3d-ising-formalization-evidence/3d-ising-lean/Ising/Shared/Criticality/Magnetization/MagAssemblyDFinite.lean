import Ising.Shared.Criticality.Susceptibility.GermFormal

/-!
# From a differential equation on `(0, δ)` for a function to D-finiteness of a Taylor series

Statement C34 expresses D-finiteness of the magnetization as a differential equation
`Σ_i a_i(u) M^{(i)}(u) = 0` on `(0, u_c)` for the function `M = magnetizationOfActivity`, with
`iteratedDeriv` and a non-zero operator `a : ℕ →₀ ℂ[X]`. The magnetization agrees on the open
interval `(0, u_c)` with a function `g` analytic at `0`; two functions that agree on an open set
have the same iterated derivatives there, so `g` satisfies the same equation, and
`suscGerm_formal_of_ode` transfers it to the Taylor series of `g` at `0`.

`magAssembly_isDFinite_of_ode` is this passage for an arbitrary rational power series `P`, an
arbitrary function `f` and an arbitrary interval `(0, δ)`.
-/

open scoped Polynomial Topology

open Filter

namespace Ising3D

/-- The complexification of a rational power series, written with the real casts of its
coefficients. -/
theorem magAssembly_map_eq (P : PowerSeries ℚ) :
    PowerSeries.map (algebraMap ℚ ℂ) P =
      PowerSeries.mk fun n ↦ ((((PowerSeries.coeff n P : ℚ) : ℝ)) : ℂ) := by
  ext n
  simp [PowerSeries.coeff_map]

/-- **D-finiteness of the germ from a differential equation for the function.** Let
`P ∈ ℚ⟦X⟧` be the Taylor series at `0` of `g`, let `g = f` on `(0, δ)`, `δ > 0`, and let a
non-zero operator `a` with coefficients in `ℂ[X]` satisfy `Σ_i a_i(u) f^{(i)}(u) = 0` on
`(0, δ)`. Then `P` is D-finite (annihilated by the same operator). -/
theorem magAssembly_isDFinite_of_ode (P : PowerSeries ℚ) (g f : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hgerm : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ ((PowerSeries.coeff n P : ℚ) : ℝ)) 0)
    (hgf : ∀ u ∈ Set.Ioo 0 δ, g u = f u)
    (hD : ∃ a : ℕ →₀ ℂ[X], a ≠ 0 ∧ ∀ u ∈ Set.Ioo 0 δ,
      (a.sum fun i c ↦ c.eval (u : ℂ) * ((iteratedDeriv i f u : ℝ) : ℂ)) = 0) :
    IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) P) := by
  obtain ⟨a, ha0, ha⟩ := hD
  refine ⟨a, ha0, ?_⟩
  rw [magAssembly_map_eq]
  refine suscGerm_formal_of_ode g _ hgerm a δ hδ fun u hu ↦ ?_
  have heq : g =ᶠ[𝓝 u] f := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with y hy using hgf y hy
  rw [← ha u hu]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [heq.iteratedDeriv_eq i]

end Ising3D
