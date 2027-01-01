import Ising.Shared.Foundations.PressureSeries
import Ising.Shared.DifferentialEquations.Linear.IP0Complex
import Ising.Shared.Arithmetic.Integrality.EulerIntegral
import Ising.Shared.Lattice.Series.LowOrder

/-!
# Every differential operator annihilating the 3D Ising series `p(t)` kills the constants
-/

open scoped Polynomial

namespace Ising3D

/-- If `Σ_i a_i(t) p^{(i)}(t) = 0` for the isotropic 3D Ising series `p` and polynomials
`a_i ∈ ℂ[t]`, then `a_0 = 0`. Hence a minimal annihilating operator of `p`, if one exists,
factors as `M ∘ d/dt`. -/
theorem isotropicSeries_annihilator_coeff_zero (a : ℕ →₀ ℂ[X])
    (ha : (a.sum fun i c ↦
      c • iterDeriv i (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) = 0) :
    a 0 = 0 := by
  obtain ⟨E, hE, h⟩ := exp_isotropicSeries_integral
  exact annihilator_coeff_zero_complex isotropicSeries constantCoeff_isotropicSeries
    isotropicSeries_ne_zero E hE h a ha

end Ising3D
