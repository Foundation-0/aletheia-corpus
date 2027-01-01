import Ising.Shared.DifferentialEquations.Linear.ConstCoeffReduction
import Ising.Shared.DifferentialEquations.Linear.ConstCoeffPolynomial
import Ising.Shared.Isotropic.Coupling.EnergyNotPolynomial

/-!
# The pressure series satisfies no linear ODE in `K` with polynomial coefficients (formal form)
-/

open scoped Polynomial

namespace Ising3D

/-- **Formal core of Theorem D9.** With `κ = artanh x`, `θ = (1 - x²) d/dx` and `Ψ = ln 2 + Y₀`:
there are no polynomials `a_i` (not all zero) and `b` with `Σ_i a_i(κ) θ^i Ψ = b(κ)`. -/
theorem no_formal_ode_in_K (a : ℕ →₀ ℂ[X]) (ha : a ≠ 0) (b : ℂ[X]) :
    (a.sum fun i c ↦ Polynomial.aeval artanhSeriesC c *
        (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC) ≠
      Polynomial.aeval artanhSeriesC b := by
  intro h
  obtain ⟨Q, β, hQ, hQE⟩ := const_coeff_reduction a ha b h
  obtain ⟨M, H, hH⟩ := exists_polynomial_of_const_coeff_ode Q hQ β hQE
  exact energySeriesX_mul_ne_polynomial M H hH

end Ising3D
