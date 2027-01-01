import Ising.Shared.Isotropic.Coupling.KDerivativeBridge
import Ising.Shared.DifferentialEquations.Linear.NoFormalODE

/-!
# The 3D Ising pressure is not D-finite in the coupling `K` (Theorem D9, C17)
-/

open scoped Polynomial Topology

namespace Ising3D

/-- **Theorem D9 (C17 of `Challenge_full.lean`).** The physical zero-field pressure `ψ(K)` of the
simple-cubic Ising model is not D-finite in `K`: no nonzero linear differential operator
`Σ_i a_i(K) (d/dK)^i` with polynomial coefficients, homogeneous or with a polynomial right-hand
side `b`, annihilates the germ of `ψ` at `K = 0⁺`. -/
theorem isoPressure_not_dfinite (a : ℕ →₀ ℂ[X]) (ha : a ≠ 0) (b : ℂ[X]) :
    ¬ ∀ᶠ K : ℝ in 𝓝[>] 0,
      (a.sum fun i c ↦ c.eval (K : ℂ) * ((iteratedDeriv i isoPressure K : ℝ) : ℂ)) =
        b.eval (K : ℂ) :=
  fun h ↦ no_formal_ode_in_K a ha b (formal_ode_of_isoPressure_ode a b h)

end Ising3D
