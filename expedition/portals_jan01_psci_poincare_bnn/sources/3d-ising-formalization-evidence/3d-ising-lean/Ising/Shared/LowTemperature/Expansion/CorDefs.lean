import Ising.Shared.LowTemperature.Expansion.Definitions
import Ising.Shared.Anisotropic.Reduction.Descent

/-!
# The low-temperature obstruction: definitions for the corollaries (`LT-THERMODYNAMIC-COROLLARIES`,
`LT-TRANSCENDENTAL-SLICES`)

* `lowTC_partition`: the formal normalized partition function per site `G = exp f ∈ ℚ⟦q, u⟧`,
  the formal exponential of the formal reduced pressure `f = lowT_freeEnergy` (well defined since
  `f` has no constant term).
* `lowTC_evalSlice G q₀`: the one-variable series `u ↦ G(q₀, u)` obtained by evaluating the
  `q`-series coefficient of every `uᵐ` at `q₀ ∈ ℂ` (a finite sum whenever these coefficients are
  polynomials in `q`); `lowTC_slice q₀ = f(q₀, u) = Σ_m a_m(q₀) uᵐ`.
* `lowTC_SatisfiesADEEuler`: a one-variable algebraic differential equation over `ℂ(u)` in the
  Euler derivative `θ = u d/du` (the library's `SatisfiesADE` uses `d/du`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The formal normalized partition function per site `G = exp f = Σ_{k ≥ 0} f^k / k!`. -/
noncomputable def lowTC_partition : MvPowerSeries (Fin 2) ℚ :=
  (PowerSeries.exp ℚ).subst lowT_freeEnergy

/-- The coefficientwise evaluation `u ↦ G(q₀, u)`: the coefficient of `uᵐ` is
`Σ_a [q^a uᵐ] G · q₀^a` (an infinite sum in general; finite when `[uᵐ] G` is a polynomial in
`q`). -/
noncomputable def lowTC_evalSlice (G : MvPowerSeries (Fin 2) ℚ) (q₀ : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m ↦ ∑' a : ℕ,
    ((MvPowerSeries.coeff (lowT_mono a m) G : ℚ) : ℂ) * q₀ ^ a

/-- The slice `f_{q₀}(u) = Σ_m a_m(q₀) uᵐ` of the formal reduced pressure at `q = q₀`, where
`a_m(q) = Σ_a [q^a uᵐ] f · q^a`. -/
noncomputable def lowTC_slice (q₀ : ℂ) : ℂ⟦X⟧ :=
  lowTC_evalSlice lowT_freeEnergy q₀

/-- `G(u)` satisfies an algebraic differential equation over `ℂ(u)` in the Euler derivative
`θ = u d/du`: a nonzero polynomial with coefficients in `ℂ[u]` vanishes on `G, θG, θ²G, …`. -/
def lowTC_SatisfiesADEEuler (G : ℂ⟦X⟧) : Prop :=
  ∃ P : MvPolynomial ℕ ℂ[X], P ≠ 0 ∧
    MvPolynomial.aeval (fun k ↦ spread_iterTheta k G) P = 0

end Ising3D
