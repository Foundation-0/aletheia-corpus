import Ising.Shared.LowTemperature.DifferentialEquations.Main
import Ising.Shared.LowTemperature.DifferentialEquations.Euler

/-!
# The low-temperature obstruction: the differential lemma (`LT-MINIMAL-RELATION` through
`LT-DEGREE-CONTRADICTION`, `LT-EULER-ORDINARY`)

If `g = Σ_{n ≥ 2} b_n(q) uⁿ` with `deg_q b_n = d(n)` for every `n ≥ 2`, then `g` satisfies no
algebraic differential equation in `u` over `ℂ(q, u)`. Take a relation of least total jet degree;
linearise along the gradient at the jet of `g`, with lowest `u`-order `h` and leading
linear-form `L(q, T)`; for large `N` the truncation identity
`L(q, N) b_N(q) = -[u^{N+h}] P(H_N, δH_N, …)` compares a left side of `q`-degree `b + d(N)` with a
right side of degree at most `B + d(N-1) + d(h+1)` (capped convexity), impossible since
`d(N) - d(N-1) = ⌊N/2⌋ → ∞`.

Proofs: `LowTDiffBound.lean` (degree count), `LowTDiffLin.lean` (truncation identity, leading
degree), `LowTDiffMain.lean` (assembly), `LowTDiffEuler.lean` (derivative conventions).
-/

namespace Ising3D

/-- **The differential lemma.** A series `G(q, u)` whose `uⁿ`-coefficients vanish for `n < 2`, are
polynomials of `q`-degree at most `d(n)`, and have nonzero `q^{d(n)}` coefficient for `n ≥ 2`,
satisfies no algebraic differential equation in `u` over `ℂ(q, u)`. -/
theorem lowT_not_ADEu_of_degree (G : MvPowerSeries (Fin 2) ℂ)
    (hvan : ∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) G ≠ 0 → 2 ≤ m ∧ a ≤ lowT_d m)
    (htop : ∀ m : ℕ, 2 ≤ m → MvPowerSeries.coeff (lowT_mono (lowT_d m) m) G ≠ 0) :
    ¬ lowT_SatisfiesADEu G :=
  lowTD_not_ADEu G hvan htop

/-- **Derivative conventions.** An algebraic differential equation in the ordinary derivative
`∂/∂u` gives one in the Euler derivative `δ = u ∂/∂u` (`∂^j = u^{-j} δ(δ-1)⋯(δ-j+1)`). -/
theorem lowT_ADEu_of_ADEuOrd (G : MvPowerSeries (Fin 2) ℂ) (h : lowT_SatisfiesADEuOrd G) :
    lowT_SatisfiesADEu G :=
  lowTD_ADEu_of_ADEuOrd G h

end Ising3D
