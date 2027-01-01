import Verification.Statements.PaperI.LowTemperatureAnalysis

noncomputable section

namespace Ising3D

/-! ## Anisotropic pressures and their derivatives

Return to high temperature for Theorem 2.1. Here `q` and `u` are squared
hyperbolic tangents. The four functions are the reduced and full pressures
and their respective exponentials.
-/

section
open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology
noncomputable section

/-- The reduced pressure `𝓕(q, u) = f(q, u, u)` of `eq:anisotropic-definitions` as a function,
the sum of the coefficientwise series. -/
def combR_anisoF (x : ℂ × ℂ) : ℂ :=
  ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) *
    (x.1 ^ m 0 * x.2 ^ (m 1 + m 2))

/-- The pressure `𝒫 = log 2 - ½ log(1 - q) - log(1 - u) + 𝓕` (principal logarithms). -/
def combR_anisoP (x : ℂ × ℂ) : ℂ :=
  (Real.log 2 : ℂ) - (1 / 2) * Complex.log (1 - x.1) - Complex.log (1 - x.2) + combR_anisoF x

/-- The normalised partition function per site `𝒢 = e^𝓕`. -/
def combR_anisoG (x : ℂ × ℂ) : ℂ := Complex.exp (combR_anisoF x)

/-- The partition function per site `𝒵 = e^𝒫 = 2𝒢/((1 - q)^{1/2}(1 - u))`. -/
def combR_anisoZ (x : ℂ × ℂ) : ℂ := Complex.exp (combR_anisoP x)

/-- The partial derivative `∂_q` in the first variable. -/
def combR_derivQ (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ := deriv (fun q ↦ G (q, x.2)) x.1

/-- The mixed jet `(u∂_u)^a ∂_q^b G` of a function of `(q, u)`. -/
def combR_jet (G : ℂ × ℂ → ℂ) (a b : ℕ) : ℂ × ℂ → ℂ :=
  lowTA_deltaU^[a] (combR_derivQ^[b] G)

/-- `G` satisfies an algebraic partial differential equation on the polydisc of radius `r`: a
nonzero polynomial with coefficients in `ℂ[q, u]` in the jets `(u∂_u)^a ∂_q^b G` vanishes at
every point of the polydisc. -/
def combR_ADE2On (G : ℂ × ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ P : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ lowTA_polydisc r,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun ab ↦ combR_jet G ab.1 ab.2 x) P = 0

end

end

end Ising3D
