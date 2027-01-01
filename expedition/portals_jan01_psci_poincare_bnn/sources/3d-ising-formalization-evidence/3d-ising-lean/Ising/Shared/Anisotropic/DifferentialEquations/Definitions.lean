import Ising.Shared.Anisotropic.Rays.Definitions

/-!
# Definitions for the algebraic-differential statements

Verbatim copies of the definitions of `Challenge_full.lean` used by statements C23–C28 and C36:
the plane germ `F^ρ`, the transverse coefficients `T_n`, algebraic differential equations in one
and two variables, and the elementary part on the plane `u = v`.
-/

open scoped PowerSeries Polynomial

namespace Ising3D

noncomputable section

/-- The germ `F^ρ(q, u) = f(q, u, ρ u)` on the plane `z² = ρ y²`. -/
def transverseRatio (ρ : ℚ) : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.subst
    (![MvPowerSeries.X 0, MvPowerSeries.X 1, MvPowerSeries.C ρ * MvPowerSeries.X 1] :
      Fin 3 → MvPowerSeries (Fin 2) ℚ) htFreeEnergy

/-- `T_n(q) = Σ_{j+k=n} R_{j,k}(q)`: the coefficient of `u^n` in `F(q, u) = Σ_n T_n(q) u^n`. -/
def transverseCoeff (n : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun a ↦ MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a, n]) equalTransverse

/-- `G` satisfies an algebraic differential equation over `ℂ(t)`: a nonzero polynomial `P` with
coefficients in `ℂ[t]` (equivalently in `ℂ(t)`) has `P(G, G', G'', …) = 0`. -/
def SatisfiesADE (G : ℂ⟦X⟧) : Prop :=
  ∃ P : MvPolynomial ℕ ℂ[X], P ≠ 0 ∧
    MvPolynomial.aeval (fun k ↦ iterDeriv k G) P = 0

/-- An algebraic differential equation of complexity at most `d` for `G`: order at most `d`,
total degree in the jet variables at most `d`, and coefficients of degree at most `d` in `t`. -/
def SatisfiesADEOfComplexity (d : ℕ) (G : ℂ⟦X⟧) : Prop :=
  ∃ P : MvPolynomial ℕ ℂ[X], P ≠ 0 ∧ (∀ k ∈ P.vars, k ≤ d) ∧ P.totalDegree ≤ d ∧
    (∀ m, (P.coeff m).natDegree ≤ d) ∧
    MvPolynomial.aeval (fun k ↦ iterDeriv k G) P = 0

/-- The jet `δ^a ∂_q^b G` of a two-variable series, with `δ = u ∂_u`. -/
def mixedJet (G : MvPowerSeries (Fin 2) ℂ) (a b : ℕ) : MvPowerSeries (Fin 2) ℂ :=
  (fun H ↦ MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 H)^[a] ((⇑(MvPowerSeries.pderiv 0))^[b] G)

/-- `G(q, u)` satisfies an algebraic differential equation over `ℂ(q, u)`: a nonzero polynomial
`P` with coefficients in `ℂ[q, u]` (equivalently in `ℂ(q, u)`) vanishes on the jets
`δ^a ∂_q^b G`. -/
def SatisfiesADE₂ (G : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∃ P : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧
    MvPolynomial.aeval (fun ab : ℕ × ℕ ↦ mixedJet G ab.1 ab.2) P = 0

/-- The elementary part `h₀ = ln 2 - ½ ln(1 - q) - ln(1 - u)` on the plane `u = v`. -/
def elementaryPart₂ : MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.C (Real.log 2 : ℂ) -
    (1 / 2 : ℂ) • (PowerSeries.log ℂ).subst (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ)) -
    (PowerSeries.log ℂ).subst (-(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ))

end

end Ising3D
