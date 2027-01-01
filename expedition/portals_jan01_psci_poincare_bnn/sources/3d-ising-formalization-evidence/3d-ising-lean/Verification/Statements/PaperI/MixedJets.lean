import Verification.Statements.PaperI.EqualTransverse

noncomputable section

namespace Ising3D

/-! ## Transverse coefficients and mixed jets

A slice `R_{j,k}` fixes the two transverse powers separately. Their sum
over `j + k = n` is `T_n`. Theorem 2.1 uses mixed derivatives, while
Corollary 2.2 fixes `q` and only differentiates the remaining variable.
-/

section
open scoped PowerSeries Polynomial
noncomputable section

/-- The germ `F^ρ(q, u) = f(q, u, ρ u)` on the plane `z² = ρ y²`. -/
def transverseRatio (ρ : ℚ) : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.subst
    (![MvPowerSeries.X 0, MvPowerSeries.X 1, MvPowerSeries.C ρ * MvPowerSeries.X 1] :
      Fin 3 → MvPowerSeries (Fin 2) ℚ) htFreeEnergy

/-- Exponents of the longitudinal variable and the two transverse variables. -/
def expo (a j k : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, j, k]

/-- Extract the coefficient of `v^j w^k` as a series in the longitudinal variable. -/
def slice (Δ : MvPowerSeries (Fin 3) ℚ) (j k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun a ↦ MvPowerSeries.coeff (expo a j k) Δ

/-- `T_n(q) = Σ_{j+k=n} R_{j,k}(q)`: the coefficient of `u^n` in `F(q, u) = Σ_n T_n(q) u^n`. -/
def transverseCoeff (n : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun a ↦ MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a, n]) equalTransverse

/-- `G` satisfies an algebraic differential equation over `ℂ(t)`: a nonzero polynomial `P` with
coefficients in `ℂ[t]` (equivalently in `ℂ(t)`) has `P(G, G', G'', …) = 0`. -/
def SatisfiesADE (G : ℂ⟦X⟧) : Prop :=
  ∃ P : MvPolynomial ℕ ℂ[X], P ≠ 0 ∧
    MvPolynomial.aeval (fun k ↦ iterDeriv k G) P = 0

/-- The jet `δ^a ∂_q^b G` of a two-variable series, with `δ = u ∂_u`. -/
def mixedJet (G : MvPowerSeries (Fin 2) ℂ) (a b : ℕ) : MvPowerSeries (Fin 2) ℂ :=
  (fun H ↦ MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 H)^[a] ((⇑(MvPowerSeries.pderiv 0))^[b] G)

end

end

end Ising3D
