import Verification.Statements.PaperI.LowTemperatureAnalysis

noncomputable section

namespace Ising3D

/-! ## Ordinary transverse derivatives on a domain

Corollary 3.2 uses `NoTransverseODE` to group four exclusions. For each of
the Euler and ordinary derivatives it rules out both a polynomial relation
among the derivatives and a linear relation with polynomial coefficients.
-/

section
open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology
noncomputable section

/-- `G` satisfies an algebraic differential equation in `V` for the ordinary derivative `∂_V`
(`Q` held fixed) on the set `S`, with coefficients in `ℂ[Q, V]`. -/
def combR_ADEuOrdOnSet (G : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ S,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun a ↦ (lowTA_derivU^[a] G) x) P = 0

/-- An algebraic differential equation in the transverse Euler derivatives on `S`. -/
def lowTX_ADEuOnSet (G : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ S,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun a ↦ (lowTA_deltaU^[a] G) x) P = 0

/-- A nonzero linear relation with polynomial coefficients among the Euler derivatives. -/
def combR_DFiniteuOnSet (h : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  ∃ a : ℕ →₀ MvPolynomial (Fin 2) ℂ, a ≠ 0 ∧ ∀ x ∈ S,
    (a.sum fun i c ↦ MvPolynomial.eval ![x.1, x.2] c * (lowTA_deltaU^[i] h) x) = 0

/-- The same with the ordinary derivative `∂_V`. -/
def combR_DFiniteuOrdOnSet (h : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  ∃ a : ℕ →₀ MvPolynomial (Fin 2) ℂ, a ≠ 0 ∧ ∀ x ∈ S,
    (a.sum fun i c ↦ MvPolynomial.eval ![x.1, x.2] c * (lowTA_derivU^[i] h) x) = 0

/-- No algebraic or linear transverse ODE with polynomial coefficients holds on `S`.
The two pairs use the Euler derivative and the ordinary derivative, respectively. -/
def NoTransverseODE (G : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  (¬ lowTX_ADEuOnSet G S ∧ ¬ combR_DFiniteuOnSet G S) ∧
    (¬ combR_ADEuOrdOnSet G S ∧ ¬ combR_DFiniteuOrdOnSet G S)

end

end

end Ising3D
