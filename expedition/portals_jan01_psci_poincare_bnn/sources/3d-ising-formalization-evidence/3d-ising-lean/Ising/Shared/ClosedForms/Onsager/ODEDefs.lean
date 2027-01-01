import Ising.Shared.ClosedForms.Onsager.Definitions

/-!
# Onsager-type closed forms: ordinary equations in one Euler operator (definitions)

The bridge `onsager_eulerAnnihilated_of_type` gives a linear partial differential equation in all
Euler operators. Restricting the operator family to `t^α δ_j^k ∂_z^γ` for one fixed coupling
index `j` gives an ordinary linear differential equation in the single Euler operator
`δ_j = t_j ∂/∂t_j`, with polynomial coefficients in all couplings.

* `onsager_ode_opApply j c g`: a finite combination `Σ c_{α,k,γ} t^α δ_j^k ∂_z^γ g`.
* `onsager_ode_Annihilated j F`: `Σ c_{α,k} t^α δ_j^k F = 0` for a nonzero family `c`.

Here `δ_j^k` is the Euler power `δ^{k e_j}` (`onsager_eulerPow (Finsupp.single j k)`).
-/

namespace Ising3D

/-- A finite `ℂ`-linear combination `Σ c_{α,k,γ} t^α δ_j^k ∂_z^γ` of operator monomials that
involve the single Euler operator `δ_j`, applied to a series. -/
noncomputable def onsager_ode_opApply {n m : ℕ} (j : Fin n)
    (c : ((Fin n →₀ ℕ) × ℕ) × (Fin m →₀ ℕ) →₀ ℂ) (g : onsager_Ser n m) : onsager_Ser n m :=
  c.sum fun p r ↦ r • onsager_op p.1.1 (Finsupp.single j p.1.2) p.2 g

/-- `F` satisfies a nonzero ordinary linear differential equation in the single Euler operator
`δ_j = t_j ∂/∂t_j` with polynomial coefficients: `Σ_{α, k} c_{α,k} t^α δ_j^k F = 0` with
`c ≠ 0`. -/
def onsager_ode_Annihilated {n : ℕ} (j : Fin n) (F : MvPowerSeries (Fin n) ℂ) : Prop :=
  ∃ c : (Fin n →₀ ℕ) × ℕ →₀ ℂ, c ≠ 0 ∧
    (c.sum fun p r ↦ r • onsager_eulerMono p.1 (Finsupp.single j p.2) F) = 0

end Ising3D
