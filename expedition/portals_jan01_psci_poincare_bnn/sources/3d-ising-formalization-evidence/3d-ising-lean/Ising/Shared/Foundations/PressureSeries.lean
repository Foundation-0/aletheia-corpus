import Ising.Shared.Foundations.Prelude

/-!
# The 3D Ising high-temperature pressure series `p(t)` and D-finiteness

Definitions for the research target ISING-NONDF-001 of the handoff
`3d-ising-pressure-handoff`: the nearest-neighbour ferromagnetic Ising model on the simple cubic
lattice `ℤ³` at zero field, isotropic coupling `K`, activity variable `t = tanh² K`.

* `htPolynomial Λ` is the high-temperature polynomial `Z_Λ^{HT}(x, y, z)`, the generating
  polynomial of the even subgraphs of a finite region `Λ` with free boundary
  (`x, y, z = tanh K_x, tanh K_y, tanh K_z`).
* `htFreeEnergy` is the reduced free energy `f(q, u, v) = lim_B N⁻¹ log Z_B^{HT}`, the
  coefficientwise thermodynamic limit over boxes, as a power series in `q = x²`, `u = y²`, `v = z²`.
* `isotropicSeries` is the isotropic reduced pressure `p(t) = f(t, t, t) ∈ ℚ⟦t⟧`; the physical
  pressure is `ψ(K) = ln 2 - (3/2) ln(1 - t) + p(t)`.
* `IsDFinite G` says that `G` is annihilated by a nonzero linear differential operator with
  polynomial coefficients (equivalently, with coefficients in `ℂ(t)`), of any finite order.
-/

noncomputable section

open Filter Topology
open scoped PowerSeries Polynomial

namespace Ising3D

/-- Sites of the simple cubic lattice `ℤ³`. -/
abbrev Site : Type := Fin 3 → ℤ

/-- The unit lattice vector in direction `d`. -/
def unitVec (d : Fin 3) : Site := Pi.single d 1

/-- The open box `[L 0] × [L 1] × [L 2]`: the sites `x` with `0 ≤ x i < L i`. -/
def box (L : Fin 3 → ℕ) : Finset Site :=
  Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (L i)

/-- Nearest-neighbour bonds of a finite region `Λ` with free boundary: the pair `(x, d)` stands
for the bond `{x, x + e_d}`, and both of its ends lie in `Λ`. -/
def bonds (Λ : Finset Site) : Finset (Site × Fin 3) :=
  (Λ ×ˢ Finset.univ).filter fun b ↦ b.1 + unitVec b.2 ∈ Λ

/-- The number of bonds of `E` that meet the site `x`. -/
def bondDegree (E : Finset (Site × Fin 3)) (x : Site) : ℕ :=
  (E.filter fun b ↦ b.1 = x ∨ b.1 + unitVec b.2 = x).card

/-- The even subgraphs of `Λ`: sets of bonds of `Λ` in which every site has even degree. -/
def evenSubgraphs (Λ : Finset Site) : Finset (Finset (Site × Fin 3)) :=
  (bonds Λ).powerset.filter fun E ↦ ∀ x ∈ Λ, Even (bondDegree E x)

/-- The high-temperature polynomial `Z_Λ^{HT}(x, y, z) = Σ_E x^{|E_x|} y^{|E_y|} z^{|E_z|}`, the
sum over the even subgraphs `E` of `Λ`; the variable `d : Fin 3` is `tanh K_d`. -/
def htPolynomial (Λ : Finset Site) : MvPolynomial (Fin 3) ℤ :=
  ∑ E ∈ evenSubgraphs Λ, ∏ b ∈ E, MvPolynomial.X b.2

/-- `log Z_Λ^{HT}` as a formal power series in `x, y, z` with rational coefficients. -/
def htLog (Λ : Finset Site) : MvPowerSeries (Fin 3) ℚ :=
  (PowerSeries.log ℚ).subst
    (((MvPolynomial.map (Int.castRingHom ℚ) (htPolynomial Λ) : MvPolynomial (Fin 3) ℚ) :
      MvPowerSeries (Fin 3) ℚ) - 1)

/-- The reduced high-temperature free energy `f(q, u, v) = lim_B N⁻¹ log Z_B^{HT}`, the
coefficientwise limit over boxes `B = [L 0] × [L 1] × [L 2]` with all sides tending to infinity
(`N = L 0 * L 1 * L 2` sites). It is a power series in `q = x²`, `u = y²`, `v = z²`: the
coefficient of `q^a u^b v^c` is the limit of the coefficient of `x^{2a} y^{2b} z^{2c}`. (An even
subgraph has an even number of bonds in each direction, so no other monomials occur.) -/
def htFreeEnergy : MvPowerSeries (Fin 3) ℚ := fun m ↦
  limUnder atTop fun L : Fin 3 → ℕ ↦
    MvPowerSeries.coeff (2 • m) (htLog (box L)) / ((L 0 * L 1 * L 2 : ℕ) : ℚ)

/-- The isotropic reduced pressure `p(t) = f(t, t, t)`, a power series in `t = tanh² K`. -/
def isotropicSeries : ℚ⟦X⟧ :=
  MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) htFreeEnergy

/-- The `k`-th formal derivative `G^{(k)}` of a power series in one variable. -/
def iterDeriv (k : ℕ) (G : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  (fun H : ℂ⟦X⟧ ↦ PowerSeries.derivative H)^[k] G

/-- `G` is D-finite: it is annihilated by a nonzero linear differential operator
`Σ_i a_i(t) (d/dt)^i` with polynomial coefficients (equivalently, with coefficients in `ℂ(t)`),
of some finite order. -/
def IsDFinite (G : ℂ⟦X⟧) : Prop :=
  ∃ a : ℕ →₀ ℂ[X], a ≠ 0 ∧ (a.sum fun i c ↦ c • iterDeriv i G) = 0

end Ising3D
