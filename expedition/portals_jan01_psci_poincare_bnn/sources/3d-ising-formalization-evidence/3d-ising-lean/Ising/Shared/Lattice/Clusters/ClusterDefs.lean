import Ising.Shared.Foundations.PressureSeries

/-!
# Bond sets, even sub-bond-sets and the cluster weights

Definitions for the linked-cluster expansion of `log Z^{HT}` in the variables
`q = x²`, `u = y²`, `v = z²`.

For a finite bond set `G`, `halfSeries G = Σ_E q^{|E_x|/2} u^{|E_y|/2} v^{|E_z|/2}` is the
generating series of the even sub-bond-sets `E ⊆ G` (an even bond set has an even number of bonds
in each direction), `logSeries G` is its formal logarithm, and `clusterWeight G` is the Möbius
transform `Σ_{H ⊆ G} (-1)^{|G \ H|} logSeries H`, so that `logSeries G = Σ_{H ⊆ G} clusterWeight H`.
-/

noncomputable section

namespace Ising3D

/-- A nearest-neighbour bond of `ℤ³`: the pair `(x, d)` stands for the bond `{x, x + e_d}`. -/
abbrev Bond : Type := Site × Fin 3

/-- The sites met by a bond set: all endpoints of its bonds. -/
def sitesOf (G : Finset Bond) : Finset Site :=
  G.image (fun b ↦ b.1) ∪ G.image (fun b ↦ b.1 + unitVec b.2)

/-- A finite bond set is even if every site of `ℤ³` has even degree in it. -/
def IsEvenSet (E : Finset Bond) : Prop := ∀ x : Site, Even (bondDegree E x)

/-- The number of bonds of `E` in direction `d`. -/
def dirCount (E : Finset Bond) (d : Fin 3) : ℕ := (E.filter fun b ↦ b.2 = d).card

/-- The exponent vector `(|E_x|/2, |E_y|/2, |E_z|/2)` of a bond set. -/
def halfMonomial (E : Finset Bond) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun d ↦ dirCount E d / 2

open Classical in
/-- The even sub-bond-sets of `G`. -/
def evenSubsets (G : Finset Bond) : Finset (Finset Bond) := G.powerset.filter IsEvenSet

/-- The generating polynomial `Σ_{E ⊆ G even} q^{|E_x|/2} u^{|E_y|/2} v^{|E_z|/2}` with integer
coefficients. -/
def halfPoly (G : Finset Bond) : MvPolynomial (Fin 3) ℤ :=
  ∑ E ∈ evenSubsets G, MvPolynomial.monomial (halfMonomial E) 1

/-- `halfPoly G` as a power series with rational coefficients. -/
def halfSeries (G : Finset Bond) : MvPowerSeries (Fin 3) ℚ :=
  ((MvPolynomial.map (Int.castRingHom ℚ) (halfPoly G) : MvPolynomial (Fin 3) ℚ) :
    MvPowerSeries (Fin 3) ℚ)

/-- The formal logarithm of `halfSeries G`. -/
def logSeries (G : Finset Bond) : MvPowerSeries (Fin 3) ℚ :=
  (PowerSeries.log ℚ).subst (halfSeries G - 1)

/-- The translate `G + a` of a bond set. -/
def shift (a : Site) (G : Finset Bond) : Finset Bond :=
  G.image fun b ↦ (b.1 + a, b.2)

/-- Two bond sets are site-disjoint if no site is an endpoint of a bond of each. -/
def SiteDisjoint (G₁ G₂ : Finset Bond) : Prop := Disjoint (sitesOf G₁) (sitesOf G₂)

/-- The cluster weight of `G`: the Möbius transform `Σ_{H ⊆ G} (-1)^{|G \ H|} logSeries H`. -/
def clusterWeight (G : Finset Bond) : MvPowerSeries (Fin 3) ℚ :=
  ∑ H ∈ G.powerset, (-1 : ℚ) ^ (G \ H).card • logSeries H

end Ising3D
