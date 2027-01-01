import Ising.Shared.Lattice.Clusters.ClusterDefs

/-!
# Bond sets with prescribed odd sites, and the isotropic generating polynomial

`sourceSum G A v = Σ v^{|E|}` over the sub-bond-sets `E ⊆ G` whose set of odd-degree sites is
exactly `A` (the high-temperature graph expansion of an Ising correlation function), and
`isoPoly G = Σ_{E ⊆ G even} t^{|E|/2}`, the isotropic specialisation of `halfPoly G`.
-/

noncomputable section

namespace Ising3D

/-- The sites of odd degree in a bond set. -/
def oddSites (E : Finset Bond) : Finset Site :=
  (sitesOf E).filter fun x ↦ Odd (bondDegree E x)

/-- `W_G^A(v) = Σ v^{|E|}` over the sub-bond-sets `E ⊆ G` whose set of odd-degree sites is `A`. -/
def sourceSum (G : Finset Bond) (A : Finset Site) (v : ℂ) : ℂ :=
  ∑ E ∈ G.powerset.filter (fun E ↦ oddSites E = A), v ^ E.card

/-- The isotropic generating polynomial `Σ_{E ⊆ G even} t^{|E|/2}`. -/
def isoPoly (G : Finset Bond) : Polynomial ℤ :=
  ∑ E ∈ evenSubsets G, Polynomial.X ^ (E.card / 2)

end Ising3D
