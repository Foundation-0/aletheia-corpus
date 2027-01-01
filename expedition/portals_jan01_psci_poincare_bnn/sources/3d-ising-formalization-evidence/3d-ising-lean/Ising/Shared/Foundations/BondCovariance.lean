import Ising.Shared.Foundations.CriticalPoint
import Ising.Shared.Lattice.Currents.CurrentDefs

/-!
# Lattice edges, avoidance probability and bond covariance: definitions

Verbatim from `Challenge_full.lean`.
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- The nearest-neighbour bonds of `Λ` as unordered pairs of sites. -/
def latticeEdges (Λ : Finset Site) : Finset (Sym2 Site) :=
  (bonds Λ).image fun b ↦ s(b.1, b.1 + unitVec b.2)

/-- The avoidance probability `p(x) = P^{0x, e(x+e)}[0 ↮ e]`, `e = e₁`: the probability that
the two parallel clusters avoid each other, as the `liminf` over centred cubes of the
finite-volume double random current probabilities. -/
def avoidanceProb (β : ℝ) (x : Site) : ℝ :=
  liminf (fun n : ℕ ↦ doubleCurrentProb (latticeEdges (cube n)) (fun _ ↦ β)
    {0, x} {unitVec 0, x + unitVec 0} (fun G ↦ ¬ G.Reachable 0 (unitVec 0))) atTop

/-- The bond covariance `C(x) = ⟨σ₀ σ_e ; σ_x σ_{x+e}⟩_β` of the bond `{0, e}` and its translate
by `x`, `e = e₁`. -/
def bondCov (β : ℝ) (x : Site) : ℝ :=
  gibbsInf β (fun S ↦ spin S 0 * spin S (unitVec 0) * (spin S x * spin S (x + unitVec 0))) -
    gibbsInf β (fun S ↦ spin S 0 * spin S (unitVec 0)) *
      gibbsInf β (fun S ↦ spin S x * spin S (x + unitVec 0))

end

end Ising3D
