import Ising.Shared.Pressure.LeeYang.LeeYangDefs
import Ising.Shared.Lattice.Clusters.MoebiusInversion

/-!
# Cluster expansion of the lattice gas: definitions

For a finite region `Λ`, the weight of a set `S ⊆ Λ` of minus spins is `e^{-2K |∂_Λ S|}`.
Restricting the lattice-gas polynomial to subsets of `T ⊆ Λ` and Möbius-inverting its
logarithm over `T` gives the cluster weights of the lattice gas.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The number of bonds of `Λ` with exactly one end in `S`. -/
def cutCount (Λ S : Finset Site) : ℕ :=
  ((bonds Λ).filter fun b ↦ ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S)).card

/-- The lattice-gas polynomial of `Λ` restricted to subsets of `T`. -/
noncomputable def subGasPoly (Λ : Finset Site) (K : ℝ) (T : Finset Site) : ℝ[X] :=
  ∑ S ∈ T.powerset, Polynomial.monomial S.card (Real.exp (-2 * K * (cutCount Λ S : ℝ)))

/-- The formal logarithm of `subGasPoly`. -/
noncomputable def subGasLog (Λ : Finset Site) (K : ℝ) (T : Finset Site) : ℝ⟦X⟧ :=
  (PowerSeries.log ℝ).subst (((subGasPoly Λ K T : ℝ[X]) : ℝ⟦X⟧) - 1)

/-- The cluster weight of the site set `T`: the Möbius transform of `subGasLog` over `T`. -/
noncomputable def gasClusterWeight (Λ : Finset Site) (K : ℝ) (T : Finset Site) : ℝ⟦X⟧ :=
  ∑ T' ∈ T.powerset, (-1 : ℚ) ^ (T \ T').card • subGasLog Λ K T'

/-- `T` together with all its lattice neighbours. -/
def nbhd (T : Finset Site) : Finset Site :=
  T ∪ T.biUnion fun x ↦ (Finset.univ : Finset (Fin 3)).biUnion fun d ↦
    {x + unitVec d, x - unitVec d}

/-- The bulk cluster weight of `T` (all neighbours of `T` present). -/
noncomputable def bulkWeight (K : ℝ) (T : Finset Site) : ℝ⟦X⟧ := gasClusterWeight (nbhd T) K T

/-- Normalised clusters of extent less than `n`: subsets of the cube `[0, n)³` meeting each of
the three coordinate planes through the origin. -/
def normClusters (n : ℕ) : Finset (Finset Site) :=
  (box fun _ ↦ n).powerset.filter fun T ↦ ∀ d : Fin 3, ∃ x ∈ T, x d = 0

end Ising3D
