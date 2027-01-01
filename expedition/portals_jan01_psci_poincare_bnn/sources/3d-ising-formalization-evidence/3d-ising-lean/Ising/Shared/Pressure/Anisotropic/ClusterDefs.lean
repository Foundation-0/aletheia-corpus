import Ising.Shared.Pressure.Anisotropic.Lattice
import Ising.Shared.HighField.LatticeGas.GasClusterDefs

/-!
# Cluster expansion of the anisotropic lattice gas: definitions

Module ANISO (prefix `anisoBS`), stage B10. For a finite region `Λ` and couplings
`K : Fin 3 → ℝ`, the weight of a set `S ⊆ Λ` of minus spins is
`e^{-2 anisoBS_cutEnergy Λ K S}`. Restricting the anisotropic lattice-gas polynomial to the
subsets of `T ⊆ Λ` and Möbius-inverting its logarithm over `T` gives the cluster weights of the
anisotropic lattice gas. These are the anisotropic twins of `subGasPoly`, `subGasLog`,
`gasClusterWeight` and `bulkWeight` of `GasClusterDefs.lean`; the objects `nbhd` and
`normClusters`, which do not mention the coupling, are reused unchanged.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The anisotropic lattice-gas polynomial of `Λ` restricted to the subsets of `T`:
`Σ_{S ⊆ T} z^{|S|} e^{-2 Σ_{b ∈ ∂_Λ S} K_b}`. -/
noncomputable def anisoBS_subGasPoly (Λ : Finset Site) (K : Fin 3 → ℝ) (T : Finset Site) :
    ℝ[X] :=
  ∑ S ∈ T.powerset, Polynomial.monomial S.card (Real.exp (-2 * anisoBS_cutEnergy Λ K S))

/-- The formal logarithm of `anisoBS_subGasPoly`. -/
noncomputable def anisoBS_subGasLog (Λ : Finset Site) (K : Fin 3 → ℝ) (T : Finset Site) :
    ℝ⟦X⟧ :=
  (PowerSeries.log ℝ).subst (((anisoBS_subGasPoly Λ K T : ℝ[X]) : ℝ⟦X⟧) - 1)

/-- The anisotropic cluster weight of the site set `T`: the Möbius transform of
`anisoBS_subGasLog` over the subsets of `T`. -/
noncomputable def anisoBS_clusterWeight (Λ : Finset Site) (K : Fin 3 → ℝ) (T : Finset Site) :
    ℝ⟦X⟧ :=
  ∑ T' ∈ T.powerset, (-1 : ℚ) ^ (T \ T').card • anisoBS_subGasLog Λ K T'

/-- The anisotropic bulk cluster weight of `T` (all lattice neighbours of `T` present). -/
noncomputable def anisoBS_bulkWeight (K : Fin 3 → ℝ) (T : Finset Site) : ℝ⟦X⟧ :=
  anisoBS_clusterWeight (nbhd T) K T

end Ising3D
