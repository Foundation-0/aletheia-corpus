import Ising.Shared.Pressure.Anisotropic.ClusterDefs
import Ising.Shared.HighField.LatticeGas.GasClusterBasic

/-!
# Anisotropic cluster weights: Möbius inversion, bulk weights, translation invariance

Anisotropic twins of the lemmas of `GasClusterBasic.lean` (module ANISO, stage B10):

* `anisoBS_gasLogCoeff_eq_sum_clusterWeight`: `log Ξ_Λ = Σ_{T ⊆ Λ} w_Λ(T)`, coefficientwise;
* `anisoBS_cutEnergy_eq_of_nbhd_subset` (locality of the cut energy) and
  `anisoBS_clusterWeight_eq_bulkWeight`;
* `anisoBS_cutEnergy_image_add` (translation invariance of the cut energy) and
  `anisoBS_bulkWeight_image_add`;
* `anisoBS_constantCoeff_subGasPoly`: the restricted polynomial has constant coefficient `1`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- Restricting to all subsets gives back the anisotropic lattice-gas polynomial. -/
theorem anisoBS_subGasPoly_self (Λ : Finset Site) (K : Fin 3 → ℝ) :
    anisoBS_subGasPoly Λ K Λ = anisoBS_gasPoly Λ K := by
  rfl

/-- `log Ξ_Λ = Σ_{T ⊆ Λ} anisoBS_clusterWeight Λ K T`, coefficientwise. -/
theorem anisoBS_gasLogCoeff_eq_sum_clusterWeight (Λ : Finset Site) (K : Fin 3 → ℝ) (n : ℕ) :
    anisoBS_gasLogCoeff Λ K n =
      ∑ T ∈ Λ.powerset, PowerSeries.coeff n (anisoBS_clusterWeight Λ K T) := by
  rw [← map_sum]
  unfold anisoBS_clusterWeight
  rw [sum_powerset_moebius (anisoBS_subGasLog Λ K) Λ, anisoBS_subGasLog,
    anisoBS_subGasPoly_self]
  rfl

/-- The coefficient of `zʲ` in `anisoBS_subGasPoly Λ K T`. -/
theorem anisoBS_coeff_subGasPoly (Λ : Finset Site) (K : Fin 3 → ℝ) (T : Finset Site) (j : ℕ) :
    PowerSeries.coeff j (anisoBS_subGasPoly Λ K T : ℝ⟦X⟧) =
      ∑ S ∈ T.powerset,
        if S.card = j then Real.exp (-2 * anisoBS_cutEnergy Λ K S) else 0 := by
  rw [anisoBS_subGasPoly, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun S _ ↦ Polynomial.coeff_monomial_apply

/-- The power series of `anisoBS_subGasPoly` has constant coefficient `1` (only `S = ∅`
contributes). -/
theorem anisoBS_constantCoeff_subGasPoly (Λ : Finset Site) (K : Fin 3 → ℝ) (T : Finset Site) :
    PowerSeries.constantCoeff ((anisoBS_subGasPoly Λ K T : ℝ[X]) : ℝ⟦X⟧) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, anisoBS_coeff_subGasPoly,
    Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset T)
      fun S _ hS ↦ by simp [Finset.card_eq_zero, hS]]
  simp [anisoBS_cutEnergy_empty]

/-- The power series of `anisoBS_subGasPoly - 1` has constant coefficient `0`. -/
theorem anisoBS_constantCoeff_subGasPoly_sub_one (Λ : Finset Site) (K : Fin 3 → ℝ)
    (T : Finset Site) :
    PowerSeries.constantCoeff (((anisoBS_subGasPoly Λ K T : ℝ[X]) : ℝ⟦X⟧) - 1) = 0 := by
  rw [map_sub, map_one, sub_eq_zero, anisoBS_constantCoeff_subGasPoly]

/-- Locality: the cut energy of `S` only involves `S` and its lattice neighbours. -/
theorem anisoBS_cutEnergy_eq_of_nbhd_subset {Λ Λ' S : Finset Site} (K : Fin 3 → ℝ)
    (h : nbhd S ⊆ Λ) (h' : nbhd S ⊆ Λ') :
    anisoBS_cutEnergy Λ K S = anisoBS_cutEnergy Λ' K S := by
  unfold anisoBS_cutEnergy
  congr 1
  ext b
  simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨-, hb⟩
    exact ⟨⟨h' (cut_ends_mem_nbhd hb).1, h' (cut_ends_mem_nbhd hb).2⟩, hb⟩
  · rintro ⟨-, hb⟩
    exact ⟨⟨h (cut_ends_mem_nbhd hb).1, h (cut_ends_mem_nbhd hb).2⟩, hb⟩

/-- A cluster whose neighbourhood lies in `Λ` has the bulk weight. -/
theorem anisoBS_clusterWeight_eq_bulkWeight {Λ T : Finset Site} (K : Fin 3 → ℝ)
    (h : nbhd T ⊆ Λ) : anisoBS_clusterWeight Λ K T = anisoBS_bulkWeight K T := by
  unfold anisoBS_bulkWeight anisoBS_clusterWeight anisoBS_subGasLog anisoBS_subGasPoly
  refine Finset.sum_congr rfl fun T' hT' ↦ ?_
  have hS : ∀ S ∈ T'.powerset,
      anisoBS_cutEnergy Λ K S = anisoBS_cutEnergy (nbhd T) K S := fun S hS ↦ by
    have hST := nbhd_mono ((Finset.mem_powerset.1 hS).trans (Finset.mem_powerset.1 hT'))
    exact anisoBS_cutEnergy_eq_of_nbhd_subset K (hST.trans h) hST
  rw [Finset.sum_congr rfl fun S hS' ↦ by rw [hS S hS']]

/-- Translating both the region and the set does not change the cut energy. -/
theorem anisoBS_cutEnergy_image_add (Λ : Finset Site) (K : Fin 3 → ℝ) (S : Finset Site)
    (a : Site) :
    anisoBS_cutEnergy (Λ.image (· + a)) K (S.image (· + a)) = anisoBS_cutEnergy Λ K S := by
  unfold anisoBS_cutEnergy
  symm
  refine Finset.sum_nbij' (fun b ↦ (b.1 + a, b.2)) (fun b ↦ (b.1 - a, b.2)) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true, mem_image_add_iff] at hb ⊢
    simp only [add_right_comm _ a, add_sub_cancel_right]
    exact hb
  · intro b hb
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true, mem_image_add_iff] at hb ⊢
    simp only [sub_add_eq_add_sub]
    exact hb
  · intro b _
    simp
  · intro b _
    simp
  · intro b _
    rfl

/-- Translating both the region and the set does not change `anisoBS_subGasPoly`. -/
theorem anisoBS_subGasPoly_image_add (Λ : Finset Site) (K : Fin 3 → ℝ) (T : Finset Site)
    (a : Site) :
    anisoBS_subGasPoly (Λ.image (· + a)) K (T.image (· + a)) = anisoBS_subGasPoly Λ K T := by
  unfold anisoBS_subGasPoly
  rw [sum_powerset_image_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [anisoBS_cutEnergy_image_add, Finset.card_image_of_injective _ (add_left_injective a)]

/-- Translating both the region and the cluster does not change the cluster weight. -/
theorem anisoBS_clusterWeight_image_add (Λ : Finset Site) (K : Fin 3 → ℝ) (T : Finset Site)
    (a : Site) :
    anisoBS_clusterWeight (Λ.image (· + a)) K (T.image (· + a)) =
      anisoBS_clusterWeight Λ K T := by
  unfold anisoBS_clusterWeight anisoBS_subGasLog
  rw [sum_powerset_image_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [anisoBS_subGasPoly_image_add, ← Finset.image_sdiff _ _ (add_left_injective a),
    Finset.card_image_of_injective _ (add_left_injective a)]

/-- Translation invariance of the anisotropic bulk weight. -/
theorem anisoBS_bulkWeight_image_add (K : Fin 3 → ℝ) (T : Finset Site) (a : Site) :
    anisoBS_bulkWeight K (T.image (· + a)) = anisoBS_bulkWeight K T := by
  unfold anisoBS_bulkWeight
  rw [nbhd_image_add, anisoBS_clusterWeight_image_add]

/-- The anisotropic cluster weight of the empty set is `0`. -/
theorem anisoBS_clusterWeight_empty (Λ : Finset Site) (K : Fin 3 → ℝ) :
    anisoBS_clusterWeight Λ K ∅ = 0 := by
  have hpoly : anisoBS_subGasPoly Λ K ∅ = 1 := by
    simp [anisoBS_subGasPoly, anisoBS_cutEnergy_empty]
  simp [anisoBS_clusterWeight, anisoBS_subGasLog, hpoly]

end Ising3D
