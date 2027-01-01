import Ising.Shared.Pressure.Anisotropic.ClusterBasic
import Ising.Shared.HighField.LatticeGas.GasClusterDegree

/-!
# Degree bound for anisotropic cluster weights

Anisotropic twin of `GasClusterDegree.lean` (module ANISO, stage B10): the coefficient of `zⁿ`
of the cluster weight of `T` vanishes when `n < |T|`
(`anisoBS_coeff_clusterWeight_eq_zero_of_card`). The space `siteLowDegree` and the vanishing of
the Möbius transform on it are reused from the isotropic file.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- On the subsets of `T`, `T' ↦ coeff j (anisoBS_subGasPoly T' - 1)` has site-degree `≤ j`. -/
theorem anisoBS_exists_siteLowDegree_coeff_subGasPoly_sub_one (Λ : Finset Site)
    (K : Fin 3 → ℝ) (T : Finset Site) (j : ℕ) :
    ∃ f ∈ siteLowDegree j, ∀ T' ⊆ T,
      PowerSeries.coeff j ((anisoBS_subGasPoly Λ K T' : ℝ⟦X⟧) - 1) = f T' := by
  refine ⟨(∑ S ∈ T.powerset, if S.card = j then
      Real.exp (-2 * anisoBS_cutEnergy Λ K S) • (fun T' ↦ if S ⊆ T' then 1 else 0) else 0) -
      (if j = 0 then 1 else 0) • fun T' ↦ if (∅ : Finset Site) ⊆ T' then 1 else 0,
    Submodule.sub_mem _ (Submodule.sum_mem _ fun S _ ↦ ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp, rfl⟩)), fun T' hT' ↦ ?_⟩
  · split_ifs with hS
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, hS.le, rfl⟩)
    · exact Submodule.zero_mem _
  · rw [map_sub, anisoBS_coeff_subGasPoly, PowerSeries.coeff_one, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply]
    rw [← Finset.sum_subset (Finset.powerset_mono.2 hT') fun S _ hS ↦ by
      split_ifs <;> simp [Finset.mem_powerset.not.1 hS]]
    refine congrArg₂ _ (Finset.sum_congr rfl fun S hS ↦ ?_) (by simp)
    split_ifs <;> simp [Finset.mem_powerset.1 hS]

/-- On the subsets of `T`, `T' ↦ coeff j ((anisoBS_subGasPoly T' - 1) ^ k)` has site-degree
`≤ j`. -/
theorem anisoBS_exists_siteLowDegree_coeff_pow (Λ : Finset Site) (K : Fin 3 → ℝ)
    (T : Finset Site) (k : ℕ) :
    ∀ j : ℕ, ∃ f ∈ siteLowDegree j, ∀ T' ⊆ T,
      PowerSeries.coeff j (((anisoBS_subGasPoly Λ K T' : ℝ⟦X⟧) - 1) ^ k) = f T' := by
  induction k with
  | zero =>
    intro j
    refine ⟨(if j = 0 then 1 else 0) • fun T' ↦ if (∅ : Finset Site) ⊆ T' then 1 else 0,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp, rfl⟩), fun T' _ ↦ ?_⟩
    simp [PowerSeries.coeff_one]
  | succ k ih =>
    intro j
    choose F hF hFH using ih
    choose g hg hgH using anisoBS_exists_siteLowDegree_coeff_subGasPoly_sub_one Λ K T
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, F p.1 * g p.2,
      Submodule.sum_mem _ fun p hp ↦ ?_, fun T' hT' ↦ ?_⟩
    · rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
      exact mul_mem_siteLowDegree (hF _) (hg _)
    · rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hFH _ T' hT', hgH _ T' hT', Pi.mul_apply]

/-- The coefficient of `zⁿ` in the anisotropic cluster weight of `T` vanishes when `n < |T|`: a
monomial of the cluster weight comes from a family of sets of minus spins whose union is
`T`. -/
theorem anisoBS_coeff_clusterWeight_eq_zero_of_card (Λ : Finset Site) (K : Fin 3 → ℝ)
    (T : Finset Site) (n : ℕ) (h : n < T.card) :
    PowerSeries.coeff n (anisoBS_clusterWeight Λ K T) = 0 := by
  have hY := anisoBS_constantCoeff_subGasPoly_sub_one Λ K
  have hlog : ∀ T' : Finset Site, PowerSeries.coeff n (anisoBS_subGasLog Λ K T') =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (PowerSeries.log ℝ) •
        PowerSeries.coeff n (((anisoBS_subGasPoly Λ K T' : ℝ⟦X⟧) - 1) ^ k) := by
    intro T'
    rw [anisoBS_subGasLog, PowerSeries.coeff_subst'
      (PowerSeries.HasSubst.of_constantCoeff_zero' (hY T'))]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hk'
    apply hk
    dsimp only
    rw [PowerSeries.coeff_of_lt_order (φ := ((anisoBS_subGasPoly Λ K T' : ℝ⟦X⟧) - 1) ^ k) n,
      smul_zero]
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : n < k))
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k (hY T'))
  choose F hF hFH using anisoBS_exists_siteLowDegree_coeff_pow Λ K T
  have hmem : (∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k (PowerSeries.log ℝ) • F k n) ∈ siteLowDegree n :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hF k n)
  rw [← sum_powerset_neg_one_pow_mul_eq_zero_of_siteLowDegree hmem h, anisoBS_clusterWeight,
    map_sum]
  refine Finset.sum_congr rfl fun T' hT' ↦ ?_
  rw [map_rat_smul, hlog, Finset.sum_apply, Rat.smul_def]
  simp only [Pi.smul_apply, hFH _ _ T' (Finset.mem_powerset.1 hT')]
  push_cast
  rfl

end Ising3D
