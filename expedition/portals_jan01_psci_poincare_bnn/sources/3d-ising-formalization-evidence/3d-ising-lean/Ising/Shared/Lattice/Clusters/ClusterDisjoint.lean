import Ising.Shared.Lattice.Clusters.ClusterDefs
import Ising.Shared.Lattice.Series.HalfSeriesMul
import Ising.Shared.Analysis.PowerSeries.LogSubstMul

/-!
# The cluster weight of a disconnected bond set vanishes
-/

namespace Ising3D

/-- The formal logarithm `logSeries` is additive on site-disjoint unions of bond sets. -/
theorem logSeries_union (G₁ G₂ : Finset Bond) (h : SiteDisjoint G₁ G₂) :
    logSeries (G₁ ∪ G₂) = logSeries G₁ + logSeries G₂ := by
  unfold logSeries
  rw [halfSeries_union G₁ G₂ h]
  exact log_subst_mul _ _ (constantCoeff_halfSeries G₁) (constantCoeff_halfSeries G₂)

/-- The alternating sum `Σ_{H ⊆ G} (-1)^{|G \ H|}` vanishes for a nonempty finite set `G`. -/
theorem sum_powerset_neg_one_pow_card_sdiff {α : Type*} [DecidableEq α] (G : Finset α)
    (hG : G.Nonempty) : ∑ H ∈ G.powerset, (-1 : ℚ) ^ (G \ H).card = 0 := by
  have key : ∑ H ∈ G.powerset, (-1 : ℚ) ^ (G \ H).card =
      ∑ H ∈ G.powerset, (-1 : ℚ) ^ H.card := by
    refine Finset.sum_nbij' (fun H ↦ G \ H) (fun H ↦ G \ H) ?_ ?_ ?_ ?_ ?_
    · intro H _
      simp
    · intro H _
      simp
    · intro H hH
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hH)
    · intro H hH
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hH)
    · intro H _
      rfl
  rw [key]
  exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty hG

/-- If `G` is the union of two nonempty site-disjoint bond sets, its cluster weight is `0`. -/
theorem clusterWeight_union_eq_zero (G₁ G₂ : Finset Bond) (h : SiteDisjoint G₁ G₂)
    (h₁ : G₁.Nonempty) (h₂ : G₂.Nonempty) : clusterWeight (G₁ ∪ G₂) = 0 := by
  have hd : Disjoint G₁ G₂ := siteDisjoint_disjoint h
  have hbij : clusterWeight (G₁ ∪ G₂) = ∑ p ∈ G₁.powerset ×ˢ G₂.powerset,
      (-1 : ℚ) ^ ((G₁ ∪ G₂) \ (p.1 ∪ p.2)).card • logSeries (p.1 ∪ p.2) := by
    unfold clusterWeight
    symm
    refine Finset.sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun H ↦ (H ∩ G₁, H ∩ G₂)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
      exact Finset.union_subset_union hp.1 hp.2
    · intro H _
      simp only [Finset.mem_product, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_powerset] at hp
      have e₁ : (p.1 ∪ p.2) ∩ G₁ = p.1 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1,
          Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hp.2),
          Finset.union_empty]
      have e₂ : (p.1 ∪ p.2) ∩ G₂ = p.2 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.2,
          Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hp.1),
          Finset.empty_union]
      simp [e₁, e₂]
    · intro H hH
      simp only [Finset.mem_powerset] at hH
      simp only
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hH]
    · intro p _
      rfl
  have hterm : ∀ p ∈ G₁.powerset ×ˢ G₂.powerset,
      (-1 : ℚ) ^ ((G₁ ∪ G₂) \ (p.1 ∪ p.2)).card • logSeries (p.1 ∪ p.2) =
        (-1 : ℚ) ^ (G₂ \ p.2).card • ((-1 : ℚ) ^ (G₁ \ p.1).card • logSeries p.1) +
          (-1 : ℚ) ^ (G₁ \ p.1).card • ((-1 : ℚ) ^ (G₂ \ p.2).card • logSeries p.2) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have hcard : ((G₁ ∪ G₂) \ (p.1 ∪ p.2)).card = (G₁ \ p.1).card + (G₂ \ p.2).card := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset_union hp.1 hp.2),
        Finset.card_sdiff_of_subset hp.1, Finset.card_sdiff_of_subset hp.2,
        Finset.card_union_of_disjoint hd,
        Finset.card_union_of_disjoint ((hd.mono_left hp.1).mono_right hp.2)]
      have := Finset.card_le_card hp.1
      have := Finset.card_le_card hp.2
      omega
    rw [hcard, logSeries_union p.1 p.2 (siteDisjoint_mono h hp.1 hp.2), pow_add, smul_add,
      smul_smul, smul_smul, mul_comm ((-1 : ℚ) ^ (G₂ \ p.2).card)]
  rw [hbij, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_product,
    Finset.sum_product_right]
  simp only [← Finset.sum_smul, sum_powerset_neg_one_pow_card_sdiff G₁ h₁,
    sum_powerset_neg_one_pow_card_sdiff G₂ h₂, zero_smul, Finset.sum_const_zero, add_zero]

end Ising3D
