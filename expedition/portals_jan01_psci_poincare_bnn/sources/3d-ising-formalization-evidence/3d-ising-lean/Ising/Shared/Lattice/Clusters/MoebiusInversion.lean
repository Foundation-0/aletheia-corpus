import Ising.Shared.Lattice.Clusters.ClusterDefs

/-!
# Möbius inversion: `logSeries` is the sum of the cluster weights of the subsets
-/

namespace Ising3D

/-- The alternating sum `Σ_{K ⊆ H ⊆ G} (-1)^{|H \ K|}` is `1` if `K = G` and `0` otherwise. -/
theorem sum_Icc_neg_one_pow_card_sdiff {α : Type*} [DecidableEq α] {K G : Finset α}
    (hK : K ⊆ G) :
    ∑ H ∈ Finset.Icc K G, (-1 : ℚ) ^ (H \ K).card = if K = G then 1 else 0 := by
  rw [Finset.Icc_eq_image_powerset hK, Finset.sum_image]
  · have h : ∀ T ∈ (G \ K).powerset, (-1 : ℚ) ^ ((K ∪ T) \ K).card = (-1 : ℚ) ^ T.card := by
      intro T hT
      rw [Finset.mem_powerset] at hT
      rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_of_subset_left hT Finset.sdiff_disjoint)]
    rw [Finset.sum_congr rfl h]
    have hz : (∑ T ∈ (G \ K).powerset, (-1 : ℚ) ^ T.card) = if G \ K = ∅ then 1 else 0 := by
      exact_mod_cast Finset.sum_powerset_neg_one_pow_card
    rw [hz]
    have hiff : G \ K = ∅ ↔ K = G := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h ↦ Finset.Subset.antisymm hK h, fun h ↦ h ▸ Finset.Subset.refl _⟩
    simp only [hiff]
  · intro T₁ hT₁ T₂ hT₂ h
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hT₁ hT₂
    have h₁ := Finset.disjoint_of_subset_left hT₁ Finset.sdiff_disjoint
    have h₂ := Finset.disjoint_of_subset_left hT₂ Finset.sdiff_disjoint
    have := congrArg (· \ K) h
    simp only [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint h₁,
      Finset.sdiff_eq_self_of_disjoint h₂] at this
    exact this

/-- Möbius inversion on the powerset lattice:
`Σ_{H ⊆ G} Σ_{K ⊆ H} (-1)^{|H \ K|} F(K) = F(G)`. -/
theorem sum_powerset_moebius {α M : Type*} [DecidableEq α] [AddCommGroup M] [Module ℚ M]
    (F : Finset α → M) (G : Finset α) :
    ∑ H ∈ G.powerset, ∑ K ∈ H.powerset, (-1 : ℚ) ^ (H \ K).card • F K = F G := by
  rw [Finset.sum_comm' (t' := G.powerset) (s' := fun K ↦ Finset.Icc K G)
    (fun H K ↦ by
      simp only [Finset.mem_powerset, Finset.mem_Icc]
      exact ⟨fun h ↦ ⟨⟨h.2, h.1⟩, h.2.trans h.1⟩, fun h ↦ ⟨h.1.2, h.1.1⟩⟩)]
  have h : ∀ K ∈ G.powerset, ∑ H ∈ Finset.Icc K G, (-1 : ℚ) ^ (H \ K).card • F K =
      if K = G then F G else 0 := by
    intro K hK
    rw [← Finset.sum_smul, sum_Icc_neg_one_pow_card_sdiff (Finset.mem_powerset.1 hK)]
    split_ifs with hKG
    · rw [one_smul, hKG]
    · rw [zero_smul]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  simp only [Finset.mem_powerset_self, ite_true]

/-- `log Z(G) = Σ_{H ⊆ G} clusterWeight H`. -/
theorem logSeries_eq_sum_clusterWeight (G : Finset Bond) :
    logSeries G = ∑ H ∈ G.powerset, clusterWeight H := by
  unfold clusterWeight
  exact (sum_powerset_moebius logSeries G).symm

end Ising3D
