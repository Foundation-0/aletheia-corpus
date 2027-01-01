import Ising.Shared.HighField.LatticeGas.GasClusterDefs
import Ising.Shared.Lattice.Clusters.ClusterDisjoint
import Ising.Shared.HighField.LatticeGas.LatticeGasIdentity

/-!
# Lattice-gas cluster weights vanish on non-adjacent unions
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The formal logarithm turns products into sums (over `ℝ`). -/
theorem logOf_mul_real (f g : ℝ⟦X⟧) (hf : PowerSeries.constantCoeff f = 1)
    (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.logOf (f * g) = PowerSeries.logOf f + PowerSeries.logOf g := by
  have hfg : PowerSeries.constantCoeff (f * g) = 1 := by simp [hf, hg]
  have hne : f * g ≠ 0 := fun h ↦ by simp [h] at hfg
  apply PowerSeries.derivative.ext
  · apply mul_right_cancel₀ hne
    rw [derivative_logOf_mul_self_real _ hfg, map_add, add_mul, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, ← derivative_logOf_mul_self_real f hf, ← derivative_logOf_mul_self_real g hg]
    ring
  · rw [map_add, PowerSeries.constantCoeff_logOf hfg, PowerSeries.constantCoeff_logOf hf,
      PowerSeries.constantCoeff_logOf hg, add_zero]

/-- The power series of `subGasPoly` has constant coefficient `1` (only `S = ∅` contributes). -/
theorem constantCoeff_subGasPoly (Λ : Finset Site) (K : ℝ) (T : Finset Site) :
    PowerSeries.constantCoeff ((subGasPoly Λ K T : ℝ[X]) : ℝ⟦X⟧) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, subGasPoly,
    Polynomial.finsetSum_coeff, Finset.sum_eq_single ∅]
  · simp [cutCount]
  · intro S _ hS
    refine Polynomial.coeff_monomial_of_ne _ fun h ↦ hS ?_
    exact Finset.card_eq_zero.mp h.symm
  · exact fun h ↦ absurd (Finset.empty_mem_powerset T) h

/-- A sum over the subsets of a disjoint union, reindexed by pairs of subsets. -/
theorem sum_powerset_union_eq_sum_product {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (G₁ G₂ : Finset α) (hd : Disjoint G₁ G₂) (f : Finset α → M) :
    ∑ H ∈ (G₁ ∪ G₂).powerset, f H = ∑ p ∈ G₁.powerset ×ˢ G₂.powerset, f (p.1 ∪ p.2) := by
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

/-- If no bond of `Λ` joins the disjoint sets `S₁` and `S₂`, their cut sizes add. -/
theorem cutCount_union_of_sep (Λ S₁ S₂ : Finset Site) (hd : Disjoint S₁ S₂)
    (hsep : ∀ b ∈ bonds Λ, ¬(b.1 ∈ S₁ ∧ b.1 + unitVec b.2 ∈ S₂) ∧
      ¬(b.1 ∈ S₂ ∧ b.1 + unitVec b.2 ∈ S₁)) :
    cutCount Λ (S₁ ∪ S₂) = cutCount Λ S₁ + cutCount Λ S₂ := by
  unfold cutCount
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · congr 1
    refine Finset.filter_congr fun b hb ↦ ?_
    have h₁ : b.1 ∈ S₁ → b.1 ∉ S₂ := fun h ↦ Finset.disjoint_left.mp hd h
    have h₂ : b.1 + unitVec b.2 ∈ S₁ → b.1 + unitVec b.2 ∉ S₂ := fun h ↦
      Finset.disjoint_left.mp hd h
    have h₃ := hsep b hb
    simp only [Finset.mem_union]
    tauto
  · rw [Finset.disjoint_filter]
    intro b hb
    have h₁ : b.1 ∈ S₁ → b.1 ∉ S₂ := fun h ↦ Finset.disjoint_left.mp hd h
    have h₂ : b.1 + unitVec b.2 ∈ S₁ → b.1 + unitVec b.2 ∉ S₂ := fun h ↦
      Finset.disjoint_left.mp hd h
    have h₃ := hsep b hb
    tauto

/-- If no bond of `Λ` joins the disjoint sets `T₁` and `T₂`, `subGasPoly` is multiplicative. -/
theorem subGasPoly_union_of_sep (Λ : Finset Site) (K : ℝ) (T₁ T₂ : Finset Site)
    (hd : Disjoint T₁ T₂)
    (hsep : ∀ b ∈ bonds Λ, ¬(b.1 ∈ T₁ ∧ b.1 + unitVec b.2 ∈ T₂) ∧
      ¬(b.1 ∈ T₂ ∧ b.1 + unitVec b.2 ∈ T₁)) :
    subGasPoly Λ K (T₁ ∪ T₂) = subGasPoly Λ K T₁ * subGasPoly Λ K T₂ := by
  unfold subGasPoly
  rw [sum_powerset_union_eq_sum_product T₁ T₂ hd, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
  rw [Finset.mem_powerset] at hS₁ hS₂
  have hS : Disjoint S₁ S₂ := (hd.mono_left hS₁).mono_right hS₂
  rw [Polynomial.monomial_mul_monomial, ← Real.exp_add, Finset.card_union_of_disjoint hS,
    cutCount_union_of_sep Λ S₁ S₂ hS fun b hb ↦
      ⟨fun h ↦ (hsep b hb).1 ⟨hS₁ h.1, hS₂ h.2⟩, fun h ↦ (hsep b hb).2 ⟨hS₂ h.1, hS₁ h.2⟩⟩]
  congr 2
  push_cast
  ring

/-- If no bond of `Λ` joins the disjoint sets `T₁` and `T₂`, `subGasLog` is additive. -/
theorem subGasLog_union_of_sep (Λ : Finset Site) (K : ℝ) (T₁ T₂ : Finset Site)
    (hd : Disjoint T₁ T₂)
    (hsep : ∀ b ∈ bonds Λ, ¬(b.1 ∈ T₁ ∧ b.1 + unitVec b.2 ∈ T₂) ∧
      ¬(b.1 ∈ T₂ ∧ b.1 + unitVec b.2 ∈ T₁)) :
    subGasLog Λ K (T₁ ∪ T₂) = subGasLog Λ K T₁ + subGasLog Λ K T₂ := by
  simp only [subGasLog, ← PowerSeries.logOf_eq]
  rw [subGasPoly_union_of_sep Λ K T₁ T₂ hd hsep, Polynomial.coe_mul]
  exact logOf_mul_real _ _ (constantCoeff_subGasPoly Λ K T₁) (constantCoeff_subGasPoly Λ K T₂)

/-- If no bond of `Λ` joins the nonempty disjoint sets `T₁` and `T₂`, the cluster weight of
`T₁ ∪ T₂` vanishes. -/
theorem gasClusterWeight_union_eq_zero (Λ : Finset Site) (K : ℝ) (T₁ T₂ : Finset Site)
    (h₁ : T₁.Nonempty) (h₂ : T₂.Nonempty) (hd : Disjoint T₁ T₂)
    (hsep : ∀ b ∈ bonds Λ, ¬(b.1 ∈ T₁ ∧ b.1 + unitVec b.2 ∈ T₂) ∧
      ¬(b.1 ∈ T₂ ∧ b.1 + unitVec b.2 ∈ T₁)) :
    gasClusterWeight Λ K (T₁ ∪ T₂) = 0 := by
  have hbij : gasClusterWeight Λ K (T₁ ∪ T₂) = ∑ p ∈ T₁.powerset ×ˢ T₂.powerset,
      (-1 : ℚ) ^ ((T₁ ∪ T₂) \ (p.1 ∪ p.2)).card • subGasLog Λ K (p.1 ∪ p.2) :=
    sum_powerset_union_eq_sum_product T₁ T₂ hd _
  have hterm : ∀ p ∈ T₁.powerset ×ˢ T₂.powerset,
      (-1 : ℚ) ^ ((T₁ ∪ T₂) \ (p.1 ∪ p.2)).card • subGasLog Λ K (p.1 ∪ p.2) =
        (-1 : ℚ) ^ (T₂ \ p.2).card • ((-1 : ℚ) ^ (T₁ \ p.1).card • subGasLog Λ K p.1) +
          (-1 : ℚ) ^ (T₁ \ p.1).card • ((-1 : ℚ) ^ (T₂ \ p.2).card • subGasLog Λ K p.2) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have hcard : ((T₁ ∪ T₂) \ (p.1 ∪ p.2)).card = (T₁ \ p.1).card + (T₂ \ p.2).card := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset_union hp.1 hp.2),
        Finset.card_sdiff_of_subset hp.1, Finset.card_sdiff_of_subset hp.2,
        Finset.card_union_of_disjoint hd,
        Finset.card_union_of_disjoint ((hd.mono_left hp.1).mono_right hp.2)]
      have := Finset.card_le_card hp.1
      have := Finset.card_le_card hp.2
      omega
    rw [hcard, subGasLog_union_of_sep Λ K p.1 p.2 ((hd.mono_left hp.1).mono_right hp.2)
      fun b hb ↦ ⟨fun h ↦ (hsep b hb).1 ⟨hp.1 h.1, hp.2 h.2⟩,
        fun h ↦ (hsep b hb).2 ⟨hp.2 h.1, hp.1 h.2⟩⟩, pow_add, smul_add,
      smul_smul, smul_smul, mul_comm ((-1 : ℚ) ^ (T₂ \ p.2).card)]
  rw [hbij, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_product,
    Finset.sum_product_right]
  simp only [← Finset.sum_smul, sum_powerset_neg_one_pow_card_sdiff T₁ h₁,
    sum_powerset_neg_one_pow_card_sdiff T₂ h₂, zero_smul, Finset.sum_const_zero, add_zero]

end Ising3D
