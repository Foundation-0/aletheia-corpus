import Ising.Shared.Pressure.Anisotropic.ClusterBasic
import Ising.Shared.HighField.LatticeGas.GasClusterDisjoint

/-!
# Anisotropic cluster weights vanish on non-adjacent unions

Anisotropic twin of `GasClusterDisjoint.lean` (module ANISO, stage B10): the cut energy is
additive over two sets not joined by a bond (`anisoBS_cutEnergy_union_of_sep`), hence the
restricted polynomial is multiplicative, its logarithm additive, and the cluster weight of the
union of two nonempty separated sets vanishes (`anisoBS_clusterWeight_union_eq_zero`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- If no bond of `Λ` joins the disjoint sets `S₁` and `S₂`, their cut energies add. -/
theorem anisoBS_cutEnergy_union_of_sep (Λ : Finset Site) (K : Fin 3 → ℝ) (S₁ S₂ : Finset Site)
    (hd : Disjoint S₁ S₂)
    (hsep : ∀ b ∈ bonds Λ, ¬(b.1 ∈ S₁ ∧ b.1 + unitVec b.2 ∈ S₂) ∧
      ¬(b.1 ∈ S₂ ∧ b.1 + unitVec b.2 ∈ S₁)) :
    anisoBS_cutEnergy Λ K (S₁ ∪ S₂) = anisoBS_cutEnergy Λ K S₁ + anisoBS_cutEnergy Λ K S₂ := by
  unfold anisoBS_cutEnergy
  rw [← Finset.sum_union, ← Finset.filter_or]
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

/-- If no bond of `Λ` joins the disjoint sets `T₁` and `T₂`, `anisoBS_subGasPoly` is
multiplicative. -/
theorem anisoBS_subGasPoly_union_of_sep (Λ : Finset Site) (K : Fin 3 → ℝ)
    (T₁ T₂ : Finset Site) (hd : Disjoint T₁ T₂)
    (hsep : ∀ b ∈ bonds Λ, ¬(b.1 ∈ T₁ ∧ b.1 + unitVec b.2 ∈ T₂) ∧
      ¬(b.1 ∈ T₂ ∧ b.1 + unitVec b.2 ∈ T₁)) :
    anisoBS_subGasPoly Λ K (T₁ ∪ T₂) = anisoBS_subGasPoly Λ K T₁ * anisoBS_subGasPoly Λ K T₂ := by
  unfold anisoBS_subGasPoly
  rw [sum_powerset_union_eq_sum_product T₁ T₂ hd, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
  rw [Finset.mem_powerset] at hS₁ hS₂
  have hS : Disjoint S₁ S₂ := (hd.mono_left hS₁).mono_right hS₂
  rw [Polynomial.monomial_mul_monomial, ← Real.exp_add, Finset.card_union_of_disjoint hS,
    anisoBS_cutEnergy_union_of_sep Λ K S₁ S₂ hS fun b hb ↦
      ⟨fun h ↦ (hsep b hb).1 ⟨hS₁ h.1, hS₂ h.2⟩, fun h ↦ (hsep b hb).2 ⟨hS₂ h.1, hS₁ h.2⟩⟩]
  congr 2
  ring

/-- If no bond of `Λ` joins the disjoint sets `T₁` and `T₂`, `anisoBS_subGasLog` is
additive. -/
theorem anisoBS_subGasLog_union_of_sep (Λ : Finset Site) (K : Fin 3 → ℝ)
    (T₁ T₂ : Finset Site) (hd : Disjoint T₁ T₂)
    (hsep : ∀ b ∈ bonds Λ, ¬(b.1 ∈ T₁ ∧ b.1 + unitVec b.2 ∈ T₂) ∧
      ¬(b.1 ∈ T₂ ∧ b.1 + unitVec b.2 ∈ T₁)) :
    anisoBS_subGasLog Λ K (T₁ ∪ T₂) = anisoBS_subGasLog Λ K T₁ + anisoBS_subGasLog Λ K T₂ := by
  simp only [anisoBS_subGasLog, ← PowerSeries.logOf_eq]
  rw [anisoBS_subGasPoly_union_of_sep Λ K T₁ T₂ hd hsep, Polynomial.coe_mul]
  exact logOf_mul_real _ _ (anisoBS_constantCoeff_subGasPoly Λ K T₁)
    (anisoBS_constantCoeff_subGasPoly Λ K T₂)

/-- If no bond of `Λ` joins the nonempty disjoint sets `T₁` and `T₂`, the anisotropic cluster
weight of `T₁ ∪ T₂` vanishes. -/
theorem anisoBS_clusterWeight_union_eq_zero (Λ : Finset Site) (K : Fin 3 → ℝ)
    (T₁ T₂ : Finset Site) (h₁ : T₁.Nonempty) (h₂ : T₂.Nonempty) (hd : Disjoint T₁ T₂)
    (hsep : ∀ b ∈ bonds Λ, ¬(b.1 ∈ T₁ ∧ b.1 + unitVec b.2 ∈ T₂) ∧
      ¬(b.1 ∈ T₂ ∧ b.1 + unitVec b.2 ∈ T₁)) :
    anisoBS_clusterWeight Λ K (T₁ ∪ T₂) = 0 := by
  have hbij : anisoBS_clusterWeight Λ K (T₁ ∪ T₂) = ∑ p ∈ T₁.powerset ×ˢ T₂.powerset,
      (-1 : ℚ) ^ ((T₁ ∪ T₂) \ (p.1 ∪ p.2)).card • anisoBS_subGasLog Λ K (p.1 ∪ p.2) :=
    sum_powerset_union_eq_sum_product T₁ T₂ hd _
  have hterm : ∀ p ∈ T₁.powerset ×ˢ T₂.powerset,
      (-1 : ℚ) ^ ((T₁ ∪ T₂) \ (p.1 ∪ p.2)).card • anisoBS_subGasLog Λ K (p.1 ∪ p.2) =
        (-1 : ℚ) ^ (T₂ \ p.2).card •
            ((-1 : ℚ) ^ (T₁ \ p.1).card • anisoBS_subGasLog Λ K p.1) +
          (-1 : ℚ) ^ (T₁ \ p.1).card •
            ((-1 : ℚ) ^ (T₂ \ p.2).card • anisoBS_subGasLog Λ K p.2) := by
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
    rw [hcard, anisoBS_subGasLog_union_of_sep Λ K p.1 p.2
      ((hd.mono_left hp.1).mono_right hp.2)
      fun b hb ↦ ⟨fun h ↦ (hsep b hb).1 ⟨hp.1 h.1, hp.2 h.2⟩,
        fun h ↦ (hsep b hb).2 ⟨hp.2 h.1, hp.1 h.2⟩⟩, pow_add, smul_add,
      smul_smul, smul_smul, mul_comm ((-1 : ℚ) ^ (T₂ \ p.2).card)]
  rw [hbij, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_product,
    Finset.sum_product_right]
  simp only [← Finset.sum_smul, sum_powerset_neg_one_pow_card_sdiff T₁ h₁,
    sum_powerset_neg_one_pow_card_sdiff T₂ h₂, zero_smul, Finset.sum_const_zero, add_zero]

end Ising3D
