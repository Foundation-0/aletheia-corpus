/- Reading edition
Bounds Gram pairings and squared norms of weighted copy sums by weight inner products
times the base variance, and shows the even-odd decomposition is nearly additive.
-/

module

public import P.Zeta.O.OmittedComponentGramBounds
public import P.Zeta.F.FinsetBoxSumBasics
public import P.Zeta.R.ReductionGramMonotonicity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace WeightedCopies2

theorem mul_inv_pow_add_le_inv_pow2 {Z x : ℝ} (hDataZ : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have hZPos : 0 < Z := lt_of_lt_of_le one_pos hDataZ
  have hp : 0 < Z ^ κ := pow_pos hZPos κ
  have hq : 0 < Z ^ j := pow_pos hZPos j
  calc x * (Z ^ (j + κ))⁻¹ ≤ Z ^ κ * (Z ^ (j + κ))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos hZPos _).le)
    _ = (Z ^ j)⁻¹ := by rw [pow_add]; field_simp

theorem two_mul_inv_pow_succ_le {Z : ℝ} (hDataZ : 2 ≤ Z) (j : ℕ) : 2 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have hZPos : 0 < Z := by linarith
  have hq : 0 < Z ^ j := pow_pos hZPos j
  rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  have : 2 * Z⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hZPos]; exact hDataZ
  calc (Z ^ j)⁻¹ * (2 * Z⁻¹) ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hq.le)
    _ = (Z ^ j)⁻¹ := mul_one _

def cut2 {M : ℕ} (w : Fin M → ℝ≥0) (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then w j else 0

theorem cutOut_le_one {M : ℕ} {w : Fin M → ℝ≥0} (hw : w ≤ 1) (A : Finset (Fin M)) : cut2 w A ≤ 1 := by
  intro j
  unfold cut2
  split_ifs
  · exact hw j
  · exact zero_le_one

theorem single_one_le_one {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem cutOut_of_not_mem {M : ℕ} (w : Fin M → ℝ≥0) {A : Finset (Fin M)} {k : Fin M} (hk : k ∉ A) : cut2 w A k = 0 := by
  simp [cut2, hk]

theorem vanishingTail_indicator_eq {E : ZeroDensityData2 L} (F : E.CopyFrame) (w : Fin F.M → ℝ≥0) (A : Finset (Fin F.M)) :
    HasVanishingBaseTail.coordinateSubmodule Finset.univ (fun j => w j • F.gatheredCopy j) A = F.weightedCopySum (cut2 w A) := by
  unfold HasVanishingBaseTail.coordinateSubmodule CopyFrame.weightedCopySum cut2
  congr 1
  funext j
  split_ifs <;> simp

end WeightedCopies2

theorem gram_weighted_lower (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w w' : Fin F.M → ℝ≥0, w ≤ 1 → w' ≤ 1 →
      (∑ j, (w j : ℝ) * w' j) * F.evalNorm ^ 2 - (E.Z ^ k)⁻¹ ≤ pairing2 (F.weightedCopySum w) (F.weightedCopySum w') := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := gram_bounds_of_zero_weight hH κ (k + κ + κ)
  obtain ⟨c₂, h₂⟩ := column_norm_eq_base (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w w' hw hw' => ?_⟩
  have hWithinBoundsFirst : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hWithinBoundsSecond : E.withinBounds c₂ := hE.mono (le_max_right _ _)
  have hDataZ : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  set e : ℝ := (E.Z ^ (k + κ + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hMNonneg7 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hoff : ∀ i j : Fin F.M, i ≠ j → -e ≤ pairing2 (F.gatheredCopy j) (F.gatheredCopy i) := by
    intro i j hij
    have h := (h₁ E hWithinBoundsFirst F hM (Pi.single i 1) j (WeightedCopies2.single_one_le_one i)
      (by simp [hij.symm])).2
    rwa [F.combination_single_eq_column] at h
  have hGramWeightedLower : ∀ j : Fin F.M, (w j : ℝ) * F.evalNorm ^ 2 - F.M * e ≤ pairing2 (F.gatheredCopy j) (F.weightedCopySum w) := by
    intro j
    have hsum := HasVanishingBaseTail.sum_gram_le_gram_total Finset.univ (fun i => w i • F.gatheredCopy i) (F.gatheredCopy j)
    have hGramTermLower : ∀ i : Fin F.M, (if i = j then (w j : ℝ) * F.evalNorm ^ 2 else 0) - e ≤ pairing2 (F.gatheredCopy j) (w i • F.gatheredCopy i) := by
      intro i
      rw [inner_smul_right2]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, inner_self, h₂ E hWithinBoundsSecond F i]
        linarith
      · rw [if_neg hij]
        have h1 := hoff i j hij
        have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw i
        have hWeightNonneg2 : (0 : ℝ) ≤ w i := (w i).2
        nlinarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hGramTermLower i
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact hs.trans hsum
  have hcol := HasVanishingBaseTail.sum_gram_le_gram_total Finset.univ (fun j => w' j • F.gatheredCopy j) (F.weightedCopySum w)
  have hGramScaledLower : ∀ j : Fin F.M, (w j : ℝ) * w' j * F.evalNorm ^ 2 - F.M * e ≤ pairing2 (F.weightedCopySum w) (w' j • F.gatheredCopy j) := by
    intro j
    rw [inner_smul_right2, inner_comm]
    have hWeightPrimeLeOne : (w' j : ℝ) ≤ 1 := by exact_mod_cast hw' j
    have hWeightPrimeNonneg : (0 : ℝ) ≤ w' j := (w' j).2
    have := hGramWeightedLower j
    have hMulErrorNonneg : 0 ≤ (F.M : ℝ) * e := mul_nonneg hMNonneg7 he0
    nlinarith
  have hSumGramLower := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hGramScaledLower j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul] at hSumGramLower
  have hnum : (F.M : ℝ) * (F.M * e) ≤ (E.Z ^ k)⁻¹ :=
    (mul_le_mul_of_nonneg_left (WeightedCopies2.mul_inv_pow_add_le_inv_pow2 (by linarith) hM (k + κ)) hMNonneg7).trans
      (WeightedCopies2.mul_inv_pow_add_le_inv_pow2 (by linarith) hM k)
  calc (∑ j, (w j : ℝ) * w' j) * F.evalNorm ^ 2 - (E.Z ^ k)⁻¹
      ≤ (∑ j, (w j : ℝ) * w' j) * F.evalNorm ^ 2 - F.M * (F.M * e) := by linarith
    _ ≤ pairing2 (F.weightedCopySum w) (F.weightedCopySum w') := hSumGramLower.trans hcol

theorem norm_weighted_sq_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → norm2 (F.weightedCopySum w) ^ 2 ≤ (∑ j, (w j : ℝ) ^ 2) * F.evalNorm ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := gram_bounds_of_zero_weight hH κ (k + 1 + κ)
  obtain ⟨c₂, h₂⟩ := column_norm_eq_base (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w hw => ?_⟩
  have hWithinBoundsFirst : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hWithinBoundsSecond : E.withinBounds c₂ := hE.mono (le_max_right _ _)
  have hDataZ : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  set e : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hMNonneg7 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : norm2 (HasVanishingBaseTail.coordinateSubmodule Finset.univ (fun j => w j • F.gatheredCopy j) Finset.univ) ^ 2 ≤
      (∑ j ∈ Finset.univ, (w j : ℝ) ^ 2 * F.evalNorm ^ 2) + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * e) := by
    refine HasVanishingBaseTail.finset_box_induction Finset.univ (fun A => norm2 (HasVanishingBaseTail.coordinateSubmodule Finset.univ (fun j => w j • F.gatheredCopy j) A) ^ 2 ≤
      (∑ j ∈ A, (w j : ℝ) ^ 2 * F.evalNorm ^ 2) + (A.card : ℝ) * (2 * e)) ?_ ?_
    · simp [HasVanishingBaseTail.coordinate_sum_empty]
    · intro A k' _ _ hkNotMem2 auxiliaryBlockCompatibility hQ
      show norm2 (HasVanishingBaseTail.coordinateSubmodule Finset.univ (fun j => w j • F.gatheredCopy j) (insert k' A)) ^ 2 ≤
        (∑ j ∈ insert k' A, (w j : ℝ) ^ 2 * F.evalNorm ^ 2) + ((insert k' A).card : ℝ) * (2 * e)
      rw [auxiliaryBlockCompatibility _ (fun j => w j • F.gatheredCopy j), normOf_box_sq, Finset.sum_insert hkNotMem2, Finset.card_insert_of_notMem hkNotMem2,
        normOf_smul, h₂ E hWithinBoundsSecond F k', inner_smul_left2, WeightedCopies2.vanishingTail_indicator_eq]
      have ho := (h₁ E hWithinBoundsFirst F hM (WeightedCopies2.cut2 w A) k' (WeightedCopies2.cutOut_le_one hw A)
        (WeightedCopies2.cutOut_of_not_mem w hkNotMem2)).1
      have hr := AdditiveCouplingBounds.gram_le_gram_reduce E.S (F.gatheredCopy k') (F.weightedCopySum (WeightedCopies2.cut2 w A))
      rw [WeightedCopies2.vanishingTail_indicator_eq] at hQ
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have hWeightNonneg : (0 : ℝ) ≤ w k' := (w k').2
      have hip : (w k' : ℝ) * pairing2 (F.gatheredCopy k') (F.weightedCopySum (WeightedCopies2.cut2 w A)) ≤ e := by
        have := hr.trans ho
        nlinarith
      push_cast
      nlinarith
  rw [HasVanishingBaseTail.partialSum_univ_eq_sum] at key
  have hnum : (F.M : ℝ) * (2 * e) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := WeightedCopies2.mul_inv_pow_add_le_inv_pow2 (by linarith) hM (k + 1)
    have h2 := WeightedCopies2.two_mul_inv_pow_succ_le hDataZ k
    nlinarith
  rw [Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul] at key
  exact key.trans (by linarith)

theorem dist_decomp_weighted_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.reduce2 (F.weightedCopySum w)) (coneSum Finset.univ fun j => w j • E.S.reduce2 (F.gatheredCopy j)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := gram_bounds_of_zero_weight hH κ (2 * (k + 1 + κ))
  refine ⟨c₁, fun E hE F hM w hw => ?_⟩
  have hDataZ : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  set t : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with ht
  have htNonneg : 0 ≤ t := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have he : (E.Z ^ (2 * (k + 1 + κ)))⁻¹ = t ^ 2 := by rw [ht, pow_mul', inv_pow]
  have hMNonneg7 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : dist (E.S.reduce2 (HasVanishingBaseTail.coordinateSubmodule Finset.univ (fun j => w j • F.gatheredCopy j) Finset.univ))
      (HasVanishingBaseTail.coordinateSubmodule Finset.univ (fun j => w j • E.S.reduce2 (F.gatheredCopy j)) Finset.univ) ≤
      ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * t) := by
    refine HasVanishingBaseTail.finset_box_induction Finset.univ (fun A => dist (E.S.reduce2 (HasVanishingBaseTail.coordinateSubmodule Finset.univ (fun j => w j • F.gatheredCopy j) A))
      (HasVanishingBaseTail.coordinateSubmodule Finset.univ (fun j => w j • E.S.reduce2 (F.gatheredCopy j)) A) ≤ (A.card : ℝ) * (2 * t)) ?_ ?_
    · have hr0 : E.S.reduce2 0 = 0 := by
        have h0 := ImportedHeightTransferSite.ReductionIndependence.reduction_smul3 E.S 0 0
        simpa using h0
      simp [HasVanishingBaseTail.coordinate_sum_empty, hr0]
    · intro A k' _ _ hkNotMem2 auxiliaryBlockCompatibility hQ
      show dist (E.S.reduce2 (HasVanishingBaseTail.coordinateSubmodule Finset.univ (fun j => w j • F.gatheredCopy j) (insert k' A)))
        (HasVanishingBaseTail.coordinateSubmodule Finset.univ (fun j => w j • E.S.reduce2 (F.gatheredCopy j)) (insert k' A)) ≤ ((insert k' A).card : ℝ) * (2 * t)
      rw [auxiliaryBlockCompatibility _ (fun j => w j • F.gatheredCopy j), auxiliaryBlockCompatibility _ (fun j => w j • E.S.reduce2 (F.gatheredCopy j)), Finset.card_insert_of_notMem hkNotMem2]
      rw [WeightedCopies2.vanishingTail_indicator_eq] at hQ ⊢
      set P := F.weightedCopySum (WeightedCopies2.cut2 w A)
      set Q := HasVanishingBaseTail.coordinateSubmodule Finset.univ (fun j => w j • E.S.reduce2 (F.gatheredCopy j)) A
      have ho := (h₁ E hE F hM (WeightedCopies2.cut2 w A) k' (WeightedCopies2.cutOut_le_one hw A)
        (WeightedCopies2.cutOut_of_not_mem w hkNotMem2))
      rw [he] at ho
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have hWeightNonneg : (0 : ℝ) ≤ w k' := (w k').2
      have hsq := ImportedHeightTransferSite.ReductionIndependence.dist_sq_reduce_box_le_gram_gap E.S (w k' • F.gatheredCopy k') P
      rw [ImportedHeightTransferSite.ReductionIndependence.reduction_smul3, inner_smul_left2, inner_smul_left2] at hsq
      have hMapAddDistLeTwoT : dist (E.S.reduce2 (w k' • F.gatheredCopy k' ⊞₂ P)) (w k' • E.S.reduce2 (F.gatheredCopy k') ⊞₂ E.S.reduce2 P) ≤ 2 * t := by
        have hMapAddDistNonneg := dist_nonneg (x := E.S.reduce2 (w k' • F.gatheredCopy k' ⊞₂ P)) (y := w k' • E.S.reduce2 (F.gatheredCopy k') ⊞₂ E.S.reduce2 P)
        have hb : dist (E.S.reduce2 (w k' • F.gatheredCopy k' ⊞₂ P)) (w k' • E.S.reduce2 (F.gatheredCopy k') ⊞₂ E.S.reduce2 P) ^ 2 ≤ (2 * t) ^ 2 := by
          have h3 : (w k' : ℝ) * pairing2 (E.S.reduce2 (F.gatheredCopy k')) (E.S.reduce2 P) - (w k') * pairing2 (F.gatheredCopy k') P ≤ 2 * t ^ 2 := by
            nlinarith [ho.1, ho.2]
          nlinarith
        nlinarith
      have hCommonSummandDist := dist_box_eq_of_compatible (w k' • E.S.reduce2 (F.gatheredCopy k')) (E.S.reduce2 P) (w k' • E.S.reduce2 (F.gatheredCopy k')) Q
      rw [dist_self, zero_add] at hCommonSummandDist
      have := dist_triangle (E.S.reduce2 (w k' • F.gatheredCopy k' ⊞₂ P)) (w k' • E.S.reduce2 (F.gatheredCopy k') ⊞₂ E.S.reduce2 P)
        (w k' • E.S.reduce2 (F.gatheredCopy k') ⊞₂ Q)
      push_cast
      linarith
  rw [HasVanishingBaseTail.partialSum_univ_eq_sum, HasVanishingBaseTail.partialSum_univ_eq_sum, Finset.card_univ, Fintype.card_fin] at key
  have hnum : (F.M : ℝ) * (2 * t) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := WeightedCopies2.mul_inv_pow_add_le_inv_pow2 (by linarith) hM (k + 1)
    have h2 := WeightedCopies2.two_mul_inv_pow_succ_le hDataZ k
    nlinarith
  exact key.trans hnum

end ZetaTheory.ZeroDensityData2

end
