/- Reading edition
Studies weight vectors taking one value at a chosen index and another elsewhere, computes
their sums of products and squares, and derives Gram and distance bounds for the
corresponding column combinations.
-/

module

public import P.Zeta.W.WeightedCopyGramBounds
import P.Zeta.R.ReductionGramMonotonicity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace TwoValueWeights

def wt {M : ℕ} (j : Fin M) (a b : ℝ≥0) : Fin M → ℝ≥0 := fun i => if i = j then a else b

theorem wt_le_one {M : ℕ} (j : Fin M) {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) : wt j a b ≤ 1 := by
  intro i
  unfold wt
  split_ifs
  · exact ha
  · exact hb

theorem wt_one_one {M : ℕ} (j : Fin M) : wt j 1 1 = 1 := by
  funext i
  simp [wt]

theorem wt_one_zero {M : ℕ} (j : Fin M) : wt j 1 0 = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h
    simp [wt]
  · simp [wt, h]

theorem sum_wt_mul_wt {M : ℕ} (j : Fin M) (a b a' b' : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) * wt j a' b' i = M * ((b : ℝ) * b') + ((a : ℝ) * a' - (b : ℝ) * b') := by
  have h : ∀ i, (wt j a b i : ℝ) * wt j a' b' i =
      (b : ℝ) * b' + if i = j then (a : ℝ) * a' - (b : ℝ) * b' else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem sum_wt_sq {M : ℕ} (j : Fin M) (a b : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) ^ 2 = M * (b : ℝ) ^ 2 + ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) := by
  have h : ∀ i, (wt j a b i : ℝ) ^ 2 = (b : ℝ) ^ 2 + if i = j then (a : ℝ) ^ 2 - (b : ℝ) ^ 2 else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem le_of_sq_bound {d a : ℝ} (ha : 0 ≤ a) (h : d ^ 2 ≤ a ^ 2) : d ≤ a := by
  nlinarith

theorem mul_inv_pow_le_inv_pow2 {Z x : ℝ} (hDataZ : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ (κ + 2)) (k : ℕ) :
    x * (Z ^ (k + κ + 2))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have hZPos : 0 < Z := lt_of_lt_of_le one_pos hDataZ
  have hZNeZero : Z ≠ 0 := hZPos.ne'
  calc x * (Z ^ (k + κ + 2))⁻¹ ≤ Z ^ (κ + 2) * (Z ^ (k + κ + 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos hZPos _).le)
    _ = (Z ^ k)⁻¹ := by
        rw [show Z ^ (k + κ + 2) = Z ^ k * Z ^ (κ + 2) by ring]
        field_simp

theorem six_mul_pow_le_pow_add_two {Z : ℝ} (hDataZ : 100 ≤ Z) (κ : ℕ) : 6 * Z ^ κ ≤ Z ^ (κ + 2) := by
  have hZPos : 0 ≤ Z := by linarith
  have hSixLeZMulZ : 6 ≤ Z * Z := by nlinarith
  calc 6 * Z ^ κ ≤ (Z * Z) * Z ^ κ := mul_le_mul_of_nonneg_right hSixLeZMulZ (pow_nonneg hZPos κ)
    _ = Z ^ (κ + 2) := by ring

end TwoValueWeights

theorem gram_total_column_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ j : Fin F.M, pairing2 (E.S.reduce2 F.C) (E.S.reduce2 (F.gatheredCopy j)) ≤ F.evalNorm ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := gram_bounds_of_zero_weight hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := gram_weighted_lower hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := norm_weighted_sq_le hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := column_norm_eq_base (L := L)
  obtain ⟨cBound, h₅⟩ := combination_flat_and_norm_le (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + cBound, fun E hE F hM j => ?_⟩
  have hBoundsFirst : E.withinBounds c₁ := hE.mono (by omega)
  have hWithinBoundsSecond : E.withinBounds c₂ := hE.mono (by omega)
  have hBoundsCThree : E.withinBounds c₃ := hE.mono (by omega)
  have hBoundsCFour : E.withinBounds c₄ := hE.mono (by omega)
  have hBoundsAux : E.withinBounds cBound := hE.mono (by omega)
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have hC : F.C = F.weightedCopySum (TwoValueWeights.wt j 1 1) := by rw [TwoValueWeights.wt_one_one, F.combination_one_eq_total]
  have hx : F.gatheredCopy j = F.weightedCopySum (TwoValueWeights.wt j 1 0) := by rw [TwoValueWeights.wt_one_zero, F.combination_single_eq_column]
  have hWeightLeOne : TwoValueWeights.wt j 1 1 ≤ 1 := TwoValueWeights.wt_le_one j le_rfl le_rfl
  have hBVal : TwoValueWeights.wt j 1 0 ≤ 1 := TwoValueWeights.wt_le_one j le_rfl zero_le_one
  have hw01 : TwoValueWeights.wt j 0 1 ≤ 1 := TwoValueWeights.wt_le_one j zero_le_one le_rfl
  have hnx : norm2 (F.gatheredCopy j) = F.evalNorm := h₄ E hBoundsCFour F j
  have hDistNonneg : 0 ≤ F.evalNorm := by rw [← hnx]; exact dist_nonneg
  have hDistLeZPow : F.evalNorm ≤ E.Z ^ (κ + 1) := by
    have := (h₅ E hBoundsAux F hM _ hBVal).2.2
    rwa [← hx, hnx] at this
  have hNormCSqLe : norm2 F.C ^ 2 ≤ F.M * F.evalNorm ^ 2 + r ^ 2 := by
    have := h₃ E hBoundsCThree F hM _ hWeightLeOne
    rw [TwoValueWeights.sum_wt_sq, he, ← hC] at this
    push_cast at this
    linarith
  have hny : norm2 (F.weightedCopySum (TwoValueWeights.wt j 0 1)) ^ 2 ≤ (F.M - 1) * F.evalNorm ^ 2 + r ^ 2 := by
    have := h₃ E hBoundsCThree F hM _ hw01
    rw [TwoValueWeights.sum_wt_sq, he] at this
    push_cast at this
    linarith
  have hLower19 : F.evalNorm ^ 2 - r ^ 2 ≤ pairing2 F.C (F.gatheredCopy j) := by
    have := h₂ E hWithinBoundsSecond F hM _ _ hWeightLeOne hBVal
    rw [TwoValueWeights.sum_wt_mul_wt, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  have hGramLower : (F.M - 1) * F.evalNorm ^ 2 - r ^ 2 ≤ pairing2 F.C (F.weightedCopySum (TwoValueWeights.wt j 0 1)) := by
    have := h₂ E hWithinBoundsSecond F hM _ _ hWeightLeOne hw01
    rw [TwoValueWeights.sum_wt_mul_wt, he, ← hC] at this
    push_cast at this
    linarith
  have hO := h₁ E hBoundsFirst F hM (TwoValueWeights.wt j 0 1) j hw01 (by simp [TwoValueWeights.wt])
  rw [he] at hO
  have hxy : pairing2 (F.gatheredCopy j) (F.weightedCopySum (TwoValueWeights.wt j 0 1)) ≤ r ^ 2 :=
    (AdditiveCouplingBounds.gram_le_gram_reduce E.S _ _).trans hO.1
  have hOneLeCardD2 : dist F.C (F.gatheredCopy j ⊞₂ F.weightedCopySum (TwoValueWeights.wt j 0 1)) ≤ 3 * r := by
    apply TwoValueWeights.le_of_sq_bound (by linarith)
    have hsq := dist_sq_eq_norm_sq_sub_inner F.C (F.gatheredCopy j ⊞₂ F.weightedCopySum (TwoValueWeights.wt j 0 1))
    have hMeasurable2 := normOf_box_sq (F.gatheredCopy j) (F.weightedCopySum (TwoValueWeights.wt j 0 1))
    have hInnerBox := inner_box_left_of_compatible F.C (F.gatheredCopy j) (F.weightedCopySum (TwoValueWeights.wt j 0 1))
    rw [hsq, hMeasurable2, hnx]
    linarith
  have hPowDvd : dist (E.S.reduce2 (F.gatheredCopy j ⊞₂ F.weightedCopySum (TwoValueWeights.wt j 0 1)))
      (E.S.reduce2 (F.gatheredCopy j) ⊞₂ E.S.reduce2 (F.weightedCopySum (TwoValueWeights.wt j 0 1))) ≤ 2 * r := by
    apply TwoValueWeights.le_of_sq_bound (by linarith)
    have hsq := ImportedHeightTransferSite.ReductionIndependence.dist_sq_reduce_box_le_gram_gap E.S (F.gatheredCopy j) (F.weightedCopySum (TwoValueWeights.wt j 0 1))
    linarith [hO.1, hO.2]
  have hD : dist (E.S.reduce2 F.C) (E.S.reduce2 (F.gatheredCopy j) ⊞₂ E.S.reduce2 (F.weightedCopySum (TwoValueWeights.wt j 0 1))) ≤ 5 * r := by
    have h1 := ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S F.C (F.gatheredCopy j ⊞₂ F.weightedCopySum (TwoValueWeights.wt j 0 1))
    have h2 := dist_triangle (E.S.reduce2 F.C) (E.S.reduce2 (F.gatheredCopy j ⊞₂ F.weightedCopySum (TwoValueWeights.wt j 0 1)))
      (E.S.reduce2 (F.gatheredCopy j) ⊞₂ E.S.reduce2 (F.weightedCopySum (TwoValueWeights.wt j 0 1)))
    linarith
  have hL := AuxiliaryTheory.MetricCone.inner_sub_le_norm_mul_dist (E.S.reduce2 (F.gatheredCopy j)) (E.S.reduce2 F.C)
    (E.S.reduce2 (F.gatheredCopy j) ⊞₂ E.S.reduce2 (F.weightedCopySum (TwoValueWeights.wt j 0 1)))
  rw [AuxiliaryTheory.MetricCone.MetricCone2.gram_box_self_right, ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict, hnx] at hL
  have hScaledDistBound := mul_le_mul_of_nonneg_left hD hDistNonneg
  have hnum : (5 * F.evalNorm + 1) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply TwoValueWeights.mul_inv_pow_le_inv_pow2 (by linarith)
    have hp1 : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
    have hZPowSucc : E.Z ^ (κ + 2) = E.Z ^ (κ + 1) * E.Z := by ring
    rw [hZPowSucc]
    nlinarith
  have hRSqLeR : r ^ 2 ≤ r := by nlinarith
  rw [inner_comm]
  linarith [hO.1]

theorem dist_scaled_combination_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (j : Fin F.M) (t : ℝ≥0), 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.reduce2 F.C ⊞₂ t • E.S.reduce2 (F.gatheredCopy j))
          ((1 + t) • E.S.reduce2 (F.weightedCopySum fun i => if i = j then 1 else (1 + t)⁻¹)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := gram_total_column_le hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := gram_weighted_lower hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := norm_weighted_sq_le hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := column_norm_eq_base (L := L)
  refine ⟨c₀ + c₂ + c₃ + c₄, fun E hE F hM j t hOneLeT hTUpper => ?_⟩
  have hBoundsBase : E.withinBounds c₀ := hE.mono (by omega)
  have hWithinBoundsSecond : E.withinBounds c₂ := hE.mono (by omega)
  have hBoundsCThree : E.withinBounds c₃ := hE.mono (by omega)
  have hBoundsCFour : E.withinBounds c₄ := hE.mono (by omega)
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have hOneLeTCast : (1 : ℝ) ≤ t := by exact_mod_cast hOneLeT
  have hTCastNonneg : (0 : ℝ) ≤ t := t.2
  have hsle : ((1 + t)⁻¹ : ℝ≥0) ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hs1 : (1 + (t : ℝ)) * (((1 + t)⁻¹ : ℝ≥0) : ℝ) = 1 := by
    have h1t : (0 : ℝ) < 1 + t := by positivity
    push_cast
    field_simp
  have hs0 : (0 : ℝ) ≤ (((1 + t)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  change dist _ ((1 + t) • E.S.reduce2 (F.weightedCopySum (TwoValueWeights.wt j 1 (1 + t)⁻¹))) ≤ _
  have hC : F.C = F.weightedCopySum (TwoValueWeights.wt j 1 1) := by rw [TwoValueWeights.wt_one_one, F.combination_one_eq_total]
  have hx : F.gatheredCopy j = F.weightedCopySum (TwoValueWeights.wt j 1 0) := by rw [TwoValueWeights.wt_one_zero, F.combination_single_eq_column]
  have hWeightLeOne : TwoValueWeights.wt j 1 1 ≤ 1 := TwoValueWeights.wt_le_one j le_rfl le_rfl
  have hBVal : TwoValueWeights.wt j 1 0 ≤ 1 := TwoValueWeights.wt_le_one j le_rfl zero_le_one
  have hWeightLeOne2 : TwoValueWeights.wt j 1 (1 + t)⁻¹ ≤ 1 := TwoValueWeights.wt_le_one j le_rfl hsle
  have hnx : norm2 (F.gatheredCopy j) = F.evalNorm := h₄ E hBoundsCFour F j
  have hMappedGramUpper : pairing2 (E.S.reduce2 F.C) (E.S.reduce2 (F.gatheredCopy j)) ≤ F.evalNorm ^ 2 + r ^ 2 := by
    have := h₀ E hBoundsBase F hM j
    rwa [he] at this
  have hGramUpper : pairing2 F.C (F.gatheredCopy j) ≤ F.evalNorm ^ 2 + r ^ 2 := (AdditiveCouplingBounds.gram_le_gram_reduce E.S _ _).trans hMappedGramUpper
  have hNormCSqLe : norm2 F.C ^ 2 ≤ F.M * F.evalNorm ^ 2 + r ^ 2 := by
    have := h₃ E hBoundsCThree F hM _ hWeightLeOne
    rw [TwoValueWeights.sum_wt_sq, he, ← hC] at this
    push_cast at this
    linarith
  have hLower19 : F.evalNorm ^ 2 - r ^ 2 ≤ pairing2 F.C (F.gatheredCopy j) := by
    have := h₂ E hWithinBoundsSecond F hM _ _ hWeightLeOne hBVal
    rw [TwoValueWeights.sum_wt_mul_wt, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  generalize hY : F.weightedCopySum (TwoValueWeights.wt j 1 (1 + t)⁻¹) = Y
  have hYNormSqUpper : norm2 Y ^ 2 ≤ (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2 + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2)) * F.evalNorm ^ 2 + r ^ 2 := by
    have := h₃ E hBoundsCThree F hM _ hWeightLeOne2
    rw [TwoValueWeights.sum_wt_sq, he, hY] at this
    simpa using this
  have hGramCenterLower : (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ))) * F.evalNorm ^ 2 - r ^ 2 ≤ pairing2 Y F.C := by
    have := h₂ E hWithinBoundsSecond F hM _ _ hWeightLeOne2 hWeightLeOne
    rw [TwoValueWeights.sum_wt_mul_wt, he, ← hC, hY] at this
    simpa using this
  have hGramBitLower : F.evalNorm ^ 2 - r ^ 2 ≤ pairing2 Y (F.gatheredCopy j) := by
    have := h₂ E hWithinBoundsSecond F hM _ _ hWeightLeOne2 hBVal
    rw [TwoValueWeights.sum_wt_mul_wt, he, ← hx, hY] at this
    simpa using this
  generalize hs : (((1 + t)⁻¹ : ℝ≥0) : ℝ) = s at hs1 hs0 hYNormSqUpper hGramCenterLower
  have hOneLeCardD2 : dist (E.S.reduce2 F.C ⊞₂ t • E.S.reduce2 (F.gatheredCopy j)) (E.S.reduce2 (F.C ⊞₂ t • F.gatheredCopy j)) ≤ 2 * t * r := by
    rw [dist_comm]
    apply TwoValueWeights.le_of_sq_bound (mul_nonneg (by positivity) hr0)
    have hsq := ImportedHeightTransferSite.ReductionIndependence.dist_sq_reduce_box_le_gram_gap E.S F.C (t • F.gatheredCopy j)
    rw [ImportedHeightTransferSite.ReductionIndependence.reduction_smul3, inner_smul_right2, inner_smul_right2] at hsq
    have h2 : (t : ℝ) * pairing2 (E.S.reduce2 F.C) (E.S.reduce2 (F.gatheredCopy j)) - t * pairing2 F.C (F.gatheredCopy j) ≤ t * (2 * r ^ 2) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) hTCastNonneg
    have h3 : (t : ℝ) * (2 * r ^ 2) ≤ t * t * (2 * r ^ 2) := by
      have : (t : ℝ) ≤ t * t := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have hPowDvd : dist (F.C ⊞₂ t • F.gatheredCopy j) ((1 + t) • Y) ≤ 2 * (1 + t) * r := by
    apply TwoValueWeights.le_of_sq_bound (mul_nonneg (by positivity) hr0)
    have hsq := dist_sq_eq_norm_sq_sub_inner (F.C ⊞₂ t • F.gatheredCopy j) ((1 + t) • Y)
    have hMeasurable2 := normOf_box_sq F.C (t • F.gatheredCopy j)
    rw [normOf_smul, inner_smul_right2, inner_comm (F.C ⊞₂ t • F.gatheredCopy j) Y] at hsq
    rw [normOf_smul, inner_smul_right2, hnx] at hMeasurable2
    have hInnerBox := inner_box_left_of_compatible Y F.C (t • F.gatheredCopy j)
    rw [inner_smul_right2] at hInnerBox
    rw [hsq, hMeasurable2]
    push_cast at hInnerBox ⊢
    have hA : (1 + (t : ℝ)) ^ 2 * norm2 Y ^ 2 ≤
        (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.evalNorm ^ 2 + r ^ 2) :=
      mul_le_mul_of_nonneg_left hYNormSqUpper (by positivity)
    have hB0 : (F.M * s + (1 - s)) * F.evalNorm ^ 2 - r ^ 2 + t * (F.evalNorm ^ 2 - r ^ 2) ≤ pairing2 Y (F.C ⊞₂ t • F.gatheredCopy j) := by
      have := mul_le_mul_of_nonneg_left hGramBitLower hTCastNonneg
      linarith
    have hB : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.evalNorm ^ 2 - r ^ 2 + t * (F.evalNorm ^ 2 - r ^ 2)) ≤
        (1 + t) * pairing2 Y (F.C ⊞₂ t • F.gatheredCopy j) :=
      mul_le_mul_of_nonneg_left hB0 (by positivity)
    have hTGramUpper : (t : ℝ) * pairing2 F.C (F.gatheredCopy j) ≤ t * (F.evalNorm ^ 2 + r ^ 2) := mul_le_mul_of_nonneg_left hGramUpper hTCastNonneg
    have hScaledSqEq : (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.evalNorm ^ 2 + r ^ 2) =
        (F.M + (1 + t) ^ 2 - 1) * F.evalNorm ^ 2 + (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * ((1 + t) * s + 1) * F.evalNorm ^ 2 * hs1
    have hScaledLinearEq : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.evalNorm ^ 2 - r ^ 2 + t * (F.evalNorm ^ 2 - r ^ 2)) =
        (F.M + t) * F.evalNorm ^ 2 + t * (1 + t) * F.evalNorm ^ 2 - (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * F.evalNorm ^ 2 * hs1
    have hTSqRSqNonneg : 0 ≤ (t : ℝ) ^ 2 * r ^ 2 := by positivity
    linarith only [hA, hB, hTGramUpper, hScaledSqEq, hScaledLinearEq, hNormCSqLe, hTSqRSqNonneg]
  have hMappedDistUpper : dist (E.S.reduce2 (F.C ⊞₂ t • F.gatheredCopy j)) ((1 + t) • E.S.reduce2 Y) ≤ 2 * (1 + t) * r := by
    rw [← ImportedHeightTransferSite.ReductionIndependence.reduction_smul3]
    exact (ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S _ _).trans hPowDvd
  have hnum : (2 + 4 * (t : ℝ)) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply TwoValueWeights.mul_inv_pow_le_inv_pow2 (by linarith)
    have hZPowerEstimate := TwoValueWeights.six_mul_pow_le_pow_add_two hDataZ κ
    linarith
  have hDistTriangle := dist_triangle (E.S.reduce2 F.C ⊞₂ t • E.S.reduce2 (F.gatheredCopy j)) (E.S.reduce2 (F.C ⊞₂ t • F.gatheredCopy j))
    ((1 + t) • E.S.reduce2 Y)
  linarith


end ZetaTheory.ZeroDensityData2

end
