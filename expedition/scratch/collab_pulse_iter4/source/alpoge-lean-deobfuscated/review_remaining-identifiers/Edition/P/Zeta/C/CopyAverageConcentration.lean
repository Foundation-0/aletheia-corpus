/- Reading edition
Proves elementary inverse-power inequalities and shows the average of auxiliary copies
concentrates, bounding its squared norm by the variance over M and each copy's squared
distance.
-/

module

public import P.Zeta.C.CopyFrameDefinitions
public import P.Zeta.F.FinsetBoxSumBasics
public import P.Zeta.W.WeightedBoxSumCombinations
public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.O.OmittedComponentGramBounds
public import P.Zeta.W.WeightedCopyGramBounds
public import P.Zeta.B.BusemannAlmostAdditivityBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CopyAveraging

theorem mul_inv_pow_add_le_inv_pow2 {Z x : ℝ} (hDataZ : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have hZPos : 0 < Z := lt_of_lt_of_le one_pos hDataZ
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

def indicator2 {M : ℕ} (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then 1 else 0

theorem bool_indicator_le_one {M : ℕ} (A : Finset (Fin M)) : indicator2 A ≤ 1 := by
  intro j
  unfold indicator2
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem single_one_le_one {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem inv_le_one' {M : ℕ} : (fun _ : Fin M => (M : ℝ≥0)⁻¹) ≤ 1 := by
  intro j
  exact inv_le_one_of_one_le₀ (by exact_mod_cast j.pos)

theorem vanishingTail_indicator_eq {E : ZeroDensityData2 L} (F : E.CopyFrame) (A : Finset (Fin F.M)) :
    HasVanishingBaseTail.coordinateSubmodule Finset.univ F.gatheredCopy A = F.weightedCopySum (indicator2 A) := by
  unfold HasVanishingBaseTail.coordinateSubmodule CopyFrame.weightedCopySum indicator2
  congr 1
  funext j
  split_ifs <;> simp

theorem sum_inv_sq_mul {M : ℕ} (x : ℝ) : (∑ _j : Fin M, (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2) * x = x / M := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_inv,
    NNReal.coe_natCast]
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · simp [h0]
  · have : (M : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp

theorem sum_single_mul_inv {M : ℕ} (j : Fin M) :
    (∑ i : Fin M, ((Pi.single j 1 : Fin M → ℝ≥0) i : ℝ) * (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = (M : ℝ)⁻¹ := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

end CopyAveraging

theorem sum_copy_b_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ n : E.S.X, E.S.volume3 n = 0 → dist n ImportedChain.o ≤ E.A * E.Z ^ κ →
        ∑ j, E.S.b (F.gatheredCopy j) n ≤ E.S.b F.C n + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := busemann_box_add_ge (L := L) (κ + 1) (k + κ)
  obtain ⟨c₂, h₂⟩ := gram_bounds_of_zero_weight hH κ (k' + 1)
  obtain ⟨c₃, h₃⟩ := combination_flat_and_norm_le (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM n hnMem hnd => ?_⟩
  have hWithinBoundsFirst : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hWithinBoundsSecond : E.withinBounds c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hBounds15 : E.withinBounds c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have hDataZ : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hMNonneg : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hβ : 0 ≤ E.g.β := E.g.betaPos.le
  set δ : ℝ := E.g.β * (E.Z ^ (k + κ))⁻¹ with hδ
  have hDistLe : dist n ImportedChain.o ≤ E.A * E.Z ^ (κ + 1) :=
    hnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeZ (Nat.le_succ κ)) (E.A).2)
  have hBZero : E.S.b 0 n = 0 := by
    have e := E.S.stageFactor.busemann_smul_shift 0 0 (0 : E.w.W.M.F) n
    rw [MetricCone.smul_zero2, Filtration2.translate_zero, NNReal.coe_zero, zero_mul] at e
    exact e
  have key : ∑ j ∈ Finset.univ, E.S.b (F.gatheredCopy j) n ≤
      E.S.b (HasVanishingBaseTail.coordinateSubmodule Finset.univ F.gatheredCopy Finset.univ) n + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * δ := by
    refine HasVanishingBaseTail.finset_box_induction Finset.univ (fun A => ∑ j ∈ A, E.S.b (F.gatheredCopy j) n ≤
      E.S.b (HasVanishingBaseTail.coordinateSubmodule Finset.univ F.gatheredCopy A) n + (A.card : ℝ) * δ) ?_ ?_
    · simp [HasVanishingBaseTail.coordinate_sum_empty, hBZero]
    · intro A k₀ _ _ hkNotMem hIH hQ
      show ∑ j ∈ insert k₀ A, E.S.b (F.gatheredCopy j) n ≤
        E.S.b (HasVanishingBaseTail.coordinateSubmodule Finset.univ F.gatheredCopy (insert k₀ A)) n + ((insert k₀ A).card : ℝ) * δ
      rw [hIH _ F.gatheredCopy, Finset.sum_insert hkNotMem, Finset.card_insert_of_notMem hkNotMem, CopyAveraging.vanishingTail_indicator_eq]
      rw [CopyAveraging.vanishingTail_indicator_eq] at hQ
      obtain ⟨-, hSingleBound, hSingleGram⟩ := h₃ E hBounds15 F hM (Pi.single k₀ 1) (CopyAveraging.single_one_le_one k₀)
      rw [F.combination_single_eq_column] at hSingleBound hSingleGram
      obtain ⟨-, hIndicBound, hIndicGram⟩ := h₃ E hBounds15 F hM (CopyAveraging.indicator2 A) (CopyAveraging.bool_indicator_le_one A)
      have ho := h₂ E hWithinBoundsSecond F hM (CopyAveraging.indicator2 A) k₀ (CopyAveraging.bool_indicator_le_one A) (by simp [CopyAveraging.indicator2, hkNotMem])
      have hGramDiff : pairing2 (E.S.reduce2 (F.gatheredCopy k₀)) (E.S.reduce2 (F.weightedCopySum (CopyAveraging.indicator2 A))) - pairing2 (F.gatheredCopy k₀) (F.weightedCopySum (CopyAveraging.indicator2 A)) ≤
          (E.Z ^ k')⁻¹ := by
        have := CopyAveraging.two_mul_inv_pow_succ_le hDataZ k'
        linarith [ho.1, ho.2]
      have hs := h₁ E hWithinBoundsFirst (F.gatheredCopy k₀) (F.weightedCopySum (CopyAveraging.indicator2 A)) n hSingleBound hIndicBound hSingleGram hIndicGram hGramDiff hnMem hDistLe
      push_cast
      linarith
  rw [HasVanishingBaseTail.partialSum_univ_eq_sum, Finset.card_univ, Fintype.card_fin] at key
  have hC : coneSum Finset.univ F.gatheredCopy = F.C := rfl
  rw [hC] at key
  have hnum : (F.M : ℝ) * δ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hδ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (CopyAveraging.mul_inv_pow_add_le_inv_pow2 hOneLeZ hM k) hβ
  linarith

theorem dist_copy_mean_sq_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, dist (F.gatheredCopy j) F.averageCopy ^ 2 ≤ F.varianceTerm + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := norm_weighted_sq_le hH κ (k + 2)
  obtain ⟨c₂, h₂⟩ := gram_weighted_lower hH κ (k + 2)
  obtain ⟨c₃, h₃⟩ := column_norm_eq_base (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM j => ?_⟩
  have hWithinBoundsFirst : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hWithinBoundsSecond : E.withinBounds c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hBounds15 : E.withinBounds c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have hDataZ : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hn := h₁ E hWithinBoundsFirst F hM _ CopyAveraging.inv_le_one'
  rw [F.combination_uniform_eq_mean, CopyAveraging.sum_inv_sq_mul] at hn
  have hi := h₂ E hWithinBoundsSecond F hM (Pi.single j 1) _ (CopyAveraging.single_one_le_one j) CopyAveraging.inv_le_one'
  rw [F.combination_single_eq_column, F.combination_uniform_eq_mean, CopyAveraging.sum_single_mul_inv] at hi
  have hd := dist_sq_eq_norm_sq_sub_inner (F.gatheredCopy j) F.averageCopy
  rw [h₃ E hBounds15 F j] at hd
  have he : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have a := CopyAveraging.two_mul_inv_pow_succ_le hDataZ (k + 1)
    have b := CopyAveraging.two_mul_inv_pow_succ_le hDataZ k
    have c0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
    linarith
  have hρ : F.varianceTerm = F.evalNorm ^ 2 * (1 - (F.M : ℝ)⁻¹) := rfl
  rw [hρ]
  have hDivEqInvMul : F.evalNorm ^ 2 / F.M = (F.M : ℝ)⁻¹ * F.evalNorm ^ 2 := by rw [div_eq_inv_mul]
  rw [hDivEqInvMul] at hn
  nlinarith

theorem norm_mean_sq_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
      norm2 F.averageCopy ^ 2 ≤ F.evalNorm ^ 2 / F.M + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := norm_weighted_sq_le hH κ k
  refine ⟨c₁, fun E hE F hM => ?_⟩
  have hn := h₁ E hE F hM _ CopyAveraging.inv_le_one'
  rwa [F.combination_uniform_eq_mean, CopyAveraging.sum_inv_sq_mul] at hn

end ZetaTheory.ZeroDensityData2

end
