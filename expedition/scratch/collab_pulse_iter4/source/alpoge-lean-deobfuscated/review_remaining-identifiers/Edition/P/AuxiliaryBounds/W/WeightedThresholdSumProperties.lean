/- Reading edition
Establishes positivity and size bounds for the ratio (B+5)/(B+1) and related scales, then
proves the weighted threshold sum is nonnegative, antitone, measurable, vanishing for
small μ and explicit for large μ.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightRegimeAndThresholdSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates

open ZeroEstimates.RectangleRepresentation

theorem shiftRatio_pos (B : ℕ) : 0 < bandGain B := by
  unfold bandGain
  positivity

theorem one_le_shiftRatio (B : ℕ) : 1 ≤ bandGain B := by
  unfold bandGain
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem shiftRatio_le_seven_thirds {B : ℕ} (hB : 2 ≤ B) : bandGain B ≤ 7 / 3 := by
  unfold bandGain
  have h2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem invStep_pos (B : ℕ) : 0 < bandStep B := by
  unfold bandStep
  positivity

theorem shiftRatio_mul_inv_eq_invStep (B : ℕ) : bandGain B * (1 / (2 * ((B : ℝ) + 5))) = bandStep B := by
  unfold bandGain bandStep
  rw [div_mul_div_comm, mul_one, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem quadScale_pos (B₁ : ℕ) : (0 : ℝ) < rectangleScale B₁ := by
  unfold rectangleScale
  positivity

theorem thresholdScale_pos (m : ℕ) {wd r : ℝ} (hVarPos : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B) :
    0 < thresholdScale m wd r B := by
  unfold thresholdScale
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  exact div_pos (mul_pos (mul_pos (mul_pos (shiftRatio_pos B) (quadScale_pos _)) hr) hVarPos) (by positivity)

theorem shiftRatio_mul_ratio_eq (m : ℕ) {wd r : ℝ} (hVarPos : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B)
    (μ : ℝ) :
    bandGain B * (2 * μ / thresholdScale m wd r B) = 4 * B * (μ / (r * wd)) / rectangleScale (blockParam m) := by
  unfold thresholdScale
  have hg := (shiftRatio_pos B).ne'
  have hW := (quadScale_pos (blockParam m)).ne'
  have hB' : (B : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem iterateBound_max_zero (γ e : ℝ) (N : ℕ) : ThresholdIteration.thresholdIterate (max γ 0) e N = ThresholdIteration.thresholdIterate γ e N := by
  unfold ThresholdIteration.thresholdIterate
  rw [show ThresholdIteration.doubleLowerThreshold (max γ 0) e = ThresholdIteration.doubleLowerThreshold γ e from funext (threshold_max_gain_zero γ e)]

theorem shiftRatio_mul_iterateBound (γ : ℝ) (B N i : ℕ) :
    bandGain B * ThresholdIteration.thresholdIterate γ (1 / (2 * ((B : ℝ) + 5))) N i = ThresholdIteration.thresholdIterate (bandGain B * γ) (bandStep B) N i := by
  rw [← shiftRatio_mul_inv_eq_invStep B, iterateBound_smul (shiftRatio_pos B)]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem logWeight_nonneg2 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) :=
  mul_nonneg (Real.log_nonneg (by have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
                                  linarith))
    (by linarith [invStep_pos B])

theorem rampDefect_le (k : ℕ) (lam μ : ℝ) : rampDefectProfile k lam μ ≤ 1 - 2 * μ / lam := by
  unfold rampDefectProfile
  have := min_le_left 1 (μ * k / lam)
  linarith

theorem weightedThreshold_le_sum (m k : ℕ) {wd r : ℝ} (hVarPos : 0 < wd) (hr : 0 < r) (μ : ℝ) (i : ℕ) :
    weightedThresholdSum m k wd r μ i ≤ weightedIterateProfile (blockParam m) (μ / (r * wd)) i := by
  unfold weightedThresholdSum weightedIterateProfile
  apply Finset.sum_le_sum
  intro B hB
  have hB1 : 1 ≤ B := le_trans (by norm_num) (Finset.mem_Icc.1 hB).1
  rw [mul_assoc, shiftRatio_mul_iterateBound]
  apply mul_le_mul_of_nonneg_left _ (logWeight_nonneg2 B)
  apply iterateBound_monotone_gain _ _ _ i
  unfold adjustedBandGain
  apply le_max_of_le_left
  have h1 := mul_le_mul_of_nonneg_left (rampDefect_le k (thresholdScale m wd r B) μ) (shiftRatio_pos B).le
  rw [mul_sub, mul_one, shiftRatio_mul_ratio_eq m hVarPos hr hB1] at h1
  exact h1

theorem weightedThreshold_eq_of_large {m k : ℕ} {wd r j₀ μ : ℝ} (hVarPos : 0 < wd) (hr : 0 < r) (hRadiusBound8 : r ≤ 2)
    (hk : 2 * ((m : ℝ) * wd) ≤ k * j₀) (hμ : j₀ ≤ μ) (i : ℕ) :
    weightedThresholdSum m k wd r μ i = weightedIterateProfile (blockParam m) (μ / (r * wd)) i := by
  unfold weightedThresholdSum weightedIterateProfile
  apply Finset.sum_congr rfl
  intro B hB
  have hBLower2 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) hBLower2
  have hBUpper3 : B ≤ blockParam m := (Finset.mem_Icc.1 hB).2
  have hLamLowerBound := thresholdScale_pos m hVarPos hr hB1
  have hW : (rectangleScale (blockParam m) : ℝ) ≤ m := by
    have h3 : 1 ≤ m / 4 := by unfold blockParam at hBUpper3; omega
    have : rectangleScale (blockParam m) ≤ m := by
      unfold rectangleScale blockParam
      have := Nat.mul_div_le m 4
      omega
    exact_mod_cast this
  have hScaleBound33 : thresholdScale m wd r B ≤ μ * k := by
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hBLower2
    have hg := shiftRatio_le_seven_thirds hBLower2
    have hg0 := (shiftRatio_pos B).le
    have h1 : thresholdScale m wd r B ≤ 2 * ((m : ℝ) * wd) := by
      unfold thresholdScale
      rw [div_le_iff₀ (by positivity)]
      have hWeightNonneg : (0 : ℝ) ≤ rectangleScale (blockParam m) := (quadScale_pos _).le
      have e1 : bandGain B * rectangleScale (blockParam m) ≤ 7 / 3 * m :=
        mul_le_mul hg hW hWeightNonneg (by norm_num)
      have e2 : bandGain B * rectangleScale (blockParam m) * r ≤ 7 / 3 * m * 2 :=
        mul_le_mul e1 hRadiusBound8 hr.le (by positivity)
      have hMulLe57 := mul_le_mul_of_nonneg_right e2 hVarPos.le
      have hmw : 0 ≤ (m : ℝ) * wd := by positivity
      have hScaledBLe := mul_le_mul_of_nonneg_left hB' hmw
      linarith
    have h2 : (k : ℝ) * j₀ ≤ k * μ := mul_le_mul_of_nonneg_left hμ (by positivity)
    linarith
  have hMinEqOne : min 1 (μ * k / thresholdScale m wd r B) = 1 :=
    min_eq_left ((one_le_div hLamLowerBound).2 hScaleBound33)
  have hMaxEq : max (bandGain B * rampDefectProfile k (thresholdScale m wd r B) μ) 0 =
      adjustedBandGain (blockParam m) B (μ / (r * wd)) := by
    unfold adjustedBandGain rampDefectProfile
    rw [hMinEqOne]
    congr 1
    rw [show 2 * (1 : ℝ) - 1 - 2 * μ / thresholdScale m wd r B = 1 - 2 * μ / thresholdScale m wd r B by ring, mul_sub,
      mul_one, shiftRatio_mul_ratio_eq m hVarPos hr hB1]
  rw [mul_assoc, shiftRatio_mul_iterateBound, ← iterateBound_max_zero, hMaxEq]

theorem weightedThreshold_eq_zero_of_small {m k : ℕ} {wd r μ : ℝ} (hVarPos : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (hμ : μ ≤ r * wd / (2 * k)) (i : ℕ) : weightedThresholdSum m k wd r μ i = 0 := by
  unfold weightedThresholdSum
  apply Finset.sum_eq_zero
  intro B hB
  have hBLower2 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) hBLower2
  have hBUpper3 : B ≤ blockParam m := (Finset.mem_Icc.1 hB).2
  have hLamLowerBound := thresholdScale_pos m hVarPos hr hB1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hScaleBound33 : 2 * (r * wd) ≤ thresholdScale m wd r B := by
    unfold thresholdScale
    have hB' : (0 : ℝ) < B := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hW : 4 * ((B : ℝ) + 1) ≤ rectangleScale (blockParam m) := by
      unfold rectangleScale
      have : (B : ℝ) ≤ blockParam m := by exact_mod_cast hBUpper3
      push_cast
      linarith
    have hg := one_le_shiftRatio B
    have hrw : 0 < r * wd := mul_pos hr hVarPos
    have e1 : 4 * ((B : ℝ) + 1) ≤ bandGain B * rectangleScale (blockParam m) := by
      nlinarith [(quadScale_pos (blockParam m)).le]
    nlinarith
  have hneg : rampDefectProfile k (thresholdScale m wd r B) μ ≤ 0 := by
    unfold rampDefectProfile
    have hm1 := min_le_right 1 (μ * k / thresholdScale m wd r B)
    rcases le_or_gt μ 0 with h0 | h0
    · have e1 : μ * k / thresholdScale m wd r B ≤ μ / thresholdScale m wd r B := by
        apply div_le_div_of_nonneg_right _ hLamLowerBound.le
        nlinarith
      have e2 : μ / thresholdScale m wd r B ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hLamLowerBound.le
      have hMulLe57 : 2 * μ / thresholdScale m wd r B = 2 * (μ / thresholdScale m wd r B) := by ring
      linarith
    · have e1 : μ * k ≤ r * wd / 2 := by
        have hKPos : (0 : ℝ) < k := by linarith
        rw [le_div_iff₀ (by positivity), mul_comm] at hμ
        nlinarith
      have e2 : μ * k / thresholdScale m wd r B ≤ 1 / 4 := by
        rw [div_le_iff₀ hLamLowerBound]
        linarith
      have hMulLe57 : 0 ≤ 2 * μ / thresholdScale m wd r B := div_nonneg (by linarith) hLamLowerBound.le
      linarith
  have hle : bandGain B * rampDefectProfile k (thresholdScale m wd r B) μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (shiftRatio_pos B).le hneg
  rw [mul_assoc, shiftRatio_mul_iterateBound, iterateBound_zero_of_gain_nonpos hle (invStep_pos B).le]
  simp

theorem weightedThreshold_nonneg (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : 0 ≤ weightedThresholdSum m k wd r μ i := by
  unfold weightedThresholdSum
  apply Finset.sum_nonneg
  intro B _
  exact mul_nonneg (mul_nonneg (logWeight_nonneg2 B) (shiftRatio_pos B).le) (iterateBound_nonneg _ _ _ i)

theorem weightedThreshold_antitone (m k : ℕ) (wd r μ : ℝ) : Antitone (weightedThresholdSum m k wd r μ) := by
  intro i j hij
  unfold weightedThresholdSum
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (iterateBound_antitone _ _ _ hij) (mul_nonneg (logWeight_nonneg2 B) (shiftRatio_pos B).le)

theorem weightedThreshold_measurable (m k : ℕ) (wd r : ℝ) (i : ℕ) : Measurable fun μ : ℝ => weightedThresholdSum m k wd r μ i := by
  unfold weightedThresholdSum
  apply Continuous.measurable
  apply continuous_finsetSum
  intro B _
  apply continuous_const.mul
  apply (iterateBound_continuous_gain _ _ _).comp
  unfold rampDefectProfile
  fun_prop

end ZeroEstimates
