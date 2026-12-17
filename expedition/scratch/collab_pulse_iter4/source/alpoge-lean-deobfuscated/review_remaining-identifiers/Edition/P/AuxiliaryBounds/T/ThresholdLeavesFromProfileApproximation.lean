/- Reading edition
Uses parameterized profile approximation to obtain a uniform exponent for weighted
threshold left leaf estimates with error at most m⁻³⁰.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightRegimeAndThresholdSums
public import P.ZeroEstimates.C.ClampedRampPartition
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.D.DecreasingProfileClosureFacts
public import P.AuxiliaryBounds.W.WeightedThresholdSumProperties
public import P.AuxiliaryBounds.L.LayeredProfileSlicingApprox
public import P.ZeroEstimates.W.WeightedIterateProfileBounds
public import P.ZeroEstimates.Q.QuadraticBarrierIterateContraction
public import P.AuxiliaryBounds.T.ThresholdIterationProfiles
public import P.AuxiliaryBounds.W.WeightedThresholdSumBounds
public import P.AuxiliaryBounds.W.WeightedThresholdLeafEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open ZeroEstimates.RectangleRepresentation


set_option maxHeartbeats 800000 in
open ZeroEstimates.WeightedThresholdLeaves in
theorem threshold_leaves_of_profile_approx (hR : ParameterizedProfileApproximation) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : Setup2) (ω : PrimeWeights2) (g : ExtendedGridPoint) (L m h k Y q : ℕ) [NeZero q] (ℓ S G wd r : ℝ),
      RegimeParams κ ω g L m h k Y ℓ S G wd → r ∈ Set.Icc (1 / 2 : ℝ) 2 → IsAdmissibleModulus κ ω m ℓ S wd (2 * m) q →
      w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd r μ i / profileHeightBound (blockParam m))).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := iterated_ramp_profile_approximation hR
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω g L m h k Y q _ ℓ S G wd r hSize hr hGrowth
  have hreg := hSize.growth_scale
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hMillionLeM : (10 : ℝ) ^ 6 ≤ m := hSize.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hMillionLeM
  have hm0 : (0 : ℝ) < m := by linarith
  have hMPowLeS : ∀ j ≤ 40 * (c + 50), (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans hSize.hMPowLe3
  have hMLeS : (m : ℝ) ≤ S := by simpa using hMPowLeS 1 (by omega)
  have hℓ : (200 : ℝ) ≤ ℓ := hSize.hBaseBound9
  have hLogMLeEll : Real.log m ≤ ℓ := (Real.log_le_log hm0 hMLeS).trans hSize.hLogBound32
  have hOneLeScaledEll : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have hScaledEllPowLeM : (200 * ℓ) ^ (c + 50) ≤ m := hSize.hEllSqBound
  have hEllLeM : ℓ ≤ m := by
    have : 200 * ℓ ≤ (200 * ℓ) ^ (c + 50) := by
      simpa using pow_le_pow_right₀ hOneLeScaledEll (show 1 ≤ c + 50 by omega)
    linarith
  have hEllPowAddThreeLeM : ℓ ^ (c + 3) ≤ m := by
    have h1 : ℓ ^ (c + 3) ≤ (200 * ℓ) ^ (c + 3) := pow_le_pow_left₀ (by linarith) (by linarith) _
    exact h1.trans ((pow_le_pow_right₀ hOneLeScaledEll (by omega)).trans hScaledEllPowLeM)
  have hEllPowScaledLe : 24000 * ℓ ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := by
    have h1 : (200 * ℓ) ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := pow_le_pow_right₀ hOneLeScaledEll (by omega)
    have h2 : (200 : ℝ) ^ 4 ≤ 200 ^ (c + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 0 ≤ ℓ ^ (c + 4) := by positivity
    rw [mul_pow] at h1
    nlinarith
  have hEllPowAddFourLeMSq : ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 := by
    rw [pow_succ, sq]
    exact mul_le_mul hEllPowAddThreeLeM hEllLeM (by linarith) (by linarith)
  have hOneLeSPow : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have hOneLeKReal : (1 : ℝ) ≤ k := hOneLeSPow.trans hSize.hSkLe
  have hOneLeK : 1 ≤ k := by exact_mod_cast hOneLeKReal
  have hKRealPos : (0 : ℝ) < k := by linarith
  have hOneLeKS : (1 : ℝ) ≤ k * S := by nlinarith
  have hBetaLeGridValue : g.β ≤ g.scaledLevel2 L := by
    unfold ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2
    have h1 : 1 ≤ Real.exp (L * g.η) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.eta_pos.le)
    have := g.beta_pos
    nlinarith
  have hGridValuePos : 0 < g.scaledLevel2 L := lt_of_lt_of_le g.beta_pos hBetaLeGridValue
  have hBetaLeWidth : g.β ≤ wd := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * (c + 50) + 2) := one_le_pow₀ hm1
    have h2 := hSize.hLowerLe
    nlinarith
  have hKMulKSPowLeWidth : (k : ℝ) * ((k : ℝ) * S) ^ (c + 50) ≤ wd := hSize.hKPowLe.trans hBetaLeWidth
  have hOneLeKSPow : (1 : ℝ) ≤ ((k : ℝ) * S) ^ (c + 50) := one_le_pow₀ hOneLeKS
  have hKSPowLeWidth : ((k : ℝ) * S) ^ (c + 50) ≤ wd := by nlinarith
  have hSPowLeWidth : S ^ (c + 50) ≤ wd :=
    (pow_le_pow_left₀ hS0.le (by nlinarith) _).trans hKSPowLeWidth
  have hOneLeWidth : (1 : ℝ) ≤ wd := hOneLeSPow.trans hSPowLeWidth
  have hWidthPos : (0 : ℝ) < wd := by linarith
  have hFourSPowFortySevenLeWidth : 4 * S ^ 47 ≤ wd := by
    have h1 : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
    have h2 : S ^ 50 = S ^ 3 * S ^ 47 := by ring
    have h3 : (4 : ℝ) ≤ S ^ 3 := (by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hHundredLeS 3)
    have h4 : (0 : ℝ) ≤ S ^ 47 := by positivity
    nlinarith
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  have hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S := by
    have h1 : ((m : ℝ) ^ 4) ^ 2 ≤ S := by rw [← pow_mul]; exact hMPowLeS 8 (by omega)
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have hMCubeLeFourth : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ hm1 (by omega)
  have hMSqLeCube : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ hm1 (by omega)
  have hMLeMSq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hMSqLeS : (m : ℝ) ^ 2 ≤ S := hMPowLeS 2 (by omega)
  have hMFourthLeS : (m : ℝ) ^ 4 ≤ S := hMPowLeS 4 (by omega)

  have hTwoPowHLeTwoMSixth : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hSize.hCastBound3
  have hh := height_le_of_two_pow_le hm1 hTwoPowHLeTwoMSixth hLogMLeEll
  have hHLeFourteenM : (h : ℝ) ≤ 14 * m := by linarith
  have hTwoPowHPos : (0 : ℝ) < 2 ^ h := by positivity
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  haveI : NeZero q₁ := ⟨Nat.mul_ne_zero (NeZero.ne q) (pow_ne_zero _ (by omega))⟩
  have hOneLeCeilSPow : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by exact_mod_cast hceil
  have hQOneCast : (q₁ : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * h) := by rw [hq₁]; push_cast; ring
  have hQLeQOne : (q : ℝ) ≤ q₁ := by
    rw [hQOneCast]; exact le_mul_of_one_le_right hQPos.le (one_le_pow₀ hOneLeCeilSPow)
  have hLogQLeMEllSq : Real.log q ≤ m * ℓ ^ 2 := hGrowth.2
  have hLogCeilSPowLe : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 1 + 20 * ℓ := by
    have h1 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have := Real.log_two_lt_d9
    have := hSize.hLogBound32
    push_cast at h2
    linarith
  have hLogCeilSPowNonneg : 0 ≤ Real.log (⌈S ^ 20⌉₊ : ℝ) := Real.log_nonneg hOneLeCeilSPow
  have hLogQOneLeTwoMEllSq : Real.log q₁ ≤ 2 * m * ℓ ^ 2 := by
    rw [hQOneCast, Real.log_mul hQPos.ne' (by positivity), Real.log_pow]
    have h1 : ((2 * h : ℕ) : ℝ) * Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) := by
      push_cast
      linarith [mul_le_mul hh hLogCeilSPowLe hLogCeilSPowNonneg (by linarith : (0 : ℝ) ≤ 2 + 12 * ℓ)]
    have h2 : 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) ≤ m * ℓ ^ 2 := by
      have : (10 : ℝ) ^ 6 * ℓ ^ 2 ≤ m * ℓ ^ 2 := mul_le_mul_of_nonneg_right hMillionLeM (sq_nonneg _)
      nlinarith
    linarith
  have hEllSqLeMSq : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hEllLeM 2
  have hTwoMCubeLeFourth : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm ((m : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hz3 : 2 * m * ℓ ^ 2 ≤ 2 * (m : ℝ) ^ 3 := by
    calc 2 * m * ℓ ^ 2 ≤ 2 * m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hEllSqLeMSq (by positivity)
      _ = 2 * (m : ℝ) ^ 3 := by ring
  have hTwoMEllSqLeSqrtS : 2 * m * ℓ ^ 2 ≤ Real.sqrt S := hz3.trans (hTwoMCubeLeFourth.trans hsq)
  have hTwoMEllSqLeS : 2 * m * ℓ ^ 2 ≤ S := hz3.trans (hTwoMCubeLeFourth.trans hMFourthLeS)
  have hOneLeEllSq : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ (by linarith)
  have hOneLeMEllSq : (1 : ℝ) ≤ m * ℓ ^ 2 := by simpa using mul_le_mul hm1 hOneLeEllSq zero_le_one (by linarith)
  have hOneLeTwoMEllSq : (1 : ℝ) ≤ 2 * m * ℓ ^ 2 := by linarith
  have hMEllSqLeS : m * ℓ ^ 2 ≤ S := by linarith
  have hOneLeMSqWidth : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hOneLeWidth
  have hFourSLeBase : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    calc 4 * S = 4 * 1 * S := by ring
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by gcongr
  have hOneLeBase : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by linarith
  have hX1 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := by
    have h2 : (4 * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 := pow_le_pow_left₀ (by positivity) hFourSLeBase _
    have h3 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) :=
      pow_le_pow_right₀ hOneLeBase (by omega)
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hOneLeBasePow : (1 : ℝ) ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := one_le_pow₀ hOneLeBase
  have hPrimePowScaledLeQ : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ (2 * m) * S ^ 20 ≤ q := fun P hP => by
    have h1 := hGrowth.1 P hP
    have h2 : (0 : ℝ) ≤ (P : ℝ) ^ (2 * m) := by positivity
    calc 4 * (P : ℝ) ^ (2 * m) * S ^ 20 = (P : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := mul_le_mul_of_nonneg_left hX1 h2
      _ ≤ q := h1
  have hSizeParamsQ : SizeParams ω S (2 * m) (fun _ : Fin (2 ^ h) => q) := fun _ => ⟨hLogQLeMEllSq.trans hMEllSqLeS, hPrimePowScaledLeQ⟩
  have hSizeParamsQOne : SizeParams ω S (2 * m) (fun _ : Unit => q₁) :=
    fun _ => ⟨hLogQOneLeTwoMEllSq.trans hTwoMEllSqLeS, fun P hP => (hPrimePowScaledLeQ P hP).trans hQLeQOne⟩
  have hOneLeY : (1 : ℝ) ≤ Y := hOneLeBasePow.trans hSize.hXLo
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.weightSum3]; norm_num)
  have hLogYLeEll : Real.log Y ≤ ℓ := by
    have h1 := (hSize.thin P₀ hP₀).1
    have h2 : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h1.le
    exact (Real.log_le_log (by linarith) h2).trans (hSize.hLogPrimeLe2 P₀ hP₀)
  have hThinInvSPow : ω.InDyadicRange Y (S ^ c)⁻¹ := fun P hP => by
    obtain ⟨h1, h2⟩ := hSize.thin P hP
    refine ⟨h1, h2.trans ?_⟩
    have : (S ^ (c + 50))⁻¹ ≤ (S ^ c)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hKMulKSPowCLeWidth : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeKS (by omega : c ≤ c + 50)) hKRealPos.le).trans hKMulKSPowLeWidth
  have hBasePowCLeY : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y := (pow_le_pow_right₀ hOneLeBase (by omega)).trans hSize.hXLo
  have hper := fun B hB => threshold_block_parameter_bounds (Y := Y) (c := c) (k := k) (G := G) (r := r) (B := B) hMillionLeM hr hOneLeWidth hℓ hLogMLeEll
    hEllLeM hEllPowAddThreeLeM hB hsq hMFourthLeS hS1 hKRealPos hKMulKSPowCLeWidth hBasePowCLeY hSize.hPowFourLe
  have hWeightToNNRealCast : ∀ B : ℕ, (((Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal : ℝ≥0) : ℝ) =
      Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B := fun B =>
    Real.coe_toNNReal _ (layer_weight_nonneg B)
  obtain ⟨hs1, hSecondBound⟩ := weighted_layer_sums_le hMillionLeM hr hWidthPos hℓ hLogMLeEll
  have hcard : ((Finset.Icc 2 (blockParam m)).card : ℝ) ≤ m := by
    have : (Finset.Icc 2 (blockParam m)).card ≤ m := by rw [Nat.card_Icc]; unfold blockParam; omega
    exact_mod_cast this
  have hScaledEllMLeS : 910 * ℓ * m ≤ S := by
    have h1 := mul_le_mul_of_nonneg_right hEllLeM hm0.le
    have h2 := mul_le_mul_of_nonneg_right (show (910 : ℝ) ≤ m by linarith) (sq_nonneg (m : ℝ))
    linarith
  have hWeightedSumLeS : ∑ B ∈ Finset.Icc 2 (blockParam m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal : ℝ≥0) : ℝ) * (sampleCount B : ℝ) ≤ S := by
    simp only [hWeightToNNRealCast]; linarith
  have hEllPowNonneg : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg (by linarith) c
  have hCastWeightedSum : ∑ B ∈ Finset.Icc 2 (blockParam m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal : ℝ≥0) : ℝ) *
        ((sampleCount B : ℝ) * thresholdScale m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) =
      (∑ B ∈ Finset.Icc 2 (blockParam m), Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B *
        (sampleCount B : ℝ) * thresholdScale m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) := by
    simp only [hWeightToNNRealCast]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hRealWeightedSum : (∑ B ∈ Finset.Icc 2 (blockParam m), Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B *
        (sampleCount B : ℝ) * thresholdScale m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) ≤ 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by
    have hTwoMEllSqPowNonneg : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 * ℓ ^ c := mul_nonneg (by positivity) hEllPowNonneg
    calc _ ≤ (6000 * ℓ ^ 2 * m * wd) * (2 * m * ℓ ^ 2 * ℓ ^ c) := mul_le_mul_of_nonneg_right hs1 hTwoMEllSqPowNonneg
      _ = 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by ring
  have hScaledMSqWidthPowLeHalfG : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ G / 2 := by
    have s1 := mul_le_mul_of_nonneg_left hEllPowAddFourLeMSq (by positivity : (0 : ℝ) ≤ 12000 * (m : ℝ) ^ 2 * wd)
    have hB : (100 : ℝ) ≤ (m : ℝ) ^ 4 * wd ^ 3 := by
      have := mul_le_mul (show (100 : ℝ) ≤ (m : ℝ) ^ 4 by linarith) (one_le_pow₀ hOneLeWidth : (1 : ℝ) ≤ wd ^ 3)
        (by norm_num) (by positivity)
      linarith
    have s2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd)
    have e1 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * ((m : ℝ) ^ 4 * wd * ((m : ℝ) ^ 4 * wd ^ 3)) := by ring
    have e2 : 12000 * (m : ℝ) ^ 2 * wd * (m : ℝ) ^ 2 = 12000 * ((m : ℝ) ^ 4 * wd) := by ring
    have hG := hSize.hPowFourLe
    have hMFourthWidthNonneg : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd := by positivity
    linarith
  have hScaledWidthPowLeHalfProd : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ (c + 50) / 2 := by
    have := mul_le_mul_of_nonneg_left hEllPowScaledLe (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd)
    linarith
  have he₀ : ∑ B ∈ Finset.Icc 2 (blockParam m),
      ((((Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (sampleCount B : ℝ) / S) + 1 / S) + 1 / S ≤ 9200 * (m : ℝ) ^ 2 / S := by
    simp only [hWeightToNNRealCast]
    have hsplit : ∑ B ∈ Finset.Icc 2 (blockParam m), (Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) *
        bandGain B * (10 * (sampleCount B : ℝ) / S) + 1 / S) = (10 / S) * ∑ B ∈ Finset.Icc 2 (blockParam m),
        Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B * (sampleCount B : ℝ) +
        ((Finset.Icc 2 (blockParam m)).card : ℝ) * (1 / S) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsplit]
    have e1 : 10 / S * (∑ B ∈ Finset.Icc 2 (blockParam m), Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) *
        bandGain B * (sampleCount B : ℝ)) + ((Finset.Icc 2 (blockParam m)).card : ℝ) * (1 / S) + 1 / S =
        (10 * (∑ B ∈ Finset.Icc 2 (blockParam m), Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) *
        bandGain B * (sampleCount B : ℝ)) + ((Finset.Icc 2 (blockParam m)).card : ℝ) + 1) / S := by ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ hS0.le
    have h1 := mul_le_mul_of_nonneg_right hEllLeM hm0.le
    linarith
  have hTwoMCastLeSqrtS : ((2 * m : ℕ) : ℝ) ≤ Real.sqrt S := by push_cast; linarith
  have hPrimeSumCondition : w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (blockParam m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal •
          thresholdProfile (rampDefectProfile k (thresholdScale m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (sampleCount B)) (fun _ => q₁)
      (∑ B ∈ Finset.Icc 2 (blockParam m),
        (((Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal : ℝ≥0) : ℝ) *
          ((sampleCount B : ℝ) * thresholdScale m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) + S ^ 30)
      (∑ B ∈ Finset.Icc 2 (blockParam m),
        ((((Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal : ℝ≥0) : ℝ) *
          (10 * (sampleCount B : ℝ) / S) + 1 / S) + 1 / S) :=
    hc w ω S G ℓ (2 * m * ℓ ^ 2) Y (2 * m) k q₁ (Finset.Icc 2 (blockParam m)) (fun B => thresholdScale m wd r B)
      (fun B => B + 5) sampleCount (fun B => (Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal)
      hreg hThinInvSPow (by linarith) hSize.hLogBound32 hSize.hLogLeBound hLogYLeEll hTwoMCastLeSqrtS
      ((pow_le_pow_right₀ hS1 (by omega)).trans hSize.hSkLe) hSizeParamsQOne hOneLeTwoMEllSq hLogQOneLeTwoMEllSq hTwoMEllSqLeSqrtS (hcard.trans hMLeS) hper hWeightedSumLeS
      (by rw [hCastWeightedSum]; have : (0 : ℝ) < S ^ 50 := by positivity
          linarith [hreg.2.1])
  have hPrimeSumFunction : (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (blockParam m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal •
          thresholdProfile (rampDefectProfile k (thresholdScale m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (sampleCount B)) =
      fun (_ : Nat.Primes) (_ : Unit) => fun i μ => (weightedThresholdSum m k wd r μ i).toNNReal := by
    funext P u i μ
    apply NNReal.coe_injective
    rw [weightedThresholdSum_eq_smul_sum (m := m) (k := k) (wd := wd) (r := r) i μ,
      Real.coe_toNNReal _ (weightedThreshold_nonneg m k wd r μ i)]
  rw [hPrimeSumFunction] at hPrimeSumCondition
  have hOneLeMSqScaledEllPow : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ (c + 50) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ hOneLeScaledEll)
  exact has_weighted_threshold_left_leaves hreg hMillionLeM hOneLeK hWidthPos hr0 hq₁ hSizeParamsQ hSizeParamsQOne hTwoPowHLeTwoMSixth hHLeFourteenM (hMPowLeS 50 (by omega))
    (by rw [hCastWeightedSum]) (hRealWeightedSum.trans hScaledWidthPowLeHalfProd) (hRealWeightedSum.trans hScaledMSqWidthPowLeHalfG) hFourSPowFortySevenLeWidth hOneLeMSqScaledEllPow he₀ hPrimeSumCondition

end ZeroEstimates
