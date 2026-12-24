/- Reading edition
Assuming a parameterized profile approximation hypothesis, finds κ ≥ 10 such that clipped
weighted threshold profiles satisfy the property with bound 2^h·m·(m·wd)·(200ℓ)^κ and
error m⁻³⁰.
-/

module
public import P.AuxiliaryBounds.R.RegularParameterRegime
public import P.AuxiliaryBounds.I.IteratedRampDefectBound
public import P.AuxiliaryBounds.I.IteratedRampProfileApproximation
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.H.HasPropertyMonotonicity
public import P.AuxiliaryBounds.T.ThresholdProfileTransferAssembly
public import P.AuxiliaryBounds.T.ThresholdLeavesFromProfileApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.RectangleRepresentation

set_option maxHeartbeats 800000 in
open ZeroEstimates.WeightedThresholdLeaves in
theorem threshold_leaves_of_profile_approx (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : ParameterizedProfileApproximation L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (g : ExtendedGridPoint) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd r : ℝ),
      w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd → r ∈ Set.Icc (1 / 2 : ℝ) 2 → IsAdmissibleModulus κ ω m ℓ S wd (2 * m) q →
      w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd r μ i / profileHeightBound (blockParam m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := iterated_ramp_profile_approximation L hR
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd r hEllParams hr hExtraParams
  have hEllFirst := hEllParams.1
  have hreg := hEllParams.growth_scale
  have hRegularity := hEllFirst.growth_scale
  have hHundredLeS : (100 : ℝ) ≤ S := hRegularity.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hMillionLeM : (10 : ℝ) ^ 6 ≤ m := hEllFirst.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hMillionLeM
  have hm0 : (0 : ℝ) < m := by linarith
  have hMPowLeS : ∀ j ≤ 40 * (c + 50), (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans hEllFirst.hMPowLe3
  have hMLeS : (m : ℝ) ≤ S := by simpa using hMPowLeS 1 (by omega)
  have hℓ : (200 : ℝ) ≤ ℓ := hEllFirst.hBaseBound9
  have hLogMLeEll : Real.log m ≤ ℓ := (Real.log_le_log hm0 hMLeS).trans hEllFirst.hLogBound32
  have hOneLeScaledEll : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have hScaledEllPowLeM : (200 * ℓ) ^ (c + 50) ≤ m := hEllFirst.hEllSqBound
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
  have hOneLeKReal : (1 : ℝ) ≤ k := hOneLeSPow.trans hEllFirst.hSkLe
  have hOneLeK : 1 ≤ k := by exact_mod_cast hOneLeKReal
  have hKRealPos : (0 : ℝ) < k := by linarith
  have hOneLeKMulS : (1 : ℝ) ≤ k * S := by nlinarith
  have hBetaLeGridValue : g.β ≤ g.scaledLevel2 Lp := by
    unfold ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2
    have h1 : 1 ≤ Real.exp (Lp * g.η) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.eta_pos.le)
    have := g.beta_pos
    nlinarith
  have hGridValuePos : 0 < g.scaledLevel2 Lp := lt_of_lt_of_le g.beta_pos hBetaLeGridValue
  have hBetaLeWidth : g.β ≤ wd := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * (c + 50) + 2) := one_le_pow₀ hm1
    have h2 := hEllFirst.hLowerLe
    nlinarith
  have hKMulKSPowLeWidth : (k : ℝ) * ((k : ℝ) * S) ^ (c + 50) ≤ wd := hEllFirst.hKPowLe.trans hBetaLeWidth
  have hOneLeKSPow : (1 : ℝ) ≤ ((k : ℝ) * S) ^ (c + 50) := one_le_pow₀ hOneLeKMulS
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

  have hTwoPowHLeTwoMSixth : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hEllFirst.hCastBound3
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
  have hLogQLeMEllSq : Real.log q ≤ m * ℓ ^ 2 := hExtraParams.2
  have hLogCeilSPowLe : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 1 + 20 * ℓ := by
    have h1 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have := Real.log_two_lt_d9
    have := hEllFirst.hLogBound32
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
    have h1 := hExtraParams.1 P hP
    have h2 : (0 : ℝ) ≤ (P : ℝ) ^ (2 * m) := by positivity
    calc 4 * (P : ℝ) ^ (2 * m) * S ^ 20 = (P : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := mul_le_mul_of_nonneg_left hX1 h2
      _ ≤ q := h1
  have hCardDLeEll : (Fintype.card w.D : ℝ) ≤ ℓ := w.card_index_le_scale.trans hEllParams.2.2
  have hLogQNonneg : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hLogQOneNonneg : 0 ≤ Real.log (q₁ : ℝ) := Real.log_natCast_nonneg q₁
  have hEllMulMSqEllLeMFourth : ℓ * (m * ℓ ^ 2) ≤ (m : ℝ) ^ 4 := by
    have h1 := mul_le_mul hEllLeM (mul_le_mul_of_nonneg_left hEllSqLeMSq hm0.le) (by positivity) hm0.le
    nlinarith
  have hTwiceMFourthLeMFifth : 2 * (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 5 := by
    calc 2 * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 5 := by ring
  have hMFifthLeS : (m : ℝ) ^ 5 ≤ S := hMPowLeS 5 (by omega)
  have hCardDMulLogQLeS : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul hCardDLeEll hLogQLeMEllSq hLogQNonneg (by linarith)).trans (hEllMulMSqEllLeMFourth.trans hMFourthLeS)
  have hCardDMulLogQOneLeS : (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S := by
    have h1 := mul_le_mul hCardDLeEll hLogQOneLeTwoMEllSq hLogQOneNonneg (by linarith)
    linarith
  have hSizeParamsQ : w.SizeParams ω S (2 * m) (fun _ : Fin (2 ^ h) => q) := fun _ => ⟨hCardDMulLogQLeS, hPrimePowScaledLeQ⟩
  have hSizeParamsQOne : w.SizeParams ω S (2 * m) (fun _ : Unit => q₁) :=
    fun _ => ⟨hCardDMulLogQOneLeS, fun P hP => (hPrimePowScaledLeQ P hP).trans hQLeQOne⟩
  have hOneLeY : (1 : ℝ) ≤ Y := hOneLeBasePow.trans hEllFirst.hXLo
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.weightSum3]; norm_num)
  have hLogYLeEll : Real.log Y ≤ ℓ := by
    have h1 := (hEllFirst.thin P₀ hP₀).1
    have h2 : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h1.le
    exact (Real.log_le_log (by linarith) h2).trans (hEllFirst.hLogPrimeLe2 P₀ hP₀)
  have hInvPowCondition : w.HasVanishingLift ω Y (S ^ c)⁻¹ :=
    Setup2.HasVanishingLift.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) hEllParams.2.1
  have hKMulKSPowCLeWidth : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeKMulS (by omega : c ≤ c + 50)) hKRealPos.le).trans hKMulKSPowLeWidth
  have hBasePowCLeY : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y := (pow_le_pow_right₀ hOneLeBase (by omega)).trans hEllFirst.hXLo
  have hper := fun B hB => threshold_block_parameter_bounds (Y := Y) (c := c) (k := k) (G := G) (r := r) (B := B) hMillionLeM hr hOneLeWidth hℓ hLogMLeEll
    hEllLeM hEllPowAddThreeLeM hB hsq hMFourthLeS hS1 hKRealPos hKMulKSPowCLeWidth hBasePowCLeY hEllFirst.hPowFourLe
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
    have hG := hEllFirst.hPowFourLe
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
          ZeroEstimates.thresholdProfile (ZeroEstimates.rampDefectProfile k (thresholdScale m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (sampleCount B)) β (fun _ => q₁)
      (∑ B ∈ Finset.Icc 2 (blockParam m),
        (((Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal : ℝ≥0) : ℝ) *
          ((sampleCount B : ℝ) * thresholdScale m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) + S ^ 30)
      (∑ B ∈ Finset.Icc 2 (blockParam m),
        ((((Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal : ℝ≥0) : ℝ) *
          (10 * (sampleCount B : ℝ) / S) + 1 / S) + 1 / S) :=
    hc w ω β S G ℓ (2 * m * ℓ ^ 2) Y (2 * m) k q₁ (Finset.Icc 2 (blockParam m)) (fun B => thresholdScale m wd r B)
      (fun B => B + 5) sampleCount (fun B => (Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal)
      hreg hEllParams.2.2 hInvPowCondition (by linarith) hEllFirst.hLogBound32 hEllFirst.hLogLeBound hLogYLeEll hTwoMCastLeSqrtS
      ((pow_le_pow_right₀ hS1 (by omega)).trans hEllFirst.hSkLe) hSizeParamsQOne hOneLeTwoMEllSq hLogQOneLeTwoMEllSq hTwoMEllSqLeSqrtS (hcard.trans hMLeS) hper hWeightedSumLeS
      (by rw [hCastWeightedSum]; have : (0 : ℝ) < S ^ 50 := by positivity
          linarith [hRegularity.2.1])
  have hPrimeSumFunction : (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (blockParam m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal •
          ZeroEstimates.thresholdProfile (ZeroEstimates.rampDefectProfile k (thresholdScale m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (sampleCount B)) =
      fun (_ : Nat.Primes) (_ : Unit) => fun i μ => (weightedThresholdSum m k wd r μ i).toNNReal := by
    funext P u i μ
    apply NNReal.coe_injective
    rw [weightedThresholdSum_eq_smul_sum (m := m) (k := k) (wd := wd) (r := r) i μ,
      Real.coe_toNNReal _ (weightedThreshold_nonneg m k wd r μ i)]
  rw [hPrimeSumFunction] at hPrimeSumCondition
  have hOneLeMSqScaledEllPow : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ (c + 50) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ hOneLeScaledEll)
  exact ZeroEstimates.Field.Quantitative2.WeightedThresholdLeaves.has_weighted_threshold_left_leaves hreg hMillionLeM hOneLeK hWidthPos hr0 hq₁ hSizeParamsQ hSizeParamsQOne hTwoPowHLeTwoMSixth hHLeFourteenM (hMPowLeS 50 (by omega))
    (by rw [hCastWeightedSum]) (hRealWeightedSum.trans hScaledWidthPowLeHalfProd) (hRealWeightedSum.trans hScaledMSqWidthPowLeHalfG) hFourSPowFortySevenLeWidth hOneLeMSqScaledEllPow he₀ hPrimeSumCondition

end ZeroEstimates.Field.Quantitative2
