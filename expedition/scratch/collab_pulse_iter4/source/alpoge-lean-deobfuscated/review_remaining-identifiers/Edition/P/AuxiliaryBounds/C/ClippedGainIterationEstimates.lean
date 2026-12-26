/- Reading edition
Proves that clipped gain functions are measurable and at most one, iterates stay
admissible and bounded, iterates are logarithmically Lipschitz, and an explicit polynomial
height bound holds for parameters.
-/

module
public import P.AuxiliaryBounds.P.PositivePathHypothesisStatement
public import P.AuxiliaryBounds.R.RampDefectProfileHypothesis
public import P.ZeroEstimates.Q.QuadraticBarrierForThresholdIteration
public import P.ZeroEstimates.P.PrimePowerGainLogContinuity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.ClippedGainIteration
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem clipped_gain_le_one {t lam : ℝ} (hl : 0 < lam) (μ : ℝ) : signedRampDifference t lam μ ≤ 1 := by
  unfold signedRampDifference clippedRamp positivePartSlope
  have h1 := min_le_left (1 : ℝ) (max μ 0 / t)
  have h2 : 0 ≤ max μ 0 / lam := div_nonneg (le_max_right _ _) hl.le
  linarith

theorem measurable_clipped_gain (t lam : ℝ) : Measurable (signedRampDifference t lam) := by
  unfold signedRampDifference clippedRamp positivePartSlope
  fun_prop

theorem iterate_admissible_of_measurable {γ : ℝ → ℝ} (hGammaMeasurable3 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (r : ℕ)
    {m : ℕ} (hm : B ≤ m) : IsDecreasingProfile m (thresholdProfile γ (1 / (2 * (B : ℝ))) r) := by
  refine ⟨fun i => ?_, ⟨((r : ℝ) / 4).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact (ThresholdIteration.measurable_iterate hGammaMeasurable3 _ r i).real_toNNReal
  · exact Real.toNNReal_le_toNNReal (ThresholdIteration.iterateBound_le_quarter (hγ μ) (by positivity) r i)
  · exact Real.toNNReal_le_toNNReal (ThresholdIteration.iterate_antitone (by positivity) r (Nat.le_succ i))
  · funext μ
    show (ThresholdIteration.thresholdIterate (γ μ) _ r i).toNNReal = 0
    rw [ThresholdIteration.iterate_eq_zero_of_cutoff_le (hγ μ) hB r (hm.trans hi)]
    simp

theorem iterate_le_quarter_steps {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (thresholdProfile γ e r i μ : ℝ) ≤ r / 4 := by
  show ((ThresholdIteration.thresholdIterate (γ μ) e r i).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal _ (ThresholdIteration.iterate_nonneg _ _ _ _)]
  exact ThresholdIteration.iterateBound_le_quarter (hγ μ) he r i

theorem iterate_le_succ_add_positive_gain (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (thresholdProfile γ e r i μ : ℝ) ≤ thresholdProfile γ e r (i + 1) μ + max (γ μ) 0 := by
  show ((ThresholdIteration.thresholdIterate (γ μ) e r i).toNNReal : ℝ) ≤ ((ThresholdIteration.thresholdIterate (γ μ) e r (i + 1)).toNNReal : ℝ) + _
  rw [Real.coe_toNNReal _ (ThresholdIteration.iterate_nonneg _ _ _ _), Real.coe_toNNReal _ (ThresholdIteration.iterate_nonneg _ _ _ _)]
  exact ThresholdIteration.iterate_le_succ_add_gain he r i

theorem iterate_log_lipschitz {t lam : ℝ} (ht : 0 < t) (hTLeLam : t ≤ lam) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') :
    |(thresholdProfile (signedRampDifference t lam) e r i μ : ℝ) - thresholdProfile (signedRampDifference t lam) e r i μ'| ≤ r / 2 * |Real.log μ - Real.log μ'| := by
  have hc : ∀ x, (thresholdProfile (signedRampDifference t lam) e r i x : ℝ) = ThresholdIteration.thresholdIterate (signedRampDifference t lam x) e r i := fun x =>
    Real.coe_toNNReal _ (ThresholdIteration.iterate_nonneg _ _ _ _)
  rw [hc, hc]
  have h1 := ThresholdIteration.iterate_abs_diff_le_gain_diff (γ := signedRampDifference t lam μ) (γ' := signedRampDifference t lam μ') he r i
  have hg : ∀ x, 0 < x → signedRampDifference t lam x = PrimePowerApproximation.thresholdGain t lam x := by
    intro x hx
    unfold signedRampDifference clippedRamp positivePartSlope PrimePowerApproximation.thresholdGain
    rw [max_eq_left hx.le]
    ring
  have h2 := PrimePowerApproximation.positive_gain_log_lipschitz ht hTLeLam hμ hμ'
  rw [← hg μ hμ, ← hg μ' hμ'] at h2
  calc _ ≤ (r : ℝ) / 4 * |max (signedRampDifference t lam μ) 0 - max (signedRampDifference t lam μ') 0| := h1
    _ ≤ (r : ℝ) / 4 * (2 * |Real.log μ - Real.log μ'|) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem scaled_gain_iterate_eq {k : ℕ} {lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    thresholdProfile (rampDefectProfile k lam) e N = thresholdProfile (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) e N := by
  funext i μ
  show (ThresholdIteration.thresholdIterate (rampDefectProfile k lam μ) e N i).toNNReal =
    (ThresholdIteration.thresholdIterate (signedRampDifference (lam / k) ((k : ℝ) * (lam / k)) μ) e N i).toNNReal
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hOneLeKReal : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases le_or_gt 0 μ with hμ | hμ
  · have : rampDefectProfile k lam μ = signedRampDifference (lam / k) ((k : ℝ) * (lam / k)) μ := by
      unfold rampDefectProfile signedRampDifference clippedRamp positivePartSlope
      rw [max_eq_left hμ, mul_div_cancel₀ lam hk'.ne', div_div_eq_mul_div]
      ring
    rw [this]
  · have h1 : rampDefectProfile k lam μ ≤ 0 := by
      unfold rampDefectProfile
      have hx : μ * k / lam ≤ μ / lam := div_le_div_of_nonneg_right (by nlinarith) hl.le
      have hm := min_le_right (1 : ℝ) (μ * k / lam)
      have hTwoMuDivLam : 2 * μ / lam = 2 * (μ / lam) := by ring
      rw [hTwoMuDivLam]
      linarith
    have h2 : signedRampDifference (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 0 := by
      unfold signedRampDifference clippedRamp positivePartSlope
      rw [max_eq_right hμ.le]
      simp
    rw [ThresholdIteration.iterate_eq_zero_of_gain_nonpos h1 he, ThresholdIteration.iterate_eq_zero_of_gain_nonpos h2 he]

theorem gain_iterate_zero (γ : ℝ → ℝ) (e : ℝ) : thresholdProfile γ e 0 = 0 := by
  funext i μ
  show (ThresholdIteration.thresholdIterate (γ μ) e 0 i).toNNReal = 0
  simp [ThresholdIteration.thresholdIterate]

theorem local_digit_zero_one (H N' : ℕ) : Loc (packedDigitValue H N') := by
  refine ⟨{digitIndex H 0, digitIndex N' 1}, fun x y hxy => ?_⟩
  have h0 : x (digitIndex H 0) = y (digitIndex H 0) := hxy _ (by simp)
  have h1 : x (digitIndex N' 1) = y (digitIndex N' 1) := hxy _ (by simp)
  simp only [packedDigitValue, lift2, coord2]
  rw [h0, h1]

theorem local_digit_two_one (N' : ℕ) : Loc (digitDifference N') := by
  refine ⟨{digitIndex N' 2, digitIndex N' 1}, fun x y hxy => ?_⟩
  have h0 : x (digitIndex N' 2) = y (digitIndex N' 2) := hxy _ (by simp)
  have h1 : x (digitIndex N' 1) = y (digitIndex N' 1) := hxy _ (by simp)
  simp only [digitDifference, lift2, coord2]
  rw [h0, h1]

theorem height_bound_or_degenerate {S G L z lam Y Q N : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ L)
    (hLogSLe4 : Real.log S ≤ L) (hLogGLe3 : Real.log G ≤ L) (hLogYLe3 : Real.log Y ≤ L) (hY : 1 ≤ Y) (hOneLeZ6 : 1 ≤ z)
    (hZLeSqrt : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (hLamLowerBound : S ^ 40 ≤ lam) :
    N * ((S ^ 30 + 240 * lam * (40 * Real.sqrt (2 * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 4 * 10 ^ 8 * N * lam * z * L ^ 3 := by
  set σ := Real.sqrt (2 * Real.log Q + 2) with hσ
  have hLogQNonneg : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hσ2 : σ ^ 2 = 2 * Real.log Q + 2 := Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hSigmaPos : 0 < σ := by linarith
  have hSigmaSqLe : σ ^ 2 ≤ 16 * z := by rw [hσ2]; linarith
  have hS0 : 0 < S := by linarith
  have hZPos : 0 < z := by linarith
  have hLogZLeHalfL : Real.log z ≤ L / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log hZPos hZLeSqrt
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have hLogSigmaLeTwoL : Real.log σ ≤ 2 * L := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * z) := Real.log_le_log (by positivity) hSigmaSqLe
    have h3 : Real.log (16 * z) = Real.log 16 + Real.log z := Real.log_mul (by norm_num) hZPos.ne'
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have hLogSigmaNonneg : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul hSigmaPos.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with hAEq5
  have hANonneg : 0 ≤ A := by rw [hAEq5, hA]; linarith
  have hALeFiveL : A ≤ 5 * L := by rw [hAEq5, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have hRhoNonneg : 0 ≤ ρ := by positivity
  have hTwoLeSigmaL : 2 ≤ σ * L := by
    have := mul_le_mul hσ1 hL2 (by norm_num) hSigmaPos.le
    linarith
  have hRhoLe : ρ ≤ 202 * σ * L := by
    have : σ * A ≤ σ * (5 * L) := mul_le_mul_of_nonneg_left hALeFiveL hSigmaPos.le
    rw [hρ]; linarith
  have hRhoSqLe : ρ ^ 2 ≤ 652864 * z * L ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * L) ^ 2 := pow_le_pow_left₀ hRhoNonneg hRhoLe 2
    have h2 : (202 * σ * L) ^ 2 = 40804 * σ ^ 2 * L ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * L ^ 2 ≤ 40804 * (16 * z) * L ^ 2 := by
      have := sq_nonneg L
      gcongr
    linarith
  have hLogFourYLeTwoL : Real.log (2 * (2 * Y)) ≤ 2 * L := by
    rw [show (2 : ℝ) * (2 * Y) = 4 * Y by ring, Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    linarith
  have hLogFourYNonneg : 0 ≤ Real.log (2 * (2 * Y)) := Real.log_nonneg (by linarith)
  have hLamNonneg : 0 ≤ lam := le_trans (by positivity) hLamLowerBound
  have hT : 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ 313374720 * (lam * z * L ^ 3) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * z * L ^ 2) := mul_le_mul_of_nonneg_left hRhoSqLe hLamNonneg
    have h2 : lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ lam * (652864 * z * L ^ 2) * (2 * L) :=
      mul_le_mul h1 hLogFourYLeTwoL hLogFourYNonneg (by positivity)
    have h3 : lam * (652864 * z * L ^ 2) * (2 * L) = 1305728 * (lam * z * L ^ 3) := by ring
    linarith
  have hNNonneg : 0 ≤ N := by linarith
  have hSThirtyLeLam : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hLamLowerBound
  have hEightLeLCube : 8 ≤ L ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 3
    norm_num at this; linarith
  have hEightLeZLCube : 8 ≤ z * L ^ 3 := by
    have := mul_le_mul hOneLeZ6 hEightLeLCube (by norm_num) hZPos.le
    linarith
  have hEightLamLeLamZLCube : 8 * lam ≤ lam * z * L ^ 3 := by
    have := mul_le_mul_of_nonneg_left hEightLeZLCube hLamNonneg
    linarith
  have hNMulTBound := mul_le_mul_of_nonneg_left hT hNNonneg
  have hNMulSThirtyLeNLam := mul_le_mul_of_nonneg_left hSThirtyLeLam hNNonneg
  have hNMulAuxBound := mul_le_mul_of_nonneg_left hEightLamLeLamZLCube hNNonneg
  have hSThirtyLeNMul : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + 3 * S ^ 30 := by ring
  have hR : 4 * 10 ^ 8 * N * lam * z * L ^ 3 = 400000000 * (N * (lam * z * L ^ 3)) := by ring
  have hReorderNFactor : N * (313374720 * (lam * z * L ^ 3)) = 313374720 * (N * (lam * z * L ^ 3)) := by ring
  have hNEightLamReassoc : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [hReorderNFactor] at hNMulTBound
  rw [hNEightLamReassoc] at hNMulAuxBound
  have hX : 0 ≤ N * (lam * z * L ^ 3) := by positivity
  linarith

theorem log_auxiliary_size_le_seven_mul {S z : ℝ} {Y q n : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) (hq : 1 ≤ q) (hn : 6 ≤ n)
    (hnz : (n : ℝ) ≤ z) (hNLogYLeZ : n * Real.log Y ≤ z) (hqz : Real.log q ≤ z) (hTwentyLogSLeZ : 20 * Real.log S ≤ z) :
    Real.log ((Y * (max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊) : ℕ) : ℝ) ≤ 7 * z := by
  have hOneLeYReal : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hOneLeQReal : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hSixLeNReal : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hOneLeSPow : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hc1 : (1 : ℝ) ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := hOneLeSPow.trans (Nat.le_ceil _)
  have hM1 : (1 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by
    exact_mod_cast hq.trans (le_max_left _ _)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hLogYNonneg : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hOneLeYReal
  have hA : Real.log (Y : ℝ) ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) hLogYNonneg
    linarith
  have hB : Real.log ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) ≤ 4 * z := by
    rcases le_total q ((2 * Y) ^ (n + 6)) with h | h
    · rw [max_eq_right h]
      push_cast
      rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)]
      have h1 : ((n + 6 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
      have h2 : 0 ≤ Real.log 2 + Real.log (Y : ℝ) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      have h4 := mul_le_mul_of_nonneg_left hLogTwoLeOne (show (0 : ℝ) ≤ 2 * n by linarith)
      nlinarith
    · rw [max_eq_left h]
      linarith
  have hC : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * z := by
    have h1 : ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      linarith
    have h2 : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ Real.log (2 * S ^ 20) :=
      Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  push_cast at hB
  linarith

end ZeroEstimates.ClippedGainIteration
