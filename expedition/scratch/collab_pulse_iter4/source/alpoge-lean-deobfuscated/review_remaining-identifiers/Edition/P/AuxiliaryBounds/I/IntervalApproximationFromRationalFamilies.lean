/- Reading edition
Records monotonicity of the bound predicate in its constants and in the scale parameter,
and shows rational approximant families yield interval profile approximation over a Galois
number field.
-/

module
public import P.AuxiliaryBounds.I.IteratedRampDefectBound
public import P.AuxiliaryBounds.G.GaloisSingleLayerStatement
public import P.AuxiliaryBounds.F.FieldIntervalApproximationTransfer
public import P.ZeroEstimates.P.PrimePowerGainScaleChoices
public import P.ZeroEstimates.Q.QuadraticBarrierForThresholdIteration
public import P.ZeroEstimates.P.PrimePowerGainLogContinuity
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.ZeroEstimates.L.LargeParameterPowerAndRoundingBounds
public import P.ZeroEstimates.R.RoundedScaleRatioEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.LargeParameterEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem has_unit_mono_bounds {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.Has2 ω S n a β q B e) (hB : B ≤ B')
    (he : e ≤ e') : w.Has2 ω S n a β q B' e' := fun X hX => (h X hX).mono hB he

private theorem has_mono_scale {w : Setup2 L} {ω : PrimeWeights2} {S₁ S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.Has2 ω S₁ n a β q B e) (h₁ : 1 ≤ S₁)
    (h₂ : S₁ ≤ S) : w.Has2 ω S n a β q B e := fun X hX => Setup2.HasWeightedApprox.mono_of_one_le h₁ h₂ (h X hX)

theorem derived_main (h : ParameterizedProfileApproximation L) : IntervalProfileApproximation L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨3000 * (c + 1) ^ 2 + 60000, ?_⟩
  intro w ω β S G T lo hi Y n j q _ hreg hDLeT hT hTS hThin hNormY hj hjn hlo hX hlh hY hΛ hq hQLeT
  set C : ℕ := 3000 * (c + 1) ^ 2 + 60000 with hCEq
  have hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C := le_rfl
  clear_value C
  have hOneLeC : 1 ≤ C := by omega
  have hcLeC : c ≤ C := by
    have : c + 1 ≤ (c + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hLoPos : (0 : ℝ) < lo := by linarith
  have hhi : (1 : ℝ) ≤ hi := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hTGeOne : (1 : ℝ) ≤ T := by linarith
  have hCardDLeT : (Fintype.card w.D : ℝ) ≤ T := w.reduction8.filtrationScore_le_genericInner.trans hDLeT
  have hCardDMulLeTPow : ∀ x : ℝ, 0 ≤ x → x ≤ T ^ 12 → (Fintype.card w.D : ℝ) * x ≤ T ^ 24 := fun x hx0 hx =>
    calc (Fintype.card w.D : ℝ) * x ≤ T * T ^ 12 := mul_le_mul hCardDLeT hx hx0 hTPos.le
      _ = T ^ 13 := by ring
      _ ≤ T ^ 24 := pow_le_pow_right₀ hTGeOne (by norm_num)
  have hDPowTenLeTPow : w.supportedSet ^ 10 ≤ T ^ 24 :=
    (pow_le_pow_left₀ (by linarith [w.reduction8.hundred]) hDLeT 10).trans (pow_le_pow_right₀ hTGeOne (by norm_num))
  have hConstLeTSq : w.supportedSet ≤ T ^ 2 := hDLeT.trans (le_self_pow₀ hTGeOne (by norm_num))
  obtain ⟨hCAux, hNLeT, hTLeY, hSizeAux, hScaleInput⟩ := params_le_T hOneLeC hS hhi (hj.trans hjn) hNormY hY hq hQLeT
  have hJLeT : (j : ℝ) ≤ T := le_trans (by exact_mod_cast hjn) hNLeT
  obtain ⟨hHundredLeSOne, hScaleBase, hScaleCondition, hLambdaLower, hScaleLe, hStepAux, hScaleAux, h12⟩ := auxiliary_scale_power_log_bounds hC hT hCAux hTS hhi hScaleInput hS
  have hScaledRegularity : w.GrowthScale ω (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) :=
    ⟨⟨hHundredLeSOne, hScaleBase, hScaleCondition, hLambdaLower.trans hΛ⟩, hreg.2.1, hDPowTenLeTPow⟩
  obtain ⟨hNPowerBound, hTwoLe, hNPrimeBound, hJNPrimeAux, hRatioBound, hEBound⟩ := rounded_iteration_count_bounds hT hJLeT
  set N : ℕ := (4 * j + 2) ^ 3 with hNEq3
  set B : ℕ := ⌈300 * (N : ℝ) * T ^ 3⌉₊ with hSumEq17
  set n' : ℕ := 2 * B + 5 with hNPrimeDef
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hsq : Real.sqrt (T ^ 24) = T ^ 12 := by
    rw [show T ^ 24 = (T ^ 12) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hNPrimeLeSqrtScale : (n' : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ hNPrimeBound.trans (pow_le_pow_right₀ hTGeOne (by norm_num))
  have hNLeSqrtScale : (N : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ hNPowerBound.trans (pow_le_pow_right₀ hTGeOne (by norm_num))
  have hScaledYSpec : w.HasVanishingLift ω Y ((T ^ 24) ^ c)⁻¹ := Setup2.HasVanishingLift.mono w (by
    apply inv_anti₀ (by positivity)
    calc (T ^ 24) ^ c ≤ S ^ c := pow_le_pow_left₀ (by positivity) hScaleLe c
      _ ≤ S ^ C := pow_le_pow_right₀ (by linarith) hcLeC) hThin
  have hNMulInvSPowLeOne : (n : ℝ) * (S ^ C)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc (n : ℝ) ≤ T := hNLeT
      _ ≤ T ^ C := le_self_pow₀ hTGeOne (by omega)
      _ ≤ S := hTS
      _ ≤ S ^ C := le_self_pow₀ (by linarith) (by omega)
  have hP : ∀ P ∈ ω.S, (P : ℝ) ≤ 2 * Y ∧ (P : ℝ) ^ n ≤ 3 * (Y : ℝ) ^ n := fun P hP =>
    perturbed_power_le_three_mul (hj.trans hjn) (by positivity) (by positivity) hNMulInvSPowLeOne (by positivity) (hThin.1 P hP).2
  have hOneLeY : 1 ≤ Y := by exact_mod_cast (by linarith : (1 : ℝ) ≤ Y)
  set s : ℕ := ⌈T ^ 24⌉₊ with hsDef
  have hs0 : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have hTPowLeCeil : T ^ 24 ≤ (s : ℝ) := Nat.le_ceil _
  set q₀ : ℕ := max q (8 * (2 * Y) ^ n') * s ^ 20 with hcsDef
  set q₁ : ℕ := q₀ * s ^ 40 with hQOneDef
  have hQZeroPos : 0 < q₀ :=
    Nat.mul_pos (lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by omega) _)) (le_max_right _ _)) (pow_pos hs0 _)
  have hQOnePos : 0 < q₁ := Nat.mul_pos hQZeroPos (pow_pos hs0 _)
  have : NeZero q₀ := ⟨hQZeroPos.ne'⟩
  have : NeZero q₁ := ⟨hQOnePos.ne'⟩
  have hQZeroCast : (q₀ : ℝ) = max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by
    simp only [hcsDef]; push_cast; rfl
  have hQOneCast : (q₁ : ℝ) = (q₀ : ℝ) * (s : ℝ) ^ 40 := by simp only [hQOneDef]; push_cast; rfl
  have hLogQOneLeTTwelve : Real.log q₁ ≤ T ^ 12 := log_max_le_pow hT hQLeT (by linarith) hTLeY hNPrimeBound
  have hQZeroLeQOne : (q₀ : ℝ) ≤ q₁ := by
    rw [hQOneCast]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hs0))
  have hScaledPrimePowLeQZero : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ q₀ := by
    intro P hP'
    rw [hQZeroCast]
    calc 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ 8 * (2 * Y) ^ n' * (s : ℝ) ^ 20 := by
          gcongr; exact (hP P hP').1
      _ ≤ max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by gcongr; exact le_max_right _ _
  have hSizeParamsQ : w.SizeParams ω (T ^ 24) n (fun _ : Unit => q) := by
    intro _
    refine ⟨?_, fun P hP' => ?_⟩
    · have hQCastPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      exact hCardDMulLeTPow _ (Real.log_natCast_nonneg q)
        (((Real.log_le_iff_le_exp hQCastPos).mpr hQLeT).trans (le_self_pow₀ hTGeOne (by norm_num)))
    · calc 4 * (P : ℝ) ^ n * (T ^ 24) ^ 20 ≤ 4 * (3 * (Y : ℝ) ^ n) * (T ^ 24) ^ 20 := by
            gcongr; exact (hP P hP').2
        _ = (Y : ℝ) ^ n * (12 * (T ^ 24) ^ 20) := by ring
        _ ≤ (Y : ℝ) ^ n * (hi * S) ^ C := by gcongr
        _ ≤ q := hq
  have hSizeParamsQZero : w.SizeParams ω (T ^ 24) n' (fun _ : Unit => q₀) := fun _ =>
    ⟨hCardDMulLeTPow _ (Real.log_natCast_nonneg q₀)
      ((Real.log_le_log (by exact_mod_cast hQZeroPos) hQZeroLeQOne).trans hLogQOneLeTTwelve), fun P hP' => le_trans (by gcongr; norm_num) (hScaledPrimePowLeQZero P hP')⟩
  have hSizeParamsQOne : w.SizeParams ω (T ^ 24) n' (fun _ : Unit => q₁) := fun _ =>
    ⟨hCardDMulLeTPow _ (Real.log_natCast_nonneg q₁) hLogQOneLeTTwelve, fun P hP' => ((hSizeParamsQZero ()).2 P hP').trans hQZeroLeQOne⟩
  have hScaledQLeQZero : (q : ℝ) * (T ^ 24) ^ 20 ≤ q₀ := by
    rw [hQZeroCast]; gcongr; exact le_max_left _ _
  have hScaledQZeroLeQOne : (q₀ : ℝ) * (⌈T ^ 24⌉₊ : ℝ) ^ 40 ≤ q₁ := hQOneCast.symm.le
  have hLogYLeTSq : Real.log Y ≤ T ^ 2 := by
    calc Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ T := hTLeY
      _ ≤ T ^ 2 := le_self_pow₀ hTGeOne (by norm_num)
  have hL2 : (2 : ℝ) ≤ T ^ 2 := (by linarith : (2 : ℝ) ≤ T).trans (le_self_pow₀ hTGeOne (by norm_num))
  have hTwoBAddFiveLeNPrime : 2 * B + 5 ≤ n' := hNPrimeDef.ge
  have one : ∀ (lam : ℝ) (k : ℕ), 0 < lam → 1 ≤ k → (T ^ 24) ^ c ≤ k → ((k : ℝ) * T ^ 24) ^ c ≤ lam / k →
      lam ^ c ≤ Y → lam ≤ hi * (T ^ 24) ^ (c + 2) →
      w.Has2 ω (T ^ 24) n' (fun _ (_ : Unit) => thresholdProfile (PrimePowerApproximation.thresholdGain (lam / k) lam) (1 / (2 * (B : ℝ))) N)
        β (fun _ : Unit => q₁) (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) (10 * N / T ^ 24) := by
    intro lam k hLamPos hk hOneLe29 hScaledKPowLeLamDivK hLamBound3 hLogTwo
    have hLamCubeLe : lam ^ 3 ≤ (hi * (T ^ 24) ^ (c + 20)) ^ 3 := by
      gcongr
      exact hLogTwo.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by linarith))
    have hScaledConclusion := hc w ω β (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) (T ^ 2) (T ^ 12) lam Y n' B N k q₁ hScaledRegularity hConstLeTSq hScaledYSpec
      hL2 hScaleAux hStepAux hLogYLeTSq hTwoLe hTwoBAddFiveLeNPrime hNPrimeLeSqrtScale hNLeSqrtScale hOneLe29 hScaledKPowLeLamDivK hLamBound3 hLamCubeLe hSizeParamsQOne (one_le_pow₀ hTGeOne) hLogQOneLeTTwelve hsq.ge
    have heq : rampDefectProfile k lam = PrimePowerApproximation.thresholdGain (lam / k) lam :=
      funext fun μ => (PrimePowerApproximation.gain_at_lam_div_nat hLamPos (by omega) μ).symm
    rw [heq] at hScaledConclusion
    exact has_unit_mono_bounds hScaledConclusion (by gcongr) le_rfl
  set m : ℕ := ⌈(T ^ 24) ^ c⌉₊ with hmDef
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hOneLeScalePow : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (by linarith)
  have hExtendBound : ∀ x : ℝ, x ≤ 8 * T ^ 5 * hi → x ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
    intro x hx
    have h5 : T ^ 5 ≤ (T ^ 24) ^ (c + 1) :=
      (pow_le_pow_right₀ hTGeOne (by norm_num : 5 ≤ 24)).trans (le_self_pow₀ (by linarith) (by omega))
    calc x ≤ 8 * T ^ 5 * hi := hx
      _ = hi * (8 * T ^ 5) := by ring
      _ ≤ hi * (66 * (T ^ 24) ^ (c + 1)) := by gcongr; linarith
      _ = 66 * hi * (T ^ 24) ^ (c + 1) := by ring
  have hOneLe29 : ∀ k : ℕ, (T ^ 24) ^ c ≤ k → 1 ≤ k := fun k hk => by exact_mod_cast hOneLeScalePow.trans hk
  have hlH : lo ≤ 8 * N * hi := hlh.le.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have hEightNMulHiLe : 8 * (N : ℝ) * hi ≤ 8 * T ^ 5 * hi := by gcongr
  obtain ⟨hScalePowLeH, hEntropyLe, hEntropyAux⟩ := ceil_lam_ratio_product_bounds (c := c) hT hLoPos hlH hEightNMulHiLe
  obtain ⟨hEntropyBase, hEntropyIntermediate, hEntropyResult⟩ := scale_ratio_and_lam_power_bounds hC hT hScaleLe hlo hlh hX hY (by positivity) hEntropyLe hEntropyAux (hExtendBound _ hEightNMulHiLe)
  have hEntropyApplication := one _ _ (by positivity) (hOneLe29 _ hScalePowLeH) hScalePowLeH hEntropyBase hEntropyIntermediate hEntropyResult
  have hH := PrimePowerApproximation.lam_div_ceil_multiple_bounds hLoPos (by positivity : (0 : ℝ) < 8 * N * hi) hm1 rfl
  have hLoLeTwoHi : lo ≤ 2 * hi := by linarith
  have hTwoHiLe : 2 * hi ≤ 8 * T ^ 5 * hi := by
    have : (1 : ℝ) ≤ T ^ 5 := one_le_pow₀ hTGeOne
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨hScalePowLeStep, hJointLe, hJoint⟩ := ceil_lam_ratio_product_bounds (c := c) hT hLoPos hLoLeTwoHi hTwoHiLe
  obtain ⟨hJointBase, hJointAux, hJointResult⟩ := scale_ratio_and_lam_power_bounds hC hT hScaleLe hlo hlh hX hY (by positivity) hJointLe hJoint (hExtendBound _ hTwoHiLe)
  have hJointApplication := one _ _ (by positivity) (hOneLe29 _ hScalePowLeStep) hScalePowLeStep hJointBase hJointAux hJointResult
  have hU := PrimePowerApproximation.lam_div_ceil_multiple_bounds hLoPos (by positivity : (0 : ℝ) < 2 * hi) hm1 rfl
  obtain ⟨hLBound, hLAux, hCubeLower, hFourthLe, hLogBound⟩ := eight_mul_ceil_ratio_succ_bounds (c := c) hT hLoPos hlh
  set stepCount : ℕ := 8 * ⌈hi / lo⌉₊ * m + 1 with hCountDef
  have hStepCountNeZero : (stepCount : ℝ) ≠ 0 := by positivity
  have hLc := PrimePowerApproximation.twice_lo_scaled_bounds hLoPos hlh hLBound
  set adjustedLo : ℝ := 2 * lo * (1 - 1 / (stepCount : ℝ)) with hThresholdDef
  have hStepCountMulDivCancel : (stepCount : ℝ) * adjustedLo / stepCount = adjustedLo := mul_div_cancel_left₀ _ hStepCountNeZero
  have hScaledLoLeMulDiv : lo / (4 * (T ^ 24) ^ c) ≤ (stepCount : ℝ) * adjustedLo / stepCount := by
    rw [hStepCountMulDivCancel]; exact (div_le_self hLoPos.le (by linarith)).trans hFourthLe
  obtain ⟨hOneLeD, hConstLeTSq, hDCubeLeZ⟩ := scale_ratio_and_lam_power_bounds hC hT hScaleLe hlo hlh hX hY (hLc.1.trans hLc.2.1) hCubeLower hScaledLoLeMulDiv hLogBound
  have hLr := one _ _ (hLc.1.trans hLc.2.1) (hOneLe29 _ hLAux) hLAux hOneLeD hConstLeTSq hDCubeLeZ
  rw [hStepCountMulDivCancel] at hLr
  have hTailToNNRealZero : ∀ {t lam : ℝ}, 0 < t → t ≤ lam → ∀ i, n' ≤ i → ∀ μ,
      thresholdProfile (PrimePowerApproximation.thresholdGain t lam) (1 / (2 * (B : ℝ))) N i μ = 0 := by
    intro t lam ht hTLeLam i hi μ
    show (ThresholdIteration.thresholdIterate (PrimePowerApproximation.thresholdGain t lam μ) (1 / (2 * (B : ℝ))) N i).toNNReal = 0
    rw [ThresholdIteration.iterate_eq_zero_of_cutoff_le (PrimePowerApproximation.gain_le_one ht hTLeLam μ) (by omega : 1 ≤ B) N (by omega : B ≤ i)]
    simp
  have hLamDivKLeLam : ∀ {lam : ℝ} {k : ℕ}, 0 < lam → 1 ≤ k → lam / k ≤ lam := fun hl hk =>
    div_le_self hl.le (by exact_mod_cast hk)
  have hz : ∀ i, n' ≤ i → ∀ μ, thresholdProfile (PrimePowerApproximation.thresholdGain (8 * N * hi / _) (8 * N * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      thresholdProfile (PrimePowerApproximation.thresholdGain (2 * hi / _) (2 * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      thresholdProfile (PrimePowerApproximation.thresholdGain adjustedLo (stepCount * adjustedLo)) (1 / (2 * (B : ℝ))) N i μ = 0 := fun i hi μ =>
    ⟨hTailToNNRealZero hH.1 (hLamDivKLeLam (by positivity) (hOneLe29 _ hScalePowLeH)) i hi μ, hTailToNNRealZero hU.1 (hLamDivKLeLam (by positivity) (hOneLe29 _ hScalePowLeStep)) i hi μ,
      hTailToNNRealZero hLc.1 hLc.2.1.le i hi μ⟩
  obtain ⟨hfG, hfAux, hf1, hfe⟩ := error_sum_le_inv (N := N) hC hT hhi hNPowerBound hJLeT
  have hde : (0 : ℝ) < 1 / (12 * T ^ 3) := by positivity
  have hInvTwelveTCubeLeTenth : 1 / (12 * T ^ 3) ≤ (1 : ℝ) / 10 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ hTGeOne
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hWitnessEstimate := w.interval_approximation_transfer hScaledRegularity hj hjn hJNPrimeAux hLoPos hlh hde hInvTwelveTCubeLeTenth hRatioBound (by positivity) hEBound
    ⟨hH.1, hH.2, le_rfl⟩ ⟨hU.1, hU.2, rfl⟩ hLc hz hSizeParamsQOne hSizeParamsQZero hSizeParamsQ hScaledQZeroLeQOne hScaledQLeQZero hScaledPrimePowLeQZero (by positivity) hfG
    (by positivity) hf1 hEntropyApplication hJointApplication hLr
  exact has_unit_mono_bounds (has_mono_scale hWitnessEstimate (by linarith) hScaleLe) hfAux hfe

end ZeroEstimates.Field.Quantitative2
