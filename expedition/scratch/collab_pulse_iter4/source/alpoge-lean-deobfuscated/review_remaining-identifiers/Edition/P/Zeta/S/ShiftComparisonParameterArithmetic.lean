/- Reading edition
Supplies parameter arithmetic for the shift comparison, including existence of σ ≤ Θ³
controlling entropy terms, scaling inequalities with (5m)⁻¹, and an approximation regime
bundle, then assembles the main comparison.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.T.ThresholdCutApproximatesResidual
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.W.WeightedSimplexLogCardinality

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.ShiftComparison

open ZetaTheory.Base ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.Filter ZetaTheory.BlockIndex3

namespace ParamArithmetic

theorem exists_sigma_bound {Θ κ m lambdaNNReal cSize2 : ℝ} (hΘ : 100 ≤ Θ) (hOneLeKappa5 : 1 ≤ κ) (hKappaLeTheta3 : κ ≤ Θ) (hm1 : 1 ≤ m)
    (hmLeTheta : m ≤ Θ) (hLogNonneg6 : 0 ≤ lambdaNNReal) (hLambdaLe7 : lambdaNNReal ≤ Θ) (hCsNonneg : 0 ≤ cSize2) (hCoordAddLe : cSize2 + 2 ≤ Θ) :
    ∃ σ : ℝ, 1 ≤ σ ∧ σ ≤ Θ ^ 3 ∧
      κ * (m + 1) * (lambdaNNReal + (cSize2 + 2) * m + (cSize2 + 2) * Real.log (κ * m)) ≤ σ ^ 2 := by
  have hOneLeTheta4 : (1 : ℝ) ≤ Θ := by linarith
  have hOneLeKappaMulM : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le hOneLeKappa5 hm1
  have hLogKappaMulMNonneg : 0 ≤ Real.log (κ * m) := Real.log_nonneg hOneLeKappaMulM
  have hLogKappaMulMLeThetaSq : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : κ * m ≤ Θ * Θ := mul_le_mul hKappaLeTheta3 hmLeTheta (by linarith) (by linarith)
    nlinarith
  have hLogExprNonneg : 0 ≤ lambdaNNReal + (cSize2 + 2) * m + (cSize2 + 2) * Real.log (κ * m) := by positivity
  have hLogExprLeThetaCube : lambdaNNReal + (cSize2 + 2) * m + (cSize2 + 2) * Real.log (κ * m) ≤ 3 * Θ ^ 3 := by
    have h1 : (cSize2 + 2) * m ≤ Θ * Θ := mul_le_mul hCoordAddLe hmLeTheta (by linarith) (by linarith)
    have h2 : (cSize2 + 2) * Real.log (κ * m) ≤ Θ * Θ ^ 2 := mul_le_mul hCoordAddLe hLogKappaMulMLeThetaSq hLogKappaMulMNonneg (by linarith)
    have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ hOneLeTheta4 (by norm_num)
    have h4 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneLeTheta4 (by norm_num)
    have e1 : Θ * Θ = Θ ^ 2 := by ring
    have e2 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
    linarith
  have hQ : κ * (m + 1) * (lambdaNNReal + (cSize2 + 2) * m + (cSize2 + 2) * Real.log (κ * m)) + 1 ≤ (Θ ^ 3) ^ 2 := by
    have h1 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hKappaLeTheta3 (by linarith) (by linarith) (by linarith)
    have h2 : κ * (m + 1) * (lambdaNNReal + (cSize2 + 2) * m + (cSize2 + 2) * Real.log (κ * m)) ≤
        Θ * (2 * Θ) * (3 * Θ ^ 3) := mul_le_mul h1 hLogExprLeThetaCube hLogExprNonneg (by positivity)
    have h5 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ hOneLeTheta4
    have h6 := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e1 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
    have e2 : Θ * Θ ^ 5 = (Θ ^ 3) ^ 2 := by ring
    linarith
  have hScaledLogExprNonneg : 0 ≤ κ * (m + 1) * (lambdaNNReal + (cSize2 + 2) * m + (cSize2 + 2) * Real.log (κ * m)) := by positivity
  refine ⟨Real.sqrt (κ * (m + 1) * (lambdaNNReal + (cSize2 + 2) * m + (cSize2 + 2) * Real.log (κ * m)) + 1), ?_, ?_, ?_⟩
  · simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      κ * (m + 1) * (lambdaNNReal + (cSize2 + 2) * m + (cSize2 + 2) * Real.log (κ * m)) + 1)
  · calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt hQ
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  · rw [Real.sq_sqrt (by linarith)]; linarith

theorem inv_five_m_scaling_bounds {m Λ e E : ℝ} (hm1 : 1 ≤ m) (hLambdaLower3 : 0 ≤ Λ) (he : 0 ≤ e) (hE : 0 ≤ E) :
    (5 * m)⁻¹ * (Λ + 2 * (5 * m)) ≤ Λ + 2 ∧ (5 * m)⁻¹ * e ≤ e + E := by
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hInvMulCancel : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hc1 hLambdaLower3
  have h2 := mul_le_mul_of_nonneg_right hc1 he
  have e1 : (5 * m)⁻¹ * (Λ + 2 * (5 * m)) = (5 * m)⁻¹ * Λ + 2 * ((5 * m)⁻¹ * (5 * m)) := by ring
  refine ⟨?_, ?_⟩
  · rw [e1, hInvMulCancel]; linarith
  · linarith

set_option maxHeartbeats 800000 in
theorem approx_regime_params {T h Θ m σ R' D o : ℝ} (ω : PrimeWeights2) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (hThetaPowLe18 : Θ ^ 1300 ≤ T) (hTPowLeH : T ^ 1300 ≤ h) (hLogHT : Real.log (h * T) ≤ Θ)
    (hw : (h * T) ^ 1300 ≤ ω.Λ) (hm1 : 1 ≤ m) (hmLeTheta : m ≤ Θ) (hσ1 : 1 ≤ σ) (hSigmaLeThetaPow : σ ≤ Θ ^ 3)
    (hR1 : 1 ≤ R') (hRT : R' ≤ T ^ (1 / 2 : ℝ)) (hD0 : 0 ≤ D) (hDLe18 : D ≤ h * T) (ho : 0 ≤ o) :
    ApproxRegime ((h * T) ^ 9) (T ^ 2) T⁻¹ ∧ (5 * m)⁻¹ ≤ T ^ 2 ∧ 5 * m ≤ T ^ 2 ∧ R' ≤ T ^ 2 ∧ σ ≤ T ^ 2 ∧
    D ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹ ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤
      (h * T) ^ 9 / 10 ^ 9 ∧
    (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) + T⁻¹ ≤ R' + Θ ^ 5 ∧
    (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) +
      (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (5 * m)⁻¹ * D + T ^ 1300 ∧
    (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) + T⁻¹ ≤ o + T ^ (-(49 / 50 : ℝ)) := by
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hOneLeTheta4 : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : ∀ k : ℕ, k ≤ 1300 → Θ ^ k ≤ T := fun k hk => (pow_le_pow_right₀ hOneLeTheta4 hk).trans hThetaPowLe18
  have hTLePow2 : T ≤ T ^ 1300 := le_self_pow₀ hOneLeT (by norm_num)
  have hTLeH : T ≤ h := hTLePow2.trans hTPowLeH
  have hOneLeH : (1 : ℝ) ≤ h := by linarith
  have hHPos : (0 : ℝ) < h := by linarith
  have hOneLeHMulT : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hTLeHMulT : T ≤ h * T := le_mul_of_one_le_left hTPos.le hOneLeH
  have hLogTLeTheta : Real.log T ≤ Θ := (Real.log_le_log hTPos hTLeHMulT).trans hLogHT
  have hThetaLeT : Θ ≤ T := by simpa using hThetaPowLeT 1 (by norm_num)
  have hThetaCubeLeT : Θ ^ 3 ≤ T := hThetaPowLeT 3 (by norm_num)
  have hThetaSixthLeT : Θ ^ 6 ≤ T := hThetaPowLeT 6 (by norm_num)
  have hTenPowTenLeT : (10 : ℝ) ^ 10 ≤ T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have h5 : Θ ^ 5 ≤ T := hThetaPowLeT 5 (by norm_num)
    norm_num at this ⊢; linarith
  have hHundredTLeTSq : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT hTPos.le
      _ = T ^ 2 := by ring
  have hInvTPos : 0 < T⁻¹ := inv_pos.mpr hTPos
  have hInvTLeOne : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeT
  have hSigmaLeT : σ ≤ T := hSigmaLeThetaPow.trans hThetaCubeLeT
  have hRPrimeLeT : R' ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this; linarith
  have hBalance6 : ApproxRegime ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
    have hTenPowNineLe : h * T ≤ (h * T) ^ 9 := le_self_pow₀ hOneLeHMulT (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · have := pow_le_pow_left₀ (by norm_num) hTenPowTenLeT 2
      norm_num at this ⊢; linarith
    · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ hTPos.le hTLeHMulT 2
      have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ hOneLeHMulT (by norm_num)
      linarith
    · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
        have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
        have e2 : (T * T) ^ 9 = T ^ 18 := by ring
        rw [e1, e2]; exact pow_le_pow_right₀ hOneLeT (by norm_num)
      have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hTLeH hTPos.le) 9
      linarith
    · rw [one_div]; exact inv_anti₀ hTPos (by linarith only [hHundredTLeTSq, hT])
    · exact hInvTLeOne
    · refine ⟨ω, ?_⟩
      rw [← pow_mul]
      exact (pow_le_pow_right₀ hOneLeHMulT (by norm_num)).trans hw
  have hLogSigmaDivInvTNonneg : 0 ≤ Real.log (σ / T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 hOneLeT)
  have hLogSigmaDivInvTLe : Real.log (σ / T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * T) ≤ Real.log (T * T) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hSigmaLeT hTPos.le)
    have h2 : Real.log (T * T) = 2 * Real.log T := by
      rw [Real.log_mul (by positivity) (by positivity)]; ring
    linarith only [h1, h2, hLogTLeTheta]
  have hP0 : 0 ≤ σ * (1 + Real.log (σ / T⁻¹)) := by positivity
  have hP : σ * (1 + Real.log (σ / T⁻¹)) ≤ Θ ^ 3 * (3 * Θ) :=
    mul_le_mul hSigmaLeThetaPow (by linarith) (by linarith) (by positivity)
  have hSigmaLogTermLe : 5 * m * (σ * (1 + Real.log (σ / T⁻¹))) ≤ 5 * Θ * (Θ ^ 3 * (3 * Θ)) :=
    mul_le_mul (by linarith) hP hP0 (by positivity)
  have hThetaFiveStep : 100 * Θ ^ 5 ≤ Θ ^ 6 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e : Θ * Θ ^ 5 = Θ ^ 6 := by ring
    linarith
  have hThetaFourStep : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 4)
    have e : Θ * Θ ^ 4 = Θ ^ 5 := by ring
    linarith
  have hThetaProductEq : 5 * Θ * (Θ ^ 3 * (3 * Θ)) = 15 * Θ ^ 5 := by ring
  have hThetaCubeMulEq : Θ ^ 3 * (3 * Θ) = 3 * Θ ^ 4 := by ring
  have hRAddLogTermEq : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 =
      R' + 20 * (5 * m * (σ * (1 + Real.log (σ / T⁻¹)))) + 1 := by ring
  have hRadiusBound8 : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ 5 * T := by
    rw [hRAddLogTermEq]; linarith only [hRPrimeLeT, hSigmaLogTermLe, hThetaProductEq, hThetaFiveStep, hThetaSixthLeT, hOneLeT]
  have hLogProductPow : Real.log ((h * T) ^ 9) = 9 * Real.log (h * T) := by
    rw [Real.log_pow]; push_cast; ring
  have hLogHTNonneg : 0 ≤ Real.log (h * T) := Real.log_nonneg hOneLeHMulT
  have hTPowMulLogNonneg : 0 ≤ (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) := by rw [hLogProductPow]; positivity
  have hTPowMulLogLe : (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ T ^ 13 := by
    rw [hLogProductPow]
    have e : (T ^ 2) ^ 6 = T ^ 12 := by ring
    rw [e]
    have hNineThetaLeSq : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hThetaSqLeT : Θ ^ 2 ≤ T := hThetaPowLeT 2 (by norm_num)
    have hThetaMulSelf : Θ * Θ = Θ ^ 2 := by ring
    have hTenPowNineLe : 9 * Real.log (h * T) ≤ T := by linarith only [hNineThetaLeSq, hThetaSqLeT, hThetaMulSelf, hLogHT]
    calc T ^ 12 * (9 * Real.log (h * T)) ≤ T ^ 12 * T := mul_le_mul_of_nonneg_left hTenPowNineLe (by positivity)
      _ = T ^ 13 := by ring
  have hHMulTPowLeProductPow : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have hTEighthLeHEighth : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ hTPos.le hTLeH 8
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]; gcongr
  have hScaledHMulTPowLe : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
    have h0 : 0 ≤ h * T ^ 16 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hTenPowTenLeT h0, hHMulTPowLeProductPow, e]
  have hTPowLeHMulTPow : ∀ k : ℕ, k ≤ 16 → T ^ k ≤ h * T ^ 16 := fun k hk =>
    (pow_le_pow_right₀ hOneLeT hk).trans (le_mul_of_one_le_left (by positivity) hOneLeH)
  have hHTLeHTPow : h * T ≤ h * T ^ 16 := by
    have h2 : T ≤ T ^ 16 := le_self_pow₀ hOneLeT (by norm_num)
    exact mul_le_mul_of_nonneg_left h2 hHPos.le
  have hTThirteenLeHMulTPow : T ^ 13 ≤ h * T ^ 16 := hTPowLeHMulTPow 13 (by norm_num)
  have hTripleTPowLe : 3 * T ^ 13 ≤ T ^ 1300 := by
    have h1 : 3 * T ^ 13 ≤ T ^ 14 := by
      have h3 := mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ T) (pow_pos hTPos 13).le
      have e : T ^ 14 = T ^ 13 * T := by ring
      linarith only [h3, e]
    exact h1.trans (pow_le_pow_right₀ hOneLeT (by norm_num))
  have hSixPowLeT : (6 : ℝ) ^ 50 ≤ T :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (6 : ℝ) ≤ Θ) 50).trans (hThetaPowLeT 50 (by norm_num))
  have h6 : (6 : ℝ) ≤ T ^ (1 / 50 : ℝ) := by
    have hSixPowRoot : ((6 : ℝ) ^ 50) ^ (1 / 50 : ℝ) = 6 := by
      rw [show (1 / 50 : ℝ) = ((50 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [← hSixPowRoot]
    exact Real.rpow_le_rpow (by positivity) hSixPowLeT (by norm_num)
  have hTNegPowEq : T ^ (-(49 / 50 : ℝ)) = T ^ (1 / 50 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hTPos]; norm_num
  have hSixInvTLeNegPow : 6 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    rw [hTNegPowEq]; exact mul_le_mul_of_nonneg_right h6 hInvTPos.le
  have hc0 : (0 : ℝ) ≤ (5 * m)⁻¹ := by positivity
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hInvMulCancel : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have hHTPowNonneg : 0 ≤ h * T ^ 16 := by positivity
  have hOneLeThetaFourth : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ hOneLeTheta4
  refine ⟨hBalance6, hc1.trans (one_le_pow₀ hOneLeT), by linarith only [hmLeTheta, hThetaLeT, hHundredTLeTSq, hT],
    by linarith only [hRPrimeLeT, hHundredTLeTSq, hT], by linarith only [hSigmaLeT, hHundredTLeTSq, hT],
    by linarith only [hDLe18, hHTLeHTPow, hScaledHMulTPowLe, hHTPowNonneg], by linarith only [hRadiusBound8, hHundredTLeTSq, hT],
    by linarith only [hDLe18, hHTLeHTPow, hTPowMulLogLe, hTThirteenLeHMulTPow, hScaledHMulTPowLe, hHTPowNonneg], by linarith only [hRadiusBound8, hInvTLeOne, hHundredTLeTSq, hT],
    by linarith only [hDLe18, hHTLeHTPow, hTPowMulLogLe, hTThirteenLeHMulTPow, hScaledHMulTPowLe, hHTPowNonneg], ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hc1 (by linarith : (0 : ℝ) ≤ R')
    have h2 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ 1 + T⁻¹)
    have h4 : (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) =
        (5 * m)⁻¹ * R' + 20 * ((5 * m)⁻¹ * (5 * m) * (σ * (1 + Real.log (σ / T⁻¹)))) +
          (5 * m)⁻¹ * (1 + T⁻¹) := by ring
    rw [h4, hInvMulCancel, one_mul]
    linarith only [h1, h2, hP, hThetaCubeMulEq, hInvTLeOne, hThetaFourStep, hOneLeThetaFourth]
  · have h1 := mul_le_mul_of_nonneg_right hc1 (add_nonneg hTPowMulLogNonneg hTPowMulLogNonneg)
    have h4 : (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) =
        (5 * m)⁻¹ * D + (5 * m)⁻¹ * ((T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) +
          (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) := by ring
    rw [h4]
    linarith only [h1, hTPowMulLogLe, hTripleTPowLe]
  · have h1 := mul_le_mul_of_nonneg_right hc1 ho
    have h2 := mul_le_mul_of_nonneg_right hc1 hInvTPos.le
    have h4 : (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) =
        (5 * m)⁻¹ * o + 2 * ((5 * m)⁻¹ * (5 * m)) * T⁻¹ + 3 * ((5 * m)⁻¹ * T⁻¹) := by ring
    rw [h4, hInvMulCancel]
    linarith only [h1, h2, hSixInvTLeNegPow]

end ParamArithmetic

theorem shift_comparison_main (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∀ cSize2 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling)
    (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N], ∀ hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R,
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), isBoundedInjectiveSet cSize2 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (CoordIndex2 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc Q ((bandBlockWeight η m α.2).toBoundedStep h η),
          Le (addLiftMod 𝓔 N Q) (StructuralData.smul (m : ℝ≥0) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R)
            (δ * Real.sqrt (Fintype.card (CoordIndex2 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * sc.T ^ cs ≤ N →
          ((cSize2 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (tieredWeight hS.baseGridPoint kl kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
          Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData)) e₁) →
      AsympMonotone (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) S Λ e → HasUniformPathApproximation (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) R' D o →
      AsympMonotone (projectedBaseFamily (w := w) 𝓔 N (twoFifths h) R) S (Λ + 2) (e + PrimePowerApproximation.lowDigitSum sc 9) ∧
        HasUniformPathApproximation (projectedBaseFamily (w := w) 𝓔 N (twoFifths h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ cSize2 cs => ⟨cSize2 + 20, 1300, ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS 𝓔 indexFamily U δ e₁ S Λ e R' D o _ _ _ _ hSc hLambdaLower3 _ hD0 hDLe18 hR1 hRT _ _ he ho _ _
    hMod hResult2
  have hC : ((cSize2 + 20 : ℕ) : ℝ) = (cSize2 : ℝ) + 20 := by push_cast; ring
  have hScaleCondition := hS.hThetaLower3
  rw [hC] at hScaleCondition
  have hOneLeTheta4 : (1 : ℝ) ≤ Θ := by linarith [hS.theta_ge_hundred]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have hOneLeKappa : 1 ≤ κ := by
    have hε := hS.ε_pos
    have hOneLeInvEpsilon : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.epsBound]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ hOneLeInvEpsilon
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.hKeyEq]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hOneLeKappa5 : (1 : ℝ) ≤ κ := by exact_mod_cast hOneLeKappa
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hLogNonneg6 : 0 ≤ Real.log N := Real.log_nonneg hN1
  obtain ⟨σ, hσ1, hSigmaLeThetaPow, hSigmaAux⟩ := ParamArithmetic.exists_sigma_bound hS.theta_ge_hundred hOneLeKappa5 hS.hKappaLeTheta hm1 hS.hmLeTheta2 hLogNonneg6 hS.hNLeTwoTheta
    (Nat.cast_nonneg cSize2) (by linarith)
  have hcard : Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ σ ^ 2 :=
    (CardinalityLog.log_card_weighted_simplex_le cSize2 𝓔 N hS.m_pos hOneLeKappa indexFamily).trans hSigmaAux
  obtain ⟨hBalance6, hc1, hRhoIneq, hSqBound, hSigmaLeTSq, hParameterBound, hRadiusBound8, hDistLe, hCube, hCubeLe, hRadius, hDLe, hLastEstimate⟩ :=
    ParamArithmetic.approx_regime_params sc.ω sc.hundred_le_T hS.theta_ge_hundred hS.hThetaPowBound hS.scale9.hPowLeH hS.hLogHTLeTheta hS.scale9.lambdaLe hm1 hS.hmLeTheta2 hσ1 hSigmaLeThetaPow
      hR1 hRT hD0 hDLe18 ho
  have hThetaFiveLePow : Θ ^ 5 ≤ Θ ^ (cSize2 + 20) := pow_le_pow_right₀ hOneLeTheta4 (by omega)
  have hLogCardLeS : Real.log (Fintype.card ↥𝓔) ≤ S := by
    rw [Fintype.card_coe]
    have : 0 ≤ (Fintype.card (CoordIndex2 κ m) : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) hLogNonneg6
    linarith
  haveI : Nonempty ↥𝓔 := indexFamily.1.to_subtype
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg (by linarith [sc.hundred_le_T]) _
  have hAuxEstimate := ParamArithmetic.inv_five_m_scaling_bounds hm1 hLambdaLower3 he hLowDigitSumNonneg
  refine ⟨?_, ?_⟩
  ·
    unfold projectedBaseFamily
    refine asympMonotone_mono (asympMonotone_smul3 ((5 * m : ℝ≥0)⁻¹) (asympMonotone_push (asympMonotone_comap (TransferCertificate.uniform_fibers_equiv _)
      (asympMonotone_reweight (5 * m : ℝ≥0) Prod.fst hLogCardLeS hMod)))) ?_ ?_
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hAuxEstimate.1
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hAuxEstimate.2
  ·
    unfold projectedBaseFamily
    refine pathApprox_mono (smul_compatibility hBalance6 ((5 * m : ℝ≥0)⁻¹) ?c1 ?caseScale hCubeLe
      (pathApprox_push hBalance6 ?r2 hDistLe (pathApprox_comap (TransferCertificate.uniform_fibers_equiv _)
        (pathApprox_reweight hBalance6 (5 * m : ℝ≥0) ?caseRho Prod.fst hσ1 hSigmaLeTSq ?hH hSqBound hParameterBound hResult2)))) ?R ?D ?O
    case hH =>
      intro X hX
      open AuxiliaryTheory.PrimeCoordinates.Locality in
      exact (entropy_le_of_measurable hX.1 fun ω ω' h => by simp only [h]).trans ((Uniform2.H hX).le.trans hcard)
    case c1 => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hc1
    case caseRho => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hRhoIneq
    case r2 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hRadiusBound8
    case caseScale => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hCube
    case R =>
      simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
      exact hRadius.trans (add_le_add (le_refl R') hThetaFiveLePow)
    case D => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hDLe
    case O => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hLastEstimate

end ZetaTheory.Base.ShiftComparison
