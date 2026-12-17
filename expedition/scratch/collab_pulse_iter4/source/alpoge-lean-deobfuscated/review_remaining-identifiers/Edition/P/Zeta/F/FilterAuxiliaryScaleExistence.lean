/- Reading edition
Uses band approximant existence to construct an auxiliary scaling environment, grid point
with shifted base 10ϖ, power-of-two moduli exponents, and corresponding vanishing weights.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights
public import P.Zeta.D.DyadicModuliExponentChoice
public import P.Zeta.S.StandardGridFromTemperature
public import P.Zeta.D.DyadicCeilingLogarithmBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter.DyadicScales

theorem exists_aux_pow_two_scale (hH : BandApproximantExists) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint),
    ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ radius9 : ℝ, 1 ≤ radius9 → Real.log radius9 ≤ Θ ^ 2 →
    ∃ (sc' : InfiniteDepthScaling) (g' : ExtendedGridPoint) (k : Fin (m + 1) → ℕ),
      ScaleBounds7 c' sc' g' ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      4 * radius9 * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n ∧ g'.β = 10 * ϖ ∧
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) ∧ Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) ∧
      (∀ i, sc'.n ≤ k i) ∧ isModuliDominated ((g'.β * sc'.T) ^ c') (fun i => 2 ^ k i) ∧
      (∀ i, radius9 * (g'.β * sc'.T) ^ c' ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c' * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.schemeTensor j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) ∧
      Nonempty (∀ i, w.VanishingWeights sc' (2 ^ k i) (ZeroEstimates.Cone.prefixProfile sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)))) := by
  obtain ⟨cF, hF⟩ := ZeroEstimates.exists_exponent_vanishing_weights2 hH
  refine ⟨0, 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)), ?_⟩
  have hX1 : (c' + 22) * cF ≤ (c' + 22) * (cF + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hX2 : c' + 22 ≤ (c' + 22) * (cF + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hBaseLeSum : 1000 * (2 * (3 + cF + 5 * c') + 3) ≤
      1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := Nat.le_add_right _ _
  have hcF : (c' + 21 + 1) * cF ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    have : (c' + 21 + 1) * cF = (c' + 22) * cF := rfl
    omega
  have hExponentComparison : 40 * (c' + 22) ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    omega
  generalize 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) = c at hBaseLeSum hcF hExponentComparison ⊢
  have hTwentyMulLeC : (c' + 20 + 1) * 20 ≤ c := by linarith only [hExponentComparison]
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS radius9 hR1 hRAux
  obtain ⟨⟨⟨he, hInvBetaLeTau⟩, -, hKEta, hTPowLeBeta, hlo, hΛ, hLoCoe, hThin, hYAux⟩, hPowLe, hRegAux, hScaleSpec⟩ := hE
  have hHundredLeT : 100 ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by norm_num) hHundredLeT
  have hOneLeT : 1 ≤ sc.T := le_trans (by norm_num) hHundredLeT
  have hHundredLeTheta : 100 ≤ Θ := hS.theta_ge_hundred
  have hThetaNonneg : 0 ≤ Θ := by linarith only [hHundredLeTheta]
  have hBetaPos : 0 < g.β := g.betaPos
  have hHundredLeBeta : 100 ≤ g.β :=
    calc (100 : ℝ) ≤ sc.T := hHundredLeT
      _ ≤ sc.T ^ c := le_self_pow₀ hOneLeT (by omega)
      _ ≤ g.β := hTPowLeBeta
  have hP1 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hTPos.le (by linarith only [hHundredLeBeta])
  have hP0 : 0 < g.β * sc.T := mul_pos hBetaPos hTPos
  obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
  have hLoLeY : sc.lo ≤ sc.Y := (sc.bounded2 p hp).1.trans (sc.bounded2 p hp).2
  have hOneLeLo : 1 ≤ sc.lo := (one_le_pow₀ (hOneLeT.trans hP1)).trans hlo
  have hOneLeY : 1 ≤ sc.Y := hOneLeLo.trans hLoLeY
  have hLogYNonneg : 0 ≤ Real.log sc.Y := Real.log_nonneg hOneLeY
  have hLogYLeTheta : Real.log sc.Y ≤ Θ := hS.log_Y_le
  have hLogBetaTNonneg : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg (hOneLeT.trans hP1)
  have hCLogBetaTLeTheta : (c : ℝ) * Real.log (g.β * sc.T) ≤ Θ := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (pow_pos hP0 c) (hlo.trans hLoLeY)).trans hLogYLeTheta
  have hcR : (40 : ℝ) * ((c' : ℝ) + 22) ≤ c := by exact_mod_cast hExponentComparison
  have hCPrimeAddLogBetaTLeTheta : ((c' : ℝ) + 22) * Real.log (g.β * sc.T) ≤ Θ :=
    (mul_le_mul_of_nonneg_right (by linarith only [hcR, (Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) hLogBetaTNonneg).trans hCLogBetaTLeTheta
  have hLogTLeLogBetaT : Real.log sc.T ≤ Real.log (g.β * sc.T) := Real.log_le_log hTPos hP1
  have hTwentyLogTLeTheta : 20 * Real.log sc.T ≤ Θ := by
    have : 20 * Real.log (g.β * sc.T) ≤ ((c' : ℝ) + 22) * Real.log (g.β * sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith only [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) hLogBetaTNonneg
    linarith only [this, hLogTLeLogBetaT, hCPrimeAddLogBetaTLeTheta]
  have hi₀ : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ logTwoSteps).trans hS.indexLe
  have hEtaPos := g.etaPos
  have hOneLeExp : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hExpLeT : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi₀ hEtaPos.le)).trans hKEta
  set β' : ℝ := 10 * (ϖ : ℝ) with hβ'
  have hBetaPrimeEq : β' = 4 * (g.β * Real.exp (i₀ * g.η)) := by rw [hβ', hS.varpiEq]; ring
  have hFourBetaLeBetaPrime : 4 * g.β ≤ β' := by rw [hBetaPrimeEq]; nlinarith only [hOneLeExp, hBetaPos]
  have hBetaPrimeUpper : β' ≤ 4 * g.β * sc.T := by rw [hBetaPrimeEq]; nlinarith only [hExpLeT, hBetaPos]
  have hBetaPrimePos : 0 < β' := by linarith only [hFourBetaLeBetaPrime, hBetaPos]
  have hInvBetaPrimeLeTau : β'⁻¹ ≤ sc.τ := (inv_anti₀ hBetaPos (by linarith only [hFourBetaLeBetaPrime, hBetaPos])).trans hInvBetaLeTau
  let g' : ExtendedGridPoint := gridOfScale β' sc.T hBetaPrimePos hHundredLeT
  have hExpKEtaEq : Real.exp (g'.K * g'.η) = 2 * (1 - 2 / sc.T) := exp_depth_mul_step β' sc.T hBetaPrimePos hHundredLeT
  have hKLeT : (g'.K : ℝ) ≤ sc.T := Nat.floor_le hTPos.le
  have hTwoDivTPos : 0 < 2 / sc.T := div_pos two_pos hTPos
  have hExpKEtaLeT4 : Real.exp (g'.K * g'.η) ≤ sc.T := by rw [hExpKEtaEq]; linarith only [hTwoDivTPos, hHundredLeT]
  have hRPos : 0 < radius9 := by linarith only [hR1]
  have hX : 1 ≤ 4 * radius9 * sc.T ^ 20 := by
    have : 1 ≤ sc.T ^ 20 := one_le_pow₀ hOneLeT
    nlinarith only [this, hR1]
  set n' := dual_core_variant (4 * radius9 * sc.T ^ 20) with hNPrimeDef
  have hOneLeNPrime : 1 ≤ n' := one_le_ceilLog2 _
  have hsq : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hHundredLeTheta hThetaNonneg; linarith only [this]
  have hNPrimeNonneg : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
  have hn' : (n' : ℝ) ≤ 2 * Θ ^ 2 := by
    have h := Real.log_le_log (by positivity) (two_pow_ceilLog2_le hX)
    rw [Real.log_pow, show 4 * (4 * radius9 * sc.T ^ 20) = 2 ^ 4 * radius9 * sc.T ^ 20 by ring,
      Real.log_mul (mul_pos (by norm_num) hRPos).ne' (pow_pos hTPos 20).ne',
      Real.log_mul (by norm_num) hRPos.ne', Real.log_pow, Real.log_pow] at h
    push_cast at h
    have hScaleAux24 := Real.log_two_gt_d9
    have hLogTwoUpper := Real.log_two_lt_d9
    have h1 : (n' : ℝ) * 0.69 ≤ n' * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith only [hScaleAux24]) hNPrimeNonneg
    linarith only [h, h1, hLogTwoUpper, hRAux, hTwentyLogTLeTheta, hsq, hHundredLeTheta]
  have hB := weight_test_cost_bound (M := 3 + cF + 5 * c') (by linarith only [hHundredLeTheta] : (2 : ℝ) ≤ Θ) hBaseLeSum hS.baseLe2
  push_cast at hB
  have hCFNonneg : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
  have hCPrimeNonneg : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  have hThetaCubeNonneg : 0 ≤ Θ ^ 3 := pow_nonneg hThetaNonneg 3
  have hTwoThetaCubeLe : 2 * Θ ^ 3 ≤ 2 * ((3 : ℝ) + cF + 5 * c') * Θ ^ 3 := by
    linarith only [mul_nonneg hCFNonneg hThetaCubeNonneg, mul_nonneg hCPrimeNonneg hThetaCubeNonneg, hThetaCubeNonneg]
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hnLogYBound : (n' : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (n' : ℝ) * Real.log sc.Y ≤ 2 * Θ ^ 2 * Θ := mul_le_mul hn' hLogYLeTheta hLogYNonneg (by positivity)
    linarith only [this, hTwoThetaCubeLe, hB]
  have hTPowShiftPos : 0 < sc.T ^ (c' + 20) := pow_pos hTPos _
  have hTPowShiftLe : sc.T ^ (c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
  have hInvTPowLeOneDivT : (sc.T ^ (c' + 20))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ hTPos (le_self_pow₀ hOneLeT (by omega))
  have hτ_le : sc.τ ≤ ((sc.T ^ (c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.tauBound2.trans (pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos.le)
      (div_le_div_of_nonneg_right (he.trans (inv_anti₀ hTPowShiftPos hTPowShiftLe)) hTPos.le) 4)
  have hOneLeG : 1 ≤ sc.G := hOneLeT.trans sc.threshold_le_half
  have hGPos : 0 < sc.G := by linarith only [hOneLeG]
  have hGRatioPowLeLambda : (sc.G / (sc.T ^ (c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (c' + 20)) ^ 20 ≤ (sc.G * sc.G ^ (c' + 20)) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg hGPos.le hTPowShiftPos.le)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTPos.le sc.threshold_le_half _) hGPos.le) 20
      _ = sc.G ^ ((c' + 20 + 1) * 20) := by rw [← pow_succ', ← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ hOneLeG hTwentyMulLeC
      _ ≤ sc.ω.Λ := hRegAux
  let sc' : InfiniteDepthScaling :=
    { ω := sc.ω, n := n', T := sc.T, e := (sc.T ^ (c' + 20))⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, bounded2 := sc.bounded2, one_le_n := hOneLeNPrime, depthBound2 := hnLogYBound.trans hTRootLeT, hundred_le_T := sc.hundred_le_T,
      threshold_le_half := sc.threshold_le_half, tPowInvPos := inv_pos.2 hTPowShiftPos, power_bound := hInvTPowLeOneDivT, tauPos := sc.tauPos, tauBound2 := hτ_le,
      lambdaLe := hGRatioPowLeLambda }
  have general_bound_polynomial_exponent : ∀ (d : ℕ) (T₁ : ℝ), sc.T ≤ T₁ → T₁ ^ d ≤ sc.T ^ c → (β' * T₁) ^ d ≤ (g.β * sc.T) ^ c →
      GridParameters d sc' g' T₁ := by
    intro d T₁ hTLe hStepAux hBeta3
    have hTOnePos : 0 < T₁ := by linarith only [hTLe, hTPos]
    refine ⟨hKLeT.trans hTLe, hExpKEtaLeT4.trans hTLe, hStepAux.trans (hTPowLeBeta.trans (show g.β ≤ β' by linarith only [hFourBetaLeBetaPrime, hBetaPos])),
      hBeta3.trans hlo, hBeta3.trans hΛ, hLoCoe, fun q hq => ⟨(hThin q hq).1, (hThin q hq).2.trans ?_⟩, hYAux⟩
    exact mul_le_mul_of_nonneg_left (by linarith only [inv_anti₀ (pow_pos hTOnePos d) hStepAux]) (Nat.cast_nonneg _)
  have hBetaPrimeTLeSq : β' * sc.T ≤ (g.β * sc.T) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hBetaPrimeUpper hTPos.le
    have h4 : 4 * (g.β * sc.T ^ 2) ≤ g.β * (g.β * sc.T ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hHundredLeBeta]) (mul_nonneg hBetaPos.le (sq_nonneg _))
    linarith only [h1, h4]
  have hBetaPrimeTPowLe : (β' * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T) ^ c' ≤ ((g.β * sc.T) ^ 2) ^ c' :=
          pow_le_pow_left₀ (mul_pos hBetaPrimePos hTPos).le hBetaPrimeTLeSq c'
      _ = (g.β * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (hOneLeT.trans hP1) (by omega)
  have hInvTPowLeNegTwenty : (sc.T ^ (c' + 20))⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg hTPos.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT (by omega))
  have hScaleConditions : ScaleBounds7 c' sc' g' :=
    ⟨⟨⟨inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT (by omega)), hInvBetaPrimeLeTau⟩,
      general_bound_polynomial_exponent c' sc.T le_rfl (pow_le_pow_right₀ hOneLeT (by omega)) hBetaPrimeTPowLe⟩,
      hBetaPrimeTPowLe.trans hPowLe, (pow_le_pow_right₀ hOneLeG (by omega)).trans hRegAux, ⟨hScaleSpec.1, hnLogYBound, hInvTPowLeNegTwenty⟩⟩
  have hOneLeBetaPrimeT : 1 ≤ β' * sc.T := one_le_mul_of_one_le_of_one_le (by linarith only [hFourBetaLeBetaPrime, hHundredLeBeta]) hOneLeT
  have hTT' : sc.T ≤ sc.T ^ (c' + 20) := le_self_pow₀ hOneLeT (by omega)
  set Q : ℝ := (g.β * sc.T) ^ (c' + 21 + 1) with hQDef
  have hOneLeQ : 1 ≤ Q := one_le_pow₀ (hOneLeT.trans hP1)
  have hBetaPrimeTPowLeQ : β' * sc.T ^ (c' + 20) ≤ Q := by
    have e2 : 4 * sc.T ^ (c' + 21) ≤ sc.T ^ (c' + 21 + 1) := by
      rw [pow_succ sc.T (c' + 21)]; nlinarith only [pow_pos hTPos (c' + 21), hHundredLeT]
    have hBetaLePow : g.β ≤ g.β ^ (c' + 21 + 1) := le_self_pow₀ (by linarith only [hHundredLeBeta]) (by omega)
    calc β' * sc.T ^ (c' + 20) ≤ (4 * g.β * sc.T) * sc.T ^ (c' + 20) :=
          mul_le_mul_of_nonneg_right hBetaPrimeUpper hTPowShiftPos.le
      _ = g.β * (4 * sc.T ^ (c' + 21)) := by ring
      _ ≤ g.β ^ (c' + 21 + 1) * sc.T ^ (c' + 21 + 1) :=
          mul_le_mul hBetaLePow e2 (mul_nonneg (by norm_num) (pow_pos hTPos _).le) (pow_pos hBetaPos _).le
      _ = Q := by rw [hQDef, mul_pow]
  have hBetaPrimeTLeQ : β' * sc.T ≤ Q := (mul_le_mul_of_nonneg_left hTT' hBetaPrimePos.le).trans hBetaPrimeTPowLeQ
  have hNestedTPowLe : (sc.T ^ (c' + 20)) ^ cF ≤ sc.T ^ c := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeT (le_trans (Nat.mul_le_mul_right cF (by omega)) hcF)
  have hBetaPrimePowCFLe : (β' * sc.T ^ (c' + 20)) ^ cF ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T ^ (c' + 20)) ^ cF ≤ Q ^ cF := pow_le_pow_left₀ (mul_pos hBetaPrimePos hTPowShiftPos).le hBetaPrimeTPowLeQ cF
      _ = (g.β * sc.T) ^ ((c' + 21 + 1) * cF) := by rw [hQDef, ← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (hOneLeT.trans hP1) hcF
  set K0 : ℝ := (β' * sc.T) ^ c' with hK0Def
  have hOneLeKZero : 1 ≤ K0 := one_le_pow₀ hOneLeBetaPrimeT
  set E : ℕ := cF + c' * (n' + 2) with hEDef13
  have hOneLeYPow : 1 ≤ sc.Y ^ n' := one_le_pow₀ hOneLeY
  have hOneLeQPow : 1 ≤ Q ^ E := one_le_pow₀ hOneLeQ
  set A : ℝ := radius9 * sc.Y ^ n' * Q ^ E with hAEq5
  have hA1 : 1 ≤ A :=
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ A := mul_le_mul (mul_le_mul hR1 hOneLeYPow zero_le_one hRPos.le) hOneLeQPow zero_le_one
          (mul_nonneg hRPos.le (by linarith only [hOneLeYPow]))
  have hAPos : 0 < A := by linarith only [hA1]
  have hPowLeQPow : ∀ x : ℝ, ∀ e : ℕ, 0 ≤ x → x ≤ Q → e ≤ E → x ^ e ≤ Q ^ E := fun x e hx hxQ he =>
    (pow_le_pow_left₀ hx hxQ e).trans (pow_le_pow_right₀ hOneLeQ he)
  have hYPowMulLeA : ∀ y : ℝ, y ≤ Q ^ E → sc.Y ^ n' * y ≤ A := fun y hy => by
    calc sc.Y ^ n' * y ≤ sc.Y ^ n' * Q ^ E := mul_le_mul_of_nonneg_left hy (by linarith only [hOneLeYPow])
      _ ≤ radius9 * (sc.Y ^ n' * Q ^ E) := le_mul_of_one_le_left (mul_nonneg (by linarith only [hOneLeYPow]) (by linarith only [hOneLeQPow])) hR1
      _ = A := by rw [hAEq5, mul_assoc]
  set b : ℕ := n' + ⌈Real.logb 2 A⌉₊ with hbDef
  have hALePowTwo : A ≤ 2 ^ b := by
    have h := pow_mul_le_two_pow_blockExponent hAPos 0
    simp only [pow_zero, one_mul, blockExponent2, mul_zero, zero_add] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  let k : Fin (m + 1) → ℕ := fun i => b + (m - (i : ℕ)) * blockExponent2 K0 m
  have hTwoPowBLe : ∀ i, (2 : ℝ) ^ b ≤ 2 ^ k i := fun i => pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have hRBetaTPowLe : ∀ i, radius9 * (β' * sc.T) ^ c' ≤ (2 : ℝ) ^ k i := fun i => by
    have h1 : (β' * sc.T) ^ c' ≤ sc.Y ^ n' * Q ^ E :=
      (hPowLeQPow _ _ (mul_pos hBetaPrimePos hTPos).le hBetaPrimeTLeQ ((Nat.le_mul_of_pos_right c' (by omega)).trans (Nat.le_add_left _ _))).trans
        (le_mul_of_one_le_left (by linarith only [hOneLeQPow]) hOneLeYPow)
    calc radius9 * (β' * sc.T) ^ c' ≤ radius9 * (sc.Y ^ n' * Q ^ E) := mul_le_mul_of_nonneg_left h1 hRPos.le
      _ = A := by rw [hAEq5, mul_assoc]
      _ ≤ _ := hALePowTwo.trans (hTwoPowBLe i)
  have hYPowBetaTPowLe : ∀ i, sc.Y ^ n' * (β' * sc.T) ^ (c' * (n' + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    (hYPowMulLeA _ (hPowLeQPow _ _ (mul_pos hBetaPrimePos hTPos).le hBetaPrimeTLeQ
      ((Nat.mul_le_mul_left c' (by omega : n' + 1 ≤ n' + 2)).trans (Nat.le_add_left _ _)))).trans (hALePowTwo.trans (hTwoPowBLe i))
  have hUniformPowTwoBound : ∀ i, sc.Y ^ n' * (β' * sc.T ^ (c' + 20)) ^ cF ≤ (2 : ℝ) ^ k i := fun i =>
    (hYPowMulLeA _ (hPowLeQPow _ _ (mul_pos hBetaPrimePos hTPowShiftPos).le hBetaPrimeTPowLeQ (Nat.le_add_right _ _))).trans (hALePowTwo.trans (hTwoPowBLe i))
  have hLogQLeTheta : Real.log Q ≤ Θ := by
    have : Real.log Q = ((c' : ℝ) + 22) * Real.log (g.β * sc.T) := by
      rw [hQDef, Real.log_pow]; push_cast; ring
    rw [this]; exact hCPrimeAddLogBetaTLeTheta
  have hLogABound : Real.log A ≤ Θ ^ 2 + n' * Θ + E * Θ := by
    have e : Real.log A = Real.log radius9 + n' * Real.log sc.Y + E * Real.log Q := by
      rw [hAEq5, Real.log_mul (mul_pos hRPos (pow_pos (by linarith only [hOneLeY]) n')).ne' (pow_pos (by linarith only [hOneLeQ]) E).ne',
        Real.log_mul hRPos.ne' (pow_pos (by linarith only [hOneLeY]) n').ne', Real.log_pow, Real.log_pow]
    rw [e]
    have h1 : (n' : ℝ) * Real.log sc.Y ≤ n' * Θ := mul_le_mul_of_nonneg_left hLogYLeTheta hNPrimeNonneg
    have h2 : (E : ℝ) * Real.log Q ≤ E * Θ := mul_le_mul_of_nonneg_left hLogQLeTheta (Nat.cast_nonneg _)
    linarith only [hRAux, h1, h2]
  have hLogKZeroBound : Real.log K0 ≤ c' * Θ := by
    rw [hK0Def, Real.log_pow]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_log (mul_pos hBetaPrimePos hTPos) hBetaPrimeTLeQ).trans hLogQLeTheta) hCPrimeNonneg
  have hm : (m : ℝ) ≤ Θ := by
    have : (m : ℝ) ≤ r := by exact_mod_cast hS.mLeR
    linarith only [this, hS.r_le]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hECastEq : (E : ℝ) = cF + c' * (n' + 2) := by rw [hEDef13]; push_cast; ring
  have hHundredThetaSqLeCube : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_right hHundredLeTheta (sq_nonneg Θ); linarith only [this]
  have hThetaLeCube : Θ ≤ Θ ^ 3 := by linarith only [hsq, hHundredThetaSqLeCube, hHundredLeTheta]
  have hThetaSqLeCube : Θ ^ 2 ≤ Θ ^ 3 := by linarith only [hsq, hHundredThetaSqLeCube, hHundredLeTheta]
  have hLogTwoPowBound : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    have hScaleAux24 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLogTwoLtOne : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hceil : ∀ x : ℝ, 1 ≤ x → (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ Real.log x + Real.log 2 := by
      intro x hx
      have h := (Nat.ceil_lt_add_one (Real.logb_nonneg (b := 2) (by norm_num) hx)).le
      calc (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ (Real.logb 2 x + 1) * Real.log 2 :=
            mul_le_mul_of_nonneg_right h hScaleAux24.le
        _ = Real.log x + Real.log 2 := by rw [Real.logb, add_mul, div_mul_cancel₀ _ hScaleAux24.ne', one_mul]
    rw [Real.log_pow]
    have hki : (k i : ℝ) ≤ b + m * blockExponent2 K0 m := by
      have : k i ≤ b + m * blockExponent2 K0 m := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      exact_mod_cast this
    have hb : (b : ℝ) * Real.log 2 ≤ n' + Real.log A + 1 := by
      have h1 := hceil A hA1
      have h2 : (n' : ℝ) * Real.log 2 ≤ n' := mul_le_of_le_one_right hNPrimeNonneg hLogTwoLtOne.le
      rw [hbDef]; push_cast; linarith only [h1, h2, hLogTwoLtOne]
    have hd : (blockExponent2 K0 m : ℝ) * Real.log 2 ≤ 4 * m + c' * Θ + 1 := by
      have h1 := hceil K0 hOneLeKZero
      have h2 : (4 * m : ℝ) * Real.log 2 ≤ 4 * m := mul_le_of_le_one_right (by positivity) hLogTwoLtOne.le
      simp only [blockExponent2]; push_cast; linarith only [h1, h2, hLogTwoLtOne, hLogKZeroBound]
    have hKLogTwoSplit : (k i : ℝ) * Real.log 2 ≤ (b : ℝ) * Real.log 2 + m * ((blockExponent2 K0 m : ℝ) * Real.log 2) := by
      linarith only [mul_le_mul_of_nonneg_right hki hScaleAux24.le]
    have hMLogTermBound : (m : ℝ) * ((blockExponent2 K0 m : ℝ) * Real.log 2) ≤ m * (4 * m + c' * Θ + 1) :=
      mul_le_mul_of_nonneg_left hd hm0
    have p1 : (n' : ℝ) * Θ ≤ 2 * Θ ^ 3 := by linarith only [mul_le_mul_of_nonneg_right hn' hThetaNonneg]
    have p2 : (c' : ℝ) * ((n' : ℝ) * Θ) ≤ c' * (2 * Θ ^ 3) := mul_le_mul_of_nonneg_left p1 hCPrimeNonneg
    have hMProductLeThetaProduct : (m : ℝ) * (4 * m + c' * Θ + 1) ≤ Θ * (4 * Θ + c' * Θ + 1) :=
      mul_le_mul hm (by linarith only [hm]) (by linarith only [mul_nonneg hCPrimeNonneg hThetaNonneg, hm0]) hThetaNonneg
    have hCFThetaLeCubeMul : (cF : ℝ) * Θ ≤ cF * Θ ^ 3 := mul_le_mul_of_nonneg_left hThetaLeCube hCFNonneg
    have hCPrimeThetaLeCubeMul : (c' : ℝ) * Θ ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left hThetaLeCube hCPrimeNonneg
    have hCPrimeThetaSqLeCubeMul : (c' : ℝ) * Θ ^ 2 ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left hThetaSqLeCube hCPrimeNonneg
    rw [hECastEq] at hLogABound
    have hKLogTwoCubicBound : (k i : ℝ) * Real.log 2 ≤ (3 + cF + 5 * c') * Θ ^ 3 := by
      linarith only [hKLogTwoSplit, hb, hMLogTermBound, hLogABound, hn', p1, p2, hMProductLeThetaProduct, hCFThetaLeCubeMul, hCPrimeThetaLeCubeMul, hCPrimeThetaSqLeCubeMul, hHundredThetaSqLeCube, hsq, hHundredLeTheta]
    linarith only [hKLogTwoCubicBound, hB]
  have hTauLeInvNestedPow : sc.τ ≤ ((sc.T ^ (c' + 20)) ^ cF)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.tPowInvPos.le hTPos.le
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hTPos]; linarith only [sc.power_bound, (div_le_one hTPos).mpr hOneLeT, hOneLeT]
    have hTauLeE : sc.τ ≤ sc.e :=
      sc.tauBound2.trans ((pow_le_of_le_one h0 h1 (by norm_num)).trans (div_le_self sc.tPowInvPos.le hOneLeT))
    exact hTauLeE.trans (he.trans (inv_anti₀ (pow_pos hTPowShiftPos _) hNestedTPowLe))
  have hTwoPowLeExpT : ∀ i, (2 : ℝ) ^ k i ≤ Real.exp sc.T := fun i => by
    rw [← Real.exp_log (pow_pos two_pos (k i))]
    exact Real.exp_le_exp.mpr ((hLogTwoPowBound i).trans (by linarith only [hTRootLeT, Real.rpow_nonneg hTPos.le (1 / 1000 : ℝ)]))
  have hScalePowCondition : GridParameters cF sc' g' (sc.T ^ (c' + 20)) := general_bound_polynomial_exponent cF _ hTT' hNestedTPowLe hBetaPrimePowCFLe
  have h23 : 2 / sc.T ≤ 3 / sc.T := div_le_div_of_nonneg_right (by norm_num) hTPos.le
  have h12 : 1 / sc.T ≤ 2 / sc.T := div_le_div_of_nonneg_right (by norm_num) hTPos.le
  refine ⟨sc', g', k, hScaleConditions, rfl, rfl, rfl, rfl, rfl, le_two_pow_ceilLog2 _, rfl, ?_, ?_,
    fun i => (Nat.le_add_right n' _).trans (Nat.le_add_right b _), isModuliDominated_two_pow hOneLeKZero m b, hRBetaTPowLe, hYPowBetaTPowLe, hLogTwoPowBound,
    sum_shell_indicator_eq_full g', ?_⟩
  · rw [hExpKEtaEq]; linarith only [h23]
  · rw [hExpKEtaEq]; linarith only [h12]
  · exact ⟨fun i => (hF w sc' g' (sc.T ^ (c' + 20)) hTT' le_rfl hScalePowCondition (hBetaPrimePowCFLe.trans hPowLe) hTauLeInvNestedPow hInvBetaPrimeLeTau _ (2 ^ k i)
      (isDecreasingProfile_Ioc_indicator sc'.n g'.β (g'.β * Real.exp (g'.K * g'.η))) (isBandConstant_grid_profile g' _)
      (prefixProfile_Ioc_le_one _ _ _) (by push_cast; exact hUniformPowTwoBound i) (by push_cast; exact hTwoPowLeExpT i)).some⟩

end ZetaTheory.Filter
