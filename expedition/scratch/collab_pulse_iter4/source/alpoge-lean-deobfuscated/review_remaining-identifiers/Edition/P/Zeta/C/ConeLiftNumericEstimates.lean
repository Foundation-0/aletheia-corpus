/- Reading edition
Proves two explicit numerical inequalities in the parameters Θ, G and Λ and uses them to
turn cone approximants with tagged capacity moduli into a lift relation.
-/

module

public import P.Zeta.W.WindowLiftAndScaleCoarsening
public import P.Zeta.F.FilterKernelAndPlaceTransforms
public import P.Zeta.W.WindowFamilyStackFilter
public import P.Zeta.W.WindowStackFilterAssembly
public import P.Zeta.F.FilterNumericalInequalities
public import P.Zeta.F.FilterParameterMonotonicity
public import P.Zeta.P.PrimeReductionGramLift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ConeLiftBounds

theorem error_sum_le_half {P Θ u e₁ e₂ a b S : ℝ} (hΘ : 100 ≤ Θ) (hP : 1 ≤ P) (hu0 : 0 < u)
    (hUProdLeOne : u * (P * Θ ^ 2) ≤ 1) (he₁ : 0 ≤ e₁) (hEOneLeU : e₁ ≤ u) (he₂ : 0 ≤ e₂) (hETwoLeU : e₂ ≤ u)
    (ha : 0 ≤ a) (ha' : a ≤ P) (hb : 0 ≤ b) (hb' : b ≤ P) (hS : 0 < S) :
    (a + b) * (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) +
      (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) ^ 2 / 2 ≤ 1 / 2 := by
  have hCancel8 : 8 * S * (u ^ 2 / (8 * S)) = u ^ 2 := by field_simp
  rw [hCancel8, Real.sqrt_sq hu0.le]
  set E := 2 * (e₁ + e₂ + 4 * u) + u with hE
  have hENonneg : 0 ≤ E := by rw [hE]; linarith
  have hELe3 : E ≤ 13 * u := by rw [hE]; linarith
  have hThetaSqLower : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have hUPSmall : u * P * 10000 ≤ 1 := by
    have h1 : u * P * 10000 ≤ u * P * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left hThetaSqLower (mul_nonneg hu0.le (by linarith))
    nlinarith
  have hu : u * 10000 ≤ 1 := by nlinarith
  have h1 : (a + b) * E ≤ (2 * P) * (13 * u) :=
    mul_le_mul (by linarith) hELe3 hENonneg (by linarith)
  have h2 : E ^ 2 ≤ (13 * u) ^ 2 := pow_le_pow_left₀ hENonneg hELe3 2
  nlinarith

theorem ratio_bound_lt_one {G u Λ B₁ B₂ : ℝ} (hG : 100 ≤ G) (hu0 : 0 < u) (hu1 : u ≤ 1) (huG : 1 ≤ u * G)
    (hΛ : G ^ 13 ≤ Λ) (hB₁ : B₁ ≤ G ^ 2) (hB₂ : B₂ ≤ G ^ 2) :
    1 / 2 + (B₁ + B₂ + 2000 * (G ^ 2 + 2 * u) * (2 * (G ^ 2 + 2 * u) / u)) /
      (u ^ 2 / (8 * (G ^ 2 + 2 * u)) * Λ) < 1 := by
  set S := G ^ 2 + 2 * u with hSEq3
  have hGSqLower : (10000 : ℝ) ≤ G ^ 2 := by nlinarith
  have hS1 : G ^ 2 ≤ S := by rw [hSEq3]; linarith
  have hSLeThreeGSq : S ≤ 3 * G ^ 2 := by rw [hSEq3]; linarith
  have hS0 : 0 < S := by linarith
  have hGPos : 0 < G := by linarith
  have hinv : 1 / u ≤ G := by rw [div_le_iff₀ hu0]; linarith
  have hnum : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 2 * G ^ 2 + 4000 * S ^ 2 * G := by
    have e : 2000 * S * (2 * S / u) = 4000 * S ^ 2 * (1 / u) := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 4000 * S ^ 2)
    linarith
  have hSSqLeNineGFourth : S ^ 2 ≤ 9 * G ^ 4 := by nlinarith
  have hSumLeGPower : 2 * G ^ 2 + 4000 * S ^ 2 * G ≤ 36002 * G ^ 5 := by
    have h1 : 4000 * S ^ 2 * G ≤ 36000 * G ^ 5 := by nlinarith
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 5 := by
      have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    linarith
  have hu2 : 1 ≤ u ^ 2 * G ^ 2 := by nlinarith
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < u ^ 2 / (8 * S) * Λ := by positivity
  have hGFourthLower : (100000000 : ℝ) ≤ G ^ 4 := by nlinarith
  have hProductLtLambda : 16 * S * (36002 * G ^ 5) * G ^ 2 < Λ := by
    have h1 : 16 * S * (36002 * G ^ 5) * G ^ 2 ≤ 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 := by
      have : 0 ≤ (36002 * G ^ 5) * G ^ 2 := by positivity
      nlinarith
    have h2 : 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 = 1728096 * G ^ 9 := by ring
    have h3 : 1728096 * G ^ 9 < G ^ 4 * G ^ 9 := by
      have : 0 < G ^ 9 := by positivity
      nlinarith
    have h4 : G ^ 4 * G ^ 9 = G ^ 13 := by ring
    linarith
  have hRatioLtHalf : (B₁ + B₂ + 2000 * S * (2 * S / u)) / (u ^ 2 / (8 * S) * Λ) < 1 / 2 := by
    rw [div_lt_iff₀ hden]
    have hN : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 36002 * G ^ 5 := hnum.trans hSumLeGPower
    have hNPos7 : 0 ≤ 36002 * G ^ 5 := by positivity
    have hLambdaLeScaledLambda : Λ ≤ u ^ 2 * G ^ 2 * Λ := by nlinarith
    have e : 1 / 2 * (u ^ 2 / (8 * S) * Λ) = u ^ 2 * Λ / (16 * S) := by field_simp; ring
    rw [e, lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * S)]
    have h5 : 16 * S * (36002 * G ^ 5) * G ^ 2 < u ^ 2 * G ^ 2 * Λ := lt_of_lt_of_le hProductLtLambda hLambdaLeScaledLambda
    have hScaledNumeratorUpper : (B₁ + B₂ + 2000 * S * (2 * S / u)) * (16 * S) ≤ 36002 * G ^ 5 * (16 * S) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h7 : 36002 * G ^ 5 * (16 * S) * G ^ 2 < u ^ 2 * Λ * G ^ 2 := by linarith
    have hGSqPos : 0 < G ^ 2 := by positivity
    have hCancel8 := lt_of_mul_lt_mul_right h7 hGSqPos.le
    linarith
  linarith

end ZetaTheory.Filter.ConeLiftBounds

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem cone_lift_le_of_capacity (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : InfiniteDepthScaling, ScaleBounds7 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], isModuliDominated ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.VanishingWeights sc' (Q' i) (Cone.prefixProfile sc'.n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q' α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ B : SampleDomain → ResidueBox (κ := κ) Q', Uniform2 B →
      5 * κ * (tetrahedralNumber m : ℝ) * (indicatorWeight - ε / 2) - 1 ≤
        pairing2 ((windowFamily (κ := κ) ϖ R' K).Y B) ((StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData).Y B) := by
  obtain ⟨auxExponent, hAgreement, ha⟩ := WindowFamilyStackFilter.exists_window_stack_filter hH
  obtain ⟨tailComplementSum, cp, hp⟩ := WindowFamilyStackFilter.exists_window_stack_approximant hH
  obtain ⟨cs, hs⟩ := scaled_error_five_mul_poly_le_one (auxExponent + 2) 0
  refine ⟨auxExponent + tailComplementSum, hAgreement + cp + cs + 416, ?_⟩
  intro w sc g hE ε Θ r κ m N hNPos7 ϖ i₀ kl logTwoSteps hS R' hOneLeScale hRBound sc' hEPrime hω hT hG hn Q' hQPrimePos hQPrimePowerCondition hQPrimeAux K J' B hB
  have hOneLeBetaT := hE.one_le_beta_mul_T
  have hQPrimeReducedPower : isModuliDominated ((g.β * sc.T) ^ hAgreement) Q' := hQPrimePowerCondition.mono (pow_le_pow_right₀ hOneLeBetaT (by omega))
  have hfp : isModuliDominated ((g.β * sc.T) ^ cp) Q' := hQPrimePowerCondition.mono (pow_le_pow_right₀ hOneLeBetaT (by omega))
  obtain ⟨⟨R₁, B₁, e₁, hx, hR₁, hB₁, he₁⟩, ⟨R₂, B₂, e₂, hy, hR₂, hB₂, he₂⟩, hnx, hny⟩ :=
    ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) R' hOneLeScale hRBound sc'
      (hEPrime.mono (by omega)) hω hT hG hn Q' hQPrimeReducedPower hQPrimeAux K J' B hB
  have hM := hp w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) R' hOneLeScale hRBound
    sc' (hEPrime.mono (by omega)) hω hT hG hn Q' hfp hQPrimeAux K J' B hB
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hHundredLeG2 : (100 : ℝ) ≤ sc.G := hHundredLeT.trans sc.threshold_le_half
  have hu0 : 0 < PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_pos_of_pos (by linarith) _
  have hu1 := scaled_error_le_one sc 5
  have hLowDigitSumMono : PrimePowerApproximation.lowDigitSum sc 4 ≤ PrimePowerApproximation.lowDigitSum sc 5 := low_digit_sum_le_succ sc 4
  have hInvTLeLowDigitSum : sc.T⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := sc.T) (by linarith) (show (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5) by norm_num)
    rw [Real.rpow_neg_one] at h
    unfold PrimePowerApproximation.lowDigitSum
    exact h
  have huG : 1 ≤ PrimePowerApproximation.lowDigitSum sc 5 * sc.G := by
    have h1 : 1 ≤ PrimePowerApproximation.lowDigitSum sc 5 * sc.T := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)] at hInvTLeLowDigitSum
      linarith [mul_comm sc.T (PrimePowerApproximation.lowDigitSum sc 5)]
    have h2 : PrimePowerApproximation.lowDigitSum sc 5 * sc.T ≤ PrimePowerApproximation.lowDigitSum sc 5 * sc.G := mul_le_mul_of_nonneg_left sc.threshold_le_half hu0.le
    linarith
  have hΛ : (sc.G ^ 32) ^ 13 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans hE.lambdaLe
  have hGLeGPow : sc.G ≤ sc.G ^ 32 := le_self_pow₀ (by linarith) (by norm_num)
  have hHundredLeG : (100 : ℝ) ≤ sc.G ^ 32 := hHundredLeG2.trans hGLeGPow
  have hOneLeProd4 : 1 ≤ PrimePowerApproximation.lowDigitSum sc 5 * sc.G ^ 32 := huG.trans (mul_le_mul_of_nonneg_left hGLeGPow hu0.le)
  have hR₁' : R₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₁
  have hR₂' : R₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hBOneLeGPowSq : B₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₁
  have hBTwoLeGPowSq : B₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hS.theta_ge_hundred]
  have hThetaEstimate := hs sc Θ hS.theta_ge_hundred (le_trans (pow_le_pow_right₀ hOneLeTheta (by omega)) hS.baseLe2)
  have hP1 : (1 : ℝ) ≤ Θ ^ auxExponent := one_le_pow₀ hOneLeTheta
  have hUProdLeOne : PrimePowerApproximation.lowDigitSum sc 5 * (Θ ^ auxExponent * Θ ^ 2) ≤ 1 := by
    rw [← pow_add]
    have : 0 ≤ Θ ^ (auxExponent + 2) := by positivity
    simp only [pow_zero] at hThetaEstimate
    nlinarith
  have hEOneNonneg : 0 ≤ e₁ := by obtain ⟨z, -, hz⟩ := hx; exact dist_nonneg.trans hz
  have hETwoNonneg : 0 ≤ e₂ := by obtain ⟨z, -, hz⟩ := hy; exact dist_nonneg.trans hz
  have hS0 : 0 < (sc.G ^ 32) ^ 2 + 2 * PrimePowerApproximation.lowDigitSum sc 5 := by positivity
  have hK : 0 < PrimePowerApproximation.lowDigitSum sc 5 ^ 2 / (8 * ((sc.G ^ 32) ^ 2 + 2 * PrimePowerApproximation.lowDigitSum sc 5)) := by positivity
  have hD := ZetaTheory.IsAdmissibleZeta.PrimeReductionGramLift.gram_lower_of_forMostGoodPrimes w hx hy hu0 (by linarith : R₁ + 2 * PrimePowerApproximation.lowDigitSum sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * PrimePowerApproximation.lowDigitSum sc 5)
    (by linarith : R₂ + 2 * PrimePowerApproximation.lowDigitSum sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * PrimePowerApproximation.lowDigitSum sc 5) hK sc.ω hM (by norm_num)
    (ConeLiftBounds.ratio_bound_lt_one hHundredLeG hu0 hu1 hOneLeProd4 hΛ hBOneLeGPowSq hBTwoLeGPowSq)
  have hL := ConeLiftBounds.error_sum_le_half hS.theta_ge_hundred hP1 hu0 hUProdLeOne hEOneNonneg (he₁.trans hLowDigitSumMono) hETwoNonneg (he₂.trans hLowDigitSumMono)
    (normOf_nonneg _) hnx (normOf_nonneg _) hny hS0
  linarith

end ZetaTheory.Filter
