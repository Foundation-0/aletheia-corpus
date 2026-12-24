/- Reading edition
Combines logarithmic and polynomial estimates to control the intermediate quantities and
final size requirements of two successive submodule matrix approximations.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2.Foundations

namespace GridParameterBounds

theorem log_nonneg_le_four_mul {N T G' e' c x : ℝ} (hN : 1 ≤ N) (hT : 100 ≤ T) (hOneLeGPrime : 1 ≤ G') (he'0 : 0 < e')
    (hLogRatioLeT3 : Real.log (G' / e') ≤ T) (hCutCondition : N ≤ Real.exp T) (hc0 : 0 ≤ c) (hc : c ≤ 16) (hx1 : 1 ≤ x)
    (hx : x ≤ c * N ^ 2 * (G' / e')) : 0 ≤ Real.log x ∧ Real.log x ≤ 4 * T := by
  refine ⟨Real.log_nonneg hx1, ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hE : T + 1 ≤ Real.exp T := Real.add_one_le_exp T
  have hGPrimeDivEPrimeNonneg : 0 ≤ G' / e' := div_nonneg (by linarith) he'0.le
  have hq : G' / e' ≤ Real.exp T := (Real.log_le_iff_le_exp (div_pos (by linarith) he'0)).1 hLogRatioLeT3
  have hN2 : N ^ 2 ≤ Real.exp T ^ 2 := pow_le_pow_left₀ (by linarith) hCutCondition 2
  have h4 : Real.exp (4 * T) = Real.exp T * Real.exp T ^ 2 * Real.exp T := by
    rw [show 4 * T = T + T + T + T by ring, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [h4]
  calc x ≤ c * N ^ 2 * (G' / e') := hx
    _ ≤ Real.exp T * Real.exp T ^ 2 * Real.exp T :=
      mul_le_mul (mul_le_mul (by linarith) hN2 (by positivity) (by positivity)) hq hGPrimeDivEPrimeNonneg (by positivity)

theorem growth_scale_bounds {supportedSet N T G G' : ℝ} (hExpNonneg3 : 1 ≤ supportedSet) (hN : 1 ≤ N) (hOneLeT5 : 1 ≤ T) (hOneLeGPrime : 1 ≤ G')
    (hG : (50 * supportedSet * N ^ 2 * T) ^ 2 * G' ≤ G) :
    2500 * (N * (supportedSet * N ^ 2 * T * G')) ≤ G ∧ 2500 * (supportedSet * N ^ 2 * T * G') ≤ G ∧ N ≤ G ∧
      200000 * (supportedSet * N ^ 7 * G' * (supportedSet * N ^ 2 * T * G')) ≤ G ^ 3 := by
  have hNPos7 : 0 ≤ N := by linarith
  have hGPrimeNonneg : 0 ≤ G' := by linarith
  have hOneLeConstMulT : 1 ≤ supportedSet * T := one_le_mul_of_one_le_of_one_le hExpNonneg3 hOneLeT5
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hOneLeNSq : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have hP1 : 1 ≤ supportedSet * N ^ 2 * T := by
    linarith [mul_nonneg (sub_nonneg.2 hOneLeConstMulT) (sub_nonneg.2 hOneLeNSq)]
  have hPN : N ≤ supportedSet * N ^ 2 * T := by linarith [mul_nonneg (sq_nonneg N) (sub_nonneg.2 hOneLeConstMulT)]
  have hK1 : 1 ≤ supportedSet * N ^ 2 * T * G' := by
    linarith [mul_nonneg (sub_nonneg.2 hP1) (sub_nonneg.2 hOneLeGPrime)]
  have hK0 : 0 ≤ supportedSet * N ^ 2 * T * G' := by linarith
  have hGK : 2500 * (supportedSet * N ^ 2 * T) * (supportedSet * N ^ 2 * T * G') ≤ G := by linarith
  have hScaledProductLeG : 2500 * (N * (supportedSet * N ^ 2 * T * G')) ≤ G := by
    linarith [mul_le_mul_of_nonneg_right hPN hK0]
  have hNLeG6 : N ≤ G := by linarith [mul_le_mul_of_nonneg_left hK1 hNPos7, mul_nonneg hNPos7 hK0]
  have hGNonneg : 0 ≤ G := by linarith
  have hScaledProductNonneg : 0 ≤ 2500 * (supportedSet * N ^ 2 * T) * (supportedSet * N ^ 2 * T * G') := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ supportedSet * N ^ 2 * T) hK0]
  have hNPowSevenGPrimeKNonneg : 0 ≤ N ^ 7 * G' * (supportedSet * N ^ 2 * T * G') := mul_nonneg (mul_nonneg (pow_nonneg hNPos7 7) hGPrimeNonneg) hK0
  have h1 := mul_le_mul (mul_le_mul hGK hGK hScaledProductNonneg hGNonneg) hNLeG6 hNPos7 (mul_nonneg hGNonneg hGNonneg)
  have h2 : supportedSet ≤ supportedSet ^ 3 * T ^ 3 := by
    have : 1 ≤ supportedSet ^ 2 * T ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hExpNonneg3) (one_le_pow₀ hOneLeT5)
    linarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ supportedSet)]
  have h3 := mul_le_mul_of_nonneg_right h2 hNPowSevenGPrimeKNonneg
  have h4 : 0 ≤ supportedSet ^ 3 * T ^ 3 * (N ^ 7 * G' * (supportedSet * N ^ 2 * T * G')) := mul_nonneg (by positivity) hNPowSevenGPrimeKNonneg
  refine ⟨hScaledProductLeG, by linarith [mul_le_mul_of_nonneg_right hP1 hK0], hNLeG6, ?_⟩
  linarith [h1, h3, h4]

theorem cut_parameter_bounds2 {d supportedSet N T G e Λ G' A H₁ M₂ H₂ : ℝ} (hOneLeCardD2 : 1 ≤ d) (hdc : d ≤ supportedSet) (hN : 1 ≤ N)
    (hT : 100 ≤ T) (hTLeG : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (hOneLeGPrime : 1 ≤ G')
    (hG : (50 * supportedSet * N ^ 2 * T) ^ 2 * G' ≤ G) (hNormNonneg5 : 0 ≤ A) (hA : A ≤ 3 * N * G') (hHOneNonneg2 : 0 ≤ H₁)
    (hH₁ : H₁ ≤ 13 * (supportedSet * N ^ 2 * T * G')) (hNestedProductNonneg : 0 ≤ M₂) (hM₂ : M₂ ≤ 8 * N ^ 2 * G') (hHTwoNonneg : 0 ≤ H₂)
    (hH₂ : H₂ ≤ 45 * N * (supportedSet * N ^ 2 * T * G')) :
    d * (8 * A * N ^ 3 * H₁) / (e / (4 * N)) ^ 3 ≤ Λ ∧ d * (8 * M₂ * N ^ 3 * H₂) / (e / 4) ^ 3 ≤ Λ ∧
      2 * M₂ ≤ G ∧ H₂ ≤ G := by
  have hExpNonneg3 : 1 ≤ supportedSet := hOneLeCardD2.trans hdc
  have hOneLeT5 : 1 ≤ T := by linarith
  have hNPos7 : 0 ≤ N := by linarith
  have hGPrimeNonneg : 0 ≤ G' := by linarith
  obtain ⟨hScaledProductLeG, hGK, hNLeG6, hGKConclusion⟩ := growth_scale_bounds hExpNonneg3 hN hOneLeT5 hOneLeGPrime hG
  have hOneLeConstMulT : 1 ≤ supportedSet * T := one_le_mul_of_one_le_of_one_le hExpNonneg3 hOneLeT5
  have hK0 : 0 ≤ supportedSet * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left hOneLeConstMulT (mul_nonneg (sq_nonneg N) hGPrimeNonneg), mul_nonneg (sq_nonneg N) hGPrimeNonneg]
  have hGNonneg : 0 ≤ G := by linarith
  have hScaledNPowSevenGKNonneg : 0 ≤ supportedSet * N ^ 7 * G' * (supportedSet * N ^ 2 * T * G') :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hNPos7 7)) hGPrimeNonneg) hK0
  have hT' : 1 / T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hOneLeGDivE : 1 ≤ G / e := by rw [le_div_iff₀ he]; linarith
  have hfin : ∀ X : ℝ, X ≤ G ^ 3 → X / e ^ 3 ≤ Λ := fun X hX =>
    calc X / e ^ 3 ≤ G ^ 3 / e ^ 3 := div_le_div_of_nonneg_right hX (pow_pos he 3).le
      _ = (G / e) ^ 3 := (div_pow G e 3).symm
      _ ≤ (G / e) ^ 20 := pow_le_pow_right₀ hOneLeGDivE (by norm_num)
      _ ≤ Λ := hΛ
  have hNGPrimeNonneg : 0 ≤ 3 * N * G' := by have := mul_nonneg hNPos7 hGPrimeNonneg; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have s1 := mul_le_mul hA hH₁ hHOneNonneg2 hNGPrimeNonneg
    have s2 : 8 * A * N ^ 3 * H₁ ≤ 8 * (3 * N * G') * N ^ 3 * (13 * (supportedSet * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg hNPos7 3)]
    have s0 : 0 ≤ 8 * A * N ^ 3 * H₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNormNonneg5) (pow_nonneg hNPos7 3)) hHOneNonneg2
    have hSqrtBound6 := mul_le_mul hdc s2 s0 (by linarith)
    have hScaledBound13 := mul_le_mul_of_nonneg_right hSqrtBound6 (pow_nonneg (by linarith : (0 : ℝ) ≤ 4 * N) 3)
    linarith [hScaledBound13, hGKConclusion, hScaledNPowSevenGKNonneg]
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have hEightNSqGPrimeNonneg : 0 ≤ 8 * N ^ 2 * G' := by have := mul_nonneg (sq_nonneg N) hGPrimeNonneg; linarith
    have s1 := mul_le_mul hM₂ hH₂ hHTwoNonneg hEightNSqGPrimeNonneg
    have s2 : 8 * M₂ * N ^ 3 * H₂ ≤
        8 * (8 * N ^ 2 * G') * N ^ 3 * (45 * N * (supportedSet * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg hNPos7 3)]
    have s0 : 0 ≤ 8 * M₂ * N ^ 3 * H₂ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNestedProductNonneg) (pow_nonneg hNPos7 3)) hHTwoNonneg
    have hSqrtBound6 := mul_le_mul hdc s2 s0 (by linarith)
    have hScaledBound13 := mul_le_mul_of_nonneg_right hSqrtBound6 (by norm_num : (0 : ℝ) ≤ 4 ^ 3)
    have hScaledNPowSixGKNonneg : 0 ≤ supportedSet * N ^ 6 * G' * (supportedSet * N ^ 2 * T * G') := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ supportedSet) (pow_nonneg hNPos7 6)) hGPrimeNonneg) hK0
      linarith
    have hScaledNLe := mul_le_mul_of_nonneg_left hN hScaledNPowSixGKNonneg
    linarith [hScaledBound13, hGKConclusion, hScaledNPowSevenGKNonneg, hScaledNLe]
  · linarith [mul_le_mul_of_nonneg_left hOneLeConstMulT (mul_nonneg (sq_nonneg N) hGPrimeNonneg)]
  · linarith [mul_nonneg hNPos7 hK0]

theorem two_stage_parameter_bounds {d supportedSet N T G' L₁ L₂ : ℝ} (hOneLeCardD2 : 1 ≤ d) (hdc : d ≤ supportedSet) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (hOneLeGPrime : 1 ≤ G') (hLOneNonneg : 0 ≤ L₁) (h1b : L₁ ≤ 4 * T) (hLTwoNonneg : 0 ≤ L₂) (h2b : L₂ ≤ 4 * T) :
    0 ≤ N * (G' + 2) ∧ N * (G' + 2) ≤ 3 * N * G' ∧
    0 ≤ N * G' + supportedSet * N * (N * (G' + 2)) * L₁ ∧
    N * G' + supportedSet * N * (N * (G' + 2)) * L₁ ≤ 13 * (supportedSet * N ^ 2 * T * G') ∧
    0 ≤ N * (2 * (N * (G' + 2)) + 2) ∧ N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' ∧
    0 ≤ N * (N * G' + supportedSet * N * (N * (G' + 2)) * L₁) + supportedSet * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ∧
    N * (N * G' + supportedSet * N * (N * (G' + 2)) * L₁) + supportedSet * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ≤
      45 * N * (supportedSet * N ^ 2 * T * G') := by
  have hNPos7 : 0 ≤ N := by linarith
  have hGPrimeNonneg : 0 ≤ G' := by linarith
  have hExpNonneg3 : 0 ≤ supportedSet := by linarith
  have hCNNonneg : 0 ≤ supportedSet * N := mul_nonneg hExpNonneg3 hNPos7
  have hNGPrimeNonneg : 0 ≤ N * G' := mul_nonneg hNPos7 hGPrimeNonneg
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN hNPos7]
  have hNSqLeMulGPrime : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left hOneLeGPrime (sq_nonneg N)]
  have hNSqGPrimeNonneg : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) hGPrimeNonneg
  have hOneLeConstMulT : 1 ≤ supportedSet * T := one_le_mul_of_one_le_of_one_le (hOneLeCardD2.trans hdc) (by linarith)
  have hK : N ^ 2 * G' ≤ supportedSet * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left hOneLeConstMulT hNSqGPrimeNonneg]
  have hNormNonneg5 : 0 ≤ N * (G' + 2) := by linarith
  have hA : N * (G' + 2) ≤ 3 * N * G' := by linarith [mul_le_mul_of_nonneg_left hOneLeGPrime hNPos7]
  have hI0 : 0 ≤ supportedSet * N * (N * (G' + 2)) * L₁ := mul_nonneg (mul_nonneg hCNNonneg hNormNonneg5) hLOneNonneg
  have hHOneNonneg2 : 0 ≤ N * G' + supportedSet * N * (N * (G' + 2)) * L₁ := by linarith
  have hH₁ : N * G' + supportedSet * N * (N * (G' + 2)) * L₁ ≤ 13 * (supportedSet * N ^ 2 * T * G') := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hA hCNNonneg) h1b hLOneNonneg
      (by linarith [mul_nonneg hCNNonneg hNGPrimeNonneg])
    linarith [mul_le_mul_of_nonneg_right hNN hGPrimeNonneg]
  have hNestedProductNonneg : 0 ≤ N * (2 * (N * (G' + 2)) + 2) := by linarith [sq_nonneg N]
  have hM₂ : N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' := by linarith
  have hScaledLTwoNonneg : 0 ≤ supportedSet * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ := mul_nonneg (mul_nonneg hCNNonneg hNestedProductNonneg) hLTwoNonneg
  refine ⟨hNormNonneg5, hA, hHOneNonneg2, hH₁, hNestedProductNonneg, hM₂, by linarith [mul_nonneg hNPos7 hHOneNonneg2], ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hH₁ hNPos7
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hM₂ hCNNonneg) h2b hLTwoNonneg (by linarith [mul_nonneg hCNNonneg hNSqGPrimeNonneg])
  linarith

end GridParameterBounds

theorem two_stage_matrix_bounds {d supportedSet N T G e Λ G' e' : ℝ} (hOneLeCardD2 : 1 ≤ d) (hdc : d ≤ supportedSet) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (hTLeG : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (hOneLeGPrime : 1 ≤ G') (he'0 : 0 < e')
    (hELeOne2 : e' ≤ 1) (hLogRatioLeT3 : Real.log (G' / e') ≤ T) (hCutCondition : N ≤ Real.exp T)
    (hG : (50 * supportedSet * N ^ 2 * T) ^ 2 * G' ≤ G) :
    0 ≤ N * G' + supportedSet * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)) ∧
    d * (8 * (N * (G' + 2)) * N ^ 3 *
        (N * G' + supportedSet * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))) /
      (e / (4 * N)) ^ 3 ≤ Λ ∧
    d * (8 * (N * (2 * (N * (G' + 2)) + 2)) * N ^ 3 *
        (N * (N * G' + supportedSet * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
          supportedSet * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e'))) /
      (e / 4) ^ 3 ≤ Λ ∧
    2 * (N * (2 * (N * (G' + 2)) + 2)) ≤ G ∧
    N * (N * G' + supportedSet * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
        supportedSet * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') ≤ G := by
  have hNPos7 : 0 ≤ N := by linarith
  have hGPrimeNonneg : 0 ≤ G' := by linarith
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN hNPos7]
  have hOneLeNSq : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have hNSqLeMulGPrime : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left hOneLeGPrime (sq_nonneg N)]
  have hNSqGPrimeNonneg : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) hGPrimeNonneg
  have hOneLeRatio : 1 ≤ 2 * (N * (G' + 2)) / (e' / N) := by
    rw [div_div_eq_mul_div, le_div_iff₀ he'0]; linarith
  have hRatioLeSixNSqGDivE : 2 * (N * (G' + 2)) / (e' / N) ≤ 6 * N ^ 2 * (G' / e') := by
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  have hOneLeRatio2 : 1 ≤ 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' := by
    rw [le_div_iff₀ he'0]; linarith
  have hRatioLeSixteenNSqGDivE : 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' ≤ 16 * N ^ 2 * (G' / e') := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  obtain ⟨hLOneNonneg, h1b⟩ := GridParameterBounds.log_nonneg_le_four_mul hN hT hOneLeGPrime he'0 hLogRatioLeT3 hCutCondition (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num) hOneLeRatio hRatioLeSixNSqGDivE
  obtain ⟨hLTwoNonneg, h2b⟩ := GridParameterBounds.log_nonneg_le_four_mul hN hT hOneLeGPrime he'0 hLogRatioLeT3 hCutCondition (by norm_num : (0 : ℝ) ≤ 16)
    (by norm_num) hOneLeRatio2 hRatioLeSixteenNSqGDivE
  generalize Real.log (2 * (N * (G' + 2)) / (e' / N)) = L₁ at hLOneNonneg h1b ⊢
  generalize Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') = L₂ at hLTwoNonneg h2b ⊢
  obtain ⟨hNormNonneg5, hA, hHOneNonneg2, hH₁, hNestedProductNonneg, hM₂, hHTwoNonneg, hH₂⟩ := GridParameterBounds.two_stage_parameter_bounds hOneLeCardD2 hdc hN hT hOneLeGPrime hLOneNonneg h1b hLTwoNonneg h2b
  exact ⟨hHOneNonneg2, GridParameterBounds.cut_parameter_bounds2 hOneLeCardD2 hdc hN hT hTLeG he he1 hΛ hOneLeGPrime hG hNormNonneg5 hA hHOneNonneg2 hH₁ hNestedProductNonneg hM₂ hHTwoNonneg hH₂⟩

end ZeroEstimates.Field.Quantitative2.Foundations
