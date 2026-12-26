/- Reading edition
Collects explicit real inequalities among powers of T at least 100, error terms and
thresholds Λ, bundling them into the parameter constraints required by later approximation
and counting arguments.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.S.ShearGramLowerBoundBudget
public import P.AuxiliaryBounds.S.SizeArithmeticAndEntropy

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
namespace ScaleArithmetic
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

theorem activity_sum_le_pow {G x betaScale2 R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (hTLe20 : T ≤ x) (hG : T ≤ G)
    (hMatchLe : betaScale2 ≤ x ^ 2) (hR : R ≤ 3 * x ^ 6) :
    (betaScale2 * G + R) + (betaScale2 * G + x ^ c') + T ^ 2 + 100 ≤ 8 * G * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have hOneLeG : 1 ≤ G := by linarith
  have hy2 : x ^ 2 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hPowMono13 : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  have hTSqLe6 : T ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hTLe20 2
  have hy0 : 0 ≤ x ^ (c' + 6) := by positivity
  have hPowLeGMul : x ^ (c' + 6) ≤ G * x ^ (c' + 6) := le_mul_of_one_le_left hy0 hOneLeG
  have hMulLe : betaScale2 * G ≤ x ^ (c' + 6) * G := mul_le_mul_of_nonneg_right (hMatchLe.trans hy2) (by linarith)
  nlinarith

theorem sum_le_eight_pow {x Q R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (hTLe20 : T ≤ x) (hQ : Q ≤ x ^ 6)
    (hR : R ≤ 3 * x ^ 6) : (Q + 1 + R) + x ^ c' + T + 100 ≤ 8 * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have hPowMono13 : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  linarith

theorem k_add_two_le_pow {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) : (k : ℝ) + 2 ≤ T ^ 62 := by
  have hOneLeT5 : 1 ≤ T := by linarith
  have hTLePow : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ hOneLeT5 (show 1 ≤ 61 by norm_num)
  calc (k : ℝ) + 2 ≤ 2 * T ^ 61 := by linarith
    _ ≤ T * T ^ 61 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = T ^ 62 := by ring

theorem weighted_error_le_fiftieth {T Λ : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) (hΛ : T ^ 190 ≤ Λ) :
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 50 := by
  have hOneLeT5 : 1 ≤ T := by linarith
  have hTPos4 : 0 < T := by linarith
  have hKBound12 := k_add_two_le_pow hT hk
  have hCardNe2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hLambdaLower3 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h1 : ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ 1 / 100 := by
    have hHundredLe : 100 ≤ T ^ 128 := hT.trans (by simpa using pow_le_pow_right₀ hOneLeT5 (show 1 ≤ 128 by norm_num))
    calc ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ T ^ 62 * (T ^ 190)⁻¹ :=
          mul_le_mul_of_nonneg_right hKBound12 (by positivity)
      _ = (T ^ 128)⁻¹ := by field_simp
      _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hHundredLe
  have h2 : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have hKLe : (k : ℝ) + 1 ≤ T ^ 62 := by linarith
    have hTSqLe6 : T ^ 2 + 1 ≤ 2 * T ^ 2 := by nlinarith
    have hnum : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1)) ≤ 8 * T ^ 188 := by
      calc ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1))
          ≤ T ^ 62 * (4 * (T ^ 62) ^ 2 * (2 * T ^ 2)) := by gcongr
        _ = 8 * T ^ 188 := by ring
    have hPowGap : 800 * T ^ 188 ≤ T ^ 190 := by
      have : (800 : ℝ) ≤ T ^ 2 := by nlinarith
      calc 800 * T ^ 188 ≤ T ^ 2 * T ^ 188 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 190 := by ring
    rw [← mul_div_assoc, div_le_iff₀ hLambdaLower3]
    linarith
  calc ((k : ℝ) + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ)
      = ((k : ℝ) + 2) * (T ^ 190)⁻¹ + ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) := by ring
    _ ≤ 1 / 50 := by linarith

theorem parameter_constraints_bundle {T β G e Λ betaScale2 : ℝ} {c' c k R₀ : ℕ} (hT : 100 ≤ T) (hc : 100 * c' + 100000 ≤ c) (hOneLeC15 : 1 ≤ c')
    (hβ : T ^ c ≤ β) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hTLeG4 : T ≤ G) (hRatioLe16 : (G / e) ^ 20 ≤ Λ) (hPowLeLambda3 : (β * T) ^ c ≤ Λ)
    (hMatchNonneg : 0 ≤ betaScale2) (hMatchLe : betaScale2 ≤ β * T ^ 2) (hk : (k : ℝ) ≤ T ^ 61) (hR₀ : (R₀ : ℝ) ≤ 3 * β * T ^ 6) :
    ((k + 2) * ((betaScale2 * G + R₀) + (betaScale2 * G + (β * T) ^ c') + T ^ 2 + 100)) ^ 10 ≤ Λ ∧
    ((k + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80 ≤ Λ ∧
    1 / 10 + (k + 1) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 ∧
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPowGe : 1 ≤ T ^ c := one_le_pow₀ hOneLeT5
  have hBetaGeOne2 : 1 ≤ β := hTPowGe.trans hβ
  have hTLe20 : T ≤ β * T := le_mul_of_one_le_left (by linarith) hBetaGeOne2
  have hx1 : 1 ≤ β * T := by linarith
  have hBetaTPowLe : (β * T) ^ 190 ≤ Λ := (pow_le_pow_right₀ hx1 (by omega)).trans hPowLeLambda3
  have hTPowLeLambda : T ^ 190 ≤ Λ := (pow_le_pow_left₀ (by linarith) hTLe20 190).trans hBetaTPowLe
  have hLambdaLower3 : 0 ≤ Λ := le_trans (by positivity) hTPowLeLambda
  have he1 : e ≤ 1 := he.trans (inv_le_one_of_one_le₀ hTPowGe)
  have hGNonneg : 0 ≤ G := by linarith
  have hGLeDiv : G ≤ G / e := le_div_self hGNonneg he0 he1
  have hKBound12 := k_add_two_le_pow hT hk
  have hKAddTwoLe : (k : ℝ) + 2 ≤ (β * T) ^ 62 := hKBound12.trans (pow_le_pow_left₀ (by linarith) hTLe20 62)
  have hCardNe2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hBetaLeSq : β ≤ β ^ 2 := by nlinarith
  have hBetaLePow : β ≤ β ^ 6 := by simpa using pow_le_pow_right₀ hBetaGeOne2 (show 1 ≤ 6 by norm_num)
  have hBetaSqLe : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ hBetaGeOne2 (by norm_num)
  have hTSqLe6 : (0 : ℝ) ≤ T ^ 2 := by positivity
  have hTPowSixNonneg : (0 : ℝ) ≤ T ^ 6 := by positivity
  have hActivityLeBetaTSq : betaScale2 ≤ (β * T) ^ 2 := by
    rw [mul_pow]; exact hMatchLe.trans (mul_le_mul_of_nonneg_right hBetaLeSq hTSqLe6)
  have hRadiusLeBetaTSix : (R₀ : ℝ) ≤ 3 * (β * T) ^ 6 := by
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right hBetaLePow hTPowSixNonneg]
  have hQx : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this, mul_pow]; exact mul_le_mul_of_nonneg_right hBetaSqLe hTPowSixNonneg
  have hEightLe6 : (8 : ℝ) ≤ β * T := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS := activity_sum_le_pow (c' := c') hT hTLe20 hTLeG4 hActivityLeBetaTSq hRadiusLeBetaTSix
    have hProductNonneg : 0 ≤ ((k : ℝ) + 2) * ((betaScale2 * G + R₀) + (betaScale2 * G + (β * T) ^ c') + T ^ 2 + 100) := by positivity
    have hA : ((k : ℝ) + 2) * ((betaScale2 * G + R₀) + (betaScale2 * G + (β * T) ^ c') + T ^ 2 + 100) ≤
        G * (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * ((betaScale2 * G + R₀) + (betaScale2 * G + (β * T) ^ c') + T ^ 2 + 100)
          ≤ (β * T) ^ 62 * (8 * G * (β * T) ^ (c' + 6)) := by gcongr
        _ = G * (8 * (β * T) ^ (c' + 68)) := by ring
        _ ≤ G * ((β * T) * (β * T) ^ (c' + 68)) := by gcongr
        _ = G * (β * T) ^ (c' + 69) := by ring
    have hTenthPowerLe := pow_le_pow_left₀ hProductNonneg hA 10
    have hsq : ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 = G ^ 20 * (β * T) ^ (20 * (c' + 69)) := by ring
        _ ≤ (G / e) ^ 20 * (β * T) ^ c :=
          mul_le_mul (pow_le_pow_left₀ hGNonneg hGLeDiv 20) (pow_le_pow_right₀ hx1 (by omega)) (by positivity)
            (by positivity)
        _ ≤ Λ * Λ := mul_le_mul hRatioLe16 hPowLeLambda3 (by positivity) hLambdaLower3
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero hLambdaLower3 ((pow_le_pow_left₀ (by positivity) hTenthPowerLe 2).trans hsq)
  · have hS := sum_le_eight_pow (c' := c') hT hTLe20 hQx hRadiusLeBetaTSix
    have hB0 : 0 ≤ ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) := by positivity
    have hB : ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
        (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)
          ≤ (β * T) ^ 62 * (8 * (β * T) ^ (c' + 6)) := by gcongr
        _ = 8 * (β * T) ^ (c' + 68) := by ring
        _ ≤ (β * T) * (β * T) ^ (c' + 68) := by gcongr
        _ = (β * T) ^ (c' + 69) := by ring
    calc (((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80
        ≤ ((β * T) ^ (c' + 69)) ^ 80 := pow_le_pow_left₀ hB0 hB 80
      _ = (β * T) ^ (80 * (c' + 69)) := by ring
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ Λ := hPowLeLambda3
  · have h := weighted_error_le_fiftieth hT hk hTPowLeLambda
    have hε0 : 0 ≤ (T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ := by positivity
    nlinarith
  · have h := weighted_error_le_fiftieth hT hk hTPowLeLambda
    linarith


theorem sqrt_inv_pow_double {T : ℝ} (hT : 0 < T) (n : ℕ) : Real.sqrt ((T ^ (2 * n))⁻¹) = (T ^ n)⁻¹ := by
  rw [pow_mul', ← inv_pow, Real.sqrt_sq (by positivity)]

theorem inv_pow_anti {T : ℝ} (hT : 1 ≤ T) {m n : ℕ} (hmn : m ≤ n) : (T ^ n)⁻¹ ≤ (T ^ m)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ hT hmn)

theorem error_le_inv_pow {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 600)⁻¹) :
    entropyScale x (3 * T ^ 2) ≤ (T ^ 122)⁻¹ := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have hx1 : x < 1 := hx.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num)))
  have hsq : Real.sqrt x ≤ (T ^ 300)⁻¹ := by
    rw [← sqrt_inv_pow_double hTPos4 300]
    exact Real.sqrt_le_sqrt hx
  have hH := SizeArithmetic2.binEntropy_le_sqrt hx0 hx1
  have h1 : x * (3 * T ^ 2) ≤ 3 * (T ^ 598)⁻¹ := by
    calc x * (3 * T ^ 2) ≤ (T ^ 600)⁻¹ * (3 * T ^ 2) := by gcongr
      _ = 3 * (T ^ 598)⁻¹ := by field_simp
  have hInvSixHundredLe : (T ^ 600)⁻¹ ≤ (T ^ 300)⁻¹ := inv_pow_anti hOneLeT5 (by norm_num)
  have hInvFiveNinetyEightLe : (T ^ 598)⁻¹ ≤ (T ^ 300)⁻¹ := inv_pow_anti hOneLeT5 (by norm_num)
  have hSixMulInvPowLe : 6 * (T ^ 300)⁻¹ ≤ (T ^ 244)⁻¹ := by
    have hSixLeTPow : (6 : ℝ) ≤ T ^ 56 := by
      have : (100 : ℝ) ≤ T ^ 56 := le_trans hT (by simpa using pow_le_pow_right₀ hOneLeT5 (by norm_num : 1 ≤ 56))
      linarith
    have : T ^ 300 = T ^ 244 * T ^ 56 := by ring
    rw [this, mul_inv, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (by positivity)]
    · calc 6 * (T ^ 244)⁻¹ ≤ T ^ 56 * (T ^ 244)⁻¹ := by gcongr
        _ = (T ^ 244)⁻¹ * T ^ 56 := by ring
  have hS : Real.binEntropy x + x * (3 * T ^ 2) ≤ (T ^ 244)⁻¹ := by linarith
  unfold entropyScale
  rw [← sqrt_inv_pow_double hTPos4 122]
  exact Real.sqrt_le_sqrt hS

theorem mul_inv_pow_le_inv_pow {T c : ℝ} (hT : 0 < T) {m n : ℕ} (hc : c ≤ T ^ n) :
    c * (T ^ (m + n))⁻¹ ≤ (T ^ m)⁻¹ := by
  have h1 : c * (T ^ n)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
  rw [pow_add, mul_inv]
  calc c * ((T ^ m)⁻¹ * (T ^ n)⁻¹) = (T ^ m)⁻¹ * (c * (T ^ n)⁻¹) := by ring
    _ ≤ (T ^ m)⁻¹ * 1 := by gcongr
    _ = (T ^ m)⁻¹ := mul_one _

theorem mul_pow_le_pow_add {T c : ℝ} (hT : 0 ≤ T) {m n : ℕ} (hc : c ≤ T ^ n) : c * T ^ m ≤ T ^ (n + m) := by
  rw [pow_add]; exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem le_pow_of_le_hundred_pow {T c : ℝ} (hT : 100 ≤ T) {n m : ℕ} (hc : c ≤ 100 ^ n) (hnm : n ≤ m) : c ≤ T ^ m :=
  (hc.trans (pow_le_pow_left₀ (by norm_num) hT n)).trans (pow_le_pow_right₀ (by linarith) hnm)

theorem aux_bound_and_card_small {T β gatherBound : ℝ} {card k : ℕ} (hT : 100 ≤ T) (hβ : T ^ 1000 ≤ β) (hk : (k : ℝ) ≤ T ^ 61)
    (hcard : (card : ℝ) ≤ T) (hErrNonneg3 : 0 ≤ gatherBound) (hTauLeErr : gatherBound ≤ (T ^ 900)⁻¹) :
    shearErrorBudget (β * T ^ 2) T gatherBound (β * (T ^ 190)⁻¹) card k ≤ β ^ 2 * T ^ 30 ∧ 8 * card * gatherBound ≤ 1 / 2 := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have hBetaGeOne2 : 1 ≤ β := le_trans (one_le_pow₀ hOneLeT5) hβ
  have hBetaPos : 0 < β := by linarith
  have hx0 : 0 ≤ 8 * (card : ℝ) * gatherBound := by positivity
  have hEightLe6 : 8 * (card : ℝ) * gatherBound ≤ 8 * (T ^ 899)⁻¹ := by
    calc 8 * (card : ℝ) * gatherBound ≤ 8 * T * (T ^ 900)⁻¹ := by gcongr
      _ = 8 * (T ^ 899)⁻¹ := by
        rw [show T ^ 900 = T * T ^ 899 by ring, mul_inv];      field_simp
  have hEightMulInvPowLe : 8 * (T ^ 899)⁻¹ ≤ (T ^ 600)⁻¹ :=
    mul_inv_pow_le_inv_pow (m := 600) (n := 299) hTPos4 (le_pow_of_le_hundred_pow (n := 1) hT (by norm_num) (by norm_num))
  have hx : 8 * (card : ℝ) * gatherBound ≤ (T ^ 600)⁻¹ := hEightLe6.trans hEightMulInvPowLe
  refine ⟨?_, ?_⟩
  · have hF := error_le_inv_pow hT hx0 hx
    have hCardNe2 : (0 : ℝ) ≤ k := by positivity
    have hKSqLeTPow : (k : ℝ) ^ 2 ≤ T ^ 122 := by
      calc (k : ℝ) ^ 2 ≤ (T ^ 61) ^ 2 := by gcongr
        _ = T ^ 122 := by ring
    have hKSqMulErrorLeOne : (k : ℝ) ^ 2 * entropyScale (8 * (card : ℝ) * gatherBound) (3 * T ^ 2) ≤ 1 := by
      calc (k : ℝ) ^ 2 * entropyScale (8 * (card : ℝ) * gatherBound) (3 * T ^ 2) ≤ T ^ 122 * (T ^ 122)⁻¹ := by
            gcongr; exact Real.sqrt_nonneg _
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hb2 : 0 ≤ β ^ 2 := by positivity
    have t1 : 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * entropyScale (8 * (card : ℝ) * gatherBound) (3 * T ^ 2)) ≤
        β ^ 2 * T ^ 29 := by
      have hc : (2 * 10 ^ 4 : ℝ) * T ^ 8 ≤ T ^ 29 :=
        mul_pow_le_pow_add (m := 8) (n := 21) hTPos4.le (le_pow_of_le_hundred_pow (n := 3) hT (by norm_num) (by norm_num))
      calc 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * entropyScale (8 * (card : ℝ) * gatherBound) (3 * T ^ 2))
          ≤ 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * 2 := by gcongr; linarith
        _ = β ^ 2 * ((2 * 10 ^ 4) * T ^ 8) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have hScaledKSqInvBound : 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T ≤ β ^ 2 * T ^ 29 := by
      have hc : 100 * T ^ 125 ≤ T ^ 190 := mul_pow_le_pow_add (m := 125) (n := 65) hTPos4.le (le_pow_of_le_hundred_pow (n := 1) hT (by norm_num) (by norm_num))
      have hc' : 100 * T ^ 125 * (T ^ 190)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
      have hOneLeTPow10 : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ hOneLeT5
      calc 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T
          = β ^ 2 * (100 * (k : ℝ) ^ 2 * T ^ 3 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * (100 * T ^ 122 * T ^ 3 * (T ^ 190)⁻¹) := by gcongr
        _ = β ^ 2 * (100 * T ^ 125 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr; linarith
    have hKSqBetaCubeBound : 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ β ^ 2 * T ^ 29 := by
      have hc : 300 * T ^ 96 ≤ T ^ 98 := mul_pow_le_pow_add (m := 96) (n := 2) hTPos4.le (le_pow_of_le_hundred_pow (n := 2) hT (by norm_num) (by norm_num))
      have hTPowLeBeta : T ^ 98 ≤ β := le_trans (pow_le_pow_right₀ hOneLeT5 (by norm_num)) hβ
      have hThreeHundredTPowLe : 300 * T ^ 125 ≤ β * T ^ 29 := by
        calc 300 * T ^ 125 = (300 * T ^ 96) * T ^ 29 := by ring
          _ ≤ β * T ^ 29 := by gcongr; linarith
      calc 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ 300 * T ^ 122 * β * T ^ 3 := by gcongr
        _ = β * (300 * T ^ 125) := by ring
        _ ≤ β * (β * T ^ 29) := by gcongr
        _ = β ^ 2 * T ^ 29 := by ring
    have hBetaTSqProductBound : 10 * (β * T ^ 2) ^ 2 * T ≤ β ^ 2 * T ^ 29 := by
      have hc : (10 : ℝ) * T ^ 5 ≤ T ^ 29 := mul_pow_le_pow_add (m := 5) (n := 24) hTPos4.le (le_pow_of_le_hundred_pow (n := 1) hT (by norm_num) (by norm_num))
      calc 10 * (β * T ^ 2) ^ 2 * T = β ^ 2 * (10 * T ^ 5) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have hOneLeBetaSqTPow : (1 : ℝ) ≤ β ^ 2 * T ^ 29 := by
      have : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ hBetaGeOne2
      have hOneLeTPow10 : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ hOneLeT5
      nlinarith
    have hFiveMulBetaSqTPowLe : 5 * (β ^ 2 * T ^ 29) ≤ β ^ 2 * T ^ 30 := by
      have hc : (5 : ℝ) * T ^ 29 ≤ T ^ 30 := mul_pow_le_pow_add (m := 29) (n := 1) hTPos4.le (by simp; linarith)
      calc 5 * (β ^ 2 * T ^ 29) = β ^ 2 * (5 * T ^ 29) := by ring
        _ ≤ β ^ 2 * T ^ 30 := by gcongr
    have key : shearErrorBudget (β * T ^ 2) T gatherBound (β * (T ^ 190)⁻¹) card k =
        10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * entropyScale (8 * (card : ℝ) * gatherBound) (3 * T ^ 2)) +
        100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T + 300 * (k : ℝ) ^ 2 * β * T ^ 3 +
        10 * (β * T ^ 2) ^ 2 * T + 1 := by
      unfold shearErrorBudget shearErrorBound; ring
    rw [key]; linarith
  · have h1 : (T ^ 600)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      exact le_pow_of_le_hundred_pow (n := 1) hT (by norm_num) (by norm_num)
    linarith

theorem tau_error_le_inv_pow {T e τ AlgNumbers denom4 k q : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 100000 ≤ c) (he0 : 0 < e)
    (he : e ≤ (T ^ c)⁻¹) (hτ : τ ≤ (e / T) ^ 4) (hCardNe2 : 0 ≤ k) (hk : k ≤ T ^ 61) (hQNonneg2 : 0 ≤ q) (hq : q ≤ T)
    (hQb : 0 < AlgNumbers) (hMulPowLe2 : AlgNumbers * T ^ c ≤ denom4) : τ / 4 + (k + 2 + q) * AlgNumbers / denom4 ≤ (T ^ 900)⁻¹ := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have hTPowGe : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by omega))
  have hInvTPowLeOne : (T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT5)
  have he1 : e ≤ 1 := he.trans hInvTPowLeOne
  have hDivTLeSelf : e / T ≤ e := div_le_self he0.le hOneLeT5
  have hDivTNonneg : 0 ≤ e / T := by positivity
  have hTauLeE : τ ≤ e := by
    calc τ ≤ (e / T) ^ 4 := hτ
      _ ≤ (e / T) ^ 1 := pow_le_pow_of_le_one hDivTNonneg (hDivTLeSelf.trans he1) (by norm_num)
      _ = e / T := pow_one _
      _ ≤ e := hDivTLeSelf
  have hP : 0 < T ^ c := by positivity
  have hAuxPos : 0 < denom4 := lt_of_lt_of_le (by positivity) hMulPowLe2
  have h2 : (k + 2 + q) * AlgNumbers / denom4 ≤ (k + 2 + q) * (T ^ c)⁻¹ := by
    rw [div_le_iff₀ hAuxPos]
    calc (k + 2 + q) * AlgNumbers = (k + 2 + q) * (T ^ c)⁻¹ * (AlgNumbers * T ^ c) := by field_simp
      _ ≤ (k + 2 + q) * (T ^ c)⁻¹ * denom4 := by gcongr
  have hKAddTwoAddQLe : k + 2 + q ≤ 3 * T ^ 61 := by
    have : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ hOneLeT5 (by norm_num : 1 ≤ 61)
    linarith
  have h4 : 4 * T ^ 61 ≤ T ^ 100 := by
    have := mul_pow_le_pow_add (m := 61) (n := 39) hTPos4.le (le_pow_of_le_hundred_pow (c := 4) (n := 1) hT (by norm_num) (by norm_num))
    simpa using this
  have hInvTPowSplit : (T ^ 1000)⁻¹ = (T ^ 900)⁻¹ * (T ^ 100)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have hfin : 4 * T ^ 61 * (T ^ 1000)⁻¹ ≤ (T ^ 900)⁻¹ := by
    rw [hInvTPowSplit]
    calc 4 * T ^ 61 * ((T ^ 900)⁻¹ * (T ^ 100)⁻¹) = (T ^ 900)⁻¹ * (4 * T ^ 61 * (T ^ 100)⁻¹) := by ring
      _ ≤ (T ^ 900)⁻¹ * 1 := by
        gcongr
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h4
      _ = (T ^ 900)⁻¹ := mul_one _
  have hOneLeTPow : 1 ≤ T ^ 61 := one_le_pow₀ hOneLeT5
  have hI : 0 ≤ (T ^ 1000)⁻¹ := by positivity
  calc τ / 4 + (k + 2 + q) * AlgNumbers / denom4 ≤ (T ^ 1000)⁻¹ + 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
        have a1 : τ / 4 ≤ (T ^ 1000)⁻¹ := by linarith [hTauLeE.trans (he.trans hTPowGe)]
        have a2 : (k + 2 + q) * (T ^ c)⁻¹ ≤ 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
          gcongr
        linarith
    _ ≤ 4 * T ^ 61 * (T ^ 1000)⁻¹ := by nlinarith
    _ ≤ (T ^ 900)⁻¹ := hfin

end ScaleArithmetic
end ZeroEstimates
