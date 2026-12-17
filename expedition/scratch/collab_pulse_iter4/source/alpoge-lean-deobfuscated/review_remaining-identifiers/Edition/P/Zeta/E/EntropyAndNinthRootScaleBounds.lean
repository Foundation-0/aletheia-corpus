/- Reading edition
Bounds an entropy error by 6/T², identifies the second approximation scale as an inverse
ninth root, and controls entropy of ternary labels.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.ZeroEstimates.B.BinaryEntropySquareRootEstimates
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer

open ZeroEstimates AuxiliaryTheory.PrimeCoordinates

theorem entropy_error_le_six_div_sq (sc : InfiniteDepthScaling) :
    entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T ≤ 6 / sc.T ^ 2 := by
  have hTPos4 : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos7 : 0 < sc.T := by linarith
  have he := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / sc.T := sc.power_bound
  have hScFact := sc.tauPos
  have hτ : sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tauBound2
  have hERatioLe : sc.e / sc.T ≤ 1 / sc.T ^ 2 := by
    rw [div_le_iff₀ hTPos7]
    calc sc.e ≤ 1 / sc.T := he1
      _ = 1 / sc.T ^ 2 * sc.T := by field_simp
  have hTauLe : sc.τ ≤ 1 / sc.T ^ 8 := by
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := hτ
      _ ≤ (1 / sc.T ^ 2) ^ 4 := by gcongr
      _ = 1 / sc.T ^ 8 := by ring
  have hInvPowLe : (sc.T ^ 10)⁻¹ ≤ 1 / sc.T ^ 8 := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [pow_pos hTPos7 8, pow_le_pow_left₀ (by norm_num) hTPos4 2]
  set x := 2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ with hx
  have hx0 : 0 ≤ x := by positivity
  have hXLe : x ≤ 4 / sc.T ^ 8 := by rw [hx]; linarith [show 4 / sc.T ^ 8 = 2 * (1 / sc.T ^ 8) + 2 * (1 / sc.T ^ 8) by ring]
  have hFourDivLe : 4 / sc.T ^ 8 ≤ 1 / sc.T ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hTPos7 2, pow_le_pow_left₀ (by norm_num) hTPos4 6, show sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 by ring]
  have hx2 : x ≤ 1 / sc.T ^ 2 := hXLe.trans hFourDivLe
  have h12 : x ≤ 1 / 2 := hx2.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hu : x ≤ 2 * (2 / sc.T ^ 2) ^ 4 := by
    refine hXLe.trans ?_
    rw [show 2 * (2 / sc.T ^ 2) ^ 4 = 32 / sc.T ^ 8 by ring]
    gcongr; norm_num
  have hXTLeSqrt : x * sc.T ≤ √x := by
    have hs : √x ≤ 1 / sc.T := by
      rw [Real.sqrt_le_left (by positivity)]
      calc x ≤ 1 / sc.T ^ 2 := hx2
        _ = (1 / sc.T) ^ 2 := by ring
    have hsx : √x * √x = x := Real.mul_self_sqrt hx0
    have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
    calc x * sc.T = √x * (√x * sc.T) := by rw [← mul_assoc, hsx]
      _ ≤ √x * 1 := by
          gcongr
          calc √x * sc.T ≤ 1 / sc.T * sc.T := by gcongr
            _ = 1 := by field_simp
      _ = √x := mul_one _
  have := entropy_error_le hx0 (by positivity) h12 hu hXTLeSqrt
  linarith [show 3 * (2 / sc.T ^ 2) = 6 / sc.T ^ 2 by ring]

theorem exists_ninth_root_scale_two (sc : InfiniteDepthScaling) (hT : PrimePowerApproximation.isAdmissible2 sc) :
    ∃ y : ℝ, 0 < y ∧ 51 ≤ y ∧ y ^ 9 = sc.T ∧ sc.T ^ (1 / 1000 : ℝ) ≤ y ∧ PrimePowerApproximation.lowDigitSum sc 2 = y⁻¹ := by
  have hTPos4 : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos7 : 0 < sc.T := by linarith
  refine ⟨sc.T ^ (1 / 9 : ℝ), by positivity, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have hPowLt : (sc.T ^ (1 / 9 : ℝ)) ^ 9 < (51 : ℝ) ^ 9 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos7.le] at hPowLt
    norm_num at hPowLt
    have h1 := hT.1
    have h2 : (2334165173090451 : ℝ) < 10 ^ 5000 :=
      lt_of_lt_of_le (by norm_num : (2334165173090451 : ℝ) < 10 ^ 16) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact lt_irrefl _ ((hPowLt.trans h2).trans_le h1)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos7.le, show (1 / 9 : ℝ) * ((9 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · unfold PrimePowerApproximation.lowDigitSum
    rw [show -((1 / 3 : ℝ) ^ 2) = -(1 / 9) by norm_num, Real.rpow_neg hTPos7.le]

theorem accumulated_error_le_low_digit_sum_mul_sqrt (sc : InfiniteDepthScaling) (hT : PrimePowerApproximation.isAdmissible2 sc) {n m : ℕ} (hnm : n ≤ m) (hm1 : 1 ≤ m)
    (hm : (m : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    (n : ℝ) * (50 * sc.e + 20 * entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) ≤ PrimePowerApproximation.lowDigitSum sc 2 * √(m : ℝ) := by
  obtain ⟨y, hy0, hFiftyOneLe, hNinthPower, hYBound21, hLowDigitSumAux⟩ := exists_ninth_root_scale_two sc hT
  have hTPos4 : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos7 : 0 < sc.T := by linarith
  have hTGe120 : (120 : ℝ) ≤ sc.T := by nlinarith [hFiftyOneLe, hNinthPower, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 51) hFiftyOneLe 9]
  have he1 : sc.e ≤ 1 / sc.T := sc.power_bound
  have hf := entropy_error_le_six_div_sq sc
  have hδ : 50 * sc.e + 20 * entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T ≤ 51 / sc.T := by
    have h2 : 120 / sc.T ^ 2 ≤ 1 / sc.T := by
      rw [div_le_div_iff₀ (by positivity) hTPos7]; nlinarith
    have : 20 * (6 / sc.T ^ 2) = 120 / sc.T ^ 2 := by ring
    have h3 : 50 * (1 / sc.T) + 1 / sc.T = 51 / sc.T := by ring
    nlinarith
  have hBoundNonneg : 0 ≤ 50 * sc.e + 20 * entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := by
    have := sc.tPowInvPos
    have : 0 ≤ entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
    positivity
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hMLeY : (m : ℝ) ≤ y := hm.trans hYBound21
  have hsq : 1 ≤ √(m : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hm1
  have key : (m : ℝ) * (51 / sc.T) ≤ y⁻¹ := by
    rw [← hNinthPower]
    have hy1 : (1 : ℝ) ≤ y := by linarith
    calc (m : ℝ) * (51 / y ^ 9) ≤ y * (y / y ^ 9) := by gcongr
      _ = 1 / y ^ 7 := by field_simp
      _ ≤ 1 / y := by
          apply one_div_le_one_div_of_le hy0
          calc y = y ^ 1 := (pow_one y).symm
            _ ≤ y ^ 7 := pow_le_pow_right₀ hy1 (by norm_num)
      _ = y⁻¹ := one_div y
  rw [hLowDigitSumAux]
  calc (n : ℝ) * (50 * sc.e + 20 * entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)
      ≤ (m : ℝ) * (51 / sc.T) := by gcongr
    _ ≤ y⁻¹ := key
    _ = y⁻¹ * 1 := (mul_one _).symm
    _ ≤ y⁻¹ * √(m : ℝ) := by gcongr

theorem ternary_label_entropy_le {Pl : Type} [Fintype Pl] [DecidableEq Pl] {β : SampleDomain → Pl → Fin 3} (hβ : Loc β) (sc : InfiniteDepthScaling)
    (hT : PrimePowerApproximation.isAdmissible2 sc) (hPl : (Fintype.card Pl : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) : H β ≤ sc.G := by
  obtain ⟨y, hy0, hFiftyOneLe, hNinthPower, hYBound21, -⟩ := exists_ninth_root_scale_two sc hT
  refine (entropy_le_log_card hβ).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hLogThreeLe : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hyT : 2 * y ≤ sc.T := by
    rw [← hNinthPower]
    calc 2 * y ≤ y * y := by nlinarith
      _ = y ^ 2 := by ring
      _ ≤ y ^ 9 := pow_le_pow_right₀ hy1 (by norm_num)
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card Pl := by positivity
  calc (Fintype.card Pl : ℝ) * Real.log 3 ≤ y * 2 := by
        gcongr
        · exact hPl.trans hYBound21
    _ ≤ sc.T := by linarith
    _ ≤ sc.G := sc.threshold_le_half

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer
