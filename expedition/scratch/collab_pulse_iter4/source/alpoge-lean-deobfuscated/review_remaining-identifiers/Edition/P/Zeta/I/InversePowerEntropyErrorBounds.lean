/- Reading edition
Bounds binary entropy by four times the square root of its argument and combines several
small error terms into inverse powers of T.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import P.ZeroEstimates.L.LocalSupportAndPartitionWeights

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.EntropyErrorBounds

open ZeroEstimates


theorem exists_pow_between_self_and_mul {q₀ : ℕ} (hq₀ : 2 ≤ q₀) {A : ℝ} (hA : 1 ≤ A) :
    ∃ k : ℕ, A ≤ (q₀ : ℝ) ^ k ∧ (q₀ : ℝ) ^ k ≤ q₀ * A := by
  classical
  have hOneLtQ : (1 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hex : ∃ k : ℕ, A ≤ (q₀ : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt A hOneLtQ
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]
    nlinarith
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : ¬ A ≤ (q₀ : ℝ) ^ j := Nat.find_min hex (by omega)
    rw [hj, pow_succ]
    have hQNonneg : (0 : ℝ) ≤ q₀ := by positivity
    nlinarith [not_le.mp hlt]

theorem binEntropy_le_four_mul_sqrt {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    Real.binEntropy p ≤ 4 * Real.sqrt p := by
  rcases h0.eq_or_lt with hp | hp
  · subst hp; simp
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt h0
  have hs1 : Real.sqrt p ≤ 1 := by
    have := Real.sqrt_le_sqrt (show p ≤ 1 by linarith)
    rwa [Real.sqrt_one] at this
  have hSqrtLe14 : p ≤ Real.sqrt p := by nlinarith
  have key : Real.binEntropy p = p * Real.log p⁻¹ + (1 - p) * Real.log (1 - p)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    simp only [Real.log_inv]
    ring
  rw [key]
  have hA : p * Real.log p⁻¹ ≤ 2 * Real.sqrt p := by
    have hl : Real.log p⁻¹ = 2 * Real.log (Real.sqrt p)⁻¹ := by
      rw [Real.log_inv, Real.log_inv, Real.log_sqrt h0]; ring
    have hle := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    rw [hl]
    have h1 : p * (2 * Real.log (Real.sqrt p)⁻¹) ≤ p * (2 * ((Real.sqrt p)⁻¹ - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    have h3 : p * (Real.sqrt p)⁻¹ = Real.sqrt p := by
      field_simp
      nlinarith [hsq]
    nlinarith
  have hB : (1 - p) * Real.log (1 - p)⁻¹ ≤ p := by
    have hOneSubPPos : 0 < 1 - p := by linarith
    have hle := Real.log_le_sub_one_of_pos (inv_pos.2 hOneSubPPos)
    have h4 : (1 - p) * Real.log (1 - p)⁻¹ ≤ (1 - p) * ((1 - p)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hle hOneSubPPos.le
    have h3 : (1 - p) * ((1 - p)⁻¹ - 1) = p := by field_simp; ring
    linarith
  linarith


theorem rescaled_entropy_error_le_inv_pow {T T' e' p : ℝ} {c₁ cF : ℕ} (hT : 100 ≤ T) (hT' : T' = T ^ (2 * c₁ + 10))
    (hOneLeE4 : e' = (T' ^ (cF + 3))⁻¹) (hp0 : 0 ≤ p) (hp : p ≤ (T ^ (4 * (4 * c₁ + 16)))⁻¹) :
    2 * T ^ (c₁ + 2) * (1 / T' + 1000 * e' * T' + 50 * e' * Real.sqrt T' +
        2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) + 2 * T / (2 * T ^ (c₁ + 2)) +
      50 * e' * (1 + T ^ (c₁ + 2)) * Real.sqrt (2 * T) ≤ (T ^ c₁)⁻¹ := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have hOneLeA3 : 1 ≤ T ^ c₁ := one_le_pow₀ hOneLeT5
  set D := T ^ c₁ * T with hD
  have hD0 : 0 < D := by positivity
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hOneLeA3 hOneLeT5
  have hΛ : T ^ (c₁ + 2) = D * T := by rw [hD, pow_add]; ring
  have hTPrimeEq : T' = D ^ 2 * T ^ 8 := by rw [hT', hD]; ring
  have hTPowEqFourthPower : T ^ (4 * (4 * c₁ + 16)) = (D ^ 4 * T ^ 12) ^ 4 := by rw [hD]; ring
  have ha : (T ^ c₁)⁻¹ = T / D := by rw [hD]; field_simp
  have hOneLeTPowEight : 1 ≤ T ^ 8 := one_le_pow₀ hOneLeT5
  have hOneLeTPrime : 1 ≤ T' := by rw [hTPrimeEq]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) hOneLeTPowEight
  have hTPrimePos : 0 < T' := by linarith
  have hEPrimeLeInvCube : e' ≤ (T' ^ 3)⁻¹ := by
    rw [hOneLeE4]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeTPrime (by omega))
  have he'0 : 0 ≤ e' := by rw [hOneLeE4]; positivity
  have hs : Real.sqrt T' ≤ T' := by
    rw [Real.sqrt_le_iff]; exact ⟨hTPrimePos.le, by nlinarith⟩
  have hr : Real.sqrt (2 * T) ≤ 2 * T := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  set X := D ^ 4 * T ^ 12 with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) (one_le_pow₀ hOneLeT5)
  have hXPos : 0 < X := by linarith
  have hpX : p ≤ (X ^ 4)⁻¹ := by rw [← hTPowEqFourthPower]; exact hp
  have hPLeHalf : p ≤ 1 / 2 := by
    refine hpX.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (le_trans hT (le_trans (le_self_pow₀ hOneLeT5
      (by omega : (12 : ℕ) ≠ 0)) (le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD1))
      (le_self_pow₀ hX1 (by omega : (4 : ℕ) ≠ 0))))))
  have hEntropyBound7 := binEntropy_le_four_mul_sqrt hp0 hPLeHalf
  have hSqrtLe14 : Real.sqrt p ≤ (X ^ 2)⁻¹ := by
    calc Real.sqrt p ≤ Real.sqrt ((X ^ 4)⁻¹) := Real.sqrt_le_sqrt hpX
      _ = (X ^ 2)⁻¹ := by
        rw [Real.sqrt_inv, show X ^ 4 = (X ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hh : Real.sqrt (Real.binEntropy p) ≤ 2 * X⁻¹ := by
    have h4 : Real.binEntropy p ≤ 4 * (X ^ 2)⁻¹ := hEntropyBound7.trans (by linarith)
    calc Real.sqrt (Real.binEntropy p) ≤ Real.sqrt (4 * (X ^ 2)⁻¹) := Real.sqrt_le_sqrt h4
      _ = 2 * X⁻¹ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_inv, Real.sqrt_sq hXPos.le,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hSqrtEntropyNonneg : 0 ≤ Real.sqrt (Real.binEntropy p) := Real.sqrt_nonneg _
  have hs0 : 0 ≤ Real.sqrt T' := Real.sqrt_nonneg _
  have hr0 : 0 ≤ Real.sqrt (2 * T) := Real.sqrt_nonneg _
  have hTwoLeTPowSeven : 2 ≤ T ^ 7 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ hOneLeT5 (by omega)))
  have hSixteenLeTCube : 16 ≤ T ^ 3 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ hOneLeT5 (by omega)))
  have hTenThousandLeTSq : 10000 ≤ T ^ 2 := by nlinarith
  have hTwoThousandLeTPowFifteen : 2000 ≤ T ^ 15 := le_trans (by linarith) (le_trans hTenThousandLeTSq (pow_le_pow_right₀ hOneLeT5 (by norm_num)))
  have hTwoHundredLeTPowTwentyTwo : 200 ≤ T ^ 22 := le_trans (by linarith) (le_trans hTenThousandLeTSq (pow_le_pow_right₀ hOneLeT5 (by norm_num)))
  have hDLeCube : D ≤ D ^ 3 := le_self_pow₀ hD1 (by norm_num)
  have hDLeFifth : D ≤ D ^ 5 := le_self_pow₀ hD1 (by norm_num)
  have hOneLeDT : 1 ≤ D * T := one_le_mul_of_one_le_of_one_le hD1 hOneLeT5
  have hScaledInvTPrimeLeInvD : 2 * (D * T) * (1 / T') ≤ 1 / D := by
    have e1 : 2 * (D * T) * (1 / T') = 2 / (D * T ^ 7) := by rw [hTPrimeEq]; field_simp; try ring
    rw [e1, div_le_div_iff₀ (by positivity) hD0]
    have := mul_le_mul_of_nonneg_left hTwoLeTPowSeven hD0.le
    linarith
  have hScaledEPrimeTPrimeLeInvD : 2 * (D * T) * (1000 * e' * T') ≤ 1 / D := by
    have m1 : 2 * (D * T) * (1000 * e' * T') ≤ 2 * (D * T) * (1000 * (T' ^ 3)⁻¹ * T') := by gcongr
    have e1 : 2 * (D * T) * (1000 * (T' ^ 3)⁻¹ * T') = 2000 / (D ^ 3 * T ^ 15) := by
      rw [hTPrimeEq]; field_simp; try ring
    have h2 : 2000 / (D ^ 3 * T ^ 15) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul hDLeCube hTwoThousandLeTPowFifteen (by norm_num) (by positivity)
      linarith
    linarith
  have hScaledSqrtErrorLeInvD : 2 * (D * T) * (50 * e' * Real.sqrt T') ≤ 1 / D := by
    have m1 : 2 * (D * T) * (50 * e' * Real.sqrt T') ≤ 2 * (D * T) * (50 * (T' ^ 3)⁻¹ * T') := by gcongr
    have e1 : 2 * (D * T) * (50 * (T' ^ 3)⁻¹ * T') = 100 / (D ^ 3 * T ^ 15) := by
      rw [hTPrimeEq]; field_simp; try ring
    have h2 : 100 / (D ^ 3 * T ^ 15) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul hDLeCube hTwoThousandLeTPowFifteen (by norm_num) (by positivity)
      linarith
    linarith
  have hScaledEntropyLeInvD : 2 * (D * T) * (2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) ≤ 1 / D := by
    have m1 : 2 * (D * T) * (2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) ≤
        2 * (D * T) * (2 * (2 * T') * (2 * X⁻¹)) := by gcongr
    have e1 : 2 * (D * T) * (2 * (2 * T') * (2 * X⁻¹)) = 16 / (D * T ^ 3) := by
      rw [hTPrimeEq, hX]; field_simp; try ring
    have h2 : 16 / (D * T ^ 3) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul_of_nonneg_left hSixteenLeTCube hD0.le
      linarith
    linarith
  have hRatioEqInvD : 2 * T / (2 * (D * T)) = 1 / D := by field_simp
  have hSqrtTwoTErrorLeInvD : 50 * e' * (1 + D * T) * Real.sqrt (2 * T) ≤ 1 / D := by
    have h1 : 1 + D * T ≤ 2 * (D * T) := by linarith
    have m1 : 50 * e' * (1 + D * T) * Real.sqrt (2 * T) ≤ 50 * (T' ^ 3)⁻¹ * (2 * (D * T)) * (2 * T) := by
      gcongr
    have e1 : 50 * (T' ^ 3)⁻¹ * (2 * (D * T)) * (2 * T) = 200 / (D ^ 5 * T ^ 22) := by
      rw [hTPrimeEq]; field_simp; try ring
    have h2 : 200 / (D ^ 5 * T ^ 22) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul hDLeFifth hTwoHundredLeTPowTwentyTwo (by norm_num) (by positivity)
      linarith
    linarith
  rw [hΛ, ha]
  have hsum : 6 / D ≤ T / D := div_le_div_of_nonneg_right (by linarith) hD0.le
  have expand : 2 * (D * T) * (1 / T' + 1000 * e' * T' + 50 * e' * Real.sqrt T' +
      2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) =
      2 * (D * T) * (1 / T') + 2 * (D * T) * (1000 * e' * T') + 2 * (D * T) * (50 * e' * Real.sqrt T') +
      2 * (D * T) * (2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) := by ring
  have hSumInvDEqSixDivD : 1 / D + 1 / D + 1 / D + 1 / D + 1 / D + 1 / D = 6 / D := by ring
  rw [expand]
  linarith [hScaledInvTPrimeLeInvD, hScaledEPrimeTPrimeLeInvD, hScaledSqrtErrorLeInvD, hScaledEntropyLeInvD, hRatioEqInvD, hSqrtTwoTErrorLeInvD]

theorem conditional_entropy_error_le_inv_pow2 {T e x : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (he0 : 0 ≤ e)
    (he : e ≤ (T ^ (4 * (c₁ + 5)))⁻¹) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ (4 * (c₁ + 5)))⁻¹) :
    (T ^ (c₁ + 1))⁻¹ + Real.sqrt T * (20 * e + 20 * entropyScale x T) ≤ (T ^ c₁)⁻¹ := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  set a := T ^ c₁ with ha
  have hOneLeA3 : 1 ≤ a := one_le_pow₀ hOneLeT5
  have ha0 : 0 < a := by linarith
  set Y := a * T ^ 5 with hY
  have hOneLeTPowFive : 1 ≤ T ^ 5 := one_le_pow₀ hOneLeT5
  have hOneLeY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hOneLeA3 hOneLeTPowFive
  have hYPos : 0 < Y := by linarith
  have hTLeY : T ≤ Y := le_trans (le_self_pow₀ hOneLeT5 (by norm_num)) (le_mul_of_one_le_left (by positivity) hOneLeA3)
  have hTK : T ^ (4 * (c₁ + 5)) = Y ^ 4 := by rw [hY, ha]; ring
  rw [hTK] at he hx
  have hTwoLeYFourth : 2 ≤ Y ^ 4 := le_trans (by norm_num) (le_trans hT (le_trans hTLeY (le_self_pow₀ hOneLeY (by norm_num))))
  have hx12 : x ≤ 1 / 2 := hx.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hTwoLeYFourth)
  have hEntropyBound7 := binEntropy_le_four_mul_sqrt hx0 hx12
  have hsx : Real.sqrt x ≤ (Y ^ 2)⁻¹ := by
    calc Real.sqrt x ≤ Real.sqrt ((Y ^ 4)⁻¹) := Real.sqrt_le_sqrt hx
      _ = (Y ^ 2)⁻¹ := by
        rw [Real.sqrt_inv, show Y ^ 4 = (Y ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hXMulTLeInvYSq : x * T ≤ (Y ^ 2)⁻¹ := by
    have h1 : x * T ≤ (Y ^ 4)⁻¹ * Y := mul_le_mul hx hTLeY hTPos4.le (by positivity)
    have h2 : (Y ^ 4)⁻¹ * Y ≤ (Y ^ 2)⁻¹ := by
      rw [show (Y ^ 4)⁻¹ * Y = ((Y ^ 2)⁻¹) * (Y / Y ^ 2) by field_simp; try ring]
      have : Y / Y ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have h0 : 0 ≤ (Y ^ 2)⁻¹ := by positivity
      nlinarith
    linarith
  have hf : entropyScale x T ≤ 3 * Y⁻¹ := by
    unfold entropyScale
    have h5 : Real.binEntropy x + x * T ≤ (3 * Y⁻¹) ^ 2 := by
      have : (3 * Y⁻¹) ^ 2 = 9 * (Y ^ 2)⁻¹ := by field_simp; try ring
      have hInvYSqNonneg : 0 ≤ (Y ^ 2)⁻¹ := by positivity
      rw [this]; linarith
    calc Real.sqrt (Real.binEntropy x + x * T) ≤ Real.sqrt ((3 * Y⁻¹) ^ 2) := Real.sqrt_le_sqrt h5
      _ = 3 * Y⁻¹ := Real.sqrt_sq (by positivity)
  have hELeInvY : e ≤ Y⁻¹ := he.trans (inv_anti₀ hYPos (le_self_pow₀ hOneLeY (by norm_num)))
  have hSqrtTLeT : Real.sqrt T ≤ T := by rw [Real.sqrt_le_iff]; exact ⟨hTPos4.le, by nlinarith⟩
  have hErrorSumUpper : 20 * e + 20 * entropyScale x T ≤ 80 * Y⁻¹ := by linarith
  have hErrorSumNonneg : 0 ≤ 20 * e + 20 * entropyScale x T := by
    have : 0 ≤ entropyScale x T := Real.sqrt_nonneg _
    linarith
  have m1 : Real.sqrt T * (20 * e + 20 * entropyScale x T) ≤ T * (80 * Y⁻¹) :=
    mul_le_mul hSqrtTLeT hErrorSumUpper hErrorSumNonneg hTPos4.le
  have e1 : T * (80 * Y⁻¹) = 80 / (a * T ^ 4) := by rw [hY]; field_simp; try ring
  have e2 : (T ^ (c₁ + 1))⁻¹ = 1 / (a * T) := by rw [ha, pow_succ]; field_simp
  have hInvTPowEqOneDivA : (T ^ c₁)⁻¹ = 1 / a := by rw [ha, one_div]
  rw [e2, hInvTPowEqOneDivA]
  have hHundredTLeTFourth : 100 * T ≤ T ^ 4 := by
    have : T ≤ T ^ 3 := le_self_pow₀ hOneLeT5 (by norm_num)
    nlinarith
  have hDivFourthBound : 80 / (a * T ^ 4) ≤ 1 / (a * T) * (4 / 5) := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hInvATBound : 1 / (a * T) ≤ 1 / a * (1 / 100) := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hOneDivANonneg : 0 ≤ 1 / a := by positivity
  nlinarith

end ZetaTheory.SelectedCoordinatePairs.EntropyErrorBounds
