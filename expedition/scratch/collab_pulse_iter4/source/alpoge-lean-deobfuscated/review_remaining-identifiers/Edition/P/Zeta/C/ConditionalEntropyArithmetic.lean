/- Reading edition
Bounds the conditional entropy error term by 4v⁹ for small arguments, and deduces that the
doubled error sum is at most (4T)⁻¹ or any given inverse power of T.
-/

module

public import P.ZeroEstimates.B.BinaryEntropySquareRootEstimates
public import P.ZeroEstimates.L.LocalSupportAndPartitionWeights

@[expose] public section

noncomputable section

namespace ZetaTheory.ProductCompatibleRescaling.ConditionalEntropyErrorBounds

open ZeroEstimates

theorem condEntropy_bound_le_pow {v p T : ℝ} (hNz2 : 0 < v) (hWitness : v ≤ 1 / 10) (hTMulVSqEqOne : T * v ^ 2 = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ 101 / 50 * v ^ 20) : entropyScale p (4 * T) ≤ 4 * v ^ 9 := by
  have hVPowTwentyPos : 0 < v ^ 20 := pow_pos hNz2 20
  have hv1 : v ≤ 1 := by linarith
  have hVPowTwentyLeEighteen : v ^ 20 ≤ v ^ 18 := pow_le_pow_of_le_one hNz2.le hv1 (by norm_num)
  have hVPowEighteenLeHundredth : v ^ 18 ≤ 1 / 100 := by
    have h2 : v ^ 18 ≤ v ^ 2 := pow_le_pow_of_le_one hNz2.le hv1 (by norm_num)
    nlinarith
  set p₀ : ℝ := 101 / 50 * v ^ 20 with hp₀
  have hPZeroPos : 0 < p₀ := by positivity
  have hPZeroLeHalf : p₀ ≤ 2⁻¹ := by rw [hp₀]; norm_num; nlinarith
  have hmono : Real.binEntropy p ≤ Real.binEntropy p₀ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans hPZeroLeHalf⟩ ⟨hPZeroPos.le, hPZeroLeHalf⟩ hp
  have hb2 : (1 - p₀) * Real.log (1 - p₀)⁻¹ ≤ p₀ := ZeroEstimates.one_sub_mul_log_inv_le (by linarith)
  have hBinEntropyEstimate : Real.binEntropy p₀ = p₀ * Real.log p₀⁻¹ + (1 - p₀) * Real.log (1 - p₀)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def, Real.log_inv]
    ring
  have hLogInvVLeInvV : Real.log v⁻¹ ≤ v⁻¹ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hNz2); linarith
  have hLogInvPZeroBound : Real.log p₀⁻¹ ≤ 20 * v⁻¹ := by
    have h1 : p₀⁻¹ ≤ (v ^ 20)⁻¹ := inv_anti₀ hVPowTwentyPos (by rw [hp₀]; linarith)
    calc Real.log p₀⁻¹ ≤ Real.log (v ^ 20)⁻¹ := Real.log_le_log (inv_pos.2 hPZeroPos) h1
      _ = 20 * Real.log v⁻¹ := by rw [← inv_pow, Real.log_pow]; norm_num
      _ ≤ 20 * v⁻¹ := by linarith
  have hVPowTwentyMulInv : v ^ 20 * v⁻¹ = v ^ 19 := by
    rw [show v ^ 20 = v ^ 19 * v by ring, mul_assoc, mul_inv_cancel₀ hNz2.ne', mul_one]
  have hVPowNineteenBound : v ^ 19 ≤ v ^ 18 / 10 := by
    rw [show v ^ 19 = v ^ 18 * v by ring]; have := pow_pos hNz2 18; nlinarith
  have hPZeroLogInvBound : p₀ * Real.log p₀⁻¹ ≤ 101 / 50 * 20 * (v ^ 18 / 10) := by
    calc p₀ * Real.log p₀⁻¹ ≤ p₀ * (20 * v⁻¹) := mul_le_mul_of_nonneg_left hLogInvPZeroBound hPZeroPos.le
      _ = 101 / 50 * 20 * (v ^ 20 * v⁻¹) := by rw [hp₀]; ring
      _ ≤ 101 / 50 * 20 * (v ^ 18 / 10) := by rw [hVPowTwentyMulInv]; linarith
  have hTPos : 0 < T := by
    by_contra h
    push_neg at h
    nlinarith [pow_pos hNz2 2]
  have hVPowTwentyMulT : v ^ 20 * T = v ^ 18 := by
    rw [show v ^ 20 = v ^ 18 * v ^ 2 by ring, mul_assoc, mul_comm (v ^ 2) T, hTMulVSqEqOne, mul_one]
  have hpT : p * (4 * T) ≤ 101 / 50 * 4 * v ^ 18 := by
    calc p * (4 * T) ≤ p₀ * (4 * T) := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = 101 / 50 * 4 * (v ^ 20 * T) := by rw [hp₀]; ring
      _ = 101 / 50 * 4 * v ^ 18 := by rw [hVPowTwentyMulT]
  have hsum : Real.binEntropy p + p * (4 * T) ≤ (4 * v ^ 9) ^ 2 := by
    rw [show (4 * v ^ 9) ^ 2 = 16 * v ^ 18 by ring]
    have hPZeroPowBound : p₀ ≤ 101 / 50 * v ^ 18 := by rw [hp₀]; linarith
    linarith
  unfold entropyScale
  calc √(Real.binEntropy p + p * (4 * T)) ≤ √((4 * v ^ 9) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 * v ^ 9 := Real.sqrt_sq (by positivity)

theorem error_sum_le_inv_four_T {T τ₀ τ e' o H : ℝ} (hT : 100 ≤ T) (hTauZeroNonneg : 0 ≤ τ₀) (hSmallTermBound : τ₀ ≤ (T ^ 10)⁻¹) (hTauLower : 0 ≤ τ)
    (hτ : τ ≤ (T ^ 12)⁻¹) (he'0 : 0 ≤ e') (hOneLeE4 : e' ≤ ((4 * T) ^ 5)⁻¹) (ho : o ≤ (T ^ 5)⁻¹) (hHNonneg : 0 ≤ H)
    (hH : 2 * H ≤ T) :
    2 * ((50 * e' + (20 * e' + 20 * entropyScale (2 * τ₀ + 2 * τ) (4 * T))) +
      √(2 * o + 2 * (50 * e' + (20 * e' + 20 * entropyScale (2 * τ₀ + 2 * τ) (4 * T))) * √H)) ≤ (4 * T)⁻¹ := by
  set v : ℝ := (√T)⁻¹ with hVEq3
  have hSqrtTLower : 10 ≤ √T := by
    rw [show (10 : ℝ) = √(10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hNz2 : 0 < v := inv_pos.2 (by linarith)
  have hWitness : v ≤ 1 / 10 := by rw [hVEq3, one_div]; exact inv_anti₀ (by norm_num) hSqrtTLower
  have hVSqEqInvT : v ^ 2 = T⁻¹ := by rw [hVEq3, inv_pow, Real.sq_sqrt (by linarith)]
  have hTMulVSqEqOne : T * v ^ 2 = 1 := by rw [hVSqEqInvT]; exact mul_inv_cancel₀ (by linarith)
  have hTi : ∀ k : ℕ, (T ^ k)⁻¹ = v ^ (2 * k) := fun k => by rw [pow_mul, hVSqEqInvT, inv_pow]
  have hSmallBound5 : τ₀ ≤ v ^ 20 := hSmallTermBound.trans_eq (hTi 10)
  have hTauLeVPowTwentyFour : τ ≤ v ^ 24 := hτ.trans_eq (hTi 12)
  have hOBound : o ≤ v ^ 10 := ho.trans_eq (hTi 5)
  have hEPrimeBound : e' ≤ v ^ 10 / 1000 := by
    have h5 : ((4 * T) ^ 5)⁻¹ = (T ^ 5)⁻¹ / 1024 := by rw [mul_pow, mul_inv]; ring
    have hVTenLe : 0 ≤ v ^ 10 := by positivity
    rw [h5, hTi 5] at hOneLeE4
    linarith
  have h4 : v ^ 4 ≤ 1 / 10000 := by
    have := pow_le_pow_left₀ hNz2.le hWitness 4; norm_num at this ⊢; linarith
  have hp : 2 * τ₀ + 2 * τ ≤ 101 / 50 * v ^ 20 := by
    have hVPowTwentyFourSplit : v ^ 24 = v ^ 20 * v ^ 4 := by ring
    have : v ^ 24 ≤ v ^ 20 / 10000 := by rw [hVPowTwentyFourSplit]; have := pow_pos hNz2 20; nlinarith
    linarith
  have hf := condEntropy_bound_le_pow hNz2 hWitness hTMulVSqEqOne (by positivity) hp
  have hErrorNonneg19 : 0 ≤ entropyScale (2 * τ₀ + 2 * τ) (4 * T) := Real.sqrt_nonneg _
  set E := 50 * e' + (20 * e' + 20 * entropyScale (2 * τ₀ + 2 * τ) (4 * T)) with hE
  have hVPowTenLeNine : v ^ 10 ≤ v ^ 9 := pow_le_pow_of_le_one hNz2.le (by linarith) (by norm_num)
  have hEBound14 : E ≤ 81 * v ^ 9 := by rw [hE]; linarith
  have hSqrtHBound : √H ≤ 3 / 4 * v⁻¹ := by
    have h1 : H ≤ (3 / 4 * v⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, hVSqEqInvT, inv_inv]; norm_num; linarith
    calc √H ≤ √((3 / 4 * v⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 / 4 * v⁻¹ := Real.sqrt_sq (by positivity)
  have hVPowNineMulInv : v ^ 9 * v⁻¹ = v ^ 8 := by
    rw [show v ^ 9 = v ^ 8 * v by ring, mul_assoc, mul_inv_cancel₀ hNz2.ne', mul_one]
  have hEMulSqrtHBound : E * √H ≤ 243 / 4 * v ^ 8 := by
    calc E * √H ≤ 81 * v ^ 9 * (3 / 4 * v⁻¹) := mul_le_mul hEBound14 hSqrtHBound (Real.sqrt_nonneg _) (by positivity)
      _ = 243 / 4 * (v ^ 9 * v⁻¹) := by ring
      _ = 243 / 4 * v ^ 8 := by rw [hVPowNineMulInv]
  have hVSqLe : v ^ 2 ≤ 1 / 100 := by nlinarith
  have hOLeVEight : o ≤ v ^ 8 / 100 := by
    have : v ^ 10 = v ^ 8 * v ^ 2 := by ring
    have := pow_pos hNz2 8
    nlinarith
  have hX : 2 * o + 2 * E * √H ≤ (221 / 20 * v ^ 4) ^ 2 := by
    rw [show (221 / 20 * v ^ 4) ^ 2 = 48841 / 400 * v ^ 8 by ring]
    nlinarith
  have hSqrtErrorBound : √(2 * o + 2 * E * √H) ≤ 221 / 20 * v ^ 4 :=
    (Real.sqrt_le_sqrt hX).trans_eq (Real.sqrt_sq (by positivity))
  have hInvFourTEqVSqDivFour : (4 * T)⁻¹ = v ^ 2 / 4 := by rw [mul_inv, ← hVSqEqInvT]; ring
  rw [hInvFourTEqVSqDivFour]
  have h42 : v ^ 4 ≤ v ^ 2 / 100 := by
    have : v ^ 4 = v ^ 2 * v ^ 2 := by ring
    have := pow_pos hNz2 2
    nlinarith
  have hVPowNineLeVSqDivMillion : v ^ 9 ≤ v ^ 2 / 10 ^ 6 := by
    have h7 : v ^ 7 ≤ (1 / 10) ^ 7 := pow_le_pow_left₀ hNz2.le hWitness 7
    have hVPowNineSplit : v ^ 9 = v ^ 2 * v ^ 7 := by ring
    have := pow_pos hNz2 2
    rw [hVPowNineSplit]; norm_num at h7 ⊢; nlinarith
  linarith

theorem error_sum_le_inv_pow {T τ₀ τ e' o H : ℝ} (c₁ : ℕ) (hT : 100 ≤ T) (hTauZeroNonneg : 0 ≤ τ₀)
    (hSmallTermBound : τ₀ ≤ (T ^ (8 * c₁ + 10))⁻¹) (hTauLower : 0 ≤ τ) (hτ : τ ≤ (T ^ (8 * c₁ + 10))⁻¹) (he'0 : 0 ≤ e')
    (hOneLeE4 : e' ≤ ((4 * T) ^ (2 * c₁ + 2 + 1))⁻¹) (ho : o ≤ (T ^ (2 * c₁ + 2))⁻¹) (hHNonneg : 0 ≤ H)
    (hH : 2 * H ≤ T) :
    2 * ((50 * e' + (20 * e' + 20 * entropyScale (2 * τ₀ + 2 * τ) (4 * T))) +
      √(2 * o + 2 * (50 * e' + (20 * e' + 20 * entropyScale (2 * τ₀ + 2 * τ) (4 * T))) * √H)) ≤ (T ^ c₁)⁻¹ := by
  set v : ℝ := (√T)⁻¹ with hVEq3
  have hSqrtTLower : 10 ≤ √T := by
    rw [show (10 : ℝ) = √(10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hNz2 : 0 < v := inv_pos.2 (by linarith)
  have hWitness : v ≤ 1 / 10 := by rw [hVEq3, one_div]; exact inv_anti₀ (by norm_num) hSqrtTLower
  have hv1 : v ≤ 1 := by linarith
  have hVSqEqInvT : v ^ 2 = T⁻¹ := by rw [hVEq3, inv_pow, Real.sq_sqrt (by linarith)]
  have hTi : ∀ k : ℕ, (T ^ k)⁻¹ = v ^ (2 * k) := fun k => by rw [pow_mul, hVSqEqInvT, inv_pow]
  set A : ℝ := v ^ (2 * c₁) with hA
  have hAPos : 0 < A := by positivity
  have hA1 : A ≤ 1 := pow_le_one₀ hNz2.le hv1
  have hj : (T ^ (8 * c₁ + 10))⁻¹ = A ^ 8 * v ^ 20 := by rw [hTi, hA]; ring
  have hOBound : o ≤ A ^ 2 * v ^ 4 := ho.trans_eq (by rw [hTi, hA]; ring)
  have hEPrimeBound : e' ≤ A ^ 2 * v ^ 6 := by
    have h1 : ((4 * T) ^ (2 * c₁ + 2 + 1))⁻¹ ≤ (T ^ (2 * c₁ + 2 + 1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) _)
    exact hOneLeE4.trans (h1.trans_eq (by rw [hTi, hA]; ring))
  set p := 2 * τ₀ + 2 * τ with hPEq7
  have hp0 : 0 ≤ p := by positivity
  have hp : p ≤ 4 * (A ^ 8 * v ^ 20) := by rw [hPEq7]; linarith [hSmallTermBound.trans_eq hj, hτ.trans_eq hj]
  have hVPowEightBound : v ^ 8 ≤ 1 / 10 ^ 8 := by
    have := pow_le_pow_left₀ hNz2.le hWitness 8; norm_num at this ⊢; linarith
  have hVTenLe : v ^ 10 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ hNz2.le hWitness 10; norm_num at this ⊢; linarith
  have hAPowFourLeOne : A ^ 4 ≤ 1 := pow_le_one₀ hAPos.le hA1
  have hAPowEightLeFour : A ^ 8 ≤ A ^ 4 := pow_le_pow_of_le_one hAPos.le hA1 (by norm_num)
  have hX2 : A ^ 8 * v ^ 20 ≤ A ^ 4 * v ^ 10 / 10 ^ 10 := by
    calc A ^ 8 * v ^ 20 = (A ^ 4 * v ^ 10) * (A ^ 4 * v ^ 10) := by ring
      _ ≤ (A ^ 4 * v ^ 10) * (1 * (1 / 10 ^ 10)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hAPowFourLeOne hVTenLe (by positivity) (by norm_num)) (by positivity)
      _ = A ^ 4 * v ^ 10 / 10 ^ 10 := by ring
  have hX1 : A ^ 8 * v ^ 18 ≤ A ^ 4 * v ^ 10 / 10 ^ 8 := by
    calc A ^ 8 * v ^ 18 = (A ^ 4 * v ^ 10) * (A ^ 4 * v ^ 8) := by ring
      _ ≤ (A ^ 4 * v ^ 10) * (1 * (1 / 10 ^ 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hAPowFourLeOne hVPowEightBound (by positivity) (by norm_num)) (by positivity)
      _ = A ^ 4 * v ^ 10 / 10 ^ 8 := by ring
  have hAv : 0 ≤ A ^ 4 * v ^ 10 := by positivity
  have hp1 : p < 1 := by
    have : A ^ 4 * v ^ 10 ≤ 1 / 10 ^ 10 := by
      calc A ^ 4 * v ^ 10 ≤ 1 * (1 / 10 ^ 10) := mul_le_mul hAPowFourLeOne hVTenLe (by positivity) (by norm_num)
        _ = _ := one_mul _
    norm_num at this hX2 ⊢
    linarith
  have hSqrtPBound : √p ≤ 2 * (A ^ 4 * v ^ 10) := by
    calc √p ≤ √((2 * (A ^ 4 * v ^ 10)) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [show (2 * (A ^ 4 * v ^ 10)) ^ 2 = 4 * (A ^ 8 * v ^ 20) by ring]; exact hp)
      _ = 2 * (A ^ 4 * v ^ 10) := Real.sqrt_sq (by positivity)
  have hBinEntropyEstimate : Real.binEntropy p ≤ 2 * √p + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have h1 := ZeroEstimates.mul_log_inv_le_two_sqrt hp0
    have h2 := ZeroEstimates.one_sub_mul_log_inv_le hp1
    rw [Real.log_inv] at h1 h2
    linarith
  have hVPowTwentyMulT : v ^ 20 * T = v ^ 18 := by
    have hT' : T = (v ^ 2)⁻¹ := by rw [hVSqEqInvT, inv_inv]
    rw [hT', show v ^ 20 = v ^ 18 * v ^ 2 by ring, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hpT : p * (4 * T) ≤ 16 * (A ^ 8 * v ^ 18) := by
    calc p * (4 * T) ≤ 4 * (A ^ 8 * v ^ 20) * (4 * T) := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = 16 * (A ^ 8 * (v ^ 20 * T)) := by ring
      _ = 16 * (A ^ 8 * v ^ 18) := by rw [hVPowTwentyMulT]
  have hEntropyErrorBound : entropyScale p (4 * T) ≤ 3 * (A ^ 2 * v ^ 5) := by
    unfold entropyScale
    have hs : Real.binEntropy p + p * (4 * T) ≤ (3 * (A ^ 2 * v ^ 5)) ^ 2 := by
      rw [show (3 * (A ^ 2 * v ^ 5)) ^ 2 = 9 * (A ^ 4 * v ^ 10) by ring]
      linarith
    calc √(Real.binEntropy p + p * (4 * T)) ≤ √((3 * (A ^ 2 * v ^ 5)) ^ 2) := Real.sqrt_le_sqrt hs
      _ = 3 * (A ^ 2 * v ^ 5) := Real.sqrt_sq (by positivity)
  have hErrorNonneg19 : 0 ≤ entropyScale p (4 * T) := Real.sqrt_nonneg _
  set E := 50 * e' + (20 * e' + 20 * entropyScale p (4 * T)) with hE
  have hASqVPowSixBound : A ^ 2 * v ^ 6 ≤ A ^ 2 * v ^ 5 / 10 := by
    calc A ^ 2 * v ^ 6 = (A ^ 2 * v ^ 5) * v := by ring
      _ ≤ (A ^ 2 * v ^ 5) * (1 / 10) := mul_le_mul_of_nonneg_left hWitness (by positivity)
      _ = _ := by ring
  have hEBound14 : E ≤ 67 * (A ^ 2 * v ^ 5) := by rw [hE]; linarith
  have hSqrtHBound : √H ≤ v⁻¹ := by
    have h1 : H ≤ (v⁻¹) ^ 2 := by rw [inv_pow, hVSqEqInvT, inv_inv]; linarith
    calc √H ≤ √((v⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = v⁻¹ := Real.sqrt_sq (by positivity)
  have hEMulSqrtHBound : E * √H ≤ 67 * (A ^ 2 * v ^ 4) := by
    calc E * √H ≤ 67 * (A ^ 2 * v ^ 5) * v⁻¹ := mul_le_mul hEBound14 hSqrtHBound (Real.sqrt_nonneg _) (by positivity)
      _ = 67 * (A ^ 2 * (v ^ 5 * v⁻¹)) := by ring
      _ = 67 * (A ^ 2 * v ^ 4) := by
          rw [show v ^ 5 = v ^ 4 * v by ring, mul_assoc, mul_inv_cancel₀ hNz2.ne', mul_one]
  have hX : 2 * o + 2 * E * √H ≤ (12 * (A * v ^ 2)) ^ 2 := by
    rw [show (12 * (A * v ^ 2)) ^ 2 = 144 * (A ^ 2 * v ^ 4) by ring]
    have : 0 ≤ A ^ 2 * v ^ 4 := by positivity
    linarith
  have hSqrtErrorBound : √(2 * o + 2 * E * √H) ≤ 12 * (A * v ^ 2) :=
    (Real.sqrt_le_sqrt hX).trans_eq (Real.sqrt_sq (by positivity))
  have hInvTPowEqA : (T ^ c₁)⁻¹ = A := by rw [hTi, hA]
  rw [hInvTPowEqA]
  have hA2 : A ^ 2 ≤ A := pow_le_of_le_one hAPos.le hA1 (by norm_num)
  have hVPowFiveBound : v ^ 5 ≤ 1 / 10 ^ 5 := by
    have := pow_le_pow_left₀ hNz2.le hWitness 5; norm_num at this ⊢; linarith
  have hVSqLe : v ^ 2 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ hNz2.le hWitness 2; norm_num at this ⊢; linarith
  have hb1 : A ^ 2 * v ^ 5 ≤ A * (1 / 10 ^ 5) := mul_le_mul hA2 hVPowFiveBound (by positivity) hAPos.le
  have hb2 : A * v ^ 2 ≤ A * (1 / 100) := mul_le_mul_of_nonneg_left hVSqLe hAPos.le
  norm_num at hb1 hb2
  linarith

end ZetaTheory.ProductCompatibleRescaling.ConditionalEntropyErrorBounds
