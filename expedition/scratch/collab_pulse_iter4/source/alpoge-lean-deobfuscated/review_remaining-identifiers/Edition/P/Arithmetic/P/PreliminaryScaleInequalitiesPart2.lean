/- Reading edition
Establishes scale bounds from preliminary validity using estimates for variance
increments, parameter growth, successive budgets and the logarithm of the initial size.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationFrameworkPart2

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates
open ArithmeticCore.Scales (logT tOfScale etaOfScale invLogPow)

private theorem variance_sub_le_sub {η η' : ℝ} (h0 : 0 ≤ η) (hle : η ≤ η') (h1 : η' ≤ 1) :
    windowLogWidth η' - windowLogWidth η ≤ η' - η := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 4 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 4 := by linarith
  unfold windowLogWidth
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) h0) (by linarith : (0 : ℝ) ≤ 4 - η'),
    mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1)]

private theorem dyadic_scale_le_self {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : windowLogWidth η ≤ η := by
  have h := variance_sub_le_sub le_rfl h0 h1
  simpa [windowLogWidth] using h

section Bounds
variable [K : logT] {n a : ℕ} {s : Sc}

private theorem million_mul_order_cube_le_scale [hn : Scales.Control (n : ℝ)] (h : ScaleAssumptions n a s) :
    10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤ tOfScale s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold logT.T
  gcongr

private theorem million_mul_order_le_scale [Scales.Control (n : ℝ)] (h : ScaleAssumptions n a s) : 10 ^ 6 * ((n :
    ℝ) + 1) ≤ tOfScale s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith [million_mul_order_cube_le_scale h]

private theorem scale_le_J [Scales.Control (n : ℝ)] (h : ScaleAssumptions n a s) : tOfScale s ≤ s.J := by
  have ht : 1 ≤ tOfScale s := by linarith [million_mul_order_le_scale h, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hExponentNeZero : K.al ≠ 0 := by have := h.exponent; omega
  have hl : tOfScale s ≤ s.lam := (le_self_pow₀ ht hExponentNeZero).trans h.ok.2.1
  have hbe : K.be ≠ 0 := by have := K.be_lower_bound; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)

private theorem coe_comparison_factor (h : 0 ≤ tOfScale s) : (widthDenominator n a s : ℝ) =
    8 * n * tOfScale s ^ (2 * a) :=
  Real.coe_toNNReal _ (by positivity)

omit K in
private theorem twice_budget_mul_pow_le_next (hIndexJ : 6 ≤ s.J) (k : ℕ) : 2 * (s.budget n 10 k :
    ℝ) * s.J ^ 45 ≤ s.budget n 10 (k + 1) := by
  simp only [Sc.budget]
  push_cast
  have hJ1 : 1 ≤ s.J := by linarith
  have hB : s.J ^ 60 ≤ (s.baseSizeBound n 10 : ℝ) := by
    refine (pow_le_pow_right₀ hJ1 (show 60 ≤ (n + 4) * 10 + 20 by omega)).trans ?_
    simp only [Sc.baseSizeBound]
    exact Nat.le_ceil _
  have hX : 1 ≤ (s.baseSizeBound n 10 : ℝ) ^ k := one_le_pow₀ ((one_le_pow₀ hJ1).trans hB)
  have hY : 0 ≤ s.J ^ 45 := by positivity
  have hSixLeJPow : 6 ≤ s.J ^ 15 := hIndexJ.trans (le_self_pow₀ hJ1 (by norm_num))
  have h1 : 6 * ((s.baseSizeBound n 10 : ℝ) ^ k * s.J ^ 45) ≤ (s.baseSizeBound n 10 : ℝ) ^ k * s.baseSizeBound n 10 := by
    have : s.J ^ 60 = s.J ^ 45 * s.J ^ 15 := by rw [← pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (s.baseSizeBound n 10 : ℝ) ^ k),
      mul_le_mul_of_nonneg_left hSixLeJPow (mul_nonneg (by linarith : (0 : ℝ) ≤ (s.baseSizeBound n 10 : ℝ) ^ k) hY)]
  have h2 : s.J ^ 45 ≤ (s.baseSizeBound n 10 : ℝ) ^ k * s.J ^ 45 := by nlinarith
  calc 2 * ((s.baseSizeBound n 10 : ℝ) ^ k + 2) * s.J ^ 45 = 2 * ((s.baseSizeBound n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
    _ ≤ (s.baseSizeBound n 10 : ℝ) ^ k * s.baseSizeBound n 10 := by linarith
    _ ≤ (s.baseSizeBound n 10 : ℝ) ^ (k + 1) + 2 := by rw [pow_succ]; linarith

omit K in
private theorem size_zero_le_pow (hIndexJ : 3 ≤ s.J) :
    (size n s 0 : ℝ) ≤ s.J ^ ((10 * n + 61) * (3 * n + 51) + 1) := by
  have hJ1 : 1 ≤ s.J := by linarith
  simp only [size, Sc.budget, Nat.sub_zero]
  push_cast
  have hb : (s.baseSizeBound n 10 : ℝ) ≤ s.J ^ (10 * n + 61) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20))
    have h2 : (1 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20) := one_le_pow₀ hJ1
    have h3 : s.J ^ (10 * n + 61) = s.J ^ ((n + 4) * 10 + 20) * s.J := by
      rw [← pow_succ]; ring_nf
    simp only [Sc.baseSizeBound] at *
    nlinarith
  have hCastNonneg : (0 : ℝ) ≤ s.baseSizeBound n 10 := Nat.cast_nonneg _
  have hp : (s.baseSizeBound n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := pow_le_pow_left₀ hCastNonneg hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left hIndexJ (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

end Bounds

theorem scale_bounds : ScaleBounds := by
  intro K n a s hn _ h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have hEncodingBound := million_mul_order_le_scale h
  have hOneLeEncoding : 1 ≤ tOfScale s := by linarith
  have hEncodingPos : 0 < tOfScale s := by linarith
  have hIndexJ := scale_le_J h
  have hScaleEstimate := coe_comparison_factor (n := n) (a := a) (s := s) hEncodingPos.le
  have hpa : 1 ≤ tOfScale s ^ (2 * a) := one_le_pow₀ hOneLeEncoding
  have hEncodingLeSq : tOfScale s ≤ tOfScale s ^ 2 := le_self_pow₀ hOneLeEncoding (by norm_num)
  have hEtaNonneg : 0 ≤ etaOfScale s := by unfold ArithmeticCore.Scales.etaOfScale; positivity
  have hinv : (tOfScale s)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hEncodingPos (by norm_num)]; linarith
  have hEtaLeQuarter : etaOfScale s ≤ 1 / 4 := by
    unfold ArithmeticCore.Scales.etaOfScale
    calc (tOfScale s)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hEncodingPos.le) hinv 2
      _ = 1 / 4 := by norm_num
  have hWidthGapEq : n * (enlargedWidth n a s - etaOfScale s) = invLogPow s a ^ 2 / 4 := by
    rw [enlargedWidth, hScaleEstimate]; unfold ArithmeticCore.Scales.invLogPow; simp only [inv_pow]; field_simp; ring
  have hga : 0 ≤ enlargedWidth n a s - etaOfScale s := by
    rw [enlargedWidth, hScaleEstimate]; simp only [add_sub_cancel_left]; positivity
  have hInvLogPowSqLe : invLogPow s a ^ 2 ≤ 1 := by
    unfold ArithmeticCore.Scales.invLogPow
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have hWidthGapLeQuarter : enlargedWidth n a s - etaOfScale s ≤ 1 / 4 := by
    have : n * (enlargedWidth n a s - etaOfScale s) ≤ 1 / 4 := by rw [hWidthGapEq]; linarith
    nlinarith
  have hNEtaLeHalf : (n : ℝ) * etaOfScale s ≤ 1 / 2 := by
    unfold ArithmeticCore.Scales.etaOfScale
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP : (4 * a + 4) * (n + 1) + 1 = 2 * ((2 * a + 2) * (n + 1)) + 1 := by ring
  have hEncodingProdEq : tOfScale s * firstErrorBound n a s = ((tOfScale s)⁻¹ ^ ((2 *
      a + 2) * (n + 1))) ^ 2 := by
    rw [firstErrorBound]; unfold ArithmeticCore.Scales.invLogPow; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => twice_budget_mul_pow_le_next (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, hScaleEstimate]; nlinarith
  · rw [hScaleEstimate, errorScaleFactor, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616 * (n : ℝ) ≤ tOfScale s ^ 2 by linarith)
      (show (0 : ℝ) ≤ tOfScale s ^ (2 * a) by positivity)]
  · have hl : tOfScale s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
      (pow_le_pow_right₀ hOneLeEncoding h.exponent).trans h.ok.2.1
    have he : tOfScale s ^ 6 = firstErrorBound n a s ^ 3 * tOfScale s ^ ((12 *
        a + 12) * (n + 1) + 9) := by
      rw [firstErrorBound]; unfold ArithmeticCore.Scales.invLogPow; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [firstErrorBound]; unfold ArithmeticCore.Scales.invLogPow; positivity)
  · rw [hEncodingProdEq, Real.sqrt_sq (by positivity), errorScaleFactor, ← pow_mul, ← mul_pow,
      mul_inv_cancel₀ hEncodingPos.ne', one_pow]
  · rw [← hWidthGapEq]
    exact mul_le_mul_of_nonneg_left (variance_sub_le_sub hEtaNonneg (by linarith) (by linarith)) (by linarith)
  · have h1 := dyadic_scale_le_self (η := enlargedWidth n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := size_zero_le_pow (n := n) (s := s) (by linarith)
    have hpos : (0 : ℝ) < size n s 0 := by
      have := Sc.two_le_budget s n 10 (3 * n + 51 - 0); simp only [size]; positivity
    have hLogPowLe := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM : (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * Real.log s.J ≤
        (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * tOfScale s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM hLogPowLe
    have hEncodingLower : 400 * (n : ℝ) * ((10 * n + 61) * (3 * n + 51) + 1) ≤ tOfScale s := by
      have := million_mul_order_cube_le_scale h
      nlinarith [mul_nonneg (mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg) n.cast_nonneg,
        mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg]
    calc 400 * (n : ℝ) * Real.log (size n s 0 : ℝ)
        ≤ 400 * n * (((10 * n + 61) * (3 * n + 51) + 1) * tOfScale s) := by
          gcongr; linarith
      _ = 400 * n * ((10 * n + 61) * (3 * n + 51) + 1) * tOfScale s := by ring
      _ ≤ tOfScale s * tOfScale s := by gcongr
      _ = tOfScale s ^ 2 := by ring

end ArithmeticCore.E.PreliminaryApproximation
