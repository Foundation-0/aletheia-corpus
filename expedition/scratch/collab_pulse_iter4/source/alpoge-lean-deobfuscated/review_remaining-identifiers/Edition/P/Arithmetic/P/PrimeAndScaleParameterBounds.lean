/- Reading edition
Verifies the admissible prime parameters and scale bounds from the scale regime
hypotheses, proves independent extension and stabilizer projection bounds, and shows
reassociation identities for adapted functions on grid boundaries.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationInvariants
import P.Arithmetic.P.PreliminaryShiftAndLevelProperties

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates
open ArithmeticCore.Scale3 (logT tOfScale etaOfScale)

private theorem windowParams_of_prime_lower_bound {s : Sc} {p : ℕ} {η : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 2 ≤ s.lam)
    (hIndexJ : 768 * s.lam ^ 2 ≤ s.J) (hp : s.J ^ 10 ≤ p) : WindowParams p η s.lam := by
  have hJ1 : 1 ≤ s.J := by nlinarith
  have hJLeP : s.J ≤ p := (le_self_pow₀ hJ1 (by norm_num)).trans hp
  refine ⟨?_, h0, h4, hl, by nlinarith⟩
  exact_mod_cast (show (7 : ℝ) ≤ p by nlinarith)

private theorem scaled_entropy_sqrt_le_one {s : Sc} (hl : 2 ≤ s.lam) (hIndexJ : 768 * s.lam ^ 2 ≤ s.J) :
    16 * (s.lambdaNNReal : ℝ) * √(Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J) ≤ 1 := by
  have hJPos : 0 < s.J := by nlinarith
  have hx0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 hJPos.le
  have hx : 2 * s.J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hJPos]; nlinarith
  have hH := FiniteProbability.bin_entropy_le_two_mul_sqrt (q := 2 * s.J⁻¹ ^ 3) (by positivity)
      (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ :=
      Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ hJPos.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by
      rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹]))
        (by positivity)
  have hScaledLamSqInvJLeOne : 768 * s.lam ^ 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hJPos]; exact hIndexJ
  rw [Sc.lambdaNNReal, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith

section Bounds
variable [K : logT] {n a : ℕ} {s : Sc}

private theorem prelim_prime_scale_bounds [hn : Scale3.Control (n : ℝ)] (h : ScaleAssumptions n a s) :
    11 * (n : ℝ) + 4 ≤ tOfScale s ∧ tOfScale s ^ 2 ≤ s.lam ∧ 768 * s.lam ^ 2 ≤ s.J ∧
      (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 ≤ s.baseSizeBound n 10 := by
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in Scale3.scaleFilter, q s') : q s :=
      Scale3.eventually_scale_iff.1 hq s h.ok
  refine ⟨ev (Scale3.eventually_le_log _ (Scale3.le_T_of_le_mul (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (Scale3.eventually_mul_lambda_pow_le_J 768 2 (Scale3.le_T_of_le_million (by norm_num)) (Scale3.affineLineGrading (by intro _ _; omega))),
    (ev (Scale3.eventually_size_and_log_bounds n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (Scale3.eventually_mul_log_pow_le_lambda 1 2 (Scale3.le_T_of_le_million (by norm_num)) (Scale3.affineLineGrading (by intro _ _; omega)))

private theorem shifted_eta_pos_lt_quarter (h : ScaleAssumptions n a s) (ht : 4 ≤ tOfScale s) :
    0 < enlargedWidth n a s ∧ enlargedWidth n a s < 1 / 4 := by
  have hOneLeT4 : 1 ≤ tOfScale s := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have hEncodingSqLePow : tOfScale s ^ 2 ≤ tOfScale s ^ (2 * a) := pow_le_pow_right₀ hOneLeT4 (by linarith [h.accuracy])
  have hWidthEq : (widthDenominator n a s : ℝ) = 8 * n * tOfScale s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
  have hSqLower4 : 16 ≤ tOfScale s ^ 2 := by nlinarith
  have hA : 8 * tOfScale s ^ 2 ≤ (widthDenominator n a s : ℝ) := by rw [hWidthEq]; nlinarith
  have hq : 2 / (widthDenominator n a s : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he : etaOfScale s = (tOfScale s ^ 2)⁻¹ := by rw [Scale3.etaOfScale, inv_pow]
  have hEtaLeSixteenth : etaOfScale s ≤ 1 / 16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [enlargedWidth]; linarith

end Bounds

theorem prime_parameter_bounds : PrimeParameterBounds := by
  intro _ n a s _ _ h p
  obtain ⟨ht, hLe3, hIndexJ, hbase⟩ := prelim_prime_scale_bounds h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have hFourLeEncoding : 4 ≤ tOfScale s := by linarith
  have hl : 2 ≤ s.lam := by nlinarith
  have hJ1 : 1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, hUBound⟩ := shifted_eta_pos_lt_quarter h hFourLeEncoding
  have he : etaOfScale s = (tOfScale s ^ 2)⁻¹ := by rw [Scale3.etaOfScale, inv_pow]
  have he0 : 0 < etaOfScale s := by rw [he]; positivity
  have hEtaLtQuarter : etaOfScale s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := windowParams_of_prime_lower_bound hu0 hUBound hl hIndexJ hp1
  have hLamCoeEq : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (upperLevel (enlargedWidth n a s) s.lam : ℝ) = s.lam * (2 - enlargedWidth n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (upperScaleNN (enlargedWidth n a s) s.lam : ℝ) = s.lam * (1 + enlargedWidth n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [hLamCoeEq]
  refine ⟨⟨hP.seven_le_p, ?_, ?_, ⟨?_, hFourLeEncoding, ?_⟩, scaled_entropy_sqrt_le_one hl hIndexJ⟩, windowParams_of_prime_lower_bound he0 hEtaLtQuarter hl hIndexJ hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, hLamCoeEq]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, hLamCoeEq]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have hLogBound28 : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * tOfScale s :=
      calc Real.log ((p.1 : ℕ) : ℝ) ≤ Real.log (2 * s.J ^ 10) := Real.log_le_log hp0 hp2
        _ = Real.log 2 + 10 * Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 10 * tOfScale s := by linarith [Real.log_two_lt_d9, h.ok.2.2.2]
    calc (n : ℝ) * Real.log ((p.1 : ℕ) : ℝ) ≤ n * (1 + 10 * tOfScale s) := by gcongr
      _ ≤ tOfScale s ^ 2 := by nlinarith
  · nlinarith
  · have hOneLeTwiceJPowTen : 1 ≤ 2 * s.J ^ 10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.budget, pow_one]
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n ≤ (2 * s.J    ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp2 n
      _ ≤ (2 * s.J ^ 10) ^ (n + 3) * s.J   ^ 20 :=
        (pow_le_pow_right₀ hOneLeTwiceJPowTen (by omega)).trans
            (le_mul_of_one_le_right (by    positivity) (one_le_pow₀ hJ1))
      _ ≤ s.baseSizeBound n 10 := hbase
      _ ≤ (s.baseSizeBound n 10 : ℝ) + 2 := by linarith

end ArithmeticCore.E.Admissible9

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates
open ArithmeticCore.Scale3 (logT tOfScale etaOfScale invLogPow)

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

private theorem million_mul_order_cube_le_scale [hn : Scale3.Control (n : ℝ)] (h : ScaleAssumptions n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤
    tOfScale s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold logT.T
  gcongr

private theorem million_mul_order_le_scale [Scale3.Control (n : ℝ)] (h : ScaleAssumptions n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤
    tOfScale s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith [million_mul_order_cube_le_scale h]

private theorem scale_le_J [Scale3.Control (n : ℝ)] (h : ScaleAssumptions n a s) : tOfScale s ≤ s.J := by
  have ht : 1 ≤ tOfScale s := by linarith [million_mul_order_le_scale h, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hExponentNeZero : K.al ≠ 0 := by have := h.exponent; omega
  have hl : tOfScale s ≤ s.lam := (le_self_pow₀ ht hExponentNeZero).trans h.ok.2.1
  have hbe : K.be ≠ 0 := by have := K.be_lower_bound; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)

private theorem coe_comparison_factor (h : 0 ≤ tOfScale s) : (widthDenominator n a s : ℝ) = 8 * n * tOfScale s ^ (2 * a) :=
  Real.coe_toNNReal _ (by positivity)

omit K in
private theorem twice_budget_mul_pow_le_next (hIndexJ : 6 ≤ s.J) (k : ℕ) : 2 * (s.budget n 10 k : ℝ) * s.J ^ 45 ≤
    s.budget n 10 (k + 1) := by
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
  calc 2 * ((s.baseSizeBound n 10 : ℝ) ^ k + 2) * s.J ^ 45 =
        2 * ((s.baseSizeBound n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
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
  have hp : (s.baseSizeBound n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) :=
      pow_le_pow_left₀ hCastNonneg hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left hIndexJ
      (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

end Bounds

theorem scale_bounds : ScaleBounds := by
  intro K n a s hn _ h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have hLe3 := million_mul_order_le_scale h
  have hOneLeT4 : 1 ≤ tOfScale s := by linarith
  have hEncodingPos : 0 < tOfScale s := by linarith
  have hIndexJ := scale_le_J h
  have hWidthEq := coe_comparison_factor (n := n) (a := a) (s := s) hEncodingPos.le
  have hpa : 1 ≤ tOfScale s ^ (2 * a) := one_le_pow₀ hOneLeT4
  have hSqLower4 : tOfScale s ≤ tOfScale s ^ 2 := le_self_pow₀ hOneLeT4 (by norm_num)
  have hEtaNonneg : 0 ≤ etaOfScale s := by unfold ArithmeticCore.Scale3.etaOfScale; positivity
  have hinv : (tOfScale s)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hEncodingPos (by norm_num)]; linarith
  have hEtaLeQuarter : etaOfScale s ≤ 1 / 4 := by
    unfold ArithmeticCore.Scale3.etaOfScale
    calc (tOfScale s)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hEncodingPos.le) hinv 2
      _ = 1 / 4 := by norm_num
  have hWidthGapEq : n * (enlargedWidth n a s - etaOfScale s) = invLogPow s a ^ 2 / 4 := by
    rw [enlargedWidth, hWidthEq]; unfold ArithmeticCore.Scale3.invLogPow; simp only [inv_pow]; field_simp; ring
  have hga : 0 ≤ enlargedWidth n a s - etaOfScale s := by
    rw [enlargedWidth, hWidthEq]; simp only [add_sub_cancel_left]; positivity
  have hInvLogPowSqLe : invLogPow s a ^ 2 ≤ 1 := by
    unfold ArithmeticCore.Scale3.invLogPow
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have hWidthGapLeQuarter : enlargedWidth n a s - etaOfScale s ≤ 1 / 4 := by
    have : n * (enlargedWidth n a s - etaOfScale s) ≤ 1 / 4 := by rw [hWidthGapEq]; linarith
    nlinarith
  have hNEtaLeHalf : (n : ℝ) * etaOfScale s ≤ 1 / 2 := by
    unfold ArithmeticCore.Scale3.etaOfScale
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP : (4 * a + 4) * (n + 1) + 1 = 2 * ((2 * a + 2) * (n + 1)) + 1 := by ring
  have hEncodingProdEq : tOfScale s * firstErrorBound n a s = ((tOfScale s)⁻¹ ^ ((2 * a + 2) * (n + 1))) ^ 2 := by
    rw [firstErrorBound]; unfold ArithmeticCore.Scale3.invLogPow; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => twice_budget_mul_pow_le_next (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, hWidthEq]; nlinarith
  · rw [hWidthEq, errorScaleFactor, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616 * (n : ℝ) ≤ tOfScale s ^ 2 by linarith)
      (show (0 : ℝ) ≤ tOfScale s ^ (2 * a) by positivity)]
  · have hl : tOfScale s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
      (pow_le_pow_right₀ hOneLeT4 h.exponent).trans h.ok.2.1
    have he : tOfScale s ^ 6 = firstErrorBound n a s ^ 3 * tOfScale s ^ ((12 * a + 12) * (n + 1) + 9) := by
      rw [firstErrorBound]; unfold ArithmeticCore.Scale3.invLogPow; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [firstErrorBound]; unfold ArithmeticCore.Scale3.invLogPow; positivity)
  · rw [hEncodingProdEq, Real.sqrt_sq (by positivity), errorScaleFactor, ← pow_mul, ← mul_pow, mul_inv_cancel₀ hEncodingPos.ne',
        one_pow]
  · rw [← hWidthGapEq]
    exact mul_le_mul_of_nonneg_left (variance_sub_le_sub hEtaNonneg (by linarith) (by linarith)) (by linarith)
  · have h1 := dyadic_scale_le_self (η := enlargedWidth n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := size_zero_le_pow (n := n) (s := s) (by linarith)
    have hpos : (0 : ℝ) < size n s 0 := by
      have := Sc.two_le_budget s n 10 (3 * n + 51 - 0); simp only [size]; positivity
    have hLogBound28 := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM : (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * Real.log s.J ≤
        (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * tOfScale s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM hLogBound28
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

end ArithmeticCore.E.Admissible9

end

end

noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem extend_independence : IndependentExtension := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.pair2 h.2.1).pair2 hE
  have hTDepends : DependsOn T (I : Set CoordSlot) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have hZDepends : DependsOn Z (I : Set CoordSlot) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have hPairETDepends : DependsOn (pair2 E T) (I : Set CoordSlot) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', hFreshDisjoint, hσ⟩ := exists_involutive_swap_disjoint I ∅
  have hRenamedZDepends : DependsOn (rename2 σ Z) (I' : Set CoordSlot) := by
    simpa using hσ.depends_on_rename (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hZDepends)
  have hIndicesDisjoint : Disjoint I I' := (hFreshDisjoint.mono_right Finset.subset_union_left).symm
  have law : SameLaw (pair2 T (rename2 σ Z)) (pair2 T Z) :=
    Locality.same_law_pair_of_indep (indep_of_disjoint_supports hTDepends hRenamedZDepends hIndicesDisjoint) h (fun _ => rfl)
      (Locality.same_law_of_action h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.pair2 (h.2.1.rename2 σ)) (h.1.pair2 h.2.1) law
  have hT : rename2 g T = T := congrArg (fun W ω => (W ω).1) hg
  have hDataZ : rename2 g (rename2 σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (indep_of_disjoint_supports hPairETDepends hRenamedZDepends hIndicesDisjoint).rename2 g
  rwa [show rename2 g (pair2 E T) = pair2 (rename2 g E) (rename2 g T) from rfl, hT, hDataZ] at key

end ArithmeticCore.E.Admissible9

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace

namespace StabilizerProjectionBound

variable {p : ℕ} [Fact p.Prime] [NeZero p] {target3 : ResidueClosureModel p} {n : ℕ} {lam η : ℝ}

theorem dist_pushforward_sublevel_regular (S : TowerTransport target3 n lam η) (r : target3.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.pushforward y) ≤ e) : NonemptyClosedConvexSet {v : S.W.M.F | dist r (S.pushforward v) ≤ e} := by
  have iso : Isometry S.pushforward := FiniteRankModel.mapFiltration_isometry S.φ S.size2
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [isometry_map_geodesic iso a b ht]
  have cn := dist_sq_interp_le (S.pushforward a) (S.pushforward b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (interp (S.pushforward a) (S.pushforward b) t) ^ 2 ≤ e ^ 2 := by
    have hDistASqLe := pow_le_pow_left₀ dist_nonneg ha 2
    have hDistBSqLe := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.pushforward a) (S.pushforward b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end StabilizerProjectionBound

theorem preserve_distance_under_projection : StabilizerProjectionBound := by
  intro p _ _ target3 n lam η e Γ Δ S Z T y r hDataZ hT hy h
  obtain ⟨I, hI⟩ := hDataZ
  obtain ⟨J, hIndexJ⟩ := hT
  have one : dist r (S.pushforward y) ≤ e := by simpa using h 1 rfl
  exact EquivariantIndependence.stabilizerProj_mem_of_orbit_subset (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.supported_on_of_depends_on hIndexJ).mono Finset.subset_union_right)
    (StabilizerProjectionBound.dist_pushforward_sublevel_regular S r one) fun g _ hg _ _ => h g hg

end ArithmeticCore.E.Admissible9

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions AuxiliaryTheory.PrimeCoordinates.EquivariantIndependence MetricCone

private theorem add_reassoc_of_grid_boundary {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y) {A D : SampleDomain → Γ} {Z : SampleDomain → Δ}
    {z : W.M.F} (hz : Invariant2 Z z) (t : IndependentPairWithAuxiliary A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.invariant_of_uniform t.nondegA).mono (fst_factors_through_pair A Z)
  have hFixedPair := hz.mono (snd_factors_through_pair A Z)
  have n := hy.inFixedPolar D t.nondegD
  have hPermEq := hy.eqv.invariant_of_uniform t.nondegD
  exact ⟨by rw [(dist_box_and_assoc_of_indep t.indep_right_pair n hPermEq fx hFixedPair).2, box_comm (y D)],
    by rw [box_comm (x A), (dist_box_and_assoc_of_indep t.indep_right_pair n hPermEq hFixedPair fx).2]⟩

private theorem grid_shift_first_dist_le {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    [AddCommGroup Γ] {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y) {A D : SampleDomain → Γ} {Z : SampleDomain → Δ}
    {z : W.M.F} {a : ℝ} (hz : Invariant2 Z z) (h : ApproxLe a x y) (t : IndependentPairWithAuxiliary A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(add_reassoc_of_grid_boundary hx hy hz (t.left Prod.fst)).1, (add_reassoc_of_grid_boundary hx hy hz t).1]
  exact (dist_box_le_left _ _ _).trans (h _ _ t.uniform_pair)

private theorem grid_shift_second_dist_le {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]
    {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y) {A D : SampleDomain → Γ} {Z : SampleDomain → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : Invariant2 Z z) (h : ApproxShiftInvariant b y Z f z) (t : IndependentPairWithAuxiliary A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(add_reassoc_of_grid_boundary hx hy hz (t.right f)).2, (add_reassoc_of_grid_boundary hx hy hz t).2]
  exact (dist_box_le_left _ _ _).trans (h _ t.nondegD t.indepDZ)

theorem transfer_model_error : ApproxShiftTransfer := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := exists_independentPairWithAuxiliary hE hi
  have hAddReorder : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) :=
      funext fun _ => by abel
  have f₁ : Invariant2 (pair2 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.invariant_of_uniform (shift hE hi f).1).mono (determined_comp (fun q : Γ × Δ => q.1 + f q.2) (pair2 E Z))
  have hFixedPair := hz.mono (snd_factors_through_pair E Z)
  rw [← (dist_box_and_assoc_of_indep t.indep_right_pair (hy.inFixedPolar D t.nondegD) (hy.eqv.invariant_of_uniform t.nondegD) ((stabilizer_fixed_closed_subcone _).1.box _ f₁ _ hFixedPair)
    ((stabilizer_fixed_closed_subcone _).1.box _ ((hx.invariant_of_uniform hE).mono (fst_factors_through_pair E Z)) _ hFixedPair)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    grid_shift_first_dist_le hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    grid_shift_second_dist_le hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    grid_shift_first_dist_le hx hy hz h (t.right f)
  have s₄ := grid_shift_second_dist_le hx hy hz h' t (x := x) (A := E)
  rw [hAddReorder] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
        (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end ArithmeticCore.E.Admissible9

end

end
