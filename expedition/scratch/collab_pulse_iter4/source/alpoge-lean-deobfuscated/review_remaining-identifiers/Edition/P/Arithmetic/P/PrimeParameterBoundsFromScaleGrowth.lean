/- Reading edition
Combines scale growth, entropy estimates, and bounds on the enlarged width to establish
the required prime parameters and modulus budget.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationFrameworkPart2

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates
open ArithmeticCore.Scales (logT tOfScale etaOfScale)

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
  have hH := FiniteProbability.bin_entropy_le_two_mul_sqrt (q := 2 * s.J⁻¹ ^ 3) (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ := Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ hJPos.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])) (by positivity)
  have hScaledLamSqInvJLeOne : 768 * s.lam ^ 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hJPos]; exact hIndexJ
  rw [Sc.lambdaNNReal, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith

section Bounds
variable [K : logT] {n a : ℕ} {s : Sc}

private theorem prelim_prime_scale_bounds [hn : Scales.Control (n : ℝ)] (h : ScaleAssumptions n a s) :
    11 * (n : ℝ) + 4 ≤ tOfScale s ∧ tOfScale s ^ 2 ≤ s.lam ∧ 768 * s.lam ^ 2 ≤ s.J ∧
      (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 ≤ s.baseSizeBound n 10 := by
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in Scales.scaleFilter, q s') : q s := Scales.eventually_scale_iff.1 hq s h.ok
  refine ⟨ev (Scales.eventually_le_log _ (Scales.le_T_of_le_mul (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (Scales.eventually_mul_lambda_pow_le_J 768 2 (Scales.le_T_of_le_million (by norm_num))
        (Scales.affineLineGrading (by intro _ _; omega))),
    (ev (Scales.eventually_size_and_log_bounds n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (Scales.eventually_mul_log_pow_le_lambda 1 2 (Scales.le_T_of_le_million (by norm_num))
      (Scales.affineLineGrading (by intro _ _; omega)))

private theorem shifted_eta_pos_lt_quarter (h : ScaleAssumptions n a s) (ht : 4 ≤ tOfScale s) :
    0 < enlargedWidth n a s ∧ enlargedWidth n a s < 1 / 4 := by
  have hOneLeEncoding : 1 ≤ tOfScale s := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have hEncodingSqLePow : tOfScale s ^ 2 ≤ tOfScale s ^ (2 * a) :=
      pow_le_pow_right₀ hOneLeEncoding (by linarith [h.accuracy])
  have hScaleCoeEq : (widthDenominator n a s : ℝ) = 8 * n * tOfScale s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
  have hSixteenLeEncodingSq : 16 ≤ tOfScale s ^ 2 := by nlinarith
  have hA : 8 * tOfScale s ^ 2 ≤ (widthDenominator n a s : ℝ) := by rw [hScaleCoeEq]; nlinarith
  have hq : 2 / (widthDenominator n a s : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he : etaOfScale s = (tOfScale s ^ 2)⁻¹ := by rw [Scales.etaOfScale, inv_pow]
  have hEtaLeSixteenth : etaOfScale s ≤ 1 / 16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [enlargedWidth]; linarith

end Bounds

theorem prime_parameter_bounds : PrimeParameterBounds := by
  intro _ n a s _ _ h p
  obtain ⟨ht, hScaleAux, hIndexJ, hbase⟩ := prelim_prime_scale_bounds h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have hFourLeEncoding : 4 ≤ tOfScale s := by linarith
  have hl : 2 ≤ s.lam := by nlinarith
  have hJ1 : 1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, hUBound⟩ := shifted_eta_pos_lt_quarter h hFourLeEncoding
  have he : etaOfScale s = (tOfScale s ^ 2)⁻¹ := by rw [Scales.etaOfScale, inv_pow]
  have he0 : 0 < etaOfScale s := by rw [he]; positivity
  have hEtaLtQuarter : etaOfScale s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := windowParams_of_prime_lower_bound hu0 hUBound hl hIndexJ hp1
  have hLamCoeEq : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (upperLevel (enlargedWidth n a s) s.lam : ℝ) = s.lam * (2 - enlargedWidth n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (upperScaleNN (enlargedWidth n a s) s.lam : ℝ) = s.lam * (1 + enlargedWidth n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [hLamCoeEq]
  refine ⟨⟨hP.seven_le_p, ?_, ?_, ⟨?_, hFourLeEncoding, ?_⟩, scaled_entropy_sqrt_le_one hl hIndexJ⟩,
      windowParams_of_prime_lower_bound he0 hEtaLtQuarter hl hIndexJ hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, hLamCoeEq]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, hLamCoeEq]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have hLogPBound : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * tOfScale s :=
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
        (pow_le_pow_right₀ hOneLeTwiceJPowTen (by omega)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ1))
      _ ≤ s.baseSizeBound n 10 := hbase
      _ ≤ (s.baseSizeBound n 10 : ℝ) + 2 := by linarith

end ArithmeticCore.E.PreliminaryApproximation
