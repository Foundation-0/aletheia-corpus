/- Reading edition
Bounds CM discriminants and modular-relation degrees for points algebraic over a purely
transcendental field by (2Am)^κ(B). Explicit power estimates on level and finiteness
constants are combined with an assumed uniform height inequality.
-/

import Mathlib
import P.AdditionalResults.D.DegreeLevelBoundInstance
import P.AdditionalResults.E.EffectiveBoundsDefinitions
import P.AdditionalResults.T.TowerExponentialGrowthLemmas
import P.AdditionalResults.A.AlgebraicFunctionAnalyticEstimates
import P.AdditionalResults.M.ModularBranchCountingFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.CMHeightBounds

noncomputable section

theorem two_pow_le_pow {V : ℝ} (hV : 2 ≤ V) (j : ℕ) : (2 : ℝ) ^ j ≤ V ^ j :=
  pow_le_pow_left₀ (by norm_num) hV j

theorem one_le_of_two_le {V : ℝ} (hV : 2 ≤ V) : 1 ≤ V := by linarith

theorem level_term_le_pow {V A c : ℝ} (hV : 2 ≤ V) (hALeV : A ≤ V) (hc0 : 0 ≤ c) (j B : ℕ)
    (hc : c ≤ 2 ^ j) : 1024 * A * c ^ (B + 4) + 1 ≤ V ^ (12 + j * (B + 4)) := by
  have hV1 := one_le_of_two_le hV
  have hP : c ^ (B + 4) ≤ V ^ (j * (B + 4)) := by
    calc c ^ (B + 4) ≤ ((2 : ℝ) ^ j) ^ (B + 4) := pow_le_pow_left₀ hc0 hc _
      _ ≤ (V ^ j) ^ (B + 4) := pow_le_pow_left₀ (by positivity) (two_pow_le_pow hV j) _
      _ = V ^ (j * (B + 4)) := by rw [← pow_mul]
  set P := V ^ (j * (B + 4)) with hCoeffDegLe
  have hP1 : 1 ≤ P := one_le_pow₀ hV1
  have hcp : 0 ≤ c ^ (B + 4) := pow_nonneg hc0 _
  have hPowElevenLower : (2048 : ℝ) ≤ V ^ 11 := by
    have := two_pow_le_pow hV 11
    norm_num at this
    linarith
  have e : V ^ (12 + j * (B + 4)) = V ^ 11 * V * P := by
    rw [hCoeffDegLe, pow_add, show (12 : ℕ) = 11 + 1 from rfl, pow_succ]
  rw [e]
  have s1 : 1024 * A * c ^ (B + 4) ≤ 1024 * V * P := by
    have := mul_le_mul hALeV hP hcp (by linarith)
    nlinarith
  have s2 : (1 : ℝ) ≤ V * P := by nlinarith
  have hLinearBound : 1024 * V * P + 1 ≤ 2048 * (V * P) := by nlinarith
  have hScaledPowBound : 2048 * (V * P) ≤ V ^ 11 * (V * P) := mul_le_mul_of_nonneg_right hPowElevenLower (by positivity)
  nlinarith

theorem level_step_six_le_pow {V A : ℝ} (hV : 2 ≤ V) (hALeV : A ≤ V) (B : ℕ) :
    ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 6 ≤ V ^ (12 + 6 * (B + 4)) := by
  unfold ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount
  exact level_term_le_pow hV hALeV (by norm_num) 6 B (by norm_num)

theorem level_step_seventy_two_le_pow {V A : ℝ} (hV : 2 ≤ V) (hALeV : A ≤ V) (B : ℕ) :
    ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 72 ≤ V ^ (12 + 9 * (B + 4)) := by
  unfold ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount
  exact level_term_le_pow hV hALeV (by norm_num) 9 B (by norm_num)

theorem one_le_level_step {A : ℝ} (hA1 : 1 ≤ A) (B m : ℕ) : 1 ≤ ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B m := by
  unfold ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount
  have : 0 ≤ 1024 * A * (6 * (m : ℝ)) ^ (B + 4) := by positivity
  linarith

theorem pre_finiteness_le_pow {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (hALeV : A ≤ V) (B : ℕ) :
    ModularUnlikelyIntersections.G.PolynomialBounds10.boundConstantCoeff A B ≤
      V ^ (3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (CyclicIsogenyBounds.k1_2 + 2))) := by
  have hV1 := one_le_of_two_le hV
  unfold ModularUnlikelyIntersections.G.PolynomialBounds10.boundConstantCoeff
  have hk := level_step_six_le_pow hV hALeV B
  have hStepCountNonneg : 0 ≤ ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 6 := by linarith [one_le_level_step hA1 B 6]
  have hSixLeCube : (6 : ℝ) ≤ V ^ 3 := by
    have := two_pow_le_pow hV 3
    norm_num at this
    linarith
  have hc : CyclicIsogenyBounds.isogenyHeightConstant ^ 2 ≤ V ^ 14400 := by
    unfold CyclicIsogenyBounds.isogenyHeightConstant
    have hDiffNe5 : (10 : ℝ) ≤ V ^ 4 := by
      have := two_pow_le_pow hV 4
      norm_num at this
      linarith
    calc ((10 : ℝ) ^ 1800) ^ 2 = (10 : ℝ) ^ 3600 := by rw [← pow_mul]
      _ ≤ (V ^ 4) ^ 3600 := pow_le_pow_left₀ (by norm_num) hDiffNe5 _
      _ = V ^ 14400 := by rw [← pow_mul]
  have hPowNine4 : (360 : ℝ) ≤ V ^ 9 := by
    have := two_pow_le_pow hV 9
    norm_num at this
    linarith
  have hkp : ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 6 ^ (CyclicIsogenyBounds.k1_2 + 2) ≤
      V ^ ((12 + 6 * (B + 4)) * (CyclicIsogenyBounds.k1_2 + 2)) := by
    calc ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 6 ^ (CyclicIsogenyBounds.k1_2 + 2) ≤ (V ^ (12 + 6 * (B + 4))) ^ (CyclicIsogenyBounds.k1_2 + 2) :=
          pow_le_pow_left₀ hStepCountNonneg hk _
      _ = _ := by rw [← pow_mul]
  have hBounds2 : 360 * ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 6 ^ (CyclicIsogenyBounds.k1_2 + 2) ≤
      V ^ (9 + (12 + 6 * (B + 4)) * (CyclicIsogenyBounds.k1_2 + 2)) := by
    rw [pow_add V 9 ((12 + 6 * (B + 4)) * (CyclicIsogenyBounds.k1_2 + 2))]
    exact mul_le_mul hPowNine4 hkp (pow_nonneg hStepCountNonneg _) (pow_nonneg (by linarith) _)
  have hStepPowerBound : (360 * ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 6 ^ (CyclicIsogenyBounds.k1_2 + 2)) ^ 360 ≤
      V ^ (360 * (9 + (12 + 6 * (B + 4)) * (CyclicIsogenyBounds.k1_2 + 2))) := by
    calc (360 * ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 6 ^ (CyclicIsogenyBounds.k1_2 + 2)) ^ 360 ≤
          (V ^ (9 + (12 + 6 * (B + 4)) * (CyclicIsogenyBounds.k1_2 + 2))) ^ 360 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hStepCountNonneg _)) hBounds2 _
      _ = _ := by rw [← pow_mul, mul_comm]
  rw [pow_add V (3 + 14400) (360 * (9 + (12 + 6 * (B + 4)) * (CyclicIsogenyBounds.k1_2 + 2))), pow_add V 3 14400]
  have hSqNonneg : 0 ≤ CyclicIsogenyBounds.isogenyHeightConstant ^ 2 := sq_nonneg _
  have t1 : 6 * CyclicIsogenyBounds.isogenyHeightConstant ^ 2 ≤ V ^ 3 * V ^ 14400 :=
    mul_le_mul hSixLeCube hc hSqNonneg (pow_nonneg (by linarith) _)
  exact mul_le_mul t1 hStepPowerBound (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg hStepCountNonneg _)) _)
    (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))

theorem finiteness_statement_le_pow {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (hALeV : A ≤ V) (B : ℕ) :
    ModularUnlikelyIntersections.G.PolynomialBounds10.finiteness_statement_holds A B 15 ≤ V ^ (4 * (10 + (12 + 9 * (B + 4)) * CyclicIsogenyBounds.k1_2)) := by
  have hV1 := one_le_of_two_le hV
  unfold ModularUnlikelyIntersections.G.PolynomialBounds10.finiteness_statement_holds
  have hk := level_step_seventy_two_le_pow hV hALeV B
  have hOneLeStepCount := one_le_level_step hA1 B 72
  have hkp : ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 72 ^ CyclicIsogenyBounds.k1_2 ≤ V ^ ((12 + 9 * (B + 4)) * CyclicIsogenyBounds.k1_2) := by
    calc ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 72 ^ CyclicIsogenyBounds.k1_2 ≤ (V ^ (12 + 9 * (B + 4))) ^ CyclicIsogenyBounds.k1_2 :=
          pow_le_pow_left₀ (by linarith) hk _
      _ = _ := by rw [← pow_mul]
  have hOneLeStepPow : 1 ≤ ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 72 ^ CyclicIsogenyBounds.k1_2 := one_le_pow₀ hOneLeStepCount
  have hDiffNe5 : (1024 : ℝ) ≤ V ^ 10 := by
    have := two_pow_le_pow hV 10
    norm_num at this
    linarith
  have hBounds2 : 576 * ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 72 ^ CyclicIsogenyBounds.k1_2 + 15 ≤
      V ^ (10 + (12 + 9 * (B + 4)) * CyclicIsogenyBounds.k1_2) := by
    rw [pow_add V 10 ((12 + 9 * (B + 4)) * CyclicIsogenyBounds.k1_2)]
    have : 576 * ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 72 ^ CyclicIsogenyBounds.k1_2 + 15 ≤
        1024 * ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 72 ^ CyclicIsogenyBounds.k1_2 := by linarith
    refine this.trans ?_
    exact mul_le_mul hDiffNe5 hkp (by linarith) (pow_nonneg (by linarith) _)
  calc (576 * ModularUnlikelyIntersections.G.PolynomialBounds10.levelStepCount A B 72 ^ CyclicIsogenyBounds.k1_2 + 15) ^ 4 ≤
        (V ^ (10 + (12 + 9 * (B + 4)) * CyclicIsogenyBounds.k1_2)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) hBounds2 _
    _ = _ := by rw [← pow_mul, mul_comm]

theorem pre_exponent_le_ackermann_bound (B : ℕ) :
    3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (CyclicIsogenyBounds.k1_2 + 2)) +
      2 * ModularUnlikelyIntersections.G.PolynomialBounds10.ackermannBound2 B ≤ EffectiveZilberPink.ackermannBound2 B := by
  unfold ModularUnlikelyIntersections.G.PolynomialBounds10.ackermannBound2 EffectiveZilberPink.ackermannBound2 CyclicIsogenyBounds.k1_2
  norm_num
  nlinarith

theorem finiteness_exponent_le_ackermann_bound (B : ℕ) :
    4 * (10 + (12 + 9 * (B + 4)) * CyclicIsogenyBounds.k1_2) + ModularUnlikelyIntersections.G.PolynomialBounds10.ackermannBound2 B ≤ EffectiveZilberPink.ackermannBound2 B := by
  unfold ModularUnlikelyIntersections.G.PolynomialBounds10.ackermannBound2 EffectiveZilberPink.ackermannBound2 CyclicIsogenyBounds.k1_2
  norm_num
  nlinarith

theorem bound_constant_le_pow {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m * m) :
    ModularUnlikelyIntersections.G.boundConstant A B d ≤ (2 * A * m) ^ EffectiveZilberPink.ackermannBound2 B := by
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have hOneLeM11 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set V : ℝ := 2 * A * m with hAuxEq6
  have hV : 2 ≤ V := by nlinarith
  have hV1 := one_le_of_two_le hV
  have hALeV : A ≤ V := by nlinarith
  have hmLeV : (m : ℝ) ≤ V := by nlinarith
  have h1 := ModularUnlikelyIntersections.G.PolynomialBounds10.orderBound_le_poly A (by linarith) B d hd
  have h2 := pre_finiteness_le_pow hV hA1 hALeV B
  have hdr : (d : ℝ) ≤ V ^ 2 := by
    have : (d : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast hdm
    nlinarith
  have h3 : (d : ℝ) ^ ModularUnlikelyIntersections.G.PolynomialBounds10.ackermannBound2 B ≤ V ^ (2 * ModularUnlikelyIntersections.G.PolynomialBounds10.ackermannBound2 B) := by
    calc (d : ℝ) ^ ModularUnlikelyIntersections.G.PolynomialBounds10.ackermannBound2 B ≤ (V ^ 2) ^ ModularUnlikelyIntersections.G.PolynomialBounds10.ackermannBound2 B :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
      _ = _ := by rw [← pow_mul]
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (pre_exponent_le_ackermann_bound B)

theorem two_le_x_bound_le_pow {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    ModularUnlikelyIntersections.G.hTwoLeX2 A B d 15 ≤ (2 * A * m) ^ EffectiveZilberPink.ackermannBound2 B := by
  have hOneLeM11 : (1 : ℝ) ≤ m := by exact_mod_cast hd.trans hdm
  set V : ℝ := 2 * A * m with hAuxEq6
  have hV : 2 ≤ V := by nlinarith
  have hV1 := one_le_of_two_le hV
  have hALeV : A ≤ V := by nlinarith
  have hmLeV : (m : ℝ) ≤ V := by nlinarith
  have h1 := ModularUnlikelyIntersections.G.PolynomialBounds10.selfBound_le_poly A (by linarith) B d hd 15 (by norm_num)
  have h2 := finiteness_statement_le_pow hV hA1 hALeV B
  have hdr : (d : ℝ) ≤ V := le_trans (by exact_mod_cast hdm) hmLeV
  have h3 : (d : ℝ) ^ ModularUnlikelyIntersections.G.PolynomialBounds10.ackermannBound2 B ≤ V ^ ModularUnlikelyIntersections.G.PolynomialBounds10.ackermannBound2 B :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (finiteness_exponent_le_ackermann_bound B)

end

end EffectiveZilberPink.CMHeightBounds

namespace EffectiveZilberPink.CMHeightBounds

open ModularUnlikelyIntersections

noncomputable section

theorem cm_discriminant_bound_of_field (hW : EffectiveZilberPink.generatedLieSubmodule) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : CyclicIsogenyBounds.UniformHeightInequality A B)
    (hFirstFamily : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ hFirstFamily) (tauPoint : ℂ) (b c : ℤ) (hMem102 : tauPoint ∈ upperHalf)
    (hq : tauPoint ^ 2 + (b : ℂ) * tauPoint + (c : ℂ) = 0) (hj0 : jComplex tauPoint ∈ hFirstFamily)
    (hsq : ∃ r ∈ hFirstFamily, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
      (8 * (6 * (Module.finrank ℚ hFirstFamily : ℝ)) *
        (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * Module.finrank ℚ hFirstFamily) : ℝ) ^ CyclicIsogenyBounds.k1_2 + 15) ^ 4 := by
  obtain ⟨r, hrSpec3, hRSq3⟩ := hsq
  have hRankPos : 1 ≤ Module.finrank ℚ hFirstFamily := Module.finrank_pos
  have hOneLeK : (1 : ℝ) ≤ (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * Module.finrank ℚ hFirstFamily) : ℝ) ^ CyclicIsogenyBounds.k1_2 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ CyclicIsogenyBounds.isogenyBoundFactor A B (6 * Module.finrank ℚ hFirstFamily) by
      have := CyclicIsogenyBounds.auxiliary_bound_ge_1024 hA B (show 1 ≤ 6 * Module.finrank ℚ hFirstFamily by omega); omega))
  set K' : ℝ := (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * Module.finrank ℚ hFirstFamily) : ℝ) ^ CyclicIsogenyBounds.k1_2 with hK'
  set d0 : ℝ := (Module.finrank ℚ hFirstFamily : ℝ) with hD0Def
  have hOneLeD0 : (1 : ℝ) ≤ d0 := by rw [hD0Def]; exact_mod_cast hRankPos
  set Z : ℝ := 8 * (6 * d0) * K' + 15 with hDataZ
  have hZC : (15 : ℝ) ≤ Z := by nlinarith
  have hy : 0 < tauPoint.im := hMem102
  have hAbsDiscriminantEq : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * tauPoint.im ^ 2 := by
    have hRealPart := congrArg Complex.re hq
    have hIm := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hRealPart hIm
    have hb : (b : ℝ) = -2 * tauPoint.re := by
      have e : ((b : ℝ) + 2 * tauPoint.re) * tauPoint.im = 0 := by linear_combination hIm
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * tauPoint.im ^ 2 := by
      push_cast
      rw [hb] at hRealPart ⊢
      linear_combination (-4) * hRealPart
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : (2 : ℝ) ≤ tauPoint.im
  · have hTauBound := hW.1 tauPoint hY
    obtain ⟨d1, N, hasDerivAt_weighted_term, hN1, hNX, hXLeFourN, hNSpec⟩ :=
      ModularUnlikelyIntersections.G.Bounds20.cm_disc_bound_dichotomy A B hA hU hFirstFamily hF0 tauPoint b c hMem102 hq hj0 r hrSpec3 hRSq3
    have hNLeX : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have hOneLeN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans hOneLeN hNLeX
    have hKLe : (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast ModularUnlikelyIntersections.G.Bounds20.bound_mono5 (by linarith) B hasDerivAt_weighted_term) _
    have hK0 : (0 : ℝ) ≤ (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 := pow_nonneg (Nat.cast_nonneg _) _
    rcases hNSpec with hc1 | hCoeffLe13
    · have h1 : (N : ℝ) ≤ (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 := by exact_mod_cast hc1
      have hXLeFourNReal : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast              hXLeFourN
      have hOneLeZ : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ hOneLeZ (by norm_num)
    · have hLogLe : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := ModularUnlikelyIntersections.G.log_six_mul_le_quartic_root X hX1
      have hProdNonneg : 0 ≤ (d1 : ℝ) * (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 := mul_nonneg (Nat.cast_nonneg _) hK0
      have hProdLe : (d1 : ℝ) * (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [hD0Def]; exact_mod_cast hasDerivAt_weighted_term) hKLe hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 * Real.log (6 * N)) ≤
          (d1 : ℝ) * (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans hLogLe hq4) hProdNonneg
      have hImSubTenBound : 2 * Real.pi * tauPoint.im - 10 ≤
          8 * ((d1 : ℝ) * (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans hTauBound hCoeffLe13) h2
        linarith
      have hCoeffAddLeZ : 8 * ((d1 : ℝ) * (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2) + 15 ≤ Z := by
        rw [hDataZ]
        linarith
      exact ModularUnlikelyIntersections.G.Bounds20.quartic_bound_of_log_estimate X tauPoint.im 10 _ Z 15 hy hAbsDiscriminantEq hX1 hProdNonneg hCoeffAddLeZ (by norm_num)
        (by norm_num) hImSubTenBound
  · push Not at hY
    have h1 : X ≤ (15 : ℝ) ^ 4 := by
      rw [hAbsDiscriminantEq]
      nlinarith
    calc X ≤ (15 : ℝ) ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by norm_num) hZC 4

theorem cm_point_bounded_disc_and_isogeny (hW : EffectiveZilberPink.generatedLieSubmodule) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : CyclicIsogenyBounds.UniformHeightInequality A B)
    (F : IntermediateField ℚ ℂ) (hF : FiniteDimensional ℚ F) (x : ℂ) (hx : x ∈ F) (map6 : IsCM2 x) :
    EffectiveZilberPink.HasBoundedCMDisc (ModularUnlikelyIntersections.G.hTwoLeX2 A B (Module.finrank ℚ F) 15) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ ModularUnlikelyIntersections.G.hTwoLeX2 A B (Module.finrank ℚ F) 15 ∧ IsModularRelated N x x := by
  obtain ⟨τ, a0, bZero, c0, ha0, hDiscEq, rfl⟩ := map6
  obtain ⟨a, b, c, ha, hp, hq⟩ := ModularUnlikelyIntersections.G.Bounds20.exists_primitive_quadratic (τ : ℂ) a0 bZero c0 ha0 hDiscEq
  have hτ : (τ : ℂ) ∈ upperHalf := τ.im_pos
  have hMem : jComplex (τ : ℂ) ∈ F := by rw [jComplex_coe]; exact hx
  obtain ⟨F', hFinrank, hFPrime, hFPrimeSpec, hj, r, hRMap, hRSq3⟩ :=
    ModularUnlikelyIntersections.G.cm_field_extension_statement_holds F hF τ a b c hτ ha hp hq hMem
  have hInUpper : (a : ℂ) * τ ∈ upperHalf := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, hRMap, by rw [hRSq3, hD]⟩
  have hScaledTauBound := cm_discriminant_bound_of_field hW A B hA hU F' hFPrime ((a : ℂ) * τ) b (a * c) hInUpper hq' hj hsq
  rw [hD] at hScaledTauBound
  have hbd' : ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ ModularUnlikelyIntersections.G.hTwoLeX2 A B (Module.finrank ℚ F) 15 :=
    le_trans hScaledTauBound (ModularUnlikelyIntersections.G.Bounds20.fourth_pow_le_auxiliary_bound (by linarith) B hFPrimeSpec (by norm_num))
  refine ⟨⟨τ, a, b, c, ha.ne', hq, rfl, hbd'⟩, ?_⟩
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := ModularUnlikelyIntersections.J.isogeny_arithmetic_facts_spec.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := ModularUnlikelyIntersections.J.isogeny_arithmetic_facts_spec.2.1.1 (ModularUnlikelyIntersections.J.cmMatrix a b c κ) τ τ hτ hM
  rw [ModularUnlikelyIntersections.J.IsogenyArithmetic.entryGcd_eq_one_of_primitive hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [jComplex_coe] at hrel
  set g := (ModularUnlikelyIntersections.J.cmMatrix a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have hToNatCast : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [hToNatCast]
  have hgLeDisc : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans hgLeDisc hbd'

end

end EffectiveZilberPink.CMHeightBounds

namespace EffectiveZilberPink.CMHeightBounds

noncomputable section

theorem bounded_cm_disc_mono {X Y : ℝ} {x : ℂ} (h : EffectiveZilberPink.HasBoundedCMDisc X x) (hXY : X ≤ Y) : EffectiveZilberPink.HasBoundedCMDisc Y x := by
  obtain ⟨τ, a, b, c, ha, hq, hx, hb⟩ := h
  exact ⟨τ, a, b, c, ha, hq, hx, hb.trans hXY⟩

open Polynomial IntermediateField ModularUnlikelyIntersections ModularUnlikelyIntersections.C in
theorem non_cm_isogeny_degree_bound (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : CyclicIsogenyBounds.UniformHeightInequality A B) (r : ℕ) (t : Fin r → ℂ)
    (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x y : ℂ) (N : ℕ) (hxa : IsAlgebraic (DescentData t) x)
    (hya : IsAlgebraic (DescentData t) y) (hdx : (minpoly (DescentData t) x).natDegree ≤ m)
    (hdy : (minpoly (DescentData t) y).natDegree ≤ m) (hNotAlg2 : ¬ IsCM2 x) (hRel24 : IsModularRelated N x y) :
    (N : ℝ) ≤ (2 * A * m) ^ EffectiveZilberPink.ackermannBound2 B := by
  classical
  have hDerivedInput : mulSpec := cm_degree_finite_of_level_bound ModularUnlikelyIntersections.G.uniform_level_bound_holds2
  have hAuxInput : FieldEmbeddingTransfer := field_embedding_transfer4
  have hMainInput : DiagonalAbsoluteValueEstimates := diagonal_absolute_value_estimates2
  have hFurtherInput : hG7 := galois_inputs_hold
  have hGInput : ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant := ModularUnlikelyIntersections.G.hecke_relation_galois_equivariant
  have hJInput : ModularUnlikelyIntersections.J.CMIffSelfIsogeny := ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec
  have hfin := hDerivedInput A B hA hU m
  let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
  have hbx : aeval x b ≠ 0 := by
    simp only [b, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro c' hc' h0
    rw [Set.Finite.mem_toFinset] at hc'
    exact hNotAlg2 (Reduction17.cm_of_conjugate_of_cm hFurtherInput hGInput hJInput c' x hc'.1 (Reduction17.isIntegral_of_mem_algebraicClosure c' hc'.2.1) h0)
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd hRel24 (not_isModularRelated_zero _ _)
    · exact h0
  obtain ⟨q, Ψ, hΨ⟩ := hAuxInput N hN
  have hxy := (hΨ x y).1 hRel24
  obtain ⟨a, x', y', hXCoord, hYCoord, hACond, hP⟩ := hMainInput r t ht m x y hxa hya hdx hdy b hbx
  have hPairCondition : IsModularRelated N (x' : ℂ) (y' : ℂ) := by
    refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
    have h1 := hP (Reduction17.bivariateToMvPolynomial (Ψ j)) (by
      rw [Reduction17.aeval_bivariate_eq_eval_eval]
      simpa using hxy j)
    rw [Reduction17.aeval_bivariate_eq_eval_eval] at h1
    simpa using h1
  have hXNotSpecial : ¬ IsCM2 (x' : ℂ) := by
    intro map6
    apply hXCoord
    simp only [b, map_prod]
    refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
    rw [Set.Finite.mem_toFinset]
    exact ⟨map6, x'.2, hYCoord⟩
  have hix := Reduction17.isIntegral_of_mem_algebraicClosure (x' : ℂ) x'.2
  have hYIntegral := Reduction17.isIntegral_of_mem_algebraicClosure (y' : ℂ) y'.2
  have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
  have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional hYIntegral
  have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
  have hbound := ModularUnlikelyIntersections.G.isogeny_degree_bound_statement A B hA hU (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) hXNotSpecial hPairCondition
  have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
    refine (finrank_sup_le _ _).trans ?_
    rw [adjoin.finrank hix, adjoin.finrank hYIntegral]
    exact Nat.mul_le_mul hYCoord hACond
  have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
  exact hbound.trans (bound_constant_le_pow hA B _ m hpos hfr)

open Polynomial IntermediateField ModularUnlikelyIntersections ModularUnlikelyIntersections.C in
theorem genericFiberMap (hW : EffectiveZilberPink.generatedLieSubmodule) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : CyclicIsogenyBounds.UniformHeightInequality A B) (r : ℕ)
    (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x : ℂ)
    (hdx : (minpoly (DescentData t) x).natDegree ≤ m) (map6 : IsCM2 x) :
    EffectiveZilberPink.HasBoundedCMDisc ((2 * A * m) ^ EffectiveZilberPink.ackermannBound2 B) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ EffectiveZilberPink.ackermannBound2 B ∧ IsModularRelated N x x := by
  obtain ⟨minPoly, hMinPolyNeZero, hm0⟩ := (ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec x).1 map6
  have hXAlgebraic : x ∈ algebraicClosure ℚ ℂ := modular_result minPoly hMinPolyNeZero x hm0
  have hXBound := degree_descends_of_specialization diagonal_absolute_value_estimates2 r t ht m x hXAlgebraic hdx
  have hix := Reduction17.isIntegral_of_mem_algebraicClosure x hXAlgebraic
  have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
  obtain ⟨hC, N, hN2, hNBound2, hmN⟩ := cm_point_bounded_disc_and_isogeny hW A B hA hU ℚ⟮x⟯ hfd x (mem_adjoin_simple_self ℚ x) map6
  have hasDerivAt_weighted_term : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
  have hX := two_le_x_bound_le_pow hA B (Module.finrank ℚ ℚ⟮x⟯) m (by rw [adjoin.finrank hix]; exact hasDerivAt_weighted_term)
    (by rw [adjoin.finrank hix]; exact hXBound)
  exact ⟨bounded_cm_disc_mono hC hX, N, hN2, hNBound2.trans hX, hmN⟩

end

end EffectiveZilberPink.CMHeightBounds

namespace EffectiveZilberPink

theorem cm_height_bounds_proof (hW : generatedLieSubmodule) : CMHeightBounds := by
  intro A B hA hU r t ht m
  refine ⟨fun x y N hxa hya hdx hdy hNotAlg2 hRel24 =>
    EffectiveZilberPink.CMHeightBounds.non_cm_isogeny_degree_bound A B hA hU r t ht m x y N hxa hya hdx hdy hNotAlg2 hRel24, ?_⟩
  intro x _ hdx map6
  exact EffectiveZilberPink.CMHeightBounds.genericFiberMap hW A B hA hU r t ht m x hdx map6

end EffectiveZilberPink
