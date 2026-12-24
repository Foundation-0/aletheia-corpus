/- Reading edition
Uses exponential domination of powers to derive logarithmic lower bounds, a power bound
for log J and the required growth conditions from an explicit threshold.
-/

import P.Arithmetic.L.LimitEstimatesAndPrimeSystemRequirementsPart2

noncomputable section
namespace ArithmeticCore.E.Setup2

theorem sq_le_exp_of_nonneg (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ Real.exp u := by
  have h1 : u ≤ Real.exp (u / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := u / 2) (by linarith)
    nlinarith [sq_nonneg (u - 2)]
  have h2 : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [h2]
  exact pow_le_pow_left₀ hu h1 2

theorem pow_le_exp_of_sq_le (t : ℝ) (K : ℕ) (hK : (K : ℝ) ^ 2 ≤ t) : t ^ K ≤ Real.exp t := by
  have hTNonneg : 0 ≤ t := le_trans (sq_nonneg _) hK
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · rw [h0, pow_zero]
    exact Real.one_le_exp hTNonneg
  · have hk : (1 : ℝ) ≤ K := by exact_mod_cast hpos
    have hKRealPos : (0 : ℝ) < K := by linarith
    have hku : (K : ℝ) * (t / K) = t := by field_simp
    have hu : (K : ℝ) ≤ t / K := by
      rw [le_div_iff₀ hKRealPos]; nlinarith
    have hu0 : 0 ≤ t / K := by linarith
    calc t ^ K = ((K : ℝ) * (t / K)) ^ K := by rw [hku]
      _ ≤ ((t / K) ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by nlinarith) K
      _ ≤ (Real.exp (t / K)) ^ K := pow_le_pow_left₀ (by positivity) (sq_le_exp_of_nonneg _ hu0) K
      _ = Real.exp t := by rw [← Real.exp_nat_mul, hku]

theorem one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

theorem growth_bounds_of_scale_threshold : growthBoundsFromScaleThreshold := by
  intro M n J hJBound
  have hThreePowLeJ : (3 : ℝ) ^ combinedGrowthBound M n ≤ J := by
    have h := hJBound
    unfold LatticeExpr at h
    push_cast at h
    exact h
  have hJPos : 0 < J := lt_of_lt_of_le (by positivity) hThreePowLeJ
  have hParamAux := one_le_log_three
  have hExponentCast : (combinedGrowthBound M n : ℝ) = (combinedParameterBound M n : ℝ) ^ 2 + 10 ^ 6 * ((hWMeasurable M n : ℝ) + 1) ^ 3 + (parameterProductMaximum M n : ℝ)
      + 11 * (n : ℝ) + 20 + 10 ^ 30 := by
    simp only [combinedGrowthBound]; push_cast; ring
  have hExponentLeLogJ : (combinedGrowthBound M n : ℝ) ≤ Real.log J := by
    have h1 : Real.log ((3 : ℝ) ^ combinedGrowthBound M n) ≤ Real.log J := Real.log_le_log (by positivity) hThreePowLeJ
    rw [Real.log_pow] at h1
    have : (0 : ℝ) ≤ combinedGrowthBound M n := Nat.cast_nonneg _
    nlinarith
  have hJt : J = Real.exp (Real.log J) := (Real.exp_log hJPos).symm
  have hK2 : (0 : ℝ) ≤ (combinedParameterBound M n : ℝ) ^ 2 := by positivity
  have hCubicTermNonneg : (0 : ℝ) ≤ 10 ^ 6 * ((hWMeasurable M n : ℝ) + 1) ^ 3 := by positivity
  have hProductMaxNonneg : (0 : ℝ) ≤ (parameterProductMaximum M n : ℝ) := Nat.cast_nonneg _
  have hNRealNonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hThresholdLeLogJ : tThreshold ≤ Real.log J := by unfold tThreshold; linarith
  have hTenPowThirtyLeLogJ : (10 : ℝ) ^ 30 ≤ Real.log J := hThresholdLeLogJ
  have hOneLeLogJ : (1 : ℝ) ≤ Real.log J := by linarith
  have hLogPowLeJ : Real.log J ^ combinedParameterBound M n ≤ J := by
    rw [hJt, Real.log_exp]
    exact pow_le_exp_of_sq_le _ _ (by linarith)
  have hmono : ∀ a : ℕ, a ≤ combinedParameterBound M n → Real.log J ^ a ≤ J := fun a ha =>
    le_trans (pow_le_pow_right₀ hOneLeLogJ ha) hLogPowLeJ
  have hbc : exponentialParameterOffset M n * hEq7 n ≤ combinedParameterBound M n := by unfold combinedParameterBound; omega
  have hCK : parameterProductMaximum M n ≤ combinedParameterBound M n := by unfold combinedParameterBound; omega
  have hCombinedParamLower : 10 * (exponentialParameterOffset M n + 30) ≤ combinedParameterBound M n := by unfold combinedParameterBound; omega
  refine ⟨hThresholdLeLogJ, by linarith, hmono _ hbc, fun c₀ hc₀ => ?_⟩
  have hTwentyLeJ : (20 : ℝ) ≤ J := by
    have := Real.add_one_le_exp (Real.log J)
    rw [← hJt] at this
    linarith
  have hb20 : 20 ≤ exponentialParameterOffset M n := by
    have h1 : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 10 ≤ hWMeasurable M n := le_trans (le_max_right n 10) (le_max_left _ _)
    unfold exponentialParameterOffset; omega
  have hMLeBaseMax : (M : ℝ) ≤ (hWMeasurable M n : ℝ) := by exact_mod_cast le_max_right (max n 10) M
  have hx0 : (0 : ℝ) ≤ (hWMeasurable M n : ℝ) := Nat.cast_nonneg _
  have hBaseMaxLeCubic : (hWMeasurable M n : ℝ) ≤ 10 ^ 6 * ((hWMeasurable M n : ℝ) + 1) ^ 3 := by
    nlinarith [pow_nonneg hx0 3, sq_nonneg (hWMeasurable M n : ℝ)]
  have hLogJLeSq : Real.log J ≤ Real.log J ^ 2 := by nlinarith
  exact ⟨le_rfl, hTwentyLeJ, hb20, ⟨by linarith, by linarith, by linarith⟩, hmono _ hCK, hmono _ hCombinedParamLower⟩

end ArithmeticCore.E.Setup2
