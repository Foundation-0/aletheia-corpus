import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement

noncomputable section
namespace AbcNumberFields.E.ScaleData

theorem sq_le_exp_of_nonneg (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ Real.exp u := by
  have h1 : u ≤ Real.exp (u / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := u / 2) (by linarith)
    nlinarith [sq_nonneg (u - 2)]
  have h2 : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [h2]
  exact pow_le_pow_left₀ hu h1 2

theorem pow_le_exp_of_sq_le (t : ℝ) (K : ℕ) (hK : (K : ℝ) ^ 2 ≤ t) : t ^ K ≤ Real.exp t := by
  have ht0 : 0 ≤ t := le_trans (sq_nonneg _) hK
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · rw [h0, pow_zero]
    exact Real.one_le_exp ht0
  · have hk : (1 : ℝ) ≤ K := by exact_mod_cast hpos
    have hk0 : (0 : ℝ) < K := by linarith
    have hku : (K : ℝ) * (t / K) = t := by field_simp
    have hu : (K : ℝ) ≤ t / K := by
      rw [le_div_iff₀ hk0]; nlinarith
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

theorem setupArithmetic_holds : SetupArithmetic := by
  intro M n J hJ
  have hR3 : (3 : ℝ) ^ ScaleNatParameter M n ≤ J := by
    have h := hJ
    unfold AuxiliaryScaleConstant at h
    push_cast at h
    exact h
  have hJpos : 0 < J := lt_of_lt_of_le (by positivity) hR3
  have hlog3 := one_le_log_three
  have hRdef : (ScaleNatParameter M n : ℝ) = (ExponentBound₂ M n : ℝ) ^ 2 + 10 ^ 6 * ((mW M n : ℝ) + 1) ^ 3 + (ScaleConstant₂ M n : ℝ)
      + 11 * (n : ℝ) + 20 + 10 ^ 30 := by
    simp only [ScaleNatParameter]; push_cast; ring
  have htR : (ScaleNatParameter M n : ℝ) ≤ Real.log J := by
    have h1 : Real.log ((3 : ℝ) ^ ScaleNatParameter M n) ≤ Real.log J := Real.log_le_log (by positivity) hR3
    rw [Real.log_pow] at h1
    have : (0 : ℝ) ≤ ScaleNatParameter M n := Nat.cast_nonneg _
    nlinarith
  have hJt : J = Real.exp (Real.log J) := (Real.exp_log hJpos).symm
  have hK2 : (0 : ℝ) ≤ (ExponentBound₂ M n : ℝ) ^ 2 := by positivity
  have hm3 : (0 : ℝ) ≤ 10 ^ 6 * ((mW M n : ℝ) + 1) ^ 3 := by positivity
  have hC0 : (0 : ℝ) ≤ (ScaleConstant₂ M n : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hT0 : T0 ≤ Real.log J := by unfold T0; linarith
  have hT0' : (10 : ℝ) ^ 30 ≤ Real.log J := hT0
  have ht1 : (1 : ℝ) ≤ Real.log J := by linarith
  have hexpK : Real.log J ^ ExponentBound₂ M n ≤ J := by
    rw [hJt, Real.log_exp]
    exact pow_le_exp_of_sq_le _ _ (by linarith)
  have hmono : ∀ a : ℕ, a ≤ ExponentBound₂ M n → Real.log J ^ a ≤ J := fun a ha =>
    le_trans (pow_le_pow_right₀ ht1 ha) hexpK
  have hbc : bW M n * cW n ≤ ExponentBound₂ M n := by unfold ExponentBound₂; omega
  have hCK : ScaleConstant₂ M n ≤ ExponentBound₂ M n := by unfold ExponentBound₂; omega
  have hbK : 10 * (bW M n + 30) ≤ ExponentBound₂ M n := by unfold ExponentBound₂; omega
  refine ⟨hT0, by linarith, hmono _ hbc, fun c₀ hc₀ => ?_⟩
  have hJ20 : (20 : ℝ) ≤ J := by
    have := Real.add_one_le_exp (Real.log J)
    rw [← hJt] at this
    linarith
  have hb20 : 20 ≤ bW M n := by
    have h1 : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 10 ≤ mW M n := le_trans (le_max_right n 10) (le_max_left _ _)
    unfold bW; omega
  have hMm : (M : ℝ) ≤ (mW M n : ℝ) := by exact_mod_cast le_max_right (max n 10) M
  have hx0 : (0 : ℝ) ≤ (mW M n : ℝ) := Nat.cast_nonneg _
  have hmx : (mW M n : ℝ) ≤ 10 ^ 6 * ((mW M n : ℝ) + 1) ^ 3 := by
    nlinarith [pow_nonneg hx0 3, sq_nonneg (mW M n : ℝ)]
  have htt : Real.log J ≤ Real.log J ^ 2 := by nlinarith
  exact ⟨le_rfl, hJ20, hb20, ⟨by linarith, by linarith, by linarith⟩, hmono _ hCK, hmono _ hbK⟩

end AbcNumberFields.E.ScaleData
