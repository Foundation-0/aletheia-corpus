import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses

noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded

open NumberField Module

private theorem rpow_div_twenty {J : ℝ} (hJ : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJ]
  congr 1
  ring

private theorem spanning_r_le_digits (F : Type) [Field F] [NumberField F] (Ω : Spanning F) :
    Ω.r ≤ digits F := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Ω.r ≤ 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by
    calc 2 ^ Ω.r ≤ 4 * finrank ℚ F := Ω.card
      _ ≤ 4 * 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

theorem preBoundsOf : PreBoundsOf := by
  intro A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨hc₀, -, -, hlam, -, hRm, hDm, hη⟩ := h.above.eq
  have hb : 20 ≤ b := h.big.b_ge
  have htn : 11 * (n : ℝ) + 20 ≤ t := h.big.t_ge.2.1
  have ht20 : (20 : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hJ20 : (20 : ℝ) ≤ J := h.big.J_ge
  have hJ0 : (0 : ℝ) < J := by linarith
  have hp : t ^ (10 * (b + 30)) ≤ J := h.big.pow_b
  have hlamR : (S.lam : ℝ) = (S₀.lam : ℝ) := by rw [hlam]
  have hl1 : t ^ b ≤ (S.lam : ℝ) := by rw [hlamR, h.num.lam]; exact Nat.le_ceil _
  have hl2 : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [hlamR, h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    nlinarith [one_le_pow₀ (n := b) ht1]
  set c : ℝ := J ^ (1 / 20 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hpow (k : ℕ) (e : ℝ) (he : e = (k : ℝ) / 20) : J ^ e = c ^ k := by
    rw [he, rpow_div_twenty hJ0.le]
  have hJc : J = c ^ 20 := by
    rw [← hpow 20 1 (by norm_num), Real.rpow_one]
  have hx : t ^ (b + 30) ≤ c ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (c ^ 2) ^ 10 :=
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ J := hp
        _ = (c ^ 2) ^ 10 := by rw [hJc]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have hc2 : 4000 ≤ c ^ 2 := by
    have h3 : (20 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht20 3
    have h4 : t ^ 3 ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1 (by omega)
    linarith
  have hc1 : 2 ≤ c := by nlinarith
  have hRmle : (S.Rm : ℝ) ≤ c ^ 5 := by
    rw [hRm, h.num.Rm, ← hpow 5 (1 / 4) (by norm_num)]
    exact Nat.floor_le (by positivity)
  have hRmge : c ^ 4 ≤ (S.Rm : ℝ) := by
    have hf := Nat.lt_floor_add_one (c ^ 5)
    rw [← hpow 5 (1 / 4) (by norm_num), ← h.num.Rm, ← hRm, hpow 5 (1 / 4) (by norm_num)] at hf
    have h4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith)
    have e : c ^ 5 = c ^ 4 * c := pow_succ c 4
    nlinarith
  have hmg : S.mg ≤ c ^ 12 := by
    have hsq : (S.Rm : ℝ) ^ 2 ≤ (c ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hRmle 2
    have e : c ^ 12 = (c ^ 5) ^ 2 * c ^ 2 := by ring
    rw [Window.mg, hc₀, e]
    nlinarith [mul_le_mul_of_nonneg_left hc2 (by positivity : (0 : ℝ) ≤ (c ^ 5) ^ 2)]
  have hmg0 : 0 ≤ S.mg := by rw [Window.mg, hc₀]; positivity
  have hmgJ : S.mg ≤ J ^ 3 := by
    rw [hJc, ← pow_mul]
    exact hmg.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hRmJ : (S.Rm : ℝ) ≤ J := by
    rw [hJc]; exact hRmle.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn : 0 < n := h.par.Q_ge.2.1
  have hcount (r : ℕ) (hr : r ≤ 40 * n * digits A.F) : Q ^ 100 * V * (r + 1) ≤ U := by
    have h1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow n (p + 1) (Nat.succ_pos p)
    have h2 : r + 1 ≤ (r + 1) ^ n := Nat.le_self_pow hn.ne' _
    calc Q ^ 100 * V * (r + 1) = Q ^ 100 * V * (1 * (r + 1)) := by ring
      _ ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ ≤ U := h.par.count r hr
  have hQV : 1 ≤ Q ^ 100 * V :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by have := h.par.Q_ge.1; omega))
      (by have := h.par.Q_ge.2.2.2.1; omega))
  refine ⟨(pow_le_pow_right₀ ht1 hb).trans hl1, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    htn⟩
  ·
    rw [hpow 2 (1 / 10) (by norm_num)]
    have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 :=
      mul_le_mul_of_nonneg_right hl2 (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  ·
    have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log hJ0).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.big.log_le
    rw [Real.exp_neg]
    exact inv_anti₀ hJ0 hle
  ·
    simpa using hcount 0 (Nat.zero_le _)
  ·
    calc G.r + 1 ≤ Q ^ 100 * V * (G.r + 1) := Nat.le_mul_of_pos_left _ hQV
      _ ≤ U := hcount G.r G.r_le
  ·
    exact (spanning_r_le_digits A.F Ω).trans h.par.degree.1
  ·
    rw [hpow 12 (3 / 5) (by norm_num)]
    exact hmg
  ·
    rw [Window.lost, hDm, hη, h.num.Dm, h.num.η]
    positivity
  ·
    rw [Window.lost, hDm, hη, h.num.Dm, h.num.η, inv_pow, div_inv_eq_mul]
    have e : 24 * J ^ 5 = 12 * (J ^ 3 + J ^ 3) * J ^ 2 := by ring
    rw [e]
    gcongr
  ·
    rw [Window.tr, hη, h.num.η]
    have ht3 : 8 * t ^ 2 ≤ J := by
      have h3 : t ^ 3 ≤ J := (pow_le_pow_right₀ ht1 (by omega)).trans hp
      have e : t ^ 3 = t ^ 2 * t := pow_succ t 2
      nlinarith [mul_le_mul_of_nonneg_left ht20 (by positivity : (0 : ℝ) ≤ t ^ 2)]
    have h' : 8 * (S.Rm : ℝ) * J⁻¹ ^ 2 ≤ (1 / t) ^ 2 :=
      calc 8 * (S.Rm : ℝ) * J⁻¹ ^ 2 ≤ 8 * J * J⁻¹ ^ 2 := by gcongr
        _ = 8 / J := by field_simp
        _ ≤ (1 / t) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ hJ0 (by positivity)]
          linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t)]
    exact Real.sqrt_le_sqrt h'
  ·
    have h1 := h.above.card
    have h2 := h.num.card
    have h3 : logRootDisc A.F ≤ J := by
      obtain ⟨hdiff, hfl, hsum⟩ := h.par.size.2
      have hflag : 0 ≤ flagLoss A.F n := by unfold flagLoss; positivity
      have hQ : (1 : ℝ) ≤ (Q : ℝ) ^ 100 :=
        one_le_pow₀ (by exact_mod_cast (by have := h.par.Q_ge.1; omega : 1 ≤ Q))
      by_cases hs : 0 ≤ differentSize A.F + fieldLoss A.F + flagLoss A.F n
      · nlinarith
      · linarith
    have hJ8 : J ≤ J ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have e : J ^ 9 = J ^ 8 * J := pow_succ J 8
    nlinarith [mul_le_mul_of_nonneg_left hJ20 (by positivity : (0 : ℝ) ≤ J ^ 8)]
  ·
    rw [hpow 4 (1 / 5) (by norm_num)]
    exact hRmge
  ·
    rw [hpow 5 (1 / 4) (by norm_num)]
    exact hRmle

end AbcNumberFields.DegreeFree.Layer.Bounded
