import AbcConjecture.NumberFields.Effective.LinearLifts.Statement

noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcNumberFields.LiftsT (LiftLevelAtScale tt er slope)

private theorem err_le {R x u e r : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) (he : e ≤ u) (hr : r ≤ R - 1) : e + r * ((5 * x - 4) * u + 4 * u) ≤ (5 * (R * x) - 4) * u := by
  have h₁ : r * (5 * x * u) ≤ (R - 1) * (5 * x * u) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hu)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hu]

private theorem height_le {R x L r : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) (hr : r ≤ R - 1) :
    L + r * ((2 * x - 1) * L + L) ≤ (2 * (R * x) - 1) * L := by
  have h₁ : r * (2 * x * L) ≤ (R - 1) * (2 * x * L) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hL)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hL]

private theorem two_mul_le_depth {J Δ : ℝ} (hJ : 1 ≤ J) (hΔ : 1 ≤ 30 * Δ) :
    2 * J ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by
  have hlog : 0 ≤ Real.log J := Real.log_nonneg hJ
  have hN : 2 * Real.log J + 2 ≤ ⌊2 * Real.log J + 3⌋₊ := by
    linarith [Nat.lt_floor_add_one (2 * Real.log J + 3)]
  have half : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have hpow : (1 : ℝ) ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := one_le_pow₀ (by norm_num)
  calc 2 * J ≤ Real.exp 1 * J := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp (Real.log J + 1) := by rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (⌊2 * Real.log J + 3⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by rw [Real.exp_nat_mul]; gcongr
    _ ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := le_mul_of_one_le_left (by positivity) hΔ

private theorem scale_facts [K : LiftLevelAtScale] {n : ℕ} [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd ((10 : ℕ) : ℝ)]
    {s : Sc} (hs : LiftLevelAtScale.IsScaleAtFixedLevel s) : 16 ≤ tt s ∧ tt s ≤ s.lam ∧ 20 ≤ s.Del n 10 ∧ 0 ≤ slope s ∧
      slope s ≤ s.lam ∧ s.lam ^ 219 + slope s * (n * (s.Del n 10 + 1)) ≤ s.lam ^ 256 ∧ (n : ℝ) ≤ s.lam ∧
      s.lam ^ 530 ≤ s.J := by
  have ht := AbcNumberFields.LiftsT.eventually_adm.1 (AbcNumberFields.LiftsT.ev_t 16 (AbcNumberFields.LiftsT.T_num (by norm_num))) s hs
  obtain ⟨ht2, htl, -⟩ := AbcNumberFields.LiftsT.eventually_adm.1 AbcNumberFields.LiftsT.ev_pos s hs
  obtain ⟨hΔ, hΔt, -⟩ := AbcNumberFields.LiftsT.eventually_adm.1 (AbcNumberFields.LiftsT.ev_Del n (C₀ := 10) (by norm_num)) s hs
  obtain ⟨σ₀, σ⟩ := AbcNumberFields.LiftsT.eventually_adm.1 AbcNumberFields.LiftsT.ev_slope s hs
  change 0 ≤ slope s at σ₀
  change slope s ≤ s.lam at σ
  have hn := AbcNumberFields.LiftsT.eventually_adm.1 (AbcNumberFields.LiftsT.ev_lam _ 1 (AbcNumberFields.LiftsT.T_nN n 10)
    (AbcNumberFields.LiftsT.lv (by intro _ _; omega))) s hs
  have hT := AbcNumberFields.LiftsT.T_n1 n
  have hl : 2 ≤ s.lam := by linarith
  have hnΔ : (n : ℝ) * (s.Del n 10 + 1) ≤ s.lam := by
    refine le_trans ?_ hn
    push_cast at hΔt ⊢
    rw [pow_one]
    have h₀ : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hΔt h₀]
  have h₂ : s.lam ^ 2 ≤ s.lam ^ 219 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃ : 2 * s.lam ^ 219 ≤ s.lam ^ 256 := by
    calc 2 * s.lam ^ 219 ≤ s.lam * s.lam ^ 219 := by gcongr
      _ = s.lam ^ 220 := by ring
      _ ≤ s.lam ^ 256 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨ht, htl, hΔ, σ₀, σ, ?_, by linarith [hs.1], hs.pow_lam K.beta_lower_bound⟩
  have := mul_le_mul σ hnΔ (by positivity) (by linarith)
  nlinarith [sq s.lam]

private theorem height_le_half {J lam σ n i w h : ℝ} (hl : 2 ≤ lam) (hJ : lam ^ 530 ≤ J)
    (hσ : σ ≤ lam) (hn : n ≤ lam) (hi₀ : 0 ≤ i) (hi : i ≤ n) (hw₀ : 0 ≤ w) (hw : w ≤ 2 * J)
    (hh : h ≤ lam ^ 257) : σ * i * w + h ≤ J ^ 2 / 2 := by
  have hlam : 4 * lam ^ 258 ≤ J := by
    calc 4 * lam ^ 258 ≤ lam ^ 272 * lam ^ 258 := by
          gcongr
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ lam ^ 2 := by gcongr
            _ ≤ lam ^ 272 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = lam ^ 530 := by ring
      _ ≤ J := hJ
  have h₁ : σ * i * w ≤ lam * lam * (2 * J) := by
    gcongr
    linarith
  have h₂ : 2 * lam ^ 2 ≤ lam ^ 258 := by
    calc 2 * lam ^ 2 ≤ lam ^ 256 * lam ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ lam ^ 1 by simpa using hl).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = lam ^ 258 := by ring
  have h₃ : lam ^ 257 ≤ lam ^ 258 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₄ : 0 ≤ lam ^ 258 := by positivity
  have hJ1 : 1 ≤ J := le_trans (by nlinarith) hlam
  nlinarith [mul_le_mul_of_nonneg_left hlam (show 0 ≤ J by linarith)]

theorem allSizesOf : AllSizesOf := by
  intro least dbl K A d C n s _ _ _ 𝒮 hA adm hF hR
  have hs := adm.ok
  obtain ⟨ht, htl, hΔ, σ₀, σ, hσ, hnl, hJl⟩ := scale_facts (n := n) hs
  have wide : Wide n s := ⟨adm.order, by have := adm.exponent; omega, hs⟩
  have hl : 2 ≤ s.lam := by linarith
  have hJ : 1 ≤ s.J := le_trans (one_le_pow₀ (by linarith)) hJl
  set L := s.lam ^ 256 with hL
  have hL₀ : 0 ≤ L := by positivity
  set R := 2 * Real.log s.J + 4
  have hR1 : 1 ≤ R := by linarith [Real.log_nonneg hJ]
  set N := ⌊2 * Real.log s.J + 3⌋₊
  have hNR : (N : ℝ) ≤ R - 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.log s.J + 3 by linarith [Real.log_nonneg hJ])
    linarith
  set u := unitErr (tt s) with hu
  set v := √(tt s) with hv
  have hv4 : 4 ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have hvv : v * v = tt s := Real.mul_self_sqrt (by linarith)
  have hv0 : 0 < v := by linarith
  have hu₀ : 0 ≤ u := by
    rw [hu, unitErr, ← hv]
    exact div_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) _) hv0.le
  have her5 : er s 5 = v * u := by
    rw [hu, unitErr, er, ← hv]
    field_simp
  have her6 : 2 * er s 6 ≤ u := by
    have h6 : er s 6 = er s 5 * (v⁻¹ * v⁻¹) := by
      rw [er, er, ← hvv]
      ring
    have h5 : u = er s 5 * v⁻¹ := by rw [her5]; field_simp
    have hb : v⁻¹ ≤ 1 / 4 := by rw [← one_div]; gcongr
    have hb₀ : 0 ≤ v⁻¹ := by positivity
    have he₀ : 0 ≤ er s 5 := by rw [er]; positivity
    rw [h6, h5]
    nlinarith [mul_nonneg (mul_nonneg he₀ hb₀) (show 0 ≤ 1 - 2 * v⁻¹ by linarith)]
  have her6₀ : 0 ≤ er s 6 := by rw [er]; positivity
  have hpow : ∀ i ≤ n, 5 * R ^ i * u ≤ er s 5 := fun i hi => by
    rw [her5]
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    nlinarith [mul_le_mul_of_nonneg_right h₁ hu₀]
  have hheight : ∀ i ≤ n, 2 * R ^ i * L ≤ s.lam ^ 257 := fun i hi => by
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    have h₃ : v ≤ tt s := by nlinarith
    have : 2 * R ^ i ≤ s.lam := by linarith
    calc 2 * R ^ i * L ≤ s.lam * L := by gcongr
      _ = s.lam ^ 257 := by rw [hL]; ring
  have half : ∀ (i w h : ℝ), 0 ≤ i → i ≤ n → 0 ≤ w → w ≤ 2 * s.J → h ≤ s.lam ^ 257 →
      slope s * i * w + h ≤ s.J ^ 2 / 2 := fun i w h hi₀ hi hw₀ hw hh =>
    height_le_half hl hJl σ hnl hi₀ hi hw₀ hw hh
  have main : ∀ j ≤ n, ∀ z : ℝ, 10 * s.Del n 10 ≤ z → z ≤ 2 * s.J →
      AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G j) z ((5 * R ^ j - 4) * u) (slope s * j * z + (2 * R ^ j - 1) * L) := by
    intro j
    induction j with
    | zero =>
      intro _ z hz₁ hz₂
      have h0 := AbcNumberFields.LiftsT.eventually_adm.1 (AbcNumberFields.LiftsT.sizedLifts_zero (n := n) hA le_rfl 2 6) s hs 𝒮 z hz₁ hz₂
      refine AbcNumberFields.LiftsT.atSize_mono h0 (by simp; linarith) ?_
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      linarith [one_le_pow₀ (M₀ := ℝ) (n := 256) (by linarith : (1 : ℝ) ≤ s.lam)]
    | succ j ih =>
      intro hj z hz₁ hz₂
      have hx : 1 ≤ R ^ j := one_le_pow₀ hR1
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      let P : ℕ → ℝ → ℝ → Prop := fun r _ w => AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) w
        (2 * er s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
        (slope s * ((j : ℝ) + 1) * w + L + r * ((2 * R ^ j - 1) * L + L))
      have hE : ∀ r : ℕ, r ≤ N → 2 * er s 6 + r * ((5 * R ^ j - 4) * u + 4 * u) ≤ (5 * R ^ (j + 1) - 4) * u :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact err_le hx hu₀ (by linarith) ((Nat.cast_le.2 hr).trans hNR)
      have hH : ∀ r : ℕ, r ≤ N → L + r * ((2 * R ^ j - 1) * L + L) ≤ (2 * R ^ (j + 1) - 1) * L :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact height_le hx hL₀ ((Nat.cast_le.2 hr).trans hNR)
      have base : ∀ (r : ℕ) (w : ℝ), 10 * s.Del n 10 ≤ w → w ≤ 30 * s.Del n 10 → P r 1 w := fun r w h₁ h₂ => by
        refine AbcNumberFields.LiftsT.atSize_mono (least 𝒮 hA adm hF (j + 1) hj w (by linarith) h₂) ?_ ?_
        · have : 0 ≤ (r : ℝ) * ((5 * R ^ j - 4) * u + 4 * u) :=
            mul_nonneg r.cast_nonneg (by nlinarith)
          linarith
        · have : 0 ≤ (r : ℝ) * ((2 * R ^ j - 1) * L + L) := mul_nonneg r.cast_nonneg (by nlinarith)
          have : 0 ≤ slope s * ((j : ℝ) + 1) * w := mul_nonneg (by positivity) (by linarith)
          linarith
      have step : ∀ r < N, ∀ (α w : ℝ), 30 * s.Del n 10 ≤ w → w ≤ 2 * s.J → 1 - r * 0 ≤ α → α ≤ 1 →
          P r α (w / 2 + s.Del n 10) → P (r + 1) (α - 0) w := fun r hr α w h₁ h₂ _ _ H => by
        obtain ⟨-, q₁, q₂⟩ := Double.log_floor_exp_half_bounds (show 0 ≤ w by linarith)
        have hr' : (r : ℝ) ≤ R - 1 := (Nat.cast_le.2 hr.le).trans hNR
        have H₂ := ih (by omega) (w - Real.log (floorExpHalf w)) (by linarith) (by linarith)
        have e₁ := hE r hr.le
        have d₁ := hH r hr.le
        have p₁ := hpow (j + 1) hj
        have p₀ := hpow j (by omega)
        have g₁ := hheight (j + 1) hj
        have g₀ := hheight j (by omega)
        have i₀ : (5 * R ^ j - 4) * u = 5 * R ^ j * u - 4 * u := by ring
        have i₁ : (5 * R ^ (j + 1) - 4) * u = 5 * R ^ (j + 1) * u - 4 * u := by ring
        have i₂ : (2 * R ^ j - 1) * L = 2 * R ^ j * L - L := by ring
        have i₃ : (2 * R ^ (j + 1) - 1) * L = 2 * R ^ (j + 1) * L - L := by ring
        have hε₂ : (5 * R ^ j - 4) * u ≤ er s 5 := by linarith
        have hD₁ : slope s * ((j : ℝ) + 1) * (w / 2 + s.Del n 10) + L + r * ((2 * R ^ j - 1) * L + L) ≤
            s.J ^ 2 / 2 := by
          have := half ((j : ℝ) + 1) (w / 2 + s.Del n 10) (L + r * ((2 * R ^ j - 1) * L + L)) (by positivity) hj'
            (by linarith) (by linarith) (by linarith)
          linarith
        have hD₂ := half j (w - Real.log (floorExpHalf w)) ((2 * R ^ j - 1) * L) j.cast_nonneg (by linarith) (by linarith)
          (by linarith) (by linarith)
        have D := dbl (j := j) 𝒮 w (2 * er s 6 + r * ((5 * R ^ j - 4) * u + 4 * u)) ((5 * R ^ j - 4) * u)
          (slope s * ((j : ℝ) + 1) * (w / 2 + s.Del n 10) + L + r * ((2 * R ^ j - 1) * L + L))
          (slope s * j * (w - Real.log (floorExpHalf w)) + (2 * R ^ j - 1) * L) hA wide hF (by omega) h₁ h₂
          (by linarith) hε₂ hD₁ hD₂ H H₂
        refine AbcNumberFields.LiftsT.atSize_mono D (le_of_eq (by push_cast; ring)) ?_
        have hsc := mul_le_mul_of_nonneg_left (Double.size_count (Δ := s.Del n 10) j.cast_nonneg hj'
          (by linarith) q₁ q₂) σ₀
        push_cast
        linear_combination hsc + hσ
      obtain ⟨α, -, -, HP⟩ := Double.depth_induction (P := P) (Z := 2 * s.J) (h := 0) (N := N) (by linarith) le_rfl
        base step N le_rfl z hz₁ hz₂ (hz₂.trans (two_mul_le_depth hJ (by linarith)))
      refine AbcNumberFields.LiftsT.atSize_mono HP (hE N le_rfl) ?_
      push_cast
      linarith [hH N le_rfl]
  exact main

end AbcNumberFields.E.LiftsS
