import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementRational

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta er)

private theorem wd_sub_le {η η' : ℝ} (h0 : 0 ≤ η) (hle : η ≤ η') (h1 : η' ≤ 1) :
    wd η' - wd η ≤ η' - η := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 4 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 4 := by linarith
  unfold wd
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) h0) (by linarith : (0 : ℝ) ≤ 4 - η'),
    mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1)]

private theorem wd_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : wd η ≤ η := by
  have h := wd_sub_le le_rfl h0 h1
  simpa [wd] using h

section Bounds
variable [K : LiftLevelAtScale] {n a : ℕ} {s : Sc}

private theorem le_tt [hn : LiftsT.Bd (n : ℝ)] (h : Admissible n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤ tt s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold LiftLevelAtScale.T
  gcongr

private theorem le_tt_lin [LiftsT.Bd (n : ℝ)] (h : Admissible n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤ tt s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith [le_tt h]

private theorem tt_le_J [LiftsT.Bd (n : ℝ)] (h : Admissible n a s) : tt s ≤ s.J := by
  have ht : 1 ≤ tt s := by linarith [le_tt_lin h, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hal : K.al ≠ 0 := by have := h.exponent; omega
  have hl : tt s ≤ s.lam := (le_self_pow₀ ht hal).trans h.ok.2.1
  have hbe : K.be ≠ 0 := by have := K.beta_lower_bound; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)

private theorem amplification_coe (h : 0 ≤ tt s) : (amp n a s : ℝ) = 8 * n * tt s ^ (2 * a) :=
  Real.coe_toNNReal _ (by positivity)

omit K in
private theorem sz_step (hJ : 6 ≤ s.J) (k : ℕ) : 2 * (s.sz n 10 k : ℝ) * s.J ^ 45 ≤ s.sz n 10 (k + 1) := by
  simp only [Sc.sz]
  push_cast
  have hJ1 : 1 ≤ s.J := by linarith
  have hB : s.J ^ 60 ≤ (s.base n 10 : ℝ) := by
    refine (pow_le_pow_right₀ hJ1 (show 60 ≤ (n + 4) * 10 + 20 by omega)).trans ?_
    simp only [Sc.base]
    exact Nat.le_ceil _
  have hX : 1 ≤ (s.base n 10 : ℝ) ^ k := one_le_pow₀ ((one_le_pow₀ hJ1).trans hB)
  have hY : 0 ≤ s.J ^ 45 := by positivity
  have h25 : 6 ≤ s.J ^ 15 := hJ.trans (le_self_pow₀ hJ1 (by norm_num))
  have h1 : 6 * ((s.base n 10 : ℝ) ^ k * s.J ^ 45) ≤ (s.base n 10 : ℝ) ^ k * s.base n 10 := by
    have : s.J ^ 60 = s.J ^ 45 * s.J ^ 15 := by rw [← pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (s.base n 10 : ℝ) ^ k),
      mul_le_mul_of_nonneg_left h25 (mul_nonneg (by linarith : (0 : ℝ) ≤ (s.base n 10 : ℝ) ^ k) hY)]
  have h2 : s.J ^ 45 ≤ (s.base n 10 : ℝ) ^ k * s.J ^ 45 := by nlinarith
  calc 2 * ((s.base n 10 : ℝ) ^ k + 2) * s.J ^ 45 = 2 * ((s.base n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
    _ ≤ (s.base n 10 : ℝ) ^ k * s.base n 10 := by linarith
    _ ≤ (s.base n 10 : ℝ) ^ (k + 1) + 2 := by rw [pow_succ]; linarith

omit K in
private theorem size_le (hJ : 3 ≤ s.J) :
    (size n s 0 : ℝ) ≤ s.J ^ ((10 * n + 61) * (3 * n + 51) + 1) := by
  have hJ1 : 1 ≤ s.J := by linarith
  simp only [size, Sc.sz, Nat.sub_zero]
  push_cast
  have hb : (s.base n 10 : ℝ) ≤ s.J ^ (10 * n + 61) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20))
    have h2 : (1 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20) := one_le_pow₀ hJ1
    have h3 : s.J ^ (10 * n + 61) = s.J ^ ((n + 4) * 10 + 20) * s.J := by
      rw [← pow_succ]; ring_nf
    simp only [Sc.base] at *
    nlinarith
  have hb0 : (0 : ℝ) ≤ s.base n 10 := Nat.cast_nonneg _
  have hp : (s.base n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := pow_le_pow_left₀ hb0 hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left hJ (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

end Bounds

theorem scaleNumbers : ScaleNumbers := by
  intro K n a s hn _ h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have htl := le_tt_lin h
  have ht1 : 1 ≤ tt s := by linarith
  have ht0 : 0 < tt s := by linarith
  have hJ := tt_le_J h
  have hamp := amplification_coe (n := n) (a := a) (s := s) ht0.le
  have hpa : 1 ≤ tt s ^ (2 * a) := one_le_pow₀ ht1
  have ht2 : tt s ≤ tt s ^ 2 := le_self_pow₀ ht1 (by norm_num)
  have heta0 : 0 ≤ eta s := by unfold AbcNumberFields.LiftsT.eta; positivity
  have hinv : (tt s)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ ht0 (by norm_num)]; linarith
  have heta : eta s ≤ 1 / 4 := by
    unfold AbcNumberFields.LiftsT.eta
    calc (tt s)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 ht0.le) hinv 2
      _ = 1 / 4 := by norm_num
  have hup : n * (etaUp n a s - eta s) = er s a ^ 2 / 4 := by
    rw [etaUp, hamp]; unfold AbcNumberFields.LiftsT.er; simp only [inv_pow]; field_simp; ring
  have hga : 0 ≤ etaUp n a s - eta s := by
    rw [etaUp, hamp]; simp only [add_sub_cancel_left]; positivity
  have her : er s a ^ 2 ≤ 1 := by
    unfold AbcNumberFields.LiftsT.er
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have hupd : etaUp n a s - eta s ≤ 1 / 4 := by
    have : n * (etaUp n a s - eta s) ≤ 1 / 4 := by rw [hup]; linarith
    nlinarith
  have hn0 : (n : ℝ) * eta s ≤ 1 / 2 := by
    unfold AbcNumberFields.LiftsT.eta
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP : (4 * a + 4) * (n + 1) + 1 = 2 * ((2 * a + 2) * (n + 1)) + 1 := by ring
  have heps : tt s * eps n a s = ((tt s)⁻¹ ^ ((2 * a + 2) * (n + 1))) ^ 2 := by
    rw [eps]; unfold AbcNumberFields.LiftsT.er; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => sz_step (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, hamp]; nlinarith
  · rw [hamp, gain, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616 * (n : ℝ) ≤ tt s ^ 2 by linarith)
      (show (0 : ℝ) ≤ tt s ^ (2 * a) by positivity)]
  · have hl : tt s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
      (pow_le_pow_right₀ ht1 h.exponent).trans h.ok.2.1
    have he : tt s ^ 6 = eps n a s ^ 3 * tt s ^ ((12 * a + 12) * (n + 1) + 9) := by
      rw [eps]; unfold AbcNumberFields.LiftsT.er; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [eps]; unfold AbcNumberFields.LiftsT.er; positivity)
  · rw [heps, Real.sqrt_sq (by positivity), gain, ← pow_mul, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow]
  · rw [← hup]
    exact mul_le_mul_of_nonneg_left (wd_sub_le heta0 (by linarith) (by linarith)) (by linarith)
  · have h1 := wd_le (η := etaUp n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := size_le (n := n) (s := s) (by linarith)
    have hpos : (0 : ℝ) < size n s 0 := by
      have := Sc.two_le_sz s n 10 (3 * n + 51 - 0); simp only [size]; positivity
    have hlog := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM : (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * Real.log s.J ≤
        (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * tt s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM hlog
    have hpoly : 400 * (n : ℝ) * ((10 * n + 61) * (3 * n + 51) + 1) ≤ tt s := by
      have := le_tt h
      nlinarith [mul_nonneg (mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg) n.cast_nonneg,
        mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg]
    calc 400 * (n : ℝ) * Real.log (size n s 0 : ℝ)
        ≤ 400 * n * (((10 * n + 61) * (3 * n + 51) + 1) * tt s) := by
          gcongr; linarith
      _ = 400 * n * ((10 * n + 61) * (3 * n + 51) + 1) * tt s := by ring
      _ ≤ tt s * tt s := by gcongr
      _ = tt s ^ 2 := by ring

end AbcNumberFields.E.LiftsP
