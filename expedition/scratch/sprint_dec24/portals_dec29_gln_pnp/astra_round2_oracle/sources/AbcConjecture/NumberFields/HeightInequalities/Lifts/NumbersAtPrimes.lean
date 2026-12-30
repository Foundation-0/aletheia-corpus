import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementRational

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta)

private theorem par_of {s : Sc} {p : ℕ} {η : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 2 ≤ s.lam)
    (hJ : 768 * s.lam ^ 2 ≤ s.J) (hp : s.J ^ 10 ≤ p) : Par p η s.lam := by
  have hJ1 : 1 ≤ s.J := by nlinarith
  have hpJ : s.J ≤ p := (le_self_pow₀ hJ1 (by norm_num)).trans hp
  refine ⟨?_, h0, h4, hl, by nlinarith⟩
  exact_mod_cast (show (7 : ℝ) ≤ p by nlinarith)

private theorem fano_of {s : Sc} (hl : 2 ≤ s.lam) (hJ : 768 * s.lam ^ 2 ≤ s.J) :
    16 * (s.lN : ℝ) * √(Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J) ≤ 1 := by
  have hJ0 : 0 < s.J := by nlinarith
  have hx0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 hJ0.le
  have hx : 2 * s.J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hJ0]; nlinarith
  have hH := Vars.binEntropy_le (q := 2 * s.J⁻¹ ^ 3) (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ := Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ hJ0.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])) (by positivity)
  have hlJ : 768 * s.lam ^ 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hJ0]; exact hJ
  rw [Sc.lN, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith

section Bounds
variable [K : LiftLevelAtScale] {n a : ℕ} {s : Sc}

private theorem scale_bounds [hn : LiftsT.Bd (n : ℝ)] (h : Admissible n a s) :
    11 * (n : ℝ) + 4 ≤ tt s ∧ tt s ^ 2 ≤ s.lam ∧ 768 * s.lam ^ 2 ≤ s.J ∧
      (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 ≤ s.base n 10 := by
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in LiftsT.adm, q s') : q s := LiftsT.eventually_adm.1 hq s h.ok
  refine ⟨ev (LiftsT.ev_t _ (LiftsT.T_lin (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (LiftsT.ev_J 768 2 (LiftsT.T_num (by norm_num)) (LiftsT.lv (by intro _ _; omega))),
    (ev (LiftsT.ev_Del n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (LiftsT.ev_lam 1 2 (LiftsT.T_num (by norm_num)) (LiftsT.lv (by intro _ _; omega)))

private theorem etaUp_bounds (h : Admissible n a s) (ht : 4 ≤ tt s) :
    0 < etaUp n a s ∧ etaUp n a s < 1 / 4 := by
  have ht1 : 1 ≤ tt s := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have hpow : tt s ^ 2 ≤ tt s ^ (2 * a) := pow_le_pow_right₀ ht1 (by linarith [h.accuracy])
  have hamp : (amp n a s : ℝ) = 8 * n * tt s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
  have ht2 : 16 ≤ tt s ^ 2 := by nlinarith
  have hA : 8 * tt s ^ 2 ≤ (amp n a s : ℝ) := by rw [hamp]; nlinarith
  have hq : 2 / (amp n a s : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he : eta s = (tt s ^ 2)⁻¹ := by rw [LiftsT.eta, inv_pow]
  have he' : eta s ≤ 1 / 16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [etaUp]; linarith

end Bounds

theorem primeNumbers : PrimeNumbers := by
  intro _ n a s _ _ h p
  obtain ⟨ht, htl, hJ, hbase⟩ := scale_bounds h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have ht4 : 4 ≤ tt s := by linarith
  have hl : 2 ≤ s.lam := by nlinarith
  have hJ1 : 1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, hu4⟩ := etaUp_bounds h ht4
  have he : eta s = (tt s ^ 2)⁻¹ := by rw [LiftsT.eta, inv_pow]
  have he0 : 0 < eta s := by rw [he]; positivity
  have he4 : eta s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := par_of hu0 hu4 hl hJ hp1
  have hlN : (s.lN : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (thetaNNReal (etaUp n a s) s.lam : ℝ) = s.lam * (2 - etaUp n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (hiN (etaUp n a s) s.lam : ℝ) = s.lam * (1 + etaUp n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [hlN]
  refine ⟨⟨hP.p7, ?_, ?_, ⟨?_, ht4, ?_⟩, fano_of hl hJ⟩, par_of he0 he4 hl hJ hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, hlN]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, hlN]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have hlog : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * tt s :=
      calc Real.log ((p.1 : ℕ) : ℝ) ≤ Real.log (2 * s.J ^ 10) := Real.log_le_log hp0 hp2
        _ = Real.log 2 + 10 * Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 10 * tt s := by linarith [Real.log_two_lt_d9, h.ok.2.2.2]
    calc (n : ℝ) * Real.log ((p.1 : ℕ) : ℝ) ≤ n * (1 + 10 * tt s) := by gcongr
      _ ≤ tt s ^ 2 := by nlinarith
  · nlinarith
  · have h2J : 1 ≤ 2 * s.J ^ 10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.sz, pow_one]
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n ≤ (2 * s.J ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp2 n
      _ ≤ (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 :=
        (pow_le_pow_right₀ h2J (by omega)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ1))
      _ ≤ s.base n 10 := hbase
      _ ≤ (s.base n 10 : ℝ) + 2 := by linarith

end AbcNumberFields.E.LiftsP
