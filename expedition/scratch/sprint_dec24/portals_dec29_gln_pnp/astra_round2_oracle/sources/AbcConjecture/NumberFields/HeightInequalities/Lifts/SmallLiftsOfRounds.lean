import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementRational

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta er)

private theorem upper_zero {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {D : Digits W} {η l : ℝ}
    (L : Levels D η l) (j : ℕ) : upper L 0 j = L.G j := by
  cases j <;> rfl

private theorem wd_nonneg {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ wd η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem smallOfRound_of (hPrimeNumbers : PrimeNumbers) (hScaleNumbers : ScaleNumbers) (hSandwich : Sandwich) :
    SmallOfRound := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V fit hV
  have hs : AbcNumberFields.LiftsT.Large s := AbcNumberFields.LiftsT.eventually_adm.1 AbcNumberFields.LiftsT.ev_large s adm.ok
  obtain ⟨amp1, amp202, -, unit, wdiff, wdup, -, -⟩ := hScaleNumbers adm
  obtain ⟨y, eqv, near, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have hJ := hs.J
  have hlN := hs.lN
  have hbase : 1 ≤ s.base n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V fit fun ω => (hV ω).trans (by
    exact_mod_cast Chain.sz_mono hbase (by unfold ex; omega))
  have amp1' : (1 : ℝ) ≤ amp n a s := by exact_mod_cast amp1
  have hΘ : 1 ≤ gain a s := by linarith
  have hε0 : 0 < eps n a s := hs.scaleError_pos _
  have hinv : (tt s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hε1 : eps n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : eps n a s ≤ √(tt s * eps n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hΘj : gain a s ^ j ≤ gain a s ^ n := pow_le_pow_right₀ hΘ hj
  have hX0 : 0 ≤ gain a s ^ j * √(tt s * eps n a s) := by positivity
  have hXΘ : gain a s ^ j * √(tt s * eps n a s) * gain a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right hΘj (Real.sqrt_nonneg (tt s * eps n a s))
    nlinarith
  have hE0 : 0 < er s a := hs.scaleError_pos a
  have hE1 : er s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hEt : tt s ^ a * er s a = 1 := by
    rw [AbcNumberFields.LiftsT.er, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : gain a s * er s a ^ 2 = tt s ^ 2 := by
    calc gain a s * er s a ^ 2 = tt s ^ 2 * (tt s ^ a * er s a) ^ 2 := by rw [gain]; ring
      _ = tt s ^ 2 := by rw [hEt]; ring
  have hXE : gain a s ^ j * √(tt s * eps n a s) * 10000 ≤ er s a ^ 2 := by
    have : gain a s ^ j * √(tt s * eps n a s) * tt s ^ 2 ≤ er s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have hεX : gain a s ^ j * eps n a s ≤ gain a s ^ j * √(tt s * eps n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hal : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have hEl : 100 ≤ er s a * s.lam := by
    have := adm.ok.pow_t hal
    rw [pow_succ] at this
    nlinarith
  have hΘl : gain a s ^ j ≤ s.lam := by
    rw [gain, ← pow_mul]
    refine adm.ok.pow_t ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : PrimeWindow₂ 10 s.J, (LeUpToDist (gain a s ^ j * √(tt s * eps n a s) * s.lam) (fun E => s.lN • (T.low p).G j E) (y p) ∧
      (LeUpToDist (gain a s ^ j * √(tt s * eps n a s) * s.lam) (y p) fun E => s.lN • upper (T.high p) (j - j) j E) ∧
      ∀ E, Unif E → nrm (pr0 (y p E)) ≤ 2 * (gain a s ^ j * eps n a s * s.lam)) →
      ∀ E, Unif E → dist (y p E) (s.lN • (T.low p).G j E) ≤ 3 / 5 * er s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, upper_zero] at up
    have heta0 : 0 ≤ eta s := by unfold eta; positivity
    have heta1 : eta s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have hamp : (2 : ℝ) / amp n a s ≤ 2 := div_le_self (by norm_num) amp1'
    have hup : 0 ≤ wd (etaUp n a s) :=
      wd_nonneg (add_nonneg heta0 (by positivity)) (show eta s + 2 / amp n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ tt s := (AbcNumberFields.LiftsT.T_n1 n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have hjeta : (j : ℝ) * eta s ≤ 1 :=
      calc (j : ℝ) * eta s ≤ tt s * (tt s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) heta0
        _ = (tt s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have sw := hSandwich (T.high p) (T.low p) (hPrimeNumbers adm p).2.2.1 (hPrimeNumbers adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' hup).trans wdup)
      ((mul_le_mul_of_nonneg_left hs.wd_le (Nat.cast_nonneg j)).trans hjeta) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (wd (etaUp n a s) - wd (eta s)) ≤ er s a ^ 2 / 4 := by
      rcases le_total 0 (wd (etaUp n a s) - wd (eta s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans wdiff
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.lN • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at sw ⊢
    rw [hlN] at sw
    set X := gain a s ^ j * √(tt s * eps n a s)
    have hl0 : 0 ≤ s.lam := by linarith [sq_nonneg (tt s)]
    have hν : X * s.lam + 2 * (gain a s ^ j * eps n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right hεX hl0]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) hE0.le hE1]
    have h₂ : (X * s.lam + 2 * (gain a s ^ j * eps n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (gain a s ^ j * eps n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * er s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hX1 hX0]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * er s a ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * er s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (er s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * er s a ^ 2) := by linarith
        _ ≤ (3 / 5 * er s a * s.lam) ^ 2 := by linarith [sq_nonneg (er s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have hl0 : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < tt s) (by linarith : (0 : ℝ) < tt s)]
  have hlN0 : s.lN ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at hlN; linarith
  have lift₁ : AbcNumberFields.LiftsT.IsLift 𝒮 (9 * gain a s ^ j * eps n a s + 9 * gain a s ^ j * eps n a s)
      (gain a s ^ j * eps n a s + 3 / 5 * er s a) (s.lN⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine Most.mono (Most.and lift near) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (WindowStep.unif_red hj hE.1)
    rw [← (𝒮 p).inc_dist, Site.inc_smul] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := HCone.dist_smul s.lN (A.reduceFiltration p.1 (s.lN⁻¹ • u)) ((𝒮 p).inc ((𝒮 p).T.G j E))
    rw [Arith.reduceFil_smul, smul_smul, mul_inv_cancel₀ hlN0, one_smul, hlN, ← Arith.reduceFil_smul, T.link p j] at h₃
    show dist _ ((𝒮 p).inc ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) hl0
  have hE2 : er s a ^ 2 ≤ er s a := pow_le_of_le_one hE0.le hE1 two_ne_zero
  have hE100 : 100 * er s a ≤ 1 := hs.hundred_mul_er_le_one adm.accuracy
  obtain ⟨G, hG, liftG⟩ := AbcNumberFields.LiftsT.eventually_adm.1 (AbcNumberFields.LiftsT.eventually_exists_isRat_isLift_clip_atScale (n := n) hA (le_refl 10) 1
    (AbcNumberFields.LiftsT.lv (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.G_nrm _ hj E hE).2, AbcNumberFields.LiftsT.eventually_adm.1 (AbcNumberFields.LiftsT.ev_nrm_G n) s adm.ok (𝒮 p).T j hj E hE,
        (((𝒮 p).T.GIsNormalPoint _ hj).inN E hE).mean⟩) fit (by linarith) (by linarith) (hu.smul hA s.lN⁻¹) lift₁
  have hti : s.ti 1 * (er s a * s.lam) = er s a := by
    rw [show s.ti 1 * (er s a * s.lam) = er s a * (s.lam * s.ti 1) by ring, hs.lam_mul_ti_one, mul_one]
  have hti' := mul_le_mul_of_nonneg_left hEl (hs.invPowT_pos 1).le
  refine ⟨G, hG.mono le_rfl ?_, liftG.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, hlN]
  calc s.lam⁻¹ * (3 * gain a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.big]
    _ = s.lam ^ 256 := by ring
end AbcNumberFields.E.LiftsP
