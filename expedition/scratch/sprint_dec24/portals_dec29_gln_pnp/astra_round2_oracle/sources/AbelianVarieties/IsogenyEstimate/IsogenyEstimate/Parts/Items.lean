import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeSizes
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.Items₂

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.A Complex

lemma norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.sin w‖ = ‖(cexp (-w * I) - cexp (w * I)) * I‖ := by rw [Complex.two_sin]
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_sub_le (cexp (-w * I)) (cexp (w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma norm_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.cos w‖ = ‖cexp (w * I) + cexp (-w * I)‖ := by rw [Complex.two_cos]
  rw [norm_mul] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_add_le (cexp (w * I)) (cexp (-w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma normSq_sin_re_im (a b : ℝ) :
    Complex.normSq (Complex.sin ((a : ℂ) + (b : ℂ) * I)) = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h1 := Real.cosh_sq b
  have h2 := Real.sin_sq_add_cos_sq a
  nlinarith [h1, h2]

lemma two_norm_le_norm_sin (w : ℂ) (hw : |w.re| ≤ 1 / 2) :
    2 * ‖w‖ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  have hpw : (Real.pi : ℂ) * w = ((Real.pi * w.re : ℝ) : ℂ) + ((Real.pi * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hsq := normSq_sin_re_im (Real.pi * w.re) (Real.pi * w.im)
  rw [← hpw] at hsq
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hs : 2 * |w.re| ≤ |Real.sin (Real.pi * w.re)| := by
    have h0 : 0 ≤ Real.pi * |w.re| := by positivity
    have h1 : Real.pi * |w.re| ≤ Real.pi / 2 := by nlinarith [abs_nonneg w.re]
    have := Real.mul_le_sin h0 h1
    have e : |Real.sin (Real.pi * w.re)| = Real.sin (Real.pi * |w.re|) := by
      have hnn : 0 ≤ Real.sin (Real.pi * |w.re|) :=
        Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
      rcases abs_cases w.re with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at hnn ⊢; exact abs_of_nonneg hnn
      · have hx : w.re = -|w.re| := by linarith
        conv_lhs => rw [hx]
        rw [mul_neg, Real.sin_neg, abs_neg, abs_of_nonneg hnn]
    rw [e]
    calc 2 * |w.re| = 2 / Real.pi * (Real.pi * |w.re|) := by field_simp
      _ ≤ _ := this
  have hsh : 2 * |w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
    have : |Real.pi * w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
      rcases le_total 0 (Real.pi * w.im) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
        exact Real.self_le_sinh_iff.mpr h
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
        have := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
        rw [Real.sinh_neg] at this
        linarith
    rw [abs_mul, abs_of_pos hpi] at this
    nlinarith [abs_nonneg w.im]
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn2 : ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 =
      Real.sin (Real.pi * w.re) ^ 2 + Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [Complex.sq_norm, hsq]
  have q1 : (2 * |w.re|) ^ 2 ≤ Real.sin (Real.pi * w.re) ^ 2 := by
    rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ (by positivity) hs 2
  have q2 : (2 * |w.im|) ^ 2 ≤ Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [← sq_abs (Real.sinh _)]; exact pow_le_pow_left₀ (by positivity) hsh 2
  have : (2 * ‖w‖) ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 := by
    rw [hn2, mul_pow, hn]
    have := sq_abs w.re; have := sq_abs w.im
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp this

lemma two_mul_le_norm_sin (w : ℂ) (δ : ℝ) (h : ∀ n : ℤ, δ ≤ ‖w - n‖) :
    2 * δ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  set m := round w.re
  have hr : |(w - m).re| ≤ 1 / 2 := by simpa using abs_sub_round w.re
  have h1 := two_norm_le_norm_sin (w - m) hr
  have e : Complex.sin ((Real.pi : ℂ) * (w - m)) =
      Complex.sin ((Real.pi : ℂ) * w) * Complex.cos ((m : ℂ) * Real.pi) := by
    rw [mul_sub, Complex.sin_sub, mul_comm (Real.pi : ℂ) (m : ℂ), Complex.sin_int_mul_pi]; ring
  have hc : ‖Complex.cos ((m : ℂ) * Real.pi)‖ = 1 := by
    have := Complex.sin_sq_add_cos_sq ((m : ℂ) * Real.pi)
    rw [Complex.sin_int_mul_pi] at this
    have h2 : Complex.cos ((m : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
    have := congrArg norm h2
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  rw [e, norm_mul, hc, mul_one] at h1
  linarith [h m]

lemma norm_sin_le_mul (u : ℂ) (R : ℝ) (hu : ‖u‖ ≤ R) :
    ‖Complex.sin ((Real.pi : ℂ) * u)‖ ≤ Real.pi * Real.exp (Real.pi * R) * ‖u‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) (s := Metric.closedBall (0 : ℂ) R)
    (x := 0) (y := u) (C := Real.pi * Real.exp (Real.pi * R))
    (fun x _ => by fun_prop)
    (fun x hx => by
      have hd : deriv (fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) x =
          Complex.cos ((Real.pi : ℂ) * x) * Real.pi := by
        have := ((hasDerivAt_id x).const_mul (Real.pi : ℂ)).csin
        simp only [id, mul_one] at this
        exact this.deriv
      rw [hd, norm_mul]
      have hx' : ‖x‖ ≤ R := by simpa using hx
      have h1 := norm_cos_le_exp ((Real.pi : ℂ) * x)
      have h2 : |((Real.pi : ℂ) * x).im| ≤ Real.pi * R := by
        have : ((Real.pi : ℂ) * x).im = Real.pi * x.im := by simp
        rw [this, abs_mul, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm x).trans hx') Real.pi_pos.le
      have h3 := h1.trans (Real.exp_le_exp.mpr h2)
      have : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
      rw [this]
      nlinarith [Real.pi_pos, norm_nonneg (Complex.cos ((Real.pi : ℂ) * x))])
    (convex_closedBall 0 R) (by simp [hR]) (by simpa using hu)
  simpa using key

section Tau

variable (L : PeriodPair)

lemma red_ne (hL : Reduced L) : L.ω₁ ≠ 0 ∧ L.ω₂ ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := hL
  exact ⟨fun h => by simp [h] at h1, fun h => by rw [h, zero_div, norm_zero] at h3; linarith⟩

lemma red_im (hL : Reduced L) : 1 / 2 ≤ (L.ω₂ / L.ω₁).im := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have : τ.re * τ.re ≤ 1 / 4 := by
    have := abs_le.mp h2; nlinarith
  nlinarith

lemma int_form (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℝ) ≤ (a : ℝ) ^ 2 - |(a : ℝ) * b| + (b : ℝ) ^ 2 := by
  have key : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
    rcases eq_or_ne a 0 with ha | ha
    · have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
      subst ha; simp; exact Int.one_le_abs hb |>.trans (by nlinarith [abs_nonneg b, sq_abs b])
    rcases eq_or_ne b 0 with hb | hb
    · subst hb; simp; nlinarith [Int.one_le_abs ha, sq_abs a, abs_nonneg a]
    have h1 := Int.one_le_abs ha
    have h2 := Int.one_le_abs hb
    rw [abs_mul, ← sq_abs a, ← sq_abs b]
    nlinarith
  exact_mod_cast key

lemma red_min (hL : Reduced L) (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ ‖(a : ℂ) + b * (L.ω₂ / L.ω₁)‖ := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have hr : |2 * (a * b * τ.re)| ≤ |(a : ℝ) * b| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg ((a : ℝ) * b)]
  have hq : ‖(a : ℂ) + b * τ‖ ^ 2 = (a + b * τ.re) ^ 2 + (b * τ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hi := int_form a b h
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * (τ.re * τ.re + τ.im * τ.im) := by nlinarith [sq_nonneg (b : ℝ)]
  have : 1 ≤ ‖(a : ℂ) + b * τ‖ ^ 2 := by
    rw [hq]; nlinarith [neg_abs_le (2 * (a * b * τ.re))]
  nlinarith [norm_nonneg ((a : ℂ) + b * τ)]

def Good (ℓ : ℝ) (σ : ℂ) : Prop :=
  1 / (2 * ℓ) ≤ |σ.im| ∧ ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → 1 / ℓ ≤ ‖(a : ℂ) + b * σ‖

lemma good_tau (hL : Reduced L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) : Good ℓ (L.ω₂ / L.ω₁) := by
  have hi := red_im L hL
  refine ⟨?_, fun a b h => ?_⟩
  · rw [abs_of_pos (by linarith)]
    calc 1 / (2 * ℓ) ≤ 1 / 2 := by gcongr; linarith
      _ ≤ _ := hi
  · calc 1 / ℓ ≤ 1 := by rw [div_le_one (by linarith)]; exact hℓ
      _ ≤ _ := red_min L hL a b h

lemma good_tau_inv (hL : Reduced L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hτ : ‖L.ω₂ / L.ω₁‖ ≤ ℓ) :
    Good ℓ (L.ω₁ / L.ω₂) := by
  obtain ⟨n1, n2⟩ := red_ne L hL
  have hi := red_im L hL
  set τ := L.ω₂ / L.ω₁ with hτdef
  have hτ0 : τ ≠ 0 := div_ne_zero n2 n1
  have hinv : L.ω₁ / L.ω₂ = τ⁻¹ := by rw [hτdef, inv_div]
  rw [hinv]
  have hns : 0 < Complex.normSq τ := Complex.normSq_pos.mpr hτ0
  have hre : τ.re * τ.re ≤ 1 / 4 := by have := abs_le.mp hL.2.1; nlinarith
  have him : τ.im ≤ ℓ := (Complex.im_le_norm τ).trans hτ
  refine ⟨?_, fun a b h => ?_⟩
  · rw [Complex.inv_im, abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos hns,
      le_div_iff₀ hns, Complex.normSq_apply]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    nlinarith
  · have e : (a : ℂ) + b * τ⁻¹ = ((b : ℂ) + a * τ) / τ := by field_simp; ring
    rw [e, norm_div]
    have hm := red_min L hL b a h.symm
    have hτp : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
    rw [div_le_div_iff₀ (by linarith) hτp]
    nlinarith

lemma lattice_iff₁ (h1 : L.ω₁ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₁ * (a + b * (L.ω₂ / L.ω₁)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩

lemma lattice_iff₂ (h2 : L.ω₂ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₂ * (a + b * (L.ω₁ / L.ω₂)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩

end Tau

section Blocks

variable {l : ℂ} (Λ : Lat l)

lemma blk_facts (i : Fin 4) :
    Λ.varpi i ≠ 0 ∧
    (∀ z, z ∈ (Λ.blk i).lattice ↔ ∃ a b : ℤ, z = Λ.varpi i * (a + b * periodRatio Λ i)) ∧
    ‖(Λ.blk i).ω₁‖ ≤ ‖Λ.varpi i‖ ∧ Reduced (Λ.blk i) := by
  have r1 := Λ.red1
  have r2 := Λ.red2
  obtain ⟨a1, a2⟩ := red_ne _ r1
  obtain ⟨b1, b2⟩ := red_ne _ r2
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := r1.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have m2 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := r2.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr b1), one_mul] at this; exact this
  fin_cases i <;> simp only [Lat.varpi, Lat.blk, periodRatio] <;> norm_num
  · exact ⟨a1, lattice_iff₁ _ a1, r1⟩
  · exact ⟨a2, lattice_iff₂ _ a2, m1, r1⟩
  · exact ⟨b1, lattice_iff₁ _ b1, r2⟩
  · exact ⟨b2, lattice_iff₂ _ b2, m2, r2⟩

lemma good_all (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (h1 : ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ)
    (h2 : ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ) (i : Fin 4) : Good ℓ (periodRatio Λ i) := by
  fin_cases i <;> simp only [periodRatio] <;> norm_num
  · exact good_tau _ Λ.red1 ℓ hℓ
  · exact good_tau_inv _ Λ.red1 ℓ hℓ h1
  · exact good_tau _ Λ.red2 ℓ hℓ
  · exact good_tau_inv _ Λ.red2 ℓ hℓ h2

lemma tau_im_ne (i : Fin 4) : (periodRatio Λ i).im ≠ 0 := by
  have := good_all Λ (max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) (le_max_left _ _)
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) i
  have h := this.1
  intro h0
  rw [h0, abs_zero] at h
  have : 0 < 1 / (2 * max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) := by positivity
  linarith

end Blocks

section Factors

variable {l : ℂ} (Λ : Lat l)

lemma card_icc (K : ℕ) : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
  rw [Int.card_Icc]; omega

lemma k_im_le (ℓ : ℕ) (i : Fin 4) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.SineProductRange Λ ℓ i : ℤ)) (A.SineProductRange Λ ℓ i)) :
    |(k : ℝ) * (periodRatio Λ i).im| ≤ A.StripHeight ℓ + 2 := by
  have hI : 0 < |(periodRatio Λ i).im| := abs_pos.mpr (tau_im_ne Λ i)
  have hY : 0 ≤ A.StripHeight ℓ + 2 := by unfold A.StripHeight; positivity
  have hK : ((A.SineProductRange Λ ℓ i : ℕ) : ℝ) ≤ (A.StripHeight ℓ + 2) / |(periodRatio Λ i).im| := Nat.floor_le (by positivity)
  have hk' : |(k : ℝ)| ≤ (A.SineProductRange Λ ℓ i : ℝ) := by
    rw [Finset.mem_Icc] at hk
    rw [abs_le]; constructor <;> [have := hk.1; have := hk.2] <;> exact_mod_cast (by omega)
  rw [abs_mul]
  calc |(k : ℝ)| * |(periodRatio Λ i).im| ≤ (A.StripHeight ℓ + 2) / |(periodRatio Λ i).im| * |(periodRatio Λ i).im| := by
        gcongr; exact hk'.trans hK
    _ = A.StripHeight ℓ + 2 := by field_simp

lemma mem_icc_of_im (ℓ : ℕ) (i : Fin 4) (b : ℤ) (h : |(b : ℝ) * (periodRatio Λ i).im| < A.StripHeight ℓ + 2) :
    b ∈ Finset.Icc (-(A.SineProductRange Λ ℓ i : ℤ)) (A.SineProductRange Λ ℓ i) := by
  have hI : 0 < |(periodRatio Λ i).im| := abs_pos.mpr (tau_im_ne Λ i)
  rw [abs_mul, ← lt_div_iff₀ hI] at h
  have h1 : b.natAbs ≤ A.SineProductRange Λ ℓ i := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h.le
  rw [Finset.mem_Icc]; constructor <;> omega

lemma count_le (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (i : Fin 4) (hg : Good ℓ (periodRatio Λ i)) :
    (2 * A.SineProductRange Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * A.StripHeight ℓ := by
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hI : 0 < |(periodRatio Λ i).im| := abs_pos.mpr (tau_im_ne Λ i)
  have hY : 0 ≤ A.StripHeight ℓ + 2 := by unfold A.StripHeight; positivity
  have hK : ((A.SineProductRange Λ ℓ i : ℕ) : ℝ) ≤ (A.StripHeight ℓ + 2) / |(periodRatio Λ i).im| := Nat.floor_le (by positivity)
  have h2 : (A.StripHeight ℓ + 2) / |(periodRatio Λ i).im| ≤ (A.StripHeight ℓ + 2) * (2 * ℓ) := by
    rw [div_le_iff₀ hI]
    have := hg.1
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have hY9 : 9 ≤ A.StripHeight ℓ := by
    unfold A.StripHeight; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  nlinarith

lemma ssin_add_one (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    SineProduct Λ ℓ i (ζ + 1) = (-1) ^ (Finset.Icc (-(A.SineProductRange Λ ℓ i : ℤ)) (A.SineProductRange Λ ℓ i)).card * SineProduct Λ ℓ i ζ := by
  unfold SineProduct
  rw [← Finset.prod_neg]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (Real.pi : ℂ) * (ζ + 1 - k * periodRatio Λ i) = (Real.pi : ℂ) * (ζ - k * periodRatio Λ i) + Real.pi by ring,
    Complex.sin_add_pi]

lemma parts_lemma131 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    SineProduct Λ ℓ i (ζ + 1) ^ 2 = SineProduct Λ ℓ i ζ ^ 2 := by
  rw [ssin_add_one, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp

lemma varpi_mem (i : Fin 4) : Λ.varpi i ∈ (Λ.blk i).lattice :=
  ((blk_facts Λ i).2.1 _).mpr ⟨1, 0, by simp⟩

lemma parts_lemma133 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : SineProductSqMulCoordinate Λ ℓ i (ζ + 1) = SineProductSqMulCoordinate Λ ℓ i ζ := by
  have hv := varpi_mem Λ i
  have e : Λ.varpi i * (ζ + 1) = Λ.varpi i * ζ + Λ.varpi i := by ring
  have hiff : Λ.varpi i * (ζ + 1) ∈ (Λ.blk i).lattice ↔ Λ.varpi i * ζ ∈ (Λ.blk i).lattice := by
    rw [e]; exact ⟨fun h => by simpa using Submodule.sub_mem _ h hv, fun h => Submodule.add_mem _ h hv⟩
  unfold SineProductSqMulCoordinate
  by_cases h : Λ.varpi i * ζ ∈ (Λ.blk i).lattice
  · rw [if_pos (hiff.mpr h), if_pos h]
    have hf : (fun z => SineProduct Λ ℓ i (z + 1)) =
        fun z => (-1 : ℂ) ^ (Finset.Icc (-(A.SineProductRange Λ ℓ i : ℤ)) (A.SineProductRange Λ ℓ i)).card * SineProduct Λ ℓ i z :=
      funext fun z => ssin_add_one Λ ℓ i z
    have hd := congrArg (fun g => deriv g ζ) hf
    simp only [deriv_comp_add_const, deriv_const_mul_field'] at hd
    rw [hd, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, parts_lemma131]
    unfold Lat.xz
    rw [e, PeriodPair.weierstrassP_add_coe (Λ.blk i) (Λ.varpi i * ζ) ⟨_, hv⟩]

end Factors

end IsogenyEstimate.TranscendenceArgument.Items₂

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.A IsogenyEstimate.TranscendenceArgument.Items₂

theorem A3b_holds : IsogenyEstimate.TranscendenceArgument.A.SineProductPeriodic := fun l Λ ℓ i ζ =>
  ⟨parts_lemma131 Λ ℓ i ζ, parts_lemma133 Λ ℓ i ζ⟩

theorem Items₂.A3a_of (h2f : IsogenyEstimate.TranscendenceArgument.A.A2f) : IsogenyEstimate.TranscendenceArgument.A.SineProductFactorCount := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.h46
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := good_all Λ ℓ (by linarith) t1 t2 i
  exact ⟨hg.1, count_le Λ ℓ H.h46 i hg⟩

theorem Items₂.A3d_of (h2f : IsogenyEstimate.TranscendenceArgument.A.A2f) : IsogenyEstimate.TranscendenceArgument.A.SineProductLowerBound := by
  intro l Λ ℓ K1 _ _ ι l1 r H i ζ hζ
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.h46
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := good_all Λ ℓ (by linarith) t1 t2 i
  have hc := count_le Λ ℓ H.h46 i hg
  have hl0 : (0 : ℝ) < ℓ := by linarith
  have hf : ∀ k ∈ Finset.Icc (-(A.SineProductRange Λ ℓ i : ℤ)) (A.SineProductRange Λ ℓ i),
      1 / (4 * (ℓ : ℝ)) ≤ ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * periodRatio Λ i))‖ := by
    intro k _
    have h2 := two_mul_le_norm_sin (ζ - k * periodRatio Λ i) (1 / (4 * ℓ)) (fun n => by
      have hm := hg.2 (1 - 2 * n) (-2 * k) (Or.inl (by omega))
      have e : ((1 - 2 * n : ℤ) : ℂ) + ((-2 * k : ℤ) : ℂ) * periodRatio Λ i =
          2 * (1 / 2 - (n + k * periodRatio Λ i)) := by push_cast; ring
      rw [e, norm_mul, Complex.norm_two] at hm
      have t := norm_sub_le (ζ - k * periodRatio Λ i - n) (ζ - 1 / 2)
      have e2 : (ζ - k * periodRatio Λ i - n) - (ζ - 1 / 2) = 1 / 2 - ((n : ℂ) + k * periodRatio Λ i) := by ring
      rw [e2] at t
      have : 1 / (4 * (ℓ : ℝ)) = 1 / (2 * ℓ) - 1 / (4 * ℓ) := by field_simp; norm_num
      have : 1 / (2 * (ℓ : ℝ)) = 1 / ℓ / 2 := by field_simp
      linarith)
    have : 1 / (4 * (ℓ : ℝ)) ≤ 2 * (1 / (4 * ℓ)) := by
      have : 0 ≤ 1 / (4 * (ℓ : ℝ)) := by positivity
      linarith
    linarith
  unfold SineProduct
  rw [norm_prod]
  have hp : (1 / (4 * (ℓ : ℝ))) ^ (Finset.Icc (-(A.SineProductRange Λ ℓ i : ℤ)) (A.SineProductRange Λ ℓ i)).card ≤
      ∏ k ∈ Finset.Icc (-(A.SineProductRange Λ ℓ i : ℤ)) (A.SineProductRange Λ ℓ i),
        ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * periodRatio Λ i))‖ := by
    rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hf
  rw [card_icc] at hp
  refine le_trans ?_ hp
  rw [Real.rpow_neg (by positivity), one_div, inv_pow]
  apply inv_anti₀ (by positivity)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact_mod_cast hc

end IsogenyEstimate.TranscendenceArgument

namespace IsogenyEstimate.TranscendenceArgument.Items₂

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.A

lemma aeval_psi {l : ℂ} (Λ : Lat l) (z : Fin 4 → ℂ) (F : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial.aeval (Λ.psi z) (abscissaPolynomialInclusion (MvPolynomial.map (Int.castRingHom ℂ) F)) =
      ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) * ∏ i, Λ.xz i (z i) ^ (m i) := by
  rw [abscissaPolynomialInclusion, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1

end IsogenyEstimate.TranscendenceArgument.Items₂

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.A IsogenyEstimate.TranscendenceArgument.Items₂

theorem A3e_holds : IsogenyEstimate.TranscendenceArgument.A.A3e := by
  intro l Λ ℓ F t s hdeg hpole
  rw [aeval_psi, Finset.mul_sum, auxiliaryFunction₂]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmi : m i ≤ IsogenyEstimate.TranscendenceArgument.DegreeParameter ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (hdeg i).le
  rw [SineProductSqMulCoordinate, if_neg (hpole i), mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 2
  omega

end IsogenyEstimate.TranscendenceArgument

namespace IsogenyEstimate.TranscendenceArgument.Items₂

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.A Filter Topology

section Holo

variable {l : ℂ} (Λ : Lat l) (ℓ : ℕ) (i : Fin 4)

lemma parts_lemma130 : Differentiable ℂ (SineProduct Λ ℓ i) := by
  unfold SineProduct; fun_prop

lemma ssin_zero (ζ0 : ℂ) (h : Λ.varpi i * ζ0 ∈ (Λ.blk i).lattice) (hI : |ζ0.im| < A.StripHeight ℓ + 2) :
    SineProduct Λ ℓ i ζ0 = 0 := by
  obtain ⟨a, b, hab⟩ := ((blk_facts Λ i).2.1 _).mp h
  have hz : ζ0 = a + b * periodRatio Λ i := mul_left_cancel₀ (blk_facts Λ i).1 hab
  have hb := mem_icc_of_im Λ ℓ i b (by rw [hz] at hI; simpa using hI)
  unfold SineProduct
  apply Finset.prod_eq_zero hb
  rw [hz, show (Real.pi : ℂ) * (a + b * periodRatio Λ i - b * periodRatio Λ i) = a * Real.pi by ring]
  exact Complex.sin_int_mul_pi a

lemma near_ev (ζ0 : ℂ) : ∀ᶠ ζ in 𝓝 ζ0,
    Λ.varpi i * ζ ∉ ((Λ.blk i).lattice : Set ℂ) \ {Λ.varpi i * ζ0} :=
  (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    ((Λ.blk i).compl_lattice_sdiff_singleton_mem_nhds (Λ.varpi i * ζ0))

lemma parts_lemma134 (ζ0 : ℂ) (hI : |ζ0.im| < A.StripHeight ℓ + 2) : DifferentiableAt ℂ (SineProductSqMulCoordinate Λ ℓ i) ζ0 := by
  have hϖ := (blk_facts Λ i).1
  by_cases h : Λ.varpi i * ζ0 ∈ (Λ.blk i).lattice
  · have hS0 := ssin_zero Λ ℓ i ζ0 h hI
    have heq : SineProductSqMulCoordinate Λ ℓ i =ᶠ[𝓝 ζ0] fun ζ => (dslope (SineProduct Λ ℓ i) ζ0 ζ) ^ 2 / Λ.varpi i ^ 2 *
        ((Λ.varpi i * ζ - Λ.varpi i * ζ0) ^ 2 *
          PeriodPair.weierstrassPExcept (Λ.blk i) (Λ.varpi i * ζ0) (Λ.varpi i * ζ) + 1 -
          (Λ.varpi i * ζ - Λ.varpi i * ζ0) ^ 2 / (Λ.varpi i * ζ0) ^ 2) -
        SineProduct Λ ℓ i ζ ^ 2 * (IsogenyEstimate.a2 l / 3) := by
      filter_upwards [near_ev Λ i ζ0] with ζ hζ
      by_cases hz : ζ = ζ0
      · subst hz
        rw [SineProductSqMulCoordinate, if_pos h, dslope_same, hS0]
        simp
      · have hne : Λ.varpi i * ζ ≠ Λ.varpi i * ζ0 := fun he => hz (mul_left_cancel₀ hϖ he)
        have hn : Λ.varpi i * ζ ∉ (Λ.blk i).lattice := fun hm => hζ ⟨hm, hne⟩
        rw [SineProductSqMulCoordinate, if_neg hn]
        have hite := (Λ.blk i).ite_eq_one_sub_sq_mul_weierstrassP (Λ.varpi i * ζ0) h (Λ.varpi i * ζ)
        rw [if_neg hne] at hite
        have hsd := sub_smul_dslope (SineProduct Λ ℓ i) ζ0 ζ
        rw [hS0, sub_zero, smul_eq_mul] at hsd
        simp only [Lat.xz]
        rw [← hite, ← hsd]
        field_simp
    rw [heq.differentiableAt_iff]
    have hdS : DifferentiableAt ℂ (dslope (SineProduct Λ ℓ i) ζ0) ζ0 :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        (parts_lemma130 Λ ℓ i).differentiableOn).differentiableAt Filter.univ_mem
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassPExcept (Λ.blk i) (Λ.varpi i * ζ0))
        (Λ.varpi i * ζ0) := ((Λ.blk i).analyticAt_weierstrassPExcept _).differentiableAt
    have hlin : DifferentiableAt ℂ (fun ζ : ℂ => Λ.varpi i * ζ) ζ0 := differentiableAt_id.const_mul _
    have hP' : DifferentiableAt ℂ (fun ζ : ℂ =>
        PeriodPair.weierstrassPExcept (Λ.blk i) (Λ.varpi i * ζ0) (Λ.varpi i * ζ)) ζ0 :=
      hP.comp ζ0 hlin
    have hq : DifferentiableAt ℂ (fun ζ : ℂ => (Λ.varpi i * ζ - Λ.varpi i * ζ0) ^ 2) ζ0 :=
      (hlin.sub_const _).pow 2
    exact (((hdS.pow 2).div_const _).mul (((hq.mul hP').add_const 1).sub (hq.div_const _))).sub
      (((parts_lemma130 Λ ℓ i ζ0).pow 2).mul_const _)
  · have hopen : ∀ᶠ ζ in 𝓝 ζ0, Λ.varpi i * ζ ∉ ((Λ.blk i).lattice : Set ℂ) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        ((Λ.blk i).isClosed_lattice.isOpen_compl.mem_nhds h)
    have heq : SineProductSqMulCoordinate Λ ℓ i =ᶠ[𝓝 ζ0] fun ζ => SineProduct Λ ℓ i ζ ^ 2 * Λ.xz i (Λ.varpi i * ζ) := by
      filter_upwards [hopen] with ζ hζ
      unfold SineProductSqMulCoordinate; exact if_neg (fun hm => hζ hm)
    rw [heq.differentiableAt_iff]
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassP (Λ.blk i)) (Λ.varpi i * ζ0) :=
      (Λ.blk i).differentiableOn_weierstrassP.differentiableAt
        ((Λ.blk i).isClosed_lattice.isOpen_compl.mem_nhds h)
    simp only [Lat.xz]
    exact ((parts_lemma130 Λ ℓ i ζ0).pow 2).mul
      ((hP.comp ζ0 (differentiableAt_id.const_mul _)).sub_const _)

end Holo

lemma a2_bound {l : ℂ} (Λ : Lat l) : ‖IsogenyEstimate.a2 l‖ ≤ 3 + 1260 * ‖Λ.L1.ω₁‖⁻¹ ^ 4 := by
  have hc : (IsogenyEstimate.a2 l) ^ 2 / 3 - Λ.L1.g₂ / 4 = l := by
    have h := congrArg (fun p => p.coeff 1) Λ.legendre
    have hf : IsogenyEstimate.f l = Polynomial.X ^ 3 - Polynomial.C (1 + l) * Polynomial.X ^ 2 +
        Polynomial.C l * Polynomial.X := by
      simp only [IsogenyEstimate.f, Polynomial.C_add, Polynomial.C_1]; ring
    rw [hf] at h
    simp only [shiftedWeierstrassCubic] at h
    simp [Polynomial.coeff_X, Polynomial.coeff_C, pow_succ, mul_add, add_mul,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul] at h
    linear_combination h
  set W := ‖Λ.L1.ω₁‖⁻¹ with hW
  have hW0 : 0 ≤ W := by positivity
  obtain ⟨hsum, hle⟩ := IsogenyEstimate.TranscendenceArgument.A2b_holds Λ.L1 Λ.red1
  have hmin := (IsogenyEstimate.TranscendenceArgument.A2a_holds Λ.L1 Λ.red1).2
  have hpt : ∀ w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ ≤ W * ‖(w : ℂ)‖⁻¹ ^ 3 := by
    intro w
    rw [norm_inv, norm_pow, ← inv_pow]
    by_cases hw : (w : ℂ) = 0
    · simp [hw]
    · have h1 : ‖(w : ℂ)‖⁻¹ ≤ W := by
        rw [hW]; exact inv_anti₀ (norm_pos_iff.mpr (red_ne _ Λ.red1).1) (hmin w w.2 hw)
      rw [pow_succ]
      nlinarith [pow_nonneg (inv_nonneg.mpr (norm_nonneg (w : ℂ))) 3]
  have hs2 : Summable fun w : Λ.L1.lattice => W * ‖(w : ℂ)‖⁻¹ ^ 3 := hsum.mul_left W
  have hs1 : Summable fun w : Λ.L1.lattice => ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hs2
  have hG : ‖Λ.L1.G 4‖ ≤ 21 * W ^ 4 := by
    calc ‖Λ.L1.G 4‖ ≤ ∑' w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' w : Λ.L1.lattice, W * ‖(w : ℂ)‖⁻¹ ^ 3 := Summable.tsum_le_tsum hpt hs1 hs2
      _ = W * ∑' w : Λ.L1.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 := tsum_mul_left
      _ ≤ W * (21 * W ^ 3) := by gcongr
      _ = 21 * W ^ 4 := by ring
  have hg2 : ‖Λ.L1.g₂‖ ≤ 1260 * W ^ 4 := by
    rw [PeriodPair.g₂, norm_mul]; norm_num; linarith
  have hq : l ^ 2 = l - 1 + 3 * Λ.L1.g₂ / 4 := by
    have : IsogenyEstimate.a2 l = -(1 + l) := rfl
    rw [this] at hc; linear_combination (3 : ℂ) * hc
  have hx : ‖l‖ ^ 2 ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
    rw [← norm_pow, hq]
    calc ‖l - 1 + 3 * Λ.L1.g₂ / 4‖ ≤ ‖l - 1‖ + ‖3 * Λ.L1.g₂ / 4‖ := norm_add_le _ _
      _ ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
        have := norm_sub_le l 1
        rw [norm_div, norm_mul]; norm_num at this ⊢; linarith
  have hW4 : 0 ≤ W ^ 4 := by positivity
  have hl : ‖l‖ ≤ 2 + 945 * W ^ 4 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    nlinarith [norm_nonneg l]
  have : IsogenyEstimate.a2 l = -(1 + l) := rfl
  rw [this, norm_neg]
  calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith

end IsogenyEstimate.TranscendenceArgument.Items₂

namespace IsogenyEstimate.TranscendenceArgument.Items₂

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.A Filter Topology

section Bounds

variable {l : ℂ} (Λ : Lat l) (ℓ : ℕ) (i : Fin 4)

lemma norm_sin_shift (u : ℂ) (a : ℤ) :
    ‖Complex.sin ((Real.pi : ℂ) * (u + a))‖ = ‖Complex.sin ((Real.pi : ℂ) * u)‖ := by
  rw [mul_add, Complex.sin_add, mul_comm (Real.pi : ℂ) (a : ℂ), Complex.sin_int_mul_pi, mul_zero,
    add_zero, norm_mul]
  have := Complex.sin_sq_add_cos_sq ((a : ℂ) * Real.pi)
  rw [Complex.sin_int_mul_pi] at this
  have h2 : Complex.cos ((a : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
  have h3 := congrArg norm h2
  rw [norm_pow, norm_one] at h3
  rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3, mul_one]

lemma factor_le (ζ : ℂ) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.SineProductRange Λ ℓ i : ℤ)) (A.SineProductRange Λ ℓ i)) :
    ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * periodRatio Λ i))‖ ≤
      Real.exp (Real.pi * (|ζ.im| + A.StripHeight ℓ + 2)) := by
  refine (norm_sin_le_exp _).trans (Real.exp_le_exp.mpr ?_)
  have e : ((Real.pi : ℂ) * (ζ - k * periodRatio Λ i)).im = Real.pi * (ζ.im - k * (periodRatio Λ i).im) := by simp
  rw [e, abs_mul, abs_of_pos Real.pi_pos]
  have := k_im_le Λ ℓ i k hk
  have := abs_sub ζ.im (k * (periodRatio Λ i).im)
  nlinarith [Real.pi_pos]

lemma parts_lemma103 (ζ : ℂ) :
    ‖SineProduct Λ ℓ i ζ‖ ≤ Real.exp ((2 * A.SineProductRange Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.StripHeight ℓ + 2))) := by
  unfold SineProduct
  rw [norm_prod]
  calc _ ≤ ∏ _k ∈ Finset.Icc (-(A.SineProductRange Λ ℓ i : ℤ)) (A.SineProductRange Λ ℓ i),
        Real.exp (Real.pi * (|ζ.im| + A.StripHeight ℓ + 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k hk => factor_le Λ ℓ i ζ k hk)
    _ = _ := by rw [Finset.prod_const, card_icc, ← Real.exp_nat_mul]; push_cast; ring_nf

lemma parts_lemma104 (ζ ζ0 : ℂ) (h0 : Λ.varpi i * ζ0 ∈ (Λ.blk i).lattice)
    (hI0 : |ζ0.im| < A.StripHeight ℓ + 2) (hd : ‖ζ - ζ0‖ ≤ 1 / 2) :
    ‖SineProduct Λ ℓ i ζ‖ ≤
      30 * ‖ζ - ζ0‖ * Real.exp ((2 * A.SineProductRange Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.StripHeight ℓ + 2))) := by
  obtain ⟨a, b, hab⟩ := ((blk_facts Λ i).2.1 _).mp h0
  have hz : ζ0 = a + b * periodRatio Λ i := mul_left_cancel₀ (blk_facts Λ i).1 hab
  have hb := mem_icc_of_im Λ ℓ i b (by rw [hz] at hI0; simpa using hI0)
  set B := Real.exp (Real.pi * (|ζ.im| + A.StripHeight ℓ + 2))
  have hB1 : 1 ≤ B := Real.one_le_exp (by have := Real.pi_pos; unfold A.StripHeight; positivity)
  unfold SineProduct
  rw [← Finset.mul_prod_erase _ _ hb, norm_mul, norm_prod]
  have h1 : ‖Complex.sin ((Real.pi : ℂ) * (ζ - b * periodRatio Λ i))‖ ≤ 30 * ‖ζ - ζ0‖ := by
    have e : ζ - b * periodRatio Λ i = (ζ - ζ0) + a := by rw [hz]; ring
    rw [e, norm_sin_shift]
    refine (norm_sin_le_mul _ (1 / 2) hd).trans ?_
    have hp := Real.pi_lt_d2
    have he : Real.exp (Real.pi * (1 / 2)) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp 2 ≤ 7.39 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.pi * Real.exp (Real.pi * (1 / 2)) ≤ 30 := by nlinarith [Real.pi_pos, Real.exp_pos (Real.pi * (1 / 2))]
    nlinarith [norm_nonneg (ζ - ζ0)]
  have h2 : ∏ k ∈ (Finset.Icc (-(A.SineProductRange Λ ℓ i : ℤ)) (A.SineProductRange Λ ℓ i)).erase b,
      ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * periodRatio Λ i))‖ ≤
        Real.exp ((2 * A.SineProductRange Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.StripHeight ℓ + 2))) := by
    calc _ ≤ ∏ _k ∈ (Finset.Icc (-(A.SineProductRange Λ ℓ i : ℤ)) (A.SineProductRange Λ ℓ i)).erase b, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun k hk => factor_le Λ ℓ i ζ k (Finset.mem_of_mem_erase hk))
      _ = B ^ (2 * A.SineProductRange Λ ℓ i) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hb, card_icc]; rfl
      _ ≤ B ^ (2 * A.SineProductRange Λ ℓ i + 1) := pow_le_pow_right₀ hB1 (by omega)
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc _ ≤ 30 * ‖ζ - ζ0‖ * Real.exp ((2 * A.SineProductRange Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.StripHeight ℓ + 2))) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := rfl

lemma parts_lemma105 (ζ : ℂ) (hI : |ζ.im| ≤ A.StripHeight ℓ + 3 / 2) (hn : Λ.varpi i * ζ ∉ (Λ.blk i).lattice)
    (hℓ : 1 ≤ (ℓ : ℝ)) (hτ : ‖(Λ.blk i).ω₂ / (Λ.blk i).ω₁‖ ≤ ℓ) :
    ‖SineProductSqMulCoordinate Λ ℓ i ζ‖ ≤ Real.exp (2 * ((2 * A.SineProductRange Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.StripHeight ℓ + 2)))) *
      (900 * ‖(Λ.blk i).ω₁‖⁻¹ ^ 2 + 252 * (ℓ : ℝ) ^ 2 * ‖(Λ.blk i).ω₁‖⁻¹ ^ 2 +
        ‖IsogenyEstimate.a2 l‖ / 3) := by
  obtain ⟨hϖ, hlat, hϖ1, hred⟩ := blk_facts Λ i
  set L := Λ.blk i with hL
  set ϖ := Λ.varpi i with hϖdef
  set P := (2 * A.SineProductRange Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.StripHeight ℓ + 2)) with hPdef
  set W := ‖L.ω₁‖⁻¹ with hW
  have hω1 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (red_ne L hred).1
  have hW0 : 0 ≤ W := by positivity
  have hϖW : ‖ϖ‖⁻¹ ≤ W := inv_anti₀ hω1 hϖ1
  have hϖp : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ
  obtain ⟨y, hy, hyd⟩ := L.isClosed_lattice.exists_infDist_eq_dist ⟨0, L.lattice.zero_mem⟩ (ϖ * ζ)
  set z := ϖ * ζ - y with hzdef
  have hz0 : z ≠ 0 := fun h => hn (by rw [sub_eq_zero] at h; rw [h]; exact hy)
  have hnear : ∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖ := by
    intro w hw
    have h1 := Metric.infDist_le_dist_of_mem (x := ϖ * ζ) (Submodule.add_mem _ (show y ∈ L.lattice from hy) hw)
    rw [hyd, dist_eq_norm, dist_eq_norm] at h1
    rw [hzdef, show ϖ * ζ - y - w = ϖ * ζ - (y + w) by ring]; exact h1
  obtain ⟨-, ha, hP⟩ := IsogenyEstimate.TranscendenceArgument.A2c_holds L hred z hz0 hnear
  have hwp : PeriodPair.weierstrassP L (ϖ * ζ) = PeriodPair.weierstrassP L z := by
    rw [hzdef]; exact ((L.weierstrassP_sub_coe (ϖ * ζ) ⟨y, hy⟩)).symm
  have hmax : max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) ≤ (ℓ : ℝ) ^ 2 := by
    have h1 := ha.trans hτ
    apply max_le <;> nlinarith [norm_nonneg (z / L.ω₁)]
  have hx : ‖Λ.xz i (ϖ * ζ)‖ ≤ ‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖IsogenyEstimate.a2 l‖ / 3) := by
    unfold Lat.xz
    rw [← hL, hwp]
    have t1 := norm_sub_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (-(1 / z ^ 2))
    have t2 : ‖PeriodPair.weierstrassP L z - IsogenyEstimate.a2 l / 3‖ ≤
        ‖PeriodPair.weierstrassP L z‖ + ‖IsogenyEstimate.a2 l‖ / 3 := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_div]; norm_num
    have t3 : ‖PeriodPair.weierstrassP L z‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖z‖⁻¹ ^ 2 := by
      have := norm_add_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (1 / z ^ 2)
      rw [sub_add_cancel] at this
      calc _ ≤ _ := this
        _ = _ := by rw [one_div, norm_inv, norm_pow, inv_pow]
    have t4 : 252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * W ^ 2 ≤ 252 * (ℓ : ℝ) ^ 2 * W ^ 2 := by
      gcongr
    linarith
  have hS := parts_lemma103 Λ ℓ i ζ
  rw [← hPdef] at hS
  have hS2 : ‖SineProduct Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (2 * P) := by
    rw [show 2 * P = P + P by ring, Real.exp_add, sq]
    exact mul_le_mul hS hS (norm_nonneg _) (Real.exp_pos _).le
  have hSz : ‖SineProduct Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 ≤ 900 * Real.exp (2 * P) * W ^ 2 := by
    by_cases hc : ‖ϖ‖ / 2 ≤ ‖z‖
    · have : ‖z‖⁻¹ ≤ 2 * W := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr hz0) (by positivity)]
        have : (2 * W)⁻¹ = ‖L.ω₁‖ / 2 := by rw [hW]; field_simp
        rw [this]; linarith
      have h4 : ‖z‖⁻¹ ^ 2 ≤ 4 * W ^ 2 := by nlinarith [inv_nonneg.mpr (norm_nonneg z)]
      nlinarith [Real.exp_pos (2 * P), sq_nonneg ‖SineProduct Λ ℓ i ζ‖, sq_nonneg W]
    · have hc' : ‖z‖ < ‖ϖ‖ / 2 := not_le.mp hc
      set ζ0 := y / ϖ with hζ0
      have hy0 : ϖ * ζ0 = y := by rw [hζ0]; field_simp
      have hd : ‖ζ - ζ0‖ = ‖z‖ / ‖ϖ‖ := by
        rw [hzdef, ← hy0, ← mul_sub, norm_mul]; field_simp
      have hd2 : ‖ζ - ζ0‖ < 1 / 2 := by rw [hd, div_lt_iff₀ hϖp]; linarith
      have hI0 : |ζ0.im| < A.StripHeight ℓ + 2 := by
        have h1 := Complex.abs_im_le_norm (ζ - ζ0)
        rw [Complex.sub_im] at h1
        have := abs_sub_abs_le_abs_sub ζ0.im ζ.im
        rw [abs_sub_comm] at h1
        linarith
      have hnear2 := parts_lemma104 Λ ℓ i ζ ζ0 (by rw [hy0]; exact hy) hI0 hd2.le
      rw [← hPdef] at hnear2
      have hz2 : ‖z‖ = ‖ϖ‖ * ‖ζ - ζ0‖ := by rw [hd]; field_simp
      have hpos : 0 < ‖ζ - ζ0‖ := by
        rw [hd]; exact div_pos (norm_pos_iff.mpr hz0) hϖp
      have : ‖SineProduct Λ ℓ i ζ‖ * ‖z‖⁻¹ ≤ 30 * Real.exp P * W := by
        rw [hz2, mul_inv, ← mul_assoc]
        calc ‖SineProduct Λ ℓ i ζ‖ * ‖ϖ‖⁻¹ * ‖ζ - ζ0‖⁻¹ = ‖SineProduct Λ ℓ i ζ‖ * ‖ζ - ζ0‖⁻¹ * ‖ϖ‖⁻¹ := by ring
          _ ≤ 30 * Real.exp P * ‖ϖ‖⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← div_eq_mul_inv, div_le_iff₀ hpos]
            have : 30 * ‖ζ - ζ0‖ * Real.exp P = 30 * Real.exp P * ‖ζ - ζ0‖ := by ring
            linarith
          _ ≤ 30 * Real.exp P * W := by gcongr
      have h5 := mul_le_mul this this (by positivity) (by positivity)
      rw [show 2 * P = P + P by ring, Real.exp_add]
      nlinarith
  unfold SineProductSqMulCoordinate
  rw [if_neg hn, norm_mul, norm_pow]
  calc ‖SineProduct Λ ℓ i ζ‖ ^ 2 * ‖Λ.xz i (ϖ * ζ)‖
      ≤ ‖SineProduct Λ ℓ i ζ‖ ^ 2 * (‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖IsogenyEstimate.a2 l‖ / 3)) := by gcongr
    _ = ‖SineProduct Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 +
          ‖SineProduct Λ ℓ i ζ‖ ^ 2 * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖IsogenyEstimate.a2 l‖ / 3) := by ring
    _ ≤ 900 * Real.exp (2 * P) * W ^ 2 +
          Real.exp (2 * P) * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖IsogenyEstimate.a2 l‖ / 3) := by
        gcongr
    _ = _ := by ring

end Bounds

end IsogenyEstimate.TranscendenceArgument.Items₂

namespace IsogenyEstimate.TranscendenceArgument.Items₂

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.A Filter Topology

lemma num_exp (ℓ Y K x : ℝ) (hl : 46000 ≤ ℓ) (hY : 100 ≤ Y) (hK : 2 * K + 1 ≤ 5 * ℓ * Y)
    (hx : 0 ≤ x) (hx' : x ≤ Y + 3 / 2) :
    2 * ((2 * K + 1) * (Real.pi * (x + Y + 2))) + 3 * ℓ ≤ 71 * ℓ * Y ^ 2 := by
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have h0 : Real.pi * (x + Y + 2) ≤ 3.15 * (2 * Y + 3.5) := by nlinarith
  have h1 : (2 * K + 1) * (Real.pi * (x + Y + 2)) ≤ (5 * ℓ * Y) * (3.15 * (2 * Y + 3.5)) :=
    mul_le_mul hK h0 (by positivity) (by positivity)
  have h2 : 110.25 * Y + 3 ≤ 8 * Y ^ 2 := by nlinarith
  have h3 : ℓ * (110.25 * Y + 3) ≤ ℓ * (8 * Y ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

lemma num_const (ℓ W W1 A : ℝ) (hl : 46000 ≤ ℓ) (hW : 0 ≤ W) (hW' : W ≤ Real.exp (ℓ / 100))
    (hW1 : 0 ≤ W1) (hW1' : W1 ≤ Real.exp (ℓ / 100)) (hA : A ≤ 3 + 1260 * W1 ^ 4) :
    900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ Real.exp (3 * ℓ) := by
  set Q := Real.exp ℓ with hQ
  have hQ1 : 46001 ≤ Q := by have := Real.add_one_le_exp ℓ; linarith
  have hW2 : W ^ 2 ≤ Q := by
    calc W ^ 2 ≤ Real.exp (ℓ / 100) ^ 2 := pow_le_pow_left₀ hW hW' 2
      _ = Real.exp (ℓ / 50) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have hW4 : W1 ^ 4 ≤ Q := by
    calc W1 ^ 4 ≤ Real.exp (ℓ / 100) ^ 4 := pow_le_pow_left₀ hW1 hW1' 4
      _ = Real.exp (ℓ / 25) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have hl2 : ℓ ^ 2 ≤ 4 * Q := by
    have h1 := Real.add_one_le_exp (ℓ / 2)
    have h2 : Real.exp (ℓ / 2) ^ 2 = Q := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
    nlinarith [Real.exp_pos (ℓ / 2)]
  have h3 : Real.exp (3 * ℓ) = Q ^ 3 := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
  rw [h3]
  have hW2' : 0 ≤ W ^ 2 := sq_nonneg W
  have h4 : 252 * ℓ ^ 2 * W ^ 2 ≤ 252 * (4 * Q) * Q := by gcongr
  have hA3 : A / 3 ≤ 1 + 420 * Q := by linarith
  have hsum : 900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ 1008 * Q ^ 2 + 1320 * Q + 1 := by nlinarith
  have h5 : 46001 * Q ^ 2 ≤ Q ^ 3 := by
    rw [pow_succ Q 2]; nlinarith [sq_nonneg Q]
  nlinarith

end IsogenyEstimate.TranscendenceArgument.Items₂

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.A IsogenyEstimate.TranscendenceArgument.Items₂ Filter Topology

theorem Items₂.A3c_of (h2e : IsogenyEstimate.TranscendenceArgument.A.A2e) (h2f : IsogenyEstimate.TranscendenceArgument.A.A2f) : IsogenyEstimate.TranscendenceArgument.A.SineProductUpperBound := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.h46
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  obtain ⟨e1, e2⟩ := h2e l Λ ℓ K1 ι l1 r H
  have hg := good_all Λ ℓ (by linarith) t1 t2 i
  have hc := count_le Λ ℓ H.h46 i hg
  have hτb : ‖(Λ.blk i).ω₂ / (Λ.blk i).ω₁‖ ≤ ℓ := by
    fin_cases i <;> first | simpa [Lat.blk] using t1 | simpa [Lat.blk] using t2
  have hWb : ‖(Λ.blk i).ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) := by
    fin_cases i <;> first | simpa [Lat.blk] using e1 | simpa [Lat.blk] using e2
  have hY : 100 ≤ A.StripHeight ℓ := by
    unfold A.StripHeight; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  have hC := num_const ℓ _ _ _ hl (by positivity) hWb (by positivity) e1 (a2_bound Λ)
  have hϖ := (blk_facts Λ i).1
  refine ⟨fun ζ hζ => (parts_lemma134 Λ ℓ i ζ (by have : |ζ.im| ≤ A.StripHeight ℓ + 1 := hζ; linarith)).differentiableWithinAt,
    fun ζ hζ => ⟨?_, ?_⟩⟩
  · have hS := parts_lemma103 Λ ℓ i ζ
    have hN := num_exp ℓ (A.StripHeight ℓ) (A.SineProductRange Λ ℓ i) |ζ.im| hl hY hc (abs_nonneg _) (by linarith)
    calc ‖SineProduct Λ ℓ i ζ‖ ^ 2 ≤ Real.exp ((2 * A.SineProductRange Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.StripHeight ℓ + 2))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hS 2
      _ = Real.exp (2 * ((2 * A.SineProductRange Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.StripHeight ℓ + 2)))) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hcont := (parts_lemma134 Λ ℓ i ζ (by linarith)).continuousAt
    have htend : Tendsto (fun z => ‖SineProductSqMulCoordinate Λ ℓ i z‖) (𝓝[≠] ζ) (𝓝 ‖SineProductSqMulCoordinate Λ ℓ i ζ‖) :=
      hcont.norm.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ z in 𝓝[≠] ζ, z ≠ ζ := self_mem_nhdsWithin
    have h2 : ∀ᶠ z in 𝓝[≠] ζ, Λ.varpi i * z ∉ ((Λ.blk i).lattice : Set ℂ) \ {Λ.varpi i * ζ} :=
      nhdsWithin_le_nhds (near_ev Λ i ζ)
    have h3 : ∀ᶠ z in 𝓝[≠] ζ, |z.im| < A.StripHeight ℓ + 3 / 2 :=
      nhdsWithin_le_nhds ((continuous_abs.comp Complex.continuous_im).continuousAt.eventually_lt
        continuousAt_const (by have : |ζ.im| ≤ A.StripHeight ℓ + 1 := hζ; show |ζ.im| < _; linarith))
    refine le_of_tendsto htend ?_
    filter_upwards [h1, h2, h3] with z hne hnl him
    have hn : Λ.varpi i * z ∉ (Λ.blk i).lattice :=
      fun hm => hnl ⟨hm, fun he => hne (mul_left_cancel₀ hϖ he)⟩
    have hb := parts_lemma105 Λ ℓ i z him.le hn (by linarith) hτb
    have hN := num_exp ℓ (A.StripHeight ℓ) (A.SineProductRange Λ ℓ i) |z.im| hl hY hc (abs_nonneg _) him.le
    refine hb.trans ?_
    calc _ ≤ Real.exp (2 * ((2 * A.SineProductRange Λ ℓ i + 1) * (Real.pi * (|z.im| + A.StripHeight ℓ + 2)))) *
          Real.exp (3 * ℓ) := by gcongr
      _ = Real.exp (2 * ((2 * A.SineProductRange Λ ℓ i + 1) * (Real.pi * (|z.im| + A.StripHeight ℓ + 2))) + 3 * ℓ) := by
          rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hN

end IsogenyEstimate.TranscendenceArgument

namespace IsogenyEstimate.TranscendenceArgument.Items₂

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.A Filter Topology

section Phi

variable {l : ℂ} (Λ : Lat l) (ℓ : ℕ)

lemma ev_le (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4) :
    ‖ev Λ ℓ i / Λ.varpi i‖ ≤ 1 := by
  obtain ⟨a1, a2⟩ := red_ne _ Λ.red1
  obtain ⟨b1, b2⟩ := red_ne _ Λ.red2
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := Λ.red1.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have m2 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := Λ.red2.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr b1), one_mul] at this; exact this
  have m3 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L1.ω₁‖ :=
    (IsogenyEstimate.TranscendenceArgument.A2a_holds Λ.L2 Λ.red2).2 _ (PeriodPair.mem_lattice.mpr ⟨Λ.M 0 0, Λ.M 0 1, Λ.hM0.symm⟩) a1
  set D := 2 * (Λ.N : ℝ) * ℓ with hD
  have hη : eta Λ ℓ = ‖Λ.L2.ω₁‖ / D := rfl
  by_cases hD0 : D = 0
  · have : ev Λ ℓ i = 0 := by simp [ev, hη, hD0]
    simp [this]
  have hDp : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD0)
  have hN1 : 1 ≤ (Λ.N : ℝ) := by
    rcases Nat.eq_zero_or_pos Λ.N with h | h
    · exact absurd (by rw [hD, h]; simp) hD0
    · exact_mod_cast h
  have hD1 : 1 ≤ D := by rw [hD]; nlinarith
  have key : ∀ (x p : ℝ), 0 < p → ‖Λ.L2.ω₁‖ * x ≤ D * p → |eta Λ ℓ| * x / p ≤ 1 := by
    intro x p hp h
    rw [hη, abs_of_nonneg (by positivity), div_le_one hp, div_mul_eq_mul_div, div_le_iff₀ hDp]
    linarith
  have hM00 := hM 0 1
  have hM11 := hM 1 1
  fin_cases i <;> simp only [ev, Lat.varpi, Lat.w2, Lat.Mw] <;> norm_num
  · refine key _ _ (norm_pos_iff.mpr a1) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 0 1 : ℝ)]
  · refine key _ _ (norm_pos_iff.mpr a2) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 1 1 : ℝ)]
  · have hp : 0 < ‖Λ.L2.ω₂‖ := norm_pos_iff.mpr b2
    rw [hη, abs_of_nonneg (by positivity), div_div, div_le_one (by positivity)]
    nlinarith

lemma parts_lemma154 (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4)
    (t s : ℂ) (hs : ‖s‖ ≤ 1) : |(zt Λ ℓ i t s).im| ≤ |t.im| + 1 := by
  have h1 := ev_le Λ ℓ hM hℓ i
  have e : (zt Λ ℓ i t s).im = t.im + (s * (ev Λ ℓ i / Λ.varpi i)).im := by
    simp only [zt]; rw [mul_div_assoc]; simp
  rw [e]
  have h2 := Complex.abs_im_le_norm (s * (ev Λ ℓ i / Λ.varpi i))
  rw [norm_mul] at h2
  have h3 : ‖s‖ * ‖ev Λ ℓ i / Λ.varpi i‖ ≤ 1 := by nlinarith [norm_nonneg s, norm_nonneg (ev Λ ℓ i / Λ.varpi i)]
  have := abs_add_le t.im (s * (ev Λ ℓ i / Λ.varpi i)).im
  linarith

lemma phi_diff (F : MvPolynomial (Fin 4) ℤ) (g : ℂ → ℂ) (h : ℂ → ℂ) (x : ℂ)
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x)
    (hX : ∀ i, DifferentiableAt ℂ (SineProductSqMulCoordinate Λ ℓ i) (zt Λ ℓ i (g x) (h x))) :
    DifferentiableAt ℂ (fun y => auxiliaryFunction₂ Λ ℓ F (g y) (h y)) x := by
  have hz : ∀ i, DifferentiableAt ℂ (fun y => zt Λ ℓ i (g y) (h y)) x := fun i => by
    unfold zt; fun_prop
  have hS : ∀ i, DifferentiableAt ℂ (fun y => SineProduct Λ ℓ i (zt Λ ℓ i (g y) (h y))) x :=
    fun i => (parts_lemma130 Λ ℓ i _).comp x (hz i)
  have hX' : ∀ i, DifferentiableAt ℂ (fun y => SineProductSqMulCoordinate Λ ℓ i (zt Λ ℓ i (g y) (h y))) x :=
    fun i => by have := (hX i).comp x (hz i); exact this
  unfold auxiliaryFunction₂
  refine DifferentiableAt.fun_sum fun m _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => ((hS i).pow _).mul ((hX' i).pow _)

lemma card_support_le (F : MvPolynomial (Fin 4) ℤ) (hdeg : ∀ i, F.degreeOf i < DegreeParameter ℓ) :
    F.support.card ≤ DegreeParameter ℓ ^ 4 := by
  have h := Finset.card_le_card_of_injOn (s := F.support)
    (t := Fintype.piFinset fun _ : Fin 4 => Finset.range (DegreeParameter ℓ)) (fun m => (m : Fin 4 → ℕ))
    (fun m hm => by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      exact fun i => (MvPolynomial.monomial_le_degreeOf i hm).trans_lt (hdeg i))
    (fun a _ b _ hab => DFunLike.coe_injective hab)
  rw [Fintype.card_piFinset] at h
  simpa using h

lemma num_phi (ℓ : ℕ) (hl : 46000 ≤ ℓ) :
    (DegreeParameter ℓ ^ 4 : ℝ) * 2 ^ VanishingOrderParameter ℓ * Real.exp (71 * ℓ * A.StripHeight ℓ ^ 2) ^ (4 * DegreeParameter ℓ) ≤ M1 ℓ := by
  have hl' : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hl
  have hD4 : DegreeParameter ℓ ^ 4 ≤ 2 ^ VanishingOrderParameter ℓ := by
    calc DegreeParameter ℓ ^ 4 = ℓ ^ 56 := by unfold DegreeParameter; ring
      _ ≤ (2 ^ ℓ) ^ 56 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 56
      _ = 2 ^ (56 * ℓ) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ VanishingOrderParameter ℓ := by
        apply Nat.pow_le_pow_right (by norm_num)
        unfold VanishingOrderParameter DegreeParameter
        have : 1 ≤ ℓ ^ 27 := Nat.one_le_pow _ _ (by omega)
        calc 56 * ℓ ≤ 56 * ℓ * ℓ ^ 27 := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ 2 * 10 ^ 5 * (ℓ ^ 14) ^ 2 := by ring_nf; omega
  have hD4r : (DegreeParameter ℓ ^ 4 : ℝ) ≤ 2 ^ VanishingOrderParameter ℓ := by exact_mod_cast hD4
  have h2 : (2 : ℝ) ^ VanishingOrderParameter ℓ ≤ Real.exp (VanishingOrderParameter ℓ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp 1; linarith) _
  have hE : Real.exp (71 * ℓ * A.StripHeight ℓ ^ 2) ^ (4 * DegreeParameter ℓ) =
      Real.exp ((4 * DegreeParameter ℓ : ℕ) * (71 * ℓ * A.StripHeight ℓ ^ 2)) := by rw [Real.exp_nat_mul]
  rw [hE, M1]
  calc (DegreeParameter ℓ ^ 4 : ℝ) * 2 ^ VanishingOrderParameter ℓ * Real.exp ((4 * DegreeParameter ℓ : ℕ) * (71 * ℓ * A.StripHeight ℓ ^ 2))
      ≤ Real.exp (VanishingOrderParameter ℓ) * Real.exp (VanishingOrderParameter ℓ) * Real.exp ((4 * DegreeParameter ℓ : ℕ) * (71 * ℓ * A.StripHeight ℓ ^ 2)) := by
        have hA : (DegreeParameter ℓ ^ 4 : ℝ) * 2 ^ VanishingOrderParameter ℓ ≤ Real.exp (VanishingOrderParameter ℓ) * Real.exp (VanishingOrderParameter ℓ) :=
          mul_le_mul (hD4r.trans h2) h2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hA (by positivity)
    _ = Real.exp (2 * VanishingOrderParameter ℓ + (4 * DegreeParameter ℓ : ℕ) * (71 * ℓ * A.StripHeight ℓ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (rho ℓ * VanishingOrderParameter ℓ / 2) := by
        apply Real.exp_le_exp.mpr
        unfold rho A.StripHeight VanishingOrderParameter DegreeParameter
        push_cast
        have hd : (0 : ℝ) ≤ (ℓ : ℝ) ^ 28 := by positivity
        have : (4 * (ℓ : ℝ) ^ 14) * (71 * ℓ * ((ℓ : ℝ) ^ 7) ^ 2) = 284 * ℓ * (ℓ : ℝ) ^ 28 := by ring
        rw [this]
        have hu : ((ℓ : ℝ) ^ 14) ^ 2 = (ℓ : ℝ) ^ 28 := by ring
        rw [hu]
        have h5 : 4 * 10 ^ 5 + 284 * (ℓ : ℝ) ≤ 10 ^ 5 * ℓ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h5 hd]

end Phi

end IsogenyEstimate.TranscendenceArgument.Items₂

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.A IsogenyEstimate.TranscendenceArgument.Items₂ Filter Topology

theorem Items₂.A3f_of (h2e : IsogenyEstimate.TranscendenceArgument.A.A2e) (h2f : IsogenyEstimate.TranscendenceArgument.A.A2f) (h2g : IsogenyEstimate.TranscendenceArgument.A.A2g) :
    IsogenyEstimate.TranscendenceArgument.A.A3f := by
  intro l Λ ℓ K1 _ _ ι l1 r H F hdeg hcoef
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.h46
  have hℓ : (1 : ℝ) ≤ ℓ := by linarith
  have hM := h2g l Λ ℓ K1 ι l1 r H
  have h3c := Items₂.A3c_of h2e h2f l Λ ℓ K1 ι l1 r H
  have hX : ∀ i (t s : ℂ), |t.im| ≤ A.StripHeight ℓ → ‖s‖ ≤ 1 →
      DifferentiableAt ℂ (SineProductSqMulCoordinate Λ ℓ i) (zt Λ ℓ i t s) := fun i t s ht hs =>
    parts_lemma134 Λ ℓ i _ (by have := parts_lemma154 Λ ℓ hM hℓ i t s hs; linarith)
  refine ⟨fun s hs t ht => ?_, fun t ht s hs => ?_, fun t s => ?_, fun t s ht hs => ?_⟩
  · exact (phi_diff Λ ℓ F (fun y => y) (fun _ => s) t differentiableAt_id (differentiableAt_const _)
      (fun i => hX i t s ht hs)).differentiableWithinAt
  · have hs' : ‖s‖ ≤ 1 := by simpa using hs
    exact (phi_diff Λ ℓ F (fun _ => t) (fun y => y) s (differentiableAt_const _) differentiableAt_id
      (fun i => hX i t s ht hs')).differentiableWithinAt
  · unfold auxiliaryFunction₂
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : zt Λ ℓ i (t + 1) s = zt Λ ℓ i t s + 1 := by simp only [zt]; ring
    rw [e, pow_mul, pow_mul, parts_lemma131, parts_lemma133]
  · set E := Real.exp (71 * ℓ * A.StripHeight ℓ ^ 2)
    have hE1 : 1 ≤ E := Real.one_le_exp (by unfold A.StripHeight; positivity)
    have hb : ∀ i, ‖SineProduct Λ ℓ i (zt Λ ℓ i t s)‖ ^ 2 ≤ E ∧ ‖SineProductSqMulCoordinate Λ ℓ i (zt Λ ℓ i t s)‖ ≤ E :=
      fun i => (h3c i).2 _ (by have := parts_lemma154 Λ ℓ hM hℓ i t s hs; linarith)
    unfold auxiliaryFunction₂
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ F.support, ‖((F.coeff m : ℤ) : ℂ) *
        ∏ i, SineProduct Λ ℓ i (zt Λ ℓ i t s) ^ (2 * (DegreeParameter ℓ - m i)) * SineProductSqMulCoordinate Λ ℓ i (zt Λ ℓ i t s) ^ m i‖ ≤
        2 ^ VanishingOrderParameter ℓ * E ^ (4 * DegreeParameter ℓ) := by
      intro m hm
      rw [norm_mul, norm_prod]
      have hc : ‖((F.coeff m : ℤ) : ℂ)‖ ≤ 2 ^ VanishingOrderParameter ℓ := by
        rw [Complex.norm_intCast]; exact_mod_cast hcoef m
      have hp : ∏ i, ‖SineProduct Λ ℓ i (zt Λ ℓ i t s) ^ (2 * (DegreeParameter ℓ - m i)) *
          SineProductSqMulCoordinate Λ ℓ i (zt Λ ℓ i t s) ^ m i‖ ≤ ∏ _i : Fin 4, E ^ DegreeParameter ℓ := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have hmi : m i ≤ DegreeParameter ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (hdeg i).le
        rw [norm_mul, norm_pow, norm_pow, pow_mul]
        calc (‖SineProduct Λ ℓ i (zt Λ ℓ i t s)‖ ^ 2) ^ (DegreeParameter ℓ - m i) * ‖SineProductSqMulCoordinate Λ ℓ i (zt Λ ℓ i t s)‖ ^ m i
            ≤ E ^ (DegreeParameter ℓ - m i) * E ^ m i := by
              gcongr
              · exact (hb i).1
              · exact (hb i).2
          _ = E ^ DegreeParameter ℓ := by rw [← pow_add, Nat.sub_add_cancel hmi]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (DegreeParameter ℓ) 4] at hp
      exact mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    calc _ ≤ ∑ _m ∈ F.support, (2 : ℝ) ^ VanishingOrderParameter ℓ * E ^ (4 * DegreeParameter ℓ) := Finset.sum_le_sum hterm
      _ = F.support.card * (2 ^ VanishingOrderParameter ℓ * E ^ (4 * DegreeParameter ℓ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (DegreeParameter ℓ ^ 4 : ℕ) * (2 ^ VanishingOrderParameter ℓ * E ^ (4 * DegreeParameter ℓ)) := by
          gcongr; exact_mod_cast card_support_le ℓ F hdeg
      _ ≤ M1 ℓ := by push_cast; rw [← mul_assoc]; exact num_phi ℓ H.h46

end IsogenyEstimate.TranscendenceArgument
