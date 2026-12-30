import Mathlib
import ZilberPink.ModularCurves.LocalCount.MatrixSize
import ZilberPink.ModularCurves.Analysis.SpanDomination
import ZilberPink.ModularCurves.Analysis.ZeroCount

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H.LargeImaginaryPartRelation

open Metric

noncomputable section

def chi {n : ℕ} (P : ZilberPinkModularCurves.Piece n) (i k : Fin n) (q : ℂ) : ℂ :=
  P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q

def farSet {n : ℕ} (P : ZilberPinkModularCurves.Piece n) (i k : Fin n) (C X : ℝ) : Set ℂ :=
  {u | u ∈ ZilberPinkModularCurves.R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
    ZilberPinkModularCurves.MobiusRel g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → NotScalar g)}

theorem cuspRelationBound_le (c x1 d y1 y2 N : ℝ) (hy1 : 0 < y1) (hy2 : 0 ≤ y2)
    (key : y2 * ((c * x1 + d) ^ 2 + (c * y1) ^ 2) = N * y1) : c ^ 2 * y1 * y2 ≤ N := by
  have : y2 * (c * y1) ^ 2 ≤ y2 * ((c * x1 + d) ^ 2 + (c * y1) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hy2
  have h : y1 * (c ^ 2 * y1 * y2) ≤ y1 * N := by
    calc y1 * (c ^ 2 * y1 * y2) = y2 * (c * y1) ^ 2 := by ring
      _ ≤ y2 * ((c * x1 + d) ^ 2 + (c * y1) ^ 2) := this
      _ = y1 * N := by rw [key]; ring
  exact le_of_mul_le_mul_left h hy1

theorem far_point {n : ℕ} (P : ZilberPinkModularCurves.Piece n) (i k : Fin n) (u : ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℤ) (X C0 : ℝ) (hC1 : 1 ≤ P.y0 * C0) (hC2 : 2 * |P.B| ≤ C0)
    (hX : 1 ≤ X) (hu : u ∈ ZilberPinkModularCurves.R) (hIm : C0 * X < u.im)
    (hrel : ZilberPinkModularCurves.MobiusRel g (P.β u i) (P.β u k)) (hdet : (g.det : ℝ) ≤ X)
    (hpos : 0 < P.e i ∨ 0 < P.e k) (hns : i = k → NotScalar g) :
    0 < P.e i ∧ 0 < P.e k ∧ i ≠ k ∧ g 1 1 ≠ 0 ∧ |(g 1 1 : ℝ)| ≤ X ∧
      chi P i k (ZilberPinkModularCurves.ee u) = (((g 0 1 : ℝ) / (g 1 1 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨hre, him⟩ := mobiusRel_re_im hrel
  obtain ⟨hx1, hy1⟩ := beta_bounds P hu i
  obtain ⟨hx2, hy2⟩ := beta_bounds P hu k
  have hy0 := P.y0_pos
  have hIm1 : 1 ≤ u.im := hu.2.2
  have hupos : 0 < u.im := by linarith
  have hei0 : (0 : ℝ) ≤ (P.e i : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hupos.le
  have hek0 : (0 : ℝ) ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hupos.le
  have hy1p : 0 < (P.β u i).im := by linarith
  have hy2p : 0 < (P.β u k).im := by linarith
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hN : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have key := key_identity _ _ _ _ _ _ _ _ hre him
  rw [← hdet'] at key
  have hX0 : 0 < X := by linarith
  have hCX : X ≤ P.y0 * C0 * X := le_mul_of_one_le_left hX0.le hC1
  have hc : g 1 0 = 0 := by
    by_contra hc
    have hc1 : 1 ≤ |(g 1 0 : ℝ)| := (int_zero_or_one_le _).resolve_left (by exact_mod_cast hc)
    have hc2 : 1 ≤ (g 1 0 : ℝ) ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have hcyy := cuspRelationBound_le _ _ _ _ _ _ hy1p hy2p.le key
    have h1 : (P.β u i).im * (P.β u k).im ≤ (g 1 0 : ℝ) ^ 2 * (P.β u i).im * (P.β u k).im := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hc2
    have h3 : X < (P.β u i).im * (P.β u k).im := by
      rcases hpos with he | he
      · have he1 : (1 : ℝ) ≤ P.e i := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u i).im := by nlinarith
        have h5 : (P.β u i).im * P.y0 ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_left (by linarith) hy1p.le
        have h6 : C0 * X * P.y0 < (P.β u i).im * P.y0 :=
          mul_lt_mul_of_pos_right (by linarith) hy0
        nlinarith
      · have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u k).im := by nlinarith
        have h5 : P.y0 * (P.β u k).im ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_right (by linarith) hy2p.le
        have h6 : P.y0 * (C0 * X) < P.y0 * (P.β u k).im :=
          mul_lt_mul_of_pos_left (by linarith) hy0
        nlinarith
    linarith
  have hcR : (g 1 0 : ℝ) = 0 := by exact_mod_cast hc
  rw [hcR] at hre him hdet'
  simp only [zero_mul, zero_add, mul_zero, sub_zero, add_zero] at hre him hdet'
  have had : (0 : ℝ) < (g 0 0 : ℝ) * g 1 1 := by rw [← hdet']; exact hN
  have ha0 : g 0 0 ≠ 0 := by
    intro h; rw [show (g 0 0 : ℝ) = 0 by exact_mod_cast h] at had; simp at had
  have hd0 : g 1 1 ≠ 0 := by
    intro h; rw [show (g 1 1 : ℝ) = 0 by exact_mod_cast h] at had; simp at had
  have ha1 : 1 ≤ |(g 0 0 : ℝ)| := (int_zero_or_one_le _).resolve_left (by exact_mod_cast ha0)
  have hd1 : 1 ≤ |(g 1 1 : ℝ)| := (int_zero_or_one_le _).resolve_left (by exact_mod_cast hd0)
  have hadX : |(g 0 0 : ℝ)| * |(g 1 1 : ℝ)| ≤ X := by
    rw [← abs_mul, abs_of_pos had, ← hdet']; exact hdet
  have haX : |(g 0 0 : ℝ)| ≤ X :=
    (le_mul_of_one_le_right (abs_nonneg _) hd1).trans hadX
  have hdX : |(g 1 1 : ℝ)| ≤ X :=
    (le_mul_of_one_le_left (abs_nonneg _) ha1).trans hadX
  have hm : g 0 0 * (P.e i : ℤ) = g 1 1 * (P.e k : ℤ) := by
    by_contra hm
    have hm0 : g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ) ≠ 0 := sub_ne_zero.2 hm
    have hm1 := (int_zero_or_one_le (g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ))).resolve_left
      (by exact_mod_cast hm0)
    push_cast at hm1
    rw [beta_im, beta_im] at him
    have hsi : |(P.φ i (ZilberPinkModularCurves.ee u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (phi_norm_le P hupos i)
    have hsk : |(P.φ k (ZilberPinkModularCurves.ee u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (phi_norm_le P hupos k)
    have hlin : ((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im =
        (g 1 1 : ℝ) * (P.φ k (ZilberPinkModularCurves.ee u)).im - g 0 0 * (P.φ i (ZilberPinkModularCurves.ee u)).im := by
      linear_combination him
    have hB : |(g 1 1 : ℝ) * (P.φ k (ZilberPinkModularCurves.ee u)).im - g 0 0 * (P.φ i (ZilberPinkModularCurves.ee u)).im| ≤
        2 * |P.B| * X := by
      calc _ ≤ |(g 1 1 : ℝ) * (P.φ k (ZilberPinkModularCurves.ee u)).im| + |(g 0 0 : ℝ) * (P.φ i (ZilberPinkModularCurves.ee u)).im| :=
            abs_sub _ _
        _ = |(g 1 1 : ℝ)| * |(P.φ k (ZilberPinkModularCurves.ee u)).im| + |(g 0 0 : ℝ)| * |(P.φ i (ZilberPinkModularCurves.ee u)).im| := by
            rw [abs_mul, abs_mul]
        _ ≤ X * |P.B| + X * |P.B| := by
            apply add_le_add
            · exact mul_le_mul hdX hsk (abs_nonneg _) hX0.le
            · exact mul_le_mul haX hsi (abs_nonneg _) hX0.le
        _ = 2 * |P.B| * X := by ring
    have h7 : u.im ≤ |((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im| := by
      rw [abs_mul, abs_of_pos hupos]
      exact le_mul_of_one_le_left hupos.le hm1
    rw [hlin] at h7
    have h8 : 2 * |P.B| * X ≤ C0 * X := mul_le_mul_of_nonneg_right hC2 hX0.le
    linarith
  have hek : 0 < P.e k := by
    by_contra h
    have h0 : P.e k = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, mul_eq_zero, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact ha0 h1
    · rcases hpos with h2 | h2 <;> omega
  have hei : 0 < P.e i := by
    by_contra h
    have h0 : P.e i = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, zero_eq_mul, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact hd0 h1
    · omega
  have hik : i ≠ k := by
    intro hik
    subst hik
    have had' : g 0 0 = g 1 1 := by
      have hpe : (P.e i : ℤ) ≠ 0 := by exact_mod_cast hei.ne'
      exact mul_right_cancel₀ hpe hm
    have hadR : (g 0 0 : ℝ) = g 1 1 := by exact_mod_cast had'
    have hb : (g 0 1 : ℝ) = 0 := by rw [hadR] at hre; linarith
    have hb' : g 0 1 = 0 := by exact_mod_cast hb
    apply hns rfl
    refine ⟨g 0 0, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply] <;> simp [hc, hb', had']
  refine ⟨hei, hek, hik, hd0, hdX, ?_⟩
  have h2 := hrel.2
  have hcC : (g 1 0 : ℂ) = 0 := by exact_mod_cast hc
  rw [hcC, zero_mul, zero_add] at h2
  simp only [ZilberPinkModularCurves.Piece.β] at h2
  have hmC : (g 0 0 : ℂ) * (P.e i : ℂ) = (g 1 1 : ℂ) * (P.e k : ℂ) := by exact_mod_cast hm
  have heiC : (P.e i : ℂ) ≠ 0 := by exact_mod_cast hei.ne'
  have hdC : (g 1 1 : ℂ) ≠ 0 := by exact_mod_cast hd0
  have hr : (P.e k : ℂ) / (P.e i : ℂ) * (g 1 1 : ℂ) = (g 0 0 : ℂ) := by
    rw [div_mul_eq_mul_div, div_eq_iff heiC]
    linear_combination (-1 : ℂ) * hmC
  unfold chi
  push_cast
  rw [eq_div_iff hdC]
  linear_combination (-1 : ℂ) * h2 + u * hmC - P.φ i (ZilberPinkModularCurves.ee u) * hr


theorem eq_of_qParamOne_eq_of_re {u u' : ℂ} (hu : u ∈ ZilberPinkModularCurves.R) (hu' : u' ∈ ZilberPinkModularCurves.R) (h : ZilberPinkModularCurves.ee u = ZilberPinkModularCurves.ee u')
    (hre : (u.re = 1 ∧ u'.re = 1) ∨ (u.re ≠ 1 ∧ u'.re ≠ 1)) : u = u' := by
  unfold ZilberPinkModularCurves.ee at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm' : u = u' + m := by
    apply mul_left_cancel₀ h2pi
    rw [hm]; ring
  have hre' : u.re = u'.re + m := by rw [hm']; simp
  obtain ⟨a0, a1, _⟩ := hu
  obtain ⟨b0, b1, _⟩ := hu'
  have hm0 : m = 0 := by
    rcases hre with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (m : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have h1' : u.re < 1 := lt_of_le_of_ne a1 h1
      have h2' : u'.re < 1 := lt_of_le_of_ne b1 h2
      have hlt : (m : ℝ) < 1 := by linarith
      have hgt : (-1 : ℝ) < m := by linarith
      have hlt' : m < 1 := by exact_mod_cast hlt
      have hgt' : -1 < m := by exact_mod_cast hgt
      omega
  rw [hm', hm0]; simp

theorem count_R (Z : Set ℂ) : (ZilberPinkModularCurves.R ∩ ZilberPinkModularCurves.ee ⁻¹' Z).encard ≤ 2 * Z.encard := by
  set T := ZilberPinkModularCurves.R ∩ ZilberPinkModularCurves.ee ⁻¹' Z
  have hsplit : T = (T ∩ {u | u.re = 1}) ∪ (T ∩ {u | u.re ≠ 1}) := by
    ext u; by_cases h : u.re = 1 <;> simp [h]
  have h1 : (T ∩ {u | u.re = 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn ZilberPinkModularCurves.ee (T ∩ {u | u.re = 1}) := by
      intro u hu u' hu' h
      exact eq_of_qParamOne_eq_of_re hu.1.1 hu'.1.1 h (Or.inl ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  have h2 : (T ∩ {u | u.re ≠ 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn ZilberPinkModularCurves.ee (T ∩ {u | u.re ≠ 1}) := by
      intro u hu u' hu' h
      exact eq_of_qParamOne_eq_of_re hu.1.1 hu'.1.1 h (Or.inr ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  rw [hsplit, two_mul]
  exact (Set.encard_union_le _ _).trans (add_le_add h1 h2)

theorem rat_eq (b d b0 d0 : ℤ) (hd : d ≠ 0) (hd0 : d0 ≠ 0) (X : ℝ) (hdX : |(d : ℝ)| ≤ X)
    (hd0X : |(d0 : ℝ)| ≤ X) (h : |(b : ℝ) / d - b0 / d0| < 1 / X ^ 2) :
    (b : ℝ) / d = b0 / d0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hd0R : (d0 : ℝ) ≠ 0 := by exact_mod_cast hd0
  by_contra hne
  have heq : (b : ℝ) / d - b0 / d0 = ((b * d0 - b0 * d : ℤ) : ℝ) / ((d : ℝ) * d0) := by
    push_cast; field_simp
  have hm : b * d0 - b0 * d ≠ 0 := by
    intro hm
    apply hne
    rw [div_eq_div_iff hdR hd0R]
    have : ((b * d0 - b0 * d : ℤ) : ℝ) = 0 := by exact_mod_cast hm
    push_cast at this
    linarith
  have hm1 := (int_zero_or_one_le (b * d0 - b0 * d)).resolve_left (by exact_mod_cast hm)
  rw [heq, abs_div, abs_mul] at h
  have hpos : 0 < |(d : ℝ)| * |(d0 : ℝ)| := mul_pos (abs_pos.2 hdR) (abs_pos.2 hd0R)
  have hX0 : 0 ≤ X := (abs_nonneg _).trans hdX
  have hle : |(d : ℝ)| * |(d0 : ℝ)| ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul hdX hd0X (abs_nonneg _) hX0
  have h3 : 1 / X ^ 2 ≤ 1 / (|(d : ℝ)| * |(d0 : ℝ)|) := one_div_le_one_div_of_le hpos hle
  have h4 : 1 / (|(d : ℝ)| * |(d0 : ℝ)|) ≤ |((b * d0 - b0 * d : ℤ) : ℝ)| / (|(d : ℝ)| * |(d0 : ℝ)|) :=
    div_le_div_of_nonneg_right hm1 hpos.le
  linarith

theorem exp_small (C X t : ℝ) (hC : 1 ≤ C) (hX : 1 ≤ X) (ht : C * X < t) :
    Real.exp (-2 * Real.pi * t) < 1 / C ∧ 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t) < 1 := by
  have hE : Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) = 1 := by
    rw [← Real.exp_add, show 2 * Real.pi * t + -2 * Real.pi * t = 0 by ring, Real.exp_zero]
  have hpi := Real.pi_gt_three
  have hCX : C ≤ C * X := le_mul_of_one_le_right (by linarith) hX
  have ht0 : 0 < t := by linarith
  have hep := Real.exp_pos (-2 * Real.pi * t)
  have hq := Real.quadratic_le_exp_of_nonneg (x := 2 * Real.pi * t) (by positivity)
  constructor
  · have h1 : C < Real.exp (2 * Real.pi * t) := by nlinarith
    rw [lt_div_iff₀ (by linarith)]
    calc Real.exp (-2 * Real.pi * t) * C < Real.exp (-2 * Real.pi * t) * Real.exp (2 * Real.pi * t) :=
          mul_lt_mul_of_pos_left h1 hep
      _ = 1 := by rw [mul_comm, hE]
  · have h2 : (C * X) ^ 2 < t ^ 2 := by
      have : 0 ≤ C * X := by positivity
      nlinarith
    have h3 : C * X ^ 2 ≤ (C * X) ^ 2 := by
      have : C * X ^ 2 ≤ C * (C * X ^ 2) := le_mul_of_one_le_left (by positivity) hC
      nlinarith
    have hpi2 : 1 ≤ Real.pi ^ 2 := by nlinarith
    have h4 : 2 * t ^ 2 ≤ (2 * Real.pi * t) ^ 2 / 2 := by
      have : t ^ 2 ≤ Real.pi ^ 2 * t ^ 2 := le_mul_of_one_le_left (sq_nonneg t) hpi2
      calc 2 * t ^ 2 ≤ 2 * (Real.pi ^ 2 * t ^ 2) := by linarith
        _ = (2 * Real.pi * t) ^ 2 / 2 := by ring
    have h1 : 2 * C * X ^ 2 < Real.exp (2 * Real.pi * t) := by nlinarith
    calc 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t)
        < Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) := mul_lt_mul_of_pos_right h1 hep
      _ = 1 := hE

theorem chi_diff {n : ℕ} (P : ZilberPinkModularCurves.Piece n) (i k : Fin n) :
    DifferentiableOn ℂ (chi P i k) (ball 0 1) :=
  (P.diff k).sub ((differentiableOn_const _).mul (P.diff i))

theorem chi_bound {n : ℕ} (P : ZilberPinkModularCurves.Piece n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖chi P i k q‖ ≤ |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ (P.e k : ℝ) / (P.e i : ℝ) := by positivity
  have h1 := (P.bound k q hq).trans (le_abs_self P.B)
  have h2 := (P.bound i q hq).trans (le_abs_self P.B)
  unfold chi
  calc ‖P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖
      ≤ ‖P.φ k q‖ + ‖(((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖ := norm_sub_le _ _
    _ = ‖P.φ k q‖ + (P.e k : ℝ) / (P.e i : ℝ) * ‖P.φ i q‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    _ ≤ |P.B| + (P.e k : ℝ) / (P.e i : ℝ) * |P.B| := by
        apply add_le_add h1
        exact mul_le_mul_of_nonneg_left h2 hr0
    _ = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by ring

theorem chi_close {n : ℕ} (P : ZilberPinkModularCurves.Piece n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖chi P i k q - chi P i k 0‖ ≤ 2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))) * ‖q‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmaps : Set.MapsTo (chi P i k) (ball 0 1)
      (closedBall (chi P i k 0) (2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))))) := by
    intro z hz
    rw [mem_closedBall]
    calc dist (chi P i k z) (chi P i k 0) ≤ ‖chi P i k z‖ + ‖chi P i k 0‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := by linarith [chi_bound P i k z hz, chi_bound P i k 0 h0]
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (chi_diff P i k) hmaps hq
  rw [dist_eq_norm, dist_zero_right, div_one] at this
  exact this

theorem chi_nonconst {n : ℕ} (P : ZilberPinkModularCurves.Piece n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : ZilberPinkModularCurves.Indep P S₀) (hi : i ∈ S₀) (hk : k ∈ S₀) (hik : i ≠ k) (hei : 0 < P.e i)
    (v0 : ℂ) : ∃ q ∈ ball (0 : ℂ) 1, chi P i k q ≠ v0 := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  let r : ℂ := (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ)
  let Q : MvPolynomial S₀ ℂ := MvPolynomial.X ⟨k, hk⟩ - MvPolynomial.C r * MvPolynomial.X ⟨i, hi⟩ -
    MvPolynomial.C v0
  have heiC : (P.e i : ℂ) ≠ 0 := by exact_mod_cast hei.ne'
  have hr : r * (P.e i : ℂ) = (P.e k : ℂ) := by
    simp only [r]; push_cast; field_simp
  have hQ : Q = 0 := by
    apply hind
    intro u hu
    have hq := hcon (ZilberPinkModularCurves.ee u) (expTwoPiI_mem_ball_of_im_pos hu)
    simp only [Q, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, ZilberPinkModularCurves.Piece.β]
    unfold chi at hq
    linear_combination hq - u * hr
  have hev := congrArg (MvPolynomial.eval (fun s : S₀ => if (s : Fin n) = k then v0 + 1 else 0)) hQ
  simp [Q, hik] at hev

end


open ZilberPinkModularCurves.A in
theorem far_main {n : ℕ} (P : ZilberPinkModularCurves.Piece n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : ZilberPinkModularCurves.Indep P S₀) (hi : i ∈ S₀ ∨ P.e i = 0) (hk : k ∈ S₀ ∨ P.e k = 0)
    (hpos : 0 < P.e i ∨ 0 < P.e k) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (farSet P i k C X).Finite ∧ ((farSet P i k C X).ncard : ℝ) ≤ C := by
  have hy0 := P.y0_pos
  have hB0 := abs_nonneg P.B
  have hiy : 0 < 1 / P.y0 := one_div_pos.2 hy0
  by_cases hmain : 0 < P.e i ∧ 0 < P.e k ∧ i ≠ k
  swap
  · refine ⟨1 / P.y0 + 2 * |P.B|, fun X hX => ?_⟩
    have hC1 : 1 ≤ P.y0 * (1 / P.y0 + 2 * |P.B|) := by
      rw [mul_add, mul_one_div_cancel hy0.ne']
      have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B|)
      linarith
    have hempty : farSet P i k (1 / P.y0 + 2 * |P.B|) X = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro u ⟨hu, hIm, g, hrel, hdet, hns⟩
      obtain ⟨h1, h2, h3, -⟩ :=
        far_point P i k u g X _ hC1 (by linarith) hX hu hIm hrel hdet hpos hns
      exact hmain ⟨h1, h2, h3⟩
    rw [hempty, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    positivity
  obtain ⟨hei, hek, hik⟩ := hmain
  have hiS : i ∈ S₀ := hi.resolve_right hei.ne'
  have hkS : k ∈ S₀ := hk.resolve_right hek.ne'
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨μ, κ, hA⟩ := taylorDominationCompact_holds 2 ![fun _ => (1 : ℂ), chi P i k] (ball 0 1) {0} (1 / 4)
    isOpen_ball ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
    (by
      intro j
      fin_cases j
      · exact differentiableOn_const _
      · exact chi_diff P i k)
    isCompact_singleton (by norm_num) (by norm_num)
    (by
      intro ζ hζ
      rw [Set.mem_singleton_iff.1 hζ]
      exact ball_subset_ball (by norm_num))
  have hsum : ∀ v0 q : ℂ,
      ∑ j, (![-v0, 1] : Fin 2 → ℂ) j * (![fun _ => (1 : ℂ), chi P i k] : Fin 2 → ℂ → ℂ) j q =
        chi P i k q - v0 := by
    intro v0 q
    simp [Fin.sum_univ_two]
    ring
  have hTD : ∀ v0 : ℂ, TaylorDomination μ κ (1 / 4)
      (fun q => ∑ j, (![-v0, 1] : Fin 2 → ℂ) j *
        (![fun _ => (1 : ℂ), chi P i k] : Fin 2 → ℂ → ℂ) j q) 0 := by
    intro v0
    obtain ⟨q, hq, hne⟩ := chi_nonconst P S₀ i k hind hiS hkS hik hei v0
    exact hA _ ⟨q, hq, by rw [hsum]; exact sub_ne_zero.2 hne⟩ 0 (Set.mem_singleton 0)
  have hκ : 1 ≤ κ := (hTD 0).1
  have hθ : 0 < theta μ κ := by
    unfold theta
    have : 0 < κ := by linarith
    positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = 1 / P.y0 + 2 * |P.B| + (2 * M + 1) + 4 / theta μ κ + 2 * (μ : ℝ) := ⟨_, rfl⟩
  have h4θ : 0 < 4 / theta μ κ := by positivity
  have hμ0 : (0 : ℝ) ≤ 2 * (μ : ℝ) := by positivity
  have h1C : 1 ≤ C := by rw [hC]; linarith
  have hC1 : 1 ≤ P.y0 * C := by
    have : P.y0 * C = 1 + P.y0 * (2 * |P.B| + (2 * M + 1) + 4 / theta μ κ + 2 * (μ : ℝ)) := by
      rw [hC]; field_simp; ring
    rw [this]
    have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B| + (2 * M + 1) +
      4 / theta μ κ + 2 * (μ : ℝ))
    linarith
  have hC2 : 2 * |P.B| ≤ C := by rw [hC]; linarith
  have hC3 : 2 * M ≤ C := by rw [hC]; linarith
  have hC4 : 4 / theta μ κ ≤ C := by rw [hC]; linarith
  have hC5 : 2 * (μ : ℝ) ≤ C := by rw [hC]; linarith
  refine ⟨C, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hpt : ∀ u ∈ farSet P i k C X, ∃ b d : ℤ, d ≠ 0 ∧ |(d : ℝ)| ≤ X ∧
      chi P i k (ZilberPinkModularCurves.ee u) = (((b : ℝ) / (d : ℝ) : ℝ) : ℂ) ∧
        ‖ZilberPinkModularCurves.ee u‖ < theta μ κ * (1 / 4) ∧
          ‖chi P i k (ZilberPinkModularCurves.ee u) - chi P i k 0‖ < 1 / (2 * X ^ 2) := by
    rintro u ⟨hu, hIm, g, hrel, hdet, hns⟩
    obtain ⟨-, -, -, hd0, hdX, hχ⟩ := far_point P i k u g X C hC1 hC2 hX hu hIm hrel hdet hpos hns
    obtain ⟨he1, he2⟩ := exp_small C X u.im h1C hX hIm
    have hnorm : ‖ZilberPinkModularCurves.ee u‖ = Real.exp (-2 * Real.pi * u.im) := ZilberPinkModularCurves.norm_expTwoPiI₄ u
    refine ⟨g 0 1, g 1 1, hd0, hdX, hχ, ?_, ?_⟩
    · rw [hnorm]
      have h5 : 1 / C ≤ theta μ κ * (1 / 4) := by
        rw [one_div_le (by linarith) (by positivity)]
        calc 1 / (theta μ κ * (1 / 4)) = 4 / theta μ κ := by field_simp
          _ ≤ C := hC4
      linarith
    · have hcl := chi_close P i k (ZilberPinkModularCurves.ee u) (expTwoPiI_mem_ball_of_im_pos (by linarith [hu.2.2]))
      rw [← hM, hnorm] at hcl
      have hep := Real.exp_pos (-2 * Real.pi * u.im)
      have h6 : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) < 1 := by
        have : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) ≤
            2 * C * X ^ 2 * Real.exp (-2 * Real.pi * u.im) := by
          have h7 : 0 ≤ Real.exp (-2 * Real.pi * u.im) * (X ^ 2) := by positivity
          nlinarith
        linarith
      have h8 : 2 * M * Real.exp (-2 * Real.pi * u.im) < 1 / (2 * X ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; exact h6
      linarith
  by_cases hne : (farSet P i k C X).Nonempty
  · obtain ⟨u0, hu0⟩ := hne
    obtain ⟨b0, d0, hd00, hd0X, hχ0, -, hcl0⟩ := hpt u0 hu0
    have hZ := zeroCount_holds μ κ (1 / 4) _ 0 (by norm_num) (hTD (chi P i k (ZilberPinkModularCurves.ee u0)))
    have hsub : farSet P i k C X ⊆ ZilberPinkModularCurves.R ∩ ZilberPinkModularCurves.ee ⁻¹'
        {z | z ∈ ball (0 : ℂ) (theta μ κ * (1 / 4)) ∧
          (fun q => ∑ j, (![-(chi P i k (ZilberPinkModularCurves.ee u0)), 1] : Fin 2 → ℂ) j *
            (![fun _ => (1 : ℂ), chi P i k] : Fin 2 → ℂ → ℂ) j q) z = 0} := by
      intro u hu
      obtain ⟨b, d, hd0, hdX, hχ, hsmall, hcl⟩ := hpt u hu
      refine ⟨hu.1, mem_ball_zero_iff.2 hsmall, ?_⟩
      show ∑ j, _ = 0
      rw [hsum, sub_eq_zero]
      have hclose : |(b : ℝ) / d - b0 / d0| < 1 / X ^ 2 := by
        have h9 : ((((b : ℝ) / d - b0 / d0 : ℝ)) : ℂ) =
            chi P i k (ZilberPinkModularCurves.ee u) - chi P i k (ZilberPinkModularCurves.ee u0) := by
          rw [hχ, hχ0]; push_cast; ring
        have h10 : ‖chi P i k (ZilberPinkModularCurves.ee u) - chi P i k (ZilberPinkModularCurves.ee u0)‖ ≤
            ‖chi P i k (ZilberPinkModularCurves.ee u) - chi P i k 0‖ + ‖chi P i k (ZilberPinkModularCurves.ee u0) - chi P i k 0‖ := by
          have := norm_sub_le (chi P i k (ZilberPinkModularCurves.ee u) - chi P i k 0)
            (chi P i k (ZilberPinkModularCurves.ee u0) - chi P i k 0)
          rwa [sub_sub_sub_cancel_right] at this
        have h11 : 1 / (2 * X ^ 2) + 1 / (2 * X ^ 2) = 1 / X ^ 2 := by
          field_simp; ring
        rw [← Real.norm_eq_abs, ← Complex.norm_real, h9]
        linarith
      have hreal := rat_eq b d b0 d0 hd0 hd00 X hdX hd0X hclose
      rw [hχ, hχ0, hreal]
    have henc : (farSet P i k C X).encard ≤ ((2 * μ : ℕ) : ℕ∞) := by
      refine (Set.encard_le_encard hsub).trans ((count_R _).trans ?_)
      push_cast
      gcongr
    refine ⟨Set.finite_of_encard_le_coe henc, ?_⟩
    have hnc : (farSet P i k C X).ncard ≤ 2 * μ := by
      rw [Set.ncard_def]
      exact ENat.toNat_le_of_le_natCast henc
    have : ((farSet P i k C X).ncard : ℝ) ≤ 2 * (μ : ℝ) := by exact_mod_cast hnc
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    linarith

end ZilberPinkModularCurves.H.LargeImaginaryPartRelation

namespace ZilberPinkModularCurves.H

theorem cuspRelationCount_holds : H7b := by
  intro n P S₀ i k hind hi hk hpos
  exact ZilberPinkModularCurves.H.LargeImaginaryPartRelation.far_main P S₀ i k hind hi hk hpos

end ZilberPinkModularCurves.H
