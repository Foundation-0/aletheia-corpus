import Mathlib
import ZilberPink.ModularCurves.LocalCount.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H.LargeImaginaryPartRelation

open Metric

theorem expTwoPiI_mem_ball_of_im_pos {u : ℂ} (hu : 0 < u.im) : ZilberPinkModularCurves.ee u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, ZilberPinkModularCurves.norm_expTwoPiI₄]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
    _ = 1 := Real.exp_zero

theorem beta_re {n : ℕ} (P : ZilberPinkModularCurves.Piece n) (u : ℂ) (k : Fin n) :
    (P.β u k).re = (P.e k : ℝ) * u.re + (P.φ k (ZilberPinkModularCurves.ee u)).re := by
  simp [ZilberPinkModularCurves.Piece.β]

theorem beta_im {n : ℕ} (P : ZilberPinkModularCurves.Piece n) (u : ℂ) (k : Fin n) :
    (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (ZilberPinkModularCurves.ee u)).im := by
  simp [ZilberPinkModularCurves.Piece.β]

theorem phi_norm_le {n : ℕ} (P : ZilberPinkModularCurves.Piece n) {u : ℂ} (hu : 0 < u.im) (k : Fin n) :
    ‖P.φ k (ZilberPinkModularCurves.ee u)‖ ≤ |P.B| :=
  (P.bound k _ (expTwoPiI_mem_ball_of_im_pos hu)).trans (le_abs_self _)

theorem beta_bounds {n : ℕ} (P : ZilberPinkModularCurves.Piece n) {u : ℂ} (hu : u ∈ ZilberPinkModularCurves.R) (k : Fin n) :
    |(P.β u k).re| ≤ (∑ j, (P.e j : ℝ)) + |P.B| ∧
      (P.e k : ℝ) * u.im + P.y0 ≤ (P.β u k).im := by
  obtain ⟨h0, h1, h2⟩ := hu
  have hpos : 0 < u.im := by linarith
  have hφ := phi_norm_le P hpos k
  have hek : (P.e k : ℝ) ≤ ∑ j, (P.e j : ℝ) :=
    Finset.single_le_sum (f := fun j => (P.e j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_univ k)
  have he0 : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  constructor
  · rw [beta_re]
    have h3 := Complex.abs_re_le_norm (P.φ k (ZilberPinkModularCurves.ee u))
    have h4 : |(P.e k : ℝ) * u.re| ≤ P.e k := by
      rw [abs_mul, abs_of_nonneg he0, abs_of_nonneg h0]
      nlinarith
    calc |(P.e k : ℝ) * u.re + (P.φ k (ZilberPinkModularCurves.ee u)).re|
        ≤ |(P.e k : ℝ) * u.re| + |(P.φ k (ZilberPinkModularCurves.ee u)).re| := abs_add_le _ _
      _ ≤ (∑ j, (P.e j : ℝ)) + |P.B| := by linarith
  · rw [beta_im]
    have := P.im_ge k _ (expTwoPiI_mem_ball_of_im_pos hpos)
    linarith

theorem mobiusRel_re_im {g : Matrix (Fin 2) (Fin 2) ℤ} {z w : ℂ} (h : ZilberPinkModularCurves.MobiusRel g z w) :
    (g 0 0 : ℝ) * z.re + g 0 1 = w.re * ((g 1 0 : ℝ) * z.re + g 1 1) - w.im * ((g 1 0 : ℝ) * z.im) ∧
      (g 0 0 : ℝ) * z.im = w.im * ((g 1 0 : ℝ) * z.re + g 1 1) + w.re * ((g 1 0 : ℝ) * z.im) := by
  have h2 := h.2
  constructor
  · have := congrArg Complex.re h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith
  · have := congrArg Complex.im h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith

theorem int_zero_or_one_le (m : ℤ) : (m : ℝ) = 0 ∨ 1 ≤ |(m : ℝ)| := by
  rcases eq_or_ne m 0 with h | h
  · left; simp [h]
  · right
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs h
    rw [← Int.cast_abs]
    exact_mod_cast this

theorem key_identity (a b c d x1 y1 x2 y2 : ℝ)
    (hre : a * x1 + b = x2 * (c * x1 + d) - y2 * (c * y1))
    (him : a * y1 = y2 * (c * x1 + d) + x2 * (c * y1)) :
    y2 * ((c * x1 + d) ^ 2 + (c * y1) ^ 2) = (a * d - b * c) * y1 := by
  linear_combination (-(c * x1 + d)) * him + (c * y1) * hre

theorem poly_facts (A X : ℝ) (hA : 1 ≤ A) (hX : 1 ≤ X) :
    A * X + A ^ 2 * X * A ≤ 2 * A ^ 3 * X ^ 2 ∧ A * X * (A * X) + A * (A * X) ≤ 2 * A ^ 2 * X ^ 2 ∧
      A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A ≤ 4 * A ^ 4 * X ^ 2 ∧
        2 * A ^ 3 * X ^ 2 ≤ 4 * A ^ 4 * X ^ 2 ∧ A ^ 2 * X ≤ 4 * A ^ 4 * X ^ 2 ∧
          X ≤ 4 * A ^ 4 * X ^ 2 ∧ 2 * A * X ≤ 4 * A ^ 4 * X ^ 2 := by
  have hXX : X ≤ X ^ 2 := by nlinarith
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have hA3 : A ^ 2 ≤ A ^ 3 := by nlinarith
  have hA34 : A ^ 3 ≤ A ^ 4 := by nlinarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have hA4 : 1 ≤ A ^ 4 := by nlinarith
  have e1 : A * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have e2 : A ^ 2 * X * A = A ^ 3 * X := by ring
  have e3 : A ^ 3 * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have e4 : A * X * (A * X) = A ^ 2 * X ^ 2 := by ring
  have e5 : A * (A * X) ≤ A ^ 2 * X ^ 2 := by nlinarith
  have e6 : A ^ 2 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have e7 : X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have e8 : 2 * A ^ 3 * X ^ 2 * A = 2 * A ^ 4 * X ^ 2 := by ring
  have e9 : A ^ 3 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have e10 : A ^ 2 * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have e11 : A * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem size_real (a b c d x1 y1 x2 y2 K y0 X A : ℝ)
    (ha : a = 0 ∨ 1 ≤ |a|) (hc : c = 0 ∨ 1 ≤ |c|) (hd : d = 0 ∨ 1 ≤ |d|)
    (hx1 : |x1| ≤ K) (hx2 : |x2| ≤ K) (hy0 : 0 < y0) (hy1 : y0 ≤ y1) (hy2 : y0 ≤ y2)
    (hN : 0 < a * d - b * c) (hNX : a * d - b * c ≤ X) (hX : 1 ≤ X)
    (hA1 : 1 ≤ A) (hKA : K ≤ A) (hyA : y0⁻¹ ≤ A)
    (hre : a * x1 + b = x2 * (c * x1 + d) - y2 * (c * y1))
    (him : a * y1 = y2 * (c * x1 + d) + x2 * (c * y1)) :
    |a| ≤ 4 * A ^ 4 * X ^ 2 ∧ |b| ≤ 4 * A ^ 4 * X ^ 2 ∧ |c| ≤ 4 * A ^ 4 * X ^ 2 ∧
      |d| ≤ 4 * A ^ 4 * X ^ 2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := poly_facts A X hA1 hX
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hx1
  have hA0 : 0 ≤ A := by linarith
  have hAy : 1 ≤ A * y0 := by
    have := mul_le_mul_of_nonneg_right hyA hy0.le
    rwa [inv_mul_cancel₀ hy0.ne'] at this
  have hX0 : 0 ≤ X := by linarith
  have hAX0 : 0 ≤ A * X := mul_nonneg hA0 hX0
  have hy1p : 0 < y1 := by linarith
  have hy2p : 0 < y2 := by linarith
  have divy : ∀ t M : ℝ, 0 ≤ t → t * y0 ≤ M → t ≤ A * M := by
    intro t M ht h
    calc t = t * 1 := by ring
      _ ≤ t * (A * y0) := mul_le_mul_of_nonneg_left hAy ht
      _ = A * (t * y0) := by ring
      _ ≤ A * M := mul_le_mul_of_nonneg_left h hA0
  have key := key_identity a b c d x1 y1 x2 y2 hre him
  rcases hc with hc0 | hc1
  ·
    subst hc0
    have had : 0 < a * d := by linarith
    have ha1 : 1 ≤ |a| := by
      rcases ha with h | h
      · simp [h] at had
      · exact h
    have hd1 : 1 ≤ |d| := by
      rcases hd with h | h
      · simp [h] at had
      · exact h
    have hadX : |a| * |d| ≤ X := by
      rw [← abs_mul, abs_of_pos had]; linarith
    have haX : |a| ≤ X :=
      (le_mul_of_one_le_right (abs_nonneg a) hd1).trans hadX
    have hdX : |d| ≤ X :=
      (le_mul_of_one_le_left (abs_nonneg d) ha1).trans hadX
    have hb : b = x2 * d - a * x1 := by linarith
    have hbX : |b| ≤ 2 * A * X := by
      rw [hb]
      calc |x2 * d - a * x1| ≤ |x2 * d| + |a * x1| := abs_sub _ _
        _ = |x2| * |d| + |a| * |x1| := by rw [abs_mul, abs_mul]
        _ ≤ A * X + X * A := by
            apply add_le_add
            · exact mul_le_mul (hx2.trans hKA) hdX (abs_nonneg _) hA0
            · exact mul_le_mul haX (hx1.trans hKA) (abs_nonneg _) hX0
        _ = 2 * A * X := by ring
    have hc4 : |(0 : ℝ)| ≤ 4 * A ^ 4 * X ^ 2 := by
      rw [abs_zero]; linarith
    exact ⟨by linarith, by linarith, hc4, by linarith⟩
  ·
    have hc2 : 1 ≤ c ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have hcc : |c| ≤ c ^ 2 := by
      have : |c| * 1 ≤ |c| * |c| := mul_le_mul_of_nonneg_left hc1 (abs_nonneg c)
      rw [mul_one, abs_mul_abs_self] at this
      rwa [sq]
    generalize hp : c * x1 + d = p at hre him key
    generalize hNd : a * d - b * c = N at hN hNX key
    have hq : y1 * (c ^ 2 * y1 * y2) ≤ y1 * N := by
      have : y2 * (c * y1) ^ 2 ≤ y2 * (p ^ 2 + (c * y1) ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg p)) hy2p.le
      calc y1 * (c ^ 2 * y1 * y2) = y2 * (c * y1) ^ 2 := by ring
        _ ≤ y2 * (p ^ 2 + (c * y1) ^ 2) := this
        _ = y1 * N := by rw [key]; ring
    have hcyy : c ^ 2 * y1 * y2 ≤ N := le_of_mul_le_mul_left hq hy1p
    have hcyyX : c ^ 2 * y1 * y2 ≤ X := hcyy.trans hNX
    have h1 : y1 * y0 ≤ X := by
      have : 1 * y1 * y0 ≤ c ^ 2 * y1 * y2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc2 hy1p.le) hy2 hy0.le (by positivity)
      linarith
    have h2 : y2 * y0 ≤ X := by
      have : 1 * y0 * y2 ≤ c ^ 2 * y1 * y2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc2 hy1 hy0.le (by positivity)) hy2p.le
      linarith
    have hy1X : y1 ≤ A * X := divy y1 X hy1p.le h1
    have hy2X : y2 ≤ A * X := divy y2 X hy2p.le h2
    have hcy1 : |c| * y1 ≤ A * X := by
      apply divy _ _ (by positivity)
      have h5 : |c| * y1 * y0 ≤ c ^ 2 * y1 * y0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hy1p.le) hy0.le
      have h6 : c ^ 2 * y1 * y0 ≤ c ^ 2 * y1 * y2 :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      linarith
    have hcX : |c| ≤ A ^ 2 * X := by
      have h8 : y0 * y0 ≤ y1 * y2 := mul_le_mul hy1 hy2 hy0.le hy1p.le
      have h7 : c ^ 2 * y0 ≤ A * X := by
        apply divy _ _ (by positivity)
        have : c ^ 2 * (y0 * y0) ≤ c ^ 2 * (y1 * y2) := mul_le_mul_of_nonneg_left h8 (sq_nonneg c)
        calc c ^ 2 * y0 * y0 = c ^ 2 * (y0 * y0) := by ring
          _ ≤ c ^ 2 * (y1 * y2) := this
          _ = c ^ 2 * y1 * y2 := by ring
          _ ≤ X := hcyyX
      have h9 : c ^ 2 ≤ A * (A * X) := divy _ _ (sq_nonneg c) h7
      calc |c| ≤ c ^ 2 := hcc
        _ ≤ A * (A * X) := h9
        _ = A ^ 2 * X := by ring
    have hp2 : p ^ 2 * y0 ≤ A * X * X := by
      have h10 : y2 * p ^ 2 ≤ N * y1 := by
        rw [← key]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hy2p.le
      have h11 : N * y1 ≤ X * (A * X) := mul_le_mul hNX hy1X hy1p.le hX0
      have h12 : y0 * p ^ 2 ≤ y2 * p ^ 2 := mul_le_mul_of_nonneg_right hy2 (sq_nonneg p)
      calc p ^ 2 * y0 = y0 * p ^ 2 := by ring
        _ ≤ X * (A * X) := by linarith
        _ = A * X * X := by ring
    have hpX : |p| ≤ A * X := by
      have h13 : p ^ 2 ≤ A * (A * X * X) := divy _ _ (sq_nonneg p) hp2
      have h14 : p ^ 2 ≤ (A * X) ^ 2 := by
        calc p ^ 2 ≤ A * (A * X * X) := h13
          _ = (A * X) ^ 2 := by ring
      exact abs_le_of_sq_le_sq h14 hAX0
    have hdX : |d| ≤ 2 * A ^ 3 * X ^ 2 := by
      have hd' : d = p - c * x1 := by rw [← hp]; ring
      rw [hd']
      calc |p - c * x1| ≤ |p| + |c * x1| := abs_sub _ _
        _ = |p| + |c| * |x1| := by rw [abs_mul]
        _ ≤ A * X + A ^ 2 * X * A := by
            apply add_le_add hpX
            exact mul_le_mul hcX (hx1.trans hKA) (abs_nonneg _) (by positivity)
        _ ≤ 2 * A ^ 3 * X ^ 2 := f1
    have haX : |a| ≤ 2 * A ^ 3 * X ^ 2 := by
      have h15 : |a| * y1 ≤ 2 * A ^ 2 * X ^ 2 := by
        have : |a| * y1 = |y2 * p + x2 * (c * y1)| := by
          rw [← him, abs_mul, abs_of_pos hy1p]
        rw [this]
        calc |y2 * p + x2 * (c * y1)| ≤ |y2 * p| + |x2 * (c * y1)| := abs_add_le _ _
          _ = y2 * |p| + |x2| * (|c| * y1) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hy2p, abs_of_pos hy1p]
          _ ≤ A * X * (A * X) + A * (A * X) := by
              apply add_le_add
              · exact mul_le_mul hy2X hpX (abs_nonneg _) hAX0
              · exact mul_le_mul (hx2.trans hKA) hcy1 (by positivity) hA0
          _ ≤ 2 * A ^ 2 * X ^ 2 := f2
      have h16 : |a| * y0 ≤ 2 * A ^ 2 * X ^ 2 := by
        have := mul_le_mul_of_nonneg_left hy1 (abs_nonneg a)
        linarith
      have h17 : |a| ≤ A * (2 * A ^ 2 * X ^ 2) := divy _ _ (abs_nonneg a) h16
      calc |a| ≤ A * (2 * A ^ 2 * X ^ 2) := h17
        _ = 2 * A ^ 3 * X ^ 2 := by ring
    have hbX : |b| ≤ 4 * A ^ 4 * X ^ 2 := by
      have hb' : b = x2 * p - y2 * (c * y1) - a * x1 := by linarith
      have h18 : y2 * (|c| * y1) ≤ X := by
        have : y2 * (|c| * y1) ≤ y2 * (c ^ 2 * y1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcc hy1p.le) hy2p.le
        calc y2 * (|c| * y1) ≤ y2 * (c ^ 2 * y1) := this
          _ = c ^ 2 * y1 * y2 := by ring
          _ ≤ X := hcyyX
      rw [hb']
      calc |x2 * p - y2 * (c * y1) - a * x1| ≤ |x2 * p - y2 * (c * y1)| + |a * x1| := abs_sub _ _
        _ ≤ |x2 * p| + |y2 * (c * y1)| + |a * x1| := by
            have := abs_sub (x2 * p) (y2 * (c * y1)); linarith
        _ = |x2| * |p| + y2 * (|c| * y1) + |a| * |x1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hy2p, abs_of_pos hy1p]
        _ ≤ A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A := by
            apply add_le_add (add_le_add ?_ h18)
            · exact mul_le_mul haX (hx1.trans hKA) (abs_nonneg _) (by positivity)
            · exact mul_le_mul (hx2.trans hKA) hpX (abs_nonneg _) hA0
        _ ≤ 4 * A ^ 4 * X ^ 2 := f3
    exact ⟨by linarith, hbX, by linarith, by linarith⟩

end ZilberPinkModularCurves.H.LargeImaginaryPartRelation

namespace ZilberPinkModularCurves.H

open ZilberPinkModularCurves.H.LargeImaginaryPartRelation in
theorem matrixSizeBound_holds : H7a := by
  intro n P
  refine ⟨4 * (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.y0⁻¹) ^ 4, ?_⟩
  intro X u g i k hX hu hrel hdet
  have hbi := beta_bounds P hu i
  have hbk := beta_bounds P hu k
  have he0 : ∀ j, (0 : ℝ) ≤ (P.e j : ℝ) * u.im := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (by linarith [hu.2.2])
  obtain ⟨hre, him⟩ := mobiusRel_re_im hrel
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hpos : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have hK0 : (0 : ℝ) ≤ (∑ j, (P.e j : ℝ)) + |P.B| := (abs_nonneg _).trans hbi.1
  have hy : 0 < P.y0 := P.y0_pos
  have hs := size_real (g 0 0) (g 0 1) (g 1 0) (g 1 1) (P.β u i).re (P.β u i).im
    (P.β u k).re (P.β u k).im ((∑ j, (P.e j : ℝ)) + |P.B|) P.y0 X
    (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.y0⁻¹)
    (int_zero_or_one_le _) (int_zero_or_one_le _) (int_zero_or_one_le _) hbi.1 hbk.1 hy
    (by linarith [hbi.2, he0 i]) (by linarith [hbk.2, he0 k]) (by rw [← hdet']; exact hpos)
    (by rw [← hdet']; exact hdet) hX (by have := inv_pos.2 hy; linarith)
    (by have := inv_pos.2 hy; linarith) (by linarith) hre him
  intro a b
  fin_cases a <;> fin_cases b
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2

end ZilberPinkModularCurves.H
