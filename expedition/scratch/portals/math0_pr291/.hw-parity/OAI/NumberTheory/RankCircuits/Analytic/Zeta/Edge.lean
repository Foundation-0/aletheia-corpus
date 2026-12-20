/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.DirSeries.Edge
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Formula

/-! Edge nonvanishing by 3+4+1 argument. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Complex Filter DirSeries
open scoped Topology

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

private def filled (s : ℂ) := xi K s / regular K s

private lemma filled_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (filled K) s :=
  (xi_entire K s).div (regular_jet K hs).hd.differentiableAt (regular_jet K hs).nz

private lemma filled_val {s : ℂ} (hs : 1 < s.re) :
    filled K s = (s-1) * exp (logits K s) := by
  rw [filled, formula K hs, form, mul_assoc,
    mul_div_cancel_left₀ _ (regular_jet K (by cash)).nz]

lemma edge_nonzero {z : ℂ} (hz : z.re = 1) : xi K z ≠ 0 := by
  have nz : filled K 1 ≠ 0 := by
    refine div_ne_zero ?_ (regular_jet K (by simp : 0 < (1 : ℂ).re)).nz
    rw [xi_one]
    exact_mod_cast (pole_positive K).ne'
  have h := DirSeries.edge (lc K) (lc_nonneg K) (abs_lc K) (filled_diff K) nz (filled_val K) hz
  exact fun he => h (by simp [filled,he])

lemma zeros_strip {z : ℂ} (hz : xi K z = 0) : z.re ∈ Set.Ioo (0 : ℝ) 1 := by
  have h {s : ℂ} (hs : xi K s = 0) : s.re < 1 := by
    by_contra! hn
    rcases hn.eq_or_lt with he | hl
    · exact edge_nonzero K he.symm hs
    · exact (xi_jet K hl).nz hs
  have h' := h ((xi_symm K z).trans hz)
  rw [sub_re, one_re] at h'
  exact ⟨by cash, h hz⟩

attribute [local instance] ratGal

lemma d_rat : d ℚ = 1 := by simp [d]

lemma core_bound (s : ℂ) {x : ℝ} (hx : 1 < x) (hs : s.re ≤ x) (hs' : 1-s.re ≤ x) :
    ‖xi K s - pole K‖ ≤ ‖s‖ * ‖s-1‖ * ((moment K x).toReal + (moment K x).toReal) := by
  rw [xi, add_sub_cancel_left, norm_mul, norm_mul]
  gcongr
  exact (norm_add_le ..).trans (add_le_add (ray_bound K hs (moments K x hx))
    (ray_bound K (by simpa using hs') (moments K x hx)))

lemma rdLog_rat : rdLog ℚ = 0 := by simp [rdLog]

private lemma ratio :
    Real.pi * (moment ℚ 4).toReal ≤ (moment ℚ 2).toReal := by
  rw [moment_real ℚ (s := 4) (by norm_num), moment_real ℚ (s := 2) (by norm_num),
    ← mul_assoc]
  apply mul_le_mul _ (Real.exp_le_exp.mpr (logits_anti ℚ (by norm_num) (by norm_num)))
    (Real.exp_pos _).le (infFactor_pos ℚ (by norm_num)).le
  have he : Real.pi * Real.exp (C ℚ * 4) = Real.exp (C ℚ * 2) := by
    nth_rw 1 [← Real.exp_log Real.pi_pos]
    rw [← Real.exp_add]
    congr 1
    simp [C, d_rat, k_rat, rdLog_rat]
    ring
  rw [infFactor, infFactor, ← mul_assoc, he]
  norm_num [k_rat, Real.Gamma_two]

lemma no_real_zero (s : ℝ) : xi ℚ s ≠ 0 := by
  intro h
  obtain ⟨hs : 0 < s, hs' : s < 1⟩ := zeros_strip ℚ h
  have hx : (1 : ℝ) < 4 := by norm_num
  have h₁ := core_bound ℚ s hx (by rw [ofReal_re]; cash) (by rw [ofReal_re]; cash)
  rw [h, zero_sub, norm_neg, ← ofReal_one, ← ofReal_sub] at h₁
  simp only [norm_real, Real.norm_eq_abs] at h₁
  have h₂ := core_bound ℚ ((2 : ℝ) : ℂ) hx (by norm_num) (by norm_num)
  rw [xi_real ℚ (moments ℚ) (by norm_num), ← ofReal_one, ← ofReal_sub, ← ofReal_sub] at h₂
  simp only [norm_real, Real.norm_eq_abs] at h₂
  have : |s| * |s-1| ≤ 1 := by cash only [hs, hs']
  have hpos : 0 < (moment ℚ 4).toReal :=
    ENNReal.toReal_pos (moment_pos ℚ hx).ne' (moments ℚ 4 hx).ne
  replace h₁ := h₁.trans (mul_le_mul_of_nonneg_right this (add_nonneg hpos.le hpos.le))
  norm_num at h₂
  cash only [ratio, Real.pi_gt_three, h₁, h₂, hpos, Real.pi - 3]

end OAI.NumberTheory.RankCircuits.Zeta
