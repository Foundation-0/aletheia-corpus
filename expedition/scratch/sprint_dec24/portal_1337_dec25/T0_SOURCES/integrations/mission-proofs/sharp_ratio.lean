-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeIntervalRieszCapacityRatios.Proof_sharp_ratio.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeIntervalRieszCapacityRatios

open Prove2MeIntervalRieszCapacityRatios

open scoped BigOperators

namespace Prove2MeIntervalRieszCapacityRatios.Proof_sharp_ratio

noncomputable def ph (t u : ℝ) : ℝ := if t = 0 then Real.log u else (u^t - 1)/t

lemma ph_lt {r s u : ℝ} (hrs : r < s) (hu : 0 < u) (h1 : u ≠ 1) : ph r u < ph s u := by
  have hl : Real.log u ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.1 h with h | h | h <;> [linarith; exact h1 h; linarith]
  have hc : StrictConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (x * Real.log u)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    have := strictConvexOn_exp.2 (Set.mem_univ (x * Real.log u)) (Set.mem_univ (y * Real.log u))
      (by intro h; exact hxy (mul_right_cancel₀ hl h)) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    convert this using 2
    ring
  have e : ∀ t : ℝ, u ^ t = Real.exp (t * Real.log u) := by
    intro t; rw [Real.rpow_def_of_pos hu, mul_comm]
  have key : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → x < y → (u^x-1)/x < (u^y-1)/y := by
    intro x y hx hy hxy
    have := hc.secant_strict_mono (a := 0) (Set.mem_univ _) (Set.mem_univ x) (Set.mem_univ y) hx hy hxy
    simpa [e] using this
  unfold ph
  by_cases hr : r = 0
  · subst hr
    have hs : s ≠ 0 := hrs.ne'
    rw [if_pos rfl, if_neg hs, lt_div_iff₀ hrs, e]
    have := Real.add_one_lt_exp (mul_ne_zero hs hl)
    linarith
  · by_cases hs : s = 0
    · subst hs
      rw [if_neg hr, if_pos rfl, div_lt_iff_of_neg hrs, e]
      have := Real.add_one_lt_exp (mul_ne_zero hr hl)
      linarith
    · rw [if_neg hr, if_neg hs]
      exact key hr hs hrs

lemma ph_one (t : ℝ) : ph t 1 = 0 := by
  unfold ph; split_ifs <;> simp

lemma ph_le {r s u : ℝ} (hrs : r < s) (hu : 0 < u) : ph r u ≤ ph s u := by
  by_cases h : u = 1
  · subst h; simp [ph_one]
  · exact (ph_lt hrs hu h).le

lemma ph_zero {t : ℝ} (ht : 0 < t) : ph t 0 = -1/t := by
  unfold ph; rw [if_neg ht.ne', Real.zero_rpow ht.ne']; ring

lemma ph_le_sub {t u : ℝ} (ht : t < 1) (hu : 0 ≤ u) (h : t ≤ 0 → 0 < u) : ph t u ≤ u - 1 := by
  rcases hu.eq_or_lt with h0 | h0
  · subst h0
    have ht0 : 0 < t := by by_contra hh; exact lt_irrefl _ (h (not_lt.1 hh))
    rw [ph_zero ht0, div_le_iff₀ ht0]; linarith
  · have := ph_le ht h0
    simpa [ph] using this

lemma ph_mul {t u d : ℝ} (hu : 0 ≤ u) (hd : 0 < d) (h : t = 0 → 0 < u) :
    ph t (u*d) = ph t d + d^t * ph t u := by
  unfold ph
  split_ifs with h0
  · rw [Real.log_mul (h h0).ne' hd.ne', h0, Real.rpow_zero]; ring
  · rw [Real.mul_rpow hu hd.le]; field_simp; ring

lemma ph_strict {t u v : ℝ} (hu : 0 ≤ u) (h : t ≤ 0 → 0 < u) (huv : u < v) : ph t u < ph t v := by
  unfold ph
  split_ifs with h0
  · exact Real.log_lt_log (h h0.le) huv
  · rcases lt_or_gt_of_ne h0 with ht | ht
    · rw [div_lt_div_right_of_neg ht]
      have := Real.rpow_lt_rpow_of_neg (h ht.le) huv ht
      linarith
    · have := Real.rpow_lt_rpow hu huv ht
      gcongr

lemma ph_tan {t v w : ℝ} (ht : t < 1) (hw : 0 < w) (hv : 0 ≤ v) (h : t ≤ 0 → 0 < v) :
    ph t v ≤ ph t w + w^(t-1) * (v - w) := by
  have h1 := ph_mul (t := t) (u := v/w) (d := w) (by positivity) hw (fun h0 => div_pos (h h0.le) hw)
  rw [div_mul_cancel₀ _ hw.ne'] at h1
  have h2 := ph_le_sub (u := v/w) ht (by positivity) (fun h0 => div_pos (h h0) hw)
  have h3 : w^(t-1) * (v - w) = w^t * (v/w - 1) := by
    rw [Real.rpow_sub_one hw.ne']; field_simp
  rw [h1, h3]
  have : 0 < w^t := by positivity
  gcongr

lemma ph_conc {t u v a b : ℝ} (ht : t < 1) (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : t ≤ 0 → 0 < u ∧ 0 < v) :
    a * ph t u + b * ph t v ≤ (a+b) * ph t ((a*u+b*v)/(a+b)) := by
  set w := (a*u+b*v)/(a+b) with hw
  have hw' : w * (a+b) = a*u+b*v := by rw [hw]; field_simp
  rcases (show 0 ≤ w by positivity).eq_or_lt with h0 | h0
  · rw [← h0] at hw'
    have hu0 : u = 0 := by nlinarith [mul_nonneg ha.le hu, mul_nonneg hb.le hv]
    have hv0 : v = 0 := by nlinarith [mul_nonneg ha.le hu, mul_nonneg hb.le hv]
    rw [← h0, hu0, hv0]; linarith
  · have h1 := ph_tan ht h0 hu (fun h' => (h h').1)
    have h2 := ph_tan ht h0 hv (fun h' => (h h').2)
    have h3 := mul_le_mul_of_nonneg_left h1 ha.le
    have h4 := mul_le_mul_of_nonneg_left h2 hb.le
    have h5 : a * (w^(t-1) * (u - w)) + b * (w^(t-1) * (v - w)) = 0 := by
      have : a * (w^(t-1) * (u - w)) + b * (w^(t-1) * (v - w)) = w^(t-1) * (a*u+b*v - w*(a+b)) := by ring
      rw [this, hw']; ring
    nlinarith

lemma ph_meas (t : ℝ) : Measurable (ph t) := by
  unfold ph
  split_ifs
  · exact Real.measurable_log
  · fun_prop

noncomputable def sg (A : ℝ) : ℝ := 1/(2*Real.cosh (A/2))

noncomputable def gg (h : ℝ) : ℝ := 2*Real.sinh (h/2)

noncomputable def JJ (t : ℝ) : ENNReal := ∫⁻ h in Set.Ioi (0:ℝ), ENNReal.ofReal (gg h ^ (t-1)) * ENNReal.ofReal h

lemma sg_pos (A : ℝ) : 0 < sg A := by
  unfold sg; have := Real.cosh_pos (A/2); positivity

lemma gg_pos {h : ℝ} (hh : 0 < h) : 0 < gg h := by
  unfold gg; have := Real.sinh_pos_iff.2 (half_pos hh); positivity

lemma gg_cont : Continuous gg := by
  unfold gg; fun_prop

lemma sg_cont : Continuous sg := by
  unfold sg; refine Continuous.div continuous_const (by fun_prop) (fun x => ?_)
  have := Real.cosh_pos (x/2); positivity

lemma sig_sub (A B : ℝ) : Real.sigmoid B - Real.sigmoid A = gg (B-A) * sg A * sg B := by
  have e1 : ∀ x : ℝ, Real.sigmoid x = Real.exp (x/2) * sg x := by
    intro x
    have h1 := Real.exp_pos (x/2)
    have h2 : Real.exp (-x) = (Real.exp (x/2))⁻¹ * (Real.exp (x/2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    unfold sg Real.sigmoid
    rw [Real.cosh_eq, h2, Real.exp_neg]
    field_simp
  have e2 : ∀ x : ℝ, sg x * (Real.exp (x/2) + Real.exp (-(x/2))) = 1 := by
    intro x
    have := Real.cosh_pos (x/2)
    unfold sg
    rw [Real.cosh_eq] at *
    field_simp
  have e3 : gg (B-A) = Real.exp (B/2) * Real.exp (-(A/2)) - Real.exp (A/2) * Real.exp (-(B/2)) := by
    unfold gg
    rw [Real.sinh_eq, ← Real.exp_add, ← Real.exp_add]
    rw [show (B-A)/2 = B/2 + -(A/2) by ring, show -(B/2 + -(A/2)) = A/2 + -(B/2) by ring]; ring
  rw [e1, e1, e3]
  have hA := e2 A
  have hB := e2 B
  linear_combination (Real.exp (A/2) * sg A) * hB - (Real.exp (B/2) * sg B) * hA

lemma sg_le (A : ℝ) : sg A ≤ Real.exp (-(|A|/2)) := by
  have h : Real.exp (|A|/2) ≤ 2*Real.cosh (A/2) := by
    rw [← Real.cosh_abs, abs_div, abs_of_pos (two_pos : (0:ℝ)<2), Real.cosh_eq]
    have := Real.exp_pos (-(|A|/2)); linarith
  unfold sg
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos _) h

lemma sg_int {t : ℝ} (ht : t < 1) : MeasureTheory.Integrable (fun A => sg A ^ (1-t)) := by
  have hb : 0 < (1-t)/2 := by linarith
  have h1 : MeasureTheory.Integrable (fun A : ℝ => Real.exp (-((1-t)/2) * |A|)) := by
    have h3 := (integrableOn_exp_mul_Ioi (a := -((1-t)/2)) (by linarith) 0)
    have h4 := (integrableOn_exp_mul_Iic (a := ((1-t)/2)) (by linarith) 0)
    rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
    refine MeasureTheory.IntegrableOn.union ?_ ?_
    · refine h4.congr_fun (fun x hx => ?_) measurableSet_Iic
      have hx : x ≤ 0 := hx
      simp only [abs_of_nonpos hx]; congr 1; ring
    · refine h3.congr_fun (fun x hx => ?_) measurableSet_Ioi
      have hx : 0 < x := hx
      simp only [abs_of_pos hx]
  refine h1.mono' (by
    have := sg_cont
    exact (this.rpow_const (fun x => Or.inl (sg_pos x).ne')).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall (fun A => ?_)
  rw [Real.norm_of_nonneg (by have := sg_pos A; positivity)]
  calc sg A ^ (1-t) ≤ (Real.exp (-(|A|/2)))^(1-t) := Real.rpow_le_rpow (sg_pos A).le (sg_le A) (by linarith)
    _ = _ := by rw [← Real.exp_mul]; congr 1; ring

lemma gg_lower {h : ℝ} (hh : 0 < h) : h/4 * Real.exp (h/4) ≤ gg h := by
  have h1 : 1 + h/4 ≤ Real.exp (h/4) := by have := Real.add_one_le_exp (h/4); linarith
  have h2 : gg h = Real.exp (h/4) * Real.exp (h/4) - Real.exp (-(h/2)) := by
    unfold gg; rw [Real.sinh_eq, ← Real.exp_add, show h/4+h/4 = h/2 by ring]; ring
  have h3 : Real.exp (-(h/2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [h2]; nlinarith

lemma JJ_lt {t : ℝ} (h0 : -1 < t) (ht : t < 1) : JJ t < ⊤ := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := t) (b := (1-t)/4) h0 one_pos (by linarith)
  have h2 := h1.const_mul ((1/4:ℝ)^(t-1))
  refine lt_of_le_of_lt ?_ h2.lintegral_lt_top
  unfold JJ
  refine MeasureTheory.setLIntegral_mono' measurableSet_Ioi (fun h hh => ?_)
  have hh : 0 < h := hh
  rw [← ENNReal.ofReal_mul (by have := gg_pos hh; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have : gg h ^ (t-1) ≤ (h/4 * Real.exp (h/4))^(t-1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (gg_lower hh) (by linarith)
  calc gg h ^ (t-1) * h ≤ (h/4 * Real.exp (h/4))^(t-1) * h := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), show h/4 = (1/4)*h by ring,
        Real.mul_rpow (by positivity) hh.le, ← Real.exp_mul, Real.rpow_one, Real.rpow_sub_one hh.ne' t]
      rw [show 1/4*h*(t-1) = -((1-t)/4)*h by ring]
      field_simp

lemma JJ_pos (t : ℝ) : JJ t ≠ 0 := by
  unfold JJ
  intro h
  rw [MeasureTheory.lintegral_eq_zero_iff (by have := gg_cont.measurable; fun_prop)] at h
  have h2 := (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).1 h
  have : MeasureTheory.volume (Set.Ioi (0:ℝ)) = 0 := by
    refine MeasureTheory.measure_mono_null ?_ (MeasureTheory.ae_iff.1 h2)
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, not_forall]
    refine ⟨hx, ?_⟩
    have h1 := gg_pos hx
    have hx : 0 < x := hx
    simp only [Pi.zero_apply, mul_eq_zero, not_or, ENNReal.ofReal_eq_zero, not_le]
    exact ⟨by positivity, hx⟩
  simp at this

open MeasureTheory Set

lemma PP_half {Φ : ℝ → ENNReal} (hm : Measurable Φ)
    (hsub : ∀ a u, 0 < u → u < a → Φ a ≤ Φ u + Φ (a-u)) {a : ℝ} :
    ENNReal.ofReal a * Φ a ≤ 2 * ∫⁻ h in Ioo 0 a, Φ h := by
  have h1 : ∫⁻ h in Ioo 0 a, Φ (a - h) = ∫⁻ h in Ioo 0 a, Φ h := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    rw [← lintegral_sub_left_eq_self _ a]
    congr 1; ext x
    simp only [indicator, mem_Ioo]
    by_cases h : 0 < x ∧ x < a
    · rw [if_pos h, if_pos (by constructor <;> linarith [h.1, h.2])]; congr 1; ring
    · rw [if_neg h, if_neg (by rintro ⟨h1, h2⟩; exact h ⟨by linarith, by linarith⟩)]
  calc ENNReal.ofReal a * Φ a = ∫⁻ h in Ioo 0 a, Φ a := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    _ ≤ ∫⁻ h in Ioo 0 a, (Φ h + Φ (a-h)) :=
        setLIntegral_mono' measurableSet_Ioo (fun h hh => hsub a h hh.1 hh.2)
    _ = _ := by rw [lintegral_add_left hm, h1, two_mul]

lemma PP_anti {Φ : ℝ → ENNReal} (hm : Measurable Φ)
    (hsub : ∀ a u, 0 < u → u < a → Φ a ≤ Φ u + Φ (a-u))
    (hfin : ∀ a, ∫⁻ h in Ioo 0 a, Φ h ≠ ⊤) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ h in Ioo 0 b, Φ h).toReal * a^2 ≤ (∫⁻ h in Ioo 0 a, Φ h).toReal * b^2 := by
  set P : ℝ → ℝ := fun x => (∫⁻ h in Ioo 0 x, Φ h).toReal with hP
  have hint : ∀ c, IntegrableOn (fun h => (Φ h).toReal) (Ioo 0 c) := fun c =>
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hfin c)
  have hPi : ∀ c, 0 ≤ c → P c = ∫ h in (0:ℝ)..c, (Φ h).toReal := by
    intro c hc
    rw [intervalIntegral.integral_of_le hc, integral_Ioc_eq_integral_Ioo, integral_toReal hm.aemeasurable]
    exact ae_lt_top hm (hfin c)
  have hII : ∀ c d, 0 ≤ c → 0 ≤ d → IntervalIntegrable (fun h => (Φ h).toReal) volume c d := by
    have h0 : ∀ d, 0 ≤ d → IntervalIntegrable (fun h => (Φ h).toReal) volume 0 d := by
      intro d hd
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hd]; exact hint d
    intro c d hc hd
    exact (h0 c hc).symm.trans (h0 d hd)
  have hcont : ContinuousOn P (Icc 0 (b+1)) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := fun h => (Φ h).toReal) (a := 0) (b := b+1)
      (by rw [uIcc_of_le (by linarith), integrableOn_Icc_iff_integrableOn_Ioo]; exact hint _)
    rw [uIcc_of_le (by linarith)] at this
    exact this.congr (fun x hx => hPi x hx.1)
  have hhalf : ∀ x, 0 < x → (Φ x).toReal ≤ 2 * P x / x := by
    intro x hx
    rw [le_div_iff₀ hx]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (hfin x)) (PP_half hm hsub (a := x))
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.le] at this
    simpa [mul_comm] using this
  have hc2 : ContinuousOn (fun u => 2 * P u / u) (Icc a (b+1)) := by
    refine ContinuousOn.div (continuousOn_const.mul (hcont.mono (Icc_subset_Icc ha.le le_rfl))) continuousOn_id ?_
    intro x hx; exact (lt_of_lt_of_le ha hx.1).ne'
  set R : ℝ → ℝ := fun x => ∫ u in a..x, 2 * P u / u with hR
  have hRII : ∀ x ∈ Icc a b, IntervalIntegrable (fun u => 2 * P u / u) volume a x := by
    intro x hx
    refine (hc2.mono ?_).intervalIntegrable
    rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl (by linarith [hx.2])
  have hPR : ∀ x ∈ Icc a b, P x ≤ P a + R x := by
    intro x hx
    have hx0 : 0 ≤ x := ha.le.trans hx.1
    rw [hPi x hx0, hPi a ha.le, ← intervalIntegral.integral_add_adjacent_intervals (hII 0 a le_rfl ha.le) (hII a x ha.le hx0)]
    gcongr
    refine intervalIntegral.integral_mono_on hx.1 (hII a x ha.le hx0) (hRII x hx) ?_
    intro y hy; exact hhalf y (ha.trans_le hy.1)
  have hRd : ∀ x ∈ Ioo a b, HasDerivAt R (2 * P x / x) x := by
    intro x hx
    have hn : Icc a (b+1) ∈ nhds x := Icc_mem_nhds hx.1 (by linarith [hx.2])
    exact intervalIntegral.integral_hasDerivAt_right (hRII x ⟨hx.1.le, hx.2.le⟩)
      (hc2.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x |>.filter_mono (by rw [nhdsWithin_eq_nhds.2 hn])) (hc2.continuousAt hn)
  have hRc : ContinuousOn R (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := fun u => 2 * P u / u) (a := a) (b := b)
      (by rw [uIcc_of_le hab]; exact (hc2.mono (Icc_subset_Icc le_rfl (by linarith))).integrableOn_Icc)
    rwa [uIcc_of_le hab] at this
  have hanti : AntitoneOn (fun x => (P a + R x)/x^2) (Icc a b) := by
    have hd : ∀ x ∈ Ioo a b, HasDerivAt (fun x => (P a + R x)/x^2) (((2 * P x / x) * x^2 - (P a + R x) * (2*x))/(x^2)^2) x := by
      intro x hx
      have hx0 : 0 < x := ha.trans hx.1
      have h2 : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
      exact ((hRd x hx).const_add (P a)).div h2 (by positivity)
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · refine (continuousOn_const.add hRc).div (by fun_prop) ?_
      intro x hx; have : 0 < x := ha.trans_le hx.1; positivity
    · rw [interior_Icc]; intro x hx; exact (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro x hx
      rw [(hd x hx).deriv]
      have hx0 : 0 < x := ha.trans hx.1
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have := hPR x ⟨hx.1.le, hx.2.le⟩
      have e : 2 * P x / x * x^2 = P x * (2*x) := by field_simp
      rw [e, ← sub_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have h1 := hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have h2 := hPR b (right_mem_Icc.2 hab)
  have hb : 0 < b := ha.trans_le hab
  simp only [hR, intervalIntegral.integral_same, add_zero] at h1
  have h3 : P b / b^2 ≤ P a / a^2 := le_trans (by gcongr) h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
  exact h3

noncomputable def ww (t a : ℝ) : ℝ := (1-t) * gg a ^ (t-2) * Real.cosh (a/2)

lemma ww_nonneg {t a : ℝ} (ht : t < 1) (ha : 0 < a) : 0 < ww t a := by
  have := gg_pos ha
  have := Real.cosh_pos (a/2)
  have : 0 < 1 - t := by linarith
  unfold ww; positivity

lemma ww_meas (t : ℝ) : Measurable (ww t) := by
  have := gg_cont.measurable
  unfold ww; fun_prop

lemma gg_layer {t h : ℝ} (ht : t < 1) (hh : 0 < h) :
    ENNReal.ofReal (gg h ^ (t-1)) = ∫⁻ a in Ioi h, ENNReal.ofReal (ww t a) := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun x => -(gg x ^ (t-1))) (ww t x) x := by
    intro x hx
    have h1 : HasDerivAt gg (Real.cosh (x/2)) x := by
      have := (((hasDerivAt_id x).div_const 2).sinh).const_mul 2
      exact this.congr_deriv (by simp only [id]; ring)
    have h2 := (h1.rpow_const (p := t-1) (Or.inl (gg_pos hx).ne')).neg
    refine h2.congr_deriv ?_
    unfold ww
    rw [show t - 1 - 1 = t - 2 by ring]; ring
  have hlim : Filter.Tendsto (fun x => -(gg x ^ (t-1))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto gg Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' _ ?_ (Filter.tendsto_id.atTop_div_const (r := 4) (by norm_num))
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      refine le_trans ?_ (gg_lower hx)
      have : 1 ≤ Real.exp (x/4) := Real.one_le_exp (by positivity)
      simp only [id]; nlinarith
    have h2 := (tendsto_rpow_neg_atTop (y := 1 - t) (by linarith)).comp h1
    have h3 := h2.neg
    simpa [Function.comp_def] using h3
  have hc : ContinuousWithinAt (fun x => -(gg x ^ (t-1))) (Ici h) h := (hd h hh).continuousAt.continuousWithinAt
  have hp : ∀ x ∈ Ioi h, 0 ≤ ww t x := fun x hx => (ww_nonneg ht (hh.trans hx)).le
  have hi := integrableOn_Ioi_deriv_of_nonneg hc (fun x hx => hd x (hh.trans hx)) hp hlim
  have he := integral_Ioi_of_hasDerivAt_of_nonneg hc (fun x hx => hd x (hh.trans hx)) hp hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hp)), he]
  congr 1; ring

lemma layer {Φ : ℝ → ENNReal} (hm : Measurable Φ) {t : ℝ} (ht : t < 1) :
    ∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (gg h ^ (t-1)) * Φ h
      = ∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal (ww t a) * ∫⁻ h in Ioo 0 a, Φ h := by
  have hw := ww_meas t
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  set F : ℝ × ℝ → ENNReal := indicator {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} (fun p => ENNReal.ofReal (ww t p.2) * Φ p.1) with hF
  have hFm : Measurable F := Measurable.indicator (by fun_prop) hset
  have e1 : ∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (gg h ^ (t-1)) * Φ h = ∫⁻ h, ∫⁻ a, F (h, a) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; ext h
    by_cases hh : 0 < h
    · rw [indicator_of_mem (show h ∈ Ioi 0 from hh), gg_layer ht hh, ← lintegral_mul_const _ (by fun_prop),
        ← lintegral_indicator measurableSet_Ioi]
      congr 1; ext a
      simp [hF, indicator, hh]
    · rw [indicator_of_notMem (show h ∉ Ioi 0 from hh)]
      simp [hF, indicator, hh]
  have e2 : ∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal (ww t a) * ∫⁻ h in Ioo 0 a, Φ h = ∫⁻ a, ∫⁻ h, F (h, a) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; ext a
    by_cases ha : 0 < a
    · rw [indicator_of_mem (show a ∈ Ioi 0 from ha), ← lintegral_const_mul _ hm,
        ← lintegral_indicator measurableSet_Ioo]
      first
        | (congr 1; done)
        | (congr 1; ext h; simp [hF, indicator])
    · rw [indicator_of_notMem (show a ∉ Ioi 0 from ha)]
      symm
      rw [lintegral_eq_zero_iff (by fun_prop)]
      refine Filter.Eventually.of_forall (fun h => ?_)
      have : ¬ (0 < h ∧ h < a) := fun hh => ha (hh.1.trans hh.2)
      simp [hF, indicator, this]
  rw [e1, e2]
  exact lintegral_lintegral_swap hFm.aemeasurable

lemma PP_id {a : ℝ} (ha : 0 < a) : ∫⁻ h in Ioo 0 a, ENNReal.ofReal h = ENNReal.ofReal (a^2/2) := by
  have hi : IntegrableOn (fun h : ℝ => h) (Ioo 0 a) :=
    (continuous_id.integrableOn_Icc (a := 0) (b := a)).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall (fun x hx => hx.1.le))),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le, integral_id]
  congr 1; ring

lemma cmpG {Φ : ℝ → ENNReal} (hm : Measurable Φ)
    (hsub : ∀ a u, 0 < u → u < a → Φ a ≤ Φ u + Φ (a-u)) {r s : ℝ} (hr : -1 < r) (hrs : r < s) (hs : s < 1) :
    (∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (gg h ^ (s-1)) * Φ h) * JJ r
      ≤ (∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (gg h ^ (r-1)) * Φ h) * JJ s := by
  by_cases hT : (∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (gg h ^ (r-1)) * Φ h) = ⊤
  · rw [hT, ENNReal.top_mul (JJ_pos s)]; exact le_top
  have hr1 : r < 1 := hrs.trans hs
  have hfin : ∀ a, ∫⁻ h in Ioo 0 a, Φ h ≠ ⊤ := by
    intro a
    by_cases ha : 0 < a
    · intro h
      apply hT
      rw [← top_le_iff]
      have hg := gg_pos ha
      calc ⊤ = ENNReal.ofReal (gg a ^ (r-1)) * ∫⁻ h in Ioo 0 a, Φ h := by
            rw [h, ENNReal.mul_top]; simp; positivity
        _ = ∫⁻ h in Ioo 0 a, ENNReal.ofReal (gg a ^ (r-1)) * Φ h := by rw [lintegral_const_mul _ hm]
        _ ≤ ∫⁻ h in Ioo 0 a, ENNReal.ofReal (gg h ^ (r-1)) * Φ h := by
            refine setLIntegral_mono' measurableSet_Ioo (fun h hh => ?_)
            have hle : gg h ≤ gg a := by
              unfold gg
              have := Real.sinh_le_sinh.2 (show h/2 ≤ a/2 by linarith [hh.2])
              linarith
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos (gg_pos hh.1) hle (by linarith))) le_rfl
        _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
    · rw [Ioo_eq_empty ha]; simp
  have hJr := JJ_lt hr hr1
  have hJs := JJ_lt (hr.trans hrs) hs
  set jr := (JJ r).toReal with hjr
  set js := (JJ s).toReal with hjs
  have hjr0 : 0 < jr := ENNReal.toReal_pos (JJ_pos r) hJr.ne
  have hjs0 : 0 < js := ENNReal.toReal_pos (JJ_pos s) hJs.ne
  have hJr' : JJ r = ENNReal.ofReal jr := (ENNReal.ofReal_toReal hJr.ne).symm
  have hJs' : JJ s = ENNReal.ofReal js := (ENNReal.ofReal_toReal hJs.ne).symm
  have hs1 : 0 < 1 - s := by linarith
  have hr1' : 0 < 1 - r := by linarith
  have hsr : 0 < s - r := by linarith
  set c := (1-r)*js/((1-s)*jr) with hc
  have hc0 : 0 < c := by positivity
  set k := c^(1/(s-r)) with hk
  have hk0 : 0 < k := by positivity
  set a0 := 2 * Real.arsinh (k/2) with ha0
  have ha00 : 0 < a0 := by
    have := Real.arsinh_pos_iff.2 (half_pos hk0)
    positivity
  have hga0 : gg a0 = k := by
    unfold gg; rw [ha0, mul_div_cancel_left₀ _ (two_ne_zero), Real.sinh_arsinh]; ring
  have hkc : k^(s-r) = c := by
    rw [hk, ← Real.rpow_mul hc0.le, one_div_mul_cancel hsr.ne', Real.rpow_one]
  have hratio : ∀ a, 0 < a → ww s a * jr = ww r a * js * (gg a^(s-r) / c) := by
    intro a ha
    have hg := gg_pos ha
    unfold ww
    rw [show s - 2 = (r-2) + (s-r) by ring, Real.rpow_add hg, hc]
    field_simp
  have hlo : ∀ a, 0 < a → a ≤ a0 → ww s a * jr ≤ ww r a * js := by
    intro a ha haa
    rw [hratio a ha]
    have h1 : gg a ≤ k := by
      rw [← hga0]; unfold gg
      have := Real.sinh_le_sinh.2 (show a/2 ≤ a0/2 by linarith)
      linarith
    have h2 : gg a^(s-r) ≤ c := by rw [← hkc]; exact Real.rpow_le_rpow (gg_pos ha).le h1 hsr.le
    have h3 := ww_nonneg hr1 ha
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hc0).2 h2)
  have hhi : ∀ a, a0 ≤ a → ww r a * js ≤ ww s a * jr := by
    intro a haa
    have ha := ha00.trans_le haa
    rw [hratio a ha]
    have h1 : k ≤ gg a := by
      rw [← hga0]; unfold gg
      have := Real.sinh_le_sinh.2 (show a0/2 ≤ a/2 by linarith)
      linarith
    have h2 : c ≤ gg a^(s-r) := by rw [← hkc]; exact Real.rpow_le_rpow hk0.le h1 hsr.le
    have h3 := ww_nonneg hr1 ha
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hc0).2 h2)
  set P : ℝ → ℝ := fun x => (∫⁻ h in Ioo 0 x, Φ h).toReal with hP
  have hPe : ∀ x, ∫⁻ h in Ioo 0 x, Φ h = ENNReal.ofReal (P x) := fun x => (ENNReal.ofReal_toReal (hfin x)).symm
  have hP0 : ∀ x, 0 ≤ P x := fun x => ENNReal.toReal_nonneg
  set M := 2 * (P a0 / a0^2) with hM
  have hM0 : 0 ≤ M := by have := hP0 a0; positivity
  have hpt : ∀ a, 0 < a → ww s a * jr * P a + M * (ww r a * js * (a^2/2)) ≤ ww r a * js * P a + M * (ww s a * jr * (a^2/2)) := by
    intro a ha
    suffices h : (P a - P a0 / a0^2 * a^2) * (ww s a * jr - ww r a * js) ≤ 0 by
      rw [hM]; nlinarith
    rcases le_total a a0 with h | h
    · have h1 := PP_anti hm hsub hfin ha h
      have h2 := hlo a ha h
      refine mul_nonpos_of_nonneg_of_nonpos ?_ (by linarith)
      rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact h1
    · have h1 := PP_anti hm hsub hfin ha00 h
      have h2 := hhi a h
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
      rw [sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact h1
  have hws := ww_meas s
  have hwr := ww_meas r
  have hpt2 : ∀ a, 0 < a → ENNReal.ofReal (ww s a) * ENNReal.ofReal (P a) * ENNReal.ofReal jr
      + ENNReal.ofReal M * (ENNReal.ofReal (ww r a) * ENNReal.ofReal (a^2/2) * ENNReal.ofReal js)
      ≤ ENNReal.ofReal (ww r a) * ENNReal.ofReal (P a) * ENNReal.ofReal js
      + ENNReal.ofReal M * (ENNReal.ofReal (ww s a) * ENNReal.ofReal (a^2/2) * ENNReal.ofReal jr) := by
    intro a ha
    have h1 := (ww_nonneg hs ha).le
    have h2 := (ww_nonneg hr1 ha).le
    have h3 := hP0 a
    have e3 : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → ENNReal.ofReal x * ENNReal.ofReal y * ENNReal.ofReal z = ENNReal.ofReal (x*y*z) := by
      intro x y z hx hy
      rw [ENNReal.ofReal_mul (mul_nonneg hx hy), ENNReal.ofReal_mul hx]
    rw [e3 _ _ _ h1 h3, e3 _ _ _ h2 (by positivity), e3 _ _ _ h2 h3, e3 _ _ _ h1 (by positivity), ← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_mul hM0,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := hpt a ha
    linarith
  have hPm : AEMeasurable (fun a => ENNReal.ofReal (P a)) (volume.restrict (Ioi (0:ℝ))) := by
    have : Monotone (fun a => ENNReal.ofReal (P a)) := by
      intro x y hxy
      simp only [← hPe]
      exact lintegral_mono_set (Ioo_subset_Ioo_right hxy)
    exact this.measurable.aemeasurable
  have hint := setLIntegral_mono' (μ := volume) measurableSet_Ioi (fun a ha => hpt2 a ha)
  rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_mul_const'' _ (by fun_prop), lintegral_mul_const'' _ (by fun_prop),
    lintegral_mul_const'' _ (by fun_prop), lintegral_mul_const'' _ (by fun_prop)] at hint
  have hJl : ∀ t, t < 1 → ∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal (ww t a) * ENNReal.ofReal (a^2/2) = JJ t := by
    intro t ht
    unfold JJ
    rw [layer (by fun_prop) ht]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun a ha => ?_)
    simp only [PP_id ha]
  rw [hJl s hs, hJl r hr1, ← hJr', ← hJs', mul_comm (JJ s) (JJ r)] at hint
  rw [layer hm hs, layer hm hr1]
  simp only [hPe]
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hJr.ne hJs.ne))).1 hint

noncomputable def dl (A B : ℝ) : ℝ := |Real.sigmoid B - Real.sigmoid A|

noncomputable def om (t : ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).withDensity (fun p => ENNReal.ofReal (dl p.1 p.2 * gg |p.2 - p.1| ^ (t-1)))

noncomputable def DD (q : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := |q p.2 - q p.1| / dl p.1 p.2

noncomputable def nn (t u : ℝ) : ENNReal := if u = 0 ∧ t ≤ 0 then ⊤ else ENNReal.ofReal (u - 1 - ph t u)

lemma sigm_meas : Measurable Real.sigmoid := Real.sigmoid_strictMono.monotone.measurable

lemma dl_meas : Measurable (fun p : ℝ × ℝ => dl p.1 p.2) := by
  have := sigm_meas
  unfold dl; fun_prop

lemma dl_pos {A B : ℝ} (h : A ≠ B) : 0 < dl A B := by
  unfold dl
  rw [abs_pos, sub_ne_zero]
  exact fun e => h (Real.sigmoid_strictMono.injective e).symm

lemma dl_nonneg (A B : ℝ) : 0 ≤ dl A B := abs_nonneg _

lemma dl_symm (A B : ℝ) : dl A B = dl B A := by
  unfold dl; exact abs_sub_comm _ _

lemma dens_meas (t : ℝ) : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (dl p.1 p.2 * gg |p.2 - p.1| ^ (t-1))) := by
  have h1 := dl_meas
  have h2 := gg_cont.measurable
  fun_prop

lemma om_lint {f : ℝ × ℝ → ENNReal} (hf : Measurable f) (hsym : ∀ A B, f (A,B) = f (B,A)) (t : ℝ) :
    ∫⁻ p, f p ∂(om t) = 2 * ∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (gg h ^ (t-1)) *
      ∫⁻ A, ENNReal.ofReal (dl A (A+h)) * f (A, A+h) := by
  have hd := dens_meas t
  have h2 := gg_cont.measurable
  have h3 := dl_meas
  have hd2 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (dl p.1 (p.1+p.2)) * f (p.1, p.1+p.2)) := by
    have : Measurable (fun p : ℝ × ℝ => dl p.1 (p.1+p.2)) := h3.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => (p.1, p.1+p.2)))
    fun_prop
  set Φ : ℝ → ENNReal := fun h => ∫⁻ A, ENNReal.ofReal (dl A (A+h)) * f (A, A+h) with hΦ
  have hΦm : Measurable Φ := hd2.lintegral_prod_left'
  have e1 : ∫⁻ p, f p ∂(om t) = ∫⁻ h, ENNReal.ofReal (gg |h| ^ (t-1)) * Φ h := by
    unfold om
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hf, Measure.volume_eq_prod,
      ← (measurePreserving_prod_add (volume : Measure ℝ) volume).lintegral_comp (by fun_prop),
      lintegral_prod_symm _ (by fun_prop)]
    congr 1; ext h
    have hcol : Measurable (fun A => ENNReal.ofReal (dl A (A+h)) * f (A, A+h)) :=
      by
        have h' := hd2.comp (by fun_prop : Measurable (fun A : ℝ => (A, h)))
        simpa only [Function.comp_def] using h'
    change _ = ENNReal.ofReal (gg |h| ^ (t-1)) * ∫⁻ A, ENNReal.ofReal (dl A (A+h)) * f (A, A+h)
    rw [← lintegral_const_mul _ hcol]
    congr 1; ext A
    simp only [Pi.mul_apply, add_sub_cancel_left]
    rw [ENNReal.ofReal_mul (dl_nonneg _ _)]; ring
  have hneg : ∀ h, Φ (-h) = Φ h := by
    intro h
    rw [hΦ]; simp only
    rw [← lintegral_add_right_eq_self _ h]
    congr 1; ext A
    rw [show A + h + -h = A by ring, dl_symm, hsym]
  rw [e1, ← lintegral_add_compl _ (measurableSet_Ioi (a := (0:ℝ))), two_mul]
  congr 1
  · refine setLIntegral_congr_fun measurableSet_Ioi (fun h hh => ?_)
    simp only [abs_of_pos (show 0 < h from hh)]
    rfl
  · rw [compl_Ioi, setLIntegral_congr (Iio_ae_eq_Iic (a := (0:ℝ))).symm,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage measurableSet_Iio (by fun_prop)]
    simp only [neg_preimage, neg_Iio, neg_zero]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun h hh => ?_)
    simp only [abs_neg, abs_of_pos (show 0 < h from hh), hneg]
    rfl

lemma mass_shift {q : ℝ → ℝ} (hq : Monotone q) {a b : ℝ} (ha : Filter.Tendsto q Filter.atBot (nhds a))
    (hb : Filter.Tendsto q Filter.atTop (nhds b)) {h : ℝ} (hh : 0 < h) :
    ∫⁻ A, ENNReal.ofReal |q (A+h) - q A| = ENNReal.ofReal (h * (b-a)) := by
  have hII : ∀ c d, IntervalIntegrable q volume c d := fun c d => hq.intervalIntegrable
  have hII2 : ∀ c d, IntervalIntegrable (fun A => q (A+h)) volume c d := fun c d =>
    (hq.comp (fun x y hxy => by simpa using hxy : Monotone (fun A : ℝ => A + h))).intervalIntegrable
  have h1 : ∀ T : ℝ, 0 ≤ T → ∫⁻ A in Ioc (-T) T, ENNReal.ofReal |q (A+h) - q A|
      = ENNReal.ofReal ((∫ x in (0:ℝ)..h, q (T + x)) - ∫ x in (0:ℝ)..h, q (-T + x)) := by
    intro T hT
    have hle : -T ≤ T := by linarith
    have hi : IntervalIntegrable (fun A => q (A+h) - q A) volume (-T) T := (hII2 _ _).sub (hII _ _)
    have e0 : ∀ A, |q (A+h) - q A| = q (A+h) - q A := fun A => abs_of_nonneg (sub_nonneg.2 (hq (by linarith)))
    simp only [e0]
    rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hi)
      (Filter.Eventually.of_forall (fun A => sub_nonneg.2 (hq (by linarith)))), ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_sub (hII2 _ _) (hII _ _), intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_add_left]
    congr 1
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hII (-T) (-T+h)) (hII (-T+h) (T+h))
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hII (-T) T) (hII T (T+h))
    simp only [add_zero]
    linarith
  have hlimT : Filter.Tendsto (fun T : ℝ => ∫ x in (0:ℝ)..h, q (T + x)) Filter.atTop (nhds (h*b)) := by
    have hub : ∀ x, q x ≤ b := fun x => hq.ge_of_tendsto hb x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hb.const_mul h) tendsto_const_nhds (fun T => ?_) (fun T => ?_)
    · have := intervalIntegral.integral_mono_on (f := fun _ => q T) (g := fun x => q (T+x)) hh.le intervalIntegrable_const
        ((hII T (T+h)).comp_add_left T |> fun h => by simpa using h) (fun x hx => hq (by linarith [hx.1]))
      simpa using this
    · have := intervalIntegral.integral_mono_on (f := fun x => q (T+x)) (g := fun _ => b) hh.le
        ((hII T (T+h)).comp_add_left T |> fun h => by simpa using h) intervalIntegrable_const (fun x hx => hub _)
      simpa using this
  have hlimB : Filter.Tendsto (fun T : ℝ => ∫ x in (0:ℝ)..h, q (-T + x)) Filter.atTop (nhds (h*a)) := by
    have hlb : ∀ x, a ≤ q x := fun x => hq.le_of_tendsto ha x
    have h2 : Filter.Tendsto (fun T : ℝ => h * q (-T + h)) Filter.atTop (nhds (h*a)) :=
      (ha.comp (Filter.tendsto_atBot_add_const_right _ h Filter.tendsto_neg_atTop_atBot)).const_mul h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun T => ?_) (fun T => ?_)
    · have := intervalIntegral.integral_mono_on (f := fun _ => a) (g := fun x => q (-T+x)) hh.le intervalIntegrable_const
        ((hII (-T) (-T+h)).comp_add_left (-T) |> fun h => by simpa using h) (fun x hx => hlb _)
      simpa using this
    · have := intervalIntegral.integral_mono_on (f := fun x => q (-T+x)) (g := fun _ => q (-T+h)) hh.le
        ((hII (-T) (-T+h)).comp_add_left (-T) |> fun h => by simpa using h) intervalIntegrable_const (fun x hx => hq (by linarith [hx.2]))
      simpa using this
  have hm : Measurable (fun A => ENNReal.ofReal |q (A+h) - q A|) := by
    have := hq.measurable; fun_prop
  have hA := (aecover_Ioc (μ := (volume : Measure ℝ)) Filter.tendsto_neg_atTop_atBot Filter.tendsto_id).lintegral_tendsto_of_countably_generated hm.aemeasurable
  refine tendsto_nhds_unique hA ?_
  have h3 := ENNReal.tendsto_ofReal (hlimT.sub hlimB)
  rw [show h * (b-a) = h*b - h*a by ring]
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with T hT
  exact (h1 T hT).symm

lemma om_ae {t : ℝ} {P : ℝ × ℝ → Prop} : (∀ᵐ p ∂(om t), P p) ↔ ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), P p := by
  have hd : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ p.2 := by
    rw [ae_iff]
    have hms : MeasurableSet {p : ℝ × ℝ | ¬ p.1 ≠ p.2} := by
      simpa using measurableSet_eq_fun (measurable_fst (α := ℝ) (β := ℝ)) measurable_snd
    rw [Measure.volume_eq_prod, Measure.prod_apply hms]
    simp [preimage]
  constructor
  · intro h
    refine (withDensity_absolutelyContinuous' (dens_meas t).aemeasurable ?_).ae_le h
    filter_upwards [hd] with p hp
    have h1 := dl_pos hp
    have h2 := gg_pos (abs_pos.2 (sub_ne_zero.2 hp.symm))
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  · intro h
    exact (withDensity_absolutelyContinuous _ _).ae_le h

lemma vol_ne : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ p.2 := by
  rw [ae_iff]
  have hms : MeasurableSet {p : ℝ × ℝ | ¬ p.1 ≠ p.2} := by
    simpa using measurableSet_eq_fun (measurable_fst (α := ℝ) (β := ℝ)) measurable_snd
  rw [Measure.volume_eq_prod, Measure.prod_apply hms]
  simp [preimage]

lemma DD_nonneg (q : ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ DD q p := div_nonneg (abs_nonneg _) (dl_nonneg _ _)

lemma DD_meas {q : ℝ → ℝ} (hq : Measurable q) : Measurable (DD q) := by
  have := dl_meas
  unfold DD; fun_prop

lemma DD_symm (q : ℝ → ℝ) (A B : ℝ) : DD q (A,B) = DD q (B,A) := by
  unfold DD; simp only; rw [dl_symm, abs_sub_comm]

lemma nn_meas (t : ℝ) : Measurable (nn t) := by
  have := ph_meas t
  unfold nn
  exact Measurable.ite ((measurableSet_singleton (0:ℝ)).inter (MeasurableSet.const _)) measurable_const (by fun_prop)

lemma nn_sub {q : ℝ → ℝ} (hq : Monotone q) {t : ℝ} (ht : t < 1) {A B C : ℝ} (h1 : A < B) (h2 : B < C) :
    ENNReal.ofReal (dl A C) * nn t (DD q (A,C)) ≤ ENNReal.ofReal (dl A B) * nn t (DD q (A,B)) + ENNReal.ofReal (dl B C) * nn t (DD q (B,C)) := by
  have hx := dl_pos h1.ne
  have hy := dl_pos h2.ne
  have hz : dl A C = dl A B + dl B C := by
    unfold dl
    have a1 := Real.sigmoid_strictMono h1
    have a2 := Real.sigmoid_strictMono h2
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]; ring
  have hD : DD q (A,C) = (dl A B * DD q (A,B) + dl B C * DD q (B,C)) / (dl A B + dl B C) := by
    unfold DD; simp only
    rw [mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hy.ne', hz]
    have a1 := hq h1.le
    have a2 := hq h2.le
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    congr 1; ring
  have hu := DD_nonneg q (A,B)
  have hv := DD_nonneg q (B,C)
  set u := DD q (A,B)
  set v := DD q (B,C)
  by_cases hu0 : u = 0 ∧ t ≤ 0
  · have : nn t u = ⊤ := by unfold nn; rw [if_pos hu0]
    rw [this, ENNReal.mul_top (by simpa using hx)]; simp
  by_cases hv0 : v = 0 ∧ t ≤ 0
  · have : nn t v = ⊤ := by unfold nn; rw [if_pos hv0]
    rw [this, ENNReal.mul_top (by simpa using hy)]; simp
  have hup : t ≤ 0 → 0 < u := fun h => lt_of_le_of_ne hu (fun e => hu0 ⟨e.symm, h⟩)
  have hvp : t ≤ 0 → 0 < v := fun h => lt_of_le_of_ne hv (fun e => hv0 ⟨e.symm, h⟩)
  rw [hD, hz]
  have hw0 : ¬ ((dl A B * u + dl B C * v) / (dl A B + dl B C) = 0 ∧ t ≤ 0) := by
    rintro ⟨e, h⟩
    have := hup h; have := hvp h
    have : 0 < (dl A B * u + dl B C * v) / (dl A B + dl B C) := by positivity
    linarith
  unfold nn
  rw [if_neg hu0, if_neg hv0, if_neg hw0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg hx.le (by linarith [ph_le_sub ht hu hup])) (mul_nonneg hy.le (by linarith [ph_le_sub ht hv hvp]))]
  apply ENNReal.ofReal_le_ofReal
  have h3 := ph_conc ht hx hy hu hv (fun h => ⟨hup h, hvp h⟩)
  have h4 : (dl A B + dl B C) * ((dl A B * u + dl B C * v) / (dl A B + dl B C)) = dl A B * u + dl B C * v := by field_simp
  nlinarith

lemma cmp2 {q : ℝ → ℝ} (hq : Monotone q) {r s : ℝ} (hr : -1 < r) (hrs : r < s) (hs : s < 1) :
    (∫⁻ p, nn r (DD q p) ∂(om s)) * JJ r ≤ (∫⁻ p, nn r (DD q p) ∂(om r)) * JJ s := by
  have hD := DD_meas hq.measurable
  have hn := nn_meas r
  have hf : Measurable (fun p => nn r (DD q p)) := hn.comp hD
  have h3 := dl_meas
  have hd2 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (dl p.1 (p.1+p.2)) * nn r (DD q (p.1, p.1+p.2))) := by
    have a1 : Measurable (fun p : ℝ × ℝ => (p.1, p.1+p.2)) := by fun_prop
    exact (h3.comp a1).ennreal_ofReal.mul (hf.comp a1)
  have hs1 : ∀ A B, nn r (DD q (A,B)) = nn r (DD q (B,A)) := fun A B => by rw [DD_symm]
  rw [om_lint hf hs1, om_lint hf hs1, mul_assoc, mul_assoc]
  refine mul_le_mul' le_rfl (cmpG hd2.lintegral_prod_left' ?_ hr hrs hs)
  intro a u hu hua
  calc ∫⁻ A, ENNReal.ofReal (dl A (A+a)) * nn r (DD q (A, A+a))
      ≤ ∫⁻ A, (ENNReal.ofReal (dl A (A+u)) * nn r (DD q (A, A+u)) + ENNReal.ofReal (dl (A+u) (A+u+(a-u))) * nn r (DD q (A+u, A+u+(a-u)))) := by
        refine lintegral_mono (fun A => ?_)
        rw [show A + u + (a-u) = A + a by ring]
        exact nn_sub hq (hrs.trans hs) (by linarith) (by linarith)
    _ = _ := by
        have hcol : Measurable (fun A => ENNReal.ofReal (dl A (A+u)) * nn r (DD q (A, A+u))) :=
          by
            have h' := hd2.comp (by fun_prop : Measurable (fun A : ℝ => (A, u)))
            simpa only [Function.comp_def] using h'
        rw [lintegral_add_left hcol]
        congr 1
        exact lintegral_add_right_eq_self (fun A => ENNReal.ofReal (dl A (A+(a-u))) * nn r (DD q (A, A+(a-u)))) u

lemma om_univ (t : ℝ) : (om t) univ = 2 * JJ t := by
  have h1 := om_lint (f := fun _ => 1) measurable_const (fun _ _ => rfl) t
  rw [lintegral_one] at h1
  rw [h1]
  unfold JJ
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi (fun h hh => ?_)
  have := mass_shift Real.sigmoid_strictMono.monotone Real.tendsto_sigmoid_atBot Real.tendsto_sigmoid_atTop hh
  simp only [mul_one, sub_zero] at this ⊢
  rw [← this]; rfl

lemma om_DD {q : ℝ → ℝ} (hq : Monotone q) {a b : ℝ} (ha : Filter.Tendsto q Filter.atBot (nhds a))
    (hb : Filter.Tendsto q Filter.atTop (nhds b)) (t : ℝ) :
    ∫⁻ p, ENNReal.ofReal (DD q p) ∂(om t) = ENNReal.ofReal (b-a) * (2 * JJ t) := by
  have hD := DD_meas hq.measurable
  rw [om_lint (by fun_prop) (fun A B => by rw [DD_symm]) t]
  rw [mul_left_comm]
  congr 1
  unfold JJ
  have := gg_cont.measurable
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun h hh => ?_)
  have hh : 0 < h := hh
  have h1 := mass_shift hq ha hb hh
  have h2 : ∀ A, ENNReal.ofReal (dl A (A+h)) * ENNReal.ofReal (DD q (A, A+h)) = ENNReal.ofReal |q (A+h) - q A| := by
    intro A
    rw [← ENNReal.ofReal_mul (dl_nonneg _ _)]
    unfold DD; simp only
    rw [mul_div_cancel₀ _ (dl_pos (by linarith : A < A + h).ne).ne']
  simp only [h2, h1]
  rw [ENNReal.ofReal_mul hh.le]; ring

lemma ph_le' {r s u : ℝ} (hrs : r < s) (hu : 0 ≤ u) (h : r ≤ 0 → 0 < u) : ph r u ≤ ph s u := by
  rcases hu.eq_or_lt with h0 | h0
  · subst h0
    have hr : 0 < r := by by_contra hh; exact lt_irrefl _ (h (not_lt.1 hh))
    have hs := hr.trans hrs
    rw [ph_zero hr, ph_zero hs, neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le hr hrs.le
  · exact ph_le hrs h0

lemma nn_iff {r : ℝ} (hr : r < 1) {m : Measure (ℝ × ℝ)} [IsFiniteMeasure m] {D : ℝ × ℝ → ℝ} (hDm : Measurable D)
    (hD0 : ∀ p, 0 ≤ D p) (hDi : Integrable D m) :
    ((∫⁻ p, nn r (D p) ∂m) ≠ ⊤ → Integrable (fun p => ph r (D p)) m ∧ (r ≤ 0 → ∀ᵐ p ∂m, D p ≠ 0)) ∧
    (Integrable (fun p => ph r (D p)) m → (r ≤ 0 → ∀ᵐ p ∂m, D p ≠ 0) →
      ∫⁻ p, nn r (D p) ∂m = ENNReal.ofReal (∫ p, D p ∂m - m.real univ - ∫ p, ph r (D p) ∂m) ∧
      0 ≤ ∫ p, D p ∂m - m.real univ - ∫ p, ph r (D p) ∂m) := by
  have hpm := ph_meas r
  have key : (r ≤ 0 → ∀ᵐ p ∂m, D p ≠ 0) → ∀ᵐ p ∂m, 0 ≤ D p - 1 - ph r (D p) ∧ nn r (D p) = ENNReal.ofReal (D p - 1 - ph r (D p)) := by
    intro h
    have h1 : ∀ᵐ p ∂m, r ≤ 0 → D p ≠ 0 := by
      by_cases hr0 : r ≤ 0
      · filter_upwards [h hr0] with p hp _ using hp
      · exact Filter.Eventually.of_forall (fun p hh => absurd hh hr0)
    filter_upwards [h1] with p hp
    refine ⟨?_, ?_⟩
    · have := ph_le_sub hr (hD0 p) (fun h => lt_of_le_of_ne (hD0 p) (hp h).symm)
      linarith
    · unfold nn; rw [if_neg (fun hh => hp hh.2 hh.1)]
  constructor
  · intro h
    have h1 : r ≤ 0 → ∀ᵐ p ∂m, D p ≠ 0 := by
      intro hr0
      filter_upwards [ae_lt_top ((nn_meas r).comp hDm) h] with p hp he
      simp only [Function.comp, nn, he, hr0, and_self, if_true] at hp
      exact lt_irrefl _ hp
    refine ⟨?_, h1⟩
    have h2 : Integrable (fun p => D p - 1 - ph r (D p)) m := by
      refine ⟨by fun_prop, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal ((key h1).mono (fun p hp => hp.1))]
      rw [← lintegral_congr_ae ((key h1).mono (fun p hp => hp.2))]
      exact h.lt_top
    have h3 := (hDi.sub (integrable_const (1:ℝ))).sub h2
    refine h3.congr (Filter.Eventually.of_forall (fun p => ?_))
    simp only [Pi.sub_apply]; ring
  · intro hi h1
    have h2 : Integrable (fun p => D p - 1 - ph r (D p)) m := (hDi.sub (integrable_const (1:ℝ))).sub hi
    have h3 : ∫ p, (D p - 1 - ph r (D p)) ∂m = ∫ p, D p ∂m - m.real univ - ∫ p, ph r (D p) ∂m := by
      have h4 : Integrable (fun p => D p - 1) m := hDi.sub (integrable_const (1:ℝ))
      rw [integral_sub h4 hi, integral_sub hDi (integrable_const _)]
      simp
    rw [← h3]
    refine ⟨?_, integral_nonneg_of_ae ((key h1).mono (fun p hp => hp.1))⟩
    rw [ofReal_integral_eq_lintegral_ofReal h2 ((key h1).mono (fun p hp => hp.1))]
    exact lintegral_congr_ae ((key h1).mono (fun p hp => hp.2))

lemma om_fin {t : ℝ} (h0 : -1 < t) (h1 : t < 1) : IsFiniteMeasure (om t) := by
  refine ⟨?_⟩
  rw [om_univ]
  exact ENNReal.mul_lt_top (by simp) (JJ_lt h0 h1)

lemma DD_int {q : ℝ → ℝ} (hq : Monotone q) {a b : ℝ} (ha : Filter.Tendsto q Filter.atBot (nhds a))
    (hb : Filter.Tendsto q Filter.atTop (nhds b)) {t : ℝ} (h0 : -1 < t) (h1 : t < 1) :
    Integrable (DD q) (om t) ∧ ∫ p, DD q p ∂(om t) = (b-a) * (2 * (JJ t).toReal) := by
  have hD := DD_meas hq.measurable
  have hab : a ≤ b := (hq.le_of_tendsto ha 0).trans (hq.ge_of_tendsto hb 0)
  have hi : Integrable (DD q) (om t) := by
    refine ⟨hD.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (DD_nonneg q)), om_DD hq ha hb]
    exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp) (JJ_lt h0 h1))
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (DD_nonneg q)) hD.aestronglyMeasurable, om_DD hq ha hb]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  simp

lemma core {q : ℝ → ℝ} (hq : Monotone q) {a b : ℝ} (ha : Filter.Tendsto q Filter.atBot (nhds a))
    (hb : Filter.Tendsto q Filter.atTop (nhds b)) {r s : ℝ} (hr : -1 < r) (hrs : r < s) (hs : s < 1)
    (hi : Integrable (fun p => ph r (DD q p)) (om r)) (hz : r ≤ 0 → ∀ᵐ p ∂(om r), DD q p ≠ 0) :
    Integrable (fun p => ph r (DD q p)) (om s) ∧ Integrable (fun p => ph s (DD q p)) (om s) ∧
    (JJ s).toReal * ∫ p, ph r (DD q p) ∂(om r) ≤ (JJ r).toReal * ∫ p, ph r (DD q p) ∂(om s) := by
  have hr1 := hrs.trans hs
  have hs0 := hr.trans hrs
  haveI := om_fin hr hr1
  haveI := om_fin hs0 hs
  have hD := DD_meas hq.measurable
  obtain ⟨i1, e1⟩ := DD_int hq ha hb hr hr1
  obtain ⟨i2, e2⟩ := DD_int hq ha hb hs0 hs
  have n1 := nn_iff hr1 hD (DD_nonneg q) i1
  have n2 := nn_iff hr1 hD (DD_nonneg q) i2
  obtain ⟨f1, g1⟩ := n1.2 hi hz
  have hc := cmp2 hq hr hrs hs
  have hJr := JJ_lt hr hr1
  have hJs := JJ_lt hs0 hs
  have hfin : ∫⁻ p, nn r (DD q p) ∂(om s) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_mul (JJ_pos r), f1] at hc
    exact absurd (top_le_iff.1 hc) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJs.ne)
  obtain ⟨j1, z1⟩ := n2.1 hfin
  obtain ⟨f2, g2⟩ := n2.2 j1 z1
  refine ⟨j1, ?_, ?_⟩
  · have hz' : ∀ᵐ p ∂(om s), r ≤ 0 → DD q p ≠ 0 := by
      by_cases hr0 : r ≤ 0
      · filter_upwards [z1 hr0] with p hp _ using hp
      · exact Filter.Eventually.of_forall (fun p hh => absurd hh hr0)
    refine (j1.abs.add (i2.sub (integrable_const (1:ℝ))).abs).mono' ((ph_meas s).comp hD).aestronglyMeasurable ?_
    filter_upwards [hz'] with p hp
    have h0 := DD_nonneg q p
    have h1 := ph_le' hrs h0 (fun h => lt_of_le_of_ne h0 (hp h).symm)
    have h2 := ph_le_sub hs h0 (fun h => lt_of_le_of_ne h0 (hp (hrs.le.trans h)).symm)
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply, Pi.sub_apply]
    constructor
    · linarith [neg_abs_le (ph r (DD q p)), abs_nonneg (DD q p - 1)]
    · linarith [le_abs_self (DD q p - 1), abs_nonneg (ph r (DD q p))]
  · have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by rw [f1]; exact ENNReal.ofReal_ne_top) hJs.ne) hc
    have u1 : (om r).real univ = 2 * (JJ r).toReal := by rw [measureReal_def, om_univ]; simp
    have u2 : (om s).real univ = 2 * (JJ s).toReal := by rw [measureReal_def, om_univ]; simp
    rw [f1, f2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal g1, ENNReal.toReal_ofReal g2, e1, e2, u1, u2] at h3
    nlinarith

lemma br_pow {t : ℝ} (ht : t ≠ 0) (ht1 : t < 1) {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hR : ∀ᵐ p ∂(μ.prod μ), |p.1 - p.2| ≤ R) :
    (0 < powerMean t μ → Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (μ.prod μ) ∧ (t ≤ 0 → ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2)) ∧
    (Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (μ.prod μ) → (t ≤ 0 → ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2) →
      (t ≤ 0 → 0 < powerMean t μ) ∧ ph t (powerMean t μ) = ∫ p, ph t |p.1 - p.2| ∂(μ.prod μ)) := by
  have hmd : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have hm : Measurable (fun p : ℝ × ℝ => if p.1 = p.2 ∧ t < 0 then (⊤:ENNReal) else ENNReal.ofReal (|p.1 - p.2|^t)) := by
    refine Measurable.ite (hmd.inter (MeasurableSet.const _)) measurable_const (by fun_prop)
  have hpm : powerMean t μ = if powerMoment t μ = ⊤ then 0 else (powerMoment t μ).toReal^(t⁻¹) := by
    unfold powerMean; rw [if_neg ht]
  have hint : ∀ (h1 : powerMoment t μ ≠ ⊤), t ≤ 0 → ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
    intro h1 h0
    have := ae_lt_top hm h1
    filter_upwards [this] with p hp he
    rw [if_pos ⟨he, lt_of_le_of_ne h0 ht⟩] at hp
    exact lt_irrefl _ hp
  have heq : (t ≤ 0 → ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2) → powerMoment t μ = ∫⁻ p, ENNReal.ofReal (|p.1 - p.2|^t) ∂(μ.prod μ) := by
    intro h
    unfold powerMoment
    by_cases h0 : t ≤ 0
    · refine lintegral_congr_ae ?_
      filter_upwards [h h0] with p hp
      rw [if_neg (fun hh => hp hh.1)]
    · congr 1; ext p; rw [if_neg (fun hh => h0 hh.2.le)]
  have hiff : Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (μ.prod μ) ↔ Integrable (fun p : ℝ × ℝ => |p.1 - p.2|^t) (μ.prod μ) := by
    unfold ph; simp only [if_neg ht]
    constructor
    · intro h
      have := (h.mul_const t).add (integrable_const (1:ℝ))
      refine this.congr (Filter.Eventually.of_forall (fun p => ?_))
      simp only [Pi.add_apply]; field_simp; ring
    · intro h
      exact (h.sub (integrable_const (1:ℝ))).div_const t
  constructor
  · intro h
    have h1 : powerMoment t μ ≠ ⊤ := by
      intro h1; rw [hpm, if_pos h1] at h; exact lt_irrefl _ h
    have h2 := hint h1
    refine ⟨hiff.2 ?_, h2⟩
    rw [heq h2] at h1
    refine ⟨(Measurable.pow_const (by fun_prop) t).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun p => by positivity))]
    exact h1.lt_top
  · intro hi hd
    have hi2 := hiff.1 hi
    have h1 : powerMoment t μ = ENNReal.ofReal (∫ p, |p.1 - p.2|^t ∂(μ.prod μ)) := by
      rw [heq hd, ofReal_integral_eq_lintegral_ofReal hi2 (Filter.Eventually.of_forall (fun p => by positivity))]
    set X := ∫ p, |p.1 - p.2|^t ∂(μ.prod μ) with hX
    have hX0 : 0 ≤ X := integral_nonneg (fun p => by positivity)
    have hpm2 : powerMean t μ = X^(t⁻¹) := by
      rw [hpm, h1, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hX0]
    have hXp : t ≤ 0 → 0 < X := by
      intro h0
      refine lt_of_le_of_ne hX0 (fun he => ?_)
      have h3 := (integral_eq_zero_iff_of_nonneg (fun p => by positivity) hi2).1 he.symm
      have h4 : ∀ᵐ p ∂(μ.prod μ), False := by
        filter_upwards [h3, hd h0] with p hp hp2
        have : 0 < |p.1 - p.2| := abs_pos.2 (sub_ne_zero.2 hp2)
        have h5 : 0 < |p.1 - p.2|^t := by positivity
        exact h5.ne' hp
      exact IsProbabilityMeasure.ne_zero (μ.prod μ) (by simpa using h4)
    refine ⟨fun h0 => by rw [hpm2]; have := hXp h0; positivity, ?_⟩
    rw [hpm2]
    unfold ph; simp only [if_neg ht]
    rw [← Real.rpow_mul hX0, inv_mul_cancel₀ ht, Real.rpow_one, integral_div, integral_sub hi2 (integrable_const _)]
    simp [hX]

lemma br_log {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hR : ∀ᵐ p ∂(μ.prod μ), |p.1 - p.2| ≤ R) :
    (0 < powerMean 0 μ → Integrable (fun p : ℝ × ℝ => ph 0 |p.1 - p.2|) (μ.prod μ) ∧ ((0:ℝ) ≤ 0 → ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2)) ∧
    (Integrable (fun p : ℝ × ℝ => ph 0 |p.1 - p.2|) (μ.prod μ) → ((0:ℝ) ≤ 0 → ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2) →
      ((0:ℝ) ≤ 0 → 0 < powerMean 0 μ) ∧ ph 0 (powerMean 0 μ) = ∫ p, ph 0 |p.1 - p.2| ∂(μ.prod μ)) := by
  have hmd : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have hlm : Measurable (fun p : ℝ × ℝ => Real.log |p.1 - p.2|) := Real.measurable_log.comp (by fun_prop)
  have hm : Measurable (fun p : ℝ × ℝ => if p.1 = p.2 then (⊤:ENNReal) else ENNReal.ofReal (-Real.log |p.1 - p.2|)) :=
    Measurable.ite hmd measurable_const (by fun_prop)
  have hph : ∀ x, ph 0 x = Real.log x := fun x => by unfold ph; simp
  simp only [hph]
  have hpm : powerMean 0 μ = logarithmicMean μ := by unfold powerMean; simp
  rw [hpm]
  unfold logarithmicMean
  have hpos : ∫⁻ p, ENNReal.ofReal (Real.log |p.1 - p.2|) ∂(μ.prod μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ p, ENNReal.ofReal |R| ∂(μ.prod μ)) (by simp) (lintegral_mono_ae ?_)
    filter_upwards [hR] with p hp
    apply ENNReal.ofReal_le_ofReal
    have := Real.log_le_self (abs_nonneg (p.1 - p.2))
    exact this.trans (hp.trans (le_abs_self R))
  constructor
  · intro h
    simp only at h
    split_ifs at h with h1
    · exact absurd h (lt_irrefl _)
    have h2 : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
      filter_upwards [ae_lt_top hm h1] with p hp he
      rw [if_pos he] at hp
      exact lt_irrefl _ hp
    refine ⟨⟨hlm.aestronglyMeasurable, ?_⟩, fun _ => h2⟩
    have h3 : ∫⁻ p, ENNReal.ofReal (-Real.log |p.1 - p.2|) ∂(μ.prod μ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top h1 (lintegral_mono (fun p => ?_))
      split_ifs <;> simp
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt (lintegral_mono (g := fun p : ℝ × ℝ => ENNReal.ofReal (Real.log |p.1 - p.2|) + ENNReal.ofReal (-Real.log |p.1 - p.2|)) (fun p => ?_)) ?_
    · simp only
      rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
      rcases le_total 0 (Real.log |p.1 - p.2|) with h | h
      · rw [abs_of_nonneg h]; exact le_self_add
      · rw [abs_of_nonpos h]; exact le_add_self
    · rw [lintegral_add_left (by fun_prop)]
      exact ENNReal.add_lt_top.2 ⟨hpos.lt_top, h3.lt_top⟩
  · intro hi hd
    have hd := hd le_rfl
    have h1 : ∫⁻ p : ℝ × ℝ, (if p.1 = p.2 then (⊤:ENNReal) else ENNReal.ofReal (-Real.log |p.1 - p.2|)) ∂(μ.prod μ)
        = ∫⁻ p, ENNReal.ofReal (-Real.log |p.1 - p.2|) ∂(μ.prod μ) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hd] with p hp
      rw [if_neg hp]
    have h2 : ∫⁻ p, ENNReal.ofReal (-Real.log |p.1 - p.2|) ∂(μ.prod μ) ≠ ⊤ := by
      have := hi.neg.lintegral_lt_top
      simpa using this.ne
    simp only [h1, if_neg h2]
    refine ⟨fun _ => Real.exp_pos _, ?_⟩
    rw [Real.log_exp, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]

lemma br {t : ℝ} (ht1 : t < 1) {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hR : ∀ᵐ p ∂(μ.prod μ), |p.1 - p.2| ≤ R) :
    (0 < powerMean t μ → Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (μ.prod μ) ∧ (t ≤ 0 → ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2)) ∧
    (Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (μ.prod μ) → (t ≤ 0 → ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2) →
      (t ≤ 0 → 0 < powerMean t μ) ∧ ph t (powerMean t μ) = ∫ p, ph t |p.1 - p.2| ∂(μ.prod μ)) := by
  by_cases h : t = 0
  · subst h; exact br_log hR
  · exact br_pow h ht1 hR

lemma pm_nonneg (t : ℝ) (μ : Measure ℝ) : 0 ≤ powerMean t μ := by
  unfold powerMean logarithmicMean
  simp only
  split_ifs <;> positivity

noncomputable def Zt (t : ℝ) : ℝ := ∫ A, sg A ^ (1-t)

noncomputable def lam (t : ℝ) : Measure ℝ := volume.withDensity (fun A => ENNReal.ofReal (sg A ^ (1-t) / Zt t))

noncomputable def BB (t : ℝ) : ℝ := ∫ p, ph t (dl p.1 p.2) ∂((lam t).prod (lam t))

lemma sgp_pos (A t : ℝ) : 0 < sg A ^ (1-t) := Real.rpow_pos_of_pos (sg_pos A) _

lemma sgp_meas (t : ℝ) : Measurable (fun A => sg A ^ (1-t)) := by
  have := sg_cont.measurable
  fun_prop

lemma Zt_pos {t : ℝ} (ht : t < 1) : 0 < Zt t := by
  unfold Zt
  rw [integral_pos_iff_support_of_nonneg (fun A => (sgp_pos A t).le) (sg_int ht)]
  have : Function.support (fun A => sg A ^ (1-t)) = univ := by
    ext x; simp [(sgp_pos x t).ne']
  rw [this]; simp

lemma lam_prob {t : ℝ} (ht : t < 1) : IsProbabilityMeasure (lam t) := by
  have hZ := Zt_pos ht
  refine ⟨?_⟩
  unfold lam
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ((sg_int ht).div_const _)
    (Filter.Eventually.of_forall (fun A => (div_pos (sgp_pos A t) hZ).le)), integral_div]
  change ENNReal.ofReal (Zt t / Zt t) = 1
  rw [div_self hZ.ne']; simp

lemma lam_prod {t : ℝ} (ht : t < 1) : (lam t).prod (lam t) = (volume : Measure (ℝ × ℝ)).withDensity
    (fun p => ENNReal.ofReal (sg p.1 ^ (1-t) * sg p.2 ^ (1-t) / Zt t ^ 2)) := by
  have hZ := Zt_pos ht
  have h1 := sgp_meas t
  unfold lam
  rw [prod_withDensity (by fun_prop) (by fun_prop), ← Measure.volume_eq_prod]
  congr 1; ext p
  rw [← ENNReal.ofReal_mul (div_pos (sgp_pos _ t) hZ).le]
  congr 1; field_simp

lemma lam_ae {t : ℝ} (ht : t < 1) {P : ℝ × ℝ → Prop} : (∀ᵐ p ∂((lam t).prod (lam t)), P p) ↔ ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), P p := by
  have hZ := Zt_pos ht
  have h1 : Measurable sg := sg_cont.measurable
  rw [lam_prod ht]
  constructor
  · intro h
    refine (withDensity_absolutelyContinuous' (by fun_prop) ?_).ae_le h
    refine Filter.Eventually.of_forall (fun p => ?_)
    have h1 := sgp_pos p.1 t
    have h2 := sgp_pos p.2 t
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  · intro h
    exact (withDensity_absolutelyContinuous _ _).ae_le h

lemma wd_int {w : ℝ × ℝ → ℝ} (hw : Measurable w) (h0 : ∀ p, 0 ≤ w p) (f : ℝ × ℝ → ℝ) :
    (Integrable f ((volume : Measure (ℝ × ℝ)).withDensity (fun p => ENNReal.ofReal (w p))) ↔ Integrable (fun p => w p * f p)) ∧
    ∫ p, f p ∂((volume : Measure (ℝ × ℝ)).withDensity (fun p => ENNReal.ofReal (w p))) = ∫ p, w p * f p := by
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (Filter.Eventually.of_forall (fun p => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]
  · rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Filter.Eventually.of_forall (fun p => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]

noncomputable def dn (t : ℝ) (p : ℝ × ℝ) : ℝ := dl p.1 p.2 * gg |p.2 - p.1| ^ (t-1)

lemma gg_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ gg h := by
  rcases hh.eq_or_lt with h0 | h0
  · rw [← h0]; simp [gg]
  · exact (gg_pos h0).le

lemma dn_nonneg (t : ℝ) (p : ℝ × ℝ) : 0 ≤ dn t p := mul_nonneg (dl_nonneg _ _) (Real.rpow_nonneg (gg_nonneg (abs_nonneg _)) _)

lemma dn_meas (t : ℝ) : Measurable (dn t) := by
  have h1 := dl_meas
  have h2 := gg_cont.measurable
  unfold dn
  fun_prop

lemma dl_eq (A B : ℝ) : dl A B = gg |B - A| * (sg A * sg B) := by
  unfold dl
  rw [sig_sub, mul_assoc, abs_mul, abs_of_pos (mul_pos (sg_pos A) (sg_pos B))]
  congr 1
  rcases le_total 0 (B-A) with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (gg_nonneg h)]
  · have : gg (B-A) = - gg (-(B-A)) := by unfold gg; rw [neg_div, Real.sinh_neg]; ring
    rw [abs_of_nonpos h, this, abs_neg, abs_of_nonneg (gg_nonneg (by linarith))]

lemma dn_eq {t : ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ p.2) : dn t p = dl p.1 p.2 ^ t * (sg p.1 ^ (1-t) * sg p.2 ^ (1-t)) := by
  have hg := gg_pos (abs_pos.2 (sub_ne_zero.2 hp.symm))
  have h1 := sg_pos p.1
  have h2 := sg_pos p.2
  unfold dn
  rw [dl_eq, Real.mul_rpow hg.le (by positivity), Real.rpow_sub_one hg.ne', ← Real.mul_rpow h1.le h2.le,
    Real.rpow_sub (by positivity), Real.rpow_one]
  have h3 : 0 < (sg p.1 * sg p.2)^t := by positivity
  field_simp

lemma dn_int {t : ℝ} (h0 : -1 < t) (h1 : t < 1) : Integrable (dn t) := by
  haveI := om_fin h0 h1
  have h := (wd_int (dn_meas t) (dn_nonneg t) (fun _ => 1)).1.1 (integrable_const (μ := om t) 1)
  simpa using h

lemma log_bd {u : ℝ} (hu : 0 < u) : |Real.log u| ≤ 2 * u^(1/2:ℝ) + 2 * u^(-(1/2):ℝ) := by
  have h1 := ph_le (r := 0) (s := 1/2) (by norm_num) hu
  have h2 := ph_le (r := -(1/2)) (s := 0) (by norm_num) hu
  have h3 : 0 < u^(1/2:ℝ) := by positivity
  have h4 : 0 < u^(-(1/2):ℝ) := by positivity
  unfold ph at h1 h2
  norm_num at h1 h2 h3 h4 ⊢
  rw [abs_le]; constructor <;> linarith

lemma base_int {t : ℝ} (h0 : -1 < t) (h1 : t < 1) :
    Integrable (fun p : ℝ × ℝ => ph t (dl p.1 p.2)) ((lam t).prod (lam t)) := by
  have hZ := Zt_pos h1
  have hsm : Measurable sg := sg_cont.measurable
  have hw0 : ∀ p : ℝ × ℝ, 0 ≤ sg p.1 ^ (1-t) * sg p.2 ^ (1-t) / Zt t ^ 2 := fun p => by
    have := sgp_pos p.1 t; have := sgp_pos p.2 t; positivity
  have hss : ∀ t : ℝ, t < 1 → Integrable (fun p : ℝ × ℝ => sg p.1 ^ (1-t) * sg p.2 ^ (1-t)) := fun t ht => by
    rw [Measure.volume_eq_prod]; exact (sg_int ht).mul_prod (sg_int ht)
  rw [lam_prod h1, (wd_int (by fun_prop) hw0 _).1]
  have hdm := dl_meas
  have hpm := ph_meas t
  have hgm := gg_cont.measurable
  by_cases ht : t = 0
  · subst ht
    have hs := sg_int (t := 0) one_pos
    have hsm1 : Measurable sg := sg_cont.measurable
    have a1 : Integrable (fun A => sg A * |Real.log (sg A)|) := by
      have := ((sg_int (t := -(1/2)) (by norm_num)).const_mul 2).add ((sg_int (t := 1/2) (by norm_num)).const_mul 2)
      refine this.mono' (by have := Real.measurable_log.comp hsm1; exact (hsm1.mul (this.abs)).aestronglyMeasurable) (Filter.Eventually.of_forall (fun A => ?_))
      have hA := sg_pos A
      rw [Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (log_bd hA) hA.le
      have e1 : sg A ^ (1 - -(1/2:ℝ)) = sg A * sg A^(1/2:ℝ) := by
        rw [show (1 - -(1/2:ℝ)) = 1 + 1/2 by ring, Real.rpow_add hA, Real.rpow_one]
      have e2 : sg A ^ (1 - (1/2:ℝ)) = sg A * sg A^(-(1/2):ℝ) := by
        rw [show (1 - (1/2:ℝ)) = 1 + -(1/2) by ring, Real.rpow_add hA, Real.rpow_one]
      simp only [Pi.add_apply, e1, e2]; linarith
    have hs1 : Integrable sg := by simpa using hs
    have b1 : Integrable (fun p : ℝ × ℝ => (sg p.1 * |Real.log (sg p.1)|) * sg p.2) := by
      rw [Measure.volume_eq_prod]; exact a1.mul_prod hs1
    have b2 : Integrable (fun p : ℝ × ℝ => sg p.1 * (sg p.2 * |Real.log (sg p.2)|)) := by
      rw [Measure.volume_eq_prod]; exact hs1.mul_prod a1
    have b3 := ((dn_int (t := 1/2) (by norm_num) (by norm_num)).const_mul 2).add ((dn_int (t := -(1/2)) (by norm_num) (by norm_num)).const_mul 2)
    refine (((b1.add b2).add b3).div_const (Zt 0 ^ 2)).mono' (by fun_prop) ?_
    filter_upwards [vol_ne] with p hp
    have hg := gg_pos (abs_pos.2 (sub_ne_zero.2 hp.symm))
    have h1 := sg_pos p.1
    have h2 := sg_pos p.2
    rw [norm_mul, Real.norm_of_nonneg (hw0 p), div_mul_eq_mul_div]
    gcongr
    have e0 : ph 0 (dl p.1 p.2) = Real.log (gg |p.2 - p.1|) + (Real.log (sg p.1) + Real.log (sg p.2)) := by
      unfold ph; rw [if_pos rfl, dl_eq, Real.log_mul hg.ne' (by positivity), Real.log_mul h1.ne' h2.ne']
    have e1 : ∀ x : ℝ, dn x p = sg p.1 * sg p.2 * gg |p.2 - p.1| ^ x := by
      intro x; unfold dn; rw [dl_eq, Real.rpow_sub_one hg.ne']; field_simp
    simp only [Pi.add_apply, e1, sub_zero, Real.rpow_one]
    rw [e0, Real.norm_eq_abs]
    have t1 := abs_add_le (Real.log (gg |p.2 - p.1|)) (Real.log (sg p.1) + Real.log (sg p.2))
    have t2 := abs_add_le (Real.log (sg p.1)) (Real.log (sg p.2))
    have t3 := log_bd hg
    have t4 : |Real.log (gg |p.2 - p.1|) + (Real.log (sg p.1) + Real.log (sg p.2))| ≤ 2 * gg |p.2 - p.1|^(1/2:ℝ) + 2 * gg |p.2 - p.1|^(-(1/2):ℝ) + |Real.log (sg p.1)| + |Real.log (sg p.2)| := by linarith
    have := mul_le_mul_of_nonneg_left t4 (mul_pos h1 h2).le
    linarith
  · have hb := ((dn_int h0 h1).sub (hss t h1)).div_const (t * Zt t ^ 2)
    refine hb.congr ?_
    filter_upwards [vol_ne] with p hp
    simp only [Pi.sub_apply]
    rw [dn_eq hp]; unfold ph; rw [if_neg ht]; field_simp

lemma link {q : ℝ → ℝ} (hq : Monotone q) {t : ℝ} (h0 : -1 < t) (h1 : t < 1)
    (hz : t ≤ 0 → ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), DD q p ≠ 0) :
    (Integrable (fun p : ℝ × ℝ => ph t |q p.1 - q p.2|) ((lam t).prod (lam t)) ↔ Integrable (fun p => ph t (DD q p)) (om t)) ∧
    (Integrable (fun p => ph t (DD q p)) (om t) → ∫ p, ph t |q p.1 - q p.2| ∂((lam t).prod (lam t)) = BB t + (Zt t ^ 2)⁻¹ * ∫ p, ph t (DD q p) ∂(om t)) := by
  have hZ := Zt_pos h1
  have hsm : Measurable sg := sg_cont.measurable
  have hw0 : ∀ p : ℝ × ℝ, 0 ≤ sg p.1 ^ (1-t) * sg p.2 ^ (1-t) / Zt t ^ 2 := fun p => by
    have := sgp_pos p.1 t; have := sgp_pos p.2 t; positivity
  have hb := base_int h0 h1
  unfold BB
  rw [lam_prod h1] at hb ⊢
  rw [(wd_int (by fun_prop) hw0 _).1] at hb ⊢
  rw [(wd_int (by fun_prop) hw0 _).2, (wd_int (by fun_prop) hw0 _).2]
  have ho := wd_int (dn_meas t) (dn_nonneg t) (fun p => ph t (DD q p))
  change (Integrable _ (om t) ↔ _) ∧ ∫ p, _ ∂(om t) = _ at ho
  rw [ho.1, ho.2]
  have hz' : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), t ≤ 0 → DD q p ≠ 0 := by
    by_cases hr0 : t ≤ 0
    · filter_upwards [hz hr0] with p hp _ using hp
    · exact Filter.Eventually.of_forall (fun p hh => absurd hh hr0)
  have key : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), sg p.1 ^ (1-t) * sg p.2 ^ (1-t) / Zt t ^ 2 * ph t |q p.1 - q p.2| =
      sg p.1 ^ (1-t) * sg p.2 ^ (1-t) / Zt t ^ 2 * ph t (dl p.1 p.2) + (Zt t ^ 2)⁻¹ * (dn t p * ph t (DD q p)) := by
    filter_upwards [vol_ne, hz'] with p hp hp2
    have hd := dl_pos hp
    have h3 : |q p.1 - q p.2| = DD q p * dl p.1 p.2 := by
      unfold DD; rw [div_mul_cancel₀ _ hd.ne', abs_sub_comm]
    have h4 := DD_nonneg q p
    rw [h3, ph_mul h4 hd (fun h => lt_of_le_of_ne h4 (hp2 h.le).symm), dn_eq hp]
    field_simp
  constructor
  · rw [integrable_congr key]
    constructor
    · intro h
      have := (h.sub hb).const_mul (Zt t ^ 2)
      refine this.congr (Filter.Eventually.of_forall (fun p => ?_))
      simp only [Pi.sub_apply]; field_simp; ring
    · intro h
      exact hb.add (h.const_mul _)
  · intro h
    rw [integral_congr_ae key, integral_add hb (h.const_mul _), integral_const_mul]

lemma brq {q : ℝ → ℝ} (hq : Monotone q) {c d : ℝ} (hcd : ∀ x, q x ∈ Icc c d) {t : ℝ} (h0 : -1 < t) (h1 : t < 1) :
    (0 < powerMean t ((lam t).map q) → Integrable (fun p => ph t (DD q p)) (om t) ∧ (t ≤ 0 → ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), DD q p ≠ 0)) ∧
    (Integrable (fun p => ph t (DD q p)) (om t) → (t ≤ 0 → ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), DD q p ≠ 0) →
      (t ≤ 0 → 0 < powerMean t ((lam t).map q)) ∧ ph t (powerMean t ((lam t).map q)) = BB t + (Zt t ^ 2)⁻¹ * ∫ p, ph t (DD q p) ∂(om t)) := by
  haveI := lam_prob h1
  have hqm := hq.measurable
  haveI : IsProbabilityMeasure ((lam t).map q) := Measure.isProbabilityMeasure_map hqm.aemeasurable
  have hprod : ((lam t).map q).prod ((lam t).map q) = ((lam t).prod (lam t)).map (Prod.map q q) := Measure.map_prod_map _ _ hqm hqm
  have hmm : Measurable (Prod.map q q) := hqm.prodMap hqm
  have hphm : Measurable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) := (ph_meas t).comp (by fun_prop)
  have hR : ∀ᵐ p ∂(((lam t).map q).prod ((lam t).map q)), |p.1 - p.2| ≤ d - c := by
    rw [hprod, ae_map_iff hmm.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
    refine Filter.Eventually.of_forall (fun p => ?_)
    have h1 := hcd p.1; have h2 := hcd p.2
    simp only [Prod.map_apply', abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hb := br h1 hR
  have hne : (∀ᵐ p ∂(((lam t).map q).prod ((lam t).map q)), p.1 ≠ p.2) ↔ ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), DD q p ≠ 0 := by
    have hms : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [hprod, ae_map_iff hmm.aemeasurable hms, lam_ae h1]
    refine Filter.eventually_congr ?_
    filter_upwards [vol_ne] with p hp
    unfold DD
    simp only [Prod.map_apply', ne_eq, div_eq_zero_iff, abs_eq_zero, (dl_pos hp).ne', or_false, sub_eq_zero]
    exact not_congr eq_comm
  have hi : Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (((lam t).map q).prod ((lam t).map q)) ↔ Integrable (fun p : ℝ × ℝ => ph t |q p.1 - q p.2|) ((lam t).prod (lam t)) := by
    rw [hprod, integrable_map_measure hphm.aestronglyMeasurable hmm.aemeasurable]; rfl
  have he : ∫ p, ph t |p.1 - p.2| ∂(((lam t).map q).prod ((lam t).map q)) = ∫ p, ph t |q p.1 - q p.2| ∂((lam t).prod (lam t)) := by
    rw [hprod, integral_map hmm.aemeasurable hphm.aestronglyMeasurable]; rfl
  rw [hne, hi, he] at hb
  constructor
  · intro h
    obtain ⟨a1, a2⟩ := hb.1 h
    exact ⟨(link hq h0 h1 a2).1.1 a1, a2⟩
  · intro a1 a2
    have := link hq h0 h1 a2
    rw [← this.2 a1]
    exact hb.2 (this.1.2 a1) a2

lemma quantile_exists (lam ν : Measure ℝ) [IsProbabilityMeasure lam] [IsProbabilityMeasure ν]
    (hna : ∀ x, lam {x} = 0) {c d : ℝ} (hcd : ν (Icc c d)ᶜ = 0) :
    ∃ q : ℝ → ℝ, Monotone q ∧ (∀ x, q x ∈ Icc c d) ∧ lam.map q = ν := by
  classical
  set F : ℝ → ℝ := fun x => ν.real (Iic x) with hF
  set T : ℝ → ℝ := fun x => lam.real (Iic x) with hT
  have hFm : Monotone F := fun x y h => measureReal_mono (Iic_subset_Iic.2 h)
  have hTm : Monotone T := fun x y h => measureReal_mono (Iic_subset_Iic.2 h)
  have hT1 : ∀ x, T x ≤ 1 := fun x => measureReal_le_one
  have hFd : F d = 1 := by
    have : ν (Iic d)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 Icc_subset_Iic_self) hcd
    have h2 := (prob_compl_eq_zero_iff measurableSet_Iic).1 this
    simp [hF, measureReal_def, h2]
  have hcd' : c ≤ d := by
    by_contra h
    rw [Icc_eq_empty h] at hcd
    simp at hcd
  have hFc : ∀ x, x < c → F x = 0 := by
    intro x hx
    have : ν (Iic x) = 0 := measure_mono_null (t := (Icc c d)ᶜ) (fun y (hy : y ≤ x) (hy2 : y ∈ Icc c d) => by linarith [hy2.1]) hcd
    simp [hF, measureReal_def, this]
  set S : ℝ → Set ℝ := fun x => {y | y ∈ Icc c d ∧ T x ≤ F y} with hS
  have hSd : ∀ x, d ∈ S x := fun x => ⟨⟨hcd', le_rfl⟩, by rw [hFd]; exact hT1 x⟩
  have hSb : ∀ x, BddBelow (S x) := fun x => ⟨c, fun y hy => hy.1.1⟩
  have hFcont : ∀ x, ContinuousWithinAt F (Ici x) x := by
    intro x
    have := (ProbabilityTheory.cdf ν).right_continuous x
    have e : (fun x => ProbabilityTheory.cdf ν x) = F := by ext x; exact ProbabilityTheory.cdf_eq_real ν x
    rw [← e]; exact this
  set q : ℝ → ℝ := fun x => sInf (S x) with hq
  have hqmem : ∀ x, q x ∈ Icc c d := fun x => ⟨le_csInf ⟨d, hSd x⟩ (fun y hy => hy.1.1), csInf_le (hSb x) (hSd x)⟩
  have hqF : ∀ x, T x ≤ F (q x) := by
    intro x
    have h1 : Filter.Tendsto F (nhdsWithin (q x) (Ioi (q x))) (nhds (F (q x))) := (hFcont (q x)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt ⟨d, hSd x⟩ hy
    exact hz.2.trans (hFm hzy.le)
  have hgal : ∀ x y, c ≤ y → (q x ≤ y ↔ T x ≤ F y) := by
    intro x y hy
    constructor
    · intro h; exact (hqF x).trans (hFm h)
    · intro h
      rcases le_total y d with h1 | h1
      · exact csInf_le (hSb x) ⟨⟨hy, h1⟩, h⟩
      · exact (hqmem x).2.trans h1
  have hqm : Monotone q := by
    intro x y hxy
    exact csInf_le_csInf (hSb x) ⟨d, hSd y⟩ (fun z hz => ⟨hz.1, (hTm hxy).trans hz.2⟩)
  refine ⟨q, hqm, hqmem, ?_⟩
  haveI : IsProbabilityMeasure (lam.map q) := Measure.isProbabilityMeasure_map hqm.measurable.aemeasurable
  refine Measure.eq_of_cdf _ _ ?_
  ext y
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.map_apply hqm.measurable measurableSet_Iic, ← measureReal_def]
  change _ = F y
  by_cases hy : y < c
  · rw [hFc y hy]
    have : q ⁻¹' Iic y = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hy.trans_le (hqmem x).1
    rw [this]; simp
  push Not at hy
  have hset : q ⁻¹' Iic y = {x | T x ≤ F y} := by ext x; exact hgal x y hy
  rw [hset]
  -- T continuous with limits
  have hTe : (fun x => ProbabilityTheory.cdf lam x) = T := by ext x; exact ProbabilityTheory.cdf_eq_real lam x
  have hTtop : Filter.Tendsto T Filter.atTop (nhds 1) := by rw [← hTe]; exact ProbabilityTheory.tendsto_cdf_atTop lam
  have hTbot : Filter.Tendsto T Filter.atBot (nhds 0) := by rw [← hTe]; exact ProbabilityTheory.tendsto_cdf_atBot lam
  have hTc : Continuous T := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [← hTe]
    have h1 := (ProbabilityTheory.cdf lam).measure_singleton x
    rw [ProbabilityTheory.measure_cdf, hna x] at h1
    have h2 := ENNReal.ofReal_eq_zero.1 h1.symm
    have h3 := (ProbabilityTheory.cdf lam).mono.leftLim_le (le_refl x)
    rw [(ProbabilityTheory.cdf lam).mono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
    linarith
  have hF1 : F y ≤ 1 := measureReal_le_one
  have hF0 : 0 ≤ F y := measureReal_nonneg
  rcases hF1.eq_or_lt with h1 | h1
  · rw [h1]
    have : {x | T x ≤ 1} = univ := eq_univ_of_forall hT1
    rw [this]; simp
  · -- the set is a lower set, bounded above, closed
    obtain ⟨u, hu⟩ := (hTtop.eventually (lt_mem_nhds h1)).exists
    by_cases hne : ∃ x, T x ≤ F y
    · obtain ⟨x0, hx0⟩ := hne
      have hx0u : x0 ≤ u := by
        by_contra h; push Not at h; have := hTm h.le; linarith
      obtain ⟨z, hz, hzF⟩ := intermediate_value_Icc hx0u hTc.continuousOn ⟨hx0, hu.le⟩
      apply le_antisymm
      · -- approximating from right
        have hcl : IsClosed {x | T x ≤ F y} := isClosed_le hTc continuous_const
        have hbd : BddAbove {x | T x ≤ F y} := ⟨u, fun w hw => by
          by_contra h; push Not at h; have := hTm h.le; have hw : T w ≤ F y := hw; linarith⟩
        have hmem := hcl.csSup_mem ⟨x0, hx0⟩ hbd
        calc lam.real {x | T x ≤ F y} ≤ lam.real (Iic (sSup {x | T x ≤ F y})) := measureReal_mono (fun w hw => le_csSup hbd hw)
          _ ≤ F y := hmem
      · calc F y = T z := hzF.symm
          _ ≤ _ := measureReal_mono (fun w hw => (hTm hw).trans hzF.le)
    · push Not at hne
      have : {x | T x ≤ F y} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]; exact hne x
      rw [this]
      have h3 : F y ≤ 0 := ge_of_tendsto hTbot (Filter.Eventually.of_forall (fun x => (hne x).le))
      simp; linarith

lemma ph_inj {t u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : t ≤ 0 → 0 < u) (h2 : t ≤ 0 → 0 < v) (h : ph t u = ph t v) : u = v := by
  rcases lt_trichotomy u v with h3 | h3 | h3
  · exact absurd h (ph_strict hu h1 h3).ne
  · exact h3
  · exact absurd h (ph_strict hv h2 h3).ne'

lemma ph_le_iff {t u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : t ≤ 0 → 0 < u) (h2 : t ≤ 0 → 0 < v) : ph t u ≤ ph t v ↔ u ≤ v := by
  constructor
  · intro h
    by_contra h3
    push Not at h3
    exact absurd h (not_le.2 (ph_strict hv h2 h3))
  · intro h
    rcases h.eq_or_lt with h3 | h3
    · rw [h3]
    · exact (ph_strict hu h1 h3).le

lemma sup_bd {ν : Measure ℝ} [IsProbabilityMeasure ν] {c d : ℝ} (h : ν (Icc c d)ᶜ = 0) : ∀ᵐ p ∂(ν.prod ν), |p.1 - p.2| ≤ d - c := by
  have h1 : ∀ᵐ x ∂ν, x ∈ Icc c d := by rw [ae_iff]; exact h
  have h2 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae h1
  have h3 := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae h1
  filter_upwards [h2, h3] with p hp hq
  rw [abs_le]; constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]

lemma pm_le {t : ℝ} (ht : t < 1) {ν : Measure ℝ} [IsProbabilityMeasure ν] {c d : ℝ} (hcd : c < d) (h : ν (Icc c d)ᶜ = 0) :
    powerMean t ν ≤ d - c := by
  have hR := sup_bd h
  have hb := br ht hR
  rcases (pm_nonneg t ν).eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  obtain ⟨i1, i2⟩ := hb.1 h0
  have h3 := (hb.2 i1 i2).2
  have hdc : 0 < d - c := by linarith
  rw [← ph_le_iff h0.le hdc.le (fun _ => h0) (fun _ => hdc), h3]
  have h4 : ∀ᵐ p ∂(ν.prod ν), t ≤ 0 → p.1 ≠ p.2 := by
    by_cases hr0 : t ≤ 0
    · filter_upwards [i2 hr0] with p hp _ using hp
    · exact Filter.Eventually.of_forall (fun p hh => absurd hh hr0)
  calc ∫ p, ph t |p.1 - p.2| ∂(ν.prod ν) ≤ ∫ p, ph t (d-c) ∂(ν.prod ν) := by
        refine integral_mono_ae i1 (integrable_const _) ?_
        filter_upwards [hR, h4] with p hp hp2
        exact (ph_le_iff (abs_nonneg _) hdc.le (fun h => abs_pos.2 (sub_ne_zero.2 (hp2 h))) (fun _ => hdc)).2 hp
    _ = _ := by simp

lemma pm_scale_aux {t : ℝ} (ht : t < 1) {ν : Measure ℝ} [IsProbabilityMeasure ν] {c d : ℝ} (h : ν (Icc c d)ᶜ = 0) {k b : ℝ} (hk : 0 < k)
    (h0 : 0 < powerMean t ν) : powerMean t (ν.map (fun x => k * x + b)) = k * powerMean t ν := by
  have hR := sup_bd h
  have hm : Measurable (fun x : ℝ => k * x + b) := by fun_prop
  haveI : IsProbabilityMeasure (ν.map (fun x => k * x + b)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hprod : (ν.map (fun x => k * x + b)).prod (ν.map (fun x => k * x + b)) = (ν.prod ν).map (Prod.map (fun x => k * x + b) (fun x => k * x + b)) := Measure.map_prod_map _ _ hm hm
  have hmm : Measurable (Prod.map (fun x : ℝ => k * x + b) (fun x : ℝ => k * x + b)) := hm.prodMap hm
  have hphm : Measurable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) := (ph_meas t).comp (by fun_prop)
  have e0 : ∀ x y : ℝ, |k * x + b - (k * y + b)| = |x - y| * k := by
    intro x y; rw [show k * x + b - (k * y + b) = (x-y)*k by ring, abs_mul, abs_of_pos hk]
  have hR2 : ∀ᵐ p ∂((ν.map (fun x => k * x + b)).prod (ν.map (fun x => k * x + b))), |p.1 - p.2| ≤ (d-c)*k := by
    rw [hprod, ae_map_iff hmm.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
    filter_upwards [hR] with p hp
    simp only [Prod.map_apply', e0]; gcongr
  obtain ⟨i1, i2⟩ := (br ht hR).1 h0
  have i3 := ((br ht hR).2 i1 i2).2
  have h4 : ∀ᵐ p ∂(ν.prod ν), t ≤ 0 → p.1 ≠ p.2 := by
    by_cases hr0 : t ≤ 0
    · filter_upwards [i2 hr0] with p hp _ using hp
    · exact Filter.Eventually.of_forall (fun p hh => absurd hh hr0)
  have key : ∀ᵐ p ∂(ν.prod ν), ph t |k * p.1 + b - (k * p.2 + b)| = ph t k + k^t * ph t |p.1 - p.2| := by
    filter_upwards [h4] with p hp
    rw [e0, ph_mul (abs_nonneg _) hk (fun h => abs_pos.2 (sub_ne_zero.2 (hp h.le)))]
  have j1 : Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) ((ν.map (fun x => k * x + b)).prod (ν.map (fun x => k * x + b))) := by
    rw [hprod, integrable_map_measure hphm.aestronglyMeasurable hmm.aemeasurable]
    exact ((integrable_const (ph t k)).add (i1.const_mul (k^t))).congr (key.mono (fun p hp => hp.symm))
  have j2 : t ≤ 0 → ∀ᵐ p ∂((ν.map (fun x => k * x + b)).prod (ν.map (fun x => k * x + b))), p.1 ≠ p.2 := by
    intro ht0
    have hms : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [hprod, ae_map_iff hmm.aemeasurable hms]
    filter_upwards [i2 ht0] with p hp he
    simp only [Prod.map_apply'] at he
    exact hp (by have : k * p.1 = k * p.2 := by linarith
                 exact mul_left_cancel₀ hk.ne' this)
  obtain ⟨j3, j4⟩ := (br ht hR2).2 j1 j2
  refine ph_inj (pm_nonneg _ _) (by positivity) j3 (fun _ => by positivity) ?_
  rw [j4, mul_comm k, ph_mul h0.le hk (fun _ => h0), i3, hprod, integral_map hmm.aemeasurable hphm.aestronglyMeasurable]
  simp only [Prod.map_apply']
  rw [integral_congr_ae key, integral_add (integrable_const _) (i1.const_mul _), integral_const_mul]
  simp

lemma pm_scale {t : ℝ} (ht : t < 1) {ν : Measure ℝ} [IsProbabilityMeasure ν] {c d : ℝ} (h : ν (Icc c d)ᶜ = 0) {k : ℝ} (b : ℝ) (hk : 0 < k) :
    powerMean t (ν.map (fun x => k * x + b)) = k * powerMean t ν := by
  rcases (pm_nonneg t ν).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    by_contra hne
    have hm : Measurable (fun x : ℝ => k * x + b) := by fun_prop
    haveI : IsProbabilityMeasure (ν.map (fun x => k * x + b)) := Measure.isProbabilityMeasure_map hm.aemeasurable
    have hpos := lt_of_le_of_ne (pm_nonneg t (ν.map (fun x => k * x + b))) (Ne.symm hne)
    have hs : (ν.map (fun x => k * x + b)) (Icc (k*c+b) (k*d+b))ᶜ = 0 := by
      rw [Measure.map_apply hm measurableSet_Icc.compl]
      refine measure_mono_null (fun x hx => ?_) h
      intro hx2
      apply hx
      constructor <;> nlinarith [hx2.1, hx2.2]
    have := pm_scale_aux ht hs (k := k⁻¹) (b := -(k⁻¹*b)) (by positivity) hpos
    rw [Measure.map_map (by fun_prop) hm] at this
    have e : (fun x => k⁻¹ * x + -(k⁻¹*b)) ∘ (fun x => k * x + b) = id := by
      ext x; simp only [Function.comp, id]; field_simp; ring
    rw [e, Measure.map_id, ← h0] at this
    have : 0 < k⁻¹ * powerMean t (ν.map (fun x => k * x + b)) := by positivity
    linarith
  · exact pm_scale_aux ht h hk h0

lemma cap_nonneg (t : ℝ) (K : Set ℝ) : 0 ≤ capacity t K := by
  unfold capacity
  refine Real.sSup_nonneg ?_
  rintro v ⟨μ, _, rfl⟩
  exact pm_nonneg _ _

lemma cap_bdd {t : ℝ} (ht : t < 1) {K : Set ℝ} (hK : IsCompact K) : BddAbove {v : ℝ | ∃ μ, SupportedLaw K μ ∧ v = powerMean t μ} := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  rw [Real.closedBall_eq_Icc] at hR
  refine ⟨(0 + (|R|+1)) - (0 - (|R|+1)), ?_⟩
  rintro v ⟨μ, ⟨h1, h2⟩, rfl⟩
  have := abs_nonneg R
  refine pm_le ht (by linarith) (measure_mono_null (compl_subset_compl.2 (hR.trans (Icc_subset_Icc ?_ ?_))) h2) <;> linarith [le_abs_self R]

lemma le_cap {t : ℝ} (ht : t < 1) {K : Set ℝ} (hK : IsCompact K) {μ : Measure ℝ} (h : SupportedLaw K μ) : powerMean t μ ≤ capacity t K :=
  le_csSup (cap_bdd ht hK) ⟨μ, h, rfl⟩

lemma cap_ex {t x : ℝ} {K : Set ℝ} (hx : 0 ≤ x) (h : x < capacity t K) : ∃ μ, SupportedLaw K μ ∧ x < powerMean t μ := by
  unfold capacity at h
  have hne : {v : ℝ | ∃ μ, SupportedLaw K μ ∧ v = powerMean t μ}.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    rw [hh, Real.sSup_empty] at h; linarith
  obtain ⟨v, ⟨μ, h1, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hne h
  exact ⟨μ, h1, h2⟩

noncomputable def EE (t : ℝ) : ℝ := powerMean t ((lam t).map Real.sigmoid)

lemma sig_Icc (x : ℝ) : Real.sigmoid x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.sigmoid_strictMono.monotone.le_of_tendsto Real.tendsto_sigmoid_atBot x, Real.sigmoid_strictMono.monotone.ge_of_tendsto Real.tendsto_sigmoid_atTop x⟩

lemma DD_sig {p : ℝ × ℝ} (h : p.1 ≠ p.2) : DD Real.sigmoid p = 1 := by
  have := dl_pos h
  unfold DD; exact div_self this.ne'

lemma EE_eq {t : ℝ} (h0 : -1 < t) (h1 : t < 1) : 0 < EE t ∧ ph t (EE t) = BB t := by
  have ho : ∀ᵐ p ∂(om t), ph t (DD Real.sigmoid p) = 0 := by
    rw [om_ae]
    filter_upwards [vol_ne] with p hp
    rw [DD_sig hp, ph_one]
  have hb := (brq Real.sigmoid_strictMono.monotone sig_Icc h0 h1).2 ((integrable_zero _ _ _).congr (ho.mono (fun p hp => hp.symm)))
    (fun _ => by filter_upwards [vol_ne] with p hp; rw [DD_sig hp]; exact one_ne_zero)
  rw [integral_congr_ae ho] at hb
  simp only [integral_zero, mul_zero, add_zero] at hb
  change (t ≤ 0 → 0 < EE t) ∧ ph t (EE t) = BB t at hb
  refine ⟨?_, hb.2⟩
  rcases (pm_nonneg t ((lam t).map Real.sigmoid)).eq_or_lt with h | h
  · have hE : EE t = 0 := h.symm
    have ht0 : 0 < t := by
      by_contra hh; have := hb.1 (not_lt.1 hh); linarith
    exfalso
    haveI := lam_prob h1
    have h2 := hb.2
    rw [hE] at h2
    have hi := base_int h0 h1
    have h3 : ∫ p, (ph t (dl p.1 p.2) - ph t 0) ∂((lam t).prod (lam t)) = 0 := by
      rw [integral_sub hi (integrable_const _)]
      change BB t - _ = 0
      rw [← h2]; simp
    have hpos : ∀ᵐ p ∂((lam t).prod (lam t)), 0 < ph t (dl p.1 p.2) - ph t 0 := by
      rw [lam_ae h1]
      filter_upwards [vol_ne] with p hp
      exact sub_pos.2 (ph_strict le_rfl (fun h => absurd ht0 (not_lt.2 h)) (dl_pos hp))
    have h4 := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono (fun p hp => hp.le)) (hi.sub (integrable_const _))).1 h3
    have h5 : ∀ᵐ p ∂((lam t).prod (lam t)), False := by
      filter_upwards [hpos, h4] with p hp hp2
      exact hp.ne' hp2
    exact IsProbabilityMeasure.ne_zero ((lam t).prod (lam t)) (by simpa using h5)
  · exact h

lemma lam_na {t : ℝ} (x : ℝ) : lam t {x} = 0 :=
  (withDensity_absolutelyContinuous _ _) (by simp)

lemma mono_lims {q : ℝ → ℝ} (hq : Monotone q) {c d : ℝ} (hcd : ∀ x, q x ∈ Icc c d) :
    ∃ a b, Filter.Tendsto q Filter.atBot (nhds a) ∧ Filter.Tendsto q Filter.atTop (nhds b) ∧ c ≤ a ∧ b ≤ d := by
  have h1 := tendsto_atBot_ciInf hq ⟨c, by rintro _ ⟨x, rfl⟩; exact (hcd x).1⟩
  have h2 := tendsto_atTop_ciSup hq ⟨d, by rintro _ ⟨x, rfl⟩; exact (hcd x).2⟩
  exact ⟨_, _, h1, h2, ge_of_tendsto h1 (Filter.Eventually.of_forall (fun x => (hcd x).1)), le_of_tendsto h2 (Filter.Eventually.of_forall (fun x => (hcd x).2))⟩

lemma opt01 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : ν (Icc 0 1)ᶜ = 0) :
    powerMean t ν ≤ EE t := by
  haveI := lam_prob h1
  obtain ⟨hE, hE2⟩ := EE_eq h0 h1
  rcases (pm_nonneg t ν).eq_or_lt with h2 | h2
  · rw [← h2]; exact hE.le
  obtain ⟨q, hq, hr, rfl⟩ := quantile_exists (lam t) ν (fun x => lam_na x) h
  have hb := brq hq hr h0 h1
  obtain ⟨i1, i2⟩ := hb.1 h2
  have i3 := (hb.2 i1 i2).2
  rw [← ph_le_iff h2.le hE.le (fun _ => h2) (fun _ => hE), i3, hE2]
  obtain ⟨a, b, la, lb, ha, hb'⟩ := mono_lims hq hr
  obtain ⟨j1, j2⟩ := DD_int hq la lb h0 h1
  haveI := om_fin h0 h1
  have hi2 : ∀ᵐ p ∂(om t), t ≤ 0 → DD q p ≠ 0 := by
    by_cases hr0 : t ≤ 0
    · rw [om_ae]; filter_upwards [i2 hr0] with p hp _ using hp
    · exact Filter.Eventually.of_forall (fun p hh => absurd hh hr0)
  have h5 : ∫ p, ph t (DD q p) ∂(om t) ≤ ∫ p, (DD q p - 1) ∂(om t) := by
    refine integral_mono_ae i1 (j1.sub (integrable_const _)) ?_
    filter_upwards [hi2] with p hp
    exact ph_le_sub h1 (DD_nonneg q p) (fun h => lt_of_le_of_ne (DD_nonneg q p) (hp h).symm)
  rw [integral_sub j1 (integrable_const _), j2] at h5
  have u1 : (om t).real univ = 2 * (JJ t).toReal := by rw [measureReal_def, om_univ]; simp
  simp only [integral_const, u1, smul_eq_mul, mul_one] at h5
  have h6 : 0 ≤ (JJ t).toReal := ENNReal.toReal_nonneg
  have h7 : ∫ p, ph t (DD q p) ∂(om t) ≤ 0 := by nlinarith
  have h8 : 0 < (Zt t ^ 2)⁻¹ := by have := Zt_pos h1; positivity
  nlinarith

lemma eqm_law {t : ℝ} (h1 : t < 1) {c d : ℝ} (hcd : c < d) :
    SupportedLaw (Icc c d) ((lam t).map (fun x => (d-c) * Real.sigmoid x + c)) ∧ powerMean t ((lam t).map (fun x => (d-c) * Real.sigmoid x + c)) = (d-c) * EE t := by
  haveI := lam_prob h1
  have hs := sigm_meas
  haveI : IsProbabilityMeasure ((lam t).map Real.sigmoid) := Measure.isProbabilityMeasure_map hs.aemeasurable
  have hm : Measurable (fun x => (d-c) * Real.sigmoid x + c) := by fun_prop
  refine ⟨⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_⟩, ?_⟩
  · rw [Measure.map_apply hm measurableSet_Icc.compl]
    have : (fun x => (d-c) * Real.sigmoid x + c) ⁻¹' (Icc c d)ᶜ = ∅ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      have := sig_Icc x
      constructor <;> nlinarith [this.1, this.2]
    rw [this]; simp
  · have h2 : ((lam t).map Real.sigmoid) (Icc 0 1)ᶜ = 0 := by
      rw [Measure.map_apply hs measurableSet_Icc.compl]
      have : Real.sigmoid ⁻¹' (Icc 0 1)ᶜ = ∅ := by
        ext x
        simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
        exact sig_Icc x
      rw [this]; simp
    have := pm_scale h1 h2 c (sub_pos.2 hcd)
    rw [Measure.map_map (by fun_prop) hs] at this
    exact this

lemma cap_Icc {t : ℝ} (h0 : -1 < t) (h1 : t < 1) {c d : ℝ} (hcd : c < d) : capacity t (Icc c d) = (d-c) * EE t := by
  obtain ⟨l1, l2⟩ := eqm_law h1 hcd
  have hdc := sub_pos.2 hcd
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨μ, ⟨hμ1, hμ2⟩, h3⟩ := cap_ex (mul_nonneg hdc.le (EE_eq h0 h1).1.le) hlt
    have h4 := pm_scale h1 hμ2 (k := (d-c)⁻¹) (-((d-c)⁻¹*c)) (by positivity)
    have hm : Measurable (fun x => (d-c)⁻¹ * x + -((d-c)⁻¹*c)) := by fun_prop
    haveI : IsProbabilityMeasure (μ.map (fun x => (d-c)⁻¹ * x + -((d-c)⁻¹*c))) := Measure.isProbabilityMeasure_map hm.aemeasurable
    have h5 : (μ.map (fun x => (d-c)⁻¹ * x + -((d-c)⁻¹*c))) (Icc 0 1)ᶜ = 0 := by
      rw [Measure.map_apply hm measurableSet_Icc.compl]
      refine measure_mono_null (t := (Icc c d)ᶜ) (fun x hx (hx2 : x ∈ Icc c d) => hx ?_) hμ2
      have e : (d-c)⁻¹ * x + -((d-c)⁻¹*c) = (x-c)/(d-c) := by field_simp; ring
      change (d-c)⁻¹ * x + -((d-c)⁻¹*c) ∈ Icc 0 1
      rw [e]
      exact ⟨div_nonneg (by linarith [hx2.1]) hdc.le, (div_le_one hdc).2 (by linarith [hx2.2])⟩
    have h6 := opt01 h0 h1 h5
    rw [h4, inv_mul_le_iff₀ hdc] at h6
    linarith
  · rw [← l2]; exact le_cap h1 isCompact_Icc l1

lemma ph_nonneg {t w : ℝ} (hw : 1 ≤ w) : 0 ≤ ph t w := by
  rw [← ph_one t]
  exact (ph_le_iff zero_le_one (by linarith) (fun _ => one_pos) (fun _ => by linarith)).2 hw

lemma ph_nonpos {t w : ℝ} (h0 : 0 ≤ w) (h : t ≤ 0 → 0 < w) (hw : w ≤ 1) : ph t w ≤ 0 := by
  rw [← ph_one t]
  exact (ph_le_iff h0 zero_le_one h (fun _ => one_pos)).2 hw

lemma psi_ge {r s u v : ℝ} (hrs : r < s) (hv : 1 ≤ v) (huv : v ≤ u) : ph s v - ph r v ≤ ph s u - ph r u := by
  have hv0 : 0 < v := by linarith
  have hw : 1 ≤ u / v := (one_le_div hv0).2 huv
  have hw0 : 0 < u / v := by linarith
  have e1 := ph_mul (t := s) hw0.le hv0 (fun _ => hw0)
  have e2 := ph_mul (t := r) hw0.le hv0 (fun _ => hw0)
  rw [div_mul_cancel₀ _ hv0.ne'] at e1 e2
  have h1 : v^r ≤ v^s := Real.rpow_le_rpow_of_exponent_le hv hrs.le
  have h2 := ph_le hrs hw0
  have h3 : 0 ≤ ph r (u/v) := ph_nonneg hw
  have h4 : 0 < v^r := by positivity
  have := mul_le_mul h1 h2 h3 (h4.le.trans h1)
  linarith

lemma psi_le {r s u v : ℝ} (hrs : r < s) (hv0 : 0 < v) (hv : v ≤ 1) (hu : 0 ≤ u) (h : r ≤ 0 → 0 < u) (huv : u ≤ v) :
    ph s v - ph r v ≤ ph s u - ph r u := by
  have hw : u / v ≤ 1 := (div_le_one hv0).2 huv
  have hw0 : 0 ≤ u / v := by positivity
  have hw1 : r ≤ 0 → 0 < u / v := fun hr => div_pos (h hr) hv0
  have e1 := ph_mul (t := s) hw0 hv0 (fun hs => hw1 (by linarith))
  have e2 := ph_mul (t := r) hw0 hv0 (fun hs => hw1 hs.le)
  rw [div_mul_cancel₀ _ hv0.ne'] at e1 e2
  have h1 : v^s ≤ v^r := Real.rpow_le_rpow_of_exponent_ge hv0 hv hrs.le
  have h2 := ph_le' hrs hw0 hw1
  have h3 : ph r (u/v) ≤ 0 := ph_nonpos hw0 hw1 hw
  have h4 : 0 < v^s := by positivity
  have h5 := mul_le_mul_of_nonneg_left h2 h4.le
  have h6 := mul_le_mul_of_nonpos_right h1 h3
  linarith

lemma psi_lim {r s : ℝ} (hrs : r < s) {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) (h1 : ∀ n, r ≤ 0 → 0 < u n)
    (h : Filter.Tendsto (fun n => ph s (u n) - ph r (u n)) Filter.atTop (nhds 0)) : Filter.Tendsto u Filter.atTop (nhds 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    set v := max a (1/2) with hv
    have hv1 : v < 1 := max_lt ha (by norm_num)
    have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) (le_max_right a (1/2))
    have hd : 0 < ph s v - ph r v := sub_pos.2 (ph_lt hrs hv0 hv1.ne)
    filter_upwards [h.eventually (gt_mem_nhds hd)] with n hn
    by_contra hh
    push Not at hh
    exact absurd (psi_le hrs hv0 hv1.le (h0 n) (h1 n) (hh.trans (le_max_left _ _))) (not_le.2 hn)
  · intro b hb
    have hd : 0 < ph s b - ph r b := sub_pos.2 (ph_lt hrs (by linarith) hb.ne')
    filter_upwards [h.eventually (gt_mem_nhds hd)] with n hn
    by_contra hh
    push Not at hh
    exact absurd (psi_ge hrs hb.le hh) (not_le.2 hn)

lemma main1 {r s : ℝ} (hr : -1 < r) (hrs : r < s) (hs : s < 1) {c d : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Icc c d)ᶜ = 0) (h0 : 0 < powerMean r ν) {k : ℝ} (hk : k = powerMean r ν / EE r) :
    ∃ q : ℝ → ℝ, Monotone q ∧ (lam r).map q = ν ∧ (∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), r ≤ 0 → DD (fun x => q x / k) p ≠ 0) ∧
      Integrable (fun p => ph s (DD (fun x => q x / k) p) - ph r (DD (fun x => q x / k) p)) (om s) ∧
      ∫ p, (ph s (DD (fun x => q x / k) p) - ph r (DD (fun x => q x / k) p)) ∂(om s) ≤ Zt s ^ 2 * (ph s (powerMean s ((lam s).map q) / k) - ph s (EE s)) ∧
      k * EE s ≤ powerMean s ((lam s).map q) := by
  have hr1 := hrs.trans hs
  have hs0 := hr.trans hrs
  haveI := lam_prob hr1
  haveI := lam_prob hs
  obtain ⟨hEr, hEr2⟩ := EE_eq hr hr1
  obtain ⟨hEs, hEs2⟩ := EE_eq hs0 hs
  have hk0 : 0 < k := by rw [hk]; positivity
  obtain ⟨q, hq, hran, hmap⟩ := quantile_exists (lam r) ν (fun x => lam_na x) hν
  have hqm := hq.measurable
  set q' : ℝ → ℝ := fun x => q x / k with hq'
  have hq'm : Monotone q' := fun x y h => div_le_div_of_nonneg_right (hq h) hk0.le
  have hran' : ∀ x, q' x ∈ Icc (c/k) (d/k) := fun x => ⟨div_le_div_of_nonneg_right (hran x).1 hk0.le, div_le_div_of_nonneg_right (hran x).2 hk0.le⟩
  have hsc : ∀ t, t < 1 → powerMean t ((lam t).map q') = powerMean t ((lam t).map q) / k := by
    intro t ht
    haveI := lam_prob ht
    haveI : IsProbabilityMeasure ((lam t).map q) := Measure.isProbabilityMeasure_map hqm.aemeasurable
    have h2 : ((lam t).map q) (Icc c d)ᶜ = 0 := by
      rw [Measure.map_apply hqm measurableSet_Icc.compl]
      have : q ⁻¹' (Icc c d)ᶜ = ∅ := by
        ext x
        simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
        exact hran x
      rw [this]; simp
    have h3 := pm_scale ht h2 0 (inv_pos.2 hk0)
    rw [Measure.map_map (by fun_prop) hqm] at h3
    have e : (fun x => k⁻¹ * x + 0) ∘ q = q' := by ext x; simp only [Function.comp, hq']; field_simp; ring
    rw [e] at h3
    rw [h3]; field_simp
  have hpr : powerMean r ((lam r).map q') = EE r := by
    rw [hsc r hr1, hmap, hk]; field_simp
  have hb := brq hq'm hran' hr hr1
  rw [hpr] at hb
  obtain ⟨i1, i2⟩ := hb.1 hEr
  have i3 := (hb.2 i1 i2).2
  have hZr := Zt_pos hr1
  have hZs := Zt_pos hs
  have hX : ∫ p, ph r (DD q' p) ∂(om r) = 0 := by
    rw [hEr2] at i3
    have : (Zt r ^ 2)⁻¹ * ∫ p, ph r (DD q' p) ∂(om r) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · have : 0 < (Zt r ^ 2)⁻¹ := by positivity
      linarith
    · exact h
  obtain ⟨a, b, la, lb, -, -⟩ := mono_lims hq'm hran'
  obtain ⟨j1, j2, j3⟩ := core hq'm la lb hr hrs hs i1 (fun h => om_ae.2 (i2 h))
  rw [hX, mul_zero] at j3
  have hJr : 0 < (JJ r).toReal := ENNReal.toReal_pos (JJ_pos r) (JJ_lt hr hr1).ne
  have hX2 : 0 ≤ ∫ p, ph r (DD q' p) ∂(om s) := by
    by_contra hh; push Not at hh
    have := mul_neg_of_pos_of_neg hJr hh
    linarith
  have hne : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), r ≤ 0 → DD q' p ≠ 0 := by
    by_cases hr0 : r ≤ 0
    · filter_upwards [i2 hr0] with p hp _ using hp
    · exact Filter.Eventually.of_forall (fun p hh => absurd hh hr0)
  obtain ⟨l1, l2⟩ := (brq hq'm hran' hs0 hs).2 j2 (fun h => i2 (by linarith))
  rw [hsc s hs, ← hEs2] at l2
  rw [hsc s hs] at l1
  have hle : ∫ p, ph r (DD q' p) ∂(om s) ≤ ∫ p, ph s (DD q' p) ∂(om s) := by
    refine integral_mono_ae j1 j2 ?_
    filter_upwards [om_ae.2 hne] with p hp
    exact ph_le' hrs (DD_nonneg q' p) (fun h => lt_of_le_of_ne (DD_nonneg q' p) (hp h).symm)
  have hZi : 0 < (Zt s ^ 2)⁻¹ := by positivity
  refine ⟨q, hq, hmap, hne, j2.sub j1, ?_, ?_⟩
  · rw [integral_sub j2 j1, l2]
    have : Zt s ^ 2 * (ph s (EE s) + (Zt s ^ 2)⁻¹ * ∫ p, ph s (DD q' p) ∂(om s) - ph s (EE s)) = ∫ p, ph s (DD q' p) ∂(om s) := by
      field_simp; ring
    rw [this]; linarith
  · have h1 : ph s (EE s) ≤ ph s (powerMean s ((lam s).map q) / k) := by
      rw [l2]; have := mul_nonneg hZi.le (hX2.trans hle); linarith
    have h2 := (ph_le_iff hEs.le (div_nonneg (pm_nonneg _ _) hk0.le) (fun _ => hEs) l1).1 h1
    rw [le_div_iff₀ hk0] at h2
    linarith

lemma vol_lam {t : ℝ} (ht : t < 1) : (volume : Measure ℝ) ≪ lam t := by
  have hZ := Zt_pos ht
  have h1 : Measurable sg := sg_cont.measurable
  refine withDensity_absolutelyContinuous' (by fun_prop) (Filter.Eventually.of_forall (fun A => ?_))
  have := sgp_pos A t
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity

lemma supp_tr {r s : ℝ} (hr : r < 1) (hs : s < 1) {K : Set ℝ} (hK : IsCompact K) {q : ℝ → ℝ} (hq : Monotone q)
    (h : ((lam r).map q) Kᶜ = 0) : SupportedLaw K ((lam s).map q) ∧ ∀ᵐ x ∂(volume : Measure ℝ), q x ∈ K := by
  haveI := lam_prob hs
  have hm := hK.measurableSet.compl
  rw [Measure.map_apply hq.measurable hm] at h
  have h1 := vol_lam hr h
  refine ⟨⟨Measure.isProbabilityMeasure_map hq.measurable.aemeasurable, ?_⟩, by rw [ae_iff]; exact h1⟩
  rw [Measure.map_apply hq.measurable hm]
  exact (withDensity_absolutelyContinuous _ _) h1

lemma K_sub {K : Set ℝ} (hK : IsCompact K) : ∃ c d : ℝ, c < d ∧ K ⊆ Icc c d := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  rw [Real.closedBall_eq_Icc] at hR
  have := abs_nonneg R
  exact ⟨-(|R|+1), |R|+1, by linarith, hR.trans (Icc_subset_Icc (by linarith [le_abs_self R]) (by linarith [le_abs_self R]))⟩

lemma main2 {r s : ℝ} (hr : -1 < r) (hrs : r < s) (hs : s < 1) {K : Set ℝ} (hK : IsCompact K) {ν : Measure ℝ}
    (hν : SupportedLaw K ν) (h0 : 0 < powerMean r ν) {k : ℝ} (hk : k = powerMean r ν / EE r) :
    ∃ q : ℝ → ℝ, Monotone q ∧ (∀ᵐ x ∂(volume : Measure ℝ), q x ∈ K) ∧ (∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), r ≤ 0 → DD (fun x => q x / k) p ≠ 0) ∧
      Integrable (fun p => ph s (DD (fun x => q x / k) p) - ph r (DD (fun x => q x / k) p)) (om s) ∧
      ∫ p, (ph s (DD (fun x => q x / k) p) - ph r (DD (fun x => q x / k) p)) ∂(om s) ≤ Zt s ^ 2 * (ph s (capacity s K / k) - ph s (EE s)) ∧
      k * EE s ≤ capacity s K := by
  obtain ⟨c, d, hcd, hKcd⟩ := K_sub hK
  haveI := hν.1
  have hr1 := hrs.trans hs
  obtain ⟨q, h1, h2, h3, h4, h5, h6⟩ := main1 hr hrs hs (measure_mono_null (compl_subset_compl.2 hKcd) hν.2) h0 hk
  obtain ⟨g1, g2⟩ := supp_tr hr1 hs hK h1 (by rw [h2]; exact hν.2)
  have g3 := le_cap hs hK g1
  have hEr := (EE_eq hr hr1).1
  have hEs := (EE_eq (hr.trans hrs) hs).1
  have hk0 : 0 < k := by rw [hk]; positivity
  have hpos : 0 < powerMean s ((lam s).map q) := lt_of_lt_of_le (by positivity) h6
  refine ⟨q, h1, g2, h3, h4, h5.trans ?_, h6.trans g3⟩
  have : ph s (powerMean s ((lam s).map q) / k) ≤ ph s (capacity s K / k) := by
    have a1 : 0 < powerMean s ((lam s).map q) / k := by positivity
    have a2 : powerMean s ((lam s).map q) / k ≤ capacity s K / k := div_le_div_of_nonneg_right g3 hk0.le
    exact (ph_le_iff a1.le (a1.le.trans a2) (fun _ => a1) (fun _ => a1.trans_le a2)).2 a2
  gcongr

lemma ratio_le {r s : ℝ} (hr : -1 < r) (hrs : r < s) (hs : s < 1) {K : Set ℝ} (hK : IsCompact K) :
    capacity r K / EE r ≤ capacity s K / EE s := by
  have hr1 := hrs.trans hs
  have hEr := (EE_eq hr hr1).1
  have hEs := (EE_eq (hr.trans hrs) hs).1
  by_contra hh
  push Not at hh
  rw [lt_div_iff₀ hEr] at hh
  have hx : 0 ≤ capacity s K / EE s * EE r := by have := cap_nonneg s K; positivity
  obtain ⟨ν, hν, h1⟩ := cap_ex hx hh
  obtain ⟨q, -, -, -, -, -, h6⟩ := main2 hr hrs hs hK hν (hx.trans_lt h1) rfl
  rw [← lt_div_iff₀ hEr] at h1
  rw [← le_div_iff₀ hEs] at h6
  linarith

lemma sig_surj {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : ∃ B, Real.sigmoid B = z := by
  refine ⟨-Real.log ((1-z)/z), ?_⟩
  unfold Real.sigmoid
  have : 0 < 1 - z := by linarith
  rw [neg_neg, Real.exp_log (by positivity)]
  field_simp; ring

lemma ph_contAt {t u : ℝ} (hu : 0 < u) : ContinuousAt (ph t) u := by
  unfold ph
  split_ifs
  · exact Real.continuousAt_log hu.ne'
  · exact ((Real.continuousAt_rpow_const u t (Or.inl hu.ne')).sub continuousAt_const).div_const t

lemma extract {r s : ℝ} (hr : -1 < r) (hrs : r < s) (hs : s < 1) {K : Set ℝ} (hK : IsCompact K) (hcap : 0 < capacity s K)
    {k0 : ℝ} (hk0 : k0 = capacity s K / EE s) (heq : capacity r K / EE r = k0) : ∃ α, Icc α (α + k0) ⊆ K := by
  have hr1 := hrs.trans hs
  have hs0 := hr.trans hrs
  have hEr := (EE_eq hr hr1).1
  have hEs := (EE_eq hs0 hs).1
  have hk00 : 0 < k0 := by rw [hk0]; positivity
  have hCr : capacity r K = k0 * EE r := by rw [← heq]; field_simp
  have hCr0 : 0 < capacity r K := by rw [hCr]; positivity
  have hex : ∀ n : ℕ, ∃ ν, SupportedLaw K ν ∧ capacity r K * (1 - 1/((n:ℝ)+2)) < powerMean r ν := by
    intro n
    have h1 : 0 < 1/((n:ℝ)+2) := by positivity
    have h2 : 1/((n:ℝ)+2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact cap_ex (mul_nonneg hCr0.le (by linarith)) (by nlinarith)
  choose ν hν1 hν2 using hex
  have hpos : ∀ n, 0 < powerMean r (ν n) := by
    intro n
    have h2 : 1/((n:ℝ)+2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact (mul_nonneg hCr0.le (by linarith)).trans_lt (hν2 n)
  set k : ℕ → ℝ := fun n => powerMean r (ν n) / EE r with hk
  have hkp : ∀ n, 0 < k n := fun n => div_pos (hpos n) hEr
  have hklim : Filter.Tendsto k Filter.atTop (nhds k0) := by
    have l1 : Filter.Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) Filter.atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      refine this.congr (fun n => ?_)
      simp only [Function.comp]; push_cast; congr 1; ring
    have l2 : Filter.Tendsto (fun n : ℕ => k0 * (1 - 1/((n:ℝ)+2))) Filter.atTop (nhds k0) := by
      simpa using (l1.const_sub 1).const_mul k0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le l2 tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · simp only [hk]; rw [le_div_iff₀ hEr]
      have := (hν2 n).le; rw [hCr] at this; linarith
    · simp only [hk]; rw [div_le_iff₀ hEr, ← hCr]; exact le_cap hr1 hK (hν1 n)
  choose q hq1 hq2 hq3 hq4 hq5 hq6 using fun n => main2 hr hrs hs hK (hν1 n) (hpos n) (k := k n) rfl
  set f : ℕ → ℝ × ℝ → ℝ := fun n p => ph s (DD (fun x => q n x / k n) p) - ph r (DD (fun x => q n x / k n) p) with hf
  have hfnn : ∀ n, 0 ≤ᵐ[om s] f n := by
    intro n
    filter_upwards [om_ae.2 (hq3 n)] with p hp
    exact sub_nonneg.2 (ph_le' hrs (DD_nonneg _ p) (fun h => lt_of_le_of_ne (DD_nonneg _ p) (hp h).symm))
  have hlim0 : Filter.Tendsto (fun n => ∫ p, f n p ∂(om s)) Filter.atTop (nhds 0) := by
    have l1 : Filter.Tendsto (fun n => capacity s K / k n) Filter.atTop (nhds (EE s)) := by
      have := (tendsto_const_nhds (x := capacity s K)).div hklim hk00.ne'
      have e : capacity s K / k0 = EE s := by rw [hk0]; field_simp
      rwa [e] at this
    have l2 := (((ph_contAt (t := s) hEs).tendsto.comp l1).sub_const (ph s (EE s))).const_mul (Zt s ^ 2)
    rw [sub_self, mul_zero] at l2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l2 (fun n => integral_nonneg_of_ae (hfnn n)) (fun n => hq5 n)
  have hmeas : TendstoInMeasure (om s) f Filter.atTop (fun _ => (0:ℝ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun n => (hq4 n).aestronglyMeasurable) aestronglyMeasurable_const ?_
    have := ENNReal.tendsto_ofReal hlim0
    rw [ENNReal.ofReal_zero] at this
    refine this.congr (fun n => ?_)
    have e : f n - (fun _ => (0:ℝ)) = f n := by ext p; simp
    rw [e, eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hq4 n)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hfnn n] with p hp
    rw [Real.norm_of_nonneg hp]
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  rw [om_ae] at hae
  have hD : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ p.2 ∧ Filter.Tendsto (fun i => DD (fun x => q (ns i) x / k (ns i)) p) Filter.atTop (nhds 1) := by
    filter_upwards [hae, ae_all_iff.2 hq3, vol_ne] with p hp hp2 hp3
    exact ⟨hp3, psi_lim hrs (fun i => DD_nonneg _ p) (fun i h => lt_of_le_of_ne (DD_nonneg _ p) (hp2 (ns i) h).symm) hp⟩
  rw [Measure.volume_eq_prod] at hD
  have hD2 := Measure.ae_ae_of_ae_prod hD
  have hKall := ae_all_iff.2 hq2
  obtain ⟨A, hA1, hA2⟩ := (hD2.and hKall).exists
  obtain ⟨a, haK, φ, hφ, hlimA⟩ := hK.tendsto_subseq (fun i => hA2 (ns i))
  set g : ℝ → ℝ := fun B => a + k0 * (Real.sigmoid B - Real.sigmoid A) with hg
  have hgae : ∀ᵐ B ∂(volume : Measure ℝ), g B ∈ K := by
    filter_upwards [hA1, hKall] with B hB hBK
    refine hK.isClosed.mem_of_tendsto (f := fun i => q (ns (φ i)) B) (b := Filter.atTop) ?_ (Filter.Eventually.of_forall (fun i => hBK _))
    have key : ∀ n, q n B = q n A + k n * DD (fun x => q n x / k n) (A,B) * (Real.sigmoid B - Real.sigmoid A) := by
      intro n
      have hd := dl_pos hB.1
      have hkn := hkp n
      unfold DD
      simp only
      rw [← sub_div, abs_div, abs_of_pos hkn]
      rcases le_total A B with h | h
      · have h1 := hq1 n h
        have h2 := Real.sigmoid_strictMono.monotone h
        have e1 : dl A B = Real.sigmoid B - Real.sigmoid A := abs_of_nonneg (by linarith)
        rw [abs_of_nonneg (by linarith), ← e1]; field_simp; ring
      · have h1 := hq1 n h
        have h2 := Real.sigmoid_strictMono.monotone h
        have e1 : Real.sigmoid B - Real.sigmoid A = - dl A B := by
          unfold dl; rw [abs_of_nonpos (by linarith)]; ring
        rw [abs_of_nonpos (by linarith), e1]; field_simp; ring
    have l1 := hφ.tendsto_atTop
    have l2 := hklim.comp (hns.tendsto_atTop.comp l1)
    have l3 := hB.2.comp l1
    have l4 := hlimA.add ((l2.mul l3).mul_const (Real.sigmoid B - Real.sigmoid A))
    rw [mul_one] at l4
    refine l4.congr (fun i => ?_)
    simp only [Function.comp]
    exact (key (ns (φ i))).symm
  have hgc : Continuous g := by
    have : Continuous Real.sigmoid := by
      unfold Real.sigmoid
      exact Continuous.inv₀ (by fun_prop) (fun x => by positivity)
    fun_prop
  have hgall : ∀ B, g B ∈ K := by
    have ho : IsOpen (g ⁻¹' Kᶜ) := hK.isClosed.isOpen_compl.preimage hgc
    have h1 : (volume : Measure ℝ) (g ⁻¹' Kᶜ) = 0 := by rw [ae_iff] at hgae; exact hgae
    have h2 := (ho.measure_eq_zero_iff (μ := volume)).1 h1
    intro B
    by_contra hB
    have : B ∈ g ⁻¹' Kᶜ := hB
    rw [h2] at this; exact this
  refine ⟨a - k0 * Real.sigmoid A, ?_⟩
  rw [← closure_Ioo (by linarith : a - k0 * Real.sigmoid A ≠ a - k0 * Real.sigmoid A + k0)]
  refine closure_minimal (fun y hy => ?_) hK.isClosed
  obtain ⟨B, hB⟩ := sig_surj (z := (y - (a - k0 * Real.sigmoid A))/k0) (div_pos (by linarith [hy.1]) hk00) ((div_lt_one hk00).2 (by linarith [hy.2]))
  have := hgall B
  simp only [hg, hB] at this
  convert this using 1
  field_simp; ring

lemma intpos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hμ : μ ≠ 0) {f : Ω → ℝ} (hf : ∀ᵐ x ∂μ, 0 < f x) (hi : Integrable f μ) : 0 < ∫ x, f x ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg_of_ae (hf.mono (fun x hx => hx.le))) (fun he => ?_)
  have h4 := (integral_eq_zero_iff_of_nonneg_ae (hf.mono (fun p hp => hp.le)) hi).1 he.symm
  have h5 : ∀ᵐ p ∂μ, False := by
    filter_upwards [hf, h4] with p hp hp2
    exact hp.ne' hp2
  exact hμ (by simpa using h5)

lemma ph_bd {t η u R : ℝ} (h0 : 0 < η) (h1 : η ≤ u) (h2 : u ≤ R) : |ph t u| ≤ |ph t η| + |ph t R| := by
  have hu : 0 < u := by linarith
  have a1 := (ph_le_iff (t := t) h0.le hu.le (fun _ => h0) (fun _ => hu)).2 h1
  have a2 := (ph_le_iff (t := t) hu.le (hu.le.trans h2) (fun _ => hu) (fun _ => by linarith)).2 h2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (ph t η), abs_nonneg (ph t R)]
  · linarith [le_abs_self (ph t R), abs_nonneg (ph t η)]

lemma pert {t : ℝ} (ht : t < 1) {K : Set ℝ} (hK : IsCompact K) {μ σ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (hμ : μ Kᶜ = 0) (hσ : σ Kᶜ = 0) (hpos : 0 < powerMean t μ) (hmax : powerMean t μ = capacity t K)
    (iσ : Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (σ.prod σ)) (nσ : t ≤ 0 → ∀ᵐ p ∂(σ.prod σ), p.1 ≠ p.2)
    (iμσ : Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (μ.prod σ)) (nμσ : t ≤ 0 → ∀ᵐ p ∂(μ.prod σ), p.1 ≠ p.2) :
    ∫ p, ph t |p.1 - p.2| ∂(μ.prod σ) ≤ ph t (capacity t K) := by
  obtain ⟨c, d, hcd, hKcd⟩ := K_sub hK
  have hsub : ∀ {ν : Measure ℝ}, ν Kᶜ = 0 → ν (Icc c d)ᶜ = 0 := fun h => measure_mono_null (compl_subset_compl.2 hKcd) h
  obtain ⟨iμ, nμ⟩ := (br ht (sup_bd (hsub hμ))).1 hpos
  have eμ := ((br ht (sup_bd (hsub hμ))).2 iμ nμ).2
  rw [hmax] at eμ
  have eswap : ∫ p, ph t |p.1 - p.2| ∂(σ.prod μ) = ∫ p, ph t |p.1 - p.2| ∂(μ.prod σ) := by
    rw [← integral_prod_swap]
    congr 1; ext p; simp only [Prod.fst_swap, Prod.snd_swap]; rw [abs_sub_comm]
  have iσμ : Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (σ.prod μ) := by
    refine iμσ.swap.congr (Filter.Eventually.of_forall (fun p => ?_))
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap]; rw [abs_sub_comm]
  have nσμ : t ≤ 0 → ∀ᵐ p ∂(σ.prod μ), p.1 ≠ p.2 := by
    intro h
    have := (Measure.measurePreserving_swap (μ := σ) (ν := μ)).quasiMeasurePreserving.ae (nμσ h)
    filter_upwards [this] with p hp he
    exact hp (by simpa using he.symm)
  set U := ph t (capacity t K) with hU
  set V := ∫ p, ph t |p.1 - p.2| ∂(μ.prod σ) with hV
  set W := ∫ p, ph t |p.1 - p.2| ∂(σ.prod σ) with hW
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 → (1-ε)*(1-ε)*U + (1-ε)*ε*V + ((1-ε)*ε*V + ε*ε*W) ≤ U := by
    intro ε h0 h1
    have h1' : 0 < 1 - ε := by linarith
    set a := ENNReal.ofReal (1-ε) with ha
    set b := ENNReal.ofReal ε with hb
    have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
    have hbt : b ≠ ⊤ := ENNReal.ofReal_ne_top
    have har : a.toReal = 1 - ε := ENNReal.toReal_ofReal h1'.le
    have hbr : b.toReal = ε := ENNReal.toReal_ofReal h0.le
    set m : Measure ℝ := a • μ + b • σ with hm
    haveI : IsProbabilityMeasure m := by
      refine ⟨?_⟩
      simp only [hm, Measure.coe_add, Pi.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [ha, hb, ← ENNReal.ofReal_add h1'.le h0.le]; simp
    have hmK : m Kᶜ = 0 := by simp [hm, hμ, hσ]
    have hexp : m.prod m = ((a*a) • μ.prod μ + (a*b) • σ.prod μ) + ((a*b) • μ.prod σ + (b*b) • σ.prod σ) := by
      simp only [hm, Measure.prod_add, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_right, smul_add, smul_smul, mul_comm b a]
    have j1 := iμ.smul_measure (c := a*a) (ENNReal.mul_ne_top hat hat)
    have j2 := iσμ.smul_measure (c := a*b) (ENNReal.mul_ne_top hat hbt)
    have j3 := iμσ.smul_measure (c := a*b) (ENNReal.mul_ne_top hat hbt)
    have j4 := iσ.smul_measure (c := b*b) (ENNReal.mul_ne_top hbt hbt)
    have im : Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (m.prod m) := by
      rw [hexp]; exact (j1.add_measure j2).add_measure (j3.add_measure j4)
    have nm : t ≤ 0 → ∀ᵐ p ∂(m.prod m), p.1 ≠ p.2 := by
      intro h
      rw [hexp, ae_add_measure_iff, ae_add_measure_iff, ae_add_measure_iff]
      exact ⟨⟨Measure.ae_smul_measure (nμ h) _, Measure.ae_smul_measure (nσμ h) _⟩, ⟨Measure.ae_smul_measure (nμσ h) _, Measure.ae_smul_measure (nσ h) _⟩⟩
    obtain ⟨k1, k2⟩ := (br ht (sup_bd (hsub hmK))).2 im nm
    have k3 := le_cap ht hK ⟨this, hmK⟩
    have hC : 0 < capacity t K := by rw [← hmax]; exact hpos
    have k4 := (ph_le_iff (t := t) (pm_nonneg t m) hC.le k1 (fun _ => hC)).2 k3
    rw [k2, hexp, integral_add_measure (j1.add_measure j2) (j3.add_measure j4), integral_add_measure j1 j2, integral_add_measure j3 j4,
      integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure, eswap, ← eμ] at k4
    simpa only [ENNReal.toReal_mul, har, hbr, smul_eq_mul] using k4
  by_contra hh
  push Not at hh
  set M := |2*V - U - W| + 1 with hM
  have hM0 : 0 < M := by positivity
  set ε := min (1/2) ((V-U)/M) with hε
  have hd : 0 < V - U := by linarith
  have e0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have e1 : ε ≤ 1/2 := min_le_left _ _
  have e2 : ε * M ≤ V - U := by
    have := min_le_right (1/2) ((V-U)/M)
    rwa [← hε, le_div_iff₀ hM0] at this
  have h1 := key ε e0 (by linarith)
  have h2 : ε * (2*V - U - W) ≤ ε * M := by
    refine mul_le_mul_of_nonneg_left ?_ e0.le
    linarith [le_abs_self (2*V - U - W)]
  have h3 : ε * (2 * (V - U) - ε * (2*V - U - W)) ≤ 0 := by linarith
  have h4 : 0 < 2 * (V - U) - ε * (2*V - U - W) := by linarith
  have := mul_pos e0 h4
  linarith

lemma good_z {t : ℝ} (ht : t < 1) {K : Set ℝ} (hK : IsCompact K) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {J : Set ℝ} (hJm : MeasurableSet J) (hμJ : μ Jᶜ = 0)
    (hμ : μ Kᶜ = 0) (hpos : 0 < powerMean t μ) (hmax : powerMean t μ = capacity t K) {O : Set ℝ} (hO : IsOpen O) (hO0 : μ O ≠ 0) :
    ∃ z ∈ O, z ∈ J ∧ Integrable (fun x => ph t |x - z|) μ ∧ (t ≤ 0 → ∀ᵐ x ∂μ, x ≠ z) ∧ ph t (capacity t K) ≤ ∫ x, ph t |x - z| ∂μ := by
  obtain ⟨c, d, hcd, hKcd⟩ := K_sub hK
  have hsub : ∀ {ν : Measure ℝ}, ν Kᶜ = 0 → ν (Icc c d)ᶜ = 0 := fun h => measure_mono_null (compl_subset_compl.2 hKcd) h
  obtain ⟨iμ, nμ⟩ := (br ht (sup_bd (hsub hμ))).1 hpos
  have eμ := ((br ht (sup_bd (hsub hμ))).2 iμ nμ).2
  rw [hmax] at eμ
  set U := ph t (capacity t K) with hU
  by_contra hcon
  push Not at hcon
  have a1 := iμ.prod_left_ae
  have a2 : ∀ᵐ z ∂μ, t ≤ 0 → ∀ᵐ x ∂μ, x ≠ z := by
    by_cases h : t ≤ 0
    · filter_upwards [Measure.ae_ae_of_ae_prod (nμ h)] with z hz _
      filter_upwards [hz] with x hx using hx.symm
    · exact Filter.Eventually.of_forall (fun p hh => absurd hh h)
  have a3 : ∀ᵐ z ∂μ, z ∈ J := by rw [ae_iff]; exact hμJ
  set P : ℝ → ℝ := fun z => ∫ x, ph t |x - z| ∂μ with hP
  have hPlt : ∀ᵐ z ∂μ, z ∈ O → P z < U := by
    filter_upwards [a1, a2, a3] with z h1 h2 h3 h4
    exact hcon z h4 h3 h1 h2
  have hPi : Integrable P μ := iμ.integral_prod_right
  have hPU : ∫ z, P z ∂μ = U := by rw [eμ, integral_prod_symm _ iμ]
  have hOm := hO.measurableSet
  have hS := hOm.compl
  have b1 : ∫ z in Oᶜ, P z ∂μ ≤ U * μ.real Oᶜ := by
    by_cases h0 : μ Oᶜ = 0
    · rw [setIntegral_measure_zero _ h0, measureReal_def, h0]; simp
    · haveI := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) h0
      set σ := ProbabilityTheory.cond μ Oᶜ with hσ
      have hσe : σ = (μ Oᶜ)⁻¹ • μ.restrict Oᶜ := rfl
      have hct : (μ Oᶜ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h0
      have hac : σ ≪ μ := by
        rw [hσe]; exact (Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous
      have p1 : μ.prod σ = (μ Oᶜ)⁻¹ • (μ.prod μ).restrict (univ ×ˢ Oᶜ) := by
        rw [hσe, Measure.prod_smul_right, ← Measure.prod_restrict, Measure.restrict_univ]
      have p2 : σ.prod σ = (μ Oᶜ)⁻¹ • (μ Oᶜ)⁻¹ • (μ.prod μ).restrict (Oᶜ ×ˢ Oᶜ) := by
        rw [hσe, Measure.prod_smul_right, Measure.prod_smul_left, ← Measure.prod_restrict]
      have q1 : Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (μ.prod σ) := by
        rw [p1]; exact (iμ.restrict).smul_measure hct
      have q2 : Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (σ.prod σ) := by
        rw [p2]; exact ((iμ.restrict).smul_measure hct).smul_measure hct
      have := pert ht hK hμ (hac hμ) hpos hmax q2 (fun h => (hac.prod hac).ae_le (nμ h)) q1 (fun h => (Measure.AbsolutelyContinuous.rfl.prod hac).ae_le (nμ h))
      rw [integral_prod_symm _ q1] at this
      change ∫ z, P z ∂σ ≤ U at this
      rw [hσe, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def] at this
      have hr : 0 < μ.real Oᶜ := ENNReal.toReal_pos h0 (measure_ne_top _ _)
      rw [inv_mul_le_iff₀ hr] at this
      linarith
  have b2 : 0 < ∫ z in O, (U - P z) ∂μ := by
    refine intpos ?_ ?_ ((integrable_const _).sub hPi.integrableOn)
    · rw [ne_eq, Measure.restrict_eq_zero]; exact hO0
    · rw [ae_restrict_iff' hOm]
      filter_upwards [hPlt] with z hz h using sub_pos.2 (hz h)
  rw [integral_sub (integrable_const _) hPi.integrableOn] at b2
  have b3 := integral_add_compl hOm hPi
  have b4 : μ.real Oᶜ = 1 - μ.real O := by rw [measureReal_compl hOm]; simp
  have b5 : ∫ z in O, U ∂μ = μ.real O * U := by simp
  rw [b5] at b2
  rw [hPU] at b3
  rw [b4] at b1
  linarith

lemma pot {t : ℝ} (h0 : -1 < t) (ht : t < 1) {K : Set ℝ} (hK : IsCompact K) {α β : ℝ} (hab : α < β) (hJ : Icc α β ⊆ K)
    (hmax : capacity t K = (β-α) * EE t) {y : ℝ} (hy : y ∉ Icc α β) :
    ph t (capacity t K) < ∫ x, ph t |x - y| ∂((lam t).map (fun x => (β-α) * Real.sigmoid x + α)) := by
  haveI := lam_prob ht
  obtain ⟨⟨hprob, hsup⟩, hpm⟩ := eqm_law ht hab
  have hsm := sigm_meas
  have hgm : Measurable (fun x => (β-α) * Real.sigmoid x + α) := by fun_prop
  set μ := (lam t).map (fun x => (β-α) * Real.sigmoid x + α) with hμ
  have hba : 0 < β - α := sub_pos.2 hab
  have hE := (EE_eq h0 ht).1
  have hpos : 0 < powerMean t μ := by rw [hpm]; positivity
  have hsc : Continuous (fun x => (β-α) * Real.sigmoid x + α) := by
    have : Continuous Real.sigmoid := by
      unfold Real.sigmoid
      exact Continuous.inv₀ (by fun_prop) (fun x => by positivity)
    fun_prop
  have hOpos : ∀ O : Set ℝ, IsOpen O → (∃ w ∈ O, α < w ∧ w < β) → μ O ≠ 0 := by
    intro O hO ⟨w, hw, h1, h2⟩ h
    rw [hμ, Measure.map_apply hgm hO.measurableSet] at h
    have h3 := vol_lam ht h
    have h4 := ((hO.preimage hsc).measure_eq_zero_iff (μ := volume)).1 h3
    obtain ⟨B, hB⟩ := sig_surj (z := (w-α)/(β-α)) (div_pos (by linarith) hba) ((div_lt_one hba).2 (by linarith))
    have : B ∈ (fun x => (β-α) * Real.sigmoid x + α) ⁻¹' O := by
      simp only [mem_preimage, hB]
      convert hw using 1; field_simp; ring
    rw [h4] at this; exact this
  have hμK : μ Kᶜ = 0 := measure_mono_null (compl_subset_compl.2 hJ) hsup
  have hz : ∃ z, (∀ x ∈ Icc α β, |x - z| < |x - y|) ∧ Integrable (fun x => ph t |x - z|) μ ∧ (t ≤ 0 → ∀ᵐ x ∂μ, x ≠ z) ∧ ph t (capacity t K) ≤ ∫ x, ph t |x - z| ∂μ := by
    by_cases hyb : β < y
    · have w1 : β - (y-β) < max ((α+β)/2) (β-(y-β)/2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      obtain ⟨z, z1, z2, z3⟩ := good_z ht hK measurableSet_Icc hsup hμK hpos (hpm.trans hmax.symm) (O := Ioi (β - (y-β))) isOpen_Ioi
        (hOpos _ isOpen_Ioi ⟨max ((α+β)/2) (β-(y-β)/2), w1, lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩)
      refine ⟨z, fun x hx => ?_, z3⟩
      have z1 : β - (y-β) < z := z1
      rw [abs_of_nonpos (by linarith [hx.2] : x - y ≤ 0), abs_lt]
      constructor <;> linarith [hx.1, hx.2, z2.1, z2.2]
    · have hya : y < α := by
        by_contra h; exact hy ⟨not_lt.1 h, not_lt.1 hyb⟩
      have w1 : min ((α+β)/2) (α+(α-y)/2) < α + (α-y) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨z, z1, z2, z3⟩ := good_z ht hK measurableSet_Icc hsup hμK hpos (hpm.trans hmax.symm) (O := Iio (α + (α-y))) isOpen_Iio
        (hOpos _ isOpen_Iio ⟨min ((α+β)/2) (α+(α-y)/2), w1, lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩)
      refine ⟨z, fun x hx => ?_, z3⟩
      have z1 : z < α + (α-y) := z1
      rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - y), abs_lt]
      constructor <;> linarith [hx.1, hx.2, z2.1, z2.2]
  obtain ⟨z, z1, z2, z3, z4⟩ := hz
  have hJae : ∀ᵐ x ∂μ, x ∈ Icc α β := by rw [ae_iff]; exact hsup
  have hyi : Integrable (fun x => ph t |x - y|) μ := by
    have hη : ∃ η R, 0 < η ∧ ∀ x ∈ Icc α β, η ≤ |x - y| ∧ |x - y| ≤ R := by
      by_cases hyb : β < y
      · refine ⟨y - β, y - α, by linarith, fun x hx => ?_⟩
        rw [abs_of_nonpos (by linarith [hx.2])]
        constructor <;> linarith [hx.1, hx.2]
      · have hya : y < α := by
          by_contra h; exact hy ⟨not_lt.1 h, not_lt.1 hyb⟩
        refine ⟨α - y, β - y, by linarith, fun x hx => ?_⟩
        rw [abs_of_nonneg (by linarith [hx.1])]
        constructor <;> linarith [hx.1, hx.2]
    obtain ⟨η, R, h1, h2⟩ := hη
    refine (integrable_const (|ph t η| + |ph t R|)).mono' ((ph_meas t).comp (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [hJae] with x hx
    rw [Real.norm_eq_abs]
    exact ph_bd h1 (h2 x hx).1 (h2 x hx).2
  refine lt_of_le_of_lt z4 ?_
  rw [← sub_pos, ← integral_sub hyi z2]
  refine intpos (IsProbabilityMeasure.ne_zero μ) ?_ (hyi.sub z2)
  have hz3 : ∀ᵐ x ∂μ, t ≤ 0 → x ≠ z := by
    by_cases h : t ≤ 0
    · filter_upwards [z3 h] with x hx _ using hx
    · exact Filter.Eventually.of_forall (fun p hh => absurd hh h)
  filter_upwards [hJae, hz3] with x hx hx2
  exact sub_pos.2 (ph_strict (abs_nonneg _) (fun h => abs_pos.2 (sub_ne_zero.2 (hx2 h))) (z1 x hx))

lemma noextra {t : ℝ} (h0 : -1 < t) (ht : t < 1) {K : Set ℝ} (hK : IsCompact K) {α β : ℝ} (hab : α < β) (hJ : Icc α β ⊆ K)
    (hmax : capacity t K = (β-α) * EE t) {L : Set ℝ} (hL : IsCompact L) (hLK : L ⊆ K) (hLJ : Disjoint L (Icc α β))
    {σ : Measure ℝ} [IsProbabilityMeasure σ] (hσ : σ Lᶜ = 0)
    (iσ : Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (σ.prod σ)) (nσ : t ≤ 0 → ∀ᵐ p ∂(σ.prod σ), p.1 ≠ p.2) : False := by
  haveI := lam_prob ht
  obtain ⟨⟨hprob, hsup⟩, hpm⟩ := eqm_law ht hab
  have hpot := fun y (hy : y ∉ Icc α β) => pot h0 ht hK hab hJ hmax hy
  set μ := (lam t).map (fun x => (β-α) * Real.sigmoid x + α) with hμ
  have hE := (EE_eq h0 ht).1
  have hba : 0 < β - α := sub_pos.2 hab
  have hpos : 0 < powerMean t μ := by rw [hpm]; positivity
  have hJae : ∀ᵐ x ∂μ, x ∈ Icc α β := by rw [ae_iff]; exact hsup
  have hLae : ∀ᵐ x ∂σ, x ∈ L := by rw [ae_iff]; exact hσ
  have c1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := σ)).ae hJae
  have c2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := σ)).ae hLae
  have hLne : L.Nonempty := by
    obtain ⟨x, hx⟩ := hLae.exists; exact ⟨x, hx⟩
  have hcomp : IsCompact (Icc α β ×ˢ L) := isCompact_Icc.prod hL
  have hne : (Icc α β ×ˢ L).Nonempty := (nonempty_Icc.2 hab.le).prod hLne
  have hcont : ContinuousOn (fun p : ℝ × ℝ => |p.1 - p.2|) (Icc α β ×ˢ L) := by fun_prop
  obtain ⟨p0, hp0, hmin⟩ := hcomp.exists_isMinOn hne hcont
  obtain ⟨p1, hp1, hmaxx⟩ := hcomp.exists_isMaxOn hne hcont
  have hneq : ∀ p ∈ Icc α β ×ˢ L, p.1 ≠ p.2 := fun p hp he => (disjoint_left.1 hLJ hp.2) (he ▸ hp.1)
  have hη : 0 < |p0.1 - p0.2| := abs_pos.2 (sub_ne_zero.2 (hneq p0 hp0))
  have iμσ : Integrable (fun p : ℝ × ℝ => ph t |p.1 - p.2|) (μ.prod σ) := by
    refine (integrable_const (|ph t (|p0.1 - p0.2|)| + |ph t (|p1.1 - p1.2|)|)).mono' ((ph_meas t).comp (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [c1, c2] with p h1 h2
    rw [Real.norm_eq_abs]
    exact ph_bd hη (hmin (show p ∈ Icc α β ×ˢ L from ⟨h1, h2⟩)) (hmaxx (show p ∈ Icc α β ×ˢ L from ⟨h1, h2⟩))
  have nμσ : t ≤ 0 → ∀ᵐ p ∂(μ.prod σ), p.1 ≠ p.2 := fun _ => by
    filter_upwards [c1, c2] with p h1 h2 using hneq p ⟨h1, h2⟩
  have hfin := pert ht hK (measure_mono_null (compl_subset_compl.2 hJ) hsup) (measure_mono_null (compl_subset_compl.2 hLK) hσ) hpos (hpm.trans hmax.symm) iσ nσ iμσ nμσ
  rw [integral_prod_symm _ iμσ] at hfin
  have hPi := iμσ.integral_prod_right
  have : 0 < ∫ y, ((∫ x, ph t |x - y| ∂μ) - ph t (capacity t K)) ∂σ := by
    refine intpos (IsProbabilityMeasure.ne_zero σ) ?_ (hPi.sub (integrable_const _))
    filter_upwards [hLae] with y hy
    exact sub_pos.2 (hpot y (disjoint_left.1 hLJ hy))
  rw [integral_sub hPi (integrable_const _)] at this
  simp only [integral_const, probReal_univ, one_smul] at this
  linarith

lemma cap_mono {t : ℝ} (ht : t < 1) {J K : Set ℝ} (hK : IsCompact K) (h : J ⊆ K) : capacity t J ≤ capacity t K := by
  by_contra hh
  push Not at hh
  obtain ⟨ν, hν, h1⟩ := cap_ex (cap_nonneg t K) hh
  have := le_cap ht hK ⟨hν.1, measure_mono_null (compl_subset_compl.2 h) hν.2⟩
  linarith

lemma inner_zero {t : ℝ} (ht : t < 1) {K S : Set ℝ} (hK : IsCompact K) (hS : S ⊆ K) :
    innerCapacity t S = 0 ↔ ∀ L, IsCompact L → L ⊆ S → capacity t L = 0 := by
  unfold innerCapacity
  constructor
  · intro h L hL hLS
    refine le_antisymm ?_ (cap_nonneg _ _)
    rw [← h]
    refine le_csSup ⟨capacity t K, ?_⟩ ⟨L, hL, hLS, rfl⟩
    rintro v ⟨J, hJ, hJS, rfl⟩
    exact cap_mono ht hK (hJS.trans hS)
  · intro h
    apply le_antisymm
    · refine Real.sSup_le ?_ le_rfl
      rintro v ⟨J, hJ, hJS, rfl⟩
      exact (h J hJ hJS).le
    · refine Real.sSup_nonneg ?_
      rintro v ⟨J, hJ, hJS, rfl⟩
      exact cap_nonneg _ _

lemma cap_drop {t s : ℝ} (ht : t < 1) (hts : t ≤ s) (hs : s < 1) (hs0 : s ≤ 0) {K : Set ℝ} (hK : IsCompact K) {α β : ℝ}
    (hJ : Icc α β ⊆ K) (hin : innerCapacity s (K \ Icc α β) = 0) : capacity t K = capacity t (Icc α β) := by
  refine le_antisymm ?_ (cap_mono ht hK hJ)
  by_contra hh
  push Not at hh
  obtain ⟨ν, hν, h1⟩ := cap_ex (cap_nonneg t _) hh
  haveI := hν.1
  have hpos : 0 < powerMean t ν := (cap_nonneg t _).trans_lt h1
  rw [inner_zero hs hK diff_subset] at hin
  obtain ⟨c, d, hcd, hKcd⟩ := K_sub hK
  have hνcd : ν (Icc c d)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 hKcd) hν.2
  obtain ⟨iν, nν⟩ := (br ht (sup_bd hνcd)).1 hpos
  have nν := nν (hts.trans hs0)
  have hz : ν (K \ Icc α β) = 0 := by
    by_contra hne
    obtain ⟨L, hLs, hL, hL0⟩ := (hK.measurableSet.diff measurableSet_Icc).exists_lt_isCompact (pos_iff_ne_zero.2 hne)
    have hL0 := hL0.ne'
    haveI := ProbabilityTheory.cond_isProbabilityMeasure (μ := ν) hL0
    set σ := ProbabilityTheory.cond ν L with hσ
    have hσe : σ = (ν L)⁻¹ • ν.restrict L := rfl
    have hct : (ν L)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hL0
    have hac : σ ≪ ν := by
      rw [hσe]; exact (Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous
    have hσL : σ Lᶜ = 0 := by
      rw [hσe, Measure.smul_apply, Measure.restrict_apply hL.measurableSet.compl]; simp
    have p2 : σ.prod σ = (ν L)⁻¹ • (ν L)⁻¹ • (ν.prod ν).restrict (L ×ˢ L) := by
      rw [hσe, Measure.prod_smul_right, Measure.prod_smul_left, ← Measure.prod_restrict]
    have i1 : Integrable (fun p : ℝ × ℝ => ph s |p.1 - p.2|) (ν.prod ν) := by
      refine (iν.abs.add (integrable_const |(d - c) - 1|)).add (integrable_const (d-c)) |>.mono' ((ph_meas s).comp (by fun_prop)).aestronglyMeasurable ?_
      filter_upwards [nν, sup_bd hνcd] with p hp hp2
      have hd : 0 < |p.1 - p.2| := abs_pos.2 (sub_ne_zero.2 hp)
      have e1 : ph t |p.1 - p.2| ≤ ph s |p.1 - p.2| := by
        rcases hts.eq_or_lt with h | h
        · rw [h]
        · exact ph_le h hd
      have e2 := ph_le_sub hs hd.le (fun _ => hd)
      rw [Real.norm_eq_abs, abs_le]
      simp only [Pi.add_apply]
      have e3 := neg_abs_le (ph t |p.1 - p.2|)
      have e4 := abs_nonneg ((d-c)-1)
      have e5 := abs_nonneg (ph t |p.1 - p.2|)
      constructor <;> linarith
    have q2 : Integrable (fun p : ℝ × ℝ => ph s |p.1 - p.2|) (σ.prod σ) := by
      rw [p2]; exact ((i1.restrict).smul_measure hct).smul_measure hct
    have h3 := ((br hs (sup_bd (hac hνcd))).2 q2 (fun _ => (hac.prod hac).ae_le nν)).1 hs0
    have h4 := le_cap hs hL ⟨this, hσL⟩
    rw [hin L hL hLs] at h4
    linarith
  have h5 : SupportedLaw (Icc α β) ν := by
    refine ⟨hν.1, ?_⟩
    refine measure_mono_null (t := Kᶜ ∪ (K \ Icc α β)) ?_ (measure_union_null hν.2 hz)
    intro x hx
    by_cases hxK : x ∈ K
    · exact Or.inr ⟨hxK, hx⟩
    · exact Or.inl hxK
  have := le_cap ht isCompact_Icc h5
  linarith

lemma sharp_ratio_aux (K : Set ℝ) (hK : IsCompact K) (r s : ℝ)
    (hr : -1 < r) (hrs : r < s) (hs : s < 1) (hcap : 0 < capacity s K) :
    capacity r K / capacity s K ≤ unitRatio r s ∧
    (capacity r K / capacity s K = unitRatio r s ↔
      if 0 < s then ∃ a b : ℝ, a < b ∧ K = Set.Icc a b
      else ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ K ∧
        innerCapacity s (K \ Set.Icc a b) = 0) := by
  have hr1 := hrs.trans hs
  have hs0 := hr.trans hrs
  have hEr := (EE_eq hr hr1).1
  have hEs := (EE_eq hs0 hs).1
  have hur : unitRatio r s = EE r / EE s := by
    unfold unitRatio
    rw [cap_Icc hr hr1 zero_lt_one, cap_Icc hs0 hs zero_lt_one]; simp
  have hle := ratio_le hr hrs hs hK
  rw [hur]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hEr hEs] at hle
    rw [div_le_div_iff₀ hcap hEs]; linarith
  · intro heq
    rw [div_eq_div_iff hcap.ne' hEs.ne'] at heq
    have heq2 : capacity r K / EE r = capacity s K / EE s := by
      rw [div_eq_div_iff hEr.ne' hEs.ne']; linarith
    obtain ⟨α, hα⟩ := extract hr hrs hs hK hcap rfl heq2
    set k0 := capacity s K / EE s with hk0
    have hk00 : 0 < k0 := by positivity
    have hmax : capacity s K = (α + k0 - α) * EE s := by
      rw [add_sub_cancel_left, hk0]; field_simp
    have hab : α < α + k0 := by linarith
    split_ifs with hsp
    · refine ⟨α, α + k0, hab, Set.Subset.antisymm (fun x hx => ?_) hα⟩
      by_contra hxJ
      refine noextra hs0 hs hK hab hα hmax (L := {x}) isCompact_singleton (singleton_subset_iff.2 hx)
        (disjoint_singleton_left.2 hxJ) (σ := Measure.dirac x) (by simp) ?_ (fun h => absurd hsp (not_lt.2 h))
      rw [Measure.dirac_prod_dirac]
      exact integrable_dirac (by simp)
    · refine ⟨α, α + k0, hab, hα, ?_⟩
      rw [inner_zero hs hK diff_subset]
      intro L hL hLs
      by_contra hne
      have hLpos := lt_of_le_of_ne (cap_nonneg s L) (Ne.symm hne)
      obtain ⟨σ, hσ, h1⟩ := cap_ex le_rfl hLpos
      haveI := hσ.1
      obtain ⟨c, d, hcd, hLcd⟩ := K_sub hL
      obtain ⟨iσ, nσ⟩ := (br hs (sup_bd (measure_mono_null (compl_subset_compl.2 hLcd) hσ.2))).1 h1
      exact noextra hs0 hs hK hab hα hmax hL (hLs.trans diff_subset) (disjoint_left.2 (fun x hx => (hLs hx).2)) hσ.2 iσ nσ
  · intro h
    have key : ∀ a b : ℝ, a < b → capacity r K = capacity r (Icc a b) → capacity s K = capacity s (Icc a b) → capacity r K / capacity s K = EE r / EE s := by
      intro a b hab h1 h2
      have := sub_pos.2 hab
      rw [h1, h2, cap_Icc hr hr1 hab, cap_Icc hs0 hs hab]; field_simp
    split_ifs at h with hsp
    · obtain ⟨a, b, hab, rfl⟩ := h
      exact key a b hab rfl rfl
    · obtain ⟨a, b, hab, hJ, hin⟩ := h
      push Not at hsp
      exact key a b hab (cap_drop hr1 hrs.le hs hsp hK hJ hin) (cap_drop hs le_rfl hs hsp hK hJ hin)

end Prove2MeIntervalRieszCapacityRatios.Proof_sharp_ratio

open Prove2MeIntervalRieszCapacityRatios.Proof_sharp_ratio

theorem Prove2MeIntervalRieszCapacityRatios.sharp_ratio (K : Set ℝ) (hK : IsCompact K) (r s : ℝ)
    (hr : -1 < r) (hrs : r < s) (hs : s < 1) (hcap : 0 < capacity s K) :
    capacity r K / capacity s K ≤ unitRatio r s ∧
    (capacity r K / capacity s K = unitRatio r s ↔
      if 0 < s then ∃ a b : ℝ, a < b ∧ K = Set.Icc a b
      else ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ K ∧
        innerCapacity s (K \ Set.Icc a b) = 0) := by
  exact sharp_ratio_aux K hK r s hr hrs hs hcap
