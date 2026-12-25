-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeRadialDirichlet.Proof_positive_kernel.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeRadialDirichlet

open Prove2MeRadialDirichlet

open scoped BigOperators

namespace Prove2MeRadialDirichlet.Proof_positive_kernel

open MeasureTheory Set Filter Topology in
theorem Si_eq (y : ℝ) : Si y = ∫ t in (0:ℝ)..y, Real.sinc t := by
  unfold Si
  apply intervalIntegral.integral_congr_ae
  have : ∀ᵐ t : ℝ, t ≠ 0 := by
    simp [ae_iff, measure_singleton]
  filter_upwards [this] with t ht _
  rw [Real.sinc_of_ne_zero ht]

theorem Si_deriv (y : ℝ) : HasDerivAt Si (Real.sinc y) y := by
  have h : Si = fun y => ∫ t in (0:ℝ)..y, Real.sinc t := funext Si_eq
  rw [h]
  exact intervalIntegral.integral_hasDerivAt_right (Real.continuous_sinc.intervalIntegrable _ _)
    (Real.continuous_sinc.stronglyMeasurableAtFilter _ _) Real.continuous_sinc.continuousAt

theorem cinc_eq (t : ℝ) : (1 - Real.cos t)/t = Real.sin (t/2) * Real.sinc (t/2) := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [Real.sinc_of_ne_zero (by simpa using ht)]
    have : Real.cos t = 1 - 2*Real.sin (t/2)^2 := by
      have := Real.cos_sq' (t/2)
      have h2 := Real.cos_two_mul (t/2)
      rw [show 2*(t/2) = t by ring] at h2
      linarith
    rw [this]; field_simp; ring

theorem cinc_cont : Continuous (fun t : ℝ => (1 - Real.cos t)/t) := by
  have : (fun t : ℝ => (1 - Real.cos t)/t) = fun t => Real.sin (t/2) * Real.sinc (t/2) := funext cinc_eq
  rw [this]
  have := Real.continuous_sinc
  fun_prop

theorem Cin_deriv (y : ℝ) : HasDerivAt Cin ((1 - Real.cos y)/y) y := by
  unfold Cin
  exact intervalIntegral.integral_hasDerivAt_right (cinc_cont.intervalIntegrable _ _)
    (cinc_cont.stronglyMeasurableAtFilter _ _) cinc_cont.continuousAt

theorem Si_zero : Si 0 = 0 := by simp [Si]
theorem Cin_zero : Cin 0 = 0 := by simp [Cin]
theorem Si_cont : Continuous Si := continuous_iff_continuousAt.2 fun y => (Si_deriv y).continuousAt
theorem Cin_cont : Continuous Cin := continuous_iff_continuousAt.2 fun y => (Cin_deriv y).continuousAt

theorem cinc_abs (t : ℝ) : |(1 - Real.cos t)/t| ≤ 1 := by
  rw [cinc_eq, abs_mul]
  have := Real.abs_sin_le_one (t/2)
  have := Real.abs_sinc_le_one (t/2)
  nlinarith [abs_nonneg (Real.sin (t/2)), abs_nonneg (Real.sinc (t/2))]

theorem Cin_lip (a b : ℝ) : |Cin b - Cin a| ≤ |b - a| := by
  have : Cin b - Cin a = ∫ t in a..b, (1 - Real.cos t)/t := by
    unfold Cin
    rw [intervalIntegral.integral_interval_sub_left (cinc_cont.intervalIntegrable _ _) (cinc_cont.intervalIntegrable _ _)]
  rw [this]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1) (f := fun t => (1 - Real.cos t)/t)
    (fun t _ => by rw [Real.norm_eq_abs]; exact cinc_abs t)
  simpa using this

theorem Si_lip (b : ℝ) : |Si b| ≤ |b| := by
  rw [Si_eq]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b) (C := 1) (f := Real.sinc)
    (fun t _ => by rw [Real.norm_eq_abs]; exact Real.abs_sinc_le_one t)
  simpa using this

theorem arccoth_deriv {k : ℝ} (hk : 1 < k) : HasDerivAt arccoth (-1/(k^2-1)) k := by
  unfold arccoth
  have h1 : k - 1 ≠ 0 := by linarith
  have h2 : k + 1 ≠ 0 := by linarith
  have h3 : k^2 - 1 ≠ 0 := by nlinarith
  have := ((((hasDerivAt_id k).add_const 1).div ((hasDerivAt_id k).sub_const 1) h1).log
    (div_ne_zero h2 h1)).div_const 2
  refine HasDerivAt.congr_deriv this ?_
  simp only [id, Pi.div_apply]
  field_simp
  ring

theorem arccoth_nonneg {k : ℝ} (hk : 1 < k) : 0 ≤ arccoth k := by
  unfold arccoth
  apply div_nonneg _ (by norm_num)
  apply Real.log_nonneg
  rw [le_div_iff₀ (by linarith)]; linarith

theorem arccoth_le {k : ℝ} (hk : 1 < k) : arccoth k ≤ 1/(k-1) := by
  unfold arccoth
  have h1 : 0 < k - 1 := by linarith
  have := Real.log_le_sub_one_of_pos (show 0 < (k+1)/(k-1) by positivity)
  have e : (k+1)/(k-1) - 1 = 2 * (1/(k-1)) := by field_simp; ring
  linarith

theorem arccoth_le_sqrt {k : ℝ} (hk : 1 < k) : arccoth k ≤ 2/Real.sqrt (k-1) := by
  have h1 : 0 < k - 1 := by linarith
  have hs : 0 < Real.sqrt (k-1) := Real.sqrt_pos.2 h1
  have hsq : Real.sqrt (k-1)^2 = k-1 := Real.sq_sqrt h1.le
  set s := Real.sqrt (k-1) with hsdef
  unfold arccoth
  have h2 : (k+1)/(k-1) ≤ (1+2/s)^2 := by
    rw [← hsq]
    have : k + 1 = s^2+2 := by linarith
    rw [this, div_le_iff₀ (by positivity)]
    have : (1+2/s)^2*s^2 = (s+2)^2 := by field_simp
    rw [this]; nlinarith
  have h3 := Real.log_le_log (show 0 < (k+1)/(k-1) by apply div_pos <;> linarith) h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_le_sub_one_of_pos (show 0 < 1+2/s by positivity)
  push_cast at h3
  linarith

open MeasureTheory Set Filter Topology in
theorem maj_int : IntegrableOn (fun k : ℝ => 1/(k*Real.sqrt (k-1))) (Ioi 1) := by
  apply integrableOn_Ioi_deriv_of_nonneg (g := fun k => 2*Real.arctan (Real.sqrt (k-1))) (l := 2*(Real.pi/2))
  · apply Continuous.continuousWithinAt
    have := Real.continuous_arctan
    fun_prop
  · intro k hk
    have h1 : 0 < k - 1 := by have : 1 < k := hk
                              linarith
    have hs : 0 < Real.sqrt (k-1) := Real.sqrt_pos.2 h1
    have := (((hasDerivAt_id k).sub_const 1).sqrt h1.ne').arctan.const_mul 2
    refine HasDerivAt.congr_deriv this ?_
    simp only [id]
    rw [Real.sq_sqrt h1.le]
    have : k ≠ 0 := by linarith
    have := hs.ne'
    rw [show 1 + (k-1) = k by ring]
    field_simp
  · intro k hk
    have : (0:ℝ) < k := lt_trans one_pos hk
    positivity
  · apply Tendsto.const_mul
    apply (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    apply Real.tendsto_sqrt_atTop.comp
    exact tendsto_atTop_add_const_right _ _ tendsto_id

theorem arccoth_meas : Measurable arccoth := by
  unfold arccoth
  fun_prop

open MeasureTheory Set Filter Topology in
theorem acdiv_int : IntegrableOn (fun k : ℝ => arccoth k / k) (Ioi 1) := by
  apply Integrable.mono' (maj_int.const_mul 2)
  · have := arccoth_meas
    exact (by fun_prop : Measurable (fun k : ℝ => arccoth k / k)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk' : (1:ℝ) < k := hk
    have h0 : 0 < k := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (arccoth_nonneg hk') h0.le)]
    have := arccoth_le_sqrt hk'
    have h1 : 0 < Real.sqrt (k-1) := Real.sqrt_pos.2 (by linarith)
    calc arccoth k / k ≤ (2/Real.sqrt (k-1))/k := by gcongr
      _ = _ := by field_simp

open MeasureTheory Set Filter Topology in
theorem ac_int (K : ℝ) (hK : 1 ≤ K) : IntervalIntegrable arccoth volume 1 K := by
  have h : IntervalIntegrable (fun k : ℝ => arccoth k / k) volume 1 K := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hK]
    exact acdiv_int.mono_set Ioc_subset_Ioi_self
  have h2 := h.mul_continuousOn (g := fun k => k) continuousOn_id
  refine h2.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with k hk
  rw [uIoc_of_le hK] at hk
  have : k ≠ 0 := by have := hk.1; linarith
  field_simp

open MeasureTheory Set Filter Topology in
theorem J_int (x : ℝ) : IntegrableOn (fun k : ℝ => (Real.sin (x*k))^2 / k * arccoth k) (Ioi 1) := by
  apply Integrable.mono' acdiv_int
  · have := arccoth_meas
    exact (by fun_prop : Measurable (fun k : ℝ => (Real.sin (x*k))^2 / k * arccoth k)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk' : (1:ℝ) < k := hk
    have h0 : 0 < k := by linarith
    have ha := arccoth_nonneg hk'
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := Real.sin_sq_le_one (x*k)
    calc _ = Real.sin (x*k)^2 * (arccoth k / k) := by ring
      _ ≤ 1 * (arccoth k / k) := by gcongr
      _ = _ := one_mul _

open MeasureTheory Set Filter Topology in
theorem dir_inner (T u : ℝ) : ∫ t in (0:ℝ)..T, Real.sin t * Real.exp (-(t*u)) =
    (1 - Real.exp (-(T*u)) * (Real.cos T + u * Real.sin T))/(1+u^2) := by
  have hu : 1 + u^2 ≠ 0 := by positivity
  have h : ∀ t ∈ uIcc 0 T, HasDerivAt (fun t => - Real.exp (-(t*u)) * (Real.cos t + u * Real.sin t)/(1+u^2))
      (Real.sin t * Real.exp (-(t*u))) t := by
    intro t _
    have h1 := (((hasDerivAt_id t).mul_const u).neg.exp).neg
    have h2 := (Real.hasDerivAt_cos t).add ((Real.hasDerivAt_sin t).const_mul u)
    have := (h1.mul h2).div_const (1+u^2)
    refine HasDerivAt.congr_deriv this ?_
    simp only [id, Pi.neg_apply, Pi.add_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  ring

open MeasureTheory Set Filter Topology in
theorem exp_int {t : ℝ} (ht : 0 < t) : IntegrableOn (fun u : ℝ => Real.exp (-(t*u))) (Ioi 0) := by
  have := integrableOn_exp_mul_Ioi (a := -t) (by linarith) 0
  simpa using this

open MeasureTheory Set Filter Topology in
theorem exp_val {t : ℝ} (ht : 0 < t) : ∫ u in Ioi (0:ℝ), Real.exp (-(t*u)) = 1/t := by
  have := integral_exp_mul_Ioi (a := -t) (by linarith) 0
  simpa using this

open MeasureTheory Set Filter Topology in
theorem dir_prod {T : ℝ} (hT : 0 < T) :
    Integrable (Function.uncurry (fun t u : ℝ => Real.sin t * Real.exp (-(t*u))))
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff (by
    apply Continuous.aestronglyMeasurable
    unfold Function.uncurry
    fun_prop)]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (exp_int ht.1).const_mul (Real.sin t)
  · have : Integrable (fun t => |Real.sinc t|) (volume.restrict (Ioc 0 T)) := by
      have h := (Real.continuous_sinc.abs).intervalIntegrable (μ := volume) 0 T
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at h
    apply this.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [Function.uncurry, norm_mul, Real.norm_eq_abs, Real.abs_exp]
    rw [integral_const_mul, exp_val ht.1, Real.sinc_of_ne_zero ht.1.ne', abs_div, abs_of_pos ht.1]
    ring

open MeasureTheory Set Filter Topology in
theorem Si_formula {T : ℝ} (hT : 0 < T) : Si T = ∫ u in Ioi (0:ℝ),
    (1 - Real.exp (-(T*u)) * (Real.cos T + u * Real.sin T))/(1+u^2) := by
  have h := integral_integral_swap (dir_prod hT)
  have h1 : Si T = ∫ t in Ioc 0 T, ∫ u in Ioi (0:ℝ), Real.sin t * Real.exp (-(t*u)) := by
    unfold Si
    rw [intervalIntegral.integral_of_le hT.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only
    rw [integral_const_mul, exp_val ht.1]
    ring
  rw [h1, h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  simp only
  rw [← dir_inner, intervalIntegral.integral_of_le hT.le]

open MeasureTheory Set Filter Topology in
theorem Si_near {T : ℝ} (hT : 0 < T) : |Si T - Real.pi/2| ≤ 2/T := by
  have i1 : IntegrableOn (fun u : ℝ => (1+u^2)⁻¹) (Ioi 0) := integrable_inv_one_add_sq.integrableOn
  have i2 : IntegrableOn (fun u : ℝ => Real.exp (-(T*u)) * ((Real.cos T + u * Real.sin T)/(1+u^2))) (Ioi 0) := by
    apply Integrable.mono' ((exp_int hT).const_mul 2)
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : (0:ℝ) < u := hu
      rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, mul_comm]
      gcongr
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 1+u^2 by positivity), div_le_iff₀ (by positivity)]
      have a1 := Real.abs_cos_le_one T
      have a2 := Real.abs_sin_le_one T
      calc _ ≤ |Real.cos T| + |u * Real.sin T| := abs_add_le _ _
        _ = |Real.cos T| + u * |Real.sin T| := by rw [abs_mul, abs_of_pos hu']
        _ ≤ 1 + u * 1 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (u-1)]
  have e : Si T - Real.pi/2 = - ∫ u in Ioi (0:ℝ), Real.exp (-(T*u)) * ((Real.cos T + u * Real.sin T)/(1+u^2)) := by
    rw [Si_formula hT]
    have : ∫ u in Ioi (0:ℝ), (1+u^2)⁻¹ = Real.pi/2 := by
      simpa using integral_Ioi_inv_one_add_sq (i := 0)
    rw [← this, ← integral_sub, ← integral_neg]
    · congr 1; ext u; ring
    · refine (i1.sub i2).congr ?_
      filter_upwards with u
      simp only [Pi.sub_apply]
      ring
    · exact i1
  rw [e, abs_neg]
  have := norm_integral_le_of_norm_le ((exp_int hT).const_mul 2) (f := fun u : ℝ => Real.exp (-(T*u)) * ((Real.cos T + u * Real.sin T)/(1+u^2))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : (0:ℝ) < u := hu
      rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, mul_comm]
      gcongr
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 1+u^2 by positivity), div_le_iff₀ (by positivity)]
      have a1 := Real.abs_cos_le_one T
      have a2 := Real.abs_sin_le_one T
      calc _ ≤ |Real.cos T| + |u * Real.sin T| := abs_add_le _ _
        _ = |Real.cos T| + u * |Real.sin T| := by rw [abs_mul, abs_of_pos hu']
        _ ≤ 1 + u * 1 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (u-1)])
  rw [integral_const_mul, exp_val hT, Real.norm_eq_abs] at this
  calc _ ≤ _ := this
    _ = _ := by ring

open MeasureTheory Set Filter Topology in
theorem Si_tendsto : Tendsto Si atTop (𝓝 (Real.pi/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (g := fun T : ℝ => 2/T)
  · filter_upwards with T using norm_nonneg _
  · filter_upwards [eventually_gt_atTop 0] with T hT using Si_near hT
  · exact tendsto_const_nhds.div_atTop tendsto_id

theorem Si_bdd {T : ℝ} (hT : 0 ≤ T) : |Si T| ≤ 4 := by
  by_cases h : T ≤ 1
  · have := Si_lip T
    rw [abs_of_nonneg hT] at this
    linarith
  · push Not at h
    have h1 := Si_near (show 0 < T by linarith)
    have h2 : 2/T ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have := Real.pi_lt_d2
    have := Real.pi_pos
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2]

noncomputable def Ak (y k : ℝ) : ℝ := ((Real.cos y - Real.cos (y*k)) * arccoth k +
  1/2*(Real.cos y * (Cin (y*(k-1)) - Cin (y*(k+1))) + Real.sin y * (Si (y*(k-1)) + Si (y*(k+1)))))/y

theorem cos_lip (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have := Real.lipschitzWith_cos.dist_le_mul a b
  simpa [Real.dist_eq] using this

theorem Ak_deriv {y k : ℝ} (hy : 0 < y) (hk : 1 < k) :
    HasDerivAt (Ak y) (Real.sin (y*k) * arccoth k) k := by
  have h1 : k - 1 ≠ 0 := by linarith
  have h2 : k + 1 ≠ 0 := by linarith
  have h3 : k^2 - 1 ≠ 0 := by nlinarith
  have hy' := hy.ne'
  have d1 : HasDerivAt (fun k => y*(k-1)) y k := by
    simpa using ((hasDerivAt_id k).sub_const 1).const_mul y
  have d2 : HasDerivAt (fun k => y*(k+1)) y k := by
    simpa using ((hasDerivAt_id k).add_const 1).const_mul y
  have d3 : HasDerivAt (fun k => y*k) y k := by
    simpa using (hasDerivAt_id k).const_mul y
  have c1 := (Cin_deriv (y*(k-1))).comp k d1
  have c2 := (Cin_deriv (y*(k+1))).comp k d2
  have s1 := (Si_deriv (y*(k-1))).comp k d1
  have s2 := (Si_deriv (y*(k+1))).comp k d2
  have a1 := (((hasDerivAt_const k (Real.cos y)).sub d3.cos).mul (arccoth_deriv hk))
  have t := (a1.add ((((c1.sub c2).const_mul (Real.cos y)).add ((s1.add s2).const_mul (Real.sin y))).const_mul (1/2))).div_const y
  have e1 : Real.cos y * (1 - Real.cos (y*(k-1))) + Real.sin y * Real.sin (y*(k-1)) = Real.cos y - Real.cos (y*k) := by
    rw [show y*k = y + y*(k-1) by ring, Real.cos_add]; ring
  have e2 : -(Real.cos y * (1 - Real.cos (y*(k+1)))) + Real.sin y * Real.sin (y*(k+1)) = -(Real.cos y - Real.cos (y*k)) := by
    rw [show y*k = y*(k+1) - y by ring, Real.cos_sub]; ring
  refine HasDerivAt.congr_deriv (f := Ak y) t ?_
  symm
  simp only [Pi.sub_apply]
  rw [Real.sinc_of_ne_zero (mul_ne_zero hy' h1), Real.sinc_of_ne_zero (mul_ne_zero hy' h2)]
  rw [eq_div_iff hy']
  have g1 : ∀ z : ℝ, z/(y*(k-1))*y = z*(1/(k-1)) := by intro z; field_simp
  have g2 : ∀ z : ℝ, z/(y*(k+1))*y = z*(1/(k+1)) := by intro z; field_simp
  have g3 : -1/(k^2-1) = -(1/2*(1/(k-1) - 1/(k+1))) := by
    field_simp; ring
  rw [g1, g1, g2, g2, g3]
  generalize 1/(k-1) = p at *
  generalize 1/(k+1) = q at *
  linear_combination (-p/2)*e1 + (-q/2)*e2

theorem Ak_cont {y : ℝ} (hy : 0 < y) (K : ℝ) : ContinuousOn (Ak y) (Set.Icc 1 K) := by
  intro k hk
  by_cases h : k = 1
  · subst h
    have hA : ContinuousWithinAt (fun k => (Real.cos y - Real.cos (y*k)) * arccoth k) (Set.Icc 1 K) 1 := by
      unfold ContinuousWithinAt
      have z : (Real.cos y - Real.cos (y*1)) * arccoth 1 = 0 := by simp
      show Filter.Tendsto _ _ (nhds ((Real.cos y - Real.cos (y*1)) * arccoth 1))
      rw [z]
      apply squeeze_zero_norm' (a := fun k => 2*y*Real.sqrt (k-1))
      · filter_upwards [self_mem_nhdsWithin] with k hk
        by_cases h : k = 1
        · subst h; simp
        · have hk1 : 1 < k := lt_of_le_of_ne hk.1 (Ne.symm h)
          have h0 : 0 < k - 1 := by linarith
          have hs := Real.sqrt_pos.2 h0
          have hsq : Real.sqrt (k-1) * Real.sqrt (k-1) = k-1 := Real.mul_self_sqrt h0.le
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (arccoth_nonneg hk1)]
          have l := cos_lip y (y*k)
          have : |y - y*k| = y*(k-1) := by rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]; ring
          rw [this] at l
          calc _ ≤ (y*(k-1)) * (2/Real.sqrt (k-1)) := by
                have := arccoth_le_sqrt hk1
                have := arccoth_nonneg hk1
                gcongr
            _ = _ := by
                nth_rewrite 1 [← hsq]
                field_simp
      · have : Continuous (fun k : ℝ => 2*y*Real.sqrt (k-1)) := by fun_prop
        have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Icc 1 K))
        simpa using this
    have hB : Continuous (fun k => 1/2*(Real.cos y * (Cin (y*(k-1)) - Cin (y*(k+1))) + Real.sin y * (Si (y*(k-1)) + Si (y*(k+1))))) := by
      have := Si_cont
      have := Cin_cont
      fun_prop
    exact (hA.add hB.continuousWithinAt).div_const y
  · have hk1 : 1 < k := lt_of_le_of_ne hk.1 (Ne.symm h)
    exact (Ak_deriv hy hk1).continuousAt.continuousWithinAt

open MeasureTheory Set Filter Topology in
theorem inner_int {y K : ℝ} (hy : 0 < y) (hK : 1 ≤ K) :
    ∫ k in (1:ℝ)..K, Real.sin (y*k) * arccoth k = Ak y K - Ak y 1 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hK (Ak_cont hy K)
  · intro k hk
    exact Ak_deriv hy hk.1
  · exact (ac_int K hK).continuousOn_mul (by fun_prop)

theorem Ak_bound {y K : ℝ} (hy : 0 < y) (hK : 1 < K) : |Ak y K - Ak y 1| ≤ 9 := by
  have e : Ak y K - Ak y 1 = ((Real.cos y - Real.cos (y*K)) * arccoth K +
    1/2*(Real.cos y * (Cin (y*(K-1)) - Cin (y*(K+1)))) + 1/2*(Real.sin y * (Si (y*(K-1)) + Si (y*(K+1)) - Si (2*y)))
     + 1/2*(Real.cos y * (Cin (2*y) - Cin 0)))/y := by
    unfold Ak
    simp only [mul_one, sub_self, zero_mul, mul_zero, Si_zero, Cin_zero]
    rw [show y*(1+1) = 2*y by ring]
    ring
  rw [e, abs_div, abs_of_pos hy, div_le_iff₀ hy]
  have h0 : 0 < K - 1 := by linarith
  have b1 : |(Real.cos y - Real.cos (y*K)) * arccoth K| ≤ y := by
    rw [abs_mul, abs_of_nonneg (arccoth_nonneg hK)]
    have l := cos_lip y (y*K)
    have : |y - y*K| = y*(K-1) := by rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]; ring
    rw [this] at l
    calc _ ≤ (y*(K-1)) * (1/(K-1)) := by
          have := arccoth_le hK
          have := arccoth_nonneg hK
          gcongr
      _ = _ := by field_simp
  have ac := Real.abs_cos_le_one y
  have as : |Real.sin y| ≤ y := by
    have := Real.abs_sin_le_abs (x := y)
    rwa [abs_of_pos hy] at this
  have b2 : |1/2*(Real.cos y * (Cin (y*(K-1)) - Cin (y*(K+1))))| ≤ y := by
    have l := Cin_lip (y*(K+1)) (y*(K-1))
    rw [show y*(K-1) - y*(K+1) = -(2*y) by ring, abs_neg, abs_of_pos (show 0 < 2*y by linarith)] at l
    rw [abs_mul, abs_mul]
    calc _ ≤ |(1/2:ℝ)| * (1 * (2*y)) := by gcongr
      _ = _ := by rw [abs_of_pos (by norm_num)]; ring
  have b4 : |1/2*(Real.cos y * (Cin (2*y) - Cin 0))| ≤ y := by
    have l := Cin_lip 0 (2*y)
    rw [sub_zero, abs_of_pos (show 0 < 2*y by linarith)] at l
    rw [abs_mul, abs_mul]
    calc _ ≤ |(1/2:ℝ)| * (1 * (2*y)) := by gcongr
      _ = _ := by rw [abs_of_pos (by norm_num)]; ring
  have b3 : |1/2*(Real.sin y * (Si (y*(K-1)) + Si (y*(K+1)) - Si (2*y)))| ≤ 6*y := by
    have l1 := Si_bdd (show 0 ≤ y*(K-1) by positivity)
    have l2 := Si_bdd (show 0 ≤ y*(K+1) by positivity)
    have l3 := Si_bdd (show 0 ≤ 2*y by positivity)
    have : |Si (y*(K-1)) + Si (y*(K+1)) - Si (2*y)| ≤ 12 := by
      rw [abs_le] at *
      constructor <;> linarith [l1.1, l1.2, l2.1, l2.2, l3.1, l3.2]
    rw [abs_mul, abs_mul]
    calc _ ≤ |(1/2:ℝ)| * (y * 12) := by gcongr
      _ = _ := by rw [abs_of_pos (by norm_num)]; ring
  rw [abs_le] at *
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

noncomputable def Py (y : ℝ) : ℝ := (Real.cos y * Cin (2*y) + Real.sin y * (Real.pi - Si (2*y)))/(2*y)

theorem Cin_abs_sub (a b : ℝ) (hab : a ≤ b) (ha : 0 < a) : |Cin b - Cin a| ≤ 2/a*(b-a) := by
  have : Cin b - Cin a = ∫ t in a..b, (1 - Real.cos t)/t := by
    unfold Cin
    rw [intervalIntegral.integral_interval_sub_left (cinc_cont.intervalIntegrable _ _) (cinc_cont.intervalIntegrable _ _)]
  rw [this]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 2/a) (f := fun t => (1 - Real.cos t)/t)
    (fun t ht => by
      rw [Set.uIoc_of_le hab] at ht
      have ht0 : 0 < t := lt_trans ha ht.1
      have := Real.neg_one_le_cos t
      have := Real.cos_le_one t
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) ht0.le)]
      apply div_le_div₀ (by norm_num) (by linarith) ha ht.1.le)
  rwa [abs_of_nonneg (show 0 ≤ b - a by linarith)] at this

open MeasureTheory Set Filter Topology in
theorem Ak_lim {y : ℝ} (hy : 0 < y) : Tendsto (fun K => Ak y K - Ak y 1) atTop (𝓝 (Py y)) := by
  have t0 : Tendsto (fun K : ℝ => K - 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have t1 : Tendsto (fun K : ℝ => y*(K-1)) atTop atTop := t0.const_mul_atTop hy
  have t2 : Tendsto (fun K : ℝ => y*(K+1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop hy
  have l1 : Tendsto (fun K => (Real.cos y - Real.cos (y*K)) * arccoth K) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun K => 2/(K-1))
    · filter_upwards [eventually_gt_atTop 1] with K hK
      have h0 : 0 < K - 1 := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (arccoth_nonneg hK)]
      have : |Real.cos y - Real.cos (y*K)| ≤ 2 := by
        have := Real.neg_one_le_cos y
        have := Real.cos_le_one y
        have := Real.neg_one_le_cos (y*K)
        have := Real.cos_le_one (y*K)
        rw [abs_le]; constructor <;> linarith
      calc _ ≤ 2 * (1/(K-1)) := by
            have := arccoth_le hK
            have := arccoth_nonneg hK
            gcongr
        _ = _ := by ring
    · exact tendsto_const_nhds.div_atTop t0
  have l2 : Tendsto (fun K => Cin (y*(K-1)) - Cin (y*(K+1))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun K => 4/(K-1))
    · filter_upwards [eventually_gt_atTop 1] with K hK
      have h0 : 0 < K - 1 := by linarith
      rw [Real.norm_eq_abs, abs_sub_comm]
      have := Cin_abs_sub (y*(K-1)) (y*(K+1)) (by nlinarith) (by positivity)
      calc _ ≤ _ := this
        _ = _ := by field_simp; ring
    · exact tendsto_const_nhds.div_atTop t0
  have l3 := (Si_tendsto.comp t1).add (Si_tendsto.comp t2)
  have := (((l1.add (((l2.const_mul (Real.cos y)).add (l3.const_mul (Real.sin y))).const_mul (1/2))).div_const y).sub_const (Ak y 1))
  refine (Tendsto.congr (fun K => ?_) this).trans (le_of_eq (congrArg 𝓝 ?_))
  · simp only [Ak, Function.comp]
  unfold Py Ak
  simp only [mul_one, sub_self, zero_mul, mul_zero, Si_zero, Cin_zero]
  rw [show y*(1+1) = 2*y by ring]
  field_simp
  ring

open MeasureTheory Set Filter Topology in
theorem JK_eq {x K : ℝ} (hx : 0 < x) (hK : 1 ≤ K) :
    ∫ k in (1:ℝ)..K, (Real.sin (x*k))^2 / k * arccoth k = ∫ t in (0:ℝ)..x, (Ak (2*t) K - Ak (2*t) 1) := by
  have hi : IntegrableOn arccoth (Ioc 1 K) := by
    have := ac_int K hK
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hK] at this
  have hp : Integrable (Function.uncurry (fun k t : ℝ => Real.sin (2*t*k) * arccoth k))
      ((volume.restrict (Ioc 1 K)).prod (volume.restrict (Ioc 0 x))) := by
    have h1 : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Ioc 0 x)) := by
      exact integrable_const _
    have := (Integrable.mul_prod hi h1).norm
    apply this.mono'
    · apply Measurable.aestronglyMeasurable
      have := arccoth_meas
      unfold Function.uncurry
      fun_prop
    · filter_upwards with p
      simp only [Function.uncurry, norm_mul, norm_one, mul_one]
      have : ‖Real.sin (2*p.2*p.1)‖ ≤ 1 := Real.abs_sin_le_one _
      nlinarith [norm_nonneg (arccoth p.1)]
  have h := integral_integral_swap hp
  rw [intervalIntegral.integral_of_le hK, intervalIntegral.integral_of_le hx.le]
  have e1 : ∫ k in Ioc 1 K, (Real.sin (x*k))^2 / k * arccoth k =
      ∫ k in Ioc 1 K, ∫ t in Ioc 0 x, Real.sin (2*t*k) * arccoth k := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro k hk
    have hk0 : k ≠ 0 := by have := hk.1; linarith
    simp only
    rw [integral_mul_const]
    congr 1
    rw [← intervalIntegral.integral_of_le hx.le]
    have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (fun t => Real.sin (t*k)^2/k) (Real.sin (2*t*k)) t := by
      intro t _
      have := ((((hasDerivAt_id t).mul_const k).sin).pow 2).div_const k
      refine HasDerivAt.congr_deriv this ?_
      rw [show 2*t*k = 2*(t*k) by ring, Real.sin_two_mul]
      simp only [id]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
    simp
  rw [e1, h]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only
  rw [← inner_int (by have := ht.1; linarith) hK, intervalIntegral.integral_of_le hK]

open MeasureTheory Set Filter Topology in
theorem J_eq {x : ℝ} (hx : 0 < x) : J x = ∫ t in (0:ℝ)..x, Py (2*t) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 1 (J_int x) tendsto_id
  have h2 : Tendsto (fun K => ∫ t in (0:ℝ)..x, (Ak (2*t) K - Ak (2*t) 1)) atTop (𝓝 (∫ t in (0:ℝ)..x, Py (2*t))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 9)
    · filter_upwards with K
      apply Measurable.aestronglyMeasurable
      unfold Ak
      have := Si_cont.measurable
      have := Cin_cont.measurable
      fun_prop
    · filter_upwards [eventually_gt_atTop 1] with K hK
      filter_upwards with t ht
      rw [uIoc_of_le hx.le] at ht
      exact Ak_bound (by have := ht.1; linarith) hK
    · simp
    · filter_upwards with t ht
      rw [uIoc_of_le hx.le] at ht
      exact Ak_lim (by have := ht.1; linarith)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_gt_atTop 1] with K hK
  exact (JK_eq hx hK.le).symm

theorem hs_congr {f g : ℕ → ℝ} {a : ℝ} (h : ∀ k, f k = g k) : HasSum f a ↔ HasSum g a := by
  rw [funext h]

open MeasureTheory Set Filter Topology in
theorem hs_int (a b : ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (B : ℕ → ℝ) (hf : ∀ n, Measurable (f n))
    (hb : ∀ n, ∀ t ∈ uIoc a b, |f n t| ≤ B n) (hB : Summable B)
    (h : ∀ t ∈ uIoc a b, HasSum (fun n => f n t) (g t)) :
    HasSum (fun n => ∫ t in a..b, f n t) (∫ t in a..b, g t) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => B n)
  · intro n; exact (hf n).aestronglyMeasurable
  · intro n; filter_upwards with t ht using hb n t ht
  · filter_upwards with t _ using hB
  · simp
  · filter_upwards with t ht using h t ht

theorem sum_cosh (y : ℝ) : Summable (fun k : ℕ => y^(2*k)/((2*k).factorial : ℝ)) :=
  (Real.hasSum_cosh y).summable

theorem sum_cosh2 (y : ℝ) : Summable (fun k : ℕ => (2*k+1)*(y^(2*k)/((2*k).factorial : ℝ))) := by
  apply Summable.of_nonneg_of_le _ _ (sum_cosh (2*y))
  · intro k
    have : 0 ≤ y^(2*k) := by rw [pow_mul]; positivity
    positivity
  · intro k
    have h0 : 0 ≤ y^(2*k) := by rw [pow_mul]; positivity
    rw [mul_pow, mul_div_assoc]
    have h1 : ((2*k+1 : ℕ):ℝ) ≤ ((2^(2*k) : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := 2*k))
    push_cast at h1
    gcongr

theorem fact_succ (k : ℕ) : ((2*k+1).factorial : ℝ) = (2*k+1)*((2*k).factorial : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring

open MeasureTheory Set Filter Topology in
theorem Si_hs {y : ℝ} (hy : 0 ≤ y) :
    HasSum (fun k : ℕ => (-1)^k*y^(2*k+1)/((2*k+1)*((2*k+1).factorial : ℝ))) (Si y) := by
  have h := hs_int 0 y (fun k t => (-1)^k*t^(2*k)/((2*k+1).factorial : ℝ)) (fun t => Real.sin t / t)
    (fun k => y^(2*k)/((2*k).factorial : ℝ)) (fun n => by fun_prop) ?_ (sum_cosh y) ?_
  · unfold Si
    convert h using 2 with k
    rw [show (fun t : ℝ => (-1:ℝ)^k*t^(2*k)/((2*k+1).factorial : ℝ)) = fun t => ((-1)^k/((2*k+1).factorial : ℝ))*t^(2*k) by
      ext t; ring]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
    field_simp
  · intro k t ht
    rw [uIoc_of_le hy] at ht
    have h0 := ht.1.le
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ h0 ht.2 _) (by positivity)
    exact_mod_cast Nat.factorial_le (by omega)
  · intro t ht
    rw [uIoc_of_le hy] at ht
    have h0 := ht.1.ne'
    refine (hs_congr (fun k => ?_)).mpr ((Real.hasSum_sin t).div_const t)
    beta_reduce
    rw [pow_succ]
    field_simp

theorem Cin_scale (y c : ℝ) : Cin (y*c) = ∫ v in (0:ℝ)..c, (1 - Real.cos (y*v))/v := by
  unfold Cin
  have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := c) (f := fun t => (1 - Real.cos t)/t) y
  rw [mul_zero] at this
  rw [← this, ← intervalIntegral.integral_const_mul]
  congr 1; ext v
  by_cases hy : y = 0
  · simp [hy]
  by_cases hv : v = 0
  · simp [hv]
  field_simp

theorem Si_scale (y c : ℝ) : Si (y*c) = ∫ v in (0:ℝ)..c, Real.sin (y*v)/v := by
  unfold Si
  have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := c) (f := fun t => Real.sin t/t) y
  rw [mul_zero] at this
  rw [← this, ← intervalIntegral.integral_const_mul]
  congr 1; ext v
  by_cases hy : y = 0
  · simp [hy]
  by_cases hv : v = 0
  · simp [hv]
  field_simp

theorem cv_ii (y c : ℝ) : IntervalIntegrable (fun v => (1 - Real.cos (y*v))/v) MeasureTheory.volume 0 c := by
  have h : (fun v => (1 - Real.cos (y*v))/v) = fun v => y*((1 - Real.cos (y*v))/(y*v)) := by
    ext v
    by_cases hy : y = 0
    · simp [hy]
    by_cases hv : v = 0
    · simp [hv]
    field_simp
  rw [h]
  have := cinc_cont.comp (continuous_const_mul y)
  exact (this.const_mul y).intervalIntegrable _ _

open MeasureTheory Set Filter Topology in
theorem sv_ii (y c : ℝ) : IntervalIntegrable (fun v => Real.sin (y*v)/v) MeasureTheory.volume 0 c := by
  have h : IntervalIntegrable (fun v => y*Real.sinc (y*v)) volume 0 c := by
    apply Continuous.intervalIntegrable
    have := Real.continuous_sinc
    fun_prop
  refine h.congr_ae ?_
  apply ae_restrict_of_ae
  have : ∀ᵐ t : ℝ, t ≠ 0 := by
    simp [ae_iff, measure_singleton]
  filter_upwards [this] with v hv
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.sinc_of_ne_zero (mul_ne_zero hy hv)]
  field_simp

noncomputable def W (y : ℝ) : ℝ := Real.cos y * Cin (2*y) - Real.sin y * Si (2*y)
noncomputable def U (y : ℝ) : ℝ := Real.sin y * Cin y + Real.cos y * Si y

theorem W_int (y : ℝ) : W y = ∫ v in (0:ℝ)..2, (Real.cos y - Real.cos (y*(1-v)))/v := by
  unfold W
  rw [show 2*y = y*2 by ring, Cin_scale, Si_scale, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((cv_ii y 2).const_mul _) ((sv_ii y 2).const_mul _)]
  congr 1; ext v
  rw [show y*(1-v) = y - y*v by ring, Real.cos_sub]
  ring

theorem U_int (y : ℝ) : U y = ∫ v in (0:ℝ)..1, (Real.sin y - Real.sin (y*(1-v)))/v := by
  unfold U
  have h1 := Cin_scale y 1
  have h2 := Si_scale y 1
  rw [mul_one] at h1 h2
  rw [h1, h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((cv_ii y 1).const_mul _) ((sv_ii y 1).const_mul _)]
  congr 1; ext v
  rw [show y*(1-v) = y - y*v by ring, Real.sin_sub]
  ring

def cW : ℕ → ℚ
  | 0 => 0
  | k+1 => cW k + 2/(2*k+1)

def hU : ℕ → ℚ
  | 0 => 1
  | k+1 => hU k + 1/(2*k+2) + 1/(2*k+3)

theorem cW_int (k : ℕ) : ∫ v in (0:ℝ)..2, ∑ i ∈ Finset.range (2*k), (1-v)^i = (cW k : ℝ) := by
  induction k with
  | zero => simp [cW]
  | succ k ih =>
    have e : ∀ v : ℝ, ∑ i ∈ Finset.range (2*(k+1)), (1-v)^i = ∑ i ∈ Finset.range (2*k), (1-v)^i + ((1-v)^(2*k) + (1-v)^(2*k+1)) := by
      intro v
      rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), ih,
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_comp_sub_left (fun x => x^(2*k)), intervalIntegral.integral_comp_sub_left (fun x => x^(2*k+1)),
      integral_pow, integral_pow]
    have h1 : (1 - 2 : ℝ)^(2*k+1) = -1 := by
      rw [show (1-2:ℝ) = -1 by norm_num, pow_succ, pow_mul]; norm_num
    have h2 : (1 - 2 : ℝ)^(2*k+1+1) = 1 := by
      rw [pow_succ, h1]; norm_num
    rw [h1, h2]
    simp only [cW]
    push_cast
    norm_num

theorem hU_int (k : ℕ) : ∫ v in (0:ℝ)..1, ∑ i ∈ Finset.range (2*k+1), (1-v)^i = (hU k : ℝ) := by
  induction k with
  | zero => simp [hU]
  | succ k ih =>
    have e : ∀ v : ℝ, ∑ i ∈ Finset.range (2*(k+1)+1), (1-v)^i = ∑ i ∈ Finset.range (2*k+1), (1-v)^i + ((1-v)^(2*k+1) + (1-v)^(2*k+2)) := by
      intro v
      rw [show 2*(k+1)+1 = 2*k+1+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), ih,
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_comp_sub_left (fun x => x^(2*k+1)), intervalIntegral.integral_comp_sub_left (fun x => x^(2*k+2)),
      integral_pow, integral_pow]
    simp only [hU]
    push_cast
    norm_num
    ring

theorem geom (r : ℝ) (n : ℕ) : 1 - r^n = (1-r) * ∑ i ∈ Finset.range n, r^i := by
  have := geom_sum_mul r n
  linarith

theorem geom_abs (v : ℝ) (h0 : 0 ≤ v) (h2 : v ≤ 2) (n : ℕ) : |∑ i ∈ Finset.range n, (1-v)^i| ≤ n := by
  calc _ ≤ ∑ i ∈ Finset.range n, |(1-v)^i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, 1 := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)
    _ = n := by simp

open MeasureTheory Set Filter Topology in
theorem W_hs {y : ℝ} (hy : 0 ≤ y) :
    HasSum (fun k : ℕ => (-1)^k*y^(2*k)/((2*k).factorial : ℝ) * (cW k : ℝ)) (W y) := by
  rw [W_int]
  have h := hs_int 0 2 (fun k v => (-1)^k*y^(2*k)/((2*k).factorial : ℝ) * ∑ i ∈ Finset.range (2*k), (1-v)^i)
    (fun v => (Real.cos y - Real.cos (y*(1-v)))/v)
    (fun k => (2*k+1)*(y^(2*k)/((2*k).factorial : ℝ))) (fun n => by apply Continuous.measurable; fun_prop) ?_ (sum_cosh2 y) ?_
  · convert h using 2 with k
    rw [intervalIntegral.integral_const_mul, cW_int]
  · intro k t ht
    rw [uIoc_of_le (by norm_num)] at ht
    have := geom_abs t ht.1.le ht.2 (2*k)
    push_cast at this
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_pos (by positivity), mul_comm]
    gcongr
    linarith
  · intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    have h0 := ht.1.ne'
    refine (hs_congr (fun k => ?_)).mpr (((Real.hasSum_cos y).sub (Real.hasSum_cos (y*(1-t)))).div_const t)
    beta_reduce
    rw [mul_pow]
    have := geom (1-t) (2*k)
    rw [show 1 - (1-t) = t by ring] at this
    rw [eq_div_iff h0]
    linear_combination (-((-1)^k*y^(2*k)/((2*k).factorial : ℝ)))*this

open MeasureTheory Set Filter Topology in
theorem U_hs {y : ℝ} (hy : 0 ≤ y) :
    HasSum (fun k : ℕ => (-1)^k*y^(2*k+1)/((2*k+1).factorial : ℝ) * (hU k : ℝ)) (U y) := by
  rw [U_int]
  have h := hs_int 0 1 (fun k v => (-1)^k*y^(2*k+1)/((2*k+1).factorial : ℝ) * ∑ i ∈ Finset.range (2*k+1), (1-v)^i)
    (fun v => (Real.sin y - Real.sin (y*(1-v)))/v)
    (fun k => y*(y^(2*k)/((2*k).factorial : ℝ))) (fun n => by apply Continuous.measurable; fun_prop) ?_ ((sum_cosh y).mul_left y) ?_
  · convert h using 2 with k
    rw [intervalIntegral.integral_const_mul, hU_int]
  · intro k t ht
    rw [uIoc_of_le (by norm_num)] at ht
    have := geom_abs t ht.1.le (by linarith [ht.2]) (2*k+1)
    push_cast at this
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
    calc _ ≤ y^(2*k+1)/((2*k+1).factorial : ℝ) * (2*k+1) := by gcongr
      _ = _ := by rw [fact_succ]; field_simp; ring
  · intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    have h0 := ht.1.ne'
    refine (hs_congr (fun k => ?_)).mpr (((Real.hasSum_sin y).sub (Real.hasSum_sin (y*(1-t)))).div_const t)
    beta_reduce
    rw [mul_pow]
    have := geom (1-t) (2*k+1)
    rw [show 1 - (1-t) = t by ring] at this
    rw [eq_div_iff h0]
    linear_combination (-((-1)^k*y^(2*k+1)/((2*k+1).factorial : ℝ)))*this

theorem cW_nonneg (k : ℕ) : 0 ≤ cW k := by
  induction k with
  | zero => simp [cW]
  | succ k ih => simp only [cW]; positivity

theorem cW_le (k : ℕ) : cW k ≤ 2*k := by
  induction k with
  | zero => simp [cW]
  | succ k ih =>
    simp only [cW]
    have : (2:ℚ)/(2*k+1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (0:ℚ) ≤ k := by positivity
      linarith
    push_cast; linarith

theorem hU_nonneg (k : ℕ) : 0 ≤ hU k := by
  induction k with
  | zero => simp [hU]
  | succ k ih => simp only [hU]; positivity

theorem hU_le (k : ℕ) : hU k ≤ 2*k+1 := by
  induction k with
  | zero => simp [hU]
  | succ k ih =>
    simp only [hU]
    have h0 : (0:ℚ) ≤ k := by positivity
    have : (1:ℚ)/(2*k+2) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have : (1:ℚ)/(2*k+3) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    push_cast; linarith

noncomputable def E (y : ℝ) : ℝ := ∫ s in (0:ℝ)..y, W s/s

open MeasureTheory Set Filter Topology in
theorem E_hs {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℕ => (-1)^k*y^(2*k)/(2*k*((2*k).factorial : ℝ)) * (cW k : ℝ)) (E y) := by
  have h := hs_int 0 y (fun k t => (-1)^k/((2*k).factorial : ℝ) * (cW k : ℝ) * t^(2*k-1)) (fun t => W t / t)
    (fun k => 1/y*((2*k+1)*(y^(2*k)/((2*k).factorial : ℝ)))) (fun n => by apply Continuous.measurable; fun_prop) ?_ ((sum_cosh2 y).mul_left _) ?_
  · unfold E
    convert h using 2 with k
    rw [intervalIntegral.integral_const_mul]
    rcases k with _ | k
    · simp [cW]
    · rw [show 2*(k+1)-1 = 2*k+1 by omega, integral_pow]
      push_cast
      rw [show 2*k+1+1 = 2*(k+1) by ring]
      simp only [ne_eq, Nat.mul_eq_zero, Nat.add_eq_zero_iff, not_false_eq_true, zero_pow, sub_zero, OfNat.ofNat_ne_zero, one_ne_zero, and_false, or_false]
      have : (2:ℝ)*k+1+1 = 2*(k+1) := by ring
      rw [this]
      field_simp
  · intro k t ht
    rw [uIoc_of_le hy.le] at ht
    have h1 : ((cW k : ℚ):ℝ) ≤ 2*k := by exact_mod_cast cW_le k
    have h2 : (0:ℝ) ≤ cW k := by exact_mod_cast cW_nonneg k
    have h0 := ht.1.le
    rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg h2, abs_of_nonneg (show 0 ≤ t^(2*k-1) by positivity), abs_of_pos (by positivity)]
    rcases k with _ | k
    · simp [cW]; positivity
    · have h3 : t^(2*(k+1)-1) ≤ y^(2*(k+1)-1) := pow_le_pow_left₀ h0 ht.2 _
      calc _ ≤ 1/((2*(k+1)).factorial : ℝ) * (2*(k+1:ℕ)+1) * y^(2*(k+1)-1) := by
            gcongr
            linarith
        _ = _ := by
            rw [show 2*(k+1)-1 = 2*k+1 by omega, show 2*(k+1) = 2*k+1+1 by ring, pow_succ y (2*k+1)]
            field_simp
  · intro t ht
    rw [uIoc_of_le hy.le] at ht
    have h0 := ht.1.ne'
    refine (hs_congr (fun k => ?_)).mpr ((W_hs ht.1.le).div_const t)
    beta_reduce
    rcases k with _ | k
    · simp [cW]
    · rw [show 2*(k+1)-1 = 2*k+1 by omega, show 2*(k+1) = 2*k+1+1 by ring, pow_succ t (2*k+1)]
      field_simp

open MeasureTheory Set Filter Topology in
theorem W_cont : Continuous W := by
  unfold W
  have := Si_cont
  have := Cin_cont
  fun_prop

open MeasureTheory Set Filter Topology in
theorem Wdiv_ii (y : ℝ) (hy : 0 ≤ y): IntervalIntegrable (fun s => W s/s) volume 0 y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
  have hc : IntegrableOn (fun _ : ℝ => (4:ℝ)) (Ioc 0 y) := by simp
  apply Integrable.mono' hc
  · have := W_cont.measurable
    exact (by fun_prop : Measurable (fun s => W s/s)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ht.1
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, div_le_iff₀ ht0]
    unfold W
    have l := Cin_lip 0 (2*t)
    have l2 := Si_lip (2*t)
    rw [sub_zero, Cin_zero, sub_zero, abs_of_pos (show 0 < 2*t by linarith)] at l
    rw [abs_of_pos (show 0 < 2*t by linarith)] at l2
    calc _ ≤ |Real.cos t * Cin (2*t)| + |Real.sin t * Si (2*t)| := abs_sub _ _
      _ = |Real.cos t| * |Cin (2*t)| + |Real.sin t| * |Si (2*t)| := by rw [abs_mul, abs_mul]
      _ ≤ 1*(2*t) + 1*(2*t) := by
          have := Real.abs_cos_le_one t
          have := Real.abs_sin_le_one t
          gcongr
      _ = _ := by ring

open MeasureTheory Set Filter Topology in
theorem J_E {x : ℝ} (hx : 0 < x) : J x = Real.pi/4*Si (2*x) + 1/4*E (2*x) := by
  rw [J_eq hx]
  have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := x) (fun s => Py s) (show (2:ℝ) ≠ 0 by norm_num)
  rw [h1, mul_zero]
  have h2 : ∫ s in (0:ℝ)..2*x, Py s = ∫ s in (0:ℝ)..2*x, (Real.pi/2*(Real.sin s/s) + 1/2*(W s/s)) := by
    congr 1; ext s
    unfold Py W
    by_cases hs : s = 0
    · simp [hs]
    field_simp
    ring
  have h3 : IntervalIntegrable (fun s => Real.sin s/s) volume 0 (2*x) := by
    simpa using sv_ii 1 (2*x)
  rw [h2, intervalIntegral.integral_add (h3.const_mul _) ((Wdiv_ii _ (by linarith)).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold Si E
  simp only [smul_eq_mul]
  ring

noncomputable def F (x : ℝ) : ℝ := x*J x - (x+Real.pi)/2*Real.sin x^2 + Real.sin x^2 * Si (2*x) - Real.sin x * Real.cos x * Cin (2*x)

theorem rk_F {x : ℝ} (hx : 0 < x) : radialKernel x = 4/(Real.pi*x^2)*F x := by
  unfold radialKernel F
  have := Real.pi_pos
  field_simp
  ring

theorem F_E {x y : ℝ} (hx : 0 < x) (hy : y = 2*x) :
    F x = (y/2)*(Real.pi/4*Si y + 1/4*E y) - (y/2+Real.pi)/4*(1 - Real.cos y) + 1/2*(Si y - U y) := by
  have hc : Real.cos y = 1 - 2*Real.sin x^2 := by
    rw [hy, Real.cos_two_mul, Real.cos_sq']; ring
  have hs : Real.sin y = 2*Real.sin x*Real.cos x := by rw [hy, Real.sin_two_mul]
  unfold F U
  rw [J_E hx, hc, hs, ← hy, show x = y/2 by linarith]
  ring

open MeasureTheory Set Filter Topology in
theorem Cin_log {y : ℝ} (hy : 1 ≤ y) : Cin y ≤ Real.log y + 9/4 := by
  have hm : MonotoneOn (fun y => Real.log y - Real.sin y / y - 1/y - Cin y) (Ici 1) := by
    have hd : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => Real.log y - Real.sin y / y - 1/y - Cin y)
        ((1 + Real.sin y)/y^2) y := by
      intro y hy
      have h0 := hy.ne'
      have := (((Real.hasDerivAt_log h0).sub ((Real.hasDerivAt_sin y).div (hasDerivAt_id y) h0)).sub
        ((hasDerivAt_const y (1:ℝ)).div (hasDerivAt_id y) h0)).sub (Cin_deriv y)
      refine HasDerivAt.congr_deriv this ?_
      simp only [id]
      field_simp
      ring
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro y hy
      have : (1:ℝ) ≤ y := hy
      exact (hd y (by linarith)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have : (1:ℝ) < y := hy
      exact (hd y (by linarith)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have : (1:ℝ) < y := hy
      rw [(hd y (by linarith)).deriv]
      have := Real.neg_one_le_sin y
      apply div_nonneg (by linarith) (by positivity)
  have h := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  simp only [Real.log_one, div_one] at h
  have h0 : 0 < y := by linarith
  have h1 : 0 ≤ (1 + Real.sin y)/y := div_nonneg (by linarith [Real.neg_one_le_sin y]) h0.le
  have e : (1 + Real.sin y)/y = 1/y + Real.sin y / y := by ring
  have hs := Real.sin_le_one 1
  have hC : Cin 1 ≤ 1/4 := by
    have h1 : Cin 1 ≤ ∫ t in (0:ℝ)..1, t/2 := by
      unfold Cin
      apply intervalIntegral.integral_mono_on (by norm_num) (cinc_cont.intervalIntegrable _ _) (by apply Continuous.intervalIntegrable; fun_prop)
      intro t ht
      by_cases h : t = 0
      · simp [h]
      have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h)
      rw [div_le_iff₀ this]
      have := Real.one_sub_sq_div_two_le_cos (x := t)
      nlinarith
    have h2 : ∫ t in (0:ℝ)..1, t/2 = 1/4 := by
      rw [intervalIntegral.integral_div, integral_id]; norm_num
    linarith
  linarith

theorem arc_lower {k : ℝ} (hk : 1 < k) : ∑ j ∈ Finset.range 8, 1/((2*j+1)*k^(2*j+1)) ≤ arccoth k := by
  have h0 : 0 < k := by linarith
  have hx : |1/k| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one h0]; exact hk
  have h := Real.hasSum_log_sub_log_of_abs_lt_one hx
  have h2 := sum_le_hasSum (Finset.range 8) (fun i _ => by positivity) h
  have hx1 : 1/k < 1 := by rw [div_lt_one h0]; exact hk
  have e : Real.log (1 + 1/k) - Real.log (1 - 1/k) = 2*arccoth k := by
    rw [← Real.log_div (by positivity) (by linarith)]
    unfold arccoth
    have h1 : k - 1 ≠ 0 := by linarith
    have : (1 + 1/k)/(1-1/k) = (k+1)/(k-1) := by
      have : 1 - 1/k ≠ 0 := by linarith
      field_simp
    rw [this]; ring
  rw [e] at h2
  have e2 : ∑ i ∈ Finset.range 8, 2 * (1 / (2 * (i:ℝ) + 1)) * (1/k) ^ (2 * i + 1) = 2 * ∑ j ∈ Finset.range 8, 1/((2*j+1)*k^(2*j+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_div_pow]
    field_simp
  rw [e2] at h2
  linarith

noncomputable def Qj (x : ℝ) (j : ℕ) (k : ℝ) : ℝ :=
  -(k^(2*j+1))⁻¹/(2*(2*j+1)) - Real.sin (2*x*k)*(k^(2*j+2))⁻¹/(4*x) + (k^(2*j+2))⁻¹/(4*x)

theorem Qj_deriv {x : ℝ} (hx : 0 < x) (j : ℕ) {k : ℝ} (hk : 1 < k) :
    HasDerivAt (Qj x j) (Real.sin (x*k)^2*(k^(2*j+2))⁻¹ + (2*j+2)*(Real.sin (2*x*k) - 1)*(k^(2*j+3))⁻¹/(4*x)) k := by
  have h0 : k ≠ 0 := by linarith
  have p1 := (hasDerivAt_pow (2*j+1) k).inv (pow_ne_zero _ h0)
  have p2 := (hasDerivAt_pow (2*j+2) k).inv (pow_ne_zero _ h0)
  have d3 : HasDerivAt (fun k => 2*x*k) (2*x) k := by
    simpa using (hasDerivAt_id k).const_mul (2*x)
  have := ((p1.neg.div_const (2*(2*j+1))).sub ((d3.sin.mul p2).div_const (4*x))).add (p2.div_const (4*x))
  refine HasDerivAt.congr_deriv (f := Qj x j) this ?_
  have hc : Real.cos (2*x*k) = 1 - 2*Real.sin (x*k)^2 := by
    rw [show 2*x*k = 2*(x*k) by ring, Real.cos_two_mul, Real.cos_sq']; ring
  simp only [hc, Pi.inv_apply]
  rw [show 2*j+1-1 = 2*j by omega, show 2*j+2-1 = 2*j+1 by omega]
  push_cast
  have e1 : k^(2*j+1) = k^(2*j)*k := pow_succ _ _
  have e2 : k^(2*j+2) = k^(2*j)*k^2 := pow_add _ _ _
  have e3 : k^(2*j+3) = k^(2*j)*k^3 := pow_add _ _ _
  rw [e1, e2, e3]
  have : k^(2*j) ≠ 0 := pow_ne_zero _ h0
  field_simp
  ring

open MeasureTheory Set Filter Topology in
theorem Qj_lim {x : ℝ} (hx : 0 < x) (j : ℕ) : Tendsto (Qj x j) atTop (𝓝 0) := by
  have t1 : Tendsto (fun k : ℝ => (k^(2*j+1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
  have t2 : Tendsto (fun k : ℝ => (k^(2*j+2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
  have t3 : Tendsto (fun k : ℝ => Real.sin (2*x*k)*(k^(2*j+2))⁻¹) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun k : ℝ => (k^(2*j+2))⁻¹) _ t2
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < (k^(2*j+2))⁻¹ by positivity)]
    have := Real.abs_sin_le_one (2*x*k)
    have h : 0 < (k^(2*j+2))⁻¹ := by positivity
    nlinarith
  have := ((t1.neg.div_const (2*(2*j+1))).sub (t3.div_const (4*x))).add (t2.div_const (4*x))
  have e : Qj x j = fun k => Qj x j k := rfl
  rw [e]
  simpa only [Qj, neg_zero, zero_div, sub_zero, add_zero] using this

open MeasureTheory Set Filter Topology in
theorem J_lower {x : ℝ} (hx : 0 < x) :
    ∑ j ∈ Finset.range 8, (1/(2*(j:ℝ)+1))*(1/(2*(2*j+1)) - 1/(2*x)) ≤ J x := by
  set G : ℝ → ℝ := fun k => ∑ j ∈ Finset.range 8, (1/(2*(j:ℝ)+1)) * Qj x j k with hG
  set G' : ℝ → ℝ := fun k => ∑ j ∈ Finset.range 8, (1/(2*(j:ℝ)+1)) *
    (Real.sin (x*k)^2*(k^(2*j+2))⁻¹ + (2*j+2)*(Real.sin (2*x*k) - 1)*(k^(2*j+3))⁻¹/(4*x)) with hG'
  have hd : ∀ k, 1 < k → HasDerivAt G (G' k) k := by
    intro k hk
    apply HasDerivAt.fun_sum
    intro j _
    exact (Qj_deriv hx j hk).const_mul _
  have hpow : ∀ n : ℕ, 2 ≤ n → IntegrableOn (fun k : ℝ => (k^n)⁻¹) (Ioi 1) := by
    intro n hn
    have := integrableOn_Ioi_rpow_of_lt (a := -(n:ℝ)) (by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith) (c := 1) one_pos
    refine this.congr_fun ?_ measurableSet_Ioi
    intro k hk
    have : (0:ℝ) < k := lt_trans one_pos hk
    simp only
    rw [Real.rpow_neg this.le, Real.rpow_natCast]
  have hi : IntegrableOn G' (Ioi 1) := by
    apply integrable_finset_sum
    intro j _
    apply Integrable.const_mul
    apply Integrable.add
    · refine (hpow (2*j+2) (by omega)).bdd_mul (c := 1) ?_ ?_
      · apply Continuous.aestronglyMeasurable; fun_prop
      · filter_upwards with k
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Real.sin_sq_le_one _
    · apply Integrable.div_const
      refine (hpow (2*j+3) (by omega)).bdd_mul (c := (2*j+2)*2) ?_ ?_
      · apply Continuous.aestronglyMeasurable; fun_prop
      · filter_upwards with k
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have := Real.neg_one_le_sin (2*x*k)
        have := Real.sin_le_one (2*x*k)
        gcongr
        rw [abs_le]; constructor <;> linarith
  have hcont : ContinuousWithinAt G (Ici 1) 1 := by
    apply ContinuousAt.continuousWithinAt
    simp only [hG, Qj]
    have hj : ∀ n : ℕ, ContinuousAt (fun k : ℝ => (k^n)⁻¹) 1 := by
      intro n
      apply ContinuousAt.inv₀ (by fun_prop) (by simp)
    apply tendsto_finset_sum
    intro j _
    have h1 := hj (2*j+1)
    have h2 := hj (2*j+2)
    have h3 : ContinuousAt (fun k : ℝ => Real.sin (2*x*k)) 1 := by fun_prop
    exact (((h1.neg.div_const _).sub ((h3.mul h2).div_const _)).add (h2.div_const _)).const_mul _
  have hl : Tendsto G atTop (𝓝 0) := by
    have := tendsto_finset_sum (Finset.range 8) (fun j _ => (Qj_lim hx j).const_mul (1/(2*(j:ℝ)+1)))
    simpa [hG] using this
  have hv := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun k hk => hd k hk) hi hl
  have hle : ∫ k in Ioi 1, G' k ≤ J x := by
    unfold J
    apply setIntegral_mono_on hi (J_int x) measurableSet_Ioi
    intro k hk
    have hk1 : (1:ℝ) < k := hk
    have hk0 : 0 < k := by linarith
    calc G' k ≤ ∑ j ∈ Finset.range 8, (1/(2*(j:ℝ)+1)) * (Real.sin (x*k)^2*(k^(2*j+2))⁻¹) := by
          apply Finset.sum_le_sum
          intro j _
          have : (2*j+2)*(Real.sin (2*x*k) - 1)*(k^(2*j+3))⁻¹/(4*x) ≤ 0 := by
            have h1 := Real.sin_le_one (2*x*k)
            apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
            apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
            apply mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          gcongr
          linarith
      _ = Real.sin (x*k)^2/k * ∑ j ∈ Finset.range 8, 1/((2*j+1)*k^(2*j+1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [show 2*j+2 = 2*j+1+1 by ring, pow_succ k (2*j+1)]
          field_simp
      _ ≤ _ := by
          have := arc_lower hk1
          gcongr
  rw [hv] at hle
  refine le_trans ?_ hle
  simp only [hG, zero_sub]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_neg]
  gcongr
  unfold Qj
  simp only [one_pow, inv_one, mul_one]
  have h1 := Real.neg_one_le_sin (2*x)
  have : (-Real.sin (2*x) + 1)/(4*x) ≤ 2/(4*x) := by gcongr; linarith
  have e : 1/(2*x) = 2/(4*x) := by field_simp; norm_num
  rw [e]
  have e2 : -(-1 / (2 * (2 * (j:ℝ) + 1)) - Real.sin (2 * x) / (4 * x) + 1 / (4 * x)) = 1/(2*(2*(j:ℝ)+1)) - (-Real.sin (2*x)+1)/(4*x) := by ring
  rw [e2]
  linarith

theorem log40 : Real.log 40 ≤ 3.7 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 3.7 by norm_num) 16
  refine le_trans ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem F_large {x : ℝ} (hx : 20 ≤ x) : 0 < F x := by
  have hx0 : 0 < x := by linarith
  have hJ := J_lower hx0
  have hJ2 : 0.6012 - 1.0110/x ≤ J x := by
    refine le_trans ?_ hJ
    have e : ∑ j ∈ Finset.range 8, (1/(2*(j:ℝ)+1))*(1/(2*(2*j+1)) - 1/(2*x)) =
      (∑ j ∈ Finset.range 8, (1/(2*(j:ℝ)+1))*(1/(2*(2*j+1)))) - (∑ j ∈ Finset.range 8, (1/(2*(j:ℝ)+1))/2)/x := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      field_simp
    rw [e]
    have h1 : (0.6012:ℝ) ≤ (∑ j ∈ Finset.range 8, (1/(2*(j:ℝ)+1))*(1/(2*(2*j+1)))) := by
      norm_num [Finset.sum_range_succ]
    have h2 : (∑ j ∈ Finset.range 8, (1/(2*(j:ℝ)+1))/2) ≤ (1.0110:ℝ) := by
      norm_num [Finset.sum_range_succ]
    have h3 : (∑ j ∈ Finset.range 8, (1/(2*(j:ℝ)+1))/2)/x ≤ 1.0110/x := by gcongr
    linarith
  have hxJ : 0.6012*x - 1.0110 ≤ x*J x := by
    calc _ = x*(0.6012 - 1.0110/x) := by field_simp
      _ ≤ _ := by gcongr
  have hS := Si_near (show 0 < 2*x by linarith)
  have hS2 : 2/(2*x) ≤ 1/20 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hS3 := (abs_le.1 hS).1
  have hC := Cin_log (show 1 ≤ 2*x by linarith)
  have hlog : Real.log (2*x) ≤ 3.7 + (x-20)/20 := by
    have : Real.log (2*x) = Real.log 40 + Real.log (x/20) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h2 := Real.log_le_sub_one_of_pos (show 0 < x/20 by positivity)
    have := log40
    linarith
  have hC2 : Cin (2*x) ≤ 5.95*(x/20) := by linarith
  have hC0 : 0 ≤ Cin (2*x) := by
    unfold Cin
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    exact div_nonneg (by linarith [Real.cos_le_one t]) ht.1
  have hsc := Real.sin_sq_add_cos_sq x
  unfold F
  set s := Real.sin x
  set c := Real.cos x
  set z := x/20 with hz
  have hz1 : 1 ≤ z := by rw [hz]; linarith
  have hxz : x = 20*z := by rw [hz]; ring
  have hCsc : s*c*Cin (2*x) ≤ |s| * |c| * (5.95*z) := by
    calc _ ≤ |s*c*Cin (2*x)| := le_abs_self _
      _ = |s| * |c| * Cin (2*x) := by rw [abs_mul, abs_mul, abs_of_nonneg hC0]
      _ ≤ _ := by gcongr
  have hq : |s| * |c| * 5.95 ≤ 0.96*s^2 + 11*c^2 := by
    rw [← sq_abs s, ← sq_abs c]
    nlinarith [sq_nonneg (0.96*|s| - 2.975*|c|), abs_nonneg s, abs_nonneg c, sq_nonneg (|c|)]
  have hSS : s^2*(Real.pi/2 - Si (2*x)) ≤ s^2*(1/20) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
  have hq2 : |s| * |c| * (5.95*z) ≤ (0.96*s^2 + 11*c^2)*z := by
    calc _ = (|s| * |c| * 5.95)*z := by ring
      _ ≤ _ := by gcongr
  have key : (0.96*s^2 + 11*c^2)*z < 0.6012*x - 1.0110 - x/2*s^2 - s^2*(1/20) := by
    have hc : c^2 = 1 - s^2 := by linarith
    have hs1 : s^2 ≤ 1 := by nlinarith [sq_nonneg c]
    rw [hc, hxz]
    nlinarith [mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hs1), sq_nonneg s]
  have e : x*J x - (x+Real.pi)/2*s^2 + s^2 * Si (2*x) - s*c*Cin (2*x) =
    x*J x - x/2*s^2 - s^2*(Real.pi/2 - Si (2*x)) - s*c*Cin (2*x) := by ring
  rw [e]
  linarith

def Ac (k : ℕ) : ℚ := (-1)^k/((2*k).factorial : ℚ)/4 +
  (match k with | 0 => -1/4 | j+1 => (-1)^j/((2*j+1)*((2*j+1).factorial : ℚ))/8)

def Bc (k : ℕ) : ℚ := (-1)^k*(1/((2*k).factorial : ℚ)/8 + cW k/(2*k*((2*k).factorial : ℚ))/8 +
  1/((2*k+1)*((2*k+1).factorial : ℚ))/2 - hU k/((2*k+1).factorial : ℚ)/2) - (match k with | 0 => 1/8 | _+1 => 0)

def piq (r : ℚ) : ℚ := if 0 ≤ r then r*(314159265358979323846/10^20) else r*(314159265358979323847/10^20)

def mkE : ℕ → ℕ → List ℤ
  | 0, k => [⌊2^1200*(-2700/(Nat.factorial 128 : ℚ))/2^(2*k)⌋]
  | n+1, k => ⌊2^1200*piq (Ac k)/2^(2*k)⌋ :: ⌊2^1200*Bc k/2^(2*k+1)⌋ :: mkE n (k+1)

def am (a : ℕ) : ℕ → List ℕ → List ℕ
  | p, [] => [p]
  | p, s::l => (Nat.add p (Nat.mul a s)) :: am a s l

def shr (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | c::l => am a c (shr a l)

def nb (w : ℕ) : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | [], d::m => Nat.add d (Nat.mul w (nb w [] m))
  | c::l, d::m => Nat.add (Nat.sub d c) (Nat.mul w (nb w l m))

def okp (w : ℕ) : List ℕ → List ℕ → Bool
  | c::l, d::m => Nat.ble (Nat.succ (Nat.add d (Nat.mul w (nb w l m)))) c
  | _, _ => false

def chk : List ℕ → List ℕ → List ℕ → Bool
  | [], _, _ => true
  | w::ws, p, q => match okp w p q with
    | true => chk ws (shr w p) (shr w q)
    | false => false

def psP (l : List ℤ) : List ℕ := l.map Int.toNat
def psN (l : List ℤ) : List ℕ := l.map (fun z => Int.toNat (-z))

def hor : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c::l, v => Nat.add c (Nat.mul v (hor l v))

def bX : ℕ := Nat.pow 2 1300

def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, N => Nat.mod N bX :: digs n (Nat.div N bX)

def fshr (a : ℕ) (l : List ℕ) : List ℕ := digs 125 (hor l (Nat.add a bX))

def an : Bool → Bool → Bool
  | true, b => b
  | false, _ => false

def sml (p : List ℕ) (w : ℕ) : Bool := Nat.ble (Nat.succ (hor p (Nat.add w 1))) bX

def chkF : List ℕ → List ℕ → List ℕ → Bool
  | [], _, _ => true
  | w::ws, p, q => an (okp w p q) (an (sml p w) (an (sml q w) (chkF ws (fshr w p) (fshr w q))))

def litP : List ℕ := [11739029636755262768131383466346122398944585755007163935862316793189471904845117790413246487949181550338422281738786337172625867611007359100195200459695441534105789044603115285022983546844923808678077817845463861124379811259925828416762162275022074933124897130163202142036651393837388071117209143150030699057746847184726303102836793212941206566766210669783472, 0, 0, 0, 561496953288676471689957755086708660663803527822408989279128673143629077081239690230225437880222331808279126996434295464251875045169357099818010226069616144807355981087521458148420769141179391358964181338271549479801330257968391027587475874124142614785948523445306224906089830700130169217978753658324172467685595369167393324434157838629203120221598086883, 22010272372299898187498074232165360101771721018333711473638645522749298548729922903054333655374845023210114942386315708596575272341498895303691923741728877149883355435801230317023875593685375351828309331551612302211348923516421229918408193810593900402006421214583008081316871788917778744110401744073891992354603085672903709812085106790872898423556959342, 0, 0, 3133033836646719165957000788828117526788261955697172900847092063314173569317446746195842631779885600527014055465513777492222672842842487133588147560267537283864124090982943550912331477645979794402954154365546919924154193294831791074501590334268344989909862246292744023523292277972999554036140505120865542477967145878108542233444853259874966394971803, 196473855040154983852415606767022100559946994082058084337176102858436008970898387136926173344355866527551620739500473283375229152626868519686730404150507395256752883234462325381862217846344068203808202870660994982683497743999850909032397217920802513598790051231201642456461046886699812053317505420986505600386518286991624309389604288728726174558187, 0, 0, 4602480262167990227768030004955835042023354902867107626778580755402765660055009910277012413138186646073337955411411799200647623033021816034918485999324640774907233573826439511222709168550451086863314062235712622751829076688454821289999665288054459787527842509244148538829622737406917079914202130920074915499150454682050476037378924393512904693, 358870647901644593152750356932193860774207632486593524999697468035256369384776398863185571664465827590293028138904978824862257695288017113084966729889195146028993138951952945243843473179013418443958796091290308631392971616534042697167934716688270112920850026748783474054062619609955373124276053856488775831666878544803593765782761698449700651, 0, 0, 2511013551166513907756540032150477985926636572917149724216648116919675042657866681536289914405043169471911784025581695192280515487708019584217556637937830679529045994705583836781169164503391544224933618884273716700714494864537346632472058362363565289466323909085633543118305428617393772212786900147565255988531827593997952283015632125351, 222750452025499725124192901863962016105079120009215703259386761329767522495675277530349199337213987439823818473583411942305740543952192805497543759315381499096123238570851951119565552959747651105291647085367302693258217663576529210470380560939394027969152939082832286873781041475962422850947146028094332652290619660296028392531969216284, 0, 0, 621332343147330339735568776438084196057226066773335954145302115494050976593097831155491266956552737467597019169137607612286566143745076826317489595429626198131966348338034394488627502318727528806954294737890832296073433671488853533433971059773593187130817280708165766590024541430195717291011217949167371276872094295389575756077209, 60087190565713390016660544371800485036059669516193667151677633471291545227641594971547907738108005617867204093727605811332562518338937508814114889510202062638760636955281858411734244529654882972709354635061236875517895947763622221361656659832468934608405714269827413673382540955365408849522359825763796987277995156428318828812314, 0, 0, 79557946597748861041622585300068233644403690430466074687249193079177870312701809299878743007682162017856761179309435710069116102081979222367537036451827593377754763306426205803841059143745285541481552623743437142643860198347249118549813246969210643160043988475405580449393429738826211284434167584302290649929955244653102021, 8187990346303761638384337372160132797062571499230995391380941470717989834730047857620729865695364595222819295975799655838221168587169208410623660742895841338530753932610850028637473733394765829442792072427533638601801481796983631158723515669459879730051061392622422771376861557472813218319920876508099755524328869399681439, 0, 0, 5790054278831542345081267608734388855816637817238494118548327292642183767422010774031103056740380147586669418067422617042338253485026612219447146825172918550981703334884527675756259164833607223116070864018637082378697332778381017833469926532157273604795160744855348176373226450099522609492464823340299682984402277143, 624730860125110170514284172623470137179470214235298397011533254891856921926931283233049080311585250411507614655507779011357730000669147065624435200779986484021157351056201799882398840181104724825582857733725109751465699165798169830659945991456073355190154499693036823985217085925945799132683679882226935504807216188, 0, 0, 256951147878698854614053367963601511902350850246216870626614996438173825542961265138579953100952530656890263118844483852574048102962483363686269657430828229976111459523552357401171628572919993467266481115832001353872651280563302458882429342313262273741739937771301154211574388947704369222649410092348213101131, 28775133855686339131045224129377212447267405710419436634850418101142527437853450129597157092691492954149971078925744074014065439688491711217260469118731156773553605627097849315038370332758988930299525836663857615760438421232382239815354292963205459476569242672640168943614896643180843542613849567128891538507, 0, 0, 7343934205498403177824209639770012450055247793655116191231088877450003650211660069710900171947970344325540088110286257727084858421296762626667498628500630195189234888923523007192664351219421027052706562822165660634482698974194662755410921532961710716242558001894009500770597117607121231149513391441542, 847582407775902316801987432002841173581071270560406193040372532378808413759394337520504697326089157753020074739208255534089019133573550662552288453981122840441204041080773812016597762836155305284372435749210622590021422943065987825345957576883028562028612572354919838963255294891561273901094293870050, 0, 0, 141226553514703359459176829165252668701719482002729802663576536395392575130982047964160237260867147440529242156493825306196122564649780404607421123911906645932744221972791348154179148636779081360422326221374316359817205386901262137468829221118869010695865187207896817730611280595631879824135420, 16711166276771588009019815026500435358949249359065944461695679696657499050854983853580029662977874524218578860981859803784587064300851267190560822640904643851787298069050226828602335513594600884950494805436878431879620441662499048851307593026227309182972652746722675641353746365594235668348154, 0, 0, 1893939388622049600612422327439617645306394016033975291168773356044943333790988194757221328205303993016495460966845765590990996590907790427360474737950972527332519845021712264183980307638703166559955353998870038719511747064164427123365565450526667731759613004026850123567657206214080310, 228872362518457876628146886152126829532211607221578650940508081195988741375428958579505913119489579922526359473753637199469380612147627767488918146331127804417785921903677015437812867371724590531938088545956905985755181190816784715965771964310025153830279560692017409381249949915711316, 0, 0, 18249305604848243651185277661638059489936483551712384139859208597144743670341859027365086147263287502311421704855164691699802920990652259265472188425278242318762632093139176373678995349496249912417812729300785625872638244756171878794426645046247518818806502203901011640737326615, 2245389185039048863264301092412071795265891799752477864052237481043239710531783710094081455961816768167862005024176958661009193432409611918254901154161285946187002209667624361842395239393160845757192324796892456861530653054613696272660981017984668792547382397205064193913288969, 0, 0, 129579785737572735377142573225081452015264844447847507174714814558372213693646110912490726636523420983309921107183705987376360095916116986497722484697543822572577776830280289347757451775454537871359020905406995127016627843354565199387928384497814631518446293856083568209, 16194053542993474788216005490297236613457508455660978835975422888358616327229318083655140925881285622638270284368472239714403423764987180746012585494644178378107254436796947924044458598942595231306884510744442496652481354853291599656517877361564343196956007425067563457, 0, 0, 692876888275805279433207036566674443190807249860229839415209306109094975266127240101836394340602877376484028191070578772350807614042386447195479754895502361209398481347284271417087607173315330863532754284632846991841129657802179984353945151353266343610695841427, 87781792990274885735670637328765148564815093298659076982669761508331690505103163995662243921349609050371736318745687941929765454746420549423894313654207044928985058998752534046874060699381857843621792547861391248090012354047345758139229478556935988856943471772, 0, 0, 2842949875825637989115545388588969662195671028734151762841003428196036285538553779909407192560208692610836608293144065693697687467550438800329518593169149835226299401338448903396406047833916243694504627938963307762613714292080685948325948098201780706727, 364549981610961205002430576026828467218234632045048245212845191088093103820274554336742009720271248026008370970893092344445180607906403817414567485651010551785907162703501921701912187864611548219318534237854793198567330375434970448868500876769287878620, 0, 0, 9099681782721546506425086366073415390441799293780198631301668857094237684810535183892882532580266453854527633787971400100759319260636635589357158934447431186582360420470674335187329430150885714559519917391987485257912357768386639698751947369319, 1179452129059854060505974014189941338138300321039815711545338462491248572565252389786660570450881145119911574642101298164544186523044472710589989499329973352462957584401781424035224288010882946691319519961101048018488904608084937183254864195154, 0, 0, 23053602740954173820138588479274290680928073386955180669691699354926382263705387792574081913211307264520519929187364822239131369757155860766213888353097085534912474758607383140116161168917023776983784481233625883500615306651513712658989, 3017016458688998147716013571306075845400657780097799576423613449370851671634986289683860741346620020416562739534722194352527833263036349899439593051036629022171062323830367398751216866647399681967417818157198924911374895434952975041231, 0, 0, 46829568058495163171337012108709978094376729794629777284195381553191573131546976266944753889232293512919196248964388779568164911501300800929297732718494096914054133846634972217880530177988026234703445204552117672278403965743624, 6182088827036646524737221329444901566159857259047629529739191587234052806506751687161960572961708762085033886256358169931480488633841918658937544369713545385112000914031413531843439652667452842374782241152956106568284731054853, 0, 0, 77160461810600833949796884157475294546080691370134974362965383747044849199950930832607988095267285221293858810256644051191445770594228347421931358663650482698816992294140990991687554546542413485096460769544666463900722, 10266827970322877770304512048914795680737415575034184887053063720858413677658981097717954041731447304563441673621628498302047206728210548972031019267524971299014385576647427729501443442419289741929350327384535474676259, 0, 0, 104204586482604537672358286151952414456418611829745564428793075626843640511683763970892935262256969337981700783232456956215719341428176771837952662955836374503305562265024414297364949594642219760594300551450505, 13965377009965951424589539207053598114062498506224753109731361108851711331391740603861765603083800094690732070703158645270407308886049121501731324128188926931222347302047094513503984174605597737094991705438898, 0, 0, 116436995023056485863588012633507212535304206316195836242821871100610995758796371240982056785102389187851418446535163841118094575007678801551826289110877116032241994633204385564631113511833584612298330, 15707914665915177043559627863011974403643015248743029850920545803700684468014456569766633778615279245888129373467360615182902869959167670089391589629161910377549883465306233659222114114476559674933751, 0, 0, 108575337704783548418002379907137783030819091978934703651284606148525514930447284672200342801855691896621574286962065658352501548010823044114624871694564684367813825645731311947093152066116493, 14736369925247759487162954955013806976472919362066607412019576271509934973619721078982491077566363878748483467023210745120803363790266249727626675223595085017450572511450632898726976444420135, 0, 0, 85154714435977051613811767795363301885524135028891041056012988483599980882857660583341807085603710386492673753089832497658481704642448029694541932086470036319686610680332966622634963, 11622439533601903991779705029338771959885316212511786263351948839042115112681846933893679200316973367413079529944718293612179236249061095649680087197532515225479861634869520686047153, 0, 0, 56577316204177739333084531696550967784386316849194625187544609669400102004888211996218942027591898523969866141096041143615061361957811868366425484353306813557343141111147253, 7762129298901078214091169552790145319783399283874133631645576483166624199122022814883763387011895387846833063367721318514667695927093782154072525709147219091690513873931491, 0, 0, 32055482347702916145367630948262560054401287659859056996598769634906396392375813396139296091833159881371823222172663866548735706510140548628718989182831597500577356, 4419072766374551081893430391713778661306164679552781434042446919228171873853205356542051500986326178817318853789835508521873467937886493349971253760520799088908320, 0, 0, 15582558879746818536041067410618883544608599494533293540598511581867153957695144464615565897150441166928149459283110630690170830553227260184712438237818986, 2157819836795238490988702135867412796304415053646410292722815122888624170833776726256245965915798563095850860814997727199398494026063028392023299069471968, 0, 0, 6535912481095797480281050940204961570158093579306604109809452629975035636510224333216051903340505247026436568455191817908673013430857244273648917, 908870516356847727049157061744464104881793919445239592190977350696377871435845320438189228459615862120201974446587586633500558111864972223983466, 0, 0, 2377849840213446130450976070134434386201829349051360115797311964559806724097272150504535067425087439730722471164531059704053620327366772, 331958674040388356121061087640387314045869977480435858811956811039528641294000966376494833372240318062240038235394191460261567619524805, 0, 0, 754043501558850987080391791907295370796905658892677356737954182725969416699897902663987181013630257526902153057560202757811220, 105656256206497134821431286122717722476306860167805504862640883525536967500417380946250281408347681812689431904756478626827520, 0, 0, 209374648155110463048523052431860958975498815879330821519755476550590090813470512509266761067100603900958187379752291, 29439278468375859699309848269013611442972318139528342565249664400504043650436945947640071608954526783699905232783419, 0, 0, 0]

def litN : List ℕ := [0, 0, 117390296367552627681687499582219595313622666961878337177277246159877546520711013772543939286853832552416286283907742845972924711679343590736947337220453040797329409757722314250938592054205661499994421405375646751953573873545852392809794923211771108906116431669818609236875524002951559399946279334881007975403797481666656431083836393777551635174871905226596, 2594895269155356417894509804213179296208876583214079668471082419524127828902896173833774073054718571157403024786597220381912032107629343446329995220077509727144142956641829258428077964729223199373442784351347976681759030982988608158801808112406859836868125448456102005376304884588201283516173679301343055940753205889858121577845823116397646972040399417233, 0, 0, 1617480935399479548083216208970177404563804383844223120277739833552104642315793289414461244582972780980162674767247338596408243932971555207464552155264178802873255756141456049533435185932066544036519254373011005731282708795550214848018558796458486399169373231782112671363474481963067121361693663675057980260744564066174168197253036730841485273022375238, 84676110504963267463181814401939417935387448027925431358484513477243542035840680842577449025063626843678011119205500282445471285825064672408940107627954452193160277177831800843688343449391105676833220110104573643845665658139615508583349818293888814829774076602468464673737840090197469604535004203392040622216330166686484196896116889533809270877593817, 0, 0, 4369827413750707205279379839130700021455179272229575737513585723762097812296519467530711836614934052972707602765391473720892747696037135000570634112695480368747629115257670348221765215970507526226379776880901265675893931537198358622197222599553804846753114399434403950097759913664341695640670319186679252942580579455270544892390461274774914825920, 310582655584864638798022079717015312864271098788822322282006786106362808951166389618412904215217022018594885256521203331213258729126365790179401970239915943570297594285998227797027396688901108861263667097111463278443771879133671138510121671465264406207307528075177756721769791702316826056559739603829201576819136338118510980865199240604550557257, 0, 0, 3791794580794191982025605663733706872818502668510541123851711308211269674581274368158297414722578835106502763089923290612825577238487517822166303789744412191472776128996173648949318892280786625933330736806070612116775406226209648405031444489445796956284874887372862157134467437579859912542232297769209377820332693416428849721332873879442329, 317630359553350947705202775028842966322316800044386310329582912403501805191089364141111681642267489832532585193268760576368870366186982584825579732219697238309252650961132566180517777962296081265464136039862340558777802857834853805802632985996187548320669946911683167426870014611302448491576512123469845624827706467469519351966998402369449, 0, 0, 1365962844778962076763271143808202714703987744419371597314594408428563979362164887383566804980097705132914532605541009001171481129736200514154602475006319218446489816620296175371007104831998757057064979771008292299361047747665888012220048826759864781696082592789355030553715068389521272430305273593814407479095291921278999998954426956, 127004883507070035404467248366453669236256154185113205841676695411346809090021994716534651139368116418716019415561594474721154861713786307691483665633015915758264780426982442286229373373071402788863099507539540777438161130419145216032871535295676261814306205684155140949624720748335694943718794381201866578334514445282726283942799648, 0, 0, 239842974417710732542045936621841613785817246093702370765940489774246183667269754473703201543328192372836163751809040042011714914084115474893366655310474110262343529674132271595243722420334229918046526548421188447212224102851033848299506901019708699127238582345956986970133916690467781948464972788211559841647166641696145484767, 23983106745882567632722902532926861105462574077999684646942350501636712061686284742241747466710191714872652361837208284984269322815434720874477788526998708872903651144555988974995978271535557398444586357676047617245887658486707256931178710907550279924843199728557875215753471272048824722926917137468085895036481253606456262258, 0, 0, 22922119435004931151734094232543777588184960524985562107731219403234664664109268272948213008925924738244967647164703558474583495621542942553256056558832555139929424915214084396855614536497080822295847201542604761427527253019427464118258902837310009785670001719706954790057045846658636182581761374464834770272364486089106, 2419131399094319620952216511065730897144895450768567520694532546593368428641303429413980840157071800299401590853876368866369670539421289568754679722445896336142485062143823391147659363306157466810100890366743466264523745431372610812384941792900516617808320098978065453583358418670069215315772582263166693213404136610540, 0, 0, 1292725347188662472843159838250590283879021646251828373941951463685713367929089085261005906631503886174051185494202019198091918277567518981485939339701881122740816661738803296067852225008935027547313964106800624411373684916444076746491762215187197909269849176757622043302563934929172266820644979926221760133141609, 142247597987830680179643745349969249474966636558137892390473044811433904646851669240119869825507274227510694662589275691608938127517967689753475487163646742000795805494326251766702330570871170706441487109459020398787175067103889855964629845591126100451253298746053822899554230879672899454972951188482126748601362, 0, 0, 45760962885493094100281357035619587806609328494853757291820131281198748011722826028802798445634895628531825993978366031199447579998486352946053556464695050302429301285244048502487018096755227429815666087875532876345897359705061393834052000815993983449808733514230851925139125819560848575011881496184175862, 5206303840295864104868839408890595421048494497343047688104421726939068352417455439098954336524297627876531521248429102747305219836017048825335931791888742683355606059208575620136515763306845693921788489053358360481825778908709110141019571602041081445924728755109681198698958270762121359133409328408715743, 0, 0, 1067561206758857747939360068176303819738608489420262439573736416147264021651374846967347310943657199094904775494392621573603381783032421896030209079859961593466394130765676296608640955878210751713617870322271301327810456088202654497746378014026322010115557046313172377674952555536977660916635614626, 124826430331596557220709770790233908853482032414927576762888750580060925750247939995258512430950702689228292360768324092975325566252455003578398711743467706616218106896514548459171360012166844131359041110401901217044519062531946330002141941643579298377375641550961251235047946525610634328852050115, 0, 0, 17074396087328346247578987221796418243144866707482445801393723341805315604249510325642733552366909914495833721581726727223899098846700003174283855541456962284247930694972134904065975417480651682496010390223446863976046971788558727174693815057873960172521907221270420413387172000421333783339, 2042630555095250562936351118942646122045806520059626058399993911509223894452707734219510999227769770185850324622835735964400775150331326977328209286034533935874968110510771583935509942940297479884214379190963940234006970555438788096752108641256812723100191316012923599797852972290857621654, 0, 0, 193430602318388348106550951776630894078003191830911760720347207437050528337853053615112771822314260315936752424838322605415120454752266177485982000207633128461333024036604386380294299770583714139982088469357320913725632163884492922351125276018416379479286371087413841156817401401838, 23594304741985296717343564781724407016659434771697441490274584440858262784774218872223833448670131483001501754316322436699278755601926040731659274767834570473411460220715812564354019113765537827581750140777258037728146306133811846330970909099243980890499406988326506056124158137381, 0, 0, 1595307360733935305931246433378402230373641594679956513208915565664930653944960864006978941517165744982702442792110800363941450580978556925793567974711186503118974281666931159156837745719088643413002842433958416597565230916417386804076863305375682347180529927103035326672088, 197875847758751110777176915551832880540277310436878614093736786397919907743083315313042597170113468446603094037176914728105872218211728386276757677935224634453470531757317857583744945356961313172580843678440539639880252288996799762994371673106409991734587312001479850395042, 0, 0, 9805201386056796947515178031009889092235921940065615615222841305449408727555433505839376712701887405794875063761465708551669614745015623914203190334891872076796389035697633113998952308255039745689352572512503253545905329499898048407142116513038397700740301951023800, 1234055642960774477034452689614526561399096967006351735538864643542237098981011961455925293282118651025160826018219435246577741350206280607813537467308591777806341525459796755539401599678002556818045654876536964069688217353993270484290985499225233603218366194975622, 0, 0, 45826848587481243328110400893196445559648199022902992742184975236367625054510736952808899561645957149389791736732433003142921997191095320794997344939232391765274796628820872993516582388716615782765089652220910678443022374334372905383086399119499856413731007, 5842065400593254438309575211363998412525888927657623231162906326763412373743249503111801542284646041361276173888944284431928818345803483239258391308131529508708159863855933505863697747967761589186660771745639669138374353560998471684033849193002422611480044, 0, 0, 165755289572509390124045852917558650937057964613560854937636170181813979487105662269908562073041119974089140675366799225923544749923439248814744019115569609502662733417939684520400748688141960292121842354314462329279479117416104030606636380374699567, 21372425192026507642122300795443004235092783719251145058092224073285942549421990897660615891335135279047041722970409380520282676284762995911462065620388525688702988581925314042952970530949928843098969573987692497395703600318460090903335774631879868, 0, 0, 471204872131152258513261370507585354066011801507158776107861805331366008748541947530317747374143962745694863456200536676115663851059853388218783194966326394882028999579682244358793871543785982830262692470619676516078552066569133180317875342, 61377827516768687964439442737559102205087309810620498383700469588070535135424788234742443938796698311618105168341280131238097448053160224360927512720929195647120405563191675830989759334151452298042369089003009732950290434488015692765255891, 0, 0, 1067318848456483615267190963571009230914811375570628605620664557633329755241166084722557117405792181170157228480319531162747658722370248689277148803375208666636686521671996301733546855385262278703166367877317126010073660761495568171, 140303424223211236128037180268150068431131057097422153439226144047985482231383967528274834957049035892291367414308194135263583299978298498844226927425020139335561479105535981752833402683316717002499207774080188840681993565761895464, 0, 0, 1949966918636400674304274678060727798756008662269665965405558864817268272967941254491326714076338454950870179580503615724517663241365921093828005974865037776689352917055881078461104202713776181563825205354313550575190833387, 258461606322712447842796006364906296420450170448739436819090130284994589175379870692396586930861292694452405718431169092519676628662321968402051245459425811708792695651678966294518681068027548960389602670969839088438787045, 0, 0, 2905182452871191252865115166055448331127987631014668732112952215438437751194897620579118845624998622191032332012527845203530994934258921773004684768327712200896243443416953486806996821555832242984953970413886786811, 387982536277068972383381816648177445087702344632331078943734944532127841331116224091718813880078441294035128662183985716409001496307971812936057147471979375800494823923723256492415251399495964643385298209264428909, 0, 0, 3564790949666632826703041067825427527201128659325099655802372746152492269413415116371607575221596660604460454067033939978844078782665656948830862996443578211705088422968043501024397277480340787818045209378, 479359569879068514005376157990832325390163419873678658445486942528333881029584903000558216024224110882308432536203575831930305185429551190844660698383777019459130836952595528898018112721185199444549368645, 0, 0, 3635063051152908125745888629758522048300001959127866103517634610123030052304342110868576901058678669511258747145776833783329324452645469734578600237854520462808711795073192001690865356388050917256, 491906204780121406640127921049826833147578591836961821507171144635359158242246282699483406095831374375772239542915147669627771095220509719118542204338208653954245544748456065172778265615516411269, 0, 0, 3105733288508079437976026069706920019644509398698037288283858677602780553939118588197861990602567117232633293433795713957522357137577164393263362760396408411352194962145955108936937039431, 422728857293238448064812108992214266871209208266753373118977403717296082399249669325869884241023754379005714208761971972413278539872935160302106003030360495065947382010992457393048685780, 0, 0, 2239990343246203165483330554017733211695988796453051986882060430823525537148022102659567396716860462699021861128740108548859546231028757296354078662407902107608838624992877409983, 306535532048275228760003893481426093827723373214469172172259118558434372074262036428158557607319026462223349882817504729599111727012321542217470506041456644252666624355111461363, 0, 0, 1373246657797908937615139592217944574409850314783046332531607380172312308335591130192828557611873123011762853740094260760511617781691357625573051413369503257776048604426, 188864821279703198423049897550305410121004798740782068337517060285911887300133578125792943553224293474811024691375245395833118277484289362021841897470272655211405062242, 0, 0, 720158769815250288271012954194992656115298592564732601521029084454157871676548121398246858558892248421380159767314706833395398744209187932090748394599775885686, 99505653777188750077703975118277062321400291383763505077556494753450229095213071452704035936861713391955155929823052350092153869295751964255181088976888768040, 0, 0, 324963641038270443986672441491031357136945425704262965421418969076008906674998926837105137768807001442585607224326985063851729436951674501494762852355, 45095796444221316018751277826848854594979895554454207835536588835728161813817539380927537063049004004679185180349238723503707743504480113817426280726, 0, 0, 126862368348269567886502976332723722785267131825276673487352204376871035030722396005529666788559493286226734677188702661878822979424726656119, 17676416714699616618225248344376926729399080139157585583889065415160992473155253191273831895969750824191162830810723492084807375722650136070, 0, 0, 43064725353035622913766620074887929354982466488335713217534560803147031695597785384851580265145725635839617433000933736395434195531, 6023283860315307528956461619033691463614046376880404500193662198581292385602002100866662712139474768334413668023245447104817595401, 0, 0, 12771797938720323259344608988937281547363957838024118727063304059564122811242653675260958393935055707567996999402700738731, 1792727574239365597411299308498490006059915139626664593502478532066552064468880395202407431563475360123174110654355011483, 0, 0, 3323842970243814501614611966407302162066156704953151731351700845716132963738033068151967922024652085464205353224, 468125996477027849365630418206524381961492231321942342963542085494606672350596675589726422776556525309517418837, 354290104471100194029698256037611363981010542579354425856484920576412456195162375421932151745972815254911672782]

theorem certE : psP (mkE 62 2) = litP ∧ psN (mkE 62 2) = litN := by
  constructor <;> decide +kernel

theorem certF : chkF [7, 5, 2, 1, 1, 1, 2, 3, 4, 2, 1, 1, 2, 3, 4, 2, 1, 1, 2, 3, 4, 2, 1, 2, 3, 3, 3, 2, 2, 3, 3, 3, 1] litP litN = true := by
  decide +kernel

theorem hor_am (a p : ℕ) (l : List ℕ) (v : ℕ) : hor (am a p l) v = p + (a+v)*hor l v := by
  induction l generalizing p with
  | nil => simp [am, hor]
  | cons s l ih => simp only [am, hor, ih, Nat.add_eq, Nat.mul_eq]; ring

theorem hor_shr (a : ℕ) (l : List ℕ) (v : ℕ) : hor (shr a l) v = hor l (a+v) := by
  induction l with
  | nil => simp [shr, hor]
  | cons s l ih => simp only [shr, hor, hor_am, ih, Nat.add_eq, Nat.mul_eq]

theorem am_len (a p : ℕ) (l : List ℕ) : (am a p l).length = l.length + 1 := by
  induction l generalizing p with
  | nil => simp [am]
  | cons s l ih => simp [am, ih]

theorem shr_len (a : ℕ) (l : List ℕ) : (shr a l).length = l.length := by
  induction l with
  | nil => simp [shr]
  | cons s l ih => simp [shr, am_len, ih]

theorem digs_hor (l : List ℕ) (h : hor l 1 < bX) : digs l.length (hor l bX) = l := by
  induction l with
  | nil => simp [digs]
  | cons c l ih =>
    simp only [hor, Nat.add_eq, Nat.mul_eq, one_mul] at h
    have hc : c < bX := by omega
    have hl : hor l 1 < bX := by omega
    have hX : 0 < bX := by omega
    have h1 : (c + bX * hor l bX) % bX = c := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have h2 : (c + bX * hor l bX) / bX = hor l bX := by
      rw [Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt hc, zero_add]
    show ((c + bX * hor l bX) % bX) :: digs l.length ((c + bX * hor l bX) / bX) = c :: l
    rw [h1, h2, ih hl]

theorem fshr_eq (a : ℕ) (l : List ℕ) (hl : l.length = 125) (h : hor l (a+1) < bX) : fshr a l = shr a l := by
  have h1 := digs_hor (shr a l) (by rw [hor_shr]; exact h)
  rw [shr_len, hl, hor_shr] at h1
  exact h1

theorem an_t {a b : Bool} (h : an a b = true) : a = true ∧ b = true := by
  cases a
  · exact absurd h (by simp [an])
  · exact ⟨rfl, h⟩

theorem sml_lt {p : List ℕ} {w : ℕ} (h : sml p w = true) : hor p (w+1) < bX :=
  Nat.le_of_ble_eq_true h

theorem chk_cons {w : ℕ} {ws p q : List ℕ} (h1 : okp w p q = true) (h2 : chk ws (shr w p) (shr w q) = true) :
    chk (w::ws) p q = true := by
  simp only [chk, h1, h2]

theorem chkF_chk (ws : List ℕ) : ∀ (p q : List ℕ), p.length = 125 → q.length = 125 → chkF ws p q = true → chk ws p q = true := by
  induction ws with
  | nil => intro p q _ _ _; rfl
  | cons w ws ih =>
    intro p q hp hq h
    have a1 := an_t h
    have a2 := an_t a1.2
    have a3 := an_t a2.2
    have h4 := a3.2
    rw [fshr_eq w p hp (sml_lt a2.1), fshr_eq w q hq (sml_lt a3.1)] at h4
    exact chk_cons a1.1 (ih _ _ ((shr_len w p).trans hp) ((shr_len w q).trans hq) h4)

theorem cert : chk [7, 5, 2, 1, 1, 1, 2, 3, 4, 2, 1, 1, 2, 3, 4, 2, 1, 1, 2, 3, 4, 2, 1, 2, 3, 3, 3, 2, 2, 3, 3, 3, 1] (psP (mkE 62 2)) (psN (mkE 62 2)) = true := by
  rw [certE.1, certE.2]
  exact chkF_chk _ _ _ (by decide +kernel) (by decide +kernel) certF

noncomputable def f128 : ℝ := ((Nat.factorial 128 : ℕ) : ℝ)

theorem f128_pos : 0 < f128 := by unfold f128; positivity

theorem f128_eq : f128 = 128*((2*63+1).factorial : ℝ) := by
  unfold f128
  rw [show 128 = 2*63+1+1 by norm_num, Nat.factorial_succ]
  push_cast
  norm_num only []

theorem comb {y p SS SE SC SU S Se Sc Su G r T : ℝ} (hy : 0 ≤ y) (hy2 : y ≤ 40) (hp : 0 ≤ p) (hp2 : p ≤ 4)
    (a : y/2*(p/4*SS+1/4*SE) - (y/2+p)/4*(1-SC)+1/2*(SS-SU) = G + r)
    (h1 : |S-SS| ≤ T) (h2 : |Se-SE| ≤ T) (h3 : |Sc-SC| ≤ T) (h4 : |Su-SU| ≤ T) (h5 : |r| ≤ T) :
    |(y/2*(p/4*S+1/4*Se) - (y/2+p)/4*(1-Sc)+1/2*(S-Su)) - G| ≤ 33*T := by
  have hT : 0 ≤ T := (abs_nonneg _).trans h1
  have hb : ∀ c C d : ℝ, 0 ≤ c → c ≤ C → |d| ≤ T → |c*d| ≤ C*T := by
    intro c C d h0 h1 h2
    have hC := h0.trans h1
    rw [abs_mul, abs_of_nonneg h0]
    gcongr
  have e : (y/2*(p/4*S+1/4*Se) - (y/2+p)/4*(1-Sc)+1/2*(S-Su)) - G =
    y*p/8*(S-SS) + y/8*(Se-SE) + (y/2+p)/4*(Sc-SC) + 1/2*(S-SS) - 1/2*(Su-SU) + r := by
    linear_combination a
  rw [e]
  have b1 := abs_le.1 (hb (y*p/8) 20 _ (by positivity) (by nlinarith) h1)
  have b2 := abs_le.1 (hb (y/8) 5 _ (by positivity) (by linarith) h2)
  have b3 := abs_le.1 (hb ((y/2+p)/4) 6 _ (by positivity) (by linarith) h3)
  have b4 := abs_le.1 (hb (1/2) (1/2) _ (by norm_num) le_rfl h1)
  have b5 := abs_le.1 (hb (1/2) (1/2) _ (by norm_num) le_rfl h4)
  have b6 := abs_le.1 h5
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2]

noncomputable def evL : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c::l, v => c + v * evL l v

noncomputable def evN : List ℕ → ℝ → ℝ
  | [], _ => 0
  | c::l, v => c + v * evN l v

theorem ev_ps (l : List ℤ) (h : ℝ) : evL l h = evN (psP l) h - evN (psN l) h := by
  induction l with
  | nil => simp [evL, evN, psP, psN]
  | cons c l ih =>
    simp only [psP, psN] at ih
    simp only [evL, evN, psP, psN, List.map_cons, ih]
    have : (c:ℝ) = ((Int.toNat c : ℕ) : ℝ) - ((Int.toNat (-c) : ℕ) : ℝ) := by
      have h : c = ((Int.toNat c : ℕ) : ℤ) - ((Int.toNat (-c) : ℕ) : ℤ) := by omega
      exact_mod_cast h
    rw [this]; ring

theorem ev_am (a : ℕ) (p : ℕ) (l : List ℕ) (h : ℝ) : evN (am a p l) h = p + (a+h)*evN l h := by
  induction l generalizing p with
  | nil => simp [am, evN]
  | cons s l ih => simp only [am, evN, ih, Nat.add_eq, Nat.mul_eq]; push_cast; ring

theorem ev_shr (a : ℕ) (l : List ℕ) (h : ℝ) : evN (shr a l) h = evN l (a+h) := by
  induction l with
  | nil => simp [shr, evN]
  | cons s l ih => simp only [shr, evN, ev_am, ih]

theorem nb_ev (w : ℕ) (l m : List ℕ) (h : ℝ) (h0 : 0 ≤ h) (hw : h ≤ w) : evN m h - evN l h ≤ (nb w l m : ℝ) := by
  have hN : ∀ l : List ℕ, 0 ≤ evN l h := by
    intro l
    induction l with
    | nil => simp [evN]
    | cons c l ih => simp only [evN]; positivity
  induction m generalizing l with
  | nil => simp only [nb, evN]; have := hN l; push_cast; linarith
  | cons d m ih =>
    cases l with
    | nil =>
      have h1 := ih []
      simp only [nb, evN, Nat.add_eq, Nat.mul_eq] at h1 ⊢
      push_cast
      have h2 : h * evN m h ≤ w * nb w [] m := by
        apply mul_le_mul hw (by linarith) (hN m) (h0.trans hw)
      linarith
    | cons c l =>
      have h1 := ih l
      simp only [nb, evN, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast
      have h2 : h * (evN m h - evN l h) ≤ w * nb w l m := by
        calc _ ≤ h * (nb w l m : ℝ) := mul_le_mul_of_nonneg_left h1 h0
          _ ≤ _ := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
      have h3 : (d:ℝ) - c ≤ ((d - c : ℕ) : ℝ) := by
        have : d ≤ (d - c) + c := by omega
        have : (d:ℝ) ≤ ((d - c : ℕ) : ℝ) + c := by exact_mod_cast this
        linarith
      linarith

theorem okp_ev (w : ℕ) (l m : List ℕ) (h : ℝ) (h0 : 0 ≤ h) (hw : h ≤ w) (hk : okp w l m = true) : evN m h < evN l h := by
  cases l with
  | nil => simp [okp] at hk
  | cons c l =>
    cases m with
    | nil => simp [okp] at hk
    | cons d m =>
      simp only [okp, Nat.add_eq, Nat.mul_eq] at hk
      have hk1 := Nat.le_of_ble_eq_true hk
      have hk2 : d + w * nb w l m < c := hk1
      have hk' : (d:ℝ) + w * nb w l m < c := by exact_mod_cast hk2
      simp only [evN]
      have h2 : h * (evN m h - evN l h) ≤ w * nb w l m := by
        calc _ ≤ h * (nb w l m : ℝ) := mul_le_mul_of_nonneg_left (nb_ev w l m h h0 hw) h0
          _ ≤ _ := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
      linarith

theorem chk_ev (ws : List ℕ) (p q : List ℕ) (h : ℝ) (h0 : 0 ≤ h) (hw : h < (ws.sum : ℕ)) (hk : chk ws p q = true) : evN q h < evN p h := by
  induction ws generalizing p q h with
  | nil => simp at hw; linarith
  | cons w ws ih =>
    simp only [chk] at hk
    cases hh : okp w p q with
    | false => rw [hh] at hk; simp at hk
    | true =>
      rw [hh] at hk
      by_cases hc : h ≤ w
      · exact okp_ev w p q h h0 hc hh
      · push Not at hc
        have := ih (shr w p) (shr w q) (h - w) (by linarith) (by rw [List.sum_cons] at hw; push_cast at hw ⊢; linarith) hk
        rw [ev_shr, ev_shr] at this
        simpa using this

theorem piq_le (r : ℚ) : ((piq r : ℚ) : ℝ) ≤ Real.pi * r := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  unfold piq
  split_ifs with h
  · have h' : (0:ℝ) ≤ r := by exact_mod_cast h
    push_cast
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ h'
    norm_num at h1 ⊢; linarith
  · have h' : (r:ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
    push_cast
    rw [mul_comm]
    apply mul_le_mul_of_nonpos_right _ h'
    norm_num at h2 ⊢; linarith

noncomputable def gt (y : ℝ) (k : ℕ) : ℝ := Real.pi * (Ac k : ℝ) * y^(2*k) + (Bc k : ℝ) * y^(2*k+1)

theorem fl_le (q : ℚ) (r : ℝ) (y : ℝ) (hy : 0 ≤ y) (n : ℕ) (hq : (q:ℝ) ≤ r) :
    (⌊2^1200*q/2^n⌋ : ℝ) * (2*y)^n ≤ 2^1200*(r*y^n) := by
  have h : ((⌊2^1200*q/2^n⌋ : ℤ) : ℚ) ≤ 2^1200*q/2^n := Int.floor_le _
  have h' : ((⌊2^1200*q/2^n⌋ : ℤ) : ℝ) ≤ 2^1200*(q:ℝ)/2^n := by exact_mod_cast h
  have hP : (0:ℝ) ≤ 2^1200 := by positivity
  generalize ⌊2^1200*q/2^n⌋ = c at *
  generalize (2:ℝ)^1200 = P at *
  rw [le_div_iff₀ (by positivity)] at h'
  calc (c:ℝ)*(2*y)^n = (c*2^n)*y^n := by rw [mul_pow]; ring
    _ ≤ (P*q)*y^n := by gcongr
    _ ≤ (P*r)*y^n := by gcongr
    _ = _ := by ring

theorem mkE_ev (y : ℝ) (hy : 0 ≤ y) (n k : ℕ) : evL (mkE n k) (2*y) * (2*y)^(2*k) ≤
    2^1200*(∑ i ∈ Finset.range n, gt y (k+i) - 2700/f128*y^(2*(k+n))) := by
  induction n generalizing k with
  | zero =>
    have h := fl_le (-2700/(Nat.factorial 128 : ℚ)) (-2700/f128) y hy (2*k) (by unfold f128; push_cast; exact le_rfl)
    simp only [mkE, evL, mul_zero, add_zero, Finset.range_zero, Finset.sum_empty]
    refine h.trans (le_of_eq ?_)
    ring
  | succ n ih =>
    have h1 := fl_le (piq (Ac k)) (Real.pi * Ac k) y hy (2*k) (piq_le _)
    have h2 := fl_le (Bc k) (Bc k) y hy (2*k+1) le_rfl
    have h3 := ih (k+1)
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range n, gt y (k+(i+1)) = ∑ i ∈ Finset.range n, gt y (k+1+i) := by
      apply Finset.sum_congr rfl; intro i _; congr 1; ring
    rw [e, show k+(n+1) = k+1+n by ring, add_zero]
    simp only [mkE, evL]
    have e2 : (2*y)^(2*(k+1)) = (2*y)^(2*k)*(2*y)*(2*y) := by ring
    have e3 : (2*y)^(2*k+1) = (2*y)^(2*k)*(2*y) := by ring
    rw [e2] at h3
    rw [e3] at h2
    have e4 : gt y k = Real.pi * (Ac k : ℝ) * y^(2*k) + (Bc k : ℝ) * y^(2*k+1) := rfl
    rw [e4]
    generalize (2:ℝ)^1200 = P at *
    linarith

theorem tail_step {y : ℝ} (hy : 0 ≤ y) (hy2 : y ≤ 40) (n : ℕ) :
    y^2/((2*((n:ℝ)+64)+1)*(2*(n+64)+2)) ≤ 1/2 := by
  rw [div_le_iff₀ (by positivity)]
  have : (0:ℝ) ≤ n := by positivity
  nlinarith

theorem tail_fac (y : ℝ) (n : ℕ) : y^(2*(n+1+64))/((2*(n+1+64)).factorial : ℝ) =
    y^(2*(n+64))/((2*(n+64)).factorial : ℝ) * (y^2/((2*(n+64)+1)*(2*(n+64)+2))) := by
  rw [show 2*(n+1+64) = 2*(n+64)+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem tail_pow {y Z : ℝ} (hy : 0 ≤ y) (hy2 : y ≤ 40) (hZ0 : 0 ≤ Z)
    (hZ : y^(2*(0+64))/((2*(0+64)).factorial : ℝ) ≤ Z) (n : ℕ) :
    y^(2*(n+64))/((2*(n+64)).factorial : ℝ) ≤ Z/2^n := by
  induction n with
  | zero => rw [pow_zero, div_one]; exact hZ
  | succ n ih =>
    clear hZ
    rw [tail_fac, pow_succ (2:ℝ) n]
    have h2 := tail_step hy hy2 n
    calc _ ≤ Z/2^n * (1/2) := mul_le_mul ih h2 (by positivity) (by positivity)
      _ = _ := by field_simp

theorem tail_gen {f : ℕ → ℝ} {a C y Z : ℝ} (hf : HasSum f a) (hC : 0 ≤ C)
    (hp : ∀ n : ℕ, y^(2*(n+64))/((2*(n+64)).factorial : ℝ) ≤ Z/2^n)
    (hb : ∀ k, |f k| ≤ C*(y^(2*k)/((2*k).factorial : ℝ))) :
    |a - ∑ k ∈ Finset.range 64, f k| ≤ 2*C*Z := by
  have h1 := (hasSum_nat_add_iff' 64).2 hf
  have h2 := tsum_of_norm_bounded (hasSum_geometric_two' (2*C*Z)) (f := fun n => f (n+64)) (by
    intro n
    rw [Real.norm_eq_abs]
    refine (hb _).trans ?_
    calc _ ≤ C*(Z/2^n) := mul_le_mul_of_nonneg_left (hp n) hC
      _ = _ := by ring)
  rw [h1.tsum_eq] at h2
  exact h2

theorem tail_bd {f : ℕ → ℝ} {a C y : ℝ} (hf : HasSum f a) (hC : 0 ≤ C) (hy : 0 ≤ y) (hy2 : y ≤ 40)
    (hb : ∀ k, |f k| ≤ C*(y^(2*k)/((2*k).factorial : ℝ))) :
    |a - ∑ k ∈ Finset.range 64, f k| ≤ 2*C*(y^128/f128) := by
  apply tail_gen hf hC _ hb
  apply tail_pow hy hy2 (div_nonneg (pow_nonneg hy _) f128_pos.le)
  rw [show 2*(0+64) = 128 by norm_num, f128]

theorem alg (y : ℝ) (n : ℕ) :
    (y/2)*(Real.pi/4*(∑ k ∈ Finset.range (n+1), (-1)^k*y^(2*k+1)/((2*k+1)*((2*k+1).factorial : ℝ)))
      + 1/4*(∑ k ∈ Finset.range (n+1), (-1)^k*y^(2*k)/(2*k*((2*k).factorial : ℝ)) * (cW k : ℝ)))
    - (y/2+Real.pi)/4*(1 - ∑ k ∈ Finset.range (n+1), (-1)^k*y^(2*k)/((2*k).factorial : ℝ))
    + 1/2*((∑ k ∈ Finset.range (n+1), (-1)^k*y^(2*k+1)/((2*k+1)*((2*k+1).factorial : ℝ)))
      - ∑ k ∈ Finset.range (n+1), (-1)^k*y^(2*k+1)/((2*k+1).factorial : ℝ) * (hU k : ℝ))
    = ∑ k ∈ Finset.range (n+1), gt y k + Real.pi*((-1)^n/((2*n+1)*((2*n+1).factorial : ℝ))/8)*y^(2*(n+1)) := by
  induction n with
  | zero =>
    simp [gt, Ac, Bc, cW, hU]
    ring
  | succ n ih =>
    have e : gt y (n+1) = Real.pi * (Ac (n+1) : ℝ) * y^(2*(n+1)) + (Bc (n+1) : ℝ) * y^(2*(n+1)+1) := rfl
    simp only [Finset.sum_range_succ _ (n+1)]
    rw [e]
    have h : ∀ a b c d g a' b' c' d' g' r r' : ℝ,
      (y/2)*(Real.pi/4*a + 1/4*b) - (y/2+Real.pi)/4*(1-c) + 1/2*(a-d) = g + r →
      (y/2)*(Real.pi/4*a' + 1/4*b') + (y/2+Real.pi)/4*c' + 1/2*(a'-d') + r = g' + r' →
      (y/2)*(Real.pi/4*(a+a') + 1/4*(b+b')) - (y/2+Real.pi)/4*(1-(c+c')) + 1/2*((a+a')-(d+d')) = g + g' + r' := by
      intros a b c d g a' b' c' d' g' r r' h1 h2
      linear_combination h1 + h2
    apply h _ _ _ _ _ _ _ _ _ _ _ _ ih
    simp only [Ac, Bc]
    generalize cW (n+1) = u
    generalize hU (n+1) = v
    push_cast
    generalize ((2*(n+1)).factorial : ℝ) = f1
    generalize ((2*(n+1)+1).factorial : ℝ) = f2
    generalize ((2*n+1).factorial : ℝ) = f3
    ring

theorem F_err {x y : ℝ} (hx : 0 < x) (hy : y = 2*x) (hx2 : x ≤ 20) :
    |F x - ∑ k ∈ Finset.range 64, gt y k| ≤ 2700/f128*y^128 := by
  have hy0 : 0 < y := by linarith
  have hy2 : y ≤ 40 := by linarith
  have hpk : ∀ k : ℕ, 0 ≤ y^(2*k)/((2*k).factorial : ℝ) := fun k => by positivity
  have t1 := tail_bd (Real.hasSum_cos y) (C := 40) (by norm_num) hy0.le hy2 (by
    intro k
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
    linarith [hpk k])
  have hyk : ∀ k : ℕ, y*(y^(2*k)/((2*k).factorial : ℝ)) ≤ 40*(y^(2*k)/((2*k).factorial : ℝ)) := fun k =>
    mul_le_mul_of_nonneg_right hy2 (hpk k)
  have t2 := tail_bd (Si_hs hy0.le) (C := 40) (by norm_num) hy0.le hy2 (by
    intro k
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
    refine le_trans ?_ (hyk k)
    rw [fact_succ, pow_succ, ← mul_div_assoc, mul_comm y]
    have hk : (0:ℝ) ≤ k := by positivity
    have hf : (0:ℝ) < ((2*k).factorial : ℝ) := by positivity
    apply div_le_div_of_nonneg_left (by positivity) hf
    have : (1:ℝ) ≤ (2*k+1)*(2*k+1) := by nlinarith
    nlinarith)
  have t3 := tail_bd (U_hs hy0.le) (C := 40) (by norm_num) hy0.le hy2 (by
    intro k
    have h1 : ((hU k : ℚ):ℝ) ≤ 2*k+1 := by exact_mod_cast hU_le k
    have h2 : (0:ℝ) ≤ hU k := by exact_mod_cast hU_nonneg k
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h2, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
    refine le_trans ?_ (hyk k)
    calc _ ≤ y^(2*k+1)/((2*k+1).factorial : ℝ) * (2*k+1) := by gcongr
      _ = _ := by rw [fact_succ]; field_simp; ring)
  have t4 := tail_bd (E_hs hy0) (C := 40) (by norm_num) hy0.le hy2 (by
    intro k
    have h1 : ((cW k : ℚ):ℝ) ≤ 2*k := by exact_mod_cast cW_le k
    have h2 : (0:ℝ) ≤ cW k := by exact_mod_cast cW_nonneg k
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h2, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    rcases k with _ | k
    · simp
    · calc _ ≤ y^(2*(k+1))/(2*(k+1:ℕ)*((2*(k+1)).factorial : ℝ)) * (2*(k+1:ℕ)) := by gcongr
        _ = 1*(y^(2*(k+1))/((2*(k+1)).factorial : ℝ)) := by field_simp
        _ ≤ _ := by linarith [hpk (k+1)])
  have a := alg y 63
  have hf0 := f128_pos
  have hr : |Real.pi*((-1)^63/((2*((63:ℕ):ℝ)+1)*((2*63+1).factorial : ℝ))/8)*y^(2*(63+1))| ≤ 2*40*(y^128/f128) := by
    rw [f128_eq]
    have hg : (0:ℝ) < ((2*63+1).factorial : ℝ) := by positivity
    generalize ((2*63+1).factorial : ℝ) = g at *
    rw [show 2*(63+1) = 128 by norm_num]
    have hY : 0 ≤ y^128 := by positivity
    generalize y^128 = Y at *
    have e : Real.pi*((-1)^63/((2*((63:ℕ):ℝ)+1)*g)/8)*Y = -(Real.pi/1016*(Y/g)) := by
      push_cast; ring
    have e2 : 2*40*(Y/(128*g)) = 5/8*(Y/g) := by ring
    rw [e, e2, abs_neg, abs_of_nonneg (by positivity)]
    have := Real.pi_lt_four
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [F_E hx hy]
  refine (comb hy0.le hy2 Real.pi_pos.le Real.pi_lt_four.le a t2 t4 t1 t3 hr).trans ?_
  have : 0 ≤ y^128/f128 := div_nonneg (pow_nonneg hy0.le _) hf0.le
  have e : 2700/f128*y^128 = 2700*(y^128/f128) := by ring
  rw [e]
  linarith

theorem gt_split (y : ℝ) : ∑ k ∈ Finset.range 64, gt y k = ∑ i ∈ Finset.range 62, gt y (2+i) := by
  rw [show 64 = 62+1+1 by norm_num, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : gt y 0 = 0 := by
    have : Ac 0 = 0 := by norm_num [Ac]
    have : Bc 0 = 0 := by norm_num [Bc, cW, hU]
    simp [gt, *]
  have h1 : gt y (0+1) = 0 := by
    have : Ac 1 = 0 := by norm_num [Ac, Nat.factorial]
    have : Bc 1 = 0 := by norm_num [Bc, cW, hU, Nat.factorial]
    simp [gt, *]
  rw [h0, h1, add_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  congr 1; ring

theorem F_small {x : ℝ} (hx : 0 < x) (hx2 : x < 20) : 0 < F x := by
  have h1 := F_err hx rfl hx2.le
  have h2 := mkE_ev (2*x) (by linarith) 62 2
  have h3' := chk_ev _ _ _ (2*(2*x)) (by linarith) (by norm_num; linarith) cert
  have h3 : 0 < evL (mkE 62 2) (2*(2*x)) := by rw [ev_ps]; linarith
  have h4 : 0 < evL (mkE 62 2) (2*(2*x)) * (2*(2*x))^(2*2) := by positivity
  have h5 := h4.trans_le h2
  have h6 := (mul_pos_iff_of_pos_left (by positivity)).1 h5
  rw [← gt_split] at h6
  have h7 := (abs_le.1 h1).1
  rw [show 2*(2+62) = 128 by norm_num] at h6
  linarith

open Filter Topology in
theorem rk_lim : Tendsto radialKernel (𝓝[>] 0) (𝓝 0) := by
  have hg : ∀ y : ℝ, ∑ i ∈ Finset.range 62, gt y (2+i) = y^2*∑ i ∈ Finset.range 62, (Real.pi * (Ac (2+i) : ℝ) * y^(2*i+2) + (Bc (2+i) : ℝ) * y^(2*i+3)) := by
    intro y
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold gt
    ring
  set R : ℝ → ℝ := fun y => ∑ i ∈ Finset.range 62, (Real.pi * (Ac (2+i) : ℝ) * y^(2*i+2) + (Bc (2+i) : ℝ) * y^(2*i+3)) with hR
  have hc : Continuous (fun x : ℝ => 16/Real.pi*(|R (2*x)| + 2700/f128*(2*x)^126)) := by
    simp only [hR]
    fun_prop
  have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hR0 : R (2*0) = 0 := by
    simp only [hR]
    apply Finset.sum_eq_zero
    intro i _
    simp
  rw [hR0] at h0
  have h0' : Tendsto (fun x : ℝ => 16/Real.pi*(|R (2*x)| + 2700/f128*(2*x)^126)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0
  apply squeeze_zero_norm' _ h0'
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 20 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hlt] with x hx hx2
  have hx0 : 0 < x := hx
  have h1 := F_err hx0 rfl hx2.le
  rw [gt_split, hg] at h1
  have hpi := Real.pi_pos
  have hf0 := f128_pos
  have h2 : |F x| ≤ (2*x)^2*|R (2*x)| + 2700/f128*(2*x)^128 := by
    have h3 := abs_add_le (F x - (2*x)^2*R (2*x)) ((2*x)^2*R (2*x))
    rw [sub_add_cancel, abs_mul ((2*x)^2), abs_of_nonneg (sq_nonneg (2*x))] at h3
    linarith
  rw [rk_F hx0, Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 4/(Real.pi*x^2) by positivity)]
  calc _ ≤ 4/(Real.pi*x^2) * ((2*x)^2*|R (2*x)| + 2700/f128*(2*x)^128) := by gcongr
    _ = _ := by
      rw [show (2*x)^128 = (2*x)^2*(2*x)^126 by ring]
      generalize (2*x)^126 = z
      generalize 2700/f128 = c
      field_simp
      ring

end Prove2MeRadialDirichlet.Proof_positive_kernel

open Prove2MeRadialDirichlet.Proof_positive_kernel

theorem Prove2MeRadialDirichlet.positive_kernel  :
    (∀ x : ℝ, 0 < x → 0 < radialKernel x) ∧
    Filter.Tendsto radialKernel (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine ⟨fun x hx => ?_, rk_lim⟩
  rw [rk_F hx]
  have := Real.pi_pos
  have hF : 0 < F x := by
    by_cases h : x < 20
    · exact F_small hx h
    · exact F_large (not_lt.1 h)
  positivity
