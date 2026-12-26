-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeSteinerbergerDelayPeriods.Proof_all_nonresonant_periods.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeSteinerbergerDelayPeriods

open Prove2MeSteinerbergerDelayPeriods

open scoped BigOperators

namespace Prove2MeSteinerbergerDelayPeriods.Proof_all_nonresonant_periods

lemma G_lt {u v : ℝ} (hv : 0 < v) (h : u < v) : expNegInvGlue u < expNegInvGlue v := by
  rcases le_or_gt u 0 with hu | hu
  · rw [expNegInvGlue.zero_of_nonpos hu]
    exact expNegInvGlue.pos_of_pos hv
  · unfold expNegInvGlue
    rw [if_neg (not_le.mpr hu), if_neg (not_le.mpr hv)]
    apply Real.exp_lt_exp.mpr
    have := (inv_lt_inv₀ hv hu).mpr h
    linarith

lemma G_inj {u v : ℝ} (hv : 0 < v) (h : expNegInvGlue u = expNegInvGlue v) : u = v := by
  rcases lt_trichotomy u v with h1 | h1 | h1
  · exact absurd h (G_lt hv h1).ne
  · exact h1
  · exact absurd h (G_lt (hv.trans h1) h1).ne'

lemma G_deriv (u : ℝ) : HasDerivAt expNegInvGlue ((u⁻¹)^2 * expNegInvGlue u) u := by
  have := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) u
  simpa using this

lemma not_sin (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ) (hle : ∀ x, f x ≤ 1)
    (h1 : ∀ t, |t| ≤ T/4 → f (T/2 + t) = 1) (hneg : ∃ x, f x < 0) : ¬ Sinusoid f := by
  rintro ⟨c, a, b, w, hf⟩
  obtain ⟨x0, hx0⟩ := hneg
  have key : ∀ t, f (T/2 + t) + f (T/2 - t) - 2 * f (T/2)
      = 2 * (Real.cos (w*t) - 1) * (f (T/2) - c) := by
    intro t
    rw [hf, hf, hf, mul_add, mul_sub, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    ring
  have hm : f (T/2) = 1 := by
    have := h1 0 (by rw [abs_zero]; positivity)
    simpa using this
  by_cases hc : c = 1
  · have := key (x0 - T/2)
    rw [hm, hc] at this
    have h2 := hle (T/2 - (x0 - T/2))
    rw [show T/2 + (x0 - T/2) = x0 by ring] at this
    linarith
  · by_cases hw : w = 0
    · have h3 := hf x0
      have h4 := hf (T/2)
      rw [hw] at h3 h4
      simp only [zero_mul] at h3 h4
      linarith
    · have hw' : 0 < |w| := abs_pos.mpr hw
      obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ T/4 ∧ t ≤ Real.pi / |w| :=
        ⟨min (T/4) (Real.pi/|w|), lt_min (by positivity) (by positivity), min_le_left _ _,
          min_le_right _ _⟩
      have h5 := key t
      have h6 := h1 t (by rw [abs_of_pos ht0]; exact ht1)
      have h7 := h1 (-t) (by rw [abs_neg, abs_of_pos ht0]; exact ht1)
      rw [← sub_eq_add_neg] at h7
      rw [h6, h7, hm] at h5
      have h8 : (Real.cos (w*t) - 1) * (1 - c) = 0 := by linarith
      rcases mul_eq_zero.mp h8 with h9 | h9
      · have h10 : |w * t| ≤ Real.pi := by
          rw [abs_mul, abs_of_pos ht0]
          rw [le_div_iff₀ hw'] at ht2
          linarith
        have h11 := abs_le.mp h10
        have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])).mp (sub_eq_zero.mp h9)
        exact (mul_ne_zero hw ht0.ne') this
      · exact hc (by linarith)

lemma cos_zeros (T c : ℝ) (hT : 0 < T) (h1 : -1 < c) (h2 : c < 1) :
    Set.ncard {x | x ∈ Set.Ico 0 T ∧ Real.cos (2*Real.pi/T*x) = c} = 2 := by
  have hpi := Real.pi_pos
  have hA0 : 0 < Real.arccos c := Real.arccos_pos.mpr h2
  have hA1 : Real.arccos c < Real.pi := by
    refine lt_of_le_of_ne (Real.arccos_le_pi c) fun h => ?_
    have := Real.cos_arccos h1.le h2.le
    rw [h, Real.cos_pi] at this
    linarith
  have hcA := Real.cos_arccos h1.le h2.le
  set A := Real.arccos c with hA
  have hback : ∀ y, 2*Real.pi/T*(T/(2*Real.pi)*y) = y := by intro y; field_simp
  have hback' : ∀ y, T/(2*Real.pi)*(2*Real.pi/T*y) = y := by intro y; field_simp
  have hT2 : 0 < T/(2*Real.pi) := by positivity
  have hTT : T/(2*Real.pi)*(2*Real.pi) = T := by field_simp
  rw [Set.ncard_eq_two]
  refine ⟨T/(2*Real.pi)*A, T/(2*Real.pi)*(2*Real.pi - A), ?_, ?_⟩
  · intro h
    have := mul_left_cancel₀ hT2.ne' h
    linarith
  · ext x
    simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hx⟩
      have hy0 : 0 ≤ 2*Real.pi/T*x := by positivity
      have hy1 : 2*Real.pi/T*x < 2*Real.pi := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hT]
        exact mul_lt_mul_of_pos_left hx1 (by positivity)
      rw [← hback' x]
      rcases le_or_gt (2*Real.pi/T*x) Real.pi with h | h
      · left
        rw [hA, ← hx, Real.arccos_cos hy0 h]
      · right
        have h3 : Real.cos (2*Real.pi - 2*Real.pi/T*x) = c := by
          rw [Real.cos_two_pi_sub, hx]
        rw [hA, ← h3, Real.arccos_cos (by linarith) (by linarith)]
        congr 1
        ring
    · rintro (h | h)
      · subst h
        refine ⟨⟨by positivity, ?_⟩, by rw [hback, hcA]⟩
        calc _ < T/(2*Real.pi)*(2*Real.pi) := mul_lt_mul_of_pos_left (by linarith) hT2
          _ = T := hTT
      · subst h
        refine ⟨⟨mul_nonneg hT2.le (by linarith), ?_⟩, by rw [hback, Real.cos_two_pi_sub, hcA]⟩
        calc _ < T/(2*Real.pi)*(2*Real.pi) := mul_lt_mul_of_pos_left (by linarith) hT2
          _ = T := hTT

lemma cos_sum_le (x y : ℝ) : Real.cos x + Real.cos y ≤ 2 * |Real.cos ((x-y)/2)| := by
  rw [Real.cos_add_cos]
  have h1 := Real.abs_cos_le_one ((x+y)/2)
  have h2 := le_abs_self (Real.cos ((x+y)/2) * Real.cos ((x-y)/2))
  rw [abs_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (Real.cos ((x-y)/2)))
  linarith

end Prove2MeSteinerbergerDelayPeriods.Proof_all_nonresonant_periods

open Prove2MeSteinerbergerDelayPeriods.Proof_all_nonresonant_periods

theorem Prove2MeSteinerbergerDelayPeriods.all_nonresonant_periods (T : ℝ) (hT : 0 < T) (hNR : ¬ Resonant T) :
    ∃ f : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k f) ∧
      IsLeast {s | 0 < s ∧ Function.Periodic f s} T ∧
      (∃ x, f x < 0) ∧ (∃ x, 0 < f x) ∧ (∫ x in (0 : ℝ)..T, f x)=0 ∧
      OneSided f ∧ ¬ Sinusoid f ∧
      Set.ncard {x | x ∈ Set.Ico 0 T ∧ f x=0}=2 ∧
      ∀ x, f x=0 → deriv f x ≠ 0 := by
  have hpi := Real.pi_pos
  obtain ⟨al, hal⟩ : ∃ al, al = 2*Real.pi/T := ⟨_, rfl⟩
  have halT : al * T = 2*Real.pi := by rw [hal]; field_simp
  have hal0 : 0 < al := by rw [hal]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = |Real.cos (al/2)| := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact abs_nonneg _
  have hc1 : c < 1 := by
    rw [hc]
    refine lt_of_le_of_ne (Real.abs_cos_le_one _) fun h => ?_
    have hs : Real.sin (al/2) = 0 := by
      have h1 := Real.sin_sq_add_cos_sq (al/2)
      rw [← sq_abs (Real.cos (al/2)), h] at h1
      have : Real.sin (al/2)^2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
    apply hNR
    refine ⟨n, ?_⟩
    have h2 : (n:ℝ) * T * (2*Real.pi) = 1 * (2*Real.pi) := by
      rw [← halT]
      have : al = 2 * (n * Real.pi) := by linarith
      calc (n:ℝ) * T * (al*T) = T * (n * (al * T)) := by ring
        _ = T * (n * (2 * Real.pi)) := by rw [halT]
        _ = 1 * (al * T) := by rw [this]; ring
    exact mul_right_cancel₀ (by positivity) h2
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun x => expNegInvGlue (Real.cos (al*x) - c) := ⟨_, rfl⟩
  have hhx : ∀ x, h x = expNegInvGlue (Real.cos (al*x) - c) := fun x => by rw [hh]
  have hsm : ∀ k : ℕ, ContDiff ℝ k h := by
    intro k
    rw [hh]
    exact (expNegInvGlue.contDiff (n := (k : ℕ∞))).comp
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)
  have hcont : Continuous h := (hsm 0).continuous
  have hnn : ∀ x, 0 ≤ h x := fun x => by rw [hhx]; exact expNegInvGlue.nonneg _
  have hh0 : h 0 = expNegInvGlue (1 - c) := by rw [hhx]; simp
  have hh0pos : 0 < h 0 := by rw [hh0]; exact expNegInvGlue.pos_of_pos (by linarith)
  have hle : ∀ x, h x ≤ h 0 := by
    intro x
    rw [hh0, hhx]
    exact expNegInvGlue.monotone (by linarith [Real.cos_le_one (al*x)])
  have hmid : ∀ t, |t| ≤ T/4 → h (T/2 + t) = 0 := by
    intro t ht
    rw [hhx]
    apply expNegInvGlue.zero_of_nonpos
    have h1 : al * (T/2 + t) = al*t + Real.pi := by linear_combination halT/2
    rw [h1, Real.cos_add_pi]
    have h2 : |al * t| ≤ Real.pi/2 := by
      rw [abs_mul, abs_of_pos hal0]
      have := mul_le_mul_of_nonneg_left ht hal0.le
      linarith
    have h3 := abs_le.mp h2
    have := Real.cos_nonneg_of_mem_Icc (x := al*t) ⟨by linarith, by linarith⟩
    linarith
  have hmid0 : h (T/2) = 0 := by
    have := hmid 0 (by rw [abs_zero]; positivity)
    simpa using this
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ x in (0:ℝ)..T, h x := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    exact intervalIntegral.integral_pos hT hcont.continuousOn (fun x _ => hnn x)
      ⟨0, ⟨le_rfl, hT.le⟩, hh0pos⟩
  have hM1 : M < T * h 0 := by
    have h1 : 0 < ∫ x in (0:ℝ)..T, (h 0 - h x) :=
      intervalIntegral.integral_pos hT (continuous_const.sub hcont).continuousOn
        (fun x _ => sub_nonneg.mpr (hle x))
        ⟨T/2, ⟨by positivity, by linarith⟩, by rw [hmid0]; linarith⟩
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _), intervalIntegral.integral_const, ← hM] at h1
    simp only [sub_zero, smul_eq_mul] at h1
    linarith
  have hK : 0 < T/M := by positivity
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun x => 1 - T/M * h x := ⟨_, rfl⟩
  have hfx : ∀ x, f x = 1 - T/M * h x := fun x => by rw [hf]
  have hf1 : ∀ x, f x ≤ 1 := fun x => by
    rw [hfx]; linarith [mul_nonneg hK.le (hnn x)]
  have hf0 : f 0 < 0 := by
    rw [hfx, div_mul_eq_mul_div, sub_neg, lt_div_iff₀ hM0]
    linarith
  obtain ⟨u, hu0, hu1, hu⟩ : ∃ u, 0 < u ∧ u < 1 - c ∧ expNegInvGlue u = M/T := by
    have h1 := intermediate_value_Ioo (a := 0) (b := 1 - c) (by linarith)
      (expNegInvGlue.contDiff (n := 0)).continuous.continuousOn
    have h2 : M/T ∈ Set.Ioo (expNegInvGlue 0) (expNegInvGlue (1-c)) := by
      rw [expNegInvGlue.zero, ← hh0]
      exact ⟨by positivity, by rw [div_lt_iff₀ hT]; linarith⟩
    obtain ⟨u, hu, hu'⟩ := h1 h2
    exact ⟨u, hu.1, hu.2, hu'⟩
  have hzero : ∀ x, f x = 0 ↔ Real.cos (al*x) = c + u := by
    intro x
    have h1 : f x = 0 ↔ h x = M/T := by
      rw [hfx, eq_div_iff hT.ne', div_mul_eq_mul_div, sub_eq_zero, eq_div_iff hM0.ne']
      constructor <;> intro h <;> linarith
    rw [h1, hhx]
    constructor
    · intro h2
      have := G_inj hu0 (h2.trans hu.symm)
      linarith
    · intro h2
      rw [h2, add_sub_cancel_left, hu]
  have hone : ∀ x, Real.cos (al*x) ≤ c → f x = 1 ∧ deriv f x = 0 := by
    intro x hx
    have h1 : f x = 1 := by
      rw [hfx, hhx, expNegInvGlue.zero_of_nonpos (by linarith)]; ring
    refine ⟨h1, ?_⟩
    apply IsLocalMax.deriv_eq_zero
    exact Filter.Eventually.of_forall fun y => by rw [h1]; exact hf1 y
  refine ⟨f, ?_, ⟨⟨hT, ?_⟩, ?_⟩, ⟨0, hf0⟩, ⟨T/2, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [hf]
    exact contDiff_const.sub (contDiff_const.mul (hsm k))
  · intro x
    rw [hfx, hfx, hhx, hhx, mul_add, halT, Real.cos_add_two_pi]
  · rintro s ⟨hs0, hs⟩
    have h1 : f s = f 0 := by simpa using hs 0
    rw [hfx, hfx] at h1
    have h2 : h s = h 0 := mul_left_cancel₀ hK.ne' (by linarith)
    rw [hh0, hhx] at h2
    have h3 := G_inj (by linarith) h2
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (al*s)).mp (by linarith)
    have h4 : (0:ℝ) < n := by
      by_contra h5
      have := mul_nonneg (sub_nonneg.mpr (not_lt.mp h5)) hpi.le
      have := mul_pos hal0 hs0
      linarith
    have h5 : (1:ℝ) ≤ n := by
      have : (0:ℤ) < n := by exact_mod_cast h4
      exact_mod_cast this
    refine le_of_mul_le_mul_left ?_ hal0
    rw [halT, ← hn]
    exact le_mul_of_one_le_left (by positivity) h5
  · rw [hfx, hmid0]; norm_num
  · simp only [hfx]
    have hc2 : Continuous (fun x => T/M * h x) := continuous_const.mul hcont
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, ← hM, div_mul_cancel₀ _ hM0.ne']
    simp
  · intro x hx
    have h1 : c < Real.cos (al*x) := by
      by_contra h2
      have := (hone x (not_lt.mp h2)).1
      linarith
    have h2 : Real.cos (al*(x+1)) ≤ c := by
      have := cos_sum_le (al*(x+1)) (al*x)
      rw [show (al*(x+1) - al*x)/2 = al/2 by ring, ← hc] at this
      linarith
    have h3 : Real.cos (al*(x-1)) ≤ c := by
      have := cos_sum_le (al*x) (al*(x-1))
      rw [show (al*x - al*(x-1))/2 = al/2 by ring, ← hc] at this
      linarith
    rw [(hone _ h2).1, (hone _ h2).2, (hone _ h3).1, (hone _ h3).2]
    ring
  · refine not_sin T hT f hf1 (fun t ht => ?_) ⟨0, hf0⟩
    rw [hfx, hmid t ht]; ring
  · simp only [hzero]
    rw [hal]
    exact cos_zeros T (c+u) hT (by linarith) (by linarith)
  · intro x hx
    have h1 := (hzero x).mp hx
    have h2 : HasDerivAt (fun x => Real.cos (al*x) - c) (-Real.sin (al*x) * (al*1)) x :=
      (((hasDerivAt_id x).const_mul al).cos).sub_const c
    have h3 := (G_deriv (Real.cos (al*x) - c)).comp x h2
    have h4 := (h3.const_mul (T/M)).const_sub 1
    have h4' : f = fun y => 1 - T/M * (expNegInvGlue ∘ fun x => Real.cos (al*x) - c) y := by
      rw [hf, hh]; rfl
    rw [h4', h4.deriv, h1, add_sub_cancel_left, hu]
    have h5 : Real.sin (al*x) ≠ 0 := by
      intro h6
      have h7 := Real.sin_sq_add_cos_sq (al*x)
      rw [h6, h1] at h7
      nlinarith
    have : 0 < M/T := by positivity
    apply neg_ne_zero.mpr
    refine mul_ne_zero hK.ne' (mul_ne_zero (mul_ne_zero ?_ this.ne') (mul_ne_zero (neg_ne_zero.mpr h5) ?_))
    · positivity
    · positivity
