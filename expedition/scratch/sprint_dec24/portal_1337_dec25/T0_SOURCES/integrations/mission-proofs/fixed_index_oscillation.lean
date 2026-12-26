-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeWangYangXiFixedIndexOscillation.Proof_fixed_index_oscillation.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeWangYangXiFixedIndexOscillation

open Prove2MeWangYangXiFixedIndexOscillation

open scoped BigOperators

namespace Prove2MeWangYangXiFixedIndexOscillation.Proof_fixed_index_oscillation

theorem forward_eq_fwdDiff : forward = fwdDiff (1 : ℕ) (G := ℝ) := by
  funext a n
  rfl

theorem forward_iter_eq_sum (a : ℕ → ℝ) (r n : ℕ) :
    (forward^[r]) a n =
      ∑ k ∈ Finset.range (r + 1), ((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ)) • a (n + k) := by
  rw [forward_eq_fwdDiff, fwdDiff_iter_eq_sum_shift]
  simp

theorem signedDifference_eq_sum (n r : ℕ) :
    signedDifference n r =
      ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * (r.choose k : ℝ) * coefficient (n + k) := by
  unfold signedDifference
  rw [forward_iter_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [zsmul_eq_mul]
  push_cast
  have : (-1 : ℝ) ^ r = (-1) ^ (r - k) * (-1) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [this]
  have h2 : ((-1 : ℝ) ^ (r - k)) * (-1) ^ (r - k) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (↑(r.choose k) * coefficient (n + k) * (-1) ^ k) * h2

theorem forward_iter_succ' (a : ℕ → ℝ) (r n : ℕ) :
    (forward^[r + 1]) a n = (forward^[r]) a (n + 1) - (forward^[r]) a n := by
  rw [Function.iterate_succ_apply']
  rfl

theorem signedDifference_succ (n r : ℕ) :
    signedDifference n (r + 1) = signedDifference n r - signedDifference (n + 1) r := by
  unfold signedDifference
  rw [forward_iter_succ', pow_succ]
  ring

theorem signedDifference_zero (n : ℕ) : signedDifference n 0 = coefficient n := by
  simp [signedDifference]

theorem signedDifference_telescope (n r : ℕ) :
    signedDifference n r =
      coefficient n - ∑ j ∈ Finset.range r, signedDifference (n + 1) j := by
  induction r with
  | zero => simp [signedDifference_zero]
  | succ r ih => rw [signedDifference_succ, ih, Finset.sum_range_succ]; ring

theorem xiGerm_differentiableAt (s : ℂ) (hs : s ≠ 1) (hg : ∀ m : ℕ, s / 2 ≠ -m) :
    DifferentiableAt ℂ xiGerm s := by
  unfold xiGerm
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s/2)) s := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    · left; exact_mod_cast Real.pi_ne_zero
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s/2)) s :=
    (Complex.differentiableAt_Gamma _ hg).comp s (by fun_prop)
  have h3 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs
  fun_prop

theorem xiGerm_differentiableOn :
    DifferentiableOn ℂ xiGerm {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  intro s ⟨hre, hs⟩
  refine (xiGerm_differentiableAt s hs fun m hm => ?_).differentiableWithinAt
  have : s = -2 * (m : ℂ) := by linear_combination 2 * hm
  have hr : s.re = -2 * (m : ℝ) := by rw [this]; simp
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

theorem xiGerm_analyticAt_half : AnalyticAt ℂ xiGerm (1/2 : ℂ) := by
  apply DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re ∧ s ≠ 1})
  · exact xiGerm_differentiableOn
  · apply IsOpen.mem_nhds
    · exact (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
    · constructor <;> norm_num

theorem xiGerm_eq_completed (s : ℂ) (hs : 0 < s.re) :
    xiGerm s = (1/2 : ℂ) * s * (s - 1) * completedRiemannZeta s := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos hs
  unfold xiGerm
  rw [riemannZeta_def_of_ne_zero h0]
  rw [Complex.Gammaℝ_def] at hG ⊢
  have hG2 : Complex.Gamma (s / 2) ≠ 0 := right_ne_zero_of_mul hG
  have hP : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := left_ne_zero_of_mul hG
  field_simp

theorem xiGerm_eq_completed₀ (s : ℂ) (hs : 0 < s.re) (h1 : s ≠ 1) :
    xiGerm s = (1/2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + 1/2 := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [xiGerm_eq_completed s hs, completedRiemannZeta_eq]
  field_simp
  ring

theorem completedRiemannZeta₀_eq_mellin (s : ℂ) :
    completedRiemannZeta₀ s = mellin (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (s / 2) / 2 :=
  rfl

theorem evenKernel_zero_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => Real.exp (-Real.pi * (n : ℝ) ^ 2 * t))
      (HurwitzZeta.evenKernel 0 t) := by
  have h := HurwitzZeta.hasSum_int_evenKernel 0 ht
  simpa using h

theorem f_modif_zero_of_one_lt {x : ℝ} (hx : 1 < x) :
    (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x = ((HurwitzZeta.evenKernel 0 x - 1 : ℝ) : ℂ) := by
  have h1 : x ∈ Set.Ioi (1 : ℝ) := hx
  have h2 : x ∉ Set.Ioo (0 : ℝ) 1 := fun h => by linarith [h.2]
  simp [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, Set.indicator_of_mem h1,
    Set.indicator_of_notMem h2]

theorem f_modif_zero_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx : x < 1) :
    (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x =
      ((HurwitzZeta.evenKernel 0 x : ℝ) : ℂ) - ((x ^ (-(1/2 : ℝ)) : ℝ) : ℂ) := by
  have h1 : x ∉ Set.Ioi (1 : ℝ) := fun h => by simp at h; linarith
  have h2 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx⟩
  simp [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, Set.indicator_of_mem h2,
    Set.indicator_of_notMem h1]

theorem completedRiemannZeta₀_eq_integral (s : ℂ) :
    completedRiemannZeta₀ s = (∫ x : ℝ in Set.Ioi 0,
      ((x : ℂ) ^ (s / 2 - 1)) • (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x) / 2 :=
  rfl

theorem evenKernel_zero_pos {t : ℝ} (ht : 0 < t) : 0 < HurwitzZeta.evenKernel 0 t := by
  have h := evenKernel_zero_hasSum ht
  have h0 : Real.exp (-Real.pi * ((0 : ℤ) : ℝ) ^ 2 * t) ≤ HurwitzZeta.evenKernel 0 t :=
    le_hasSum h 0 (fun j _ => (Real.exp_pos _).le)
  have : 0 < Real.exp (-Real.pi * ((0 : ℤ) : ℝ) ^ 2 * t) := Real.exp_pos _
  linarith

theorem one_le_evenKernel_zero {t : ℝ} (ht : 0 < t) : 1 ≤ HurwitzZeta.evenKernel 0 t := by
  have h := evenKernel_zero_hasSum ht
  have h0 : Real.exp (-Real.pi * ((0 : ℤ) : ℝ) ^ 2 * t) ≤ HurwitzZeta.evenKernel 0 t :=
    le_hasSum h 0 (fun j _ => (Real.exp_pos _).le)
  simpa using h0

theorem evenKernel_zero_feq (x : ℝ) :
    HurwitzZeta.evenKernel 0 x = 1 / x ^ (1 / 2 : ℝ) * HurwitzZeta.evenKernel 0 (1 / x) := by
  have h := HurwitzZeta.evenKernel_functional_equation 0 x
  rw [← HurwitzZeta.evenKernel_eq_cosKernel_of_zero] at h
  exact h

theorem evenKernel_zero_hasSum_nat {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => 2 * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t))
      (HurwitzZeta.evenKernel 0 t + 1) := by
  have h := (evenKernel_zero_hasSum ht).nat_add_neg
  convert h using 1
  · funext n
    push_cast
    ring_nf
  · simp

theorem evenKernel_zero_hasSum_succ {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t))
      ((HurwitzZeta.evenKernel 0 t - 1) / 2) := by
  have h := (evenKernel_zero_hasSum_nat ht).div_const 2
  rw [← hasSum_nat_add_iff' 1] at h
  convert h using 1
  all_goals first
    | rfl
    | (funext n; ring)
    | (simp; ring)

theorem xiGerm_one_sub (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) :
    xiGerm (1 - s) = xiGerm s := by
  rw [xiGerm_eq_completed s hs, xiGerm_eq_completed (1 - s) (by simp; linarith),
    completedRiemannZeta_one_sub]
  ring

theorem xiGerm_conj (s : ℂ) : xiGerm ((starRingEnd ℂ) s) = (starRingEnd ℂ) (xiGerm s) := by
  unfold xiGerm
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  have e1 : -(starRingEnd ℂ) s / 2 = (starRingEnd ℂ) (-s/2) := by simp [map_div₀, h2]
  have e2 : (starRingEnd ℂ) s / 2 = (starRingEnd ℂ) (s/2) := by simp [map_div₀, h2]
  have hp : (Real.pi : ℂ) ^ ((starRingEnd ℂ) (-s/2)) = (starRingEnd ℂ) ((Real.pi : ℂ) ^ (-s/2)) := by
    rw [Complex.cpow_conj]
    · simp
    · rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne
  rw [e1, e2, hp, Complex.Gamma_conj, riemannZeta_conj]
  simp [map_mul, map_sub, h2]

theorem iteratedDeriv_xiGerm_half_odd (k : ℕ) :
    iteratedDeriv (2 * k + 1) xiGerm (1/2 : ℂ) = 0 := by
  have hev : (fun z => xiGerm (1 - z)) =ᶠ[nhds (1/2 : ℂ)] xiGerm := by
    have hU : {s : ℂ | 0 < s.re ∧ s.re < 1} ∈ nhds (1/2 : ℂ) := by
      apply IsOpen.mem_nhds
      · exact (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)
      · constructor <;> norm_num
    filter_upwards [hU] with s hs
    exact xiGerm_one_sub s hs.1 hs.2
  have h1 := hev.iteratedDeriv_eq (2 * k + 1)
  rw [iteratedDeriv_comp_const_sub] at h1
  simp only at h1
  have h3 : (1 : ℂ) - 1/2 = 1/2 := by norm_num
  rw [h3, pow_succ, pow_mul] at h1
  norm_num at h1
  linear_combination -h1 / 2

theorem xiGerm_taylor {z : ℂ} (hz : z ∈ Metric.ball (1/2 : ℂ) (1/2)) :
    ∑' n : ℕ, ((n.factorial : ℂ))⁻¹ * iteratedDeriv n xiGerm (1/2) * (z - 1/2) ^ n = xiGerm z := by
  apply Complex.taylorSeries_eq_on_ball' hz
  apply xiGerm_differentiableOn.mono
  intro s hs
  rw [Metric.mem_ball, Complex.dist_eq] at hs
  have h1 := Complex.abs_re_le_norm (s - 1/2)
  have hre : (s - 1/2 : ℂ).re = s.re - 1/2 := by simp
  rw [hre] at h1
  have h2 := abs_lt.mp (h1.trans_lt hs)
  refine ⟨by linarith [h2.1], ?_⟩
  rintro rfl
  norm_num at hs

theorem xiGerm_differentiableOn_ball :
    DifferentiableOn ℂ xiGerm (Metric.ball (1/2 : ℂ) (1/2)) := by
  apply xiGerm_differentiableOn.mono
  intro s hs
  rw [Metric.mem_ball, Complex.dist_eq] at hs
  have h1 := Complex.abs_re_le_norm (s - 1/2)
  have hre : (s - 1/2 : ℂ).re = s.re - 1/2 := by simp
  rw [hre] at h1
  have h2 := abs_lt.mp (h1.trans_lt hs)
  refine ⟨by linarith [h2.1], ?_⟩
  rintro rfl
  norm_num at hs

theorem xiGerm_hasSum_even {z : ℂ} (hz : z ∈ Metric.ball (1/2 : ℂ) (1/2)) :
    HasSum (fun k : ℕ => ((2 * k).factorial : ℂ)⁻¹ * (z - 1/2) ^ (2 * k) *
      iteratedDeriv (2 * k) xiGerm (1/2)) (xiGerm z) := by
  have h := Complex.hasSum_taylorSeries_on_ball xiGerm_differentiableOn_ball hz
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b hab => by simpa using hab
  rw [← hinj.hasSum_iff] at h
  · convert h using 1
    all_goals first
      | rfl
      | (funext k; simp only [Function.comp, smul_eq_mul, mul_assoc])
  · rintro x hx
    have hodd : x % 2 = 1 := by
      by_contra hc
      exact hx ⟨x / 2, by simp; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
    simp only [smul_eq_mul, iteratedDeriv_xiGerm_half_odd, mul_zero]

theorem iteratedDeriv_conj_conj (f : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k (⇑(starRingEnd ℂ) ∘ f ∘ ⇑(starRingEnd ℂ)) =
      ⇑(starRingEnd ℂ) ∘ iteratedDeriv k f ∘ ⇑(starRingEnd ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, ih, deriv_conj_conj, iteratedDeriv_succ]

theorem xiGerm_eq_conj_conj : xiGerm = ⇑(starRingEnd ℂ) ∘ xiGerm ∘ ⇑(starRingEnd ℂ) := by
  funext s
  simp [Function.comp, xiGerm_conj]

theorem iteratedDeriv_xiGerm_half_im (k : ℕ) :
    (iteratedDeriv k xiGerm (1/2 : ℂ)).im = 0 := by
  have h := congrFun (iteratedDeriv_conj_conj xiGerm k) (1/2 : ℂ)
  rw [← xiGerm_eq_conj_conj] at h
  have hc : (starRingEnd ℂ) (1/2 : ℂ) = 1/2 := by
    rw [map_div₀, map_one, map_ofNat]
  simp only [Function.comp, hc] at h
  have := congrArg Complex.im h
  simp at this
  linarith

noncomputable def taylorB (k : ℕ) : ℝ :=
  (iteratedDeriv (2 * k) xiGerm (1/2 : ℂ)).re / ((2 * k).factorial : ℝ)

theorem taylorB_zero : taylorB 0 = (xiGerm (1/2 : ℂ)).re := by
  simp [taylorB]

theorem coefficient_eq_taylorB (n : ℕ) :
    coefficient n = taylorB n * (n.factorial : ℝ) / (8 * (4 : ℝ) ^ n) := by
  unfold coefficient taylorB
  have : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem iteratedDeriv_xiGerm_half_eq (k : ℕ) :
    iteratedDeriv (2 * k) xiGerm (1/2 : ℂ) = (((2 * k).factorial : ℝ) * taylorB k : ℝ) := by
  apply Complex.ext
  · simp only [Complex.ofReal_re, taylorB]
    have : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [Complex.ofReal_im]; exact iteratedDeriv_xiGerm_half_im (2 * k)

theorem xiGerm_real_hasSum {x : ℝ} (hx : |x| < 1/2) :
    HasSum (fun k : ℕ => taylorB k * x ^ (2 * k)) (xiGerm (1/2 + x : ℂ)).re := by
  have hz : (1/2 + x : ℂ) ∈ Metric.ball (1/2 : ℂ) (1/2) := by
    rw [Metric.mem_ball, Complex.dist_eq]
    simpa [Complex.norm_real] using hx
  have h := (xiGerm_hasSum_even hz).mapL Complex.reCLM
  convert h using 1
  all_goals first
    | rfl
    | skip
  funext k
  simp only [Function.comp, Complex.reCLM_apply, iteratedDeriv_xiGerm_half_eq, add_sub_cancel_left]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem xiGerm_ofReal_im (x : ℝ) : (xiGerm (x : ℂ)).im = 0 := by
  have h := xiGerm_conj (x : ℂ)
  rw [Complex.conj_ofReal] at h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem infinite_of_unbounded (p : ℕ → Prop) (h : ∀ N, ∃ r ≥ N, p r) : {r | p r}.Infinite :=
  Set.infinite_of_forall_exists_gt (fun N => by
    obtain ⟨r, hr, hp⟩ := h (N+1); exact ⟨r, hp, by omega⟩)

theorem poly_tail_neg (c : ℕ → ℝ) (N m : ℕ) (hm : N ≤ m) (hcm : c m < 0) :
    ∃ T, ∀ x > T, c m * x ^ m / m.factorial +
      ∑ r ∈ Finset.range N, |c r| * x ^ r / r.factorial < 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, fun x hx => ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    have : 0 < x ^ m / m.factorial := by positivity
    have := mul_neg_of_neg_of_pos hcm this
    linarith [mul_div_assoc (c m) (x ^ m) (m.factorial : ℝ)]
  set A := ∑ r ∈ Finset.range N, |c r| / r.factorial
  have hA : 0 ≤ A := Finset.sum_nonneg fun r _ => by positivity
  have hmf : (0 : ℝ) < m.factorial := by positivity
  refine ⟨max 1 (A * m.factorial / (-c m)), fun x hx => ?_⟩
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx2 : A * m.factorial / (-c m) < x := lt_of_le_of_lt (le_max_right _ _) hx
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hsum : ∑ r ∈ Finset.range N, |c r| * x ^ r / r.factorial ≤ A * x ^ k := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' : r ≤ k := by simp at hr; omega
    have hxr : x ^ r ≤ x ^ k := pow_le_pow_right₀ hx1.le hr'
    have : (0:ℝ) < r.factorial := by positivity
    rw [div_mul_eq_mul_div, mul_div_right_comm, mul_div_right_comm (|c r|)]
    exact mul_le_mul_of_nonneg_left hxr (by positivity)
  have h3 : A * (k+1).factorial < x * (-c (k+1)) := by
    rwa [div_lt_iff₀ (by linarith)] at hx2
  have hxk : 0 < x ^ k := by positivity
  have h4 : c (k+1) * x ^ (k+1) / (k+1).factorial + A * x ^ k =
      x ^ k / (k+1).factorial * (c (k+1) * x + A * (k+1).factorial) := by
    field_simp; ring
  have h5 : x ^ k / (k+1).factorial * (c (k+1) * x + A * (k+1).factorial) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-- Written proof §3 lemma: an exponential-type series with arbitrarily large zeros
cannot have eventually nonpositive coefficients (unless all are zero). -/
theorem osc_of_zeros (c : ℕ → ℝ) (E : ℝ → ℝ)
    (hE : ∀ x, HasSum (fun r => c r * x ^ r / r.factorial) (E x))
    (hz : ∀ T, ∃ x > T, E x = 0) (hnz : ∃ r, c r ≠ 0) (N : ℕ) : ∃ r ≥ N, 0 < c r := by
  by_contra h
  push_neg at h
  by_cases hneg : ∃ m ≥ N, c m < 0
  · obtain ⟨m, hmN, hcm⟩ := hneg
    obtain ⟨T, hT⟩ := poly_tail_neg c N m hmN hcm
    obtain ⟨x, hx, hEx⟩ := hz (max T 0)
    have hxT : T < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_right _ _) hx
    have htail := (hasSum_nat_add_iff' N).mpr (hE x)
    have hneg' := htail.neg
    have h1 : -(c ((m - N) + N) * x ^ ((m - N) + N) / ((m - N) + N).factorial) ≤
        -(E x - ∑ i ∈ Finset.range N, c i * x ^ i / i.factorial) :=
      le_hasSum hneg' (m - N) (fun j _ => by
        have := h (j + N) (by omega)
        have : 0 ≤ x ^ (j + N) / ((j+N).factorial : ℝ) := by positivity
        have : c (j + N) * x ^ (j + N) / ((j+N).factorial : ℝ) ≤ 0 := by
          rw [mul_div_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (by assumption) this
        linarith)
    rw [Nat.sub_add_cancel hmN] at h1
    have h2 : ∑ i ∈ Finset.range N, c i * x ^ i / i.factorial ≤
        ∑ r ∈ Finset.range N, |c r| * x ^ r / r.factorial :=
      Finset.sum_le_sum fun i _ => by
        have : 0 ≤ x ^ i / (i.factorial : ℝ) := by positivity
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) this
    have h3 := hT x hxT
    linarith
  · push_neg at hneg
    have hzero : ∀ r ≥ N, c r = 0 := fun r hr => le_antisymm (h r hr) (hneg r hr)
    set p : Polynomial ℝ := ∑ r ∈ Finset.range N,
      Polynomial.C (c r / r.factorial) * Polynomial.X ^ r with hp
    have heval : ∀ x, p.eval x = E x := by
      intro x
      have h1 : HasSum (fun r => c r * x ^ r / r.factorial)
          (∑ r ∈ Finset.range N, c r * x ^ r / r.factorial) :=
        hasSum_sum_of_ne_finset_zero fun r hr => by
          simp at hr; rw [hzero r hr]; simp
      rw [(hE x).unique h1, hp]
      simp [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hp0 : p = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.infinite_of_forall_exists_gt
      intro a
      obtain ⟨x, hx, hEx⟩ := hz a
      exact ⟨x, by simp [Polynomial.IsRoot, heval, hEx], hx⟩
    obtain ⟨r, hr⟩ := hnz
    by_cases hrN : r < N
    · have hc : p.coeff r = c r / r.factorial := by
        rw [hp]; simp; intro h; omega
      rw [hp0, Polynomial.coeff_zero] at hc
      have : (r.factorial : ℝ) ≠ 0 := by positivity
      exact hr (by field_simp at hc; linarith)
    · exact hr (hzero r (by omega))

theorem signedDifference_all_zero_shift (n : ℕ) (h : ∀ r, signedDifference n r = 0) (k : ℕ) :
    ∀ r, signedDifference (n + k) r = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro r
    have := signedDifference_succ (n + k) r
    rw [ih r, ih (r + 1)] at this
    rw [← add_assoc]; linarith

noncomputable def xiEntire (s : ℂ) : ℂ := (1/2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + 1/2

theorem xiEntire_differentiable : Differentiable ℂ xiEntire := by
  unfold xiEntire; have := differentiable_completedZeta₀; fun_prop

theorem iteratedDeriv_xiEntire_half (k : ℕ) :
    iteratedDeriv k xiEntire (1/2 : ℂ) = iteratedDeriv k xiGerm (1/2) := by
  have hev : xiGerm =ᶠ[nhds (1/2 : ℂ)] xiEntire := by
    have hU : {s : ℂ | 0 < s.re ∧ s ≠ 1} ∈ nhds (1/2 : ℂ) := by
      apply IsOpen.mem_nhds
      · exact (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
      · constructor <;> norm_num
    filter_upwards [hU] with s hs
    exact xiGerm_eq_completed₀ s hs.1 hs.2
  exact (hev.iteratedDeriv_eq k).symm

theorem taylorB_summable (R : ℝ) : Summable (fun k : ℕ => taylorB k * R ^ (2 * k)) := by
  have h := Complex.hasSum_taylorSeries_of_entire xiEntire_differentiable (1/2 : ℂ) (1/2 + R)
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b hab => by simpa using hab
  have h2 := (h.summable.comp_injective hinj).mapL Complex.reCLM
  refine h2.congr fun k => ?_
  simp only [Function.comp, Complex.reCLM_apply, iteratedDeriv_xiEntire_half,
    iteratedDeriv_xiGerm_half_eq, add_sub_cancel_left, smul_eq_mul]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem taylorB_bound (y : ℝ) (hy : 0 ≤ y) : ∃ C, ∀ k, |taylorB k| * y ^ k ≤ C := by
  have h := (taylorB_summable (Real.sqrt y)).tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ := h.bddAbove_range
  refine ⟨C, fun k => ?_⟩
  have := hC ⟨k, rfl⟩
  simp only [norm_mul, Real.norm_eq_abs, pow_mul, Real.sq_sqrt hy] at this
  rwa [abs_of_nonneg (pow_nonneg hy k)] at this

theorem fact_add_le (n m : ℕ) : (n+m).factorial ≤ 2^(n+m) * n.factorial * m.factorial := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial]
  have := Nat.choose_le_two_pow (n+m) m
  gcongr

theorem coefficient_shift_summable (n : ℕ) (x : ℝ) :
    Summable (fun m : ℕ => ‖coefficient (n + m) * x ^ m / (m.factorial : ℝ)‖) := by
  set y := 2 * |x| + 1 with hy
  have hy1 : 1 ≤ y := by have := abs_nonneg x; linarith
  obtain ⟨C, hC⟩ := taylorB_bound y (by linarith)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((summable_geometric_two).mul_left (n.factorial * C))
  rw [coefficient_eq_taylorB, norm_div, norm_mul, norm_div, norm_mul, norm_pow]
  simp only [Real.norm_eq_abs]
  have hf := fact_add_le n m
  have hf' : ((n+m).factorial : ℝ) ≤ 2^(n+m) * n.factorial * m.factorial := by exact_mod_cast hf
  have hmf : (0:ℝ) < m.factorial := by positivity
  have hnf : (0:ℝ) < n.factorial := by positivity
  rw [abs_of_pos (by positivity : (0:ℝ) < (n+m).factorial),
    abs_of_pos (by positivity : (0:ℝ) < 8 * 4 ^ (n+m)),
    abs_of_pos hmf]
  have hx : |x| ^ m ≤ y ^ (n + m) * (1/2) ^ m := by
    rw [pow_add, mul_assoc, ← mul_pow]
    have h1 : 1 ≤ y ^ n := one_le_pow₀ hy1
    have h2 : |x| ^ m ≤ (y * (1/2)) ^ m := pow_le_pow_left₀ (abs_nonneg x) (by linarith) m
    have h3 : 0 ≤ (y * (1/2)) ^ m := by positivity
    nlinarith
  have hB := hC (n + m)
  have hT := abs_nonneg (taylorB (n+m))
  have hC0 : 0 ≤ C := le_trans (mul_nonneg hT (pow_nonneg (by linarith) _)) hB
  have h4 : (2:ℝ)^(n+m) / (8 * 4^(n+m)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2:ℝ)^(n+m) ≤ 4^(n+m) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have : (0:ℝ) ≤ 4^(n+m) := by positivity
    linarith
  calc |taylorB (n + m)| * ((n + m).factorial : ℝ) / (8 * 4 ^ (n + m)) * |x| ^ m / m.factorial
      ≤ |taylorB (n + m)| * (2^(n+m) * n.factorial * m.factorial) / (8 * 4 ^ (n + m)) *
          (y ^ (n + m) * (1/2) ^ m) / m.factorial := by gcongr
    _ = n.factorial * (|taylorB (n + m)| * y ^ (n+m)) * (1/2)^m * ((2:ℝ)^(n+m) / (8 * 4^(n+m))) := by
          field_simp
    _ ≤ n.factorial * C * (1/2)^m * 1 := by gcongr
    _ = n.factorial * C * (1/2)^m := by ring

/-- g_n(y) = Σ coefficient(n+m) y^m / m!  (the n-th derivative of G). -/
noncomputable def gfun (n : ℕ) (y : ℝ) : ℝ :=
  ∑' m : ℕ, coefficient (n + m) * y ^ m / (m.factorial : ℝ)

/-- E_n(x) = e^x g_n(-x). -/
noncomputable def Efun (n : ℕ) (x : ℝ) : ℝ := Real.exp x * gfun n (-x)

/-- Cauchy product identity (7) of the written proof. -/
theorem Efun_hasSum (n : ℕ) (x : ℝ) :
    HasSum (fun r => signedDifference n r * x ^ r / (r.factorial : ℝ)) (Efun n x) := by
  have hf := coefficient_shift_summable n (-x)
  have hg : Summable (fun k : ℕ => ‖x ^ k / (k.factorial : ℝ)‖) := by
    have := Real.summable_pow_div_factorial |x|
    refine this.congr fun k => ?_
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0:ℝ) < k.factorial)]
  have h := hasSum_sum_range_mul_of_summable_norm hf hg
  have he : ∑' k : ℕ, x ^ k / (k.factorial : ℝ) = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq
  rw [he] at h
  unfold Efun gfun
  rw [mul_comm]
  have e : (fun r => signedDifference n r * x ^ r / (r.factorial : ℝ)) = (fun r =>
      ∑ k ∈ Finset.range (r + 1),
        coefficient (n + k) * (-x) ^ k / ↑k.factorial * (x ^ (r - k) / ↑(r - k).factorial)) := by
    funext r
    rw [signedDifference_eq_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hc : ((r.choose k : ℕ) : ℝ) * k.factorial * (r - k).factorial = r.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
    have hxr : x ^ r = x ^ k * x ^ (r - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
    rw [← hc, hxr, neg_pow x k]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    have : ((r-k).factorial : ℝ) ≠ 0 := by positivity
    have : (r.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
    field_simp
  rw [e]
  exact h

theorem gfun_hasDerivAt (n : ℕ) (y : ℝ) : HasDerivAt (gfun n) (gfun (n + 1) y) y := by
  set R := |y| + 1
  have hu : Summable (fun m : ℕ => |coefficient (n + m)| * ((m : ℝ) * R ^ (m - 1)) / m.factorial) := by
    rw [← summable_nat_add_iff 1]
    refine (coefficient_shift_summable (n + 1) R).congr fun j => ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : (0:ℝ) < j.factorial),
      abs_of_pos (by positivity : (0:ℝ) < R)]
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [show n + (j + 1) = n + 1 + j by ring]
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    have : ((j:ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hderiv := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-R) R) (y₀ := 0) (y := y) hu isOpen_Ioo
    isPreconnected_Ioo
    (g := fun m z => coefficient (n + m) * z ^ m / (m.factorial : ℝ))
    (g' := fun m z => coefficient (n + m) * ((m : ℝ) * z ^ (m - 1)) / (m.factorial : ℝ))
    (fun m z _ => ((hasDerivAt_pow m z).const_mul _).div_const _)
    (fun m z hz => by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by positivity : (0:ℝ) < m.factorial), Nat.abs_cast]
      have hz' : |z| ≤ R := by rw [abs_le]; exact ⟨hz.1.le, hz.2.le⟩
      gcongr)
    (by simp; linarith [abs_nonneg y]) (by
      refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
      simp at hm; simp [zero_pow hm])
    (by simp only [Set.mem_Ioo]; constructor <;> linarith [neg_abs_le y, le_abs_self y])
  have e : gfun (n + 1) y = ∑' m : ℕ, coefficient (n + m) * ((m : ℝ) * y ^ (m - 1)) / (m.factorial : ℝ) := by
    have hs : Summable (fun m : ℕ => coefficient (n + m) * ((m : ℝ) * y ^ (m - 1)) / (m.factorial : ℝ)) := by
      refine Summable.of_norm_bounded hu fun m => ?_
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by positivity : (0:ℝ) < m.factorial), Nat.abs_cast]
      have hz' : |y| ≤ R := by linarith
      gcongr
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, zero_add]
    unfold gfun
    refine tsum_congr fun j => ?_
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [show n + (j + 1) = n + 1 + j by ring]
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    have : ((j:ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [e]
  exact hderiv

/-- Rolle: unbounded-below zeros of g_n give unbounded-below zeros of g_{n+1}. -/
theorem gfun_zeros_succ (n : ℕ) (h : ∀ T, ∃ y < T, gfun n y = 0) :
    ∀ T, ∃ y < T, gfun (n + 1) y = 0 := by
  intro T
  obtain ⟨b, hb, hb0⟩ := h T
  obtain ⟨a, ha, ha0⟩ := h b
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero ha
    (fun x _ => (gfun_hasDerivAt n x).continuousAt.continuousWithinAt) (by rw [ha0, hb0])
    (fun x _ => gfun_hasDerivAt n x)
  exact ⟨c, lt_trans hc.2 hb, hc0⟩

/-- Ξ(t) = ξ(1/2 + i t), real part. -/
noncomputable def XiFun (t : ℝ) : ℝ := (xiEntire (1/2 + (t : ℂ) * Complex.I)).re

theorem completedRiemannZeta₀_critical_eq_fourier (t : ℝ) :
    completedRiemannZeta₀ (1/2 + (t : ℂ) * Complex.I) =
      FourierTransform.fourier (fun u : ℝ => Real.exp (-(1/4) * u) •
        (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (Real.exp (-u))) (t / (4 * Real.pi)) / 2 := by
  rw [completedRiemannZeta₀_eq_mellin, mellin_eq_fourier]
  have hre : ((1/2 + (t : ℂ) * Complex.I) / 2).re = 1/4 := by simp; norm_num
  have him : ((1/2 + (t : ℂ) * Complex.I) / 2).im = t / 2 := by simp
  rw [hre, him]
  congr 2
  field_simp
  ring_nf

theorem xiEntire_critical (t : ℝ) :
    xiEntire (1/2 + (t : ℂ) * Complex.I) =
      1/2 - (1/4 + (t:ℂ)^2) / 2 * completedRiemannZeta₀ (1/2 + (t : ℂ) * Complex.I) := by
  unfold xiEntire
  ring_nf
  rw [Complex.I_sq]
  ring

theorem XiFun_continuous : Continuous XiFun := by
  unfold XiFun
  exact Complex.continuous_re.comp (xiEntire_differentiable.continuous.comp (by fun_prop))

theorem zeros_of_no_eventual_sign (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ¬ ∃ T, ∀ t > T, 0 < f t) (hneg : ¬ ∃ T, ∀ t > T, f t < 0) :
    ∀ T, ∃ t > T, f t = 0 := by
  intro T
  by_contra hcon
  push_neg at hcon
  have key : ∀ a > T, ∀ b > T, 0 < f a → f b < 0 → False := by
    intro a ha b hb hfa hfb
    have h := intermediate_value_uIcc (a := a) (b := b) hf.continuousOn
    have h0 : (0:ℝ) ∈ Set.uIcc (f a) (f b) := Set.mem_uIcc.mpr (Or.inr ⟨hfb.le, hfa.le⟩)
    obtain ⟨c, hc, hc0⟩ := h h0
    have : T < c := by
      rcases Set.mem_uIcc.mp hc with h | h
      · linarith [h.1]
      · linarith [h.1]
    exact hcon c this hc0
  rcases lt_or_gt_of_ne (hcon (T + 1) (by linarith)) with h | h
  · apply hneg
    refine ⟨T, fun t ht => ?_⟩
    rcases lt_or_gt_of_ne (hcon t ht) with h' | h'
    · exact h'
    · exact (key t ht (T+1) (by linarith) h' h).elim
  · apply hpos
    refine ⟨T, fun t ht => ?_⟩
    rcases lt_or_gt_of_ne (hcon t ht) with h' | h'
    · exact (key (T+1) (by linarith) t ht h h').elim
    · exact h'

/-- The kernel F(u) = e^{-u/4} f_modif(e^{-u}); Λ₀(1/2+it) = 𝓕 F (t/4π) / 2. -/
noncomputable def Fk (u : ℝ) : ℂ :=
  Real.exp (-(1/4) * u) • (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (Real.exp (-u))

theorem completedRiemannZeta₀_critical_eq_Fk (t : ℝ) :
    completedRiemannZeta₀ (1/2 + (t : ℂ) * Complex.I) =
      FourierTransform.fourier Fk (t / (4 * Real.pi)) / 2 :=
  completedRiemannZeta₀_critical_eq_fourier t

theorem Fk_of_neg {u : ℝ} (hu : u < 0) :
    Fk u = ((Real.exp (-(1/4) * u) * (HurwitzZeta.evenKernel 0 (Real.exp (-u)) - 1) : ℝ) : ℂ) := by
  unfold Fk
  rw [f_modif_zero_of_one_lt (by rw [Real.one_lt_exp_iff]; linarith)]
  simp [Complex.real_smul]

theorem Fk_of_pos {u : ℝ} (hu : 0 < u) :
    Fk u = ((Real.exp (-(1/4) * u) * (HurwitzZeta.evenKernel 0 (Real.exp (-u)) - Real.exp (u/2)) : ℝ) : ℂ) := by
  unfold Fk
  rw [f_modif_zero_of_lt_one (Real.exp_pos _)
    (by have := Real.exp_lt_exp.mpr (show -u < 0 by linarith); simpa using this)]
  have : Real.exp (-u) ^ (-(1/2 : ℝ)) = Real.exp (u/2) := by
    rw [← Real.exp_mul]; ring_nf
  rw [this]
  simp [Complex.real_smul]

theorem Fk_even (u : ℝ) : Fk (-u) = Fk u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Fk_of_pos (by linarith), Fk_of_neg hu]
    congr 1
    rw [neg_neg, evenKernel_zero_feq (Real.exp u)]
    have h1 : 1 / Real.exp u = Real.exp (-u) := by rw [Real.exp_neg, one_div]
    have h2 : Real.exp u ^ (1/2 : ℝ) = Real.exp (u/2) := by rw [← Real.exp_mul]; ring_nf
    rw [h1, h2]
    have h3 : Real.exp (-(1/4) * -u) = Real.exp (-(1/4) * u) * Real.exp (u/2) := by
      rw [← Real.exp_add]; ring_nf
    rw [h3]
    have := Real.exp_pos (u/2)
    have h5 : Real.exp (u * (1/2)) * Real.exp (u * (-1/2)) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    field_simp
    ring_nf
    linarith
  · simp
  · rw [Fk_of_neg (by linarith), Fk_of_pos hu]
    congr 1
    rw [neg_neg, evenKernel_zero_feq (Real.exp (-u))]
    have h1 : 1 / Real.exp (-u) = Real.exp u := by rw [Real.exp_neg, one_div, inv_inv]
    have h2 : Real.exp (-u) ^ (1/2 : ℝ) = Real.exp (-u/2) := by rw [← Real.exp_mul]; ring_nf
    rw [h1, h2]
    have h3 : Real.exp (-(1/4) * -u) = Real.exp (-(1/4) * u) * Real.exp (u/2) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : Real.exp (-u/2) = (Real.exp (u/2))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    rw [h3, h4]
    have := Real.exp_pos (u/2)
    field_simp

/-- h(u) = e^{u/4} - e^{-u/4}(θ(e^{-u}) - 1), θ(y) = Σ_n e^{-πn²y} = jacobiTheta (i y).
Holomorphic on |Im u| < π/2; on ℝ it is the inverse Fourier transform of P = Ξ/(t²+1/4):
h(u) = (1/π)∫_ℝ P(t) e^{iut/2} dt (checked numerically). -/
noncomputable def hHardy (u : ℂ) : ℂ :=
  Complex.exp (u / 4) - Complex.exp (-u / 4) * (jacobiTheta (Complex.I * Complex.exp (-u)) - 1)

theorem jacobiTheta_I_mul (t : ℝ) : jacobiTheta (Complex.I * t) = HurwitzZeta.evenKernel 0 t := by
  have h := HurwitzZeta.evenKernel_def 0 t
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_pow two_ne_zero, Complex.exp_zero,
    one_mul] at h
  rw [jacobiTheta_eq_jacobiTheta₂]
  simpa using h.symm

theorem hHardy_ofReal (u : ℝ) :
    hHardy u = ((Real.exp (u/4) - Real.exp (-u/4) *
      (HurwitzZeta.evenKernel 0 (Real.exp (-u)) - 1) : ℝ) : ℂ) := by
  unfold hHardy
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, jacobiTheta_I_mul]
  push_cast
  ring_nf

/-- On u > 0: h(u) = e^{-|u|/4} - Fk(u). -/
theorem hHardy_eq_H_pos {u : ℝ} (hu : 0 < u) : hHardy u = (Real.exp (-u/4) : ℂ) - Fk u := by
  rw [hHardy_ofReal, Fk_of_pos hu, ← Complex.ofReal_sub]
  congr 1
  have h3 : Real.exp (u/4) = Real.exp (-(1/4) * u) * Real.exp (u/2) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (-u/4) = Real.exp (-(1/4) * u) := by ring_nf
  rw [h3, h4]; ring

/-- On u < 0: h(u) = e^{-|u|/4} - Fk(u). -/
theorem hHardy_eq_H_neg {u : ℝ} (hu : u < 0) : hHardy u = (Real.exp (u/4) : ℂ) - Fk u := by
  rw [← Fk_even, Fk_of_pos (by linarith), hHardy_ofReal, ← Complex.ofReal_sub]
  congr 1
  rw [evenKernel_zero_feq (Real.exp (-u))]
  have h1 : 1 / Real.exp (-u) = Real.exp u := by rw [Real.exp_neg, one_div, inv_inv]
  have h2 : Real.exp (-u) ^ (1/2 : ℝ) = Real.exp (-u/2) := by rw [← Real.exp_mul]; ring_nf
  rw [h1, h2, neg_neg]
  have e1 : Real.exp (-u/4) = Real.exp (u/4) * Real.exp (-u/2) := by rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (-(1/4) * -u) = Real.exp (u/4) := by ring_nf
  rw [e3, e1]
  have := Real.exp_pos (-u/2)
  field_simp

theorem f_modif_mellinConvergent (s : ℂ) :
    MellinConvergent (HurwitzZeta.hurwitzEvenFEPair 0).f_modif s :=
  ((HurwitzZeta.hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin s).1

theorem Fk_neg_integrableOn : MeasureTheory.IntegrableOn (fun v : ℝ => Fk (-v)) (Set.Ioi 0) := by
  have hm := f_modif_mellinConvergent (1/4 : ℂ)
  unfold MellinConvergent at hm
  have h2 : MeasureTheory.IntegrableOn (fun x : ℝ => ((x : ℂ) ^ ((1/4 : ℂ) - 1)) •
      (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x) (Set.Ioi (Real.exp 0)) := by
    rw [Real.exp_zero]; exact hm.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  rw [← MeasureTheory.integrableOn_comp_exp_Ioi] at h2
  refine h2.congr_fun (fun v hv => ?_) measurableSet_Ioi
  simp only [Fk, neg_neg]
  rw [show ((1/4 : ℂ) - 1) = ((-3/4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (Real.exp_pos v).le]
  simp only [Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [← Real.exp_mul, ← Real.exp_add]
  ring_nf

theorem Fk_integrableOn_Ioi : MeasureTheory.IntegrableOn Fk (Set.Ioi 0) :=
  Fk_neg_integrableOn.congr_fun (fun v _ => Fk_even v) measurableSet_Ioi

theorem Fk_integrable : MeasureTheory.Integrable Fk := by
  have h0 : MeasureTheory.IntegrableOn Fk (Set.Ioi (-0)) := by simpa using Fk_integrableOn_Ioi
  have h1 : MeasureTheory.IntegrableOn Fk (Set.Iio 0) :=
    h0.comp_neg_Iio.congr_fun (fun v _ => Fk_even v) measurableSet_Iio
  have h2 : MeasureTheory.IntegrableOn Fk (Set.Iic 0) :=
    (integrableOn_Iic_iff_integrableOn_Iio).mpr h1
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
  exact h2.union Fk_integrableOn_Ioi

/-- (R2) moment identity (numerically verified for n = 0, β = 1). -/
theorem hH_im (z : ℂ) (hz : |z.im| < Real.pi / 2) : 0 < (Complex.I * Complex.exp (-z)).im := by
  have hc : 0 < Real.cos z.im := Real.cos_pos_of_mem_Ioo (abs_lt.mp hz |>.imp (by intro h; linarith) id)
  simp [Complex.exp_re]
  positivity

theorem jT_S (τ : ℂ) :
    jacobiTheta τ = 1 / (-Complex.I * τ) ^ (1 / 2 : ℂ) * jacobiTheta (-1 / τ) := by
  rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_functional_equation, jacobiTheta_eq_jacobiTheta₂]
  simp

theorem hHardy_neg (z : ℂ) (hz : |z.im| < Real.pi / 2) : hHardy (-z) = hHardy z := by
  have hp := Real.pi_pos
  unfold hHardy
  rw [jT_S (Complex.I * Complex.exp (-z))]
  have h1 : -Complex.I * (Complex.I * Complex.exp (-z)) = Complex.exp (-z) := by
    rw [← mul_assoc]; simp
  have h2 : -1 / (Complex.I * Complex.exp (-z)) = Complex.I * Complex.exp (- -z) := by
    have := Complex.exp_ne_zero (-z)
    rw [Complex.exp_neg (-z)]
    field_simp
    simp
  have h3 : Complex.exp (-z) ^ (1/2 : ℂ) = Complex.exp (-z/2) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp]
    · ring_nf
    · have := abs_lt.mp hz; simp; linarith
    · have := abs_lt.mp hz; simp; linarith
  rw [h1, h2, h3]
  have e1 : Complex.exp (- -z/4) = Complex.exp (z/4) := by ring_nf
  have e2 : Complex.exp (-z/4) * (1 / Complex.exp (-z/2)) = Complex.exp (z/4) := by
    rw [one_div, ← Complex.exp_neg, ← Complex.exp_add]; ring_nf
  rw [e1, mul_sub, mul_sub, ← mul_assoc, e2]
  ring

theorem hHardy_diff (z : ℂ) (hz : |z.im| < Real.pi / 2) : DifferentiableAt ℂ hHardy z := by
  unfold hHardy
  have h := (differentiableAt_jacobiTheta (hH_im z hz)).comp z
    (f := fun z => Complex.I * Complex.exp (-z)) (by fun_prop)
  have h' : DifferentiableAt ℂ (fun u => jacobiTheta (Complex.I * Complex.exp (-u))) z := h
  fun_prop

theorem hHardy_bound_neg (β : ℝ) (h0 : 0 ≤ β) (h1 : β < Real.pi / 2) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, |z.im| ≤ β → z.re ≤ 0 → ‖hHardy z‖ ≤ C * Real.exp (-|z.re| / 4) := by
  have hp := Real.pi_pos
  set a := Real.pi * Real.cos β with ha
  have hcβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have ha0 : 0 < a := by positivity
  have he : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  set D := 2 / (1 - Real.exp (-a)) with hD
  have hD0 : 0 < D := div_pos two_pos (by linarith)
  refine ⟨1 + D / a, by positivity, fun z hz hr => ?_⟩
  have hz' : |z.im| < Real.pi / 2 := by linarith
  have him := hH_im z hz'
  have hX : 1 ≤ Real.exp (-z.re) := Real.one_le_exp (by linarith)
  have hcz : Real.cos β ≤ Real.cos z.im := by
    rw [← Real.cos_abs z.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hz
  have hi : (Complex.I * Complex.exp (-z)).im = Real.exp (-z.re) * Real.cos z.im := by
    simp [Complex.exp_re]
  have hge : a * Real.exp (-z.re) ≤ Real.pi * (Complex.I * Complex.exp (-z)).im := by
    rw [hi, ha]
    have := mul_le_mul_of_nonneg_left hcz (by positivity : 0 ≤ Real.pi * Real.exp (-z.re))
    linarith
  have hge1 : a ≤ Real.pi * (Complex.I * Complex.exp (-z)).im := by nlinarith
  have hb := norm_jacobiTheta_sub_one_le him
  have hb2 : ‖jacobiTheta (Complex.I * Complex.exp (-z)) - 1‖ ≤ D * (1 / (a * Real.exp (-z.re))) := by
    refine hb.trans ?_
    have k1 : Real.exp (-Real.pi * (Complex.I * Complex.exp (-z)).im) ≤ Real.exp (-a) :=
      Real.exp_le_exp.mpr (by linarith)
    have k2 : Real.exp (-Real.pi * (Complex.I * Complex.exp (-z)).im) ≤ 1 / (a * Real.exp (-z.re)) := by
      have q : 0 < a * Real.exp (-z.re) := by positivity
      have : Real.exp (-Real.pi * (Complex.I * Complex.exp (-z)).im) ≤ Real.exp (-(a * Real.exp (-z.re))) :=
        Real.exp_le_exp.mpr (by linarith)
      refine this.trans ?_
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le q (by linarith [Real.add_one_le_exp (a * Real.exp (-z.re))])
    have : 2 / (1 - Real.exp (-Real.pi * (Complex.I * Complex.exp (-z)).im)) ≤ D :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    exact mul_le_mul this k2 (Real.exp_pos _).le hD0.le
  unfold hHardy
  rw [abs_of_nonpos hr]
  have n1 : ‖Complex.exp (z/4)‖ = Real.exp (- -z.re/4) := by
    rw [Complex.norm_exp]; congr 1; simp
  have n2 : ‖Complex.exp (-z/4)‖ = Real.exp (-z.re/4) := by
    rw [Complex.norm_exp]; congr 1; simp
  calc _ ≤ ‖Complex.exp (z/4)‖ + ‖Complex.exp (-z/4)‖ * ‖jacobiTheta (Complex.I * Complex.exp (-z)) - 1‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ Real.exp (- -z.re/4) + Real.exp (-z.re/4) * (D * (1 / (a * Real.exp (-z.re)))) := by
        rw [n1, n2]; gcongr
    _ = Real.exp (- -z.re/4) + D / a * (Real.exp (-z.re/4) * Real.exp (z.re)) := by
        rw [Real.exp_neg z.re]; field_simp
    _ ≤ Real.exp (- -z.re/4) + D / a * Real.exp (- -z.re/4) := by
        rw [← Real.exp_add]
        gcongr
        linarith
    _ = _ := by ring

theorem hHardy_bound (β : ℝ) (h0 : 0 ≤ β) (h1 : β < Real.pi / 2) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, |z.im| ≤ β → ‖hHardy z‖ ≤ C * Real.exp (-|z.re| / 4) := by
  obtain ⟨C, hC, h⟩ := hHardy_bound_neg β h0 h1
  refine ⟨C, hC, fun z hz => ?_⟩
  rcases le_total z.re 0 with hr | hr
  · exact h z hz hr
  · have := h (-z) (by simpa using hz) (by simpa using hr)
    rw [hHardy_neg z (by linarith)] at this
    simpa using this

theorem jT_hasSum (τ : ℂ) (h : 0 < τ.im) :
    HasSum (fun n : ℤ => Complex.exp (Real.pi * Complex.I * n ^ 2 * τ)) (jacobiTheta τ) := by
  have := hasSum_jacobiTheta₂_term 0 h
  rw [← jacobiTheta_eq_jacobiTheta₂] at this
  simpa [jacobiTheta₂_term] using this

theorem exp_add_int (z : ℂ) (n : ℤ) : Complex.exp (z + n * (2 * Real.pi * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem jT_add_one (τ : ℂ) (h : 0 < τ.im) :
    jacobiTheta (τ + 1) = 2 * jacobiTheta (4 * τ) - jacobiTheta τ := by
  have s1 := jT_hasSum τ h
  have h4 : 0 < (4 * τ).im := by simp; exact h
  have s4 := jT_hasSum _ h4
  have h1 : 0 < (τ + 1).im := by simpa using h
  have s2 := jT_hasSum _ h1
  have key : HasSum (fun n : ℤ => Complex.exp (Real.pi * Complex.I * n ^ 2 * (τ + 1)) +
      Complex.exp (Real.pi * Complex.I * n ^ 2 * τ)) (2 * jacobiTheta (4 * τ)) := by
    have hinj : Function.Injective (fun n : ℤ => 2 * n) := fun a b hab => by simpa using hab
    refine (hinj.hasSum_iff ?_).mp ?_
    · intro n hn
      have : Odd n := by
        rcases Int.even_or_odd n with ⟨k, hk⟩ | ho
        · exact absurd ⟨k, by simp; omega⟩ hn
        · exact ho
      obtain ⟨k, rfl⟩ := this
      have : Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * (τ + 1)) =
          - Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * τ) := by
        have e : (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * (τ + 1)) =
          Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * τ + Real.pi * Complex.I +
            ((2 * k ^ 2 + 2 * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [e, exp_add_int, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [this]; ring
    · refine (s4.mul_left 2).congr_fun ?_
      intro n
      have e : (Real.pi * Complex.I * ((2 * n : ℤ) : ℂ) ^ 2 * (τ + 1)) =
          Real.pi * Complex.I * (n : ℂ) ^ 2 * (4 * τ) +
            ((2 * n ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      simp only [Function.comp]
      rw [e, exp_add_int]
      have e2 : (Real.pi * Complex.I * ((2 * n : ℤ) : ℂ) ^ 2 * τ) =
          Real.pi * Complex.I * (n : ℂ) ^ 2 * (4 * τ) := by push_cast; ring
      rw [e2]; ring
  have := key.unique (s2.add s1)
  linear_combination -this

theorem im_neg_inv (τ : ℂ) (h0 : τ ≠ 0) (h : ‖τ‖ / 2 ≤ τ.im) : 1 / (2 * ‖τ‖) ≤ (-1 / τ).im := by
  have hn : 0 < ‖τ‖ := norm_pos_iff.mpr h0
  have : (-1 / τ).im = τ.im / ‖τ‖ ^ 2 := by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq]; ring
  rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem jT_exp_bound (y : ℝ) (hy : 1 ≤ y) (τ : ℂ) (h : y ≤ τ.im) :
    ‖jacobiTheta τ - 1‖ ≤ 4 * (1 / (Real.pi * y)) := by
  have hp := Real.pi_gt_three
  refine (norm_jacobiTheta_sub_one_le (by linarith)).trans ?_
  have hq : 3 ≤ Real.pi * τ.im := by nlinarith
  have hq' : Real.pi * y ≤ Real.pi * τ.im := by gcongr
  have k : Real.exp (-Real.pi * τ.im) ≤ 1 / (1 + Real.pi * τ.im) := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp (Real.pi * τ.im)])
  have k1 : 1 / (1 + Real.pi * τ.im) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have k2 : 1 / (1 + Real.pi * τ.im) ≤ 1 / (Real.pi * y) :=
    one_div_le_one_div_of_le (by nlinarith) (by linarith)
  have k3 : 2 / (1 - Real.exp (-Real.pi * τ.im)) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  exact mul_le_mul k3 (k.trans k2) (Real.exp_pos _).le (by norm_num)

theorem norm_cpow_half (τ : ℂ) (h0 : τ ≠ 0) :
    ‖(-Complex.I * τ) ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖τ‖ := by
  have := Complex.norm_cpow_of_ne_zero (z := -Complex.I * τ) (by simp [h0]) (1/2)
  rw [this]; simp [Real.sqrt_eq_rpow]

theorem jT_cusp_zero (τ : ℂ) (h0 : τ ≠ 0) (hr : ‖τ‖ ≤ 1/8) (h : ‖τ‖ / 2 ≤ τ.im) :
    1 / (2 * Real.sqrt ‖τ‖) ≤ ‖jacobiTheta τ‖ := by
  have hn : 0 < ‖τ‖ := norm_pos_iff.mpr h0
  have hp := Real.pi_gt_three
  have h1 := im_neg_inv τ h0 h
  have h2 : 1 ≤ 1 / (2 * ‖τ‖) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h3 := jT_exp_bound (1 / (2 * ‖τ‖)) h2 _ h1
  have h4 : 4 * (1 / (Real.pi * (1 / (2 * ‖τ‖)))) ≤ 1 / 2 := by
    have : 4 * (1 / (Real.pi * (1 / (2 * ‖τ‖)))) = 8 * ‖τ‖ / Real.pi := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]; nlinarith
  have h5 : 1 / 2 ≤ ‖jacobiTheta (-1 / τ)‖ := by
    have := norm_sub_norm_le (1:ℂ) (1 - jacobiTheta (-1/τ))
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
    linarith
  rw [jT_S τ, norm_mul, norm_div, norm_cpow_half τ h0, norm_one]
  have hs : 0 < Real.sqrt ‖τ‖ := by positivity
  calc 1 / (2 * Real.sqrt ‖τ‖) = 1 / Real.sqrt ‖τ‖ * (1/2) := by field_simp
    _ ≤ _ := by gcongr

theorem jT_cusp_one (τ : ℂ) (h0 : τ ≠ 0) (hr : ‖τ‖ ≤ 1/8) (h : ‖τ‖ / 2 ≤ τ.im) :
    ‖jacobiTheta (τ + 1)‖ ≤ 40 := by
  have hn : 0 < ‖τ‖ := norm_pos_iff.mpr h0
  have hp := Real.pi_gt_three
  have him : 0 < τ.im := by linarith
  have h1 := im_neg_inv τ h0 h
  have h1' := im_neg_inv (4 * τ) (by simp [h0]) (by simp; linarith)
  have e4 : ‖4 * τ‖ = 4 * ‖τ‖ := by simp
  rw [e4] at h1'
  have h2' : 1 ≤ 1 / (2 * (4 * ‖τ‖)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h2 : 1 / (2 * (4 * ‖τ‖)) ≤ 1 / (2 * ‖τ‖) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have b1 := jT_exp_bound _ h2' _ h1'
  have b2 := jT_exp_bound _ h2' _ (h2.trans h1)
  rw [jT_add_one τ him, jT_S τ, jT_S (4 * τ)]
  have hc : (-Complex.I * (4 * τ)) ^ (1/2 : ℂ) = 2 * (-Complex.I * τ) ^ (1/2 : ℂ) := by
    have hne : -Complex.I * τ ≠ 0 := by simp [h0]
    rw [show -Complex.I * (4 * τ) = ((4:ℝ) : ℂ) * (-Complex.I * τ) by push_cast; ring]
    rw [Complex.cpow_def_of_ne_zero (by simp [h0]), Complex.cpow_def_of_ne_zero hne,
      Complex.log_ofReal_mul (by norm_num) hne, add_mul, Complex.exp_add]
    congr 1
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    have e : ((2 * Real.log 2 : ℝ) : ℂ) * (1/2) = (Real.log 2 : ℝ) := by push_cast; ring
    rw [e, ← Complex.ofReal_exp, Real.exp_log two_pos]; norm_num
  have hw : (-Complex.I * τ) ^ (1/2 : ℂ) ≠ 0 := by
    rw [← norm_pos_iff, norm_cpow_half τ h0]; positivity
  rw [hc]
  have : 2 * (1 / (2 * (-Complex.I * τ) ^ (1/2 : ℂ)) * jacobiTheta (-1 / (4 * τ))) -
      1 / (-Complex.I * τ) ^ (1/2 : ℂ) * jacobiTheta (-1 / τ) =
      1 / (-Complex.I * τ) ^ (1/2 : ℂ) * ((jacobiTheta (-1 / (4 * τ)) - 1) - (jacobiTheta (-1 / τ) - 1)) := by
    field_simp; ring
  rw [this, norm_mul, norm_div, norm_cpow_half τ h0]
  have b3 := (norm_sub_le (jacobiTheta (-1 / (4 * τ)) - 1) (jacobiTheta (-1 / τ) - 1)).trans (add_le_add b1 b2)
  have b4 : 4 * (1 / (Real.pi * (1 / (2 * (4 * ‖τ‖))))) ≤ 32 / 3 * ‖τ‖ := by
    have : 4 * (1 / (Real.pi * (1 / (2 * (4 * ‖τ‖))))) = 32 * ‖τ‖ / Real.pi := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]; nlinarith
  have hs : 0 < Real.sqrt ‖τ‖ := by positivity
  have hs1 : Real.sqrt ‖τ‖ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hs2 := Real.mul_self_sqrt hn.le
  rw [norm_one, one_div, inv_mul_le_iff₀ hs]
  nlinarith

open MeasureTheory Filter Topology in
theorem exp_abs_integrable (c : ℝ) (hc : 0 < c) : Integrable (fun x : ℝ => Real.exp (-(c * |x|))) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-(c * |x|))) (Set.Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 hc).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp [abs_of_pos (Set.mem_Ioi.mp hx)]
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-(c * |x|))) (Set.Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have := IntegrableOn.comp_neg_Iio (c := (0:ℝ)) (f := fun x : ℝ => Real.exp (-(c * |x|))) (by simpa using h1)
    simpa using this
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
  exact h2.union h1

open MeasureTheory Filter Topology in
theorem contour_shift (g : ℂ → ℂ) (β C c : ℝ) (hc : 0 < c)
    (hd : ∀ z : ℂ, |z.im| ≤ |β| → DifferentiableAt ℂ g z)
    (hb : ∀ z : ℂ, |z.im| ≤ |β| → ‖g z‖ ≤ C * Real.exp (-(c * |z.re|))) :
    ∫ x : ℝ, g (x + β * Complex.I) = ∫ x : ℝ, g x := by
  have hstrip : ∀ y ∈ Set.uIcc 0 β, |y| ≤ |β| := by
    intro y hy
    simpa using Set.abs_sub_left_of_mem_uIcc hy
  have hint : ∀ b : ℝ, |b| ≤ |β| → Integrable (fun x : ℝ => g (x + b * Complex.I)) := by
    intro b hb'
    refine Integrable.mono' ((exp_abs_integrable c hc).const_mul C) ?_ ?_
    · apply Continuous.aestronglyMeasurable
      rw [continuous_iff_continuousAt]
      intro x
      exact ContinuousAt.comp (g := g) (f := fun x : ℝ => (x + b * Complex.I : ℂ)) (hd _ (by simpa using hb')).continuousAt (by fun_prop)
    · refine Eventually.of_forall (fun x => ?_)
      simpa using hb (x + b * Complex.I) (by simpa using hb')
  have h0 := hint 0 (by simp)
  have h1 := hint β le_rfl
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
  have t0 := intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have t1 := intervalIntegral_tendsto_integral h1 tendsto_neg_atTop_atBot tendsto_id
  have tv : ∀ s : ℝ, |s| = 1 → Tendsto (fun R : ℝ => ∫ y in (0:ℝ)..β, g ((s * R : ℝ) + y * Complex.I)) atTop (𝓝 0) := by
    intro s hs
    have hz : Tendsto (fun R : ℝ => C * Real.exp (-(c * |R|)) * |β - 0|) atTop (𝓝 0) := by
      have : Tendsto (fun R : ℝ => Real.exp (-(c * |R|))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_abs_atTop_atTop.const_mul_atTop hc)
      simpa using (this.const_mul C).mul_const |β - 0|
    refine squeeze_zero_norm (fun R => ?_) hz
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    have := hb ((s * R : ℝ) + y * Complex.I) (by simpa using hstrip y (Set.uIoc_subset_uIcc hy))
    simpa [abs_mul, hs] using this
  have hrect : ∀ R : ℝ, (∫ x in (-R)..R, g (x + β * Complex.I)) = (∫ x in (-R)..R, g x) +
      Complex.I * (∫ y in (0:ℝ)..β, g (((1:ℝ) * R : ℝ) + y * Complex.I)) -
      Complex.I * (∫ y in (0:ℝ)..β, g (((-1:ℝ) * R : ℝ) + y * Complex.I)) := by
    intro R
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (⟨-R, 0⟩) (⟨R, β⟩)
      (fun z hz => (hd z (hstrip _ hz.2)).differentiableWithinAt)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul] at this
    simp only [one_mul, neg_mul]
    linear_combination -this
  have t2 := (t0.add ((tv 1 (by simp)).const_mul Complex.I)).sub ((tv (-1) (by simp)).const_mul Complex.I)
  simp only [mul_zero, add_zero, sub_zero] at t2
  refine tendsto_nhds_unique t1 (t2.congr (fun R => ?_))
  exact (hrect R).symm

theorem hG_cont (β : ℝ) (h : |β| < Real.pi / 2) : Continuous (fun u : ℝ => hHardy (u + β * Complex.I)) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact ContinuousAt.comp (g := hHardy) (f := fun x : ℝ => (x + β * Complex.I : ℂ))
    (hHardy_diff _ (by simpa using h)).continuousAt (by fun_prop)

theorem hG_int (β : ℝ) (h : |β| < Real.pi / 2) :
    MeasureTheory.Integrable (fun u : ℝ => hHardy (u + β * Complex.I)) := by
  obtain ⟨C, hC, hb⟩ := hHardy_bound |β| (abs_nonneg _) h
  refine MeasureTheory.Integrable.mono' ((exp_abs_integrable (1/4) (by norm_num)).const_mul C)
    (hG_cont β h).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have := hb (x + β * Complex.I) (by simp)
  refine this.trans (le_of_eq ?_)
  simp; ring_nf; simp

noncomputable def Qh (v : ℝ) : ℂ := FourierTransform.fourier (fun u : ℝ => hHardy u) v

theorem Qh_shift (β : ℝ) (h : |β| < Real.pi / 2) (v : ℝ) :
    FourierTransform.fourier (fun u : ℝ => hHardy (u + β * Complex.I)) v =
      (Real.exp (-(2 * Real.pi * β * v)) : ℂ) * Qh v := by
  obtain ⟨C, hC, hb⟩ := hHardy_bound |β| (abs_nonneg _) h
  have := contour_shift (fun z => Complex.exp (-2 * Real.pi * v * z * Complex.I) * hHardy z) β
    (Real.exp (2 * Real.pi * |v| * |β|) * C) (1/4) (by norm_num)
    (fun z hz => by
      have := hHardy_diff z (by linarith)
      fun_prop)
    (fun z hz => by
      rw [norm_mul, mul_assoc (Real.exp _)]
      have hp := Real.pi_pos
      refine mul_le_mul ?_ ((hb z hz).trans (le_of_eq (by congr 2; ring))) (norm_nonneg _) (Real.exp_pos _).le
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have e : (-2 * Real.pi * v * z * Complex.I).re = 2 * Real.pi * (v * z.im) := by
        simp; ring
      rw [e, mul_assoc (2 * Real.pi)]
      have : v * z.im ≤ |v| * |β| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      gcongr)
  unfold Qh
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have e1 : (fun x : ℝ => Complex.exp (-2 * Real.pi * v * (x + β * Complex.I) * Complex.I) * hHardy (x + β * Complex.I))
      = fun x : ℝ => (Real.exp (2 * Real.pi * β * v) : ℂ) * (Complex.exp (((-2 * Real.pi * x * v : ℝ) : ℂ) * Complex.I) • hHardy (x + β * Complex.I)) := by
    funext x
    rw [smul_eq_mul, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    linear_combination (-2 * Real.pi * v * β : ℂ) * Complex.I_mul_I
  have e2 : (fun x : ℝ => Complex.exp (-2 * Real.pi * v * x * Complex.I) * hHardy x)
      = fun x : ℝ => (Complex.exp (((-2 * Real.pi * x * v : ℝ) : ℂ) * Complex.I) • hHardy x) := by
    funext x
    rw [smul_eq_mul]
    congr 2
    push_cast; ring
  rw [e1, MeasureTheory.integral_const_mul, e2] at this
  rw [← this, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

theorem Qh_decay (β : ℝ) (h0 : 0 ≤ β) (h : β < Real.pi / 2) :
    ∃ C, 0 ≤ C ∧ ∀ v, ‖Qh v‖ ≤ C * Real.exp (-(2 * Real.pi * β * |v|)) := by
  have key : ∀ b : ℝ, |b| = β → ∃ C, 0 ≤ C ∧ ∀ v, Real.exp (-(2 * Real.pi * b * v)) * ‖Qh v‖ ≤ C := by
    intro b hb
    refine ⟨∫ u : ℝ, ‖hHardy (u + b * Complex.I)‖, MeasureTheory.integral_nonneg fun _ => norm_nonneg _, fun v => ?_⟩
    have := Qh_shift b (by rw [hb]; exact h) v
    have h2 : ‖FourierTransform.fourier (fun u : ℝ => hHardy (u + b * Complex.I)) v‖ ≤
        ∫ u : ℝ, ‖hHardy (u + b * Complex.I)‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    exact h2
  obtain ⟨C1, p1, h1⟩ := key β (abs_of_nonneg h0)
  obtain ⟨C2, p2, h2⟩ := key (-β) (by rw [abs_neg, abs_of_nonneg h0])
  refine ⟨C1 + C2, by positivity, fun v => ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  rcases le_total 0 v with hv | hv
  · have := h2 v
    rw [abs_of_nonneg hv]
    rw [show -(2 * Real.pi * -β * v) = 2 * Real.pi * β * v by ring] at this
    linarith
  · have := h1 v
    rw [abs_of_nonpos hv]
    rw [show -(2 * Real.pi * β * v) = 2 * Real.pi * β * -v by ring] at this
    linarith

theorem Qh_cont : Continuous Qh := by
  have h := hG_int 0 (by simp; positivity)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) h

theorem Qh_exp_int (β : ℝ) (h : |β| < Real.pi / 2) :
    MeasureTheory.Integrable (fun v : ℝ => Real.exp (-(2 * Real.pi * β * v)) * ‖Qh v‖) := by
  obtain ⟨b, hb1, hb2⟩ := exists_between h
  have hp := Real.pi_pos
  obtain ⟨C, hC, hd⟩ := Qh_decay b (by linarith [abs_nonneg β]) hb2
  refine MeasureTheory.Integrable.mono' ((exp_abs_integrable (2 * Real.pi * (b - |β|)) (by
    have : 0 < b - |β| := by linarith
    positivity)).const_mul C)
    (Continuous.aestronglyMeasurable (by have := Qh_cont; fun_prop)) (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : Real.exp (-(2 * Real.pi * β * v)) ≤ Real.exp (2 * Real.pi * (|β| * |v|)) := by
    apply Real.exp_le_exp.mpr
    have := neg_abs_le (β * v)
    rw [abs_mul] at this
    nlinarith
  calc _ ≤ Real.exp (2 * Real.pi * (|β| * |v|)) * (C * Real.exp (-(2 * Real.pi * b * |v|))) :=
        mul_le_mul h1 (hd v) (norm_nonneg _) (Real.exp_pos _).le
    _ = C * (Real.exp (2 * Real.pi * (|β| * |v|)) * Real.exp (-(2 * Real.pi * b * |v|))) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem hHardy_inv (β : ℝ) (h : |β| < Real.pi / 2) (u : ℝ) :
    hHardy (u + β * Complex.I) = ∫ v : ℝ, Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-(2 * Real.pi * β * v)) : ℂ) * Qh v) := by
  have e : FourierTransform.fourier (fun u : ℝ => hHardy (u + β * Complex.I)) =
      fun v => (Real.exp (-(2 * Real.pi * β * v)) : ℂ) * Qh v := funext (Qh_shift β h)
  have hi : MeasureTheory.Integrable (FourierTransform.fourier (fun u : ℝ => hHardy (u + β * Complex.I))) := by
    rw [e]
    refine (Qh_exp_int β h).mono (Continuous.aestronglyMeasurable (by have := Qh_cont; fun_prop)) ?_
    refine Filter.Eventually.of_forall fun v => le_of_eq ?_
    rw [norm_mul, Complex.norm_real, norm_mul, norm_norm]
  have := MeasureTheory.Integrable.fourierInv_fourier_eq (hG_int β h) hi (v := u) (hG_cont β h).continuousAt
  rw [← this, e, Real.fourierInv_eq']
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have e3 : 2 * Real.pi * inner ℝ v u = 2 * Real.pi * v * u := by
    simp; ring
  simp only [e3, smul_eq_mul]

theorem xiEntire_critical_eq (t : ℝ) :
    xiEntire (1/2 + (t : ℂ) * Complex.I) = xiGerm (1/2 + (t : ℂ) * Complex.I) := by
  rw [xiGerm_eq_completed₀ _ (by simp) (by
    intro h; have := congrArg Complex.re h; norm_num at this)]
  rfl

theorem xiGerm_critical_symm (t : ℝ) :
    xiGerm (1/2 + ((-t : ℝ) : ℂ) * Complex.I) = xiGerm (1/2 + (t : ℂ) * Complex.I) := by
  rw [← xiGerm_one_sub (1/2 + (t : ℂ) * Complex.I) (by simp) (by simp; norm_num)]
  congr 1; push_cast; ring

theorem XiFun_even (t : ℝ) : XiFun (-t) = XiFun t := by
  unfold XiFun
  rw [xiEntire_critical_eq, xiEntire_critical_eq, xiGerm_critical_symm]

theorem XiFun_ofReal (t : ℝ) : xiEntire (1/2 + (t : ℂ) * Complex.I) = (XiFun t : ℂ) := by
  have h : (starRingEnd ℂ) (xiEntire (1/2 + (t : ℂ) * Complex.I)) = xiEntire (1/2 + (t : ℂ) * Complex.I) := by
    rw [xiEntire_critical_eq, ← xiGerm_conj, ← xiGerm_critical_symm]
    congr 1
    apply Complex.ext <;> simp
  unfold XiFun
  exact (Complex.conj_eq_iff_re.mp h).symm

theorem denom_ne (v : ℝ) : ((4 * Real.pi * v : ℂ) ^ 2 + 1/4) ≠ 0 := by
  have h : (0:ℝ) < (4 * Real.pi * v) ^ 2 + 1/4 := by positivity
  have h2 := Complex.ofReal_ne_zero.mpr h.ne'
  push_cast at h2
  exact h2

open MeasureTheory in
theorem fourier_integrand_int (f : ℝ → ℂ) (hf : Integrable f) (v : ℝ) :
    Integrable (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * v : ℝ) : ℂ) * Complex.I) • f u) := by
  have hc : Continuous (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * v : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  refine hf.mono (AEStronglyMeasurable.smul hc.aestronglyMeasurable hf.1)
    (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

open MeasureTheory in
theorem exp_abs_fourier (v : ℝ) :
    Integrable (fun u : ℝ => (Real.exp (-(1/4 * |u|)) : ℂ)) ∧
    FourierTransform.fourier (fun u : ℝ => (Real.exp (-(1/4 * |u|)) : ℂ)) v =
      2 / ((4 * Real.pi * v) ^ 2 + 1/4) := by
  have hI : Integrable (fun u : ℝ => (Real.exp (-(1/4 * |u|)) : ℂ)) :=
    (exp_abs_integrable (1/4) (by norm_num)).ofReal
  refine ⟨hI, ?_⟩
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hJ := fourier_integrand_int _ hI v
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ)) hJ.integrableOn hJ.integrableOn]
  set a : ℂ := -1/4 - 2 * Real.pi * v * Complex.I with ha
  set b : ℂ := 1/4 - 2 * Real.pi * v * Complex.I with hb
  have har : a.re < 0 := by simp [ha]; norm_num
  have hbr : 0 < b.re := by simp [hb]
  have e1 : ∫ u : ℝ in Set.Iic 0, Complex.exp (((-2 * Real.pi * u * v : ℝ) : ℂ) * Complex.I) • (Real.exp (-(1/4 * |u|)) : ℂ)
      = 1 / b := by
    rw [setIntegral_congr_fun (g := fun u : ℝ => Complex.exp (b * u)) measurableSet_Iic, integral_exp_mul_complex_Iic hbr]
    · simp
    · intro u hu
      simp only [smul_eq_mul]
      rw [abs_of_nonpos (Set.mem_Iic.mp hu), Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; rw [hb]; push_cast; ring
  have e2 : ∫ u : ℝ in Set.Ioi 0, Complex.exp (((-2 * Real.pi * u * v : ℝ) : ℂ) * Complex.I) • (Real.exp (-(1/4 * |u|)) : ℂ)
      = -1 / a := by
    rw [setIntegral_congr_fun (g := fun u : ℝ => Complex.exp (a * u)) measurableSet_Ioi, integral_exp_mul_complex_Ioi har]
    · simp
    · intro u hu
      simp only [smul_eq_mul]
      rw [abs_of_pos (Set.mem_Ioi.mp hu), Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; rw [ha]; push_cast; ring
  rw [e1, e2]
  have ha0 : a ≠ 0 := fun h => by rw [h] at har; simp at har
  have hb0 : b ≠ 0 := fun h => by rw [h] at hbr; simp at hbr
  rw [div_add_div _ _ hb0 ha0, div_eq_div_iff (mul_ne_zero hb0 ha0) (denom_ne v), ha, hb]
  ring_nf
  simp only [Complex.I_sq]
  ring

noncomputable def qh (v : ℝ) : ℝ := 4 * XiFun (4 * Real.pi * v) / ((4 * Real.pi * v) ^ 2 + 1/4)

open MeasureTheory in
theorem Qh_eq (v : ℝ) : Qh v = (qh v : ℂ) := by
  have hp := Real.pi_pos
  obtain ⟨hI, hE⟩ := exp_abs_fourier v
  have hF : FourierTransform.fourier Fk v = 2 * completedRiemannZeta₀ (1/2 + ((4 * Real.pi * v : ℝ) : ℂ) * Complex.I) := by
    rw [completedRiemannZeta₀_critical_eq_Fk]
    rw [mul_div_cancel_left₀ _ (by positivity)]; ring
  have hX := xiEntire_critical (4 * Real.pi * v)
  rw [XiFun_ofReal] at hX
  have hd := denom_ne v
  have hs : Qh v = FourierTransform.fourier (fun u : ℝ => (Real.exp (-(1/4 * |u|)) : ℂ)) v - FourierTransform.fourier Fk v := by
    unfold Qh
    simp only [Real.fourier_real_eq_integral_exp_smul]
    rw [← integral_sub (fourier_integrand_int _ hI v) (fourier_integrand_int _ Fk_integrable v)]
    apply integral_congr_ae
    have h0 : ∀ᵐ u : ℝ, u ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with u hu
    rw [← smul_sub]
    congr 1
    rcases lt_or_gt_of_ne hu with h | h
    · rw [hHardy_eq_H_neg h, abs_of_neg h]; congr 3; ring
    · rw [hHardy_eq_H_pos h, abs_of_pos h]; congr 3; ring
  rw [hs, hE, hF]
  unfold qh
  push_cast at hX ⊢
  rw [hX, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
  ring

theorem qh_sign (σ T : ℝ) (hT : ∀ t > T, 0 < σ * XiFun t) (v : ℝ) (hv : |T| < |v|) : 0 ≤ σ * qh v := by
  have hp := Real.pi_gt_three
  have h1 : XiFun (4 * Real.pi * v) = XiFun (4 * Real.pi * |v|) := by
    rcases abs_choice v with h | h <;> rw [h]
    rw [mul_neg, XiFun_even]
  have h2 := hT (4 * Real.pi * |v|) (by nlinarith [le_abs_self T, abs_nonneg T, abs_nonneg v])
  unfold qh
  rw [h1]
  have : σ * (4 * XiFun (4 * Real.pi * |v|) / ((4 * Real.pi * v) ^ 2 + 1/4)) =
    4 * (σ * XiFun (4 * Real.pi * |v|)) / ((4 * Real.pi * v) ^ 2 + 1/4) := by ring
  rw [this]
  positivity

open MeasureTheory in
theorem hHardy_sup_bound (σ : ℝ) (hσ : |σ| = 1) (T : ℝ) (hT : ∀ t > T, 0 < σ * XiFun t) :
    ∃ K, 0 ≤ K ∧ ∀ β : ℝ, 0 ≤ β → β < Real.pi / 2 → ∀ u : ℝ,
      ‖hHardy (u + β * Complex.I)‖ ≤ K + ‖hHardy (β * Complex.I)‖ := by
  have hp := Real.pi_pos
  obtain ⟨C, hC, hd⟩ := Qh_decay 0 le_rfl (by positivity)
  have hq : ∀ v, |qh v| ≤ C := by
    intro v
    have := hd v
    rw [Qh_eq, Complex.norm_real] at this
    simpa using this
  set W := Real.exp (Real.pi * Real.pi * |T|) with hW
  set S := Set.Icc (-|T|) |T| with hS
  refine ⟨∫ v : ℝ, S.indicator (fun _ => W * (2 * C)) v, integral_nonneg fun v => Set.indicator_nonneg (fun _ _ => by positivity) _, ?_⟩
  intro β h0 h1 u
  have hβ : |β| < Real.pi / 2 := by rwa [abs_of_nonneg h0]
  have hint := Qh_exp_int β hβ
  have hnq : ∀ v, ‖Qh v‖ = |qh v| := fun v => by rw [Qh_eq, Complex.norm_real, Real.norm_eq_abs]
  simp only [hnq] at hint
  have hqc : Continuous qh := by
    have : qh = fun v => (Qh v).re := by funext v; rw [Qh_eq, Complex.ofReal_re]
    rw [this]; exact Complex.continuous_re.comp Qh_cont
  have hint2 : Integrable (fun v : ℝ => Real.exp (-(2 * Real.pi * β * v)) * qh v) := by
    refine hint.mono (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun v => le_of_eq ?_)
    simp
  have hA : ‖hHardy (u + β * Complex.I)‖ ≤ ∫ v : ℝ, Real.exp (-(2 * Real.pi * β * v)) * |qh v| := by
    rw [hHardy_inv β hβ u]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext v
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, hnq, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hB : hHardy (β * Complex.I) = ((∫ v : ℝ, Real.exp (-(2 * Real.pi * β * v)) * qh v : ℝ) : ℂ) := by
    have := hHardy_inv β hβ 0
    simp only [Complex.ofReal_zero, zero_add, mul_zero, zero_mul, Complex.exp_zero, one_mul] at this
    rw [this, ← integral_complex_ofReal]
    congr 1
    funext v
    rw [Qh_eq]; push_cast; rfl
  have hSint : Integrable (S.indicator (fun _ : ℝ => W * (2 * C))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [hS]))
  have hmain : ∫ v : ℝ, Real.exp (-(2 * Real.pi * β * v)) * |qh v| ≤
      ∫ v : ℝ, (S.indicator (fun _ => W * (2 * C)) v + σ * (Real.exp (-(2 * Real.pi * β * v)) * qh v)) := by
    refine integral_mono hint (hSint.add (hint2.const_mul σ)) (fun v => ?_)
    have habs : |σ * qh v| = |qh v| := by rw [abs_mul, hσ, one_mul]
    have he := Real.exp_pos (-(2 * Real.pi * β * v))
    by_cases hv : v ∈ S
    · simp only [Set.indicator_of_mem hv]
      have hv' : |v| ≤ |T| := abs_le.mpr hv
      have hwW : Real.exp (-(2 * Real.pi * β * v)) ≤ W := by
        apply Real.exp_le_exp.mpr
        have a1 : -(β * v) ≤ β * |v| := by nlinarith [neg_abs_le v]
        have a2 : β * |v| ≤ Real.pi / 2 * |T| := by gcongr
        nlinarith
      have b1 : |qh v| - σ * qh v ≤ 2 * C := by
        have := neg_abs_le (σ * qh v)
        rw [habs] at this
        linarith [hq v]
      have b2 : Real.exp (-(2 * Real.pi * β * v)) * (|qh v| - σ * qh v) ≤ W * (2 * C) :=
        (mul_le_mul_of_nonneg_left b1 he.le).trans (by gcongr)
      linarith
    · simp only [Set.indicator_of_notMem hv]
      have hv' : |T| < |v| := by
        by_contra hcon
        exact hv (abs_le.mp (not_lt.mp hcon))
      have := qh_sign σ T hT v hv'
      rw [← habs, abs_of_nonneg this]
      linarith
  rw [integral_add hSint (hint2.const_mul σ), integral_const_mul] at hmain
  refine hA.trans (hmain.trans ?_)
  gcongr
  rw [hB, Complex.norm_real, Real.norm_eq_abs]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, hσ, one_mul]

noncomputable def tauH (β : ℝ) : ℂ := Complex.I * Complex.exp (-(β * Complex.I)) - 1

theorem tauH_re (β : ℝ) : (tauH β).re = Real.sin β - 1 := by
  simp [tauH, Complex.exp_im]

theorem tauH_im (β : ℝ) : (tauH β).im = Real.cos β := by
  simp [tauH, Complex.exp_re]

theorem tauH_facts (β : ℝ) (h0 : 0 ≤ β) (h1 : β < Real.pi / 2) :
    tauH β ≠ 0 ∧ ‖tauH β‖ / 2 ≤ (tauH β).im := by
  have hc : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hs1 := Real.sin_le_one β
  have hsc := Real.sin_sq_add_cos_sq β
  refine ⟨fun h => ?_, ?_⟩
  · have := tauH_im β; rw [h] at this; simp at this; linarith
  · rw [tauH_im, div_le_iff₀ two_pos]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Complex.sq_norm, Complex.normSq_apply, tauH_re, tauH_im]
    nlinarith

theorem hHardy_at_one (β : ℝ) (h0 : 0 ≤ β) (h1 : β < Real.pi / 2) (hs : ‖tauH β‖ ≤ 1/16) :
    ‖hHardy (β * Complex.I)‖ ≤ 42 := by
  obtain ⟨hne, him⟩ := tauH_facts β h0 h1
  have := jT_cusp_one _ hne (by linarith) him
  have e : tauH β + 1 = Complex.I * Complex.exp (-(β * Complex.I)) := by unfold tauH; ring
  rw [e] at this
  unfold hHardy
  have n1 : ‖Complex.exp (β * Complex.I / 4)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have n2 : ‖Complex.exp (-(β * Complex.I) / 4)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, n1, n2]
  have := norm_sub_le (jacobiTheta (Complex.I * Complex.exp (-(β * Complex.I)))) 1
  rw [norm_one] at this
  linarith

theorem hHardy_at_two (β : ℝ) (h0 : 0 ≤ β) (h1 : β < Real.pi / 2) (hs : ‖tauH β‖ ≤ 1/16) :
    1 / (2 * Real.sqrt (2 * ‖tauH β‖)) - 2 ≤ ‖hHardy (((-Real.log 2 : ℝ) : ℂ) + β * Complex.I)‖ := by
  obtain ⟨hne, him⟩ := tauH_facts β h0 h1
  have hn : ‖2 * tauH β‖ = 2 * ‖tauH β‖ := by simp
  have := jT_cusp_zero (2 * tauH β) (by simp [hne]) (by rw [hn]; linarith) (by rw [hn]; simp; linarith)
  rw [← jacobiTheta_two_add, hn] at this
  set z : ℂ := ((-Real.log 2 : ℝ) : ℂ) + β * Complex.I with hz
  have e : 2 + 2 * tauH β = Complex.I * Complex.exp (-z) := by
    have : Complex.exp (-z) = 2 * Complex.exp (-(β * Complex.I)) := by
      rw [show -z = ((Real.log 2 : ℝ) : ℂ) + -(β * Complex.I) by rw [hz]; push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log two_pos]
      norm_num
    rw [this]; unfold tauH; ring
  rw [e] at this
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hzr : z.re = -Real.log 2 := by
    rw [hz, Complex.add_re, Complex.ofReal_re]; simp
  have n1 : ‖Complex.exp (z / 4)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have : (z / 4).re = z.re / 4 := by simp
    rw [this, hzr]; linarith
  have n2 : 1 ≤ ‖Complex.exp (-z / 4)‖ := by
    rw [Complex.norm_exp]
    apply Real.one_le_exp
    have : (-z / 4).re = -z.re / 4 := by simp
    rw [this, hzr]; linarith
  have k1 := norm_sub_norm_le (Complex.exp (-z / 4) * (jacobiTheta (Complex.I * Complex.exp (-z)) - 1)) (Complex.exp (z / 4))
  rw [norm_sub_rev, norm_mul] at k1
  have k2 := norm_sub_norm_le (jacobiTheta (Complex.I * Complex.exp (-z))) 1
  rw [norm_one] at k2
  have k3 : ‖jacobiTheta (Complex.I * Complex.exp (-z)) - 1‖ ≤
      ‖Complex.exp (-z / 4)‖ * ‖jacobiTheta (Complex.I * Complex.exp (-z)) - 1‖ :=
    le_mul_of_one_le_left (norm_nonneg _) n2
  unfold hHardy
  linarith

theorem tauH_small (ε : ℝ) (hε : 0 < ε) : ∃ β : ℝ, 0 ≤ β ∧ β < Real.pi / 2 ∧ ‖tauH β‖ < ε := by
  have hc : Continuous (fun β : ℝ => ‖tauH β‖) := by unfold tauH; fun_prop
  have h0 : ‖tauH (Real.pi / 2)‖ = 0 := by
    rw [norm_eq_zero]
    apply Complex.ext
    · rw [tauH_re]; simp
    · rw [tauH_im]; simp
  have h1 : ∀ᶠ β in nhds (Real.pi / 2), ‖tauH β‖ < ε :=
    hc.continuousAt.eventually_lt continuousAt_const (by rw [h0]; exact hε)
  have h2 : Set.Ioo 0 (Real.pi / 2) ∈ nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) :=
    Ioo_mem_nhdsLT (by positivity)
  obtain ⟨β, hβ1, hβ2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and h2).exists
  exact ⟨β, hβ2.1.le, hβ2.2, hβ1⟩

/-- Core of Hardy's theorem: Ξ is not eventually of one strict sign (σ = ±1). -/
theorem hardy_core (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : ¬ ∃ T, ∀ t > T, 0 < σ * XiFun t := by
  rintro ⟨T, hT⟩
  obtain ⟨K, hK, hb⟩ := hHardy_sup_bound σ (by rcases hσ with rfl | rfl <;> simp) T hT
  set L := K + 45 with hL
  have hL0 : 0 < L := by linarith
  obtain ⟨β, h0, h1, h2⟩ := tauH_small (min (1/16) (1 / (8 * L ^ 2))) (by positivity)
  have h3 : ‖tauH β‖ ≤ 1/16 := (h2.trans_le (min_le_left _ _)).le
  have h4 : ‖tauH β‖ < 1 / (8 * L ^ 2) := h2.trans_le (min_le_right _ _)
  have h5 := hHardy_at_two β h0 h1 h3
  have h6 := hHardy_at_one β h0 h1 h3
  have h7 := hb β h0 h1 (-Real.log 2)
  have hpos : 0 < ‖tauH β‖ := norm_pos_iff.mpr (tauH_facts β h0 h1).1
  have h8 : Real.sqrt (2 * ‖tauH β‖) ≤ 1 / (2 * L) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have : (1 / (2 * L)) ^ 2 = 2 * (1 / (8 * L ^ 2)) := by field_simp; norm_num
    rw [this]; linarith
  have h9 : L ≤ 1 / (2 * Real.sqrt (2 * ‖tauH β‖)) := by
    rw [le_div_iff₀ (by positivity)]
    calc L * (2 * Real.sqrt (2 * ‖tauH β‖)) ≤ L * (2 * (1 / (2 * L))) := by gcongr
      _ = 1 := by field_simp
  linarith

/-- Hardy's theorem (1914): Ξ has arbitrarily large real zeros. -/
theorem hardy_zeros : ∀ T, ∃ t > T, XiFun t = 0 :=
  zeros_of_no_eventual_sign XiFun XiFun_continuous
    (fun ⟨T, hT⟩ => hardy_core 1 (Or.inl rfl) ⟨T, fun t ht => by simpa using hT t ht⟩)
    (fun ⟨T, hT⟩ => hardy_core (-1) (Or.inr rfl) ⟨T, fun t ht => by
      have := hT t ht; linarith⟩)

/-- Identity (5): G(-4t²) = Ξ(t)/8. -/
theorem xiEntire_hasSum_even (z : ℂ) :
    HasSum (fun k : ℕ => ((2 * k).factorial : ℂ)⁻¹ * (z - 1/2) ^ (2 * k) *
      iteratedDeriv (2 * k) xiGerm (1/2)) (xiEntire z) := by
  have h := Complex.hasSum_taylorSeries_of_entire xiEntire_differentiable (1/2 : ℂ) z
  simp only [iteratedDeriv_xiEntire_half] at h
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b hab => by simpa using hab
  rw [← hinj.hasSum_iff] at h
  · convert h using 1
    all_goals first
      | rfl
      | (funext k; simp only [Function.comp, smul_eq_mul, mul_assoc])
  · rintro x hx
    have hodd : x % 2 = 1 := by
      by_contra hc
      exact hx ⟨x / 2, by simp; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
    simp only [smul_eq_mul, iteratedDeriv_xiGerm_half_odd, mul_zero]

theorem gfun_zero_XiFun (t : ℝ) : gfun 0 (-4 * t ^ 2) = XiFun t / 8 := by
  have h := (xiEntire_hasSum_even (1/2 + (t : ℂ) * Complex.I)).mapL Complex.reCLM
  have h2 : HasSum (fun k : ℕ => taylorB k * (-t ^ 2) ^ k)
      (xiEntire (1/2 + (t : ℂ) * Complex.I)).re := by
    convert h using 1
    all_goals first
      | rfl
      | skip
    funext k
    simp only [Complex.reCLM_apply, iteratedDeriv_xiGerm_half_eq, add_sub_cancel_left]
    rw [mul_pow, pow_mul Complex.I, Complex.I_sq, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    rw [neg_pow, pow_mul]
    field_simp
  unfold gfun XiFun
  rw [← h2.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun m => ?_
  rw [coefficient_eq_taylorB, zero_add]
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [show -4 * t ^ 2 = 4 * (-t^2) by ring, mul_pow]
  field_simp

theorem gfun_zeros (n : ℕ) : ∀ T, ∃ y < T, gfun n y = 0 := by
  induction n with
  | zero =>
    intro T
    obtain ⟨t, ht, h0⟩ := hardy_zeros (|T| + 1)
    refine ⟨-4 * t ^ 2, ?_, by rw [gfun_zero_XiFun, h0]; simp⟩
    have h1 : 1 ≤ t := by linarith [abs_nonneg T]
    have : t ≤ t ^ 2 := by nlinarith
    linarith [neg_abs_le T]
  | succ n ih => exact gfun_zeros_succ n ih

theorem xiGerm_two_ne_zero : xiGerm 2 ≠ 0 := by
  unfold xiGerm
  have h1 : (-2 / 2 : ℂ) = -1 := by norm_num
  have h2 : (2 / 2 : ℂ) = 1 := by norm_num
  rw [h1, h2, Complex.cpow_neg_one, Complex.Gamma_one, riemannZeta_two]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  norm_num [this]

/-- Infinitely many nonzero coefficients (via Hardy zeros: otherwise G is a polynomial with
infinitely many roots, so all coefficients vanish and ξ(2) = 0). -/
theorem coefficient_frequently_ne (n : ℕ) : ∃ m ≥ n, coefficient m ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  set p : Polynomial ℝ := ∑ r ∈ Finset.range n,
    Polynomial.C (coefficient r / r.factorial) * Polynomial.X ^ r with hp
  have heval : ∀ y, p.eval y = gfun 0 y := by
    intro y
    have h1 : HasSum (fun r => coefficient (0 + r) * y ^ r / r.factorial)
        (∑ r ∈ Finset.range n, coefficient (0 + r) * y ^ r / r.factorial) :=
      hasSum_sum_of_ne_finset_zero fun r hr => by
        simp at hr; rw [zero_add, hcon r hr]; simp
    unfold gfun
    rw [h1.tsum_eq, hp]
    simp [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_forall_exists_lt
    intro a
    obtain ⟨x, hx, hEx⟩ := gfun_zeros 0 a
    exact ⟨x, by simp [Polynomial.IsRoot, heval, hEx], hx⟩
  have hall : ∀ r, coefficient r = 0 := by
    intro r
    by_cases hrN : r < n
    · have hc : p.coeff r = coefficient r / r.factorial := by
        rw [hp]; simp; intro h; omega
      rw [hp0, Polynomial.coeff_zero] at hc
      have : (r.factorial : ℝ) ≠ 0 := by positivity
      field_simp at hc; linarith
    · exact hcon r (by omega)
  have hB : ∀ k, taylorB k = 0 := by
    intro k
    have := hall k
    rw [coefficient_eq_taylorB] at this
    have h8 : (8 * (4:ℝ) ^ k) ≠ 0 := by positivity
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp at this
    rw [mul_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hf
  have hs := xiEntire_hasSum_even 2
  simp only [iteratedDeriv_xiGerm_half_eq, hB, mul_zero, Complex.ofReal_zero] at hs
  have h0 : xiEntire 2 = 0 := hs.unique hasSum_zero
  have h2 : xiGerm 2 = xiEntire 2 := xiGerm_eq_completed₀ 2 (by norm_num) (by norm_num)
  exact xiGerm_two_ne_zero (h2.trans h0)

theorem signedDifference_exists_ne (n : ℕ) : ∃ r, signedDifference n r ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨m, hm, hc⟩ := coefficient_frequently_ne n
  apply hc
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  rw [← signedDifference_zero]
  exact signedDifference_all_zero_shift n h k 0

/-- Hardy + Rolle: E_n has zeros at arbitrarily large positive x. -/
theorem Efun_zeros (n : ℕ) : ∀ T, ∃ x > T, Efun n x = 0 := by
  intro T
  obtain ⟨y, hy, h0⟩ := gfun_zeros n (-T)
  exact ⟨-y, by linarith, by simp [Efun, h0]⟩

theorem signedDifference_pos_unbounded (n N : ℕ) : ∃ r ≥ N, 0 < signedDifference n r :=
  osc_of_zeros _ _ (Efun_hasSum n) (Efun_zeros n) (signedDifference_exists_ne n) N

theorem signedDifference_neg_unbounded (n N : ℕ) : ∃ r ≥ N, signedDifference n r < 0 := by
  obtain ⟨r, hr, h⟩ := osc_of_zeros (fun r => -signedDifference n r) (fun x => -Efun n x)
    (fun x => by
      have := (Efun_hasSum n x).neg
      have e : (fun r => -signedDifference n r * x ^ r / (r.factorial : ℝ)) =
          -(fun r => signedDifference n r * x ^ r / (r.factorial : ℝ)) := by
        funext r; simp only [Pi.neg_apply]; ring
      rw [e]; exact this)
    (fun T => by
      obtain ⟨x, hx, h⟩ := Efun_zeros n T
      exact ⟨x, hx, by simp [h]⟩)
    (by
      obtain ⟨r, hr⟩ := signedDifference_exists_ne n
      exact ⟨r, by simpa using hr⟩) N
  exact ⟨r, hr, by linarith⟩

end Prove2MeWangYangXiFixedIndexOscillation.Proof_fixed_index_oscillation

open Prove2MeWangYangXiFixedIndexOscillation.Proof_fixed_index_oscillation

theorem Prove2MeWangYangXiFixedIndexOscillation.fixed_index_oscillation (n : ℕ) :
    {r : ℕ | 0 < signedDifference n r}.Infinite ∧
    {r : ℕ | signedDifference n r < 0}.Infinite := ⟨infinite_of_unbounded _ (signedDifference_pos_unbounded n),
   infinite_of_unbounded _ (signedDifference_neg_unbounded n)⟩
