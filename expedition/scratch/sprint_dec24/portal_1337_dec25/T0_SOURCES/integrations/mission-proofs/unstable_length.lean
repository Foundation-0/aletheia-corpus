-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeSteinerbergerFlatTorusLength.Proof_unstable_length.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeSteinerbergerFlatTorusLength

open Prove2MeSteinerbergerFlatTorusLength

open scoped BigOperators

namespace Prove2MeSteinerbergerFlatTorusLength.Proof_unstable_length

lemma aux_int (a : ℝ) (k : ℤ) :
    (∫ t in (0 : ℝ)..1, Real.cos (2*Real.pi*(a+t*(k:ℝ)))) =
      if k = 0 then Real.cos (2*Real.pi*a) else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hk : (k:ℝ) ≠ 0 := by exact_mod_cast h
    have hc : 2*Real.pi*(k:ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk
    have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
        (fun t : ℝ => Real.sin (2*Real.pi*(a+t*(k:ℝ))) / (2*Real.pi*(k:ℝ)))
        (Real.cos (2*Real.pi*(a+t*(k:ℝ)))) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => 2*Real.pi*(a+t*(k:ℝ))) (2*Real.pi*(1*(k:ℝ))) t :=
        (((hasDerivAt_id t).mul_const (k:ℝ)).const_add a).const_mul (2*Real.pi)
      have h2 := h1.sin.div_const (2*Real.pi*(k:ℝ))
      rw [one_mul, mul_div_assoc, div_self hc, mul_one] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h3 : 2*Real.pi*(a+1*(k:ℝ)) = 2*Real.pi*(a+0*(k:ℝ)) + (k:ℝ)*(2*Real.pi) := by ring
    rw [h3, Real.sin_add_int_mul_two_pi, sub_self]

lemma aux_avg (m N : ℕ) (x : Coordinates (m+2)) (v : Direction (m+2)) :
    average (family m N) x v =
      (∑ i : Fin m, if v (Fin.castAdd 2 i) = 0 then
        Real.cos (2*Real.pi*x (Fin.castAdd 2 i)) else 0) +
      Real.exp (-((N : ℝ)^2)) *
        (if (N:ℤ) * v (Fin.castSucc (Fin.last m)) + v (Fin.last (m+1)) = 0 then
          Real.cos (2*Real.pi*((N : ℝ)*x (Fin.castSucc (Fin.last m))+x (Fin.last (m+1))))
          else 0) := by
  unfold average family
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_finset_sum
      (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => aux_int _ _)
  · congr 1
    rw [← aux_int]
    congr 1
    funext t
    congr 1
    push_cast
    ring

lemma aux_ite (p : Prop) [Decidable p] (y : ℝ) :
    |if p then Real.cos y else 0| ≤ if p then (1:ℝ) else 0 := by
  split_ifs
  · exact Real.abs_cos_le_one y
  · simp

lemma aux_bound (m N : ℕ) (x : Coordinates (m+2)) (v : Direction (m+2)) :
    |average (family m N) x v| ≤
      (∑ i : Fin m, if v (Fin.castAdd 2 i) = 0 then (1:ℝ) else 0) +
      Real.exp (-((N : ℝ)^2)) *
        (if (N:ℤ) * v (Fin.castSucc (Fin.last m)) + v (Fin.last (m+1)) = 0 then (1:ℝ)
          else 0) := by
  rw [aux_avg]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => aux_ite _ _)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (aux_ite _ _) (Real.exp_pos _).le

lemma aux_sum_le (m : ℕ) (v : Direction (m+2)) :
    (∑ i : Fin m, if v (Fin.castAdd 2 i) = 0 then (1:ℝ) else 0) ≤ m := by
  calc _ ≤ ∑ i : Fin m, (1:ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
    _ = m := by simp

lemma aux_le (m N : ℕ) (x : Coordinates (m+2)) (v : Direction (m+2)) :
    |average (family m N) x v| ≤ (m:ℝ) + Real.exp (-((N : ℝ)^2)) := by
  refine (aux_bound m N x v).trans (add_le_add (aux_sum_le m v) ?_)
  have := Real.exp_pos (-((N : ℝ)^2))
  split_ifs <;> linarith

lemma aux_eq (m N : ℕ) (x : Coordinates (m+2)) (v : Direction (m+2))
    (h : (m:ℝ) + Real.exp (-((N : ℝ)^2)) ≤ |average (family m N) x v|) :
    (∀ i : Fin m, v (Fin.castAdd 2 i) = 0) ∧
      (N:ℤ) * v (Fin.castSucc (Fin.last m)) + v (Fin.last (m+1)) = 0 := by
  have hb := h.trans (aux_bound m N x v)
  have hs := aux_sum_le m v
  have he := Real.exp_pos (-((N : ℝ)^2))
  constructor
  · intro i
    by_contra hi
    have hlt : (∑ i : Fin m, if v (Fin.castAdd 2 i) = 0 then (1:ℝ) else 0) <
        ∑ i : Fin m, (1:ℝ) := by
      apply Finset.sum_lt_sum
      · intro j _
        split_ifs <;> norm_num
      · exact ⟨i, Finset.mem_univ _, by rw [if_neg hi]; norm_num⟩
    have hm : ∑ i : Fin m, (1:ℝ) = m := by simp
    split_ifs at hb <;> linarith
  · by_contra hi
    rw [if_neg hi] at hb
    linarith

def wv (m N : ℕ) : Direction (m+2) := fun i =>
  if i = Fin.castSucc (Fin.last m) then 1 else if i = Fin.last (m+1) then -(N:ℤ) else 0

lemma wv_a (m N : ℕ) (i : Fin m) : wv m N (Fin.castAdd 2 i) = 0 := by
  have := i.isLt
  unfold wv
  rw [if_neg, if_neg]
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega

lemma wv_b (m N : ℕ) : wv m N (Fin.castSucc (Fin.last m)) = 1 := by
  simp [wv]

lemma wv_c (m N : ℕ) : wv m N (Fin.last (m+1)) = -(N:ℤ) := by
  unfold wv
  rw [if_neg, if_pos rfl]
  intro h
  have := congrArg Fin.val h
  simp at this

lemma aux_sumsq (m : ℕ) (v : Direction (m+2)) (h : ∀ i : Fin m, v (Fin.castAdd 2 i) = 0) :
    ∑ i, ((v i : ℤ) : ℝ)^2 =
      (v (Fin.castSucc (Fin.last m)) : ℝ)^2 + (v (Fin.last (m+1)) : ℝ)^2 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have : ∑ i : Fin m, ((v (Fin.castSucc (Fin.castSucc i)) : ℤ) : ℝ)^2 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h' : v (Fin.castSucc (Fin.castSucc i)) = 0 := h i
    rw [h']
    simp
  rw [this, zero_add]

lemma wv_ne (m N : ℕ) : wv m N ≠ 0 := by
  intro h
  have := congrFun h (Fin.castSucc (Fin.last m))
  rw [wv_b] at this
  simp at this

lemma wv_avg (m N : ℕ) :
    |average (family m N) (fun _ => 0) (wv m N)| = (m:ℝ) + Real.exp (-((N : ℝ)^2)) := by
  rw [aux_avg]
  simp only [wv_a, wv_b, wv_c]
  have := Real.exp_pos (-((N : ℝ)^2))
  simp
  positivity

end Prove2MeSteinerbergerFlatTorusLength.Proof_unstable_length

open Prove2MeSteinerbergerFlatTorusLength.Proof_unstable_length

theorem Prove2MeSteinerbergerFlatTorusLength.unstable_length (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    let f := family m N
    (∃ x : Coordinates (m+2), ∃ v : Direction (m+2), Primitive v ∧
      Maximizes f x v ∧ |average f x v|=(m : ℝ)+Real.exp (-((N : ℝ)^2)) ∧
      length v=Real.sqrt (1+(N : ℝ)^2)) ∧
    (∀ x : Coordinates (m+2), ∀ v : Direction (m+2), Primitive v → Maximizes f x v →
      Real.sqrt (1+(N : ℝ)^2) ≤ length v) := by
  intro f
  constructor
  · refine ⟨fun _ => 0, wv m N, ⟨wv_ne m N, ?_⟩, ⟨wv_ne m N, ?_⟩, wv_avg m N, ?_⟩
    · intro g hg
      have := hg (Fin.castSucc (Fin.last m))
      rw [wv_b] at this
      exact Int.isUnit_iff.mp (isUnit_of_dvd_one this)
    · intro y w _
      rw [wv_avg]
      exact aux_le m N y w
    · unfold length
      rw [aux_sumsq m _ (wv_a m N), wv_b, wv_c]
      congr 1
      push_cast
      ring
  · intro x v hv hmax
    have h1 := hmax.2 (fun _ => 0) (wv m N) (wv_ne m N)
    rw [wv_avg] at h1
    obtain ⟨h2, h3⟩ := aux_eq m N x v h1
    unfold length
    apply Real.sqrt_le_sqrt
    rw [aux_sumsq m v h2]
    have h4 : v (Fin.last (m+1)) = -((N:ℤ) * v (Fin.castSucc (Fin.last m))) := by linarith
    have h5 : v (Fin.castSucc (Fin.last m)) ≠ 0 := by
      intro h0
      apply hv.1
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [h4, h0]; simp
      · refine Fin.lastCases ?_ (fun k => ?_) j
        · exact h0
        · exact h2 k
    have h6 : (1:ℤ) ≤ (v (Fin.castSucc (Fin.last m)))^2 := by
      have := sq_pos_of_ne_zero h5
      linarith
    have h7 : (1:ℝ) ≤ (v (Fin.castSucc (Fin.last m)) : ℝ)^2 := by exact_mod_cast h6
    rw [h4]
    push_cast
    nlinarith [sq_nonneg (N:ℝ), mul_nonneg (sq_nonneg (N:ℝ)) (sub_nonneg.mpr h7)]
