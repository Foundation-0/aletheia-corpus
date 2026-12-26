-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeDArcaisDistinctZeros.Proof_infinitely_many_distinct_zeros.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeDArcaisDistinctZeros

open Prove2MeDArcaisDistinctZeros

open scoped BigOperators

namespace Prove2MeDArcaisDistinctZeros.Proof_infinitely_many_distinct_zeros

noncomputable def sg (k : ℕ) : ℝ := ∑ d ∈ k.divisors, (d : ℝ)

noncomputable def R : ℕ → Polynomial ℝ
  | 0 => 1
  | (n+1) => Polynomial.C (1/((n:ℝ)+1)) * Polynomial.X * ∑ j : Fin (n+1), Polynomial.C (sg (j.val+1)) * R (n - j.val)
termination_by n => n
decreasing_by omega

lemma R_succ (n : ℕ) : R (n+1) = Polynomial.C (1/((n:ℝ)+1)) * Polynomial.X * ∑ j ∈ Finset.range (n+1), Polynomial.C (sg (j+1)) * R (n - j) := by
  rw [R, ← Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (sg (j+1)) * R (n - j))]

lemma value_zero (x : ℂ) : value x 0 = 1 := by
  unfold value
  rw [Nat.strongRecOn_eq]
  simp

lemma value_succ (x : ℂ) (n : ℕ) : value x (n+1) = x/((n:ℂ)+1) * ∑ j ∈ Finset.range (n+1), value x (n - j) * (sg (j+1) : ℂ) := by
  conv_lhs => unfold value
  rw [Nat.strongRecOn_eq]
  rw [dif_neg (Nat.succ_ne_zero n)]
  rw [← Fin.sum_univ_eq_sum_range (fun j => value x (n - j) * (sg (j+1) : ℂ))]
  simp [sg, value]

lemma value_eq (x : ℂ) (n : ℕ) : value x n = ((R n).map (algebraMap ℝ ℂ)).eval x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [value_zero, R]; simp
    · rw [value_succ, R_succ]
      simp only [Polynomial.map_mul, Polynomial.map_sum, Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_C, Polynomial.eval_X]
      rw [Finset.sum_congr rfl (fun j hj => by rw [ih (n-j) (by omega)])]
      rw [Finset.sum_congr rfl (fun j hj => mul_comm _ _)]
      simp
      left
      ring

lemma coeff_zero_succ (n : ℕ) : (R (n+1)).coeff 0 = 0 := by
  rw [R_succ]; simp [Polynomial.mul_coeff_zero]

lemma coeff_succ (n k : ℕ) : (R (n+1)).coeff (k+1) = (1/((n:ℝ)+1)) * ∑ j ∈ Finset.range (n+1), sg (j+1) * (R (n - j)).coeff k := by
  rw [R_succ, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul]

lemma prodT (q : Polynomial ℂ) (h0 : q.coeff 0 ≠ 0) : ∃ T : Multiset ℂ, q = Polynomial.C (q.coeff 0) * (T.map (fun t => 1 + Polynomial.C t * Polynomial.X)).prod ∧ ∀ t ∈ T, t ≠ 0 ∧ q.eval (-1/t) = 0 := by
  have hq : q ≠ 0 := by rintro rfl; simp at h0
  have hz : ∀ z ∈ q.roots, z ≠ 0 := by
    rintro z hz rfl
    have := (Polynomial.mem_roots hq).1 hz
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at this
    exact h0 this
  have key : ∀ Z : Multiset ℂ, (∀ z ∈ Z, z ≠ 0) → (Z.map (fun a => Polynomial.X - Polynomial.C a)).prod = Polynomial.C ((Z.map (fun a => -a)).prod) * ((Z.map (fun a => -1/a)).map (fun t => 1 + Polynomial.C t * Polynomial.X)).prod := by
    intro Z
    induction Z using Multiset.induction_on with
    | empty => intro _; simp
    | cons a Z ih =>
      intro h
      have ha : a ≠ 0 := h a (by simp)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [ih (fun z hz => h z (by simp [hz]))]
      have : (Polynomial.X - Polynomial.C a : Polynomial ℂ) = Polynomial.C (-a) * (1 + Polynomial.C (-1/a) * Polynomial.X) := by
        rw [mul_add, ← mul_assoc, ← Polynomial.C_mul]
        have : -a * (-1/a) = 1 := by field_simp
        rw [this]; simp; ring
      rw [this, Polynomial.C_mul]; ring
  have hs := (IsAlgClosed.splits q).eq_prod_roots
  rw [key _ hz, ← mul_assoc, ← Polynomial.C_mul] at hs
  refine ⟨q.roots.map (fun a => -1/a), ?_, ?_⟩
  · have h1 : ∀ T : Multiset ℂ, ((T.map (fun t => 1 + Polynomial.C t * Polynomial.X)).prod : Polynomial ℂ).coeff 0 = 1 := by
      intro T
      induction T using Multiset.induction_on with
      | empty => simp
      | cons a Z ih => simp [Polynomial.mul_coeff_zero, ih]
    have h2 : q.coeff 0 = q.leadingCoeff * ((q.roots.map (fun a => -a)).prod) := by
      conv_lhs => rw [hs]
      rw [Polynomial.coeff_C_mul, h1, mul_one]
    rw [h2]; exact hs
  · intro t ht
    obtain ⟨z, hz', rfl⟩ := Multiset.mem_map.1 ht
    have hz0 := hz z hz'
    refine ⟨by simp [hz0], ?_⟩
    have : -1/(-1/z) = z := by field_simp
    rw [this]
    exact (Polynomial.mem_roots hq).1 hz'

lemma key (X D : ℝ) (hX : 0 ≤ X) (hD : 0 ≤ D) (T : Multiset ℂ) (hT : ∀ t ∈ T, 0 ≤ t.re ∨ (‖t‖ ≤ D ∧ 3 ≤ ‖t‖ * X)) :
    ∃ (P : Polynomial ℂ) (M : ℕ) (A : ℝ), P = (T.map (fun t => 1 + Polynomial.C t * Polynomial.X)).prod ∧ P.coeff 0 = 1 ∧ 0 ≤ A ∧ (2:ℝ)^M ≤ ‖P.eval (X:ℂ)‖ ∧ A ≤ (P.coeff 1).re + M * D ∧
      ((P.coeff 1)^3 - 3 * P.coeff 1 * P.coeff 2 + 3 * P.coeff 3).re ≤ A^3 + M * D^3 := by
  induction T using Multiset.induction_on with
  | empty => exact ⟨1, 0, 0, by simp, by simp, le_refl _, by simp, by simp [Polynomial.coeff_one], by simp [Polynomial.coeff_one]⟩
  | cons t T ih =>
    obtain ⟨P, M, A, hP, h0, hA, hM, h1, h3⟩ := ih (fun s hs => hT s (by simp [hs]))
    have c0 : ((1 + Polynomial.C t * Polynomial.X) * P).coeff 0 = 1 := by
      simp [Polynomial.mul_coeff_zero, h0]
    have cs : ∀ k, ((1 + Polynomial.C t * Polynomial.X) * P).coeff (k+1) = P.coeff (k+1) + t * P.coeff k := by
      intro k
      rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    have c1 := cs 0
    have c2 := cs 1
    have c3 := cs 2
    norm_num at c1 c2 c3
    rw [h0, mul_one] at c1
    have e3 : ((P.coeff 1 + t)^3 - 3 * (P.coeff 1 + t) * (P.coeff 2 + t * P.coeff 1) + 3 * (P.coeff 3 + t * P.coeff 2)) = ((P.coeff 1)^3 - 3 * P.coeff 1 * P.coeff 2 + 3 * P.coeff 3) + t^3 := by ring
    have ev : ‖((1 + Polynomial.C t * Polynomial.X) * P).eval (X:ℂ)‖ = ‖1 + t * X‖ * ‖P.eval (X:ℂ)‖ := by
      simp
    rcases hT t (by simp) with h | ⟨h, h'⟩
    · refine ⟨(1 + Polynomial.C t * Polynomial.X) * P, M, A + t.re, by simp [hP], c0, by positivity, ?_, ?_, ?_⟩
      · rw [ev]
        have : 1 ≤ ‖1 + t * X‖ := by
          have h5 := Complex.re_le_norm (1 + t * X)
          simp at h5
          nlinarith [mul_nonneg h hX]
        nlinarith [norm_nonneg (P.eval (X:ℂ))]
      · rw [c1, Complex.add_re]; linarith
      · rw [c1, c2, c3, e3, Complex.add_re]
        have : (t^3).re ≤ t.re^3 := by
          have : (t^3).re = t.re^3 - 3 * t.re * t.im^2 := by
            simp [pow_succ]; ring
          rw [this]; nlinarith [mul_nonneg h (sq_nonneg t.im)]
        have : A^3 + t.re^3 ≤ (A + t.re)^3 := by
          have : 0 ≤ A * t.re * (A + t.re) := by positivity
          nlinarith
        linarith
    · refine ⟨(1 + Polynomial.C t * Polynomial.X) * P, M+1, A, by simp [hP], c0, hA, ?_, ?_, ?_⟩
      · rw [ev, pow_succ]
        have : 2 ≤ ‖1 + t * X‖ := by
          have h5 := norm_sub_le (1 + t * X) 1
          have h6 : ‖t * (X:ℂ)‖ = ‖t‖ * X := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hX]
          rw [add_sub_cancel_left, h6, norm_one] at h5
          linarith
        have h7 : (0:ℝ) < 2^M := by positivity
        nlinarith [norm_nonneg (P.eval (X:ℂ))]
      · rw [c1, Complex.add_re]
        have := Complex.abs_re_le_norm t
        have := neg_abs_le t.re
        push_cast; linarith
      · rw [c1, c2, c3, e3, Complex.add_re]
        have h8 : (t^3).re ≤ D^3 := by
          calc (t^3).re ≤ ‖t^3‖ := Complex.re_le_norm _
            _ = ‖t‖^3 := norm_pow _ _
            _ ≤ D^3 := by gcongr
        push_cast; linarith

lemma sg_div (a : ℕ) (ha : 0 < a) : sg a / a = ∑ d ∈ a.divisors, (1:ℝ)/d := by
  unfold sg
  rw [Finset.sum_div, ← Nat.sum_div_divisors a (fun d => (d:ℝ)/a)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Nat.dvd_of_mem_divisors hd
  have : (d:ℝ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd
    positivity
  have : (a:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_div hd' (by assumption)]
  field_simp

lemma second_moment : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∑ a ∈ Finset.Icc 1 n, (sg a / a)^2 ≤ C * n := by
  have hs : Summable (fun d : ℕ => 1/(d:ℝ)^((3:ℝ)/2)) := Real.summable_one_div_nat_rpow.2 (by norm_num)
  set B := ∑' d : ℕ, 1/(d:ℝ)^((3:ℝ)/2) with hB
  have hle : ∀ s : Finset ℕ, ∑ d ∈ s, 1/(d:ℝ)^((3:ℝ)/2) ≤ B := fun s => hs.sum_le_tsum s (fun i _ => by positivity)
  have hB1 : 1 ≤ B := by simpa using hle {1}
  refine ⟨B*B, by nlinarith, fun n => ?_⟩
  have h1 : ∀ a ∈ Finset.Icc 1 n, (sg a / a)^2 ≤ B * ∑ d ∈ Finset.Icc 1 n, if d ∣ a then 1/(d:ℝ)^((1:ℝ)/2) else 0 := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [sg_div a (by omega)]
    have h2 : (∑ d ∈ a.divisors, (1:ℝ)/d)^2 ≤ (∑ d ∈ a.divisors, 1/(d:ℝ)^((3:ℝ)/2)) * ∑ d ∈ a.divisors, 1/(d:ℝ)^((1:ℝ)/2) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
      · intro i _; positivity
      · intro i _; positivity
      · intro i hi
        have : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_mem_divisors hi
        rw [div_mul_div_comm, ← Real.rpow_add this]
        norm_num
    refine h2.trans ?_
    have h3 : ∑ d ∈ a.divisors, 1/(d:ℝ)^((1:ℝ)/2) ≤ ∑ d ∈ Finset.Icc 1 n, if d ∣ a then 1/(d:ℝ)^((1:ℝ)/2) else 0 := by
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        have := Nat.pos_of_mem_divisors hd
        have := Nat.divisor_le hd
        have := Nat.dvd_of_mem_divisors hd
        simp; refine ⟨⟨by omega, by omega⟩, this⟩
      · intro i _ _; positivity
    exact mul_le_mul (hle _) h3 (Finset.sum_nonneg fun i _ => by positivity) (by linarith)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h4 : ∀ d ∈ Finset.Icc 1 n, (∑ a ∈ Finset.Icc 1 n, if d ∣ a then 1/(d:ℝ)^((1:ℝ)/2) else 0) ≤ (1/(d:ℝ)^((3:ℝ)/2)) * n := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd.1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h5 : ((Finset.Icc 1 n).filter (fun a => d ∣ a)).card = n / d := by
      have := Nat.Ioc_filter_dvd_card_eq_div n d
      rw [← this]; congr 1
    rw [h5]
    have h6 : ((n/d : ℕ):ℝ) ≤ n / d := Nat.cast_div_le
    have h7 : (d:ℝ)^((3:ℝ)/2) = d * (d:ℝ)^((1:ℝ)/2) := by
      conv_rhs => rw [← Real.rpow_one_add' hd0.le (by norm_num)]
      norm_num
    rw [h7]
    calc _ ≤ (n/d:ℝ) * (1/(d:ℝ)^((1:ℝ)/2)) := by gcongr
      _ = _ := by field_simp
  refine (Finset.sum_le_sum h4).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hle _) (by positivity)

lemma sg_nonneg (k : ℕ) : 0 ≤ sg k := Finset.sum_nonneg fun i _ => by positivity

lemma sg_ge (k : ℕ) : (k:ℝ) ≤ sg k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using sg_nonneg 0
  · exact Finset.single_le_sum (f := fun d : ℕ => (d:ℝ)) (fun i _ => by positivity) (Nat.mem_divisors_self k hk.ne')

lemma sg_le (k : ℕ) : sg k ≤ (k:ℝ)^2 := by
  have h : sg k ≤ ∑ d ∈ k.divisors, (k:ℝ) := Finset.sum_le_sum fun d hd => by exact_mod_cast Nat.divisor_le hd
  rw [Finset.sum_const, nsmul_eq_mul] at h
  have h2 : (k.divisors.card : ℝ) ≤ k := by exact_mod_cast Nat.card_divisors_le_self k
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

lemma coeff_nonneg (n : ℕ) : ∀ k, 0 ≤ (R n).coeff k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    rcases n with _ | n
    · rw [R, Polynomial.coeff_one]; split_ifs <;> norm_num
    · rcases k with _ | k
      · rw [coeff_zero_succ]
      · rw [coeff_succ]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg (sg_nonneg _) (ih _ (by omega) _))

lemma c_one (n : ℕ) : (R n).coeff 1 = sg n / n := by
  rcases n with _ | n
  · rw [R, Polynomial.coeff_one]; simp
  · rw [coeff_succ n 0, Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp [R]; field_simp
    · intro j hj
      rw [Finset.mem_range] at hj
      obtain ⟨i, hi⟩ : ∃ i, n - j = i + 1 := ⟨n - j - 1, by omega⟩
      rw [hi, coeff_zero_succ, mul_zero]

lemma c_one_ge (n : ℕ) (hn : 1 ≤ n) : 1 ≤ (R n).coeff 1 := by
  rw [c_one, le_div_iff₀ (by exact_mod_cast hn), one_mul]; exact sg_ge n

lemma sum_Icc_eq (f : ℕ → ℝ) (n : ℕ) : ∑ a ∈ Finset.Icc 1 n, f a = ∑ j ∈ Finset.range n, f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma uppers : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (R n).coeff 2 ≤ C * n ∧ (R n).coeff 3 ≤ C * (n:ℝ)^2 := by
  obtain ⟨C, hC, h⟩ := second_moment
  have h2 : ∀ n : ℕ, (R n).coeff 2 ≤ C * n := by
    intro n
    rcases n with _ | m
    · rw [R, Polynomial.coeff_one]; simp
    · rw [coeff_succ m 1, Finset.mul_sum]
      have hj : ∀ j ∈ Finset.range (m+1), (1/((m:ℝ)+1)) * (sg (j+1) * (R (m-j)).coeff 1) ≤ ((sg (j+1) / (j+1:ℕ))^2 + (sg (m-j) / (m-j:ℕ))^2)/2 := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [c_one]
        have h3 : (1/((m:ℝ)+1)) * sg (j+1) ≤ sg (j+1) / (j+1:ℕ) := by
          rw [one_div_mul_eq_div]
          apply div_le_div_of_nonneg_left (sg_nonneg _) (by positivity)
          exact_mod_cast hj
        have h4 : 0 ≤ sg (m-j) / (m-j:ℕ) := div_nonneg (sg_nonneg _) (by positivity)
        rw [← mul_assoc]
        have := mul_le_mul_of_nonneg_right h3 h4
        nlinarith [sq_nonneg (sg (j+1) / (j+1:ℕ) - sg (m-j) / (m-j:ℕ))]
      refine (Finset.sum_le_sum hj).trans ?_
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      have a1 := h (m+1)
      rw [sum_Icc_eq] at a1
      have a2 := h m
      rw [sum_Icc_eq] at a2
      have a3 := Finset.sum_range_reflect (fun j => (sg j / (j:ℕ))^2) (m+1)
      simp only [Nat.add_sub_cancel] at a3
      rw [a3, Finset.sum_range_succ' (fun j => (sg j / (j:ℕ))^2)]
      have a4 : (sg 0 / ((0:ℕ):ℝ))^2 = 0 := by simp
      rw [a4]
      push_cast at a1 a2 ⊢
      linarith
  refine ⟨C*C, by nlinarith, fun n => ⟨(h2 n).trans ?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · rcases n with _ | m
    · rw [R, Polynomial.coeff_one]; simp
    · rw [coeff_succ m 2, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      have hj : ∀ j ∈ Finset.range (m+1), sg (j+1) * (R (m-j)).coeff 2 ≤ ((m:ℝ)+1) * (sg (j+1) / (j+1:ℕ))^2 * (C * (m+1)) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have b1 : (R (m-j)).coeff 2 ≤ C * (m+1) := (h2 _).trans (by
          have : ((m-j:ℕ):ℝ) ≤ m + 1 := by exact_mod_cast (by omega : m - j ≤ m+1)
          exact mul_le_mul_of_nonneg_left this (by linarith))
        have b2 : sg (j+1) ≤ ((m:ℝ)+1) * (sg (j+1) / (j+1:ℕ))^2 := by
          have b3 : 1 ≤ sg (j+1) / (j+1:ℕ) := by
            have := c_one_ge (j+1) (by omega)
            rwa [c_one] at this
          have b4 : sg (j+1) = ((j+1:ℕ):ℝ) * (sg (j+1) / (j+1:ℕ)) := by field_simp
          have b5 : ((j+1:ℕ):ℝ) ≤ m+1 := by exact_mod_cast hj
          calc sg (j+1) = ((j+1:ℕ):ℝ) * (sg (j+1) / (j+1:ℕ)) := b4
            _ ≤ (m+1) * (sg (j+1) / (j+1:ℕ))^2 := by
              apply mul_le_mul b5 (by nlinarith) (by linarith) (by positivity)
        exact mul_le_mul b2 b1 (coeff_nonneg _ _) (by positivity)
      refine (Finset.sum_le_sum hj).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have a1 := h (m+1)
      rw [sum_Icc_eq] at a1
      push_cast at a1 ⊢
      have : 0 ≤ ((m:ℝ)+1) * (C * (m+1)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right a1 this]

lemma lower_step (f : ℝ → ℝ) (k : ℕ) (hf : ∀ n : ℕ, 1 ≤ n → f n ≤ (R n).coeff k) (m : ℕ) :
    (1/((m:ℝ)+1)) * ∑ j ∈ Finset.range m, ((j:ℝ)+1) * f (m - j) ≤ (R (m+1)).coeff (k+1) := by
  rw [coeff_succ, Finset.sum_range_succ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : 0 ≤ sg (m+1) * (R (m-m)).coeff k := mul_nonneg (sg_nonneg _) (coeff_nonneg _ _)
  have h2 : ∑ j ∈ Finset.range m, ((j:ℝ)+1) * f (m - j) ≤ ∑ j ∈ Finset.range m, sg (j+1) * (R (m - j)).coeff k := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h3 := hf (m-j) (by omega)
    rw [Nat.cast_sub hj.le] at h3
    have h4 := sg_ge (j+1)
    push_cast at h4
    have h5 := coeff_nonneg (m-j) k
    have h6 : (0:ℝ) ≤ (j:ℝ)+1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h6, mul_le_mul_of_nonneg_right h4 h5]
  linarith

lemma sum1 (m : ℕ) : ∑ j ∈ Finset.range m, ((j:ℝ)+1) * 1 = m*(m+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum2 (N : ℝ) (m : ℕ) : ∑ j ∈ Finset.range m, ((j:ℝ)+1) * ((N-j-1)/2) = (N * (m*(m+1)/2) - m*(m+1)*(2*m+1)/6)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum3 (N : ℝ) (m : ℕ) : ∑ j ∈ Finset.range m, ((j:ℝ)+1) * ((N-j-1)*(N-j-2)/12) = (N*(N-1) * (m*(m+1)/2) - (2*N-1)*(m*(m+1)*(2*m+1)/6) + (m*(m+1)/2)^2)/12 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma c_four_ge (n : ℕ) (hn : 6 ≤ n) : (n:ℝ)^3/1152 ≤ (R n).coeff 4 := by
  have h2 : ∀ n : ℕ, 1 ≤ n → (fun x : ℝ => (x-1)/2) n ≤ (R n).coeff 2 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    refine le_trans (le_of_eq ?_) (lower_step (fun _ => 1) 1 c_one_ge m)
    simp only [sum1]; push_cast; field_simp; ring
  have h3 : ∀ n : ℕ, 1 ≤ n → (fun x : ℝ => (x-1)*(x-2)/12) n ≤ (R n).coeff 3 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    refine le_trans (le_of_eq ?_) (lower_step (fun x : ℝ => (x-1)/2) 2 h2 m)
    simp only [sum2]; push_cast; field_simp; ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  refine le_trans ?_ (lower_step (fun x : ℝ => (x-1)*(x-2)/12) 3 h3 m)
  simp only [sum3]
  have hm : (5:ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
  have : (1/((m:ℝ)+1)) * (((m:ℝ)*(m-1) * (m*(m+1)/2) - (2*m-1)*(m*(m+1)*(2*m+1)/6) + (m*(m+1)/2)^2)/12) = m*(m-1)*(m-2)/144 := by
    field_simp; ring
  rw [this]
  push_cast
  have e1 : ((m:ℝ)+1)/2 ≤ m := by linarith
  have e2 : ((m:ℝ)+1)/2 ≤ m-1 := by linarith
  have e3 : ((m:ℝ)+1)/2 ≤ m-2 := by linarith
  have e4 : (((m:ℝ)+1)/2) * (((m:ℝ)+1)/2) * (((m:ℝ)+1)/2) ≤ m*(m-1)*(m-2) := by
    apply mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) e3 (by positivity)
    nlinarith
  nlinarith

lemma eval_nonneg' (n : ℕ) (X : ℝ) (hX : 0 ≤ X) : 0 ≤ (R n).eval X := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (coeff_nonneg _ _) (by positivity)

lemma growth (X : ℝ) (hX : 0 ≤ X) (ρ : ℝ) (hρ : 1 < ρ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (R n).eval X ≤ C * ρ^n := by
  have hρ0 : 0 < ρ := by linarith
  have hs0 : Summable (fun j : ℕ => ((j:ℝ)^2 * (ρ⁻¹)^j)) := by
    apply summable_pow_mul_geometric_of_norm_lt_one 2
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hρ
  have hs : Summable (fun j : ℕ => sg j * (ρ⁻¹)^j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (sg_nonneg _) (by positivity)) (fun j => mul_le_mul_of_nonneg_right (sg_le j) (by positivity)) hs0
  have hs' := (summable_nat_add_iff 1).2 hs
  set T := ∑' j : ℕ, sg (j+1) * (ρ⁻¹)^(j+1) with hT
  have hTle : ∀ n, ∑ j ∈ Finset.range n, sg (j+1) * (ρ⁻¹)^(j+1) ≤ T := fun n => hs'.sum_le_tsum _ (fun i _ => mul_nonneg (sg_nonneg _) (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_ge (X * T)
  have hsn : 0 ≤ ∑ i ∈ Finset.range (N+1), (R i).eval X := Finset.sum_nonneg fun i _ => eval_nonneg' i X hX
  refine ⟨1 + ∑ i ∈ Finset.range (N+1), (R i).eval X, by linarith, fun n => ?_⟩
  set C := 1 + ∑ i ∈ Finset.range (N+1), (R i).eval X with hC
  have hC1 : 1 ≤ C := by linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < N+1
    · have h1 : (R n).eval X ≤ C := by
        have := Finset.single_le_sum (f := fun i => (R i).eval X) (fun i _ => eval_nonneg' i X hX) (Finset.mem_range.2 hn)
        linarith
      have h2 : 1 ≤ ρ^n := one_le_pow₀ hρ.le
      nlinarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
      rw [R_succ]
      simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C, Polynomial.eval_X]
      have h1 : ∑ j ∈ Finset.range (m+1), sg (j+1) * (R (m-j)).eval X ≤ C * ρ^(m+1) * T := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hTle (m+1)) (by positivity))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        have h2 := mul_le_mul_of_nonneg_left (ih (m-j) (by omega)) (sg_nonneg (j+1))
        refine h2.trans (le_of_eq ?_)
        have : ρ^(m+1) = ρ^(m-j) * ρ^(j+1) := by rw [← pow_add]; congr 1; omega
        rw [this, inv_pow]; field_simp
      have h3 : X * T ≤ m+1 := by
        have : (N:ℝ) ≤ m+1 := by exact_mod_cast (by omega : N ≤ m+1)
        linarith
      calc _ ≤ 1/((m:ℝ)+1) * X * (C * ρ^(m+1) * T) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (C * ρ^(m+1)) * ((X*T)/(m+1)) := by ring
        _ ≤ (C * ρ^(m+1)) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one (by positivity)]; exact h3
        _ = _ := mul_one _

lemma choose_n (B : ℝ) : ∃ L : ℝ, B ≤ L ∧ 1 ≤ L ∧ ∀ n0 : ℕ, ∃ n, n0 ≤ n ∧ L ≤ (R n).coeff 1 ∧ (R n).coeff 1 ≤ 2 * L := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, B ≤ ∑ i ∈ Finset.range m, (1:ℝ)/((i:ℝ)+1) :=
    ((Filter.tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop B).exists)
  have hN : 0 < m.factorial := Nat.factorial_pos m
  have hN' : (0:ℝ) < m.factorial := by exact_mod_cast hN
  refine ⟨sg m.factorial / m.factorial, ?_, ?_, ?_⟩
  · refine hm.trans ?_
    rw [sg_div _ hN]
    have : ∑ i ∈ Finset.range m, (1:ℝ)/((i:ℝ)+1) = ∑ d ∈ (Finset.range m).image (fun i : ℕ => i+1), (1:ℝ)/(d:ℝ) := by
      rw [Finset.sum_image (by intro a _ b _ h; exact Nat.succ_injective h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; rfl
    rw [this]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      simp only [Finset.mem_image, Finset.mem_range] at hd
      obtain ⟨i, hi, rfl⟩ := hd
      exact Nat.mem_divisors.2 ⟨Nat.dvd_factorial (by omega) (by omega), hN.ne'⟩
    · intro i _ _; positivity
  · have := c_one_ge _ hN
    rwa [c_one] at this
  · intro n0
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (m.factorial + n0 + 1)
    have hco : Nat.Coprime m.factorial p := by
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hpp]
      intro h
      have := Nat.le_of_dvd hN h
      omega
    have h1 : sg (m.factorial * p) = sg m.factorial * (p+1) := by
      have a : ∀ k, sg k = ((ArithmeticFunction.sigma 1 k : ℕ) : ℝ) := by
        intro k; rw [ArithmeticFunction.sigma_one_apply]; simp [sg]
      have b : sg p = p + 1 := by
        unfold sg; rw [hpp.sum_divisors]; push_cast; ring
      rw [← b, a, a, a, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hco]; push_cast; rfl
    have hp0 : (1:ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have h0 : 0 ≤ sg m.factorial / m.factorial := div_nonneg (sg_nonneg _) hN'.le
    have h2 : (R (m.factorial * p)).coeff 1 = sg m.factorial / m.factorial * (1 + 1/p) := by
      rw [c_one, h1]; push_cast; field_simp
    have h3 : (1:ℝ)/p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp0
    have h4 : (0:ℝ) ≤ 1/p := by positivity
    refine ⟨m.factorial * p, by nlinarith, ?_, ?_⟩
    · rw [h2]; nlinarith
    · rw [h2]; nlinarith

lemma Mbound (ε X : ℝ) (hε : 0 < ε) (hX : 0 ≤ X) : ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∀ M : ℕ, (2:ℝ)^M ≤ (R n).eval X → (M:ℝ) ≤ ε * n := by
  have hρ : 1 < (2:ℝ)^(ε/2) := Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨C, hC, h⟩ := growth X hX _ hρ
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.1 ((tendsto_pow_atTop_atTop_of_one_lt hρ).eventually_ge_atTop C)
  refine ⟨n1, fun n hn M hM => ?_⟩
  have h1 := hn1 n hn
  have h2 : (2:ℝ)^M ≤ ((2:ℝ)^(ε/2))^n * ((2:ℝ)^(ε/2))^n :=
    (hM.trans (h n)).trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), Real.rpow_le_rpow_left_iff (by norm_num)] at h2
  linarith

set_option maxHeartbeats 1600000 in
lemma numeric (C D L ε n a1 a2 a3 a4 M A : ℝ) (hC : 1 ≤ C) (hD : 1 ≤ D) (hL : 1 ≤ L) (hLB : 4608 * C^2 ≤ L)
    (hε : ε * (2304 * L * (D*(3*C^2+3*C+1) + D^3)) = 1) (hε0 : 0 < ε) (hn : 1 ≤ n) (h1 : L ≤ a1) (h1' : a1 ≤ 2*L)
    (h2 : 0 ≤ a2) (h2' : a2 ≤ C*n) (h3 : 0 ≤ a3) (h3' : a3 ≤ C*n^2) (h4 : n^3/1152 ≤ a4) (hM : 0 ≤ M) (hM' : M ≤ ε*n)
    (hA : 0 ≤ A) (hA' : A ≤ a2/a1 + M*D) (hmain : (a2/a1)^3 - 3*(a2/a1)*(a3/a1) + 3*(a4/a1) ≤ A^3 + M*D^3) : False := by
  have ha : 0 < a1 := by linarith
  have hn3 : 0 < n^3 := by positivity
  have hb0 : 0 ≤ a2/a1 := by positivity
  have hb : a2/a1 ≤ C*n := (div_le_self h2 (by linarith)).trans h2'
  have s0 : (a2/a1)*(a3/a1) ≤ n^3/(4608*a1) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have t1 : a2*a3 ≤ (C*n)*(C*n^2) := mul_le_mul h2' h3' h3 (by positivity)
    have t2 : 4608 * C^2 ≤ a1 := hLB.trans h1
    calc a2*a3*(4608*a1) ≤ (C*n)*(C*n^2)*(4608*a1) := by gcongr
      _ = (4608*C^2) * (n^3*a1) := by ring
      _ ≤ a1 * (n^3*a1) := by gcongr
      _ = _ := by ring
  have s1 : n^3/1152/a1 ≤ a4/a1 := by gcongr
  have s2 : n^3/(2*L) ≤ n^3/a1 := by gcongr
  have s0' : n^3/(4608*a1) = (n^3/a1)/4608 := by field_simp
  have s1' : n^3/1152/a1 = (n^3/a1)/1152 := by field_simp
  have s2' : n^3/(2*L) = (n^3/L)/2 := by field_simp
  have s3 : (n^3/L)/1152 ≤ 3*(a4/a1) - 3*((a2/a1)*(a3/a1)) := by
    have : 0 < n^3/L := by positivity
    rw [s0'] at s0; rw [s1'] at s1; rw [s2'] at s2
    linarith
  have hE : 0 < D*(3*C^2+3*C+1) + D^3 := by positivity
  have hεD : ε * D ≤ 1 := by
    rw [← hε]
    apply mul_le_mul_of_nonneg_left _ hε0.le
    have u1 : D ≤ D*(3*C^2+3*C+1) + D^3 := by
      have u2 : 0 ≤ D*(3*C^2+3*C) + D^3 := by positivity
      linarith
    have u3 : 1 * (D*(3*C^2+3*C+1) + D^3) ≤ 2304 * L * (D*(3*C^2+3*C+1) + D^3) :=
      mul_le_mul_of_nonneg_right (by linarith) hE.le
    linarith
  set K := M*D with hK
  have hK0 : 0 ≤ K := by positivity
  have hK1 : K ≤ (ε*D)*n := by
    calc K ≤ (ε*n)*D := by rw [hK]; gcongr
      _ = _ := by ring
  have hK2 : K ≤ n := hK1.trans (mul_le_of_le_one_left (by linarith) hεD)
  have s4 : A^3 ≤ (a2/a1+K)^3 := by gcongr
  have s5 : (a2/a1+K)^3 ≤ (a2/a1)^3 + (ε*D)*n*(n^2*(3*C^2+3*C+1)) := by
    have v : 3*(a2/a1)^2+3*(a2/a1)*K+K^2 ≤ 3*(C*n)^2+3*(C*n)*n+n^2 := by gcongr
    have v2 : K*(3*(a2/a1)^2+3*(a2/a1)*K+K^2) ≤ (ε*D)*n*(3*(C*n)^2+3*(C*n)*n+n^2) :=
      mul_le_mul hK1 v (by positivity) (by positivity)
    have v3 : (a2/a1+K)^3 = (a2/a1)^3 + K*(3*(a2/a1)^2+3*(a2/a1)*K+K^2) := by ring
    have v4 : (ε*D)*n*(3*(C*n)^2+3*(C*n)*n+n^2) = (ε*D)*n*(n^2*(3*C^2+3*C+1)) := by ring
    rw [v3, ← v4]
    linarith
  have s6 : M*D^3 ≤ ε*D^3*n^3 := by
    have : n ≤ n^3 := le_self_pow₀ hn (by norm_num)
    calc M*D^3 ≤ (ε*n)*D^3 := by gcongr
      _ ≤ (ε*n^3)*D^3 := by gcongr
      _ = _ := by ring
  have s7 : (n^3/L)/1152 ≤ (ε*(D*(3*C^2+3*C+1) + D^3))*n^3 := by
    have w : (ε*(D*(3*C^2+3*C+1) + D^3))*n^3 = (ε*D)*n*(n^2*(3*C^2+3*C+1)) + ε*D^3*n^3 := by ring
    have w2 : 3*(a2/a1)*(a3/a1) = 3*((a2/a1)*(a3/a1)) := by ring
    rw [w]; rw [w2] at hmain
    linarith only [s3, hmain, s4, s5, s6]
  have s8 : ε*(D*(3*C^2+3*C+1) + D^3) = 1/(2304*L) := by
    rw [eq_div_iff (by positivity)]; refine Eq.trans ?_ hε; ring
  rw [s8] at s7
  have s9 : 1/(2304*L)*n^3 = (n^3/L)/2304 := by field_simp
  rw [s9] at s7
  have : 0 < n^3/L := by positivity
  linarith only [this, s7]

end Prove2MeDArcaisDistinctZeros.Proof_infinitely_many_distinct_zeros

open Prove2MeDArcaisDistinctZeros.Proof_infinitely_many_distinct_zeros

theorem Prove2MeDArcaisDistinctZeros.infinitely_many_distinct_zeros :
    {w : ℂ | 0 < w.re ∧ ∃ n : ℕ, 0<n ∧ value w n=0}.Infinite := by
  intro hS
  obtain ⟨D0, hD0⟩ := (hS.image (fun z => 1/‖z‖)).bddAbove
  obtain ⟨X0, hX0⟩ := (hS.image (fun z => 3*‖z‖)).bddAbove
  obtain ⟨D, hD1, hDD⟩ : ∃ D : ℝ, 1 ≤ D ∧ D0 ≤ D := ⟨max 1 D0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨X, hX1, hXX⟩ : ∃ X : ℝ, 1 ≤ X ∧ X0 ≤ X := ⟨max 1 X0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C, hC, hup⟩ := uppers
  obtain ⟨L, hLB, hL, hLn⟩ := choose_n (4608*C^2)
  have hE : 0 < 2304 * L * (D*(3*C^2+3*C+1) + D^3) := by positivity
  set ε := 1/(2304 * L * (D*(3*C^2+3*C+1) + D^3)) with hεd
  have hε0 : 0 < ε := by positivity
  have hε : ε * (2304 * L * (D*(3*C^2+3*C+1) + D^3)) = 1 := by rw [hεd]; field_simp
  obtain ⟨n1, hn1⟩ := Mbound ε X hε0 (by linarith)
  obtain ⟨n, hn, h1, h1'⟩ := hLn (n1+6)
  have ha1 : 1 ≤ (R n).coeff 1 := hL.trans h1
  set p := (R n).map (algebraMap ℝ ℂ) with hp
  have hp0 : p.coeff 0 = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    rw [hp, Polynomial.coeff_map, coeff_zero_succ]; simp
  have hpq : p = p.divX * Polynomial.X := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add p, hp0]
    simp
  have hqc : ∀ k, p.divX.coeff k = (((R n).coeff (k+1) : ℝ) : ℂ) := by
    intro k; rw [Polynomial.coeff_divX, hp, Polynomial.coeff_map]; rfl
  have ha1c : (((R n).coeff 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : (0:ℝ) < (R n).coeff 1).ne'
  obtain ⟨T, hT, hTz⟩ := prodT p.divX (by rw [hqc]; exact ha1c)
  have hTk : ∀ t ∈ T, 0 ≤ t.re ∨ (‖t‖ ≤ D ∧ 3 ≤ ‖t‖ * X) := by
    intro t ht
    obtain ⟨ht0, htz⟩ := hTz t ht
    by_cases hre : 0 ≤ t.re
    · exact Or.inl hre
    · right
      push Not at hre
      have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0
      have hmem : (-1/t) ∈ {w : ℂ | 0 < w.re ∧ ∃ n : ℕ, 0<n ∧ value w n=0} := by
        refine ⟨?_, n, by omega, ?_⟩
        · have : (-1/t).re = (-t.re)/Complex.normSq t := by
            rw [Complex.div_re]; simp
          rw [this]
          exact div_pos (by linarith) (Complex.normSq_pos.2 ht0)
        · rw [value_eq, ← hp, hpq, Polynomial.eval_mul, htz, zero_mul]
      have hz : ‖-1/t‖ = 1/‖t‖ := by rw [norm_div]; simp
      have e1 := hD0 (Set.mem_image_of_mem _ hmem)
      have e2 := hX0 (Set.mem_image_of_mem _ hmem)
      simp only [hz] at e1 e2
      rw [one_div_one_div] at e1
      refine ⟨e1.trans hDD, ?_⟩
      have e3 := e2.trans hXX
      rw [mul_one_div, div_le_iff₀ hnt] at e3
      linarith
  obtain ⟨P, M, A, hP, hP0, hA, hM, hA', hmain⟩ := key X D (by linarith) (by linarith) T hTk
  rw [← hP, hqc] at hT
  have hPc : ∀ k, P.coeff k = (((R n).coeff (k+1) / (R n).coeff 1 : ℝ) : ℂ) := by
    intro k
    have := hqc k
    rw [hT, Polynomial.coeff_C_mul] at this
    push_cast
    rw [eq_div_iff ha1c, ← this]; ring
  rw [hPc 1, Complex.ofReal_re] at hA'
  have hmain' : ((R n).coeff 2/(R n).coeff 1)^3 - 3*((R n).coeff 2/(R n).coeff 1)*((R n).coeff 3/(R n).coeff 1) + 3*((R n).coeff 4/(R n).coeff 1) ≤ A^3 + M*D^3 := by
    rw [hPc 1, hPc 2, hPc 3] at hmain
    refine le_trans (le_of_eq ?_) hmain
    norm_num
    norm_cast
  have hMle : (2:ℝ)^M ≤ (R n).eval X := by
    have f1 : p.eval (X:ℂ) = (((R n).eval X : ℝ) : ℂ) := by
      rw [hp, Polynomial.eval_map_algebraMap]
      exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval X (R n)
    have f2 : p.eval (X:ℂ) = (((R n).coeff 1 : ℝ) : ℂ) * P.eval (X:ℂ) * X := by
      rw [hpq, hT]; simp
    have f3 : (R n).eval X = (R n).coeff 1 * ‖P.eval (X:ℂ)‖ * X := by
      have := congrArg norm (f1.symm.trans f2)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (eval_nonneg' n X (by linarith)), Real.norm_of_nonneg (by linarith : 0 ≤ (R n).coeff 1), Real.norm_of_nonneg (by linarith : 0 ≤ X)] at this
      exact this
    rw [f3]
    have g := norm_nonneg (P.eval (X:ℂ))
    have g1 : ‖P.eval (X:ℂ)‖ ≤ (R n).coeff 1 * ‖P.eval (X:ℂ)‖ := by nlinarith
    nlinarith
  exact numeric C D L ε n _ _ _ _ M A hC hD1 hL hLB hε hε0 (by exact_mod_cast (by omega : 1 ≤ n)) h1 h1'
    (coeff_nonneg _ _) (hup n).1 (coeff_nonneg _ _) (hup n).2 (c_four_ge n (by omega)) (by positivity) (hn1 n (by omega) M hMle) hA hA' hmain'
