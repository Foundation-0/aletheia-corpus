-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeWeightedComplement.Proof_weighted_sharp_bound.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeWeightedComplement

open Prove2MeWeightedComplement

open scoped BigOperators

namespace Prove2MeWeightedComplement.Proof_weighted_sharp_bound

noncomputable def tt {n : ℕ} (e : Fin n → Fin n → Bool) (i j k : Fin n) : ℝ :=
  if e i k ≠ e i j ∧ e j k ≠ e i j then 1 else 0
noncomputable def mm {n : ℕ} (e : Fin n → Fin n → Bool) (i j : Fin n) : ℝ := ∑ k, tt e i j k
noncomputable def bad {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (i j : Fin n) : ℝ :=
  if i ≠ j ∧ e i j = c ∧ ∀ k, ¬(e i k ≠ c ∧ e j k ≠ c) then 1 else 0
noncomputable def dd {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (i : Fin n) : ℝ := ∑ j, bad c e i j
noncomputable def tot {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) : ℝ := ∑ i, dd c e i

lemma tt_nonneg {n : ℕ} (e : Fin n → Fin n → Bool) (i j k : Fin n) : 0 ≤ tt e i j k := by
  unfold tt; split_ifs <;> norm_num
lemma bad_nonneg {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (i j : Fin n) : 0 ≤ bad c e i j := by
  unfold bad; split_ifs <;> norm_num
lemma bad_cases {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (i j : Fin n) :
    bad c e i j = 0 ∨ bad c e i j = 1 := by
  unfold bad; split_ifs <;> norm_num
lemma bad_one {n : ℕ} {c : Bool} {e : Fin n → Fin n → Bool} {i j : Fin n} (h : bad c e i j ≠ 0) :
    i ≠ j ∧ e i j = c ∧ ∀ k, ¬(e i k ≠ c ∧ e j k ≠ c) := by
  unfold bad at h; by_contra h2; exact h (if_neg h2)
lemma bad_symm {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (i j : Fin n) :
    bad c e i j = bad c e j i := by
  unfold bad
  congr 1
  rw [he i j]
  apply propext
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h2, fun k hk => h3 k ⟨hk.2, hk.1⟩⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h2, fun k hk => h3 k ⟨hk.2, hk.1⟩⟩
lemma mm_nonneg {n : ℕ} (e : Fin n → Fin n → Bool) (i j : Fin n) : 0 ≤ mm e i j :=
  Finset.sum_nonneg fun k _ => tt_nonneg e i j k
lemma mm_ge_one {n : ℕ} (e : Fin n → Fin n → Bool) (i j : Fin n) (hij : i ≠ j)
    (h : bad (e i j) e i j = 0) : 1 ≤ mm e i j := by
  by_contra hlt
  have : bad (e i j) e i j = 1 := by
    unfold bad
    rw [if_pos]
    refine ⟨hij, rfl, fun k hk => hlt ?_⟩
    have h1 : tt e i j k = 1 := by unfold tt; rw [if_pos hk]
    rw [← h1]
    exact Finset.single_le_sum (f := fun k => tt e i j k) (fun k _ => tt_nonneg e i j k) (Finset.mem_univ k)
  linarith
lemma dd_nonneg {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (i : Fin n) : 0 ≤ dd c e i :=
  Finset.sum_nonneg fun j _ => bad_nonneg c e i j
lemma tot_nonneg {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) : 0 ≤ tot c e :=
  Finset.sum_nonneg fun j _ => dd_nonneg c e j
lemma bad_le_dd {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (i j : Fin n) : bad c e i j ≤ dd c e i :=
  Finset.single_le_sum (f := fun j => bad c e i j) (fun k _ => bad_nonneg c e i k) (Finset.mem_univ j)
lemma dd_le_tot {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (i : Fin n) : dd c e i ≤ tot c e :=
  Finset.single_le_sum (f := fun j => dd c e j) (fun k _ => dd_nonneg c e k) (Finset.mem_univ i)
lemma dd_pos {n : ℕ} {c : Bool} {e : Fin n → Fin n → Bool} {i : Fin n} (h : dd c e i ≠ 0) :
    ∃ j, bad c e i j ≠ 0 := by
  by_contra h2; push Not at h2; exact h (Finset.sum_eq_zero fun j _ => h2 j)
lemma bad_disj {n : ℕ} {c : Bool} {e : Fin n → Fin n → Bool} (he : ∀ i j, e i j = e j i) {i v q : Fin n}
    (h1 : bad c e i v ≠ 0) (h2 : bad (!c) e i q ≠ 0) : False := by
  obtain ⟨_, a1, a2⟩ := bad_one h1
  obtain ⟨_, b1, b2⟩ := bad_one h2
  have a3 := a2 q
  have b3 := b2 v
  rw [he q v] at b3
  clear h1 h2 a2 b2
  revert a1 a3 b1 b3
  generalize e i v = x; generalize e i q = y; generalize e v q = z
  revert c x y z; decide
lemma dd_disj {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (i : Fin n) :
    dd c e i = 0 ∨ dd (!c) e i = 0 := by
  by_contra h; push Not at h
  obtain ⟨v, hv⟩ := dd_pos h.1
  obtain ⟨q, hq⟩ := dd_pos h.2
  exact bad_disj he hv hq
lemma dd_le_mm {n : ℕ} (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (i j : Fin n) :
    dd (!(e i j)) e j ≤ mm e i j := by
  apply Finset.sum_le_sum
  intro q _
  by_cases h : bad (!(e i j)) e j q = 0
  · rw [h]; exact tt_nonneg e i j q
  · obtain ⟨_, b1, b2⟩ := bad_one h
    have b3 := b2 i
    have : tt e i j q = 1 := by
      unfold tt; rw [if_pos]
      rw [he j i, he q i] at b3
      revert b1 b3
      generalize e i j = x; generalize e j q = y; generalize e i q = z
      revert x y z; decide
    rw [this]; rcases bad_cases (!(e i j)) e j q with h | h <;> rw [h] <;> norm_num
lemma mm_symm {n : ℕ} (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (i j : Fin n) :
    mm e i j = mm e j i := by
  apply Finset.sum_congr rfl; intro k _; unfold tt; rw [he j i]; congr 1; rw [and_comm]
lemma two_dd_le_tot {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (i : Fin n) :
    2 * dd c e i ≤ tot c e := by
  have hii : bad c e i i = 0 := by unfold bad; simp
  have h1 : tot c e = dd c e i + ∑ k ∈ Finset.univ.erase i, dd c e k :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have h2 : dd c e i = ∑ k ∈ Finset.univ.erase i, bad c e k i := by
    have := (Finset.add_sum_erase Finset.univ (fun k => bad c e i k) (Finset.mem_univ i)).symm
    simp only [hii, zero_add] at this
    rw [dd, this]; exact Finset.sum_congr rfl fun k _ => bad_symm c e he i k
  have h3 : ∑ k ∈ Finset.univ.erase i, bad c e k i ≤ ∑ k ∈ Finset.univ.erase i, dd c e k :=
    Finset.sum_le_sum fun k _ => bad_le_dd c e k i
  linarith

lemma curl_id {n : ℕ} (s : Fin n → Fin n → ℝ) (hs : ∀ i j, s i j = s j i) (h1 : ∀ i j, s i j ^ 2 = 1) (h : Fin n → ℝ) :
    2 * ∑ i, (∑ j, s i j * (h i - h j)) ^ 2 =
      n * (∑ i, ∑ j, (h i - h j)^2) - ∑ i, ∑ j, (∑ k, (1 - s i j * s i k) * (1 - s i j * s j k)) * (h i - h j)^2 := by
  have e1 : ∑ i, (∑ j, s i j * (h i - h j)) ^ 2 = ∑ i, ∑ j, ∑ k, s i j * s i k * ((h i - h j) * (h i - h k)) := by
    apply Finset.sum_congr rfl; intro i _
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _; ring
  have e2 : ∑ i, ∑ j, (∑ k, (1 - s i j * s i k) * (1 - s i j * s j k)) * (h i - h j)^2 =
      n * (∑ i, ∑ j, (h i - h j)^2) - ∑ i, ∑ j, ∑ k, s i j * s i k * (h i - h j)^2
        - ∑ i, ∑ j, ∑ k, s i j * s j k * (h i - h j)^2 + ∑ i, ∑ j, ∑ k, s i k * s j k * (h i - h j)^2 := by
    have : (n:ℝ) * (∑ i, ∑ j, (h i - h j)^2) = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (h i - h j)^2 := by
      simp [Finset.mul_sum]
    rw [this]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    linear_combination (s i k * s j k * (h i - h j)^2) * h1 i j
  have e3 : ∑ i, ∑ j, ∑ k, s i j * s j k * (h i - h j)^2 = ∑ i, ∑ j, ∑ k, s i j * s i k * (h i - h j)^2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hs j i]; ring
  have e4 : ∑ i, ∑ j, ∑ k, s i k * s j k * (h i - h j)^2 = ∑ i, ∑ j, ∑ k, s i j * s i k * (h j - h k)^2 := by
    have : ∀ i, ∑ j, ∑ k, s i k * s j k * (h i - h j)^2 = ∑ k, ∑ j, s i k * s j k * (h i - h j)^2 :=
      fun i => Finset.sum_comm
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hs j i, hs k i]
  have e5 : ∑ i, ∑ j, ∑ k, s i j * s i k * (h i - h j)^2 = ∑ i, ∑ j, ∑ k, s i j * s i k * (h i - h k)^2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have e6 : 2 * ∑ i, ∑ j, ∑ k, s i j * s i k * ((h i - h j) * (h i - h k)) =
     ∑ i, ∑ j, ∑ k, s i j * s i k * (h i - h j)^2 + ∑ i, ∑ j, ∑ k, s i j * s i k * (h i - h k)^2
      - ∑ i, ∑ j, ∑ k, s i j * s i k * (h j - h k)^2 := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e2, e3, e4, e1, e6, ← e5]; ring

lemma quad_id {n : ℕ} (B G : Fin n → Fin n → ℝ) (hB : ∀ i j, B i j = B j i) (hG : ∀ i j, G i j = G j i) (h : Fin n → ℝ) :
    ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h i + h j - h p - h q)^2 =
      4 * ∑ i, ∑ p, (∑ j, B i j) * (∑ q, G p q) * (h i - h p)^2
       - (∑ p, ∑ q, G p q) * ∑ i, ∑ j, B i j * (h i - h j)^2 - (∑ i, ∑ j, B i j) * ∑ p, ∑ q, G p q * (h p - h q)^2 := by
  have t1 : ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h i - h p)^2 = ∑ i, ∑ p, (∑ j, B i j) * (∑ q, G p q) * (h i - h p)^2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  have t2 : ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h i - h q)^2 = ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h i - h p)^2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hG]
  have t3 : ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h j - h p)^2 = ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h i - h p)^2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hB]
  have t4 : ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h j - h q)^2 = ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h i - h q)^2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hB]
  have t5 : ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h i - h j)^2 = (∑ p, ∑ q, G p q) * ∑ i, ∑ j, B i j * (h i - h j)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have t6 : ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h p - h q)^2 = (∑ i, ∑ j, B i j) * ∑ p, ∑ q, G p q * (h p - h q)^2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have t : ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h i + h j - h p - h q)^2 =
     ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h i - h p)^2 + ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h i - h q)^2
     + ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h j - h p)^2 + ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h j - h q)^2
     - ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h i - h j)^2 - ∑ i, ∑ j, ∑ p, ∑ q, B i j * G p q * (h p - h q)^2 := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [t, t4, t3, t2, t5, t6, t1]; ring

noncomputable def sg {n : ℕ} (e : Fin n → Fin n → Bool) (i j : Fin n) : ℝ := if e i j = true then 1 else -1
noncomputable def MD {n : ℕ} (e : Fin n → Fin n → Bool) (h : Fin n → ℝ) : ℝ := ∑ i, ∑ j, mm e i j * (h i - h j)^2
noncomputable def Col {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (h : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (if e i j = c then 1 else 0) * (h i - h j)^2
noncomputable def SS {n : ℕ} (h : Fin n → ℝ) : ℝ := ∑ i, ∑ j, (h i - h j)^2
noncomputable def PP {n : ℕ} (s : Fin n → Fin n → ℝ) (h : Fin n → ℝ) : ℝ := ∑ i, ∑ j, s i j * (h i - h j)^2
noncomputable def RR {n : ℕ} (s : Fin n → Fin n → ℝ) (h : Fin n → ℝ) : ℝ := ∑ i, (∑ j, s i j * (h i - h j))^2

noncomputable def slack {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (i j : Fin n) : ℝ :=
  (tot c e + tot (!c) e) * mm e i j - tot (!(e i j)) e
   - 2 * (dd c e i * dd (!c) e j + dd c e j * dd (!c) e i) + tot (!c) e * bad c e i j + tot c e * bad (!c) e i j

lemma slack_not {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (i j : Fin n) : slack (!c) e i j = slack c e i j := by
  unfold slack; rw [Bool.not_not]; ring

lemma slack_nonneg_aux {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (i j : Fin n)
    (hij : i ≠ j) (hc : e i j = c) : 0 ≤ slack c e i j := by
  unfold slack
  have b0 : bad (!c) e i j = 0 := by
    by_contra h; have := (bad_one h).2.1; rw [hc] at this; revert this; cases c <;> decide
  have m1 := dd_le_mm e he i j
  have m2 := dd_le_mm e he j i
  rw [← mm_symm e he i j, ← he i j] at m2
  rw [hc] at m1 m2 ⊢
  rw [b0]
  have T1 := tot_nonneg c e
  have T2 := tot_nonneg (!c) e
  have u1 := two_dd_le_tot c e he i
  have u2 := two_dd_le_tot c e he j
  have mn := mm_nonneg e i j
  have p1 := dd_nonneg c e i
  have p2 := dd_nonneg c e j
  have q1 := dd_nonneg (!c) e i
  have q2 := dd_nonneg (!c) e j
  by_cases hb : bad c e i j = 0
  · have m3 := mm_ge_one e i j hij (by rw [hc]; exact hb)
    rw [hb]
    have k1 := mul_le_mul_of_nonneg_left m3 T2
    rcases dd_disj c e he i with hi | hi <;> rcases dd_disj c e he j with hj | hj <;> rw [hi, hj]
    · nlinarith [mul_nonneg T1 mn]
    · nlinarith [mul_nonneg T1 mn]
    · nlinarith [mul_le_mul u1 m1 q2 T1]
    · nlinarith [mul_nonneg T1 mn]
  · have hb' : bad c e j i ≠ 0 := by rwa [bad_symm c e he j i]
    have hb1 : bad c e i j = 1 := (bad_cases c e i j).resolve_left hb
    have z1 : dd (!c) e i = 0 := by
      by_contra h; obtain ⟨q, hq⟩ := dd_pos h; exact bad_disj he hb hq
    have z2 : dd (!c) e j = 0 := by
      by_contra h; obtain ⟨q, hq⟩ := dd_pos h; exact bad_disj he hb' hq
    rw [z1, z2, hb1]
    nlinarith [mul_nonneg T1 mn, mul_nonneg T2 mn]

lemma slack_nonneg {n : ℕ} (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (i j : Fin n)
    (hij : i ≠ j) : 0 ≤ slack true e i j := by
  cases hc : e i j
  · rw [← slack_not]; exact slack_nonneg_aux _ e he i j hij hc
  · exact slack_nonneg_aux _ e he i j hij hc

noncomputable def quad {n : ℕ} (e : Fin n → Fin n → Bool) (h : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ p, ∑ q, bad true e i j * bad false e p q * (h i + h j - h p - h q)^2

lemma MD_both {n : ℕ} (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (h : Fin n → ℝ) :
    (tot true e + tot false e) * MD e h = tot false e * Col true e h + tot true e * Col false e h
      + ∑ i, ∑ j, slack true e i j * (h i - h j)^2 + quad e h := by
  have d1 : ∀ i, (∑ j, bad true e i j) = dd true e i := fun _ => rfl
  have d2 : ∀ i, (∑ j, bad false e i j) = dd false e i := fun _ => rfl
  have d3 : (∑ j, dd true e j) = tot true e := rfl
  have d4 : (∑ j, dd false e j) = tot false e := rfl
  have q := quad_id (bad true e) (bad false e) (bad_symm true e he) (bad_symm false e he) h
  simp only [d1, d2, d3, d4] at q
  have s1 : ∑ i, ∑ p, dd true e p * dd false e i * (h i - h p)^2 =
    ∑ i, ∑ p, dd true e i * dd false e p * (h i - h p)^2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have key : ∑ i, ∑ j, slack true e i j * (h i - h j)^2 = (tot true e + tot false e) * MD e h
     - (tot false e * Col true e h + tot true e * Col false e h)
     - 2 * (∑ i, ∑ p, dd true e i * dd false e p * (h i - h p)^2
        + ∑ i, ∑ p, dd true e p * dd false e i * (h i - h p)^2)
     + tot false e * ∑ i, ∑ j, bad true e i j * (h i - h j)^2 + tot true e * ∑ i, ∑ j, bad false e i j * (h i - h j)^2 := by
    unfold MD Col
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold slack
    cases hc : e i j
    · simp only [Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte]; ring
    · simp only [Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte]; ring
  unfold quad
  rw [q, key, s1]
  ring

lemma quad_nonneg {n : ℕ} (e : Fin n → Fin n → Bool) (h : Fin n → ℝ) : 0 ≤ quad e h :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (mul_nonneg (bad_nonneg _ _ _ _) (bad_nonneg _ _ _ _)) (sq_nonneg _)

lemma slackD_nonneg {n : ℕ} (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (h : Fin n → ℝ) (i j : Fin n) :
    0 ≤ slack true e i j * (h i - h j)^2 := by
  by_cases hij : i = j
  · rw [hij]; simp
  · exact mul_nonneg (slack_nonneg e he i j hij) (sq_nonneg _)

lemma tot_zero {n : ℕ} {c : Bool} {e : Fin n → Fin n → Bool} (h : tot c e = 0) (i j : Fin n) : bad c e i j = 0 := by
  have h1 := bad_le_dd c e i j
  have h2 := dd_le_tot c e i
  have h3 := bad_nonneg c e i j
  linarith

lemma colterm {n : ℕ} {c : Bool} {e : Fin n → Fin n → Bool} (ht : tot c e = 0) (h : Fin n → ℝ) (i j : Fin n) :
    (if e i j = c then 1 else 0) * (h i - h j)^2 ≤ mm e i j * (h i - h j)^2 := by
  by_cases hij : i = j
  · rw [hij]; simp
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    split_ifs with hc
    · exact mm_ge_one e i j hij (by rw [hc]; exact tot_zero ht i j)
    · exact mm_nonneg e i j

lemma MD_col {n : ℕ} {c : Bool} {e : Fin n → Fin n → Bool} (ht : tot c e = 0) (h : Fin n → ℝ) :
    Col c e h ≤ MD e h :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => colterm ht h i j

lemma SS_eq {n : ℕ} (e : Fin n → Fin n → Bool) (h : Fin n → ℝ) : SS h = Col true e h + Col false e h := by
  unfold SS Col
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases e i j <;> simp
lemma PP_eq {n : ℕ} (e : Fin n → Fin n → Bool) (h : Fin n → ℝ) : PP (sg e) h = Col true e h - Col false e h := by
  unfold PP Col sg
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases e i j <;> simp
lemma RR_eq {n : ℕ} (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (h : Fin n → ℝ) :
    2 * RR (sg e) h = n * SS h - 4 * MD e h := by
  have := curl_id (sg e) (fun i j => by unfold sg; rw [he]) (fun i j => by unfold sg; split_ifs <;> norm_num) h
  unfold RR SS
  rw [this]
  congr 1
  unfold MD
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc]
  congr 1
  unfold mm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold sg tt
  cases e i j <;> cases e i k <;> cases e j k <;> norm_num

lemma pm_bound {n : ℕ} (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (h : Fin n → ℝ) :
    2 * RR (sg e) h ≤ (n - 2) * SS h + 2 * |PP (sg e) h| := by
  rw [RR_eq e he, PP_eq, SS_eq e]
  have a1 := le_abs_self (Col true e h - Col false e h)
  have a2 := neg_abs_le (Col true e h - Col false e h)
  suffices Col true e h ≤ MD e h ∨ Col false e h ≤ MD e h by
    rcases this with h | h <;> nlinarith
  by_cases h1 : tot true e = 0
  · exact Or.inl (MD_col h1 h)
  · have T1 : 0 < tot true e := lt_of_le_of_ne (tot_nonneg _ _) (Ne.symm h1)
    have T2 := tot_nonneg false e
    have k := MD_both e he h
    have k1 := quad_nonneg e h
    have k2 : 0 ≤ ∑ i, ∑ j, slack true e i j * (h i - h j)^2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => slackD_nonneg e he h i j
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc.2 T1, mul_le_mul_of_nonneg_left hc.1.le T2]

noncomputable def KK {n : ℕ} (i j a b : Fin n) : ℝ :=
  (if a = i then 1 else 0) * (if b = j then 1 else 0) + (if a = j then 1 else 0) * (if b = i then 1 else 0)
noncomputable def up {n : ℕ} (s : Fin n → Fin n → ℝ) (i j : Fin n) (c : ℝ) (a b : Fin n) : ℝ :=
  s a b + (c - s i j) * KK i j a b
noncomputable def sl {n : ℕ} (s : Fin n → Fin n → ℝ) (h : Fin n → ℝ) : ℝ :=
  (n - 2) * SS h + 2 * |PP s h| - 2 * RR s h

lemma PP_up {n : ℕ} (s : Fin n → Fin n → ℝ) (i j : Fin n) (c : ℝ) (h : Fin n → ℝ) :
    PP (up s i j c) h = PP s h + (c - s i j) * (2 * (h i - h j)^2) := by
  have : ∑ a, ∑ b, KK i j a b * (h a - h b)^2 = 2 * (h i - h j)^2 := by
    unfold KK
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    ring
  unfold PP up
  rw [← this, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma row_up {n : ℕ} (s : Fin n → Fin n → ℝ) (i j : Fin n) (c : ℝ) (h : Fin n → ℝ) (a : Fin n) :
    ∑ b, up s i j c a b * (h a - h b) = ∑ b, s a b * (h a - h b)
      + (c - s i j) * ((if a = i then 1 else 0) * (h i - h j) + (if a = j then 1 else 0) * (h j - h i)) := by
  have : ∑ b, KK i j a b * (h a - h b) = (if a = i then 1 else 0) * (h i - h j) + (if a = j then 1 else 0) * (h j - h i) := by
    unfold KK
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 1
    · by_cases h1 : a = i
      · subst h1; simp
      · simp [h1]
    · by_cases h1 : a = j
      · subst h1; simp
      · simp [h1]
  unfold up
  rw [← this, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma RR_up {n : ℕ} (s : Fin n → Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) (c : ℝ) (h : Fin n → ℝ) :
    RR (up s i j c) h = RR s h + 2 * (c - s i j) * ((h i - h j) * (∑ b, s i b * (h i - h b) - ∑ b, s j b * (h j - h b)))
      + (c - s i j)^2 * (2 * (h i - h j)^2) := by
  unfold RR
  simp only [row_up]
  generalize hr : (fun a => ∑ b, s a b * (h a - h b)) = r
  have hr' : ∀ a, ∑ b, s a b * (h a - h b) = r a := fun a => by rw [← hr]
  simp only [hr']
  have : ∀ a, (r a + (c - s i j) * ((if a = i then 1 else 0) * (h i - h j) + (if a = j then 1 else 0) * (h j - h i)))^2
     = r a ^ 2 + (if a = i then (2 * (c - s i j) * (h i - h j) * r i + (c - s i j)^2 * (h i - h j)^2) else 0)
       + (if a = j then (2 * (c - s i j) * (h j - h i) * r j + (c - s i j)^2 * (h i - h j)^2) else 0) := by
    intro a
    by_cases h1 : a = i
    · subst h1; simp [hij]; ring
    · by_cases h2 : a = j
      · subst h2; simp [h1]; ring
      · simp [h1, h2]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma sl_split {n : ℕ} (s : Fin n → Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) (h : Fin n → ℝ) :
    sl s h = (1 + s i j)/2 * sl (up s i j 1) h + (1 - s i j)/2 * sl (up s i j (-1)) h
      + (2 * |PP s h| + 4 * (1 - s i j ^2) * (h i - h j)^2
          - (1 + s i j) * |PP s h + (1 - s i j) * (2 * (h i - h j)^2)|
          - (1 - s i j) * |PP s h - (1 + s i j) * (2 * (h i - h j)^2)|) := by
  unfold sl
  rw [PP_up, PP_up, RR_up s i j hij, RR_up s i j hij]
  have : PP s h + (-1 - s i j) * (2 * (h i - h j)^2) = PP s h - (1 + s i j) * (2 * (h i - h j)^2) := by ring
  rw [this]
  ring

lemma gap_nonneg (P t D : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ 1) (hD : 0 ≤ D) :
    0 ≤ 2 * |P| + 4 * (1 - t^2) * D - (1 + t) * |P + (1 - t) * (2 * D)| - (1 - t) * |P - (1 + t) * (2 * D)| := by
  have a1 : |P + (1 - t) * (2 * D)| ≤ |P| + (1 - t) * (2 * D) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (a := (1 - t) * (2 * D)) (mul_nonneg (by linarith) (by linarith))]
  have a2 : |P - (1 + t) * (2 * D)| ≤ |P| + (1 + t) * (2 * D) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (a := (1 + t) * (2 * D)) (mul_nonneg (by linarith) (by linarith))]
  nlinarith [mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 1 + t), mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ 1 - t)]

lemma sl_congr {n : ℕ} (s s' : Fin n → Fin n → ℝ) (h : Fin n → ℝ) (H : ∀ a b, h a ≠ h b → s a b = s' a b) :
    PP s h = PP s' h ∧ (∀ a, ∑ b, s a b * (h a - h b) = ∑ b, s' a b * (h a - h b)) ∧ RR s h = RR s' h ∧ sl s h = sl s' h := by
  have e1 : PP s h = PP s' h := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hh : h a = h b
    · rw [hh]; simp
    · rw [H a b hh]
  have e2 : ∀ a, ∑ b, s a b * (h a - h b) = ∑ b, s' a b * (h a - h b) := by
    intro a
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hh : h a = h b
    · rw [hh]; simp
    · rw [H a b hh]
  have e3 : RR s h = RR s' h := by unfold RR; simp only [e2]
  exact ⟨e1, e2, e3, by unfold sl; rw [e1, e3]⟩

lemma up_val {n : ℕ} (s : Fin n → Fin n → ℝ) (hs : ∀ a b, s a b = s b a) (i j : Fin n) (hij : i ≠ j) (c : ℝ) (a b : Fin n) :
    up s i j c a b = if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then c else s a b := by
  unfold up KK
  by_cases h1 : a = i
  · subst h1
    by_cases h2 : b = j
    · subst h2; simp [hij]
    · simp [h2, hij]
  · by_cases h3 : a = j
    · subst h3
      by_cases h2 : b = i
      · subst h2; simp [h1, hs a b]
      · simp [h2, h1]
    · simp [h1, h3]

lemma up_symm {n : ℕ} (s : Fin n → Fin n → ℝ) (hs : ∀ a b, s a b = s b a) (i j : Fin n) (c : ℝ) (a b : Fin n) :
    up s i j c a b = up s i j c b a := by
  unfold up KK; rw [hs a b]; ring

lemma sl_pm {n : ℕ} (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (h : Fin n → ℝ) : 0 ≤ sl (sg e) h := by
  have := pm_bound e he h
  unfold sl; linarith

lemma sl_nonneg {n : ℕ} (N : ℕ) : ∀ (s : Fin n → Fin n → ℝ) (hs : ∀ a b, s a b = s b a) (hb : ∀ a b, -1 ≤ s a b ∧ s a b ≤ 1)
    (h : Fin n → ℝ) (hN : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ s p.1 p.2 ≠ 1 ∧ s p.1 p.2 ≠ -1).card ≤ N),
    0 ≤ sl s h := by
  induction N with
  | zero =>
    intro s hs hb h hN
    have h0 := Finset.card_eq_zero.mp (Nat.le_zero.mp hN)
    have H : ∀ a b, a ≠ b → s a b = 1 ∨ s a b = -1 := by
      intro a b hab
      by_contra hc
      push Not at hc
      have : (a, b) ∈ (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ s p.1 p.2 ≠ 1 ∧ s p.1 p.2 ≠ -1) := by
        simp [hab, hc]
      rw [h0] at this; simp at this
    have := (sl_congr s (sg fun a b => decide (s a b = 1)) h (by
      intro a b hab
      have hab' : a ≠ b := fun h => hab (by rw [h])
      unfold sg
      rcases H a b hab' with h | h
      · simp [h]
      · have : ¬ ((-1:ℝ) = 1) := by norm_num
        simp [h, this])).2.2.2
    rw [this]
    exact sl_pm _ (fun i j => by rw [hs i j]) h
  | succ N ih =>
    intro s hs hb h hN
    by_cases H : ∃ i j, i ≠ j ∧ s i j ≠ 1 ∧ s i j ≠ -1
    · obtain ⟨i, j, hij, h1, h2⟩ := H
      have key : ∀ c : ℝ, (c = 1 ∨ c = -1) → 0 ≤ sl (up s i j c) h := by
        intro c hc
        apply ih _ (up_symm s hs i j c)
        · intro a b
          rw [up_val s hs i j hij]
          split_ifs
          · rcases hc with h | h <;> rw [h] <;> norm_num
          · exact hb a b
        · apply Nat.le_of_lt_succ
          refine lt_of_lt_of_le (Finset.card_lt_card ?_) hN
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            rw [up_val s hs i j hij] at hp
            split_ifs at hp with hq
            · rcases hc with h | h <;> simp [h] at hp
            · exact hp
          · intro heq
            have : (i, j) ∈ (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ s p.1 p.2 ≠ 1 ∧ s p.1 p.2 ≠ -1) := by
              simp [hij, h1, h2]
            rw [← heq] at this
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            rw [up_val s hs i j hij] at this
            rcases hc with h | h <;> simp [h] at this
      have k1 := key 1 (Or.inl rfl)
      have k2 := key (-1) (Or.inr rfl)
      have b := hb i j
      rw [sl_split s i j hij]
      have g := gap_nonneg (PP s h) (s i j) ((h i - h j)^2) b.1 b.2 (sq_nonneg _)
      have m1 := mul_nonneg (by linarith : 0 ≤ (1 + s i j)/2) k1
      have m2 := mul_nonneg (by linarith : 0 ≤ (1 - s i j)/2) k2
      linarith
    · push Not at H
      apply ih s hs hb h
      rw [Finset.card_eq_zero.mpr]
      · exact Nat.zero_le _
      · apply Finset.filter_eq_empty_iff.mpr
        intro p _ hp
        exact hp.2.2 (H p.1 p.2 hp.1 hp.2.1)

noncomputable def EE {n : ℕ} (w : Fin n → Fin n → ℝ) (u : Fin n → ℝ) : ℝ := (∑ i, ∑ j, w i j * (u i-u j)^2) / 2

lemma EE_nonneg {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j) (u : Fin n → ℝ) : 0 ≤ EE w u :=
  div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _)) (by norm_num)

lemma ac_exists {n : ℕ} (hn : 5 ≤ n) (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j) :
    ∃ a : Fin n → ℝ, ∑ i, a i = 0 ∧ ∑ i, (a i)^2 = 1 ∧ algebraicConnectivity w = EE w a ∧
      (∀ g : Fin n → ℝ, ∑ i, g i = 0 → algebraicConnectivity w * ∑ i, (g i)^2 ≤ EE w g) := by
  set K : Set (Fin n → ℝ) := {u | ∑ i, u i = 0 ∧ ∑ i, (u i)^2 = 1} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply IsClosed.inter
      · exact isClosed_eq (by fun_prop) continuous_const
      · exact isClosed_eq (by fun_prop) continuous_const
    · apply (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset
      intro u hu
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have : (u i)^2 ≤ ∑ i, (u i)^2 := Finset.single_le_sum (f := fun i => (u i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      rw [hu.2] at this
      rw [Real.norm_eq_abs]
      exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have scale : ∀ g : Fin n → ℝ, ∑ i, g i = 0 → 0 < ∑ i, (g i)^2 →
      ∃ u ∈ K, EE w g = EE w u * ∑ i, (g i)^2 := by
    intro g hg hpos
    set N := ∑ i, (g i)^2
    have hs : (Real.sqrt N)^2 = N := Real.sq_sqrt hpos.le
    have hs0 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    refine ⟨fun i => g i / Real.sqrt N, ⟨?_, ?_⟩, ?_⟩
    · rw [← Finset.sum_div, hg, zero_div]
    · simp only [div_pow, hs]; rw [← Finset.sum_div]; exact div_self hpos.ne'
    · unfold EE
      have : ∀ i j, w i j * (g i / Real.sqrt N - g j / Real.sqrt N)^2 = w i j * (g i - g j)^2 / N := by
        intro i j; rw [← sub_div, div_pow, hs]; ring
      simp only [this, ← Finset.sum_div]
      field_simp
  have hne : K.Nonempty := by
    let g : Fin n → ℝ := fun i => (if i = ⟨0, by omega⟩ then 1 else 0) - (if i = ⟨1, by omega⟩ then 1 else 0)
    have g1 : ∑ i, g i = 0 := by simp [g, Finset.sum_sub_distrib]
    have g2 : 0 < ∑ i, (g i)^2 := by
      apply Finset.sum_pos'
      · intro i _; exact sq_nonneg _
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [g]⟩
    obtain ⟨u, hu, _⟩ := scale g g1 g2
    exact ⟨u, hu⟩
  obtain ⟨a, ha, hmin⟩ := hKc.exists_isMinOn hne (f := EE w) (by unfold EE; fun_prop)
  have hval : algebraicConnectivity w = EE w a := by
    unfold algebraicConnectivity
    apply IsLeast.csInf_eq
    constructor
    · exact ⟨a, ha.1, ha.2, rfl⟩
    · rintro r ⟨u, h1, h2, rfl⟩
      exact hmin (show u ∈ K from ⟨h1, h2⟩)
  refine ⟨a, ha.1, ha.2, hval, ?_⟩
  intro g hg
  rcases (Finset.sum_nonneg fun i _ => sq_nonneg (g i) : 0 ≤ ∑ i, (g i)^2).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact EE_nonneg w hw g
  · obtain ⟨u, hu, he⟩ := scale g hg h0
    rw [he, hval]
    exact mul_le_mul_of_nonneg_right (hmin hu) h0.le

lemma EE_add {n : ℕ} (w : Fin n → Fin n → ℝ) (hs : ∀ i j, w i j = w j i) (a g : Fin n → ℝ) (t : ℝ) :
    EE w (fun i => a i + t * g i) = EE w a + 2 * t * (∑ i, g i * ∑ j, w i j * (a i - a j)) + t^2 * EE w g := by
  have h1 : ∑ i, ∑ j, w i j * (a i - a j) * (g i - g j) = 2 * ∑ i, g i * ∑ j, w i j * (a i - a j) := by
    have h2 : ∑ i, ∑ j, w i j * (a i - a j) * g j = - ∑ i, ∑ j, w i j * (a i - a j) * g i := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hs j i]; ring
    have h3 : ∑ i, g i * ∑ j, w i j * (a i - a j) = ∑ i, ∑ j, w i j * (a i - a j) * g i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp only [mul_sub, Finset.sum_sub_distrib] at h2 ⊢
    simp only [mul_sub, Finset.sum_sub_distrib] at h3
    linarith
  have h4 : ∑ i, ∑ j, w i j * ((a i + t * g i) - (a j + t * g j))^2 = ∑ i, ∑ j, w i j * (a i - a j)^2
      + 2 * t * ∑ i, ∑ j, w i j * (a i - a j) * (g i - g j) + t^2 * ∑ i, ∑ j, w i j * (g i - g j)^2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold EE
  rw [h4, h1]; ring

lemma ac_eig {n : ℕ} (hn : 5 ≤ n) (w : Fin n → Fin n → ℝ) (hs : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j) :
    ∃ a : Fin n → ℝ, ∑ i, a i = 0 ∧ ∑ i, (a i)^2 = 1 ∧
      (∀ g : Fin n → ℝ, ∑ i, g i = 0 → algebraicConnectivity w * ∑ i, (g i)^2 ≤ EE w g) ∧
      ∀ i, ∑ j, w i j * (a i - a j) = algebraicConnectivity w * a i := by
  obtain ⟨a, h1, h2, h3, h4⟩ := ac_exists hn w hw
  refine ⟨a, h1, h2, h4, ?_⟩
  set x := algebraicConnectivity w
  let g : Fin n → ℝ := fun i => ∑ j, w i j * (a i - a j) - x * a i
  have g0 : ∑ i, g i = 0 := by
    have : ∑ i, ∑ j, w i j * (a i - a j) = - ∑ i, ∑ j, w i j * (a i - a j) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hs j i]; ring
    simp only [g, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
    linarith
  have gg : ∑ i, g i * ∑ j, w i j * (a i - a j) = ∑ i, (g i)^2 + x * ∑ i, a i * g i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g]; ring
  have key : ∀ t : ℝ, 0 ≤ 2 * t * ∑ i, (g i)^2 + t^2 * (EE w g - x * ∑ i, (g i)^2) := by
    intro t
    have k := h4 (fun i => a i + t * g i) (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, g0]; ring)
    rw [EE_add w hs, gg, ← h3] at k
    have : ∑ i, (a i + t * g i)^2 = 1 + 2 * t * ∑ i, a i * g i + t^2 * ∑ i, (g i)^2 := by
      rw [← h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this] at k
    linarith
  have z : ∑ i, (g i)^2 = 0 := by
    set G := ∑ i, (g i)^2
    set C := EE w g - x * G
    have G0 : 0 ≤ G := Finset.sum_nonneg fun i _ => sq_nonneg _
    have C0 : 0 ≤ C := sub_nonneg.mpr (h4 g g0)
    by_contra hG
    have G1 : 0 < G := lt_of_le_of_ne G0 (Ne.symm hG)
    have := key (-(G / (C + 1)))
    have e : 2 * (-(G / (C + 1))) * G + (-(G / (C + 1)))^2 * C = -(G^2 * (C + 2) / (C+1)^2) := by
      field_simp; ring
    rw [e] at this
    have : 0 < G^2 * (C + 2) / (C+1)^2 := by positivity
    linarith
  intro i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (g i))).mp z i (Finset.mem_univ i)
  have := pow_eq_zero_iff (two_ne_zero) |>.mp this
  simp only [g] at this; linarith

lemma gap_pos (P t D : ℝ) (h1 : -1 < t) (h2 : t < 1) (hD : 0 < D) (hP : P ≠ 0) :
    0 < 2 * |P| + 4 * (1 - t^2) * D - (1 + t) * |P + (1 - t) * (2 * D)| - (1 - t) * |P - (1 + t) * (2 * D)| := by
  have x1 : 0 < (1 - t) * (2 * D) := mul_pos (by linarith) (by linarith)
  have x2 : 0 < (1 + t) * (2 * D) := mul_pos (by linarith) (by linarith)
  have b1 : 0 < 1 + t := by linarith
  have b2 : 0 < 1 - t := by linarith
  have a1 : |P + (1 - t) * (2 * D)| ≤ |P| + (1 - t) * (2 * D) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg x1.le]
  have a2 : |P - (1 + t) * (2 * D)| ≤ |P| + (1 + t) * (2 * D) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg x2.le]
  rcases lt_or_gt_of_ne hP with h | h
  · have a1' : |P + (1 - t) * (2 * D)| < |P| + (1 - t) * (2 * D) := by
      rw [abs_of_neg h, abs_lt]; constructor <;> linarith
    nlinarith [mul_lt_mul_of_pos_left a1' b1, mul_le_mul_of_nonneg_left a2 b2.le]
  · have a2' : |P - (1 + t) * (2 * D)| < |P| + (1 + t) * (2 * D) := by
      rw [abs_of_pos h, abs_lt]; constructor <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left a1 b1.le, mul_lt_mul_of_pos_left a2' b2]

lemma MD_eq_vis {n : ℕ} {c : Bool} {e : Fin n → Fin n → Bool} (ht : tot c e = 0) (h : Fin n → ℝ) (hE : MD e h = Col c e h)
    (a b : Fin n) (hab : h a ≠ h b) : mm e a b = if e a b = c then 1 else 0 := by
  unfold MD Col at hE
  have k1 := (Finset.sum_eq_sum_iff_of_le (fun i _ => Finset.sum_le_sum fun j _ => colterm ht h i j)).mp hE.symm a (Finset.mem_univ a)
  have k2 := (Finset.sum_eq_sum_iff_of_le (fun j _ => colterm ht h a j)).mp k1 b (Finset.mem_univ b)
  have : (h a - h b)^2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hab)
  exact (mul_right_cancel₀ this k2).symm

lemma both_ge {n : ℕ} (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (h : Fin n → ℝ) :
    tot false e * Col true e h + tot true e * Col false e h ≤ (tot true e + tot false e) * MD e h := by
  have k := MD_both e he h
  have k1 := quad_nonneg e h
  have k2 : 0 ≤ ∑ i, ∑ j, slack true e i j * (h i - h j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => slackD_nonneg e he h i j
  linarith

lemma pm_eq_pos {n : ℕ} (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (h : Fin n → ℝ)
    (h0 : sl (sg e) h = 0) (hP : 0 < PP (sg e) h) (a b : Fin n) (hab : h a ≠ h b) :
    mm e a b = if e a b = false then 1 else 0 := by
  unfold sl at h0
  rw [abs_of_pos hP, RR_eq e he, PP_eq, SS_eq e] at h0
  rw [PP_eq] at hP
  have hE : MD e h = Col false e h := by linarith
  have T1 := tot_nonneg true e
  have T2 := tot_nonneg false e
  have k := both_ge e he h
  have : tot false e = 0 := by
    by_contra hne
    have T3 : 0 < tot false e := lt_of_le_of_ne T2 (Ne.symm hne)
    rw [hE] at k
    nlinarith [mul_pos T3 hP]
  exact MD_eq_vis this h hE a b hab

lemma pm_eq_neg {n : ℕ} (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (h : Fin n → ℝ)
    (h0 : sl (sg e) h = 0) (hP : PP (sg e) h < 0) (a b : Fin n) (hab : h a ≠ h b) :
    mm e a b = if e a b = true then 1 else 0 := by
  unfold sl at h0
  rw [abs_of_neg hP, RR_eq e he, PP_eq, SS_eq e] at h0
  rw [PP_eq] at hP
  have hE : MD e h = Col true e h := by linarith
  have T1 := tot_nonneg true e
  have T2 := tot_nonneg false e
  have k := both_ge e he h
  have : tot true e = 0 := by
    by_contra hne
    have T3 : 0 < tot true e := lt_of_le_of_ne T1 (Ne.symm hne)
    rw [hE] at k
    nlinarith [mul_pos T3 (neg_pos.mpr hP)]
  exact MD_eq_vis this h hE a b hab

lemma mm_zero {n : ℕ} {e : Fin n → Fin n → Bool} {a b : Fin n} (h : mm e a b = 0) (k : Fin n) :
    ¬ (e a k ≠ e a b ∧ e b k ≠ e a b) := by
  intro hk
  have h1 : tt e a b k = 1 := by unfold tt; rw [if_pos hk]
  have := Finset.single_le_sum (f := fun k => tt e a b k) (fun k _ => tt_nonneg e a b k) (Finset.mem_univ k)
  have h2 : ∑ k, tt e a b k = 0 := h
  simp only [h1, h2] at this
  linarith

lemma star_ne {n : ℕ} (s : Fin n → Fin n → ℝ) (hs : ∀ a b, s a b = s b a) (h : Fin n → ℝ) (i j k0 : Fin n)
    (hij : i ≠ j) (hk1 : k0 ≠ i) (hk2 : k0 ≠ j) (hvis : h i ≠ h j) (hc : ∀ k, k ≠ j → h k = h i)
    (h1 : -1 < s i j) (h2 : s i j < 1) (hP : PP s h = 0) (η : ℝ) (hη : η = 1 ∨ η = -1)
    (hall : ∀ k, k ≠ i → k ≠ j → s j k = η) : False := by
  have hD : 0 < (h j - h i)^2 := by
    have := sub_ne_zero.mpr hvis.symm
    positivity
  have e1 : PP s h = 2 * ∑ b, s j b * (h j - h b)^2 := by
    have : ∀ a b, s a b * (h a - h b)^2 = (if a = j then s j b * (h j - h b)^2 else 0) + (if b = j then s j a * (h j - h a)^2 else 0) := by
      intro a b
      by_cases x : a = j
      · by_cases y : b = j
        · rw [x, y]; simp
        · rw [x]; simp [y]
      · by_cases y : b = j
        · rw [y, hs a j]; simp [x]; left; ring
        · simp [x, y, hc a x, hc b y]
    unfold PP
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => this a b]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    ring
  have e2 : ∑ b, η * (s j b * (h j - h b)^2) = 0 := by
    have e0 : ∑ b, s j b * (h j - h b)^2 = 0 := by linarith
    rw [← Finset.mul_sum, e0, mul_zero]
  have hηη : η * η = 1 := by rcases hη with h | h <;> rw [h] <;> norm_num
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at e2
  have e3 : η * (s j k0 * (h j - h k0)^2) ≤ ∑ b ∈ Finset.univ.erase i, η * (s j b * (h j - h b)^2) := by
    apply Finset.single_le_sum (f := fun b => η * (s j b * (h j - h b)^2))
    · intro b hb
      by_cases x : b = j
      · rw [x]; simp
      · have : η * (s j b * (h j - h b)^2) = (h j - h b)^2 := by
          rw [hall b (Finset.ne_of_mem_erase hb) x, ← mul_assoc, hηη, one_mul]
        simp only [this]; positivity
    · exact Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ _⟩
  have e4 : η * (s j k0 * (h j - h k0)^2) = (h j - h i)^2 := by
    rw [hall k0 hk1 hk2, ← mul_assoc, hηη, one_mul, hc k0 hk2]
  rw [hs j i] at e2
  have e5 : 0 < 1 + η * s i j := by rcases hη with h | h <;> rw [h] <;> linarith
  nlinarith [mul_pos e5 hD]

lemma struct_frac {n : ℕ} (hn : 5 ≤ n) (s : Fin n → Fin n → ℝ) (hs : ∀ a b, s a b = s b a) (hb : ∀ a b, -1 ≤ s a b ∧ s a b ≤ 1)
    (h : Fin n → ℝ) (i j : Fin n) (hvis : h i ≠ h j) (h1 : -1 < s i j) (h2 : s i j < 1)
    (hP : PP s h = 0) (hsl : sl s h = 0) :
    ∃ u v, u ≠ v ∧ -1 < s u v ∧ s u v < 1 ∧ ∀ k, k ≠ u → k ≠ v → s u k = 1 ∧ s v k = -1 := by
  have hij : i ≠ j := fun h' => hvis (by rw [h'])
  have hD : 0 < (h i - h j)^2 := by
    have := sub_ne_zero.mpr hvis
    positivity
  have ub : ∀ c : ℝ, (c = 1 ∨ c = -1) → ∀ a b, -1 ≤ up s i j c a b ∧ up s i j c a b ≤ 1 := by
    intro c hc a b
    rw [up_val s hs i j hij]
    split_ifs
    · rcases hc with h | h <;> rw [h] <;> norm_num
    · exact hb a b
  have n1 := sl_nonneg _ (up s i j 1) (up_symm s hs i j 1) (ub 1 (Or.inl rfl)) h le_rfl
  have n2 := sl_nonneg _ (up s i j (-1)) (up_symm s hs i j (-1)) (ub (-1) (Or.inr rfl)) h le_rfl
  have sp := sl_split s i j hij h
  have g := gap_nonneg (PP s h) (s i j) ((h i - h j)^2) h1.le h2.le hD.le
  have z1 : sl (up s i j 1) h = 0 := by
    have m1 : 0 ≤ (1 + s i j)/2 * sl (up s i j 1) h := mul_nonneg (by linarith) n1
    have m2 : 0 ≤ (1 - s i j)/2 * sl (up s i j (-1)) h := mul_nonneg (by linarith) n2
    have : (1 + s i j)/2 * sl (up s i j 1) h = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have z2 : sl (up s i j (-1)) h = 0 := by
    have m1 : 0 ≤ (1 + s i j)/2 * sl (up s i j 1) h := mul_nonneg (by linarith) n1
    have m2 : 0 ≤ (1 - s i j)/2 * sl (up s i j (-1)) h := mul_nonneg (by linarith) n2
    have : (1 - s i j)/2 * sl (up s i j (-1)) h = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have P1 : 0 < PP (up s i j 1) h := by
    rw [PP_up, hP]; have := mul_pos (by linarith : 0 < 1 - s i j) hD; linarith
  have P2 : PP (up s i j (-1)) h < 0 := by
    rw [PP_up, hP]; have := mul_pos (by linarith : 0 < 1 + s i j) hD; linarith
  -- other visible edges are ±1
  have V : ∀ a b, h a ≠ h b → ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i)) → s a b = 1 ∨ s a b = -1 := by
    intro a b hab hne
    by_contra hc
    push Not at hc
    have hb' := hb a b
    have q1 : -1 < s a b := lt_of_le_of_ne hb'.1 (Ne.symm hc.2)
    have q2 : s a b < 1 := lt_of_le_of_ne hb'.2 hc.1
    have hab' : a ≠ b := fun h' => hab (by rw [h'])
    have val : up s i j 1 a b = s a b := by rw [up_val s hs i j hij, if_neg hne]
    have us := up_symm s hs i j 1
    have ubb : ∀ c : ℝ, (c = 1 ∨ c = -1) → ∀ x y, -1 ≤ up (up s i j 1) a b c x y ∧ up (up s i j 1) a b c x y ≤ 1 := by
      intro c hc x y
      rw [up_val _ us a b hab']
      split_ifs
      · rcases hc with h | h <;> rw [h] <;> norm_num
      · exact ub 1 (Or.inl rfl) x y
    have n1 := sl_nonneg _ (up (up s i j 1) a b 1) (up_symm _ us a b 1) (ubb 1 (Or.inl rfl)) h le_rfl
    have n2 := sl_nonneg _ (up (up s i j 1) a b (-1)) (up_symm _ us a b (-1)) (ubb (-1) (Or.inr rfl)) h le_rfl
    have sp := sl_split (up s i j 1) a b hab' h
    have hD' : 0 < (h a - h b)^2 := by
      have := sub_ne_zero.mpr hab
      positivity
    have g := gap_pos (PP (up s i j 1) h) (up s i j 1 a b) ((h a - h b)^2) (by rw [val]; exact q1) (by rw [val]; exact q2) hD' P1.ne'
    have m1 : 0 ≤ (1 + up s i j 1 a b)/2 * sl (up (up s i j 1) a b 1) h := mul_nonneg (by rw [val]; linarith) n1
    have m2 : 0 ≤ (1 - up s i j 1 a b)/2 * sl (up (up s i j 1) a b (-1)) h := mul_nonneg (by rw [val]; linarith) n2
    linarith
  let e : Bool → Fin n → Fin n → Bool := fun c a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then c else decide (s a b = 1)
  have esymm : ∀ c a b, e c a b = e c b a := by
    intro c a b
    simp only [e, hs a b]
    congr 1
    apply propext; tauto
  have eoff : ∀ c a b, ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i)) → e c a b = decide (s a b = 1) := by
    intro c a b hh; simp only [e]; rw [if_neg hh]
  have eij : ∀ c, e c i j = c := by intro c; simp [e]
  have cg : ∀ c : Bool, ∀ a b, h a ≠ h b → up s i j (if c = true then 1 else -1) a b = sg (e c) a b := by
    intro c a b hab
    rw [up_val s hs i j hij]
    unfold sg
    by_cases hh : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
    · have e0 : e c a b = c := by simp only [e]; exact if_pos hh
      rw [if_pos hh]; simp only [e0]
    · rw [if_neg hh, eoff c a b hh]
      rcases V a b hab hh with h | h
      · simp [h]
      · have : ¬ ((-1:ℝ) = 1) := by norm_num
        simp [h, this]
  have c1 := sl_congr _ _ h (cg true)
  have c2 := sl_congr _ _ h (cg false)
  simp only [if_true] at c1
  simp only [Bool.false_eq_true, if_false] at c2
  have M1 := pm_eq_pos (e true) (esymm true) h (by rw [← c1.2.2.2]; exact z1) (by rw [← c1.1]; exact P1)
  have M2 := pm_eq_neg (e false) (esymm false) h (by rw [← c2.2.2.2]; exact z2) (by rw [← c2.1]; exact P2)
  set Q : Fin n → Fin n → Bool := fun a b => decide (s a b = 1) with hQ
  have Qs : ∀ a b, Q a b = Q b a := by intro a b; simp only [hQ, hs a b]
  have eQ : ∀ c a b, b ≠ i → b ≠ j → e c a b = Q a b := by
    intro c a b x y; apply eoff; rintro (⟨_, h⟩ | ⟨_, h⟩); exacts [y h, x h]
  have eQ' : ∀ c a b, b ≠ i → b ≠ j → e c b a = Q b a := by
    intro c a b x y; rw [esymm, eQ c a b x y, Qs]
  -- F1
  have F1 : ∀ k, k ≠ i → k ≠ j → Q i k ≠ Q j k := by
    intro k x y heq
    have w1 := M1 i j hvis
    rw [eij] at w1
    simp only [Bool.true_eq_false, if_false] at w1
    have w2 := M2 i j hvis
    rw [eij] at w2
    simp only [Bool.false_eq_true, if_false] at w2
    have v1 := mm_zero w1 k
    have v2 := mm_zero w2 k
    rw [eij, eQ _ _ _ x y, eQ _ _ _ x y, heq] at v1 v2
    revert v1 v2; generalize Q j k = z; revert z; decide
  have F2 : ∀ k k', k ≠ i → k ≠ j → k' ≠ i → k' ≠ j → h k = h k' := by
    intro k k' x y x' y'
    by_contra hne
    have w1 := M1 k k' hne
    have w2 := M2 k k' hne
    have : mm (e true) k k' = mm (e false) k k' := by
      unfold mm tt
      simp only [eQ' _ _ _ x y, eQ' _ _ _ x' y']
    rw [this, w2, eQ _ _ _ x' y', eQ _ _ _ x' y'] at w1
    revert w1; generalize Q k k' = z; cases z <;> norm_num
  have F3 : ∀ m, (m = i ∨ m = j) → ∀ k k', k ≠ i → k ≠ j → k' ≠ i → k' ≠ j → h m ≠ h k → Q m k = true → Q m k' = false → False := by
    intro m _ k k' x y x' y' hv t1 t2
    have hv' : h m ≠ h k' := by rw [F2 k' k x' y' x y]; exact hv
    have w1 := M1 m k hv
    rw [eQ _ _ _ x y, t1] at w1
    simp only [Bool.true_eq_false, if_false] at w1
    have w2 := M2 m k' hv'
    rw [eQ _ _ _ x' y', t2] at w2
    simp only [Bool.false_eq_true, if_false] at w2
    have v1 := mm_zero w1 k'
    have v2 := mm_zero w2 k
    rw [eQ _ _ _ x y, eQ _ _ _ x' y', eQ _ _ _ x' y', t1, t2] at v1
    rw [eQ _ _ _ x y, eQ _ _ _ x' y', eQ _ _ _ x y, t1, t2, Qs k' k] at v2
    revert v1 v2; generalize Q k k' = z; revert z; decide
  obtain ⟨k0, k01, k02⟩ : ∃ k0 : Fin n, k0 ≠ i ∧ k0 ≠ j := by
    have : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_le_two (by omega)
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card this
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨k, hk.1, hk.2⟩
  -- all k have the same type as k0
  have F5 : ∀ k, k ≠ i → k ≠ j → Q i k = Q i k0 ∧ Q j k = Q j k0 := by
    intro k x y
    have f := F1 k x y
    have f0 := F1 k0 k01 k02
    by_cases hv : h i = h k0
    · have hv' : h j ≠ h k0 := by rw [← hv]; exact hvis.symm
      have hv'' : h j ≠ h k := by rw [F2 k k0 x y k01 k02]; exact hv'
      have g1 := F3 j (Or.inr rfl) k k0 x y k01 k02 hv''
      have g2 := F3 j (Or.inr rfl) k0 k k01 k02 x y hv'
      revert f f0 g1 g2
      generalize Q i k = a1; generalize Q i k0 = a2; generalize Q j k = a3; generalize Q j k0 = a4
      cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> simp
    · have hv'' : h i ≠ h k := by rw [F2 k k0 x y k01 k02]; exact hv
      have g1 := F3 i (Or.inl rfl) k k0 x y k01 k02 hv''
      have g2 := F3 i (Or.inl rfl) k0 k k01 k02 x y hv
      revert f f0 g1 g2
      generalize Q i k = a1; generalize Q i k0 = a2; generalize Q j k = a3; generalize Q j k0 = a4
      cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> simp
  have Qv : ∀ m k, (m = i ∨ m = j) → k ≠ i → k ≠ j → h m ≠ h k → s m k = if Q m k = true then 1 else -1 := by
    intro m k _ x y hv
    rcases V m k hv (by rintro (⟨_, h⟩ | ⟨_, h⟩); exacts [y h, x h]) with h | h
    · simp [hQ, h]
    · have : ¬ ((-1:ℝ) = 1) := by norm_num
      simp [hQ, h, this]
  have hη : ∀ b : Bool, (if b = true then (1:ℝ) else -1) = 1 ∨ (if b = true then (1:ℝ) else -1) = -1 := by
    intro b; cases b <;> simp
  have vi : h i ≠ h k0 := by
    intro hv
    refine star_ne s hs h i j k0 hij k01 k02 hvis ?_ h1 h2 hP _ (hη (Q j k0)) ?_
    · intro k hk
      by_cases x : k = i
      · rw [x]
      · rw [hv]; exact F2 k k0 x hk k01 k02
    · intro k x y
      rw [Qv j k (Or.inr rfl) x y (by rw [F2 k k0 x y k01 k02, ← hv]; exact hvis.symm), (F5 k x y).2]
  have vj : h j ≠ h k0 := by
    intro hv
    refine star_ne s hs h j i k0 hij.symm k02 k01 hvis.symm ?_ (by rw [hs]; exact h1) (by rw [hs]; exact h2) hP _ (hη (Q i k0)) ?_
    · intro k hk
      by_cases x : k = j
      · rw [x]
      · rw [hv]; exact F2 k k0 hk x k01 k02
    · intro k y x
      rw [Qv i k (Or.inl rfl) x y (by rw [F2 k k0 x y k01 k02, ← hv]; exact hvis), (F5 k x y).1]
  have fin : ∀ k, k ≠ i → k ≠ j → s i k = (if Q i k0 = true then 1 else -1) ∧ s j k = (if Q j k0 = true then 1 else -1) := by
    intro k x y
    constructor
    · rw [Qv i k (Or.inl rfl) x y (by rw [F2 k k0 x y k01 k02]; exact vi), (F5 k x y).1]
    · rw [Qv j k (Or.inr rfl) x y (by rw [F2 k k0 x y k01 k02]; exact vj), (F5 k x y).2]
  have f0 := F1 k0 k01 k02
  cases hq : Q i k0
  · have hq' : Q j k0 = true := by rw [hq] at f0; revert f0; cases Q j k0 <;> decide
    refine ⟨j, i, hij.symm, by rw [hs]; exact h1, by rw [hs]; exact h2, fun k y x => ?_⟩
    have := fin k x y
    rw [hq, hq'] at this
    simpa using this.symm
  · have hq' : Q j k0 = false := by rw [hq] at f0; revert f0; cases Q j k0 <;> decide
    refine ⟨i, j, hij, h1, h2, fun k x y => ?_⟩
    have := fin k x y
    rw [hq, hq'] at this
    simpa using this

lemma PP_row {n : ℕ} (s : Fin n → Fin n → ℝ) (hs : ∀ i j, s i j = s j i) (h : Fin n → ℝ) :
    PP s h = 2 * ∑ i, h i * ∑ j, s i j * (h i - h j) := by
  have k := EE_add s hs h h (-1)
  have z : EE s (fun i => h i + -1 * h i) = 0 := by unfold EE; simp
  have e : PP s h = 2 * EE s h := by unfold PP EE; ring
  rw [z] at k; rw [e]; linarith

lemma SS_val {n : ℕ} (h : Fin n → ℝ) (h0 : ∑ i, h i = 0) : SS h = 2 * n * ∑ i, (h i)^2 := by
  unfold SS
  have : ∀ i, ∑ j, (h i - h j)^2 = n * (h i)^2 + ∑ j, (h j)^2 := by
    intro i
    have : ∀ j, (h i - h j)^2 = (h i)^2 - 2 * h i * h j + (h j)^2 := fun j => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h0]
    simp
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp; ring

lemma comb_vals {n : ℕ} (s : Fin n → Fin n → ℝ) (hs : ∀ i j, s i j = s j i) (a b : Fin n → ℝ) (α β : ℝ)
    (a0 : ∑ i, a i = 0) (b0 : ∑ i, b i = 0) (a1 : ∑ i, (a i)^2 = 1) (b1 : ∑ i, (b i)^2 = 1) (ab : ∑ i, a i * b i = 0)
    (ra : ∀ i, ∑ j, s i j * (a i - a j) = α * a i) (rb : ∀ i, ∑ j, s i j * (b i - b j) = -β * b i) (p q : ℝ) :
    ∑ i, (p * a i + q * b i) = 0 ∧
    SS (fun i => p * a i + q * b i) = 2 * n * (p^2 + q^2) ∧
    PP s (fun i => p * a i + q * b i) = 2 * (α * p^2 - β * q^2) ∧
    RR s (fun i => p * a i + q * b i) = α^2 * p^2 + β^2 * q^2 := by
  have m0 : ∑ i, (p * a i + q * b i) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a0, b0]; ring
  have gen : ∀ x y z : ℝ, ∑ i, (x * (a i)^2 + y * (b i)^2 + z * (a i * b i)) = x + y := by
    intro x y z
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, a1, b1, ab]; ring
  have row : ∀ i, ∑ j, s i j * ((p * a i + q * b i) - (p * a j + q * b j)) = p * (α * a i) + q * (-β * b i) := by
    intro i
    rw [← ra i, ← rb i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨m0, ?_, ?_, ?_⟩
  · rw [SS_val _ m0]
    rw [← gen (p^2) (q^2) (2 * p * q)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  · rw [PP_row s hs]
    simp only [row]
    rw [show α * p^2 - β * q^2 = α * p^2 + (-β * q^2) by ring, ← gen (α * p^2) (-β * q^2) (p * q * (α - β))]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  · unfold RR
    simp only [row]
    rw [← gen (α^2 * p^2) (β^2 * q^2) (-2 * p * q * α * β)]
    refine Finset.sum_congr rfl fun j _ => by ring

lemma bad_dd {n : ℕ} {c : Bool} {e : Fin n → Fin n → Bool} {i j : Fin n} (h : bad c e i j ≠ 0) : 1 ≤ dd c e i := by
  have h1 := bad_le_dd c e i j
  rcases bad_cases c e i j with h2 | h2
  · exact absurd h2 h
  · linarith

lemma dd_one {n : ℕ} {c : Bool} {e : Fin n → Fin n → Bool} {i : Fin n} (h : dd c e i ≠ 0) : 1 ≤ dd c e i := by
  obtain ⟨j, hj⟩ := dd_pos h; exact bad_dd hj

lemma bad_alt {n : ℕ} {c : Bool} {e : Fin n → Fin n → Bool} (he : ∀ i j, e i j = e j i) {u v p q : Fin n}
    (h1 : bad c e u v ≠ 0) (h2 : bad (!c) e p q ≠ 0) : e u p ≠ e v p ∧ e u q = !(e u p) ∧ e v q = !(e v p) := by
  have a1 := (bad_one h1).2.2 p
  have a2 := (bad_one h1).2.2 q
  have b1 := (bad_one h2).2.2 u
  have b2 := (bad_one h2).2.2 v
  rw [he p u, he q u] at b1
  rw [he p v, he q v] at b2
  clear h1 h2
  revert a1 a2 b1 b2
  generalize e u p = x; generalize e v p = y; generalize e u q = z; generalize e v q = t
  cases c <;> cases x <;> cases y <;> cases z <;> cases t <;> simp

lemma bad_tri {n : ℕ} {c : Bool} {e : Fin n → Fin n → Bool} (he : ∀ i j, e i j = e j i) {u v k p q : Fin n}
    (h1 : bad c e u v ≠ 0) (h3 : bad c e k u ≠ 0) (h4 : bad c e k v ≠ 0) (h2 : bad (!c) e p q ≠ 0) : False := by
  have a := (bad_alt he h1 h2).1
  have b := (bad_alt he h3 h2).1
  have d := (bad_alt he h4 h2).1
  revert a b d
  generalize e u p = x; generalize e v p = y; generalize e k p = z
  cases x <;> cases y <;> cases z <;> simp

lemma slack_I {n : ℕ} {e : Fin n → Fin n → Bool} (hA : 0 < tot true e) (hB : 0 < tot false e)
    {i j : Fin n} (hij : i ≠ j) (h : slack true e i j = 0) :
    bad true e i j ≠ 0 ∨ bad false e i j ≠ 0 ∨ (dd true e i ≠ 0 ∧ dd false e j ≠ 0) ∨ (dd true e j ≠ 0 ∧ dd false e i ≠ 0) := by
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have p1 : dd true e i * dd false e j = 0 := by
    by_cases x : dd true e i = 0
    · rw [x, zero_mul]
    · rw [c3 x, mul_zero]
  have p2 : dd true e j * dd false e i = 0 := by
    by_cases x : dd true e j = 0
    · rw [x, zero_mul]
    · rw [c4 x, mul_zero]
  have m : 1 ≤ mm e i j := mm_ge_one e i j hij (by cases e i j <;> assumption)
  unfold slack at h
  rw [Bool.not_true, p1, p2, c1, c2] at h
  have := mul_le_mul_of_nonneg_left m (by linarith : 0 ≤ tot true e + tot false e)
  cases hq : e i j <;> rw [hq] at h <;> simp only [Bool.not_true, Bool.not_false] at h <;> linarith

lemma slack_II {n : ℕ} {e : Fin n → Fin n → Bool} (he : ∀ i j, e i j = e j i) (hA : 0 < tot true e) (hB : 0 < tot false e)
    {i j : Fin n} (hi : dd true e i ≠ 0) (hj : dd false e j ≠ 0) (h : slack true e i j = 0) :
    (e i j = true → tot true e = 2 * dd true e i ∧ dd false e j = 1) ∧
    (e i j = false → tot false e = 2 * dd false e j ∧ dd true e i = 1) := by
  have i0 : dd false e i = 0 := (dd_disj true e he i).resolve_left hi
  have j0 : dd true e j = 0 := (dd_disj true e he j).resolve_right hj
  have b1 : bad true e i j = 0 := by
    have := bad_le_dd true e j i
    rw [j0, bad_symm true e he] at this
    exact le_antisymm this (bad_nonneg _ _ _ _)
  have b2 : bad false e i j = 0 := by
    have := bad_le_dd false e i j
    rw [i0] at this
    exact le_antisymm this (bad_nonneg _ _ _ _)
  have o1 := dd_one hi
  have o2 := dd_one hj
  have t1 := two_dd_le_tot true e he i
  have t2 := two_dd_le_tot false e he j
  have m1 := dd_le_mm e he i j
  have m2 := dd_le_mm e he j i
  rw [← mm_symm e he i j, ← he i j] at m2
  unfold slack at h
  rw [Bool.not_true, i0, j0, b1, b2] at h
  constructor
  · intro hq
    rw [hq] at h m1
    simp only [Bool.not_true] at h m1
    have x := mul_le_mul_of_nonneg_left m1 (by linarith : 0 ≤ tot true e + tot false e)
    have y1 : 0 ≤ dd false e j * (tot true e - 2 * dd true e i) := mul_nonneg (by linarith) (by linarith)
    have y2 : 0 ≤ tot false e * (dd false e j - 1) := mul_nonneg hB.le (by linarith)
    have z1 : dd false e j * (tot true e - 2 * dd true e i) = 0 := by nlinarith
    have z2 : tot false e * (dd false e j - 1) = 0 := by nlinarith
    constructor
    · have := (mul_eq_zero.mp z1).resolve_left hj; linarith
    · have := (mul_eq_zero.mp z2).resolve_left hB.ne'; linarith
  · intro hq
    rw [hq] at h m2
    simp only [Bool.not_false] at h m2
    have x := mul_le_mul_of_nonneg_left m2 (by linarith : 0 ≤ tot true e + tot false e)
    have y1 : 0 ≤ dd true e i * (tot false e - 2 * dd false e j) := mul_nonneg (by linarith) (by linarith)
    have y2 : 0 ≤ tot true e * (dd true e i - 1) := mul_nonneg hA.le (by linarith)
    have z1 : dd true e i * (tot false e - 2 * dd false e j) = 0 := by nlinarith
    have z2 : tot true e * (dd true e i - 1) = 0 := by nlinarith
    constructor
    · have := (mul_eq_zero.mp z1).resolve_left hi; linarith
    · have := (mul_eq_zero.mp z2).resolve_left hA.ne'; linarith

lemma three_le {n : ℕ} (c : Bool) (e : Fin n → Fin n → Bool) (u v k : Fin n) (h1 : u ≠ v) (h2 : k ≠ u) (h3 : k ≠ v) :
    dd c e u + dd c e v + dd c e k ≤ tot c e := by
  have : ∑ i ∈ ({u, v, k} : Finset (Fin n)), dd c e i ≤ tot c e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => dd_nonneg c e i)
  rw [Finset.sum_insert (by simp [h1, h2.symm]), Finset.sum_insert (by simp [h3.symm]), Finset.sum_singleton] at this
  linarith

lemma two_val {n : ℕ} (hn : 5 ≤ n) (a b : Fin n → ℝ)
    (a0 : ∑ i, a i = 0) (b0 : ∑ i, b i = 0) (a1 : ∑ i, (a i)^2 = 1) (b1 : ∑ i, (b i)^2 = 1) (ab : ∑ i, a i * b i = 0)
    (u v : Fin n) (H : ∀ k, (a k = a u ∧ b k = b u) ∨ (a k = a v ∧ b k = b v)) : False := by
  have hn' : (n:ℝ) ≠ 0 := by have : n ≠ 0 := by omega
                             exact_mod_cast this
  have L : ∀ i, (b u - b v) * a i - (a u - a v) * b i = (b u - b v) * a v - (a u - a v) * b v := by
    intro i; rcases H i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  have C0 : (b u - b v) * a v - (a u - a v) * b v = 0 := by
    have : ∑ i, ((b u - b v) * a i - (a u - a v) * b i) = n * ((b u - b v) * a v - (a u - a v) * b v) := by
      simp only [L]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a0, b0] at this
    have h2 : (n:ℝ) * ((b u - b v) * a v - (a u - a v) * b v) = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hn'
  have L2 : ∑ i, ((b u - b v) * (a i * b i) - (a u - a v) * (b i)^2) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    have := L i; rw [C0] at this
    linear_combination (b i) * this
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ab, b1] at L2
  have euv : a u = a v := by linarith
  have all : ∀ i, a i = a v := by intro i; rcases H i with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact euv
  have av : a v = 0 := by
    have : ∑ i, a i = n * a v := by simp only [all]; simp
    rw [a0] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hn'
  simp only [all, av] at a1
  norm_num at a1

lemma pm_tight {n : ℕ} (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (a b : Fin n → ℝ) (α β : ℝ)
    (hN : α * β = n * (n - 2))
    (CV : ∀ p q : ℝ, ∑ i, (p * a i + q * b i) = 0 ∧
      SS (fun i => p * a i + q * b i) = 2 * n * (p^2 + q^2) ∧
      PP (sg e) (fun i => p * a i + q * b i) = 2 * (α * p^2 - β * q^2) ∧
      RR (sg e) (fun i => p * a i + q * b i) = α^2 * p^2 + β^2 * q^2) :
    ∀ p q : ℝ, p^2 = β → q^2 = α →
      (∀ i j, p * a i + q * b i ≠ p * a j + q * b j → slack true e i j = 0) ∧
      (∀ i j k l, bad true e i j ≠ 0 → bad false e k l ≠ 0 →
        (p * a i + q * b i) + (p * a j + q * b j) - (p * a k + q * b k) - (p * a l + q * b l) = 0) := by
    intro p q hp hq
    obtain ⟨_, c1, c2, c3⟩ := CV p q
    set h : Fin n → ℝ := fun i => p * a i + q * b i with hh
    have r := RR_eq e he h
    have c1' := c1
    rw [SS_eq e] at c1'
    rw [PP_eq] at c2
    rw [c1, c3] at r
    rw [hp, hq] at r c1' c2
    have z0 : 2 * (α * β - β * α) = 0 := by ring
    rw [z0] at c2
    have M := MD_both e he h
    have q0 := quad_nonneg e h
    have s0 : 0 ≤ ∑ i, ∑ j, slack true e i j * (h i - h j)^2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => slackD_nonneg e he h i j
    have e1 : Col true e h = n * (α + β) := by linarith
    have e2 : Col false e h = n * (α + β) := by linarith
    have e3 : MD e h = n * (α + β) := by
      have : α^2 * β + β^2 * α = n * (n - 2) * (α + β) := by rw [← hN]; ring
      rw [this] at r
      linarith
    rw [e1, e2, e3] at M
    have sq : ∑ i, ∑ j, slack true e i j * (h i - h j)^2 + quad e h = 0 := by linarith
    have s1 : ∑ i, ∑ j, slack true e i j * (h i - h j)^2 = 0 := by linarith
    have q1 : quad e h = 0 := by linarith
    constructor
    · intro i j hij
      have t1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => slackD_nonneg e he h i j)).mp s1 i (Finset.mem_univ i)
      have t2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => slackD_nonneg e he h i j)).mp t1 j (Finset.mem_univ j)
      exact (mul_eq_zero.mp t2).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hij))
    · intro i j k l h1 h2
      have nn : ∀ i j k l, 0 ≤ bad true e i j * bad false e k l * (h i + h j - h k - h l)^2 := fun i j k l =>
        mul_nonneg (mul_nonneg (bad_nonneg _ _ _ _) (bad_nonneg _ _ _ _)) (sq_nonneg _)
      unfold quad at q1
      have t1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => nn i j k l)).mp q1 i (Finset.mem_univ i)
      have t2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => nn i j k l)).mp t1 j (Finset.mem_univ j)
      have t3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun l _ => nn i j k l)).mp t2 k (Finset.mem_univ k)
      have t4 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => nn i j k l)).mp t3 l (Finset.mem_univ l)
      have t5 := (mul_eq_zero.mp t4).resolve_left (mul_ne_zero h1 h2)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp t5

set_option maxHeartbeats 800000 in
lemma no_pm {n : ℕ} (hn : 5 ≤ n) (e : Fin n → Fin n → Bool) (he : ∀ i j, e i j = e j i) (a b : Fin n → ℝ) (α β : ℝ)
    (a0 : ∑ i, a i = 0) (b0 : ∑ i, b i = 0) (a1 : ∑ i, (a i)^2 = 1) (b1 : ∑ i, (b i)^2 = 1) (ab : ∑ i, a i * b i = 0)
    (ra : ∀ i, ∑ j, sg e i j * (a i - a j) = α * a i) (rb : ∀ i, ∑ j, sg e i j * (b i - b j) = -β * b i)
    (hα : 0 < α) (hβ : 0 < β) (hN : α * β = n * (n - 2)) (d1 : α < β + 2) (d2 : β < α + 2) : False := by
  have sgs : ∀ i j, sg e i j = sg e j i := by intro i j; unfold sg; rw [he]
  have CV := comb_vals (sg e) sgs a b α β a0 b0 a1 b1 ab ra rb
  have hA : 0 < tot true e := by
    refine lt_of_le_of_ne (tot_nonneg _ _) (Ne.symm fun h0 => ?_)
    obtain ⟨_, c1, c2, c3⟩ := CV 1 0
    have k := MD_col h0 (fun i => 1 * a i + 0 * b i)
    have r := RR_eq e he (fun i => 1 * a i + 0 * b i)
    rw [PP_eq] at c2
    have c1' := c1
    rw [SS_eq e] at c1'
    rw [c1, c3] at r
    linarith [mul_pos hα (by linarith : 0 < α + 2 - β)]
  have hB : 0 < tot false e := by
    refine lt_of_le_of_ne (tot_nonneg _ _) (Ne.symm fun h0 => ?_)
    obtain ⟨_, c1, c2, c3⟩ := CV 0 1
    have k := MD_col h0 (fun i => 0 * a i + 1 * b i)
    have r := RR_eq e he (fun i => 0 * a i + 1 * b i)
    rw [PP_eq] at c2
    have c1' := c1
    rw [SS_eq e] at c1'
    rw [c1, c3] at r
    linarith [mul_pos hβ (by linarith : 0 < β + 2 - α)]
  have E := pm_tight e he a b α β hN CV
  have sα := Real.sq_sqrt hα.le
  have sβ := Real.sq_sqrt hβ.le
  have pα := (Real.sqrt_pos.mpr hα).ne'
  have pβ := (Real.sqrt_pos.mpr hβ).ne'
  obtain ⟨S1, Q1⟩ := E (Real.sqrt β) (Real.sqrt α) sβ sα
  obtain ⟨S2, Q2⟩ := E (Real.sqrt β) (-Real.sqrt α) sβ (by rw [neg_sq]; exact sα)
  have Sl : ∀ i j, ¬(a i = a j ∧ b i = b j) → slack true e i j = 0 := by
    intro i j hn
    by_contra hs
    have x1 := not_imp_comm.mp (S1 i j) hs
    have x2 := not_imp_comm.mp (S2 i j) hs
    apply hn
    constructor
    · apply mul_left_cancel₀ pβ; linarith
    · apply mul_left_cancel₀ pα; linarith
  have Qd : ∀ i j k l, bad true e i j ≠ 0 → bad false e k l ≠ 0 → a i + a j = a k + a l ∧ b i + b j = b k + b l := by
    intro i j k l h1 h2
    have x1 := Q1 i j k l h1 h2
    have x2 := Q2 i j k l h1 h2
    constructor
    · apply mul_left_cancel₀ pβ; linarith
    · apply mul_left_cancel₀ pα; linarith
  clear S1 S2 Q1 Q2 E CV
  obtain ⟨u0, hu0⟩ : ∃ u, dd true e u ≠ 0 := by
    by_contra h; push Not at h; exact hA.ne' (Finset.sum_eq_zero fun i _ => h i)
  obtain ⟨v0, hv0⟩ := dd_pos hu0
  obtain ⟨p, hp⟩ : ∃ u, dd false e u ≠ 0 := by
    by_contra h; push Not at h; exact hB.ne' (Finset.sum_eq_zero fun i _ => h i)
  obtain ⟨q, hpq⟩ := dd_pos hp
  obtain ⟨u, v, huv, hup⟩ : ∃ u v, bad true e u v ≠ 0 ∧ e u p = true := by
    have := (bad_alt he hv0 hpq).1
    cases h1 : e u0 p
    · refine ⟨v0, u0, by rwa [bad_symm true e he], ?_⟩
      rw [h1] at this; revert this; cases e v0 p <;> simp
    · exact ⟨u0, v0, hv0, h1⟩
  obtain ⟨al1, al2, al3⟩ := bad_alt he huv hpq
  have hvp : e v p = false := by rw [hup] at al1; revert al1; cases e v p <;> simp
  rw [hup] at al2
  rw [hvp] at al3
  simp only [Bool.not_true, Bool.not_false] at al2 al3
  have hvu : bad true e v u ≠ 0 := by rwa [bad_symm true e he]
  have hqp : bad false e q p ≠ 0 := by rwa [bad_symm false e he]
  have ou := bad_dd huv
  have ov := bad_dd hvu
  have op := bad_dd hpq
  have oq := bad_dd hqp
  have nu : dd true e u ≠ 0 := by linarith
  have nv : dd true e v ≠ 0 := by linarith
  have np : dd false e p ≠ 0 := by linarith
  have nq : dd false e q ≠ 0 := by linarith
  obtain ⟨qa, qb⟩ := Qd u v p q huv hpq
  have disjT : ∀ k, dd true e k ≠ 0 → dd false e k = 0 := fun k hk => (dd_disj true e he k).resolve_left hk
  have disjF : ∀ k, dd false e k ≠ 0 → dd true e k = 0 := fun k hk => (dd_disj true e he k).resolve_right hk
  have badle : ∀ c i j, dd c e i = 0 → bad c e i j = 0 := by
    intro c i j h; have := bad_le_dd c e i j; have := bad_nonneg c e i j; linarith
  by_cases Z : (a u = a p ∧ b u = b p) ∨ (a u = a q ∧ b u = b q)
  · -- everything takes two values
    have cov : ∀ k, (a k = a u ∧ b k = b u) ∨ (a k = a v ∧ b k = b v) := by
      intro k
      by_contra hc
      push Not at hc
      have ku : ¬(a k = a u ∧ b k = b u) := fun h => hc.1 h.1 h.2
      have kv : ¬(a k = a v ∧ b k = b v) := fun h => hc.2 h.1 h.2
      have kp : ¬(a k = a p ∧ b k = b p) := by
        rintro ⟨h1, h2⟩
        rcases Z with ⟨z1, z2⟩ | ⟨z1, z2⟩
        · exact ku ⟨by linarith, by linarith⟩
        · exact kv ⟨by linarith, by linarith⟩
      have kq : ¬(a k = a q ∧ b k = b q) := by
        rintro ⟨h1, h2⟩
        rcases Z with ⟨z1, z2⟩ | ⟨z1, z2⟩
        · exact kv ⟨by linarith, by linarith⟩
        · exact ku ⟨by linarith, by linarith⟩
      have ne : ∀ m, ¬(a k = a m ∧ b k = b m) → k ≠ m := by
        intro m h h'; exact h ⟨by rw [h'], by rw [h']⟩
      have Iu := slack_I hA hB (ne u ku) (Sl k u ku)
      have Iv := slack_I hA hB (ne v kv) (Sl k v kv)
      have Ip := slack_I hA hB (ne p kp) (Sl k p kp)
      have Iq := slack_I hA hB (ne q kq) (Sl k q kq)
      by_cases hk : dd false e k = 0
      · have b1 := badle false k u hk
        have b2 := badle false k v hk
        simp only [hk, b1, b2, disjT u nu, disjT v nv, ne_eq, not_true_eq_false, and_false, or_false] at Iu Iv
        exact bad_tri he huv Iu Iv hpq
      · have hk' := disjF k hk
        have b1 := badle true k p hk'
        have b2 := badle true k q hk'
        simp only [hk', b1, b2, disjF p np, disjF q nq, ne_eq, not_true_eq_false, false_and, or_false, false_or] at Ip Iq
        exact bad_tri (c := false) he hpq Ip Iq huv
    exact two_val hn a b a0 b0 a1 b1 ab u v cov
  · push Not at Z
    have zup : ¬(a u = a p ∧ b u = b p) := fun h => Z.1 h.1 h.2
    have zuq : ¬(a u = a q ∧ b u = b q) := fun h => Z.2 h.1 h.2
    have zvp : ¬(a v = a p ∧ b v = b p) := fun h => zuq ⟨by linarith [h.1], by linarith [h.2]⟩
    have r1 := (slack_II he hA hB nu np (Sl u p zup)).1 hup
    have r2 := (slack_II he hA hB nu nq (Sl u q zuq)).2 al2
    have r3 := (slack_II he hA hB nv np (Sl v p zvp)).2 hvp
    obtain ⟨k, hk⟩ : ∃ k : Fin n, k ∉ ({u, v, p, q} : Finset (Fin n)) := by
      have : ({u, v, p, q} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_le_four (by omega)
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card this
      exact ⟨k, hk⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have w1 := three_le true e u v k (bad_one huv).1 hk.1 hk.2.1
    have w2 := three_le false e p q k (bad_one hpq).1 hk.2.2.1 hk.2.2.2
    have k1 : dd true e k = 0 := le_antisymm (by linarith [r1.1, r2.2]) (dd_nonneg _ _ _)
    have k2 : dd false e k = 0 := le_antisymm (by linarith [r1.2, r3.1]) (dd_nonneg _ _ _)
    have inv : ∀ m, k ≠ m → (a k = a m ∧ b k = b m) := by
      intro m hm
      by_contra hz
      have I := slack_I hA hB hm (Sl k m hz)
      simp [k1, k2, badle true k m k1, badle false k m k2] at I
    have i1 := inv u hk.1
    have i2 := inv p hk.2.2.1
    exact zup ⟨by rw [← i1.1, i2.1], by rw [← i1.2, i2.2]⟩

lemma ac_shift {n : ℕ} (hn : 5 ≤ n) (w : Fin n → Fin n → ℝ) (x : ℝ)
    (H : ∀ g : Fin n → ℝ, ∑ i, g i = 0 → x * ∑ i, (g i)^2 ≤ EE w g) (g : Fin n → ℝ) :
    x * SS g ≤ 2 * n * EE w g := by
  have hn' : (n:ℝ) ≠ 0 := by have : n ≠ 0 := by omega
                             exact_mod_cast this
  have npos : (0:ℝ) ≤ n := Nat.cast_nonneg n
  set m := (∑ i, g i) / n with hm
  have g0 : ∑ i, (g i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
    field_simp; ring
  have h1 := H (fun i => g i - m) g0
  have h2 : EE w (fun i => g i - m) = EE w g := by unfold EE; simp
  have h3 : SS (fun i => g i - m) = SS g := by unfold SS; simp
  have h4 := SS_val (fun i => g i - m) g0
  rw [h3] at h4
  rw [h2] at h1
  rw [h4]
  have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (n:ℝ))
  linarith

lemma PP_two {n : ℕ} (s : Fin n → Fin n → ℝ) (hs : ∀ i j, s i j = s j i) (u v : Fin n) (huv : u ≠ v) (c1 c2 P Q : ℝ)
    (h1 : ∀ k, k ≠ u → k ≠ v → s u k = c1) (h2 : ∀ k, k ≠ u → k ≠ v → s v k = c2) :
    PP s (fun i => (if i = u then P else 0) + (if i = v then Q else 0)) =
      2 * (P * (s u v * (P - Q) + (n - 2) * c1 * P) + Q * (s u v * (Q - P) + (n - 2) * c2 * Q)) := by
  rw [PP_row s hs]
  congr 1
  have ru : ∑ j, s u j * (P - ((if j = u then P else 0) + (if j = v then Q else 0))) = s u v * (P - Q) + (n - 2) * c1 * P := by
    have : ∀ j, s u j * (P - ((if j = u then P else 0) + (if j = v then Q else 0))) =
        (if j = v then s u v * (P - Q) - c1 * P else 0) + (if j = u then - c1 * P else 0) + c1 * P := by
      intro j
      by_cases x : j = u
      · rw [x]; simp [huv]
      · by_cases y : j = v
        · rw [y]; simp [huv.symm]
        · simp [x, y, h1 j x y]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have rv : ∑ j, s v j * (Q - ((if j = u then P else 0) + (if j = v then Q else 0))) = s u v * (Q - P) + (n - 2) * c2 * Q := by
    have : ∀ j, s v j * (Q - ((if j = u then P else 0) + (if j = v then Q else 0))) =
        (if j = u then s u v * (Q - P) - c2 * Q else 0) + (if j = v then - c2 * Q else 0) + c2 * Q := by
      intro j
      by_cases x : j = u
      · rw [x, hs v u]; simp [huv]
      · by_cases y : j = v
        · rw [y]; simp [huv.symm]
        · simp [x, y, h2 j x y]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have : ∀ i, ((if i = u then P else 0) + (if i = v then Q else 0)) *
      ∑ j, s i j * (((if i = u then P else 0) + (if i = v then Q else 0)) - ((if j = u then P else 0) + (if j = v then Q else 0))) =
      (if i = u then P * (s u v * (P - Q) + (n - 2) * c1 * P) else 0) + (if i = v then Q * (s u v * (Q - P) + (n - 2) * c2 * Q) else 0) := by
    intro i
    by_cases x : i = u
    · rw [x]; simp only [if_true, if_neg huv, add_zero]; rw [ru]
    · by_cases y : i = v
      · rw [y]; simp only [if_true, if_neg huv.symm, zero_add]; rw [rv]
      · simp [x, y]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma se_lower {n : ℕ} (hn : 5 ≤ n) (s : Fin n → Fin n → ℝ) (hs : ∀ i j, s i j = s j i) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (U : ∀ g : Fin n → ℝ, n * PP s g ≤ α * SS g) (L : ∀ g : Fin n → ℝ, -(β * SS g) ≤ n * PP s g)
    (u v : Fin n) (huv : u ≠ v) (h1 : -1 < s u v) (h2 : s u v < 1)
    (h : ∀ k, k ≠ u → k ≠ v → s u k = 1 ∧ s v k = -1) : (n:ℝ) * (n - 2) ≤ α * β := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have pp := fun P Q => PP_two s hs u v huv 1 (-1) P Q (fun k x y => (h k x y).1) (fun k x y => (h k x y).2)
  have ss : ∀ P Q : ℝ, SS (fun i => (if i = u then P else 0) + (if i = v then Q else 0)) =
      2 * (P * ((P - Q) + (n - 2) * P) + Q * ((Q - P) + (n - 2) * Q)) := by
    intro P Q
    have := PP_two (fun _ _ => (1:ℝ)) (fun _ _ => rfl) u v huv 1 1 P Q (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    have e : SS (fun i => (if i = u then P else 0) + (if i = v then Q else 0)) = PP (fun _ _ => (1:ℝ)) (fun i => (if i = u then P else 0) + (if i = v then Q else 0)) := by
      unfold SS PP; simp only [one_mul]
    rw [e, this]; ring
  set t := s u v
  set m : ℝ := (n:ℝ) with hm
  have np : 0 < m * (m - 2) := mul_pos (by linarith) (by linarith)
  have k1 : m * (m - 2) ≤ α * (α - 2 * t) := by
    set B := -α + m * t
    set C := α * (m - 1) - m * (t - m + 2)
    have Cp : 0 < C := by
      have a1 : 0 < α * (m - 1) := mul_pos hα (by linarith)
      have a2 : 0 < m * (m - 2 - t) := mul_pos (by linarith) (by linarith)
      simp only [C]; linarith
    have q := U (fun i => (if i = u then C else 0) + (if i = v then -B else 0))
    rw [pp, ss] at q
    have q2 : 0 ≤ C * (m * (m - 2) * (α * (α - 2 * t) - m * (m - 2))) := by
      have : C * (m * (m - 2) * (α * (α - 2 * t) - m * (m - 2))) =
        (α * (2 * (C * ((C - -B) + (m - 2) * C) + -B * ((-B - C) + (m - 2) * -B)))
         - m * (2 * (C * (t * (C - -B) + (m - 2) * 1 * C) + -B * (t * (-B - C) + (m - 2) * -1 * -B)))) / 2 := by
        simp only [B, C]; ring
      rw [this]; linarith
    have q3 := nonneg_of_mul_nonneg_right q2 Cp
    have q4 := nonneg_of_mul_nonneg_right q3 np
    linarith
  have k2 : m * (m - 2) ≤ β * (β + 2 * t) := by
    set B := -β - m * t
    set A := β * (m - 1) + m * (t + m - 2)
    have Ap : 0 < A := by
      have a1 : 0 < β * (m - 1) := mul_pos hβ (by linarith)
      have a2 : 0 < m * (t + m - 2) := mul_pos (by linarith) (by linarith)
      simp only [A]; linarith
    have q := L (fun i => (if i = u then -B else 0) + (if i = v then A else 0))
    rw [pp, ss] at q
    have q2 : 0 ≤ A * (m * (m - 2) * (β * (β + 2 * t) - m * (m - 2))) := by
      have : A * (m * (m - 2) * (β * (β + 2 * t) - m * (m - 2))) =
        (β * (2 * (-B * ((-B - A) + (m - 2) * -B) + A * ((A - -B) + (m - 2) * A)))
         + m * (2 * (-B * (t * (-B - A) + (m - 2) * 1 * -B) + A * (t * (A - -B) + (m - 2) * -1 * A)))) / 2 := by
        simp only [A, B]; ring
      rw [this]; linarith
    have q3 := nonneg_of_mul_nonneg_right q2 Ap
    have q4 := nonneg_of_mul_nonneg_right q3 np
    linarith
  by_contra hc
  push Not at hc
  have l1 : β < α - 2 * t := lt_of_mul_lt_mul_left (lt_of_lt_of_le hc k1) hα.le
  have l2 : α < β + 2 * t := lt_of_mul_lt_mul_left (by linarith : β * α < β * (β + 2 * t)) hβ.le
  linarith

lemma core {n : ℕ} (hn : 5 ≤ n) (s : Fin n → Fin n → ℝ) (hs : ∀ i j, s i j = s j i) (hb : ∀ a b, -1 ≤ s a b ∧ s a b ≤ 1)
    (a b : Fin n → ℝ) (α β : ℝ)
    (a0 : ∑ i, a i = 0) (b0 : ∑ i, b i = 0) (a1 : ∑ i, (a i)^2 = 1) (b1 : ∑ i, (b i)^2 = 1)
    (ra : ∀ i, ∑ j, s i j * (a i - a j) = α * a i) (rb : ∀ i, ∑ j, s i j * (b i - b j) = -β * b i)
    (hα : 0 < α) (hβ : 0 < β) (d1 : α < β + 2) (d2 : β < α + 2) :
    α * β ≤ n * (n - 2) ∧ (α * β = n * (n - 2) →
      ∃ u v, u ≠ v ∧ -1 < s u v ∧ s u v < 1 ∧ ∀ k, k ≠ u → k ≠ v → s u k = 1 ∧ s v k = -1) := by
  have ab : ∑ i, a i * b i = 0 := by
    have e1 := EE_add s hs a b 1
    have e2 := EE_add s hs b a 1
    have e3 : EE s (fun i => a i + 1 * b i) = EE s (fun i => b i + 1 * a i) := by
      congr 1; funext i; ring
    have e4 : ∑ i, b i * ∑ j, s i j * (a i - a j) = α * ∑ i, a i * b i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [ra]; ring
    have e5 : ∑ i, a i * ∑ j, s i j * (b i - b j) = -β * ∑ i, a i * b i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [rb]; ring
    rw [e3, e2, e4, e5] at e1
    have : (α + β) * ∑ i, a i * b i = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have CV := comb_vals s hs a b α β a0 b0 a1 b1 ab ra rb
  have V : ∀ p q : ℝ, p^2 = β → q^2 = α → PP s (fun i => p * a i + q * b i) = 0 ∧
      sl s (fun i => p * a i + q * b i) = 2 * (α + β) * (n * (n - 2) - α * β) := by
    intro p q hp hq
    obtain ⟨_, c1, c2, c3⟩ := CV p q
    have z : PP s (fun i => p * a i + q * b i) = 0 := by rw [c2, hp, hq]; ring
    refine ⟨z, ?_⟩
    unfold sl
    rw [z, c1, c3, hp, hq, abs_zero]; ring
  have sα := Real.sq_sqrt hα.le
  have sβ := Real.sq_sqrt hβ.le
  have pα := (Real.sqrt_pos.mpr hα).ne'
  have pβ := (Real.sqrt_pos.mpr hβ).ne'
  obtain ⟨P1, S1⟩ := V (Real.sqrt β) (Real.sqrt α) sβ sα
  obtain ⟨P2, S2⟩ := V (Real.sqrt β) (-Real.sqrt α) sβ (by rw [neg_sq]; exact sα)
  constructor
  · have := sl_nonneg _ s hs hb (fun i => Real.sqrt β * a i + Real.sqrt α * b i) le_rfl
    rw [S1] at this
    have := nonneg_of_mul_nonneg_right this (by linarith : 0 < 2 * (α + β))
    linarith
  · intro hN
    rw [hN, sub_self, mul_zero] at S1 S2
    by_cases hv : ∃ i j, ¬(a i = a j ∧ b i = b j) ∧ -1 < s i j ∧ s i j < 1
    · obtain ⟨i, j, hij, h1, h2⟩ := hv
      by_cases c1 : Real.sqrt β * a i + Real.sqrt α * b i = Real.sqrt β * a j + Real.sqrt α * b j
      · by_cases c2 : Real.sqrt β * a i + -Real.sqrt α * b i = Real.sqrt β * a j + -Real.sqrt α * b j
        · exfalso; apply hij
          constructor
          · apply mul_left_cancel₀ pβ; linarith
          · apply mul_left_cancel₀ pα; linarith
        · exact struct_frac hn s hs hb _ i j c2 h1 h2 P2 S2
      · exact struct_frac hn s hs hb _ i j c1 h1 h2 P1 S1
    · exfalso
      push Not at hv
      have vis : ∀ i j, ¬(a i = a j ∧ b i = b j) → s i j = sg (fun a b => decide (s a b = 1)) i j := by
        intro i j hij
        unfold sg
        by_cases h1 : s i j = 1
        · simp [h1]
        · have h2 : -1 = s i j := by
            by_contra h3
            have h4 : -1 < s i j := lt_of_le_of_ne (hb i j).1 h3
            have h5 : s i j < 1 := lt_of_le_of_ne (hb i j).2 h1
            have h6 : ¬(s i j < 1) := by
              have := hv i j
              intro h7
              by_cases ha : a i = a j
              · by_cases hb' : b i = b j
                · exact hij ⟨ha, hb'⟩
                · first
                  | exact absurd h7 (not_lt.mpr (hv i j (fun _ => hb') h4))
                  | exact absurd h7 (not_lt.mpr (hv i j hij h4))
              · first
                | exact absurd h7 (not_lt.mpr (hv i j (fun h => absurd h ha) h4))
                | exact absurd h7 (not_lt.mpr (hv i j hij h4))
            exact h6 h5
          simp [h1, h2.symm]
          try norm_num
      have ga := (sl_congr s _ a (fun i j h => vis i j (fun h' => h h'.1))).2.1
      have gb := (sl_congr s _ b (fun i j h => vis i j (fun h' => h h'.2))).2.1
      exact no_pm hn (fun a b => decide (s a b = 1)) (fun i j => by simp only [hs i j]) a b α β a0 b0 a1 b1 ab
        (fun i => by rw [← ga i]; exact ra i) (fun i => by rw [← gb i]; exact rb i) hα hβ hN d1 d2

end Prove2MeWeightedComplement.Proof_weighted_sharp_bound

open Prove2MeWeightedComplement.Proof_weighted_sharp_bound

theorem Prove2MeWeightedComplement.weighted_sharp_bound (n : ℕ) (hn : 5 ≤ n) (w : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) :
    let x := algebraicConnectivity w
    let y := algebraicConnectivity (complement w)
    let bound := x+y-2*x*y/(n : ℝ)
    1 ≤ bound ∧ (x < 1 → y < 1 → (bound = 1 ↔ SpectrallyExtreme w)) := by
  intro x y bound
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (n:ℝ) ≠ 0 := by linarith
  have cs : ∀ i j, complement w i j = complement w j i := by
    intro i j; unfold complement; rw [hsymm i j]; simp only [eq_comm]
  have cw : ∀ i j, 0 ≤ complement w i j := by
    intro i j; unfold complement; split_ifs
    · exact le_rfl
    · linarith [(hw i j).2]
  obtain ⟨a, a0, a1, aH, ar⟩ := ac_eig hn w hsymm (fun i j => (hw i j).1)
  obtain ⟨b, b0, b1, bH, br⟩ := ac_eig hn (complement w) cs cw
  change ∀ g : Fin n → ℝ, ∑ i, g i = 0 → x * ∑ i, (g i)^2 ≤ EE w g at aH
  change ∀ g : Fin n → ℝ, ∑ i, g i = 0 → y * ∑ i, (g i)^2 ≤ EE (complement w) g at bH
  change ∀ i, ∑ j, w i j * (a i - a j) = x * a i at ar
  change ∀ i, ∑ j, complement w i j * (b i - b j) = y * b i at br
  have rowval : ∀ (w : Fin n → Fin n → ℝ) (hs : ∀ i j, w i j = w j i) (g : Fin n → ℝ) (z : ℝ), ∑ i, (g i)^2 = 1 →
      (∀ i, ∑ j, w i j * (g i - g j) = z * g i) → EE w g = z := by
    intro w hs g z g1 gr
    have := PP_row w hs g
    simp only [gr] at this
    have e : ∑ i, g i * (z * g i) = z := by
      have e0 : ∑ i, g i * (z * g i) = z * ∑ i, (g i)^2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [e0, g1, mul_one]
    rw [e] at this
    have e2 : PP w g = 2 * EE w g := by unfold PP EE; ring
    linarith
  have Ea := rowval w hsymm a x a1 ar
  have Eb := rowval _ cs b y b1 br
  have x0 : 0 ≤ x := by rw [← Ea]; exact EE_nonneg w (fun i j => (hw i j).1) a
  have y0 : 0 ≤ y := by rw [← Eb]; exact EE_nonneg _ cw b
  have split : ∀ g : Fin n → ℝ, 2 * EE w g + 2 * EE (complement w) g = SS g := by
    intro g
    have : ∀ i j, (g i - g j)^2 = w i j * (g i - g j)^2 + complement w i j * (g i - g j)^2 := by
      intro i j; unfold complement; split_ifs with h
      · rw [h]; simp
      · ring
    have e : SS g = ∑ i, ∑ j, w i j * (g i - g j)^2 + ∑ i, ∑ j, complement w i j * (g i - g j)^2 := by
      unfold SS
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => this i j
    rw [e]; unfold EE; ring
  have xy : x + y ≤ n := by
    have h1 := bH a a0
    have h2 := split a
    rw [SS_val a a0, a1, Ea] at h2
    rw [a1] at h1
    linarith
  have bn : bound * n = n * (x + y) - 2 * x * y := by
    simp only [bound]; field_simp
  have key : bound - 1 = (n * (n - 2) - (n - 2 * x) * (n - 2 * y)) / (2 * n) := by
    simp only [bound]; field_simp; ring
  by_cases hlt : x < 1 ∧ y < 1
  · obtain ⟨hx, hy⟩ := hlt
    let s : Fin n → Fin n → ℝ := fun i j => 1 - 2 * w i j
    have ss : ∀ i j, s i j = s j i := by intro i j; simp only [s, hsymm i j]
    have sb : ∀ i j, -1 ≤ s i j ∧ s i j ≤ 1 := by
      intro i j; have := hw i j; constructor <;> simp only [s] <;> linarith
    have sumd : ∀ (g : Fin n → ℝ), ∑ i, g i = 0 → ∀ i, ∑ j, (g i - g j) = n * g i := by
      intro g g0 i
      rw [Finset.sum_sub_distrib, g0]; simp
    have ra : ∀ i, ∑ j, s i j * (a i - a j) = (n - 2 * x) * a i := by
      intro i
      have : ∑ j, s i j * (a i - a j) = ∑ j, (a i - a j) - 2 * ∑ j, w i j * (a i - a j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [s]; ring
      rw [this, sumd a a0, ar]; ring
    have rb : ∀ i, ∑ j, s i j * (b i - b j) = -(n - 2 * y) * b i := by
      intro i
      have : ∑ j, s i j * (b i - b j) = 2 * ∑ j, complement w i j * (b i - b j) - ∑ j, (b i - b j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [s]; unfold complement; split_ifs with h
        · rw [h]; simp
        · ring
      rw [this, sumd b b0, br]; ring
    obtain ⟨C1, C2⟩ := core hn s ss sb a b (n - 2 * x) (n - 2 * y) a0 b0 a1 b1 ra rb
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, fun _ _ => ⟨fun hbd => ?_, fun hse => ?_⟩⟩
    · have : 0 ≤ bound - 1 := by
        rw [key]; exact div_nonneg (by linarith) (by linarith)
      linarith
    · have h0 : (n * (n - 2) - (n - 2 * x) * (n - 2 * y)) / (2 * (n:ℝ)) = 0 := by rw [← key, hbd]; ring
      have h1 := (div_eq_zero_iff.mp h0).resolve_right (by linarith)
      obtain ⟨u, v, huv, h2, h3, h4⟩ := C2 (by linarith)
      simp only [s] at h2 h3 h4
      refine ⟨u, v, huv, by linarith, by linarith, fun k k1 k2 => ?_⟩
      have := h4 k k1 k2
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · obtain ⟨u, v, huv, h1, h2, h3⟩ := hse
      have Ps : ∀ g : Fin n → ℝ, PP s g = SS g - 4 * EE w g := by
        intro g
        have : PP s g = SS g - 2 * ∑ i, ∑ j, w i j * (g i - g j)^2 := by
          unfold PP SS
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [s]; ring
        rw [this]; unfold EE; ring
      have low := se_lower hn s ss (n - 2 * x) (n - 2 * y) (by linarith) (by linarith)
        (fun g => by
          have := ac_shift hn w x aH g
          rw [Ps]; linarith)
        (fun g => by
          have := ac_shift hn _ y bH g
          have sp := split g
          have : (n:ℝ) * (2 * EE w g + 2 * EE (complement w) g) = n * SS g := by rw [sp]
          rw [Ps]; linarith)
        u v huv (by simp only [s]; linarith) (by simp only [s]; linarith)
        (fun k k1 k2 => by
          have := h3 k k1 k2
          simp only [s]; rw [this.1, this.2]; norm_num)
      have e : (n - 2 * x) * (n - 2 * y) = (n:ℝ) * (n - 2) := le_antisymm C1 low
      have : bound - 1 = 0 := by rw [key, e]; simp
      linarith
  · refine ⟨?_, fun h1 h2 => absurd ⟨h1, h2⟩ hlt⟩
    have goal : (n:ℝ) ≤ n * (x + y) - 2 * x * y := by
      have aux : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ n → 1 ≤ x → (n:ℝ) ≤ n * (x + y) - 2 * x * y := by
        intro x y x0 y0 xy h1
        by_cases h2 : 2 * x ≤ n
        · nlinarith [mul_nonneg y0 (by linarith : 0 ≤ (n:ℝ) - 2 * x)]
        · push Not at h2
          have h3 : 0 ≤ (n:ℝ) - 2 * y := by linarith
          nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * x - (n:ℝ)) h3]
      by_cases h1 : 1 ≤ x
      · exact aux x y x0 y0 xy h1
      · have h2 : 1 ≤ y := by
          by_contra h3; exact hlt ⟨not_le.mp h1, not_le.mp h3⟩
        have := aux y x y0 x0 (by linarith) h2
        linarith
    have np : (0:ℝ) < n := by linarith
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc np
    rw [bn] at this; linarith
