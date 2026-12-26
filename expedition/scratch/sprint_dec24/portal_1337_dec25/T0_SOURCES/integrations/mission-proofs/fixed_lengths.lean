-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeRandomSumsetAP.Proof_fixed_lengths.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeRandomSumsetAP

open Filter

open Prove2MeRandomSumsetAP

namespace Prove2MeRandomSumsetAP.Proof_fixed_lengths

open Classical in
noncomputable def pr {α : Type*} [Fintype α] (q : ℝ) (D : Finset α → Prop) : ℝ :=
  ∑ A : Finset α, if D A then q ^ A.card * (1-q) ^ (Fintype.card α - A.card) else 0

open Classical in
theorem pr_decomp {α : Type*} [Fintype α] (q : ℝ) (D : Finset α → Prop) (s : Finset α) :
    pr q D = ∑ B ∈ (sᶜ).powerset, (q ^ B.card * (1-q) ^ ((sᶜ).card - B.card)) *
      ∑ C ∈ s.powerset, (q ^ C.card * (1-q) ^ (s.card - C.card)) * (if D (C ∪ B) then 1 else 0) := by
  unfold pr
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun A => (A \ s, A ∩ s)) (fun p => p.2 ∪ p.1) ?_ ?_ ?_ ?_ ?_
  · intro A _
    simp only [Finset.mem_product, Finset.mem_powerset]
    refine ⟨?_, Finset.inter_subset_right⟩
    intro x hx
    simp at hx ⊢
    exact hx.2
  · intro p _
    simp
  · intro A _
    simp only
    ext x
    simp
    tauto
  · rintro ⟨B, C⟩ h
    simp only [Finset.mem_product, Finset.mem_powerset] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : ∀ x ∈ B, x ∉ s := fun x hx => by simpa using h1 hx
    have h2' : ∀ x ∈ C, x ∈ s := fun x hx => h2 hx
    simp only [Prod.mk.injEq]
    constructor <;> ext x <;> simp <;> have := h1' x <;> have := h2' x <;> tauto
  · intro A _
    have hu : A ∩ s ∪ A \ s = A := by ext x; simp; tauto
    simp only [hu]
    have hc : (A \ s).card + (A ∩ s).card = A.card := Finset.card_sdiff_add_card_inter A s
    have h1 : (A ∩ s).card ≤ s.card := Finset.card_le_card Finset.inter_subset_right
    have h2 : (A \ s).card ≤ (sᶜ).card := Finset.card_le_card (by intro x hx; simp at hx ⊢; exact hx.2)
    have h3 : s.card + (sᶜ).card = Fintype.card α := Finset.card_add_card_compl s
    have h4 : Fintype.card α - A.card = ((sᶜ).card - (A \ s).card) + (s.card - (A ∩ s).card) := by omega
    rw [h4, ← hc, pow_add, pow_add]
    split_ifs <;> ring

open Classical in
theorem pr_and_eq {α : Type*} [Fintype α] (q : ℝ) (D : Finset α → Prop) (s : Finset α) :
    pr q (fun A => s ⊆ A ∧ D A) = q ^ s.card * ∑ B ∈ (sᶜ).powerset,
      (q ^ B.card * (1-q) ^ ((sᶜ).card - B.card)) * (if D (s ∪ B) then 1 else 0) := by
  rw [pr_decomp q _ s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.mem_powerset] at hB
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_powerset_self s)]
  · simp
    split_ifs <;> ring
  · intro C hC hne
    rw [Finset.mem_powerset] at hC
    have : ¬ (s ⊆ C ∪ B) := by
      intro h
      apply hne
      apply Finset.Subset.antisymm hC
      intro x hx
      have h1 := h hx
      rw [Finset.mem_union] at h1
      rcases h1 with h1 | h1
      · exact h1
      · have := hB h1
        simp at this
        exact absurd hx this
    simp [this]

theorem wt_sum {α : Type*} (q : ℝ) (s : Finset α) :
    ∑ C ∈ s.powerset, (q ^ C.card * (1-q) ^ (s.card - C.card)) = 1 := by
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp

theorem pr_nonneg {α : Type*} [Fintype α] {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (D : Finset α → Prop) :
    0 ≤ pr q D := by
  unfold pr
  refine Finset.sum_nonneg fun A _ => ?_
  have : 0 ≤ 1 - q := by linarith
  split_ifs <;> positivity

theorem pr_mono {α : Type*} [Fintype α] {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {D E : Finset α → Prop}
    (h : ∀ A, D A → E A) : pr q D ≤ pr q E := by
  unfold pr
  refine Finset.sum_le_sum fun A _ => ?_
  have : 0 ≤ 1 - q := by linarith
  have := h A
  split_ifs <;> first | positivity | tauto | exact le_refl _

theorem pr_true {α : Type*} [Fintype α] (q : ℝ) : pr q (fun _ : Finset α => True) = 1 := by
  unfold pr
  simp only [if_true]
  have := wt_sum q (Finset.univ : Finset α)
  simpa using this

theorem pr_le_one {α : Type*} [Fintype α] {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (D : Finset α → Prop) :
    pr q D ≤ 1 := by
  rw [← pr_true (α := α) q]
  exact pr_mono h0 h1 (fun _ _ => trivial)

theorem pr_sub {α : Type*} [Fintype α] (q : ℝ) (s : Finset α) :
    pr q (fun A => s ⊆ A) = q ^ s.card := by
  have := pr_and_eq q (fun _ => True) s
  simp only [and_true, if_true, mul_one] at this
  rw [this, wt_sum, mul_one]

theorem pr_harris {α : Type*} [Fintype α] {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (D : Finset α → Prop)
    (hD : ∀ A B, A ⊆ B → D B → D A) (s : Finset α) :
    pr q (fun A => s ⊆ A ∧ D A) ≤ q ^ s.card * pr q D := by
  classical
  have h2 : 0 ≤ 1 - q := by linarith
  rw [pr_and_eq, pr_decomp q D s]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun B _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (if D (s ∪ B) then (1:ℝ) else 0)
      = ∑ C ∈ s.powerset, (q ^ C.card * (1-q) ^ (s.card - C.card)) * (if D (s ∪ B) then 1 else 0) := by
        rw [← Finset.sum_mul, wt_sum, one_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun C hC => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mem_powerset] at hC
        have := hD (C ∪ B) (s ∪ B) (Finset.union_subset_union_left hC)
        split_ifs <;> first | tauto | norm_num

open Classical in
theorem pr_indep {α : Type*} [Fintype α] (q : ℝ) (D : Finset α → Prop)
    (s : Finset α) (hD : ∀ A B, A \ s = B \ s → (D A ↔ D B)) :
    pr q (fun A => s ⊆ A ∧ D A) = q ^ s.card * pr q D := by
  rw [pr_and_eq, pr_decomp q D s]
  congr 1
  refine Finset.sum_congr rfl fun B _ => ?_
  congr 1
  calc (if D (s ∪ B) then (1:ℝ) else 0)
      = ∑ C ∈ s.powerset, (q ^ C.card * (1-q) ^ (s.card - C.card)) * (if D (s ∪ B) then 1 else 0) := by
        rw [← Finset.sum_mul, wt_sum, one_mul]
    _ = _ := by
        refine Finset.sum_congr rfl fun C hC => ?_
        rw [Finset.mem_powerset] at hC
        have h3 := hD (C ∪ B) (s ∪ B) (by
          ext x
          have := @hC x
          simp
          tauto)
        simp only [h3]

theorem pr_compl {α : Type*} [Fintype α] (q : ℝ) (D E : Finset α → Prop) :
    pr q D = pr q (fun A => E A ∧ D A) + pr q (fun A => D A ∧ ¬ E A) := by
  unfold pr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h1 : D A <;> by_cases h2 : E A <;> simp [h1, h2]

theorem pr_union {α ι : Type*} [Fintype α] {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (D : Finset α → Prop)
    (I : Finset ι) (T : ι → Finset α) :
    pr q D ≤ pr q (fun A => D A ∧ ∀ i ∈ I, ¬ T i ⊆ A) + ∑ i ∈ I, q ^ (T i).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    rw [Finset.sum_insert hj]
    have h2 := pr_compl q (fun A => D A ∧ ∀ i ∈ I, ¬ T i ⊆ A) (fun A => T j ⊆ A)
    have h3 : pr q (fun A => T j ⊆ A ∧ (D A ∧ ∀ i ∈ I, ¬ T i ⊆ A)) ≤ q ^ (T j).card := by
      rw [← pr_sub]
      exact pr_mono h0 h1 (fun A h => h.1)
    have h4 : pr q (fun A => (D A ∧ ∀ i ∈ I, ¬ T i ⊆ A) ∧ ¬ T j ⊆ A) ≤
        pr q (fun A => D A ∧ ∀ i ∈ insert j I, ¬ T i ⊆ A) := by
      refine pr_mono h0 h1 (fun A h => ⟨h.1.1, ?_⟩)
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h.2
      · exact h.1.2 i hi
    linarith

open Classical in
theorem janson {α ι : Type*} [Fintype α] {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (I : Finset ι) (S : ι → Finset α) :
    |pr q (fun A => ∀ i ∈ I, ¬ S i ⊆ A) - Real.exp (-∑ i ∈ I, q ^ (S i).card)| ≤
      ∑ i ∈ I, (q ^ (S i).card)^2 +
      ∑ i ∈ I, ∑ j ∈ I with (j ≠ i ∧ ¬ Disjoint (S i) (S j)), q ^ (S i ∪ S j).card := by
  induction I using Finset.induction_on with
  | empty => simp [pr_true]
  | insert s I hs ih =>
    set f := pr q (fun A => ∀ i ∈ I, ¬ S i ⊆ A) with hf
    set p := q ^ (S s).card with hp
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := pow_le_one₀ h0 h1
    set e := Real.exp (-∑ i ∈ I, q ^ (S i).card) with he
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    have he1 : e ≤ 1 := by
      rw [he, Real.exp_le_one_iff, neg_nonpos]
      exact Finset.sum_nonneg fun i _ => by positivity
    set Dl := ∑ j ∈ I with (¬ Disjoint (S s) (S j)), q ^ (S s ∪ S j).card with hDl
    have hdl0 : 0 ≤ Dl := Finset.sum_nonneg fun i _ => by positivity
    have e1 : pr q (fun A => ∀ i ∈ insert s I, ¬ S i ⊆ A) =
        f - pr q (fun A => S s ⊆ A ∧ ∀ i ∈ I, ¬ S i ⊆ A) := by
      rw [hf, pr_compl q (fun A => ∀ i ∈ I, ¬ S i ⊆ A) (fun A => S s ⊆ A)]
      rw [add_sub_cancel_left]
      congr 1
      ext A
      simp [Finset.forall_mem_insert, and_comm]
    have e2 : pr q (fun A => S s ⊆ A ∧ ∀ i ∈ I, ¬ S i ⊆ A) ≤ p * f :=
      pr_harris h0 h1 _ (fun A B hAB h i hi hc => h i hi (hc.trans hAB)) _
    have e3 : p * f - Dl ≤ pr q (fun A => S s ⊆ A ∧ ∀ i ∈ I, ¬ S i ⊆ A) := by
      have a1 := pr_union h0 h1 (fun A => S s ⊆ A ∧ ∀ i ∈ I, Disjoint (S s) (S i) → ¬ S i ⊆ A)
        (I.filter (fun j => ¬ Disjoint (S s) (S j))) (fun j => S j)
      have a2 : pr q (fun A => S s ⊆ A ∧ ∀ i ∈ I, Disjoint (S s) (S i) → ¬ S i ⊆ A) =
          p * pr q (fun A => ∀ i ∈ I, Disjoint (S s) (S i) → ¬ S i ⊆ A) := by
        apply pr_indep
        intro A B hAB
        refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hd => not_congr ?_
        have key : ∀ A : Finset α, S i ⊆ A ↔ S i ⊆ A \ S s := by
          intro A
          constructor
          · intro h x hx
            rw [Finset.mem_sdiff]
            exact ⟨h hx, fun hc => Finset.disjoint_left.1 hd hc hx⟩
          · intro h
            exact h.trans Finset.sdiff_subset
        rw [key A, key B, hAB]
      have a3 : f ≤ pr q (fun A => ∀ i ∈ I, Disjoint (S s) (S i) → ¬ S i ⊆ A) :=
        pr_mono h0 h1 (fun A h i hi _ => h i hi)
      have a4 := pr_union h0 h1 (fun A => S s ⊆ A ∧ ∀ i ∈ I, Disjoint (S s) (S i) → ¬ S i ⊆ A)
        (I.filter (fun j => ¬ Disjoint (S s) (S j))) (fun j => S s ∪ S j)
      have a5 : pr q (fun A => (S s ⊆ A ∧ ∀ i ∈ I, Disjoint (S s) (S i) → ¬ S i ⊆ A) ∧
          ∀ i ∈ I.filter (fun j => ¬ Disjoint (S s) (S j)), ¬ (S s ∪ S i) ⊆ A) ≤
          pr q (fun A => S s ⊆ A ∧ ∀ i ∈ I, ¬ S i ⊆ A) := by
        refine pr_mono h0 h1 (fun A h => ⟨h.1.1, fun i hi hc => ?_⟩)
        by_cases hd : Disjoint (S s) (S i)
        · exact h.1.2 i hi hd hc
        · exact h.2 i (Finset.mem_filter.2 ⟨hi, hd⟩) (Finset.union_subset h.1.1 hc)
      have a6 := mul_le_mul_of_nonneg_left a3 hp0
      rw [a2] at a4
      linarith
    have e4 : Real.exp (-∑ i ∈ insert s I, q ^ (S i).card) = e * Real.exp (-p) := by
      rw [Finset.sum_insert hs, neg_add, Real.exp_add, mul_comm]
    have e5 : |Real.exp (-p) - 1 - (-p)| ≤ p^2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := -p) (by rw [abs_neg, abs_of_nonneg hp0]; exact hp1)
      simpa using this
    have e6 : ∑ i ∈ I, ∑ j ∈ I with (j ≠ i ∧ ¬ Disjoint (S i) (S j)), q ^ (S i ∪ S j).card ≤
        ∑ i ∈ I, ∑ j ∈ insert s I with (j ≠ i ∧ ¬ Disjoint (S i) (S j)), q ^ (S i ∪ S j).card := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      exact Finset.filter_subset_filter _ (Finset.subset_insert _ _)
    have e7 : Dl ≤ ∑ j ∈ insert s I with (j ≠ s ∧ ¬ Disjoint (S s) (S j)), q ^ (S s ∪ S j).card := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_insert_of_mem hj.1, fun h => hs (h ▸ hj.1), hj.2⟩
    rw [e1, e4, Finset.sum_insert hs, Finset.sum_insert hs]
    have hfe := ih
    rw [abs_le] at hfe e5 ⊢
    set G := pr q (fun A => S s ⊆ A ∧ ∀ i ∈ I, ¬ S i ⊆ A)
    set X := ∑ i ∈ I, (q ^ (S i).card)^2 +
      ∑ i ∈ I, ∑ j ∈ I with (j ≠ i ∧ ¬ Disjoint (S i) (S j)), q ^ (S i ∪ S j).card
    have hX : 0 ≤ X := by linarith [hfe.1, hfe.2]
    set E := Real.exp (-p)
    have b1 : (1-p)*(f-e) ≤ X := by nlinarith [hfe.1, hfe.2]
    have b2 : -X ≤ (1-p)*(f-e) := by nlinarith [hfe.1, hfe.2]
    have b3 : e * (E - 1 + p) ≤ p^2 := by nlinarith [sq_nonneg p]
    have b4 : -p^2 ≤ e * (E - 1 + p) := by nlinarith [sq_nonneg p]
    constructor <;> nlinarith

theorem pr_anti {α : Type*} [Fintype α] {q p : ℝ} (h0 : 0 ≤ q) (hqp : q ≤ p) (h1 : p ≤ 1)
    (D : Finset α → Prop) (hD : ∀ A B, A ⊆ B → D B → D A) : pr p D ≤ pr q D := by
  classical
  rcases h0.eq_or_lt with h | h
  · subst h
    by_cases hE : D ∅
    · have : pr (0:ℝ) D = 1 := by
        unfold pr
        rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
        · simp [hE]
        · intro A _ hA
          have : A.card ≠ 0 := by simpa using hA
          simp [this]
      rw [this]
      exact pr_le_one hqp h1 D
    · have : pr p D ≤ pr (0:ℝ) D := by
        have h2 : pr p D = 0 := by
          unfold pr
          refine Finset.sum_eq_zero fun A _ => ?_
          rw [if_neg]
          exact fun hA => hE (hD ∅ A (by simp) hA)
        rw [h2]
        exact pr_nonneg le_rfl zero_le_one D
      exact this
  have hp : 0 < p := lt_of_lt_of_le h hqp
  set r := q / p with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hp).2 hqp
  have hq : q = p * r := by rw [hr]; field_simp
  have hp2 : 0 ≤ 1 - p := by linarith
  have hr2 : 0 ≤ 1 - r := by linarith
  have key : pr q D = ∑ A : Finset α, (p ^ A.card * (1-p) ^ (Fintype.card α - A.card)) *
      ∑ B ∈ A.powerset, r ^ B.card * (1-r) ^ (A.card - B.card) * (if D B then 1 else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun B => Finset.univ.filter (fun A => B ⊆ A))
      (by intro A B; simp)]
    unfold pr
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hB : D B
    · simp only [hB, if_true, mul_one]
      have h5 : ∑ A : Finset α with B ⊆ A, p ^ A.card * (1-p) ^ (Fintype.card α - A.card) *
          (r ^ B.card * (1-r) ^ (A.card - B.card)) =
          ∑ C ∈ (Bᶜ).powerset, q ^ B.card * ((p * (1-r)) ^ C.card * (1-p) ^ ((Bᶜ).card - C.card)) := by
        refine Finset.sum_nbij' (fun A => A \ B) (fun C => B ∪ C) ?_ ?_ ?_ ?_ ?_
        · intro A _
          simp only [Finset.mem_powerset]
          intro x hx
          simp at hx ⊢
          exact hx.2
        · intro C _
          simp
        · intro A hA
          simp at hA
          exact Finset.union_sdiff_of_subset hA
        · intro C hC
          rw [Finset.mem_powerset] at hC
          have hC' : ∀ x ∈ C, x ∉ B := fun x hx => by simpa using hC hx
          ext x
          have := hC' x
          simp
          tauto
        · intro A hA
          simp at hA
          have g1 : (A \ B).card + B.card = A.card := Finset.card_sdiff_add_card_eq_card hA
          have g3 : B.card + (Bᶜ).card = Fintype.card α := Finset.card_add_card_compl B
          have g4 : Fintype.card α - A.card = (Bᶜ).card - (A \ B).card := by omega
          have g5 : A.card - B.card = (A \ B).card := by omega
          rw [g4, g5, ← g1, hq, pow_add, mul_pow, mul_pow]
          ring
      rw [h5, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
      have g3 : B.card + (Bᶜ).card = Fintype.card α := Finset.card_add_card_compl B
      have g4 : Fintype.card α - B.card = (Bᶜ).card := by omega
      rw [g4]
      congr 2
      rw [hq]; ring
    · simp [hB]
  rw [key]
  unfold pr
  refine Finset.sum_le_sum fun A _ => ?_
  by_cases hA : D A
  · have : ∑ B ∈ A.powerset, r ^ B.card * (1-r) ^ (A.card - B.card) * (if D B then (1:ℝ) else 0) = 1 := by
      refine Eq.trans ?_ (wt_sum r A)
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [if_pos (hD B A (Finset.mem_powerset.1 hB) hA), mul_one]
    rw [this, if_pos hA, mul_one]
  · rw [if_neg hA]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun B _ => ?_)
    split_ifs <;> positivity

theorem graph_bound {α R : Type*} [DecidableEq α] [Field R] (h2 : (2:R) ≠ 0) {k : ℕ}
    (x y : Fin k → α) (hinj : Function.Injective (fun i => s(x i, y i))) (V : Finset α)
    (hV : V = Finset.univ.image x ∪ Finset.univ.image y) :
    ∃ B ⊆ V, (∀ z : α → R, (∀ i, z (x i) + z (y i) = 0) → (∀ u ∈ B, z u = 0) → ∀ u ∈ V, z u = 0) ∧
      ∃ h, V.card = 2 * B.card + h ∧ k ≤ B.card + h.choose 2 + h := by
  classical
  let P : Finset α → Prop := fun B =>
    ∀ z : α → R, (∀ i, z (x i) + z (y i) = 0) → (∀ u ∈ B, z u = 0) → ∀ u ∈ V, z u = 0
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image (V.powerset.filter P) Finset.card
    ⟨V, by simp only [Finset.mem_filter, Finset.mem_powerset]; exact ⟨subset_rfl, fun z _ h => h⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hB
  obtain ⟨hBV, hBP⟩ := hB
  have hZ : ∀ u, ∃ z : α → R, u ∈ B → (∀ i, z (x i) + z (y i) = 0) ∧ z u ≠ 0 ∧ ∀ w ∈ B, w ≠ u → z w = 0 := by
    intro u
    by_cases hu : u ∈ B
    · have h1 : ¬ P (B.erase u) := by
        intro h
        have := hmin (B.erase u) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
          ((Finset.erase_subset _ _).trans hBV), h⟩)
        have := Finset.card_erase_lt_of_mem hu
        omega
      simp only [P] at h1
      push Not at h1
      obtain ⟨z, hz1, hz2, v, hv, hzv⟩ := h1
      refine ⟨z, fun _ => ⟨hz1, ?_, fun w hw hne => hz2 w (Finset.mem_erase.2 ⟨hne, hw⟩)⟩⟩
      intro h0
      apply hzv
      refine hBP z hz1 (fun w hw => ?_) v hv
      by_cases hwu : w = u
      · rw [hwu, h0]
      · exact hz2 w (Finset.mem_erase.2 ⟨hwu, hw⟩)
    · exact ⟨fun _ => 0, fun h => absurd h hu⟩
  choose Z hZ using hZ
  have hxV : ∀ i, x i ∈ V := fun i => by rw [hV]; simp
  have hyV : ∀ i, y i ∈ V := fun i => by rw [hV]; simp
  have hnb : ∀ u, ∃ u', u ∈ V → ∃ i, s(x i, y i) = s(u, u') := by
    intro u
    by_cases hu : u ∈ V
    · rw [hV] at hu
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨y i, fun _ => ⟨i, by rw [hi]⟩⟩
      · exact ⟨x i, fun _ => ⟨i, by rw [hi, Sym2.eq_swap]⟩⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose nb hnb using hnb
  have hadj : ∀ z : α → R, (∀ i, z (x i) + z (y i) = 0) → ∀ p q i, s(x i, y i) = s(p, q) → z p + z q = 0 := by
    intro z hz p q i hi
    have := hz i
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact this
    · rw [← h1, ← h2, add_comm]; exact this
  have dbl : ∀ t : R, t + t = 0 → t = 0 := by
    intro t ht
    have : 2 * t = 0 := by rw [two_mul]; exact ht
    exact (mul_eq_zero.1 this).resolve_left h2
  have f1 : ∀ u ∈ B, ∀ w ∈ B, Z u w + Z u (nb w) = 0 := by
    intro u hu w hw
    obtain ⟨i, hi⟩ := hnb w (hBV hw)
    exact hadj _ (hZ u hu).1 _ _ i hi
  have f2 : ∀ u ∈ B, Z u (nb u) ≠ 0 := by
    intro u hu h
    have := f1 u hu u hu
    rw [h, add_zero] at this
    exact (hZ u hu).2.1 this
  have f3 : ∀ u ∈ B, ∀ w ∈ B, w ≠ u → Z u (nb w) = 0 := by
    intro u hu w hw hne
    have := f1 u hu w hw
    rw [(hZ u hu).2.2 w hw hne, zero_add] at this
    exact this
  have hdisj : Disjoint B (B.image nb) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨u, hu, huc⟩ := Finset.mem_image.1 hc'
    have g1 := f2 u hu
    rw [huc] at g1
    have g2 : c = u := by
      by_contra hne
      exact g1 ((hZ u hu).2.2 c hc hne)
    have g3 := f1 u hu u hu
    rw [huc, g2] at g3
    exact (hZ u hu).2.1 (dbl _ g3)
  have hnbinj : Set.InjOn nb B := by
    intro u hu w hw h
    by_contra hne
    have := f3 u hu w hw (Ne.symm hne)
    rw [← h] at this
    exact f2 u hu this
  have hcB' : (B.image nb).card = B.card := Finset.card_image_of_injOn hnbinj
  have hnbV : ∀ u ∈ B, nb u ∈ V := by
    intro u hu
    obtain ⟨i, hi⟩ := hnb u (hBV hu)
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2]; exact hyV i
    · rw [← h1]; exact hxV i
  set C := B ∪ B.image nb with hC
  have hCV : C ⊆ V := by
    refine Finset.union_subset hBV ?_
    intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
    exact hnbV u hu
  have hCc : C.card = 2 * B.card := by
    rw [hC, Finset.card_union_of_disjoint hdisj, hcB']; ring
  have core : ∀ c ∈ C, ∃ u ∈ B, Z u c ≠ 0 := by
    intro c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · exact ⟨c, hc, (hZ c hc).2.1⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
      exact ⟨u, hu, f2 u hu⟩
  have core2 : ∀ u ∈ B, ∀ c ∈ C, Z u c ≠ 0 → c = u ∨ c = nb u := by
    intro u hu c hc h
    rcases Finset.mem_union.1 hc with hc | hc
    · left; by_contra hne; exact h ((hZ u hu).2.2 c hc hne)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hc
      right; by_contra hne
      exact h (f3 u hu w hw (fun e => hne (by rw [e])))
  set H := V \ C with hH
  have hHc : V.card = 2 * B.card + H.card := by
    have := Finset.card_sdiff_add_card_eq_card hCV
    rw [← hH, hCc] at this
    omega
  refine ⟨B, hBV, hBP, H.card, hHc, ?_⟩
  have mem : ∀ v ∈ V, v ∉ H → v ∈ C := by
    intro v hv h
    by_contra hc
    exact h (Finset.mem_sdiff.2 ⟨hv, hc⟩)
  let e : Fin k → Sym2 α := fun i => s(x i, y i)
  let E1 : Finset (Fin k) := Finset.univ.filter (fun i => e i ∈ B.image (fun u => s(u, nb u)))
  let E2 : Finset (Fin k) := Finset.univ.filter (fun i => x i ∈ H ∧ y i ∈ H ∧ x i ≠ y i)
  let E3 : Finset (Fin k) := Finset.univ.filter (fun i => i ∉ E1 ∧ i ∉ E2)
  have c1 : E1.card ≤ B.card := by
    refine le_trans (Finset.card_le_card_of_injOn e ?_ (hinj.injOn)) (Finset.card_image_le (s := B) (f := fun u => s(u, nb u)))
    intro i hi
    exact (Finset.mem_filter.1 hi).2
  have c2 : E2.card ≤ H.card.choose 2 := by
    rw [← Sym2.card_image_offDiag]
    refine Finset.card_le_card_of_injOn e ?_ (hinj.injOn)
    intro i hi
    have := (Finset.mem_filter.1 hi).2
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x i, y i), ?_, rfl⟩)
    rw [Finset.mem_offDiag]
    exact this
  have ex : ∀ i ∈ E3, ∃ p ∈ H, ∃ q, s(x i, y i) = s(p, q) ∧ (q = p ∨ q ∈ C) ∧ p = (if x i ∈ H then x i else y i) := by
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    have hE1 : ¬ (s(x i, y i) ∈ B.image (fun u => s(u, nb u))) := fun h =>
      hi'.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hE2 : ¬ (x i ∈ H ∧ y i ∈ H ∧ x i ≠ y i) := fun h =>
      hi'.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    by_cases hx : x i ∈ H
    · refine ⟨x i, hx, y i, rfl, ?_, by rw [if_pos hx]⟩
      by_cases hy : y i ∈ H
      · left; by_contra hne; exact hE2 ⟨hx, hy, fun h => hne h.symm⟩
      · right; exact mem _ (hyV i) hy
    · by_cases hy : y i ∈ H
      · exact ⟨y i, hy, x i, Sym2.eq_swap, Or.inr (mem _ (hxV i) hx), by rw [if_neg hx]⟩
      · exfalso
        apply hE1
        have hx := mem _ (hxV i) hx
        have hy := mem _ (hyV i) hy
        obtain ⟨u, hu, hzu⟩ := core _ hx
        have hs := (hZ u hu).1 i
        have hzy : Z u (y i) ≠ 0 := by
          intro h; rw [h, add_zero] at hs; exact hzu hs
        rw [Finset.mem_image]
        refine ⟨u, hu, ?_⟩
        rcases core2 u hu _ hx hzu with h1 | h1 <;> rcases core2 u hu _ hy hzy with h2 | h2
        · exfalso; rw [h1, h2] at hs; exact (hZ u hu).2.1 (dbl _ hs)
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
        · exfalso; rw [h1, h2] at hs; exact f2 u hu (dbl _ hs)
  have c3 : E3.card ≤ H.card := by
    refine Finset.card_le_card_of_injOn (fun i => if x i ∈ H then x i else y i) ?_ ?_
    · intro i hi
      obtain ⟨p, hp, q, _, _, h⟩ := ex i hi
      simp only
      rw [← h]; exact hp
    · intro i hi j hj hij
      obtain ⟨p, hp, q, h1, h2, h3⟩ := ex i hi
      obtain ⟨p', hp', q', h1', h2', h3'⟩ := ex j hj
      have hpp : p' = p := by rw [h3, h3']; exact hij.symm
      subst hpp
      apply hinj
      simp only
      rw [h1, h1']
      have key : ∀ q q', s(x i, y i) = s(p', q) ∨ s(x j, y j) = s(p', q) → s(x i, y i) = s(p', q') ∨ s(x j, y j) = s(p', q') →
          q ∈ C → (q' = p' ∨ q' ∈ C) → q = q' := by
        intro q q' h1 h1' h2 h2'
        obtain ⟨u, hu, hzu⟩ := core _ h2
        have s1 : Z u p' + Z u q = 0 := by
          rcases h1 with h1 | h1
          · exact hadj _ (hZ u hu).1 _ _ _ h1
          · exact hadj _ (hZ u hu).1 _ _ _ h1
        have s2 : Z u p' + Z u q' = 0 := by
          rcases h1' with h1 | h1
          · exact hadj _ (hZ u hu).1 _ _ _ h1
          · exact hadj _ (hZ u hu).1 _ _ _ h1
        rcases h2' with h2' | h2'
        · exfalso
          rw [h2'] at s2
          rw [dbl _ s2, zero_add] at s1
          exact hzu s1
        · have e1 : Z u q' = Z u q := by
            have := s1.trans s2.symm
            exact (add_left_cancel this).symm
          have hzu' : Z u q' ≠ 0 := by rw [e1]; exact hzu
          have fu := f1 u hu u hu
          rcases core2 u hu _ h2 hzu with h1 | h1 <;> rcases core2 u hu _ h2' hzu' with h3 | h3
          · rw [h1, h3]
          · exfalso; rw [h1, h3] at e1; rw [e1] at fu; exact (hZ u hu).2.1 (dbl _ fu)
          · exfalso; rw [h1, h3] at e1; rw [← e1] at fu; exact (hZ u hu).2.1 (dbl _ fu)
          · rw [h1, h3]
      have hqq : q = q' := by
        rcases h2 with h2 | h2
        · rcases h2' with h2' | h2'
          · rw [h2, h2']
          · exact (key q' q (Or.inr h1') (Or.inl h1) h2' (Or.inl h2)).symm
        · exact key q q' (Or.inl h1) (Or.inr h1') h2 h2'
      rw [hqq]
  have hun : (Finset.univ : Finset (Fin k)) ⊆ (E1 ∪ E2) ∪ E3 := by
    intro i _
    by_cases h1 : i ∈ E1
    · simp [h1]
    · by_cases h2 : i ∈ E2
      · simp [h2]
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)
  have := Finset.card_le_card hun
  have t1 := Finset.card_union_le (E1 ∪ E2) E3
  have t2 := Finset.card_union_le E1 E2
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

abbrev Wit (N k : ℕ) := (ZMod N × ZMod N) × (Fin k → ZMod N)

def wX {N k : ℕ} (w : Wit N k) (i : Fin k) : ZMod N := w.2 i

def wY {N k : ℕ} (w : Wit N k) (i : Fin k) : ZMod N := w.1.1 + (i.val : ZMod N) * w.1.2 - w.2 i

def wS {N k : ℕ} (w : Wit N k) : Finset (ZMod N) := Finset.univ.image (wX w) ∪ Finset.univ.image (wY w)

def sl {N k : ℕ} (w : Wit N k) (p : Fin k × Bool) : ZMod N := if p.2 then wX w p.1 else wY w p.1

def wP {N k : ℕ} (w : Wit N k) : Finset ((Fin k × Bool) × (Fin k × Bool)) :=
  Finset.univ.filter (fun p => sl w p.1 = sl w p.2)

theorem wXY {N k : ℕ} (w : Wit N k) (i : Fin k) : wX w i + wY w i = w.1.1 + (i.val : ZMod N) * w.1.2 := by
  unfold wX wY; ring

theorem wX_mem {N k : ℕ} (w : Wit N k) (i : Fin k) : wX w i ∈ wS w := by
  unfold wS; simp

theorem wY_mem {N k : ℕ} (w : Wit N k) (i : Fin k) : wY w i ∈ wS w := by
  unfold wS; simp

theorem mem_wS {N k : ℕ} (w : Wit N k) (u : ZMod N) : u ∈ wS w ↔ ∃ p, sl w p = u := by
  unfold wS sl
  simp
  rw [exists_or]; exact or_comm

theorem wS_eq_image {N k : ℕ} (w : Wit N k) : wS w = Finset.univ.image (sl w) := by
  ext u; rw [mem_wS]; simp

theorem cast_inj_lt {N : ℕ} {a b : ℕ} (ha : a < N) (hb : b < N) (h : (a : ZMod N) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b N).1 h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem ap_inj {N k : ℕ} [Fact N.Prime] (hkN : k ≤ N) (a d : ZMod N) (hd : d ≠ 0) (i j : Fin k)
    (h : a + (i.val : ZMod N) * d = a + (j.val : ZMod N) * d) : i = j := by
  have h1 := mul_right_cancel₀ hd (add_left_cancel h)
  exact Fin.ext (cast_inj_lt (by omega) (by omega) h1)

theorem wedge_inj {N k : ℕ} [Fact N.Prime] (hkN : k ≤ N) (w : Wit N k) (hd : w.1.2 ≠ 0) :
    Function.Injective (fun i => s(wX w i, wY w i)) := by
  intro i j h
  apply ap_inj hkN w.1.1 w.1.2 hd
  rw [← wXY, ← wXY]
  simp only at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

theorem two_ne {N : ℕ} (hN : 2 < N) : (2 : ZMod N) ≠ 0 := by
  intro h
  have : ((2:ℕ) : ZMod N) = ((0:ℕ) : ZMod N) := by push_cast; exact h
  have := cast_inj_lt (by omega) (by omega) this
  omega

theorem class_card {N k : ℕ} [Fact N.Prime] (hN : 2 < N) (hk0 : 0 < k) (hkN : k ≤ N) (w0 : Wit N k) (hd : w0.1.2 ≠ 0) :
    ∃ b h, (wS w0).card = 2 * b + h ∧ k ≤ b + h.choose 2 + h ∧
      (Finset.univ.filter (fun w : Wit N k => wP w = wP w0)).card ≤ N ^ (2 + b) := by
  obtain ⟨B, hBV, hB, h, h1, h2⟩ := graph_bound (R := ZMod N) (two_ne hN) (wX w0) (wY w0)
    (wedge_inj hkN w0 hd) (wS w0) rfl
  refine ⟨B.card, h, h1, h2, ?_⟩
  have hσ : ∀ u, ∃ p, u ∈ wS w0 → sl w0 p = u := by
    intro u
    by_cases hu : u ∈ wS w0
    · obtain ⟨p, hp⟩ := (mem_wS _ _).1 hu
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(⟨0, hk0⟩, true), fun h => absurd h hu⟩
  choose σ hσ using hσ
  have hφ : ∀ w : Wit N k, wP w = wP w0 → ∀ p, sl w (σ (sl w0 p)) = sl w p := by
    intro w hw p
    have : (σ (sl w0 p), p) ∈ wP w0 := by
      unfold wP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hσ _ ((mem_wS _ _).2 ⟨p, rfl⟩)
    rw [← hw] at this
    simpa [wP] using this
  let F : Wit N k → (ZMod N × ZMod N) × (B → ZMod N) := fun w => (w.1, fun u => sl w (σ u.1))
  have : Finset.card (Finset.univ : Finset ((ZMod N × ZMod N) × (B → ZMod N))) = N ^ (2 + B.card) := by
    simp [Finset.card_univ, ZMod.card]
    ring
  rw [← this]
  refine Finset.card_le_card_of_injOn F (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  intro w hw w' hw' hF
  have hw := (Finset.mem_filter.1 hw).2
  have hw' := (Finset.mem_filter.1 hw').2
  simp only [F, Prod.mk.injEq] at hF
  obtain ⟨g1, g2⟩ := hF
  have key := hB (fun u => sl w (σ u) - sl w' (σ u)) (by
    intro i
    have a1 := hφ w hw (i, true)
    have a2 := hφ w hw (i, false)
    have a3 := hφ w' hw' (i, true)
    have a4 := hφ w' hw' (i, false)
    simp only [sl, if_true, Bool.false_eq_true, if_false] at a1 a2 a3 a4 ⊢
    rw [a1, a2, a3, a4]
    have b1 := wXY w i
    have b2 := wXY w' i
    rw [g1] at b1
    linear_combination b1 - b2) (by
    intro u hu
    have := congrFun g2 ⟨u, hu⟩
    simp only at this
    rw [this, sub_self])
  refine Prod.ext g1 ?_
  funext i
  have := key (wX w0 i) (wX_mem _ _)
  have a1 := hφ w hw (i, true)
  have a3 := hφ w' hw' (i, true)
  simp only [sl, if_true] at a1 a3 this
  rw [a1, a3] at this
  exact sub_eq_zero.1 this

theorem wP_card {N k : ℕ} (w w0 : Wit N k) (h : wP w = wP w0) : (wS w).card = (wS w0).card := by
  have key : ∀ w w0 : Wit N k, wP w = wP w0 → (wS w).card ≤ (wS w0).card := by
    intro w w0 h
    have hσ : ∀ u : wS w, ∃ p, sl w p = u.1 := fun u => (mem_wS _ _).1 u.2
    choose σ hσ using hσ
    rw [← Fintype.card_coe (wS w), ← Fintype.card_coe (wS w0)]
    refine Fintype.card_le_of_injective (fun u => ⟨sl w0 (σ u), (mem_wS _ _).2 ⟨_, rfl⟩⟩) ?_
    intro u v huv
    simp only [Subtype.mk.injEq] at huv
    have : (σ u, σ v) ∈ wP w0 := by simp [wP, huv]
    rw [← h] at this
    simp only [wP, Finset.mem_filter, Finset.mem_univ, true_and] at this
    rw [hσ, hσ] at this
    exact Subtype.ext this
  exact le_antisymm (key _ _ h) (key _ _ h.symm)

theorem no_k6 {N : ℕ} [Fact N.Prime] (hN : 12 < N) (w : Wit N 6) (hd : w.1.2 ≠ 0) : (wS w).card ≠ 3 := by
  intro hc
  have hinj := wedge_inj (by omega) w hd
  obtain ⟨p, q, r, hpq, hpr, hqr, hS⟩ := Finset.card_eq_three.1 hc
  have hsur : ∀ e ∈ (wS w).sym2, ∃ i, s(wX w i, wY w i) = e := by
    have h1 : Finset.univ.image (fun i => s(wX w i, wY w i)) = (wS w).sym2 := by
      apply Finset.eq_of_subset_of_card_le
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
        rw [Finset.mk_mem_sym2_iff]
        exact ⟨wX_mem _ _, wY_mem _ _⟩
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_sym2, hc]
        simp [Nat.choose]
    intro e he
    rw [← h1] at he
    obtain ⟨i, _, h⟩ := Finset.mem_image.1 he
    exact ⟨i, h⟩
  have hs : ∀ u ∈ wS w, ∀ v ∈ wS w, ∃ i : Fin 6, s(wX w i, wY w i) = s(u, v) ∧ w.1.1 + (i.val : ZMod N) * w.1.2 = u + v := by
    intro u hu v hv
    obtain ⟨i, hi⟩ := hsur s(u, v) (by rw [Finset.mk_mem_sym2_iff]; exact ⟨hu, hv⟩)
    refine ⟨i, hi, ?_⟩
    rw [← wXY]
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  have hp : p ∈ wS w := by rw [hS]; simp
  have hq : q ∈ wS w := by rw [hS]; simp
  have hr : r ∈ wS w := by rw [hS]; simp
  obtain ⟨i1, e1, s1⟩ := hs p hp p hp
  obtain ⟨i2, e2, s2⟩ := hs q hq q hq
  obtain ⟨i3, e3, s3⟩ := hs r hr r hr
  obtain ⟨j1, f1, t1⟩ := hs p hp q hq
  obtain ⟨j2, f2, t2⟩ := hs q hq r hr
  obtain ⟨j3, f3, t3⟩ := hs p hp r hr
  have mid : ∀ i j l : Fin 6, ((i.val : ZMod N) + j.val - 2 * l.val) * w.1.2 = 0 → i.val + j.val = 2 * l.val := by
    intro i j l h
    have h1 := (mul_eq_zero.1 h).resolve_right hd
    refine cast_inj_lt (N := N) (by omega) (by omega) ?_
    push_cast
    exact sub_eq_zero.1 h1
  have m1 := mid i1 i2 j1 (by linear_combination s1 + s2 - 2 * t1)
  have m2 := mid i2 i3 j2 (by linear_combination s2 + s3 - 2 * t2)
  have m3 := mid i1 i3 j3 (by linear_combination s1 + s3 - 2 * t3)
  have ne : ∀ i j : Fin 6, s(wX w i, wY w i) ≠ s(wX w j, wY w j) → i.val ≠ j.val := by
    intro i j h h'
    exact h (by rw [Fin.ext h'])
  have n1 := ne i1 i2 (by rw [e1, e2]; simp [hpq])
  have n2 := ne i1 i3 (by rw [e1, e3]; simp [hpr])
  have n3 := ne i2 i3 (by rw [e2, e3]; simp [hqr])
  have n4 := ne i3 j1 (by rw [e3, f1]; simp [hpr.symm, hqr.symm])
  have n5 := ne i1 j2 (by rw [e1, f2]; simp [hpr, hpq])
  have n6 := ne i2 j3 (by rw [e2, f3]; simp [hpq.symm, hqr])
  omega

theorem expo {k b h : ℕ} (hk : 4 ≤ k) (h1 : k ≤ b + h.choose 2 + h) (h2 : 2 * b + h ≤ 2 * k) :
    2 * b + h = 2 * k ∨ (b < k ∧ (2 * k * (2 + b) < (k + 2) * (2 * b + h) ∨ (k = 4 ∧ 2 * b + h = 4) ∨
      (k = 6 ∧ 2 * b + h = 3))) := by
  rcases Nat.lt_or_ge h 4 with hh | hh
  · interval_cases h
    · left; simp at h1; omega
    · simp at h1
      right; refine ⟨by omega, Or.inl ?_⟩
      nlinarith
    · simp [Nat.choose] at h1
      right; refine ⟨by omega, ?_⟩
      by_cases h3 : k < 2 * b + 2
      · left; nlinarith
      · right; left; omega
    · simp [Nat.choose] at h1
      right; refine ⟨by omega, ?_⟩
      by_cases h3 : k < 4 * b + 6
      · left; nlinarith
      · right; right; omega
  · by_cases h3 : 2 * b + h = 2 * k
    · exact Or.inl h3
    · right; refine ⟨by omega, Or.inl ?_⟩
      nlinarith

noncomputable def RR (k N : ℕ) (q : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (4*k+10) ×ˢ Finset.range (4*k+10)).filter (fun p => 2*k*p.1 < (k+2)*p.2), (N:ℝ)^p.1 * q^p.2

theorem RR_term {k N : ℕ} {q : ℝ} (h0 : 0 ≤ q) (e m : ℕ) (he : e < 4*k+10) (hm : m < 4*k+10)
    (h : 2*k*e < (k+2)*m) : (N:ℝ)^e * q^m ≤ RR k N q := by
  unfold RR
  refine Finset.single_le_sum (f := fun p : ℕ × ℕ => (N:ℝ)^p.1 * q^p.2) (fun p _ => by positivity) (a := (e, m)) ?_
  simp [he, hm, h]

theorem RR_nonneg {k N : ℕ} {q : ℝ} (h0 : 0 ≤ q) : 0 ≤ RR k N q := by
  unfold RR
  exact Finset.sum_nonneg fun p _ => by positivity

def CP (k : ℕ) : ℕ := Fintype.card (Finset ((Fin k × Bool) × (Fin k × Bool)))

theorem bad_sum {k N : ℕ} [Fact N.Prime] {q : ℝ} (h0 : 0 ≤ q) (hN : 12 < N) (hk : 4 ≤ k) (hkN : k ≤ N)
    (I : Finset (Wit N k)) (hI : ∀ w ∈ I, w.1.2 ≠ 0 ∧ (wS w).card < 2 * k ∧ ¬ (k = 4 ∧ (wS w).card = 4)) :
    ∑ w ∈ I, q ^ (wS w).card ≤ CP k * RR k N q := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := I) (t := Finset.univ) (g := wP) (fun _ _ => Finset.mem_univ _)]
  have : ((CP k : ℕ) : ℝ) * RR k N q = ∑ P : Finset ((Fin k × Bool) × (Fin k × Bool)), RR k N q := by
    simp [CP]
  rw [this]
  refine Finset.sum_le_sum fun P _ => ?_
  rcases (I.filter (fun w => wP w = P)).eq_empty_or_nonempty with h | ⟨w0, hw0⟩
  · rw [h, Finset.sum_empty]; exact RR_nonneg h0
  · rw [Finset.mem_filter] at hw0
    obtain ⟨hw0, rfl⟩ := hw0
    obtain ⟨g1, g2, g3⟩ := hI w0 hw0
    obtain ⟨b, h, c1, c2, c3⟩ := class_card (by omega) (by omega) hkN w0 g1
    have hE := expo hk c2 (by omega)
    have hE' : 2 * k * (2 + b) < (k + 2) * (2 * b + h) := by
      rcases hE with hE | ⟨_, hE | hE | hE⟩
      · omega
      · exact hE
      · exfalso; exact g3 ⟨hE.1, by omega⟩
      · exfalso
        obtain ⟨rfl, hE⟩ := hE
        exact no_k6 hN w0 g1 (by omega)
    calc ∑ w ∈ I with wP w = wP w0, q ^ (wS w).card
        = ∑ w ∈ I with wP w = wP w0, q ^ (wS w0).card := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [wP_card w w0 (Finset.mem_filter.1 hw).2]
      _ = ((I.filter (fun w => wP w = wP w0)).card : ℝ) * q ^ (wS w0).card := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N:ℝ)^(2+b) * q ^ (wS w0).card := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (I.filter (fun w => wP w = wP w0)).card ≤ N ^ (2+b) :=
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans c3
          exact_mod_cast this
      _ ≤ _ := RR_term h0 _ _ (by omega) (by omega) (by rw [c1]; exact hE')

theorem bad_count {k N : ℕ} [Fact N.Prime] (hN : 12 < N) (hk : 4 ≤ k) (hkN : k ≤ N)
    (I : Finset (Wit N k)) (hI : ∀ w ∈ I, w.1.2 ≠ 0 ∧ (wS w).card < 2 * k) :
    I.card ≤ CP k * N ^ (k+1) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := wP) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  have : CP k * N ^ (k+1) = ∑ P : Finset ((Fin k × Bool) × (Fin k × Bool)), N^(k+1) := by
    simp [CP]
  rw [this]
  refine Finset.sum_le_sum fun P _ => ?_
  rcases (I.filter (fun w => wP w = P)).eq_empty_or_nonempty with h | ⟨w0, hw0⟩
  · rw [h, Finset.card_empty]; exact Nat.zero_le _
  · rw [Finset.mem_filter] at hw0
    obtain ⟨hw0, rfl⟩ := hw0
    obtain ⟨g1, g2⟩ := hI w0 hw0
    obtain ⟨b, h, c1, c2, c3⟩ := class_card (by omega) (by omega) hkN w0 g1
    have hE := expo hk c2 (by omega)
    have hb : b < k := by
      rcases hE with hE | hE
      · omega
      · exact hE.1
    refine ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans c3).trans ?_
    exact Nat.pow_le_pow_right (by omega) (by omega)

theorem half_card {N : ℕ} [Fact N.Prime] (hN : 2 < N) (s : ZMod N) :
    2 * (Finset.univ.filter (fun x : ZMod N => x.val < (s - x).val)).card + 1 = N := by
  have h2 := two_ne hN
  have e1 : (Finset.univ.filter (fun x : ZMod N => x.val < (s - x).val)).card =
      (Finset.univ.filter (fun x : ZMod N => (s - x).val < x.val)).card := by
    refine Finset.card_nbij' (fun x => s - x) (fun x => s - x) ?_ ?_ ?_ ?_ <;> intro x hx <;> simp_all
  have e2 : (Finset.univ.filter (fun x : ZMod N => x.val = (s - x).val)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨s / 2, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have := ZMod.val_injective N h
      rw [eq_div_iff h2]
      linear_combination this
    · intro h
      congr 1
      rw [h]; field_simp; ring
  have e3 : (Finset.univ : Finset (ZMod N)).card = N := by simp [ZMod.card]
  have e4 : (Finset.univ : Finset (ZMod N)) = (Finset.univ.filter (fun x : ZMod N => x.val < (s - x).val)) ∪
      ((Finset.univ.filter (fun x : ZMod N => (s - x).val < x.val)) ∪
      (Finset.univ.filter (fun x : ZMod N => x.val = (s - x).val))) := by
    ext x
    simp
    omega
  have e5 := congrArg Finset.card e4
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, e3, ← e1, e2] at e5
  · omega
  · rw [Finset.disjoint_left]; intro x; simp; omega
  · rw [Finset.disjoint_left]; intro x; simp; omega

def Om0 (N k : ℕ) [NeZero N] : Finset (Wit N k) :=
  Finset.univ.filter (fun w => w.1.2.val < (0 - w.1.2).val ∧ ∀ i, (wX w i).val < (wY w i).val)

def Om (N k : ℕ) [NeZero N] : Finset (Wit N k) := (Om0 N k).filter (fun w => (wS w).card = 2 * k)

theorem mem_Om0 {k N : ℕ} [NeZero N] (w : Wit N k) : w ∈ Om0 N k ↔
    (w.1.2.val < (0 - w.1.2).val ∧ ∀ i, (wX w i).val < (wY w i).val) :=
  ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

theorem Om0_card {k N : ℕ} [Fact N.Prime] (hN : 2 < N) : 2^(k+1) * (Om0 N k).card = N * (N-1)^(k+1) := by
  set M := (N-1)/2 with hM
  have hh : ∀ s : ZMod N, (Finset.univ.filter (fun x : ZMod N => x.val < (s - x).val)).card = M := by
    intro s; have := half_card hN s; omega
  have hN1 : N - 1 = 2 * M := by have := half_card hN 0; rw [hh] at this; omega
  have : (Om0 N k).card = N * (M * M^k) := by
    have e : Om0 N k = (Finset.univ ×ˢ (Finset.univ.filter (fun x : ZMod N => x.val < (0 - x).val))).biUnion
        (fun p => (Fintype.piFinset (fun i : Fin k => Finset.univ.filter
          (fun x : ZMod N => x.val < ((p.1 + (i.val : ZMod N) * p.2) - x).val))).image (fun x => (p, x))) := by
      ext ⟨p, x⟩
      rw [mem_Om0]
      simp only [wX, wY, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product,
        Finset.mem_image, Fintype.mem_piFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨p, h1, x, h2, rfl, rfl⟩
      · rintro ⟨p', h1, x', h2, rfl, rfl⟩
        exact ⟨h1, h2⟩
    rw [e, Finset.card_biUnion]
    · have : ∀ p : ZMod N × ZMod N, ((Fintype.piFinset (fun i : Fin k => Finset.univ.filter
          (fun x : ZMod N => x.val < ((p.1 + (i.val : ZMod N) * p.2) - x).val))).image (fun x => (p, x))).card = M^k := by
        intro p
        rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2), Fintype.card_piFinset]
        simp only [hh]
        simp
      simp only [this]
      rw [Finset.sum_const, Finset.card_product, hh]
      simp [ZMod.card]
      ring
    · intro p _ p' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw hw'
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨x', _, h⟩ := Finset.mem_image.1 hw'
      exact hne (Prod.mk.inj h).1.symm
  rw [this, hN1]
  ring

theorem Om0_d {k N : ℕ} [Fact N.Prime] (w : Wit N k) (hw : w ∈ Om0 N k) : w.1.2 ≠ 0 := by
  intro h
  have := (Finset.mem_filter.1 hw).2.1
  rw [h] at this
  simp at this

theorem Om_card {k N : ℕ} [Fact N.Prime] (hN : 12 < N) (hk : 4 ≤ k) (hkN : k ≤ N) :
    |((Om N k).card : ℝ) - (N:ℝ)^(k+2)/2^(k+1)| ≤ (CP k + (k+1)) * (N:ℝ)^(k+1) := by
  have h1 : (Om N k).card + ((Om0 N k).filter (fun w => ¬ (wS w).card = 2 * k)).card = (Om0 N k).card :=
    Finset.card_filter_add_card_filter_not _
  have h2 : ((Om0 N k).filter (fun w => ¬ (wS w).card = 2 * k)).card ≤ CP k * N^(k+1) := by
    refine bad_count hN hk hkN _ (fun w hw => ?_)
    rw [Finset.mem_filter] at hw
    refine ⟨Om0_d w hw.1, lt_of_le_of_ne ?_ hw.2⟩
    rw [wS_eq_image]
    refine Finset.card_image_le.trans ?_
    simp; omega
  have h3 := Om0_card (k := k) (N := N) (by omega)
  have h1' : ((Om N k).card : ℝ) + (((Om0 N k).filter (fun w => ¬ (wS w).card = 2 * k)).card : ℝ) = ((Om0 N k).card : ℝ) := by
    exact_mod_cast h1
  have h2' : (((Om0 N k).filter (fun w => ¬ (wS w).card = 2 * k)).card : ℝ) ≤ CP k * (N:ℝ)^(k+1) := by
    exact_mod_cast h2
  have h3' : (2:ℝ)^(k+1) * ((Om0 N k).card : ℝ) = N * ((N:ℝ)-1)^(k+1) := by
    have : ((N - 1 : ℕ) : ℝ) = (N:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← this]; exact_mod_cast h3
  have hNr : (12:ℝ) < N := by exact_mod_cast hN
  have h4 : ((N:ℝ)-1)^(k+1) ≤ (N:ℝ)^(k+1) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h5 : (N:ℝ)^(k+1) - (k+1) * (N:ℝ)^k ≤ ((N:ℝ)-1)^(k+1) := by
    have := one_add_mul_le_pow (a := -(1/(N:ℝ))) (by
      have : 1/(N:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith) (k+1)
    have h6 := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ (N:ℝ)^(k+1))
    rw [← mul_pow] at h6
    have h7 : (1 + -(1/(N:ℝ))) * N = N - 1 := by field_simp; ring
    rw [h7] at h6
    have h8 : (1 + ((k+1 : ℕ):ℝ) * -(1/(N:ℝ))) * (N:ℝ)^(k+1) = (N:ℝ)^(k+1) - (k+1) * (N:ℝ)^k := by
      push_cast; field_simp; ring
    rw [h8] at h6
    exact h6
  have hp : (1:ℝ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
  have hO : ((Om0 N k).card : ℝ) = N * ((N:ℝ)-1)^(k+1) / 2^(k+1) := by
    rw [← h3']; field_simp
  have hu : ((Om0 N k).card : ℝ) ≤ (N:ℝ)^(k+2)/2^(k+1) := by
    rw [hO]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc _ ≤ (N:ℝ) * (N:ℝ)^(k+1) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  have hl : (N:ℝ)^(k+2)/2^(k+1) - (k+1) * (N:ℝ)^(k+1) ≤ ((Om0 N k).card : ℝ) := by
    rw [hO, sub_le_iff_le_add, div_add' _ _ _ (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ N)
    have t : (0:ℝ) ≤ (k+1) * (N:ℝ)^(k+1) := by positivity
    have t2 := mul_le_mul_of_nonneg_left hp t
    have t3 : (N:ℝ) * ((N:ℝ)^(k+1) - (k+1) * (N:ℝ)^k) = (N:ℝ)^(k+2) - (k+1) * (N:ℝ)^(k+1) := by ring
    linarith
  have t0 : (0:ℝ) ≤ (((Om0 N k).filter (fun w => ¬ (wS w).card = 2 * k)).card : ℝ) := by positivity
  have t1 : (0:ℝ) ≤ CP k * (N:ℝ)^(k+1) := by positivity
  have t2 : (0:ℝ) ≤ (k+1) * (N:ℝ)^(k+1) := by positivity
  rw [abs_le]
  constructor <;> nlinarith

theorem cnt {k N : ℕ} [Fact N.Prime] (hk : 0 < k) (hkN : k ≤ N) (S : Finset (ZMod N)) (hS : S.card ≤ 2*k)
    (H L : Finset (Fin k)) (hHL : Disjoint H L) :
    (Finset.univ.filter (fun w : Wit N k => (∀ i ∈ H, wX w i ∈ S ∧ wY w i ∈ S) ∧
      ∀ i ∈ L, wX w i ∈ S ∨ wY w i ∈ S)).card ≤
      ((4*k)^k * N^(k - (H.card + L.card))) * ((2*k)^4 * N^(2 - H.card)) := by
  classical
  have hNpos : 0 < N := by omega
  refine (Finset.card_le_mul_card_image (f := Prod.fst) _ ((4*k)^k * N^(k - (H.card + L.card))) ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · intro p _
    let T : Fin k → Finset (ZMod N) := fun i => if i ∈ H ∪ L then S ∪ S.image (fun u => p.1 + (i.val : ZMod N) * p.2 - u) else Finset.univ
    have h1 : (Fintype.piFinset T).card ≤ (4*k)^k * N^(k - (H.card + L.card)) := by
      rw [Fintype.card_piFinset]
      calc ∏ i, (T i).card ≤ ∏ i : Fin k, (if i ∈ H ∪ L then 4*k else N) := by
            refine Finset.prod_le_prod' fun i _ => ?_
            by_cases hi : i ∈ H ∪ L
            · simp only [T, if_pos hi]
              have a1 := Finset.card_union_le S (S.image (fun u => p.1 + (i.val : ZMod N) * p.2 - u))
              have a2 := Finset.card_image_le (s := S) (f := fun u => p.1 + (i.val : ZMod N) * p.2 - u)
              omega
            · simp only [T, if_neg hi]
              simp [ZMod.card]
        _ = (4*k)^(H ∪ L).card * N^(k - (H ∪ L).card) := by
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
            have b1 : (Finset.univ.filter (fun i => i ∈ H ∪ L)) = H ∪ L := by ext; simp
            have b2 : (Finset.univ.filter (fun i => ¬ i ∈ H ∪ L)) = (H ∪ L)ᶜ := by ext; simp
            rw [b1, b2, Finset.card_compl, Fintype.card_fin]
        _ ≤ _ := by
            rw [Finset.card_union_of_disjoint hHL]
            refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ?_)
            have := Finset.card_le_univ (H ∪ L)
            rw [Finset.card_union_of_disjoint hHL] at this
            simpa using this
    refine le_trans (Finset.card_le_card_of_injOn (fun w => w.2) ?_ ?_) h1
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hw
      obtain ⟨⟨_, c1, c2⟩, rfl⟩ := hw
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ H ∪ L
      · simp only [T, if_pos hi]
        have : wX w i ∈ S ∨ wY w i ∈ S := by
          rcases Finset.mem_union.1 hi with hi | hi
          · exact Or.inl (c1 i hi).1
          · exact c2 i hi
        rcases this with h | h
        · exact Finset.mem_union_left _ h
        · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, ?_⟩)
          unfold wY; ring
      · simp only [T, if_neg hi]; exact Finset.mem_univ _
    · intro w hw w' hw' h
      rw [Finset.mem_coe, Finset.mem_filter] at hw hw'
      exact Prod.ext (hw.2.trans hw'.2.symm) h
  · rcases Nat.lt_or_ge 0 H.card with h0 | h0
    · obtain ⟨i0, hi0⟩ := Finset.card_pos.1 h0
      rcases Nat.lt_or_ge 1 H.card with h1 | h1
      · obtain ⟨i1, hi1, hne⟩ := Finset.exists_mem_ne h1 i0
        have hd : (i0.val : ZMod N) - i1.val ≠ 0 := by
          intro h
          exact hne (Fin.ext (cast_inj_lt (N := N) (by omega) (by omega) (sub_eq_zero.1 h).symm))
        have : 2 - H.card = 0 := by omega
        rw [this, pow_zero, mul_one]
        refine le_trans (Finset.card_le_card (t := ((S ×ˢ S) ×ˢ (S ×ˢ S)).image (fun u =>
          let d := ((u.1.1 + u.1.2) - (u.2.1 + u.2.2)) / ((i0.val : ZMod N) - i1.val)
          (u.1.1 + u.1.2 - (i0.val : ZMod N) * d, d))) ?_) ?_
        · intro p hp
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨_, c1, c2⟩ := Finset.mem_filter.1 hw
          refine Finset.mem_image.2 ⟨((wX w i0, wY w i0), (wX w i1, wY w i1)), ?_, ?_⟩
          · simp only [Finset.mem_product]
            exact ⟨c1 i0 hi0, c1 i1 hi1⟩
          · have e : ((wX w i0 + wY w i0) - (wX w i1 + wY w i1)) / ((i0.val : ZMod N) - i1.val) = w.1.2 := by
              rw [wXY, wXY, div_eq_iff hd]; ring
            simp only [e]
            refine Prod.ext ?_ rfl
            simp only [wXY]; ring
        · refine Finset.card_image_le.trans ?_
          rw [Finset.card_product, Finset.card_product]
          calc _ ≤ (2*k)*(2*k)*((2*k)*(2*k)) := by gcongr
            _ = _ := by ring
      · have : 2 - H.card = 1 := by omega
        rw [this, pow_one]
        refine le_trans (Finset.card_le_card (t := ((S ×ˢ S) ×ˢ (Finset.univ : Finset (ZMod N))).image (fun u =>
          (u.1.1 + u.1.2 - (i0.val : ZMod N) * u.2, u.2))) ?_) ?_
        · intro p hp
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨_, c1, c2⟩ := Finset.mem_filter.1 hw
          refine Finset.mem_image.2 ⟨((wX w i0, wY w i0), w.1.2), ?_, ?_⟩
          · simp only [Finset.mem_product]
            exact ⟨c1 i0 hi0, Finset.mem_univ _⟩
          · refine Prod.ext ?_ rfl
            simp only [wXY]; ring
        · refine Finset.card_image_le.trans ?_
          rw [Finset.card_product, Finset.card_product, Finset.card_univ, ZMod.card]
          refine Nat.mul_le_mul_right _ ?_
          calc _ ≤ (2*k)*(2*k) := by gcongr
            _ = (2*k)^2 := by ring
            _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
    · have : 2 - H.card = 2 := by omega
      rw [this]
      refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_prod, ZMod.card]
      have : 0 < (2*k)^4 := by positivity
      nlinarith [Nat.zero_le (N^2)]

theorem sl_inj {k N : ℕ} (w : Wit N k) (h : (wS w).card = 2*k) : Function.Injective (sl w) := by
  rw [wS_eq_image] at h
  rw [← Set.injOn_univ, ← Finset.coe_univ]
  apply Finset.injOn_of_card_image_eq
  rw [h]; simp; ring

open Classical in
theorem inter_card {k N : ℕ} (w : Wit N k) (h : (wS w).card = 2*k) (S : Finset (ZMod N)) :
    (S ∩ wS w).card = 2 * (Finset.univ.filter (fun i => wX w i ∈ S ∧ wY w i ∈ S)).card +
      (Finset.univ.filter (fun i => (wX w i ∈ S ∨ wY w i ∈ S) ∧ ¬ (wX w i ∈ S ∧ wY w i ∈ S))).card := by
  have e : S ∩ wS w = (Finset.univ.filter (fun p => sl w p ∈ S)).image (sl w) := by
    ext u
    rw [Finset.mem_inter, mem_wS]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, p, rfl⟩; exact ⟨p, h1, rfl⟩
    · rintro ⟨p, h1, rfl⟩; exact ⟨h1, p, rfl⟩
  rw [e, Finset.card_image_of_injective _ (sl_inj w h), Finset.card_filter, Fintype.sum_prod_type,
    Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [sl, if_true, Bool.false_eq_true, if_false]
  by_cases h1 : wX w i ∈ S <;> by_cases h2 : wY w i ∈ S <;> simp [h1, h2]

def CO (k : ℕ) : ℕ := Fintype.card (Finset (Fin k) × Finset (Fin k)) * ((4*k)^k * (2*k)^4)

open Classical in
theorem ov {k N : ℕ} [Fact N.Prime] {q R : ℝ} (h0 : 0 ≤ q) (hR : 0 ≤ R) (hk : 0 < k) (hkN : k ≤ N) (E : ℕ)
    (S : Finset (ZMod N)) (hS : S.card ≤ 2*k) (J : Finset (Wit N k))
    (hJ : ∀ w ∈ J, (wS w).card = 2*k ∧ ¬ Disjoint S (wS w) ∧ ¬ wS w ⊆ S)
    (hb : ∀ h l, 0 < 2*h+l → h+l ≤ k → 2*h+l ≤ S.card → 2*h+l < 2*k →
      (N:ℝ)^(E + (2-h) + (k-(h+l))) * q^(S.card + 2*k - (2*h+l)) ≤ R) :
    (N:ℝ)^E * ∑ w ∈ J, q ^ (S ∪ wS w).card ≤ CO k * R := by
  let g : Wit N k → Finset (Fin k) × Finset (Fin k) := fun w =>
    (Finset.univ.filter (fun i => wX w i ∈ S ∧ wY w i ∈ S),
     Finset.univ.filter (fun i => (wX w i ∈ S ∨ wY w i ∈ S) ∧ ¬ (wX w i ∈ S ∧ wY w i ∈ S)))
  rw [← Finset.sum_fiberwise_of_maps_to (s := J) (t := Finset.univ) (g := g) (fun _ _ => Finset.mem_univ _),
    Finset.mul_sum]
  have : ((CO k : ℕ) : ℝ) * R = ∑ P : Finset (Fin k) × Finset (Fin k), (((4*k)^k * (2*k)^4 : ℕ) : ℝ) * R := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, CO]
    push_cast; ring
  rw [this]
  refine Finset.sum_le_sum fun P _ => ?_
  rcases (J.filter (fun w => g w = P)).eq_empty_or_nonempty with h | ⟨w0, hw0⟩
  · rw [h, Finset.sum_empty, mul_zero]; positivity
  · have key : ∀ w ∈ J.filter (fun w => g w = P), (S ∩ wS w).card = 2 * P.1.card + P.2.card ∧
        (S ∪ wS w).card = S.card + 2*k - (2 * P.1.card + P.2.card) := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have a1 := inter_card w (hJ w hw.1).1 S
      have a2 := Finset.card_union_add_card_inter S (wS w)
      rw [(hJ w hw.1).1] at a2
      have a3 : (S ∩ wS w).card = 2 * P.1.card + P.2.card := by rw [← hw.2]; exact a1
      exact ⟨a3, by omega⟩
    have k0 := (key w0 hw0).1
    rw [Finset.mem_filter] at hw0
    obtain ⟨b1, b2, b3⟩ := hJ w0 hw0.1
    have d1 : 0 < 2 * P.1.card + P.2.card := by
      rw [← k0, Finset.card_pos, Finset.nonempty_iff_ne_empty]
      exact fun h => b2 (Finset.disjoint_iff_inter_eq_empty.2 h)
    have d2 : 2 * P.1.card + P.2.card ≤ S.card := by
      rw [← k0]; exact Finset.card_le_card Finset.inter_subset_left
    have d3 : 2 * P.1.card + P.2.card < 2*k := by
      rw [← k0, ← b1]
      refine lt_of_le_of_ne (Finset.card_le_card Finset.inter_subset_right) (fun h => b3 ?_)
      rw [← Finset.eq_of_subset_of_card_le Finset.inter_subset_right h.ge]
      exact Finset.inter_subset_left
    have hdis : Disjoint P.1 P.2 := by
      rw [← hw0.2, Finset.disjoint_left]
      intro i hi hi'
      exact (Finset.mem_filter.1 hi').2.2 (Finset.mem_filter.1 hi).2
    have d4 : P.1.card + P.2.card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdis]
      simpa using Finset.card_le_univ (P.1 ∪ P.2)
    have c1 := cnt hk hkN S hS P.1 P.2 hdis
    have c2 : (J.filter (fun w => g w = P)).card ≤ ((4*k)^k * N^(k - (P.1.card + P.2.card))) * ((2*k)^4 * N^(2 - P.1.card)) := by
      refine (Finset.card_le_card ?_).trans c1
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i hi
        rw [← hw.2] at hi
        exact (Finset.mem_filter.1 hi).2
      · intro i hi
        rw [← hw.2] at hi
        exact (Finset.mem_filter.1 hi).2.1
    rw [Finset.sum_congr rfl (fun w hw => by rw [(key w hw).2]), Finset.sum_const, nsmul_eq_mul]
    have c3 : ((J.filter (fun w => g w = P)).card : ℝ) ≤ ((4*k)^k * (N:ℝ)^(k - (P.1.card + P.2.card))) * ((2*k)^4 * (N:ℝ)^(2 - P.1.card)) := by
      exact_mod_cast c2
    have hq : 0 ≤ q ^ (S.card + 2*k - (2 * P.1.card + P.2.card)) := by positivity
    calc _ ≤ (N:ℝ)^E * ((((4*k)^k * (N:ℝ)^(k - (P.1.card + P.2.card))) * ((2*k)^4 * (N:ℝ)^(2 - P.1.card))) * q ^ (S.card + 2*k - (2 * P.1.card + P.2.card))) := by gcongr
      _ = ((4*k)^k * (2*k)^4) * ((N:ℝ)^(E + (2-P.1.card) + (k-(P.1.card+P.2.card))) * q ^ (S.card + 2*k - (2 * P.1.card + P.2.card))) := by
        rw [pow_add, pow_add]; ring
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left (hb _ _ d1 d4 d2 d3) (by positivity)

theorem ap_rigid {k N : ℕ} [Fact N.Prime] (hk : 4 ≤ k) (hN : 2*k ≤ N) (a d a' d' : ZMod N) (hd : d ≠ 0)
    (τ : Fin k → Fin k) (h : ∀ p : Fin k, a + (p.val : ZMod N) * d = a' + ((τ p).val : ZMod N) * d') :
    (a = a' ∧ d = d' ∧ ∀ p, τ p = p) ∨ d = -d' := by
  have hd' : d' ≠ 0 := by
    intro h0
    have h1 := h ⟨0, by omega⟩
    have h2 := h ⟨1, by omega⟩
    rw [h0] at h1 h2
    simp at h1 h2
    exact hd (by linear_combination h2 - h1)
  let t : ℕ → ℤ := fun n => if hn : n < k then ((τ ⟨n, hn⟩).val : ℤ) else 0
  have ht : ∀ n (hn : n < k), t n = ((τ ⟨n, hn⟩).val : ℤ) := fun n hn => by simp only [t, dif_pos hn]
  have ht0 : ∀ n, n < k → 0 ≤ t n ∧ t n ≤ k - 1 := by
    intro n hn
    rw [ht n hn]
    have := (τ ⟨n, hn⟩).isLt
    omega
  have hh : ∀ n, n < k → a + (n : ZMod N) * d = a' + (t n : ZMod N) * d' := by
    intro n hn
    have := h ⟨n, hn⟩
    rw [ht n hn]
    simpa using this
  have hstep : ∀ n, n + 1 < k → t (n+1) - t n = t 1 - t 0 := by
    intro n hn
    have h1 := hh n (by omega)
    have h2 := hh (n+1) hn
    have h3 := hh 0 (by omega)
    have h4 := hh 1 (by omega)
    have h5 : ((t (n+1) - t n - (t 1 - t 0) : ℤ) : ZMod N) * d' = 0 := by
      push_cast at h1 h2 h3 h4 ⊢
      linear_combination h1 - h2 - h3 + h4
    have h6 := (mul_eq_zero.1 h5).resolve_right hd'
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h6
    have b1 := ht0 n (by omega)
    have b2 := ht0 (n+1) hn
    have b3 := ht0 0 (by omega)
    have b4 := ht0 1 (by omega)
    have := Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_lt]; constructor <;> omega)
    omega
  have hlin : ∀ n, n < k → t n = t 0 + n * (t 1 - t 0) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstep n hn
      push_cast
      linarith
  have hl := hlin (k-1) (by omega)
  have b1 := ht0 (k-1) (by omega)
  have b3 := ht0 0 (by omega)
  have hkc : ((k-1 : ℕ) : ℤ) = k - 1 := by omega
  rw [hkc] at hl
  set r := t 1 - t 0 with hr
  have hk' : (4:ℤ) ≤ k := by exact_mod_cast hk
  have r1 : r ≤ 1 := by
    by_contra hc
    have : 2 ≤ r := by omega
    nlinarith
  have r2 : -1 ≤ r := by
    by_contra hc
    have : r ≤ -2 := by omega
    nlinarith
  have hdr : d = (r : ZMod N) * d' := by
    have h3 := hh 0 (by omega)
    have h4 := hh 1 (by omega)
    rw [hr]
    push_cast at h3 h4 ⊢
    linear_combination h4 - h3
  have : r = -1 ∨ r = 0 ∨ r = 1 := by omega
  rcases this with h1 | h1 | h1
  · right; rw [hdr, h1]; push_cast; ring
  · exfalso; apply hd; rw [hdr, h1]; simp
  · left
    have t0 : t 0 = 0 := by rw [h1] at hl; omega
    have hdd : d = d' := by rw [hdr, h1]; push_cast; ring
    refine ⟨?_, hdd, ?_⟩
    · have h3 := hh 0 (by omega)
      rw [t0] at h3
      simpa using h3
    · intro p
      have := hlin p.val p.isLt
      rw [ht _ p.isLt, t0, h1] at this
      apply Fin.ext
      have h2 : (τ p).val = (p.val : ℤ) := by simpa using this
      exact_mod_cast h2

theorem weights {k N : ℕ} [Fact N.Prime] (hk : 4 ≤ k) (hkN : k ≤ N) (i j : Fin k) (hij : i ≠ j) :
    ∃ W : Fin k → ZMod N, ∑ s, W s = 0 ∧ ∑ s, W s * (s.val : ZMod N) = 0 ∧ W i ≠ W j := by
  obtain ⟨l, h1, h2⟩ : ∃ l : Fin k, l ≠ i ∧ l ≠ j := by
    by_contra hc
    push Not at hc
    have a0 := hc ⟨0, by omega⟩
    have a1 := hc ⟨1, by omega⟩
    have a2 := hc ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at a0 a1 a2 hij
    omega
  obtain ⟨m, h3, h4, h5⟩ : ∃ m : Fin k, m ≠ i ∧ m ≠ j ∧ m ≠ l := by
    by_contra hc
    push Not at hc
    have a0 := hc ⟨0, by omega⟩
    have a1 := hc ⟨1, by omega⟩
    have a2 := hc ⟨2, by omega⟩
    have a3 := hc ⟨3, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at a0 a1 a2 a3 hij
    omega
  refine ⟨fun s => (if s = i then ((l.val : ZMod N) - m.val) else 0) + (if s = l then ((m.val : ZMod N) - i.val) else 0) +
    (if s = m then ((i.val : ZMod N) - l.val) else 0), ?_, ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · simp only [if_true, if_neg h1.symm, if_neg h3.symm, if_neg hij.symm, if_neg h2.symm, if_neg h4.symm, add_zero]
    intro h
    exact h5 (Fin.ext (cast_inj_lt (N := N) (by omega) (by omega) (sub_eq_zero.1 h).symm))

def CE (k : ℕ) : ℕ := Fintype.card (Fin k × Bool → Fin k × Bool)

theorem wit_ext {k N : ℕ} [Fact N.Prime] (hk : 4 ≤ k) (w w' : Wit N k) (h : sl w = sl w') : w = w' := by
  have hx : ∀ i, wX w i = wX w' i := fun i => by simpa [sl] using congrFun h (i, true)
  have hy : ∀ i, wY w i = wY w' i := fun i => by simpa [sl] using congrFun h (i, false)
  have hs : ∀ i : Fin k, w.1.1 + (i.val : ZMod N) * w.1.2 = w'.1.1 + (i.val : ZMod N) * w'.1.2 := by
    intro i; rw [← wXY, ← wXY, hx, hy]
  have h0 := hs ⟨0, by omega⟩
  have h1 := hs ⟨1, by omega⟩
  simp at h0 h1
  refine Prod.ext (Prod.ext h0 ?_) (funext hx)
  rw [h0] at h1
  exact add_left_cancel h1

theorem coll_nonpres {k N : ℕ} [Fact N.Prime] (hk : 4 ≤ k) (hN : 2*k ≤ N) (w w' : Wit N k)
    (hw : w ∈ Om N k) (hw' : w' ∈ Om N k) (hne : w ≠ w') (e : Fin k × Bool → Fin k × Bool)
    (he : ∀ t, sl w t = sl w' (e t)) : ∃ p, (e (p, true)).1 ≠ (e (p, false)).1 := by
  by_contra hc
  push Not at hc
  have hw := Finset.mem_filter.1 hw
  have hw' := Finset.mem_filter.1 hw'
  have hinj := sl_inj w hw.2
  have hord := (mem_Om0 w).1 hw.1
  have hord' := (mem_Om0 w').1 hw'.1
  have einj : Function.Injective e := by
    intro s t h
    apply hinj
    rw [he, he, h]
  let τ : Fin k → Fin k := fun p => (e (p, true)).1
  have hb : ∀ p, (e (p, true) = (τ p, true) ∧ e (p, false) = (τ p, false)) ∨
      (e (p, true) = (τ p, false) ∧ e (p, false) = (τ p, true)) := by
    intro p
    have h1 : e (p, true) ≠ e (p, false) := fun h => by simpa using einj h
    have h2 := hc p
    have e1 : e (p, true) = (τ p, (e (p, true)).2) := rfl
    have e2 : e (p, false) = (τ p, (e (p, false)).2) := Prod.ext h2.symm rfl
    rw [e1, e2] at h1 ⊢
    generalize (e (p, true)).2 = b1 at h1 ⊢
    generalize (e (p, false)).2 = b2 at h1 ⊢
    cases b1 <;> cases b2 <;> first | exact absurd rfl h1 | simp
  have hs : ∀ p, w.1.1 + (p.val : ZMod N) * w.1.2 = w'.1.1 + ((τ p).val : ZMod N) * w'.1.2 := by
    intro p
    rw [← wXY, ← wXY]
    have h1 := he (p, true)
    have h2 := he (p, false)
    rcases hb p with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3] at h1; rw [h4] at h2
      simp only [sl, if_true, Bool.false_eq_true, if_false] at h1 h2
      rw [h1, h2]
    · rw [h3] at h1; rw [h4] at h2
      simp only [sl, if_true, Bool.false_eq_true, if_false] at h1 h2
      rw [h1, h2, add_comm]
  rcases ap_rigid hk hN _ _ _ _ (Om0_d w hw.1) τ hs with ⟨h1, h2, h3⟩ | h1
  · apply hne
    refine Prod.ext (Prod.ext h1 h2) (funext fun i => ?_)
    have a1 := he (i, true)
    have a2 := he (i, false)
    rcases hb i with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [h4, h3] at a1
      simpa [sl, wX] using a1
    · exfalso
      rw [h4, h3] at a1
      rw [h5, h3] at a2
      simp only [sl, if_true, Bool.false_eq_true, if_false] at a1 a2
      have o1 := hord.2 i
      have o2 := hord'.2 i
      rw [a1, a2] at o1
      omega
  · have o1 := hord.1
    have o2 := hord'.1
    rw [h1] at o1
    simp only [zero_sub, neg_neg] at o1 o2
    omega

theorem coll {k N : ℕ} [Fact N.Prime] (hk : 4 ≤ k) (hN : 2*k ≤ N) (C : Finset (Wit N k × Wit N k))
    (hC : ∀ p ∈ C, p.1 ∈ Om N k ∧ p.2 ∈ Om N k ∧ p.1 ≠ p.2 ∧ wS p.1 = wS p.2) : C.card ≤ CE k * N^(k+1) := by
  classical
  have hE : ∀ p : Wit N k × Wit N k, ∃ e : Fin k × Bool → Fin k × Bool, p ∈ C → ∀ t, sl p.1 t = sl p.2 (e t) := by
    intro p
    by_cases hp : p ∈ C
    · have h1 : ∀ t, ∃ s, sl p.2 s = sl p.1 t := by
        intro t
        rw [← mem_wS, ← (hC p hp).2.2.2, mem_wS]
        exact ⟨t, rfl⟩
      choose e he using h1
      exact ⟨e, fun _ t => (he t).symm⟩
    · exact ⟨id, fun h => absurd h hp⟩
  choose E hE using hE
  rw [Finset.card_eq_sum_card_fiberwise (f := E) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  have : CE k * N ^ (k+1) = ∑ P : Fin k × Bool → Fin k × Bool, N^(k+1) := by
    rw [Finset.sum_const, Finset.card_univ, CE, smul_eq_mul]
  rw [this]
  refine Finset.sum_le_sum fun e _ => ?_
  rcases (C.filter (fun w => E w = e)).eq_empty_or_nonempty with h | ⟨p0, hp0⟩
  · rw [h, Finset.card_empty]; exact Nat.zero_le _
  · rw [Finset.mem_filter] at hp0
    obtain ⟨hp0, rfl⟩ := hp0
    set e := E p0 with hedef
    obtain ⟨g1, g2, g3, g4⟩ := hC p0 hp0
    obtain ⟨p, hp⟩ := coll_nonpres hk hN p0.1 p0.2 g1 g2 g3 e (hE p0 hp0)
    have einj : Function.Injective e := by
      intro s t h
      apply sl_inj p0.1 (Finset.mem_filter.1 g1).2
      rw [hE p0 hp0, hE p0 hp0, ← hedef, h]
    have ebij : Function.Bijective e := Finite.injective_iff_bijective.1 einj
    obtain ⟨W, W1, W2, W3⟩ := weights (N := N) hk (by omega) _ _ hp
    have rel : ∀ c ∈ C, E c = e → ∑ t, W (e t).1 * sl c.1 t = 0 := by
      intro c hc hce
      have h1 : ∀ t, W (e t).1 * sl c.1 t = (fun s : Fin k × Bool => W s.1 * sl c.2 s) (e t) := by
        intro t; simp only; rw [hE c hc, hce]
      simp_rw [h1]
      rw [ebij.sum_comp (fun s : Fin k × Bool => W s.1 * sl c.2 s), Fintype.sum_prod_type]
      have h2 : ∀ i : Fin k, ∑ y : Bool, W i * sl c.2 (i, y) = W i * c.2.1.1 + (W i * (i.val : ZMod N)) * c.2.1.2 := by
        intro i
        rw [Fintype.sum_bool]
        simp only [sl, if_true, Bool.false_eq_true, if_false]
        rw [← mul_add, wXY]; ring
      simp only [h2]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, W1, W2]; ring
    let F : Wit N k × Wit N k → (ZMod N × ZMod N) × ({i : Fin k // i ≠ p} → ZMod N) := fun c => (c.1.1, fun i => c.1.2 i.1)
    have hcard : Finset.card (Finset.univ : Finset ((ZMod N × ZMod N) × ({i : Fin k // i ≠ p} → ZMod N))) = N^(k+1) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, ZMod.card,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq, ← pow_two, ← pow_add]
      congr 1; omega
    rw [← hcard]
    refine Finset.card_le_card_of_injOn F (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro c hc c' hc' hF
    rw [Finset.mem_coe, Finset.mem_filter] at hc hc'
    simp only [F, Prod.mk.injEq] at hF
    obtain ⟨F1, F2⟩ := hF
    have hoff : ∀ i, i ≠ p → c.1.2 i = c'.1.2 i := fun i hi => congrFun F2 ⟨i, hi⟩
    have r1 := rel c hc.1 hc.2
    have r2 := rel c' hc'.1 hc'.2
    have r3 : ∑ t, W (e t).1 * (sl c.1 t - sl c'.1 t) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]; rw [r1, r2, sub_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)] at r3
    · rw [Fintype.sum_bool] at r3
      simp only [sl, if_true, Bool.false_eq_true, if_false, wX, wY] at r3
      rw [F1] at r3
      have r4 : (W (e (p, true)).1 - W (e (p, false)).1) * (c.1.2 p - c'.1.2 p) = 0 := by
        linear_combination r3
      have r5 := (mul_eq_zero.1 r4).resolve_left (sub_ne_zero.2 W3)
      have r6 : c.1 = c'.1 := by
        refine Prod.ext F1 (funext fun i => ?_)
        by_cases hi : i = p
        · rw [hi]; exact sub_eq_zero.1 r5
        · exact hoff i hi
      refine Prod.ext r6 (wit_ext hk _ _ (funext fun s => ?_))
      obtain ⟨t, rfl⟩ := ebij.2 s
      have q1 := hE c hc.1 t
      have q2 := hE c' hc'.1 t
      rw [hc.2] at q1; rw [hc'.2] at q2
      rw [← q1, ← q2, r6]
    · intro i _ hi
      refine Finset.sum_eq_zero fun b _ => ?_
      have : sl c.1 (i, b) = sl c'.1 (i, b) := by
        unfold sl wX wY
        simp only
        rw [F1, hoff i hi]
      rw [this, sub_self, mul_zero]

def cc (t : Bool) : Fin 4 → ℤ := if t then ![2,-2,-1,1] else ![3,-1,-1,-1]

def rl {N : ℕ} (t : Bool) (v : Fin 4 → ZMod N) : Prop := ∑ i, ((cc t i : ℤ) : ZMod N) * v i = 0

def cn {N : ℕ} (t : Bool) (v : Fin 4 → ZMod N) : Prop :=
  if t then (v 0).val < (v 1).val else (v 1).val < (v 2).val ∧ (v 2).val < (v 3).val

def Stb (t : Bool) : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter (fun π => (∀ x, cc t (π x) = cc t x) ∨ (∀ x, cc t (π x) = - cc t x))

theorem Stb_card : (Stb true).card = 2 ∧ (Stb false).card = 6 := by decide +kernel

open Classical in
noncomputable def Jt (N : ℕ) [NeZero N] (t : Bool) : Finset (Fin 4 → ZMod N) :=
  Finset.univ.filter (fun v => Function.Injective v ∧ rl t v ∧ cn t v)

theorem mem_Jt {N : ℕ} [NeZero N] (t : Bool) (v : Fin 4 → ZMod N) : v ∈ Jt N t ↔ (Function.Injective v ∧ rl t v ∧ cn t v) := by
  unfold Jt; simp

theorem zcast_ne {N : ℕ} (hN : 100 < N) (z : ℤ) (h0 : z ≠ 0) (h : |z| ≤ 100) : (z : ZMod N) ≠ 0 := by
  intro hz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  exact h0 (Int.eq_zero_of_abs_lt_dvd hz (by have : (100:ℤ) < N := by exact_mod_cast hN
                                             linarith))

theorem two_eqZ {N : ℕ} [Fact N.Prime] (hN : 100 < N) (c c' : Fin 4 → ℤ)
    (hM : ∃ i j, c i * c' j - c j * c' i ≠ 0 ∧ |c i * c' j - c j * c' i| ≤ 100)
    (s : Finset (Fin 4 → ZMod N)) (hs : ∀ v ∈ s, ∑ i, ((c i : ℤ) : ZMod N) * v i = 0 ∧ ∑ i, ((c' i : ℤ) : ZMod N) * v i = 0) :
    s.card ≤ N^2 := by
  obtain ⟨i, j, h1, h2⟩ := hM
  have hij : i ≠ j := by rintro rfl; exact h1 (by ring)
  have hm := zcast_ne hN _ h1 h2
  push_cast at hm
  have hc : Fintype.card {x : Fin 4 // x ≠ i ∧ x ≠ j} = 2 := by
    clear hm h1 h2; revert i j; decide
  have hcard : (Finset.univ : Finset ({x : Fin 4 // x ≠ i ∧ x ≠ j} → ZMod N)).card = N^2 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, hc]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun v x => v x.1) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  intro v hv v' hv' h
  have hoff : ∀ x, x ≠ i ∧ x ≠ j → v x = v' x := fun x hx => congrFun h ⟨x, hx⟩
  have key : ∀ d : Fin 4 → ℤ, ∑ i, ((d i : ℤ) : ZMod N) * v i = 0 → ∑ i, ((d i : ℤ) : ZMod N) * v' i = 0 →
      ((d i : ℤ) : ZMod N) * (v i - v' i) + ((d j : ℤ) : ZMod N) * (v j - v' j) = 0 := by
    intro d a1 a2
    rw [← Fintype.sum_eq_add (f := fun x => ((d x : ℤ) : ZMod N) * (v x - v' x)) i j hij (by
      intro x hx; rw [hoff x hx, sub_self, mul_zero])]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [a1, a2, sub_zero]
  have k1 := key c (hs v hv).1 (hs v' hv').1
  have k2 := key c' (hs v hv).2 (hs v' hv').2
  have k3 : (((c i : ℤ) : ZMod N) * ((c' j : ℤ) : ZMod N) - ((c j : ℤ) : ZMod N) * ((c' i : ℤ) : ZMod N)) * (v i - v' i) = 0 := by
    linear_combination ((c' j : ℤ) : ZMod N) * k1 - ((c j : ℤ) : ZMod N) * k2
  have k4 : (((c i : ℤ) : ZMod N) * ((c' j : ℤ) : ZMod N) - ((c j : ℤ) : ZMod N) * ((c' i : ℤ) : ZMod N)) * (v j - v' j) = 0 := by
    linear_combination ((c i : ℤ) : ZMod N) * k2 - ((c' i : ℤ) : ZMod N) * k1
  funext x
  by_cases hx : x = i
  · rw [hx]; exact sub_eq_zero.1 ((mul_eq_zero.1 k3).resolve_left hm)
  · by_cases hx' : x = j
    · rw [hx']; exact sub_eq_zero.1 ((mul_eq_zero.1 k4).resolve_left hm)
    · exact hoff x ⟨hx, hx'⟩

theorem rl_true {N : ℕ} (v : Fin 4 → ZMod N) : rl true v ↔ 2 * v 0 - 2 * v 1 - v 2 + v 3 = 0 := by
  unfold rl cc
  simp only [if_true, Fin.sum_univ_four]
  simp
  constructor <;> intro h <;> linear_combination h

theorem rl_false {N : ℕ} (v : Fin 4 → ZMod N) : rl false v ↔ 3 * v 0 - v 1 - v 2 - v 3 = 0 := by
  unfold rl cc
  simp only [Fin.sum_univ_four]
  simp
  constructor <;> intro h <;> linear_combination h

theorem rl_perm {N : ℕ} (t : Bool) (v : Fin 4 → ZMod N) (π : Equiv.Perm (Fin 4)) (hπ : π ∈ Stb t) (h : rl t v) :
    rl t (v ∘ π) := by
  unfold rl at h ⊢
  have h' : ∑ i, ((cc t (π i) : ℤ) : ZMod N) * v (π i) = 0 := by
    rw [Equiv.sum_comp π (fun i => ((cc t i : ℤ) : ZMod N) * v i)]; exact h
  rcases (Finset.mem_filter.1 hπ).2 with h1 | h1
  · simp only [h1] at h'
    exact h'
  · simp only [h1, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at h'
    exact h'

open Classical in
theorem sol_card {N : ℕ} [Fact N.Prime] (t : Bool) : (Finset.univ.filter (fun v : Fin 4 → ZMod N => rl t v)).card = N^3 := by
  have hc : (Finset.univ : Finset (ZMod N × ZMod N × ZMod N)).card = N^3 := by
    simp [Finset.card_univ, ZMod.card]; ring
  rw [← hc]
  symm
  refine Finset.card_nbij' (fun p => ![p.1, p.2.1, p.2.2, if t then p.2.2 + 2 * p.2.1 - 2 * p.1 else 3 * p.1 - p.2.1 - p.2.2])
    (fun v => (v 0, v 1, v 2)) ?_ ?_ ?_ ?_
  · intro p _
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases t
    · rw [rl_false]; simp
    · rw [rl_true]; simp; ring
  · intro v _; exact Finset.mem_coe.2 (Finset.mem_univ _)
  · intro p _; simp
  · intro v hv
    have hv := (Finset.mem_filter.1 hv).2
    funext x
    cases t
    · rw [rl_false] at hv
      fin_cases x <;> simp
      linear_combination hv
    · rw [rl_true] at hv
      fin_cases x <;> simp
      linear_combination -hv

theorem cn_surj {N : ℕ} [NeZero N] (t : Bool) (v : Fin 4 → ZMod N) (hv : Function.Injective v) :
    ∃ ρ ∈ Stb t, cn t (v ∘ ρ) := by
  have hne : ∀ i j, i ≠ j → (v i).val ≠ (v j).val := fun i j hij h => hij (hv (ZMod.val_injective N h))
  cases t
  · have h1 := hne 1 2 (by decide)
    have h2 := hne 1 3 (by decide)
    have h3 := hne 2 3 (by decide)
    have : ((v 1).val < (v 2).val ∧ (v 2).val < (v 3).val) ∨ ((v 1).val < (v 3).val ∧ (v 3).val < (v 2).val) ∨
      ((v 2).val < (v 1).val ∧ (v 1).val < (v 3).val) ∨ ((v 2).val < (v 3).val ∧ (v 3).val < (v 1).val) ∨
      ((v 3).val < (v 1).val ∧ (v 1).val < (v 2).val) ∨ ((v 3).val < (v 2).val ∧ (v 2).val < (v 1).val) := by omega
    have g : ∀ a b c : Fin 4, (∃ ρ ∈ Stb false, ρ 1 = a ∧ ρ 2 = b ∧ ρ 3 = c) → ((v a).val < (v b).val ∧ (v b).val < (v c).val) →
        ∃ ρ ∈ Stb false, cn false (v ∘ ρ) := by
      rintro a b c ⟨ρ, h, rfl, rfl, rfl⟩ h'
      exact ⟨ρ, h, by simpa [cn] using h'⟩
    rcases this with h | h | h | h | h | h
    · exact g 1 2 3 (by decide +kernel) h
    · exact g 1 3 2 (by decide +kernel) h
    · exact g 2 1 3 (by decide +kernel) h
    · exact g 2 3 1 (by decide +kernel) h
    · exact g 3 1 2 (by decide +kernel) h
    · exact g 3 2 1 (by decide +kernel) h
  · have g : ∀ a b : Fin 4, (∃ ρ ∈ Stb true, ρ 0 = a ∧ ρ 1 = b) → ((v a).val < (v b).val) →
        ∃ ρ ∈ Stb true, cn true (v ∘ ρ) := by
      rintro a b ⟨ρ, h, rfl, rfl⟩ h'
      exact ⟨ρ, h, by simpa [cn] using h'⟩
    rcases lt_or_gt_of_ne (hne 0 1 (by decide)) with h | h
    · exact g 0 1 (by decide +kernel) h
    · exact g 1 0 (by decide +kernel) h

theorem cn_rigid {N : ℕ} (t : Bool) (v : Fin 4 → ZMod N) (ρ : Equiv.Perm (Fin 4)) (hρ : ρ ∈ Stb t)
    (h1 : cn t v) (h2 : cn t (v ∘ ρ)) : ρ = 1 := by
  cases t
  · have h : ∀ ρ ∈ Stb false, ρ = 1 ∨ (ρ 1 = 1 ∧ ρ 2 = 3 ∧ ρ 3 = 2) ∨ (ρ 1 = 2 ∧ ρ 2 = 1 ∧ ρ 3 = 3) ∨
        (ρ 1 = 2 ∧ ρ 2 = 3 ∧ ρ 3 = 1) ∨ (ρ 1 = 3 ∧ ρ 2 = 1 ∧ ρ 3 = 2) ∨ (ρ 1 = 3 ∧ ρ 2 = 2 ∧ ρ 3 = 1) := by decide +kernel
    simp only [cn, Function.comp, Bool.false_eq_true, if_false] at h1 h2
    rcases h ρ hρ with h | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact h
    all_goals (rw [a, b, c] at h2; omega)
  · have h : ∀ ρ ∈ Stb true, ρ = 1 ∨ (ρ 0 = 1 ∧ ρ 1 = 0) := by decide +kernel
    simp only [cn, Function.comp, if_true] at h1 h2
    rcases h ρ hρ with h | ⟨a, b⟩
    · exact h
    · rw [a, b] at h2; omega

theorem Stb_mul (t : Bool) : ∀ π ∈ Stb t, ∀ ρ ∈ Stb t, π * ρ⁻¹ ∈ Stb t := by
  revert t; decide +kernel

theorem Stb_inv (t : Bool) : ∀ ρ ∈ Stb t, ρ⁻¹ ∈ Stb t := by
  intro ρ hρ
  have := Stb_mul t 1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl fun x => rfl⟩) ρ hρ
  simpa using this

open Classical in
theorem Jt_card {N : ℕ} [Fact N.Prime] (t : Bool) : (Stb t).card * (Jt N t).card =
    (Finset.univ.filter (fun v : Fin 4 → ZMod N => Function.Injective v ∧ rl t v)).card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij (fun p => p.2 ∘ p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [mem_Jt] at h2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.1.comp p.1.injective, rl_perm t _ _ h1 h2.2.1⟩
  · rintro ⟨π, v⟩ hp ⟨π', v'⟩ hp' h
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    obtain ⟨h1', h2'⟩ := Finset.mem_product.1 hp'
    simp only at h h1 h2 h1' h2'
    rw [mem_Jt] at h2 h2'
    have e : v' = v ∘ (π * π'⁻¹ : Equiv.Perm (Fin 4)) := by
      funext x
      have := congrFun h (π'⁻¹ x)
      have hx : π' (π'⁻¹ x) = x := by simp
      simp only [Function.comp] at this
      rw [hx] at this
      simp only [Function.comp, Equiv.Perm.mul_apply]
      exact this.symm
    have e2 := cn_rigid t v _ (Stb_mul t π h1 π' h1') h2.2.2 (e ▸ h2'.2.2)
    rw [e2] at e
    have e3 : π = π' := mul_inv_eq_one.1 e2
    rw [e3, e]; rfl
  · intro v hv
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hv
    obtain ⟨ρ, h3, h4⟩ := cn_surj t v h1
    refine ⟨(ρ⁻¹, v ∘ ρ), Finset.mem_coe.2 (Finset.mem_product.2 ⟨Stb_inv t _ h3, ?_⟩), ?_⟩
    · rw [mem_Jt]; exact ⟨h1.comp ρ.injective, rl_perm t _ _ h3 h2, h4⟩
    · funext x; simp

theorem minor_e : ∀ t : Bool, ∀ i j : Fin 4, i ≠ j → ∃ i' j' : Fin 4,
    (cc t i' * (if j' = i then 1 else if j' = j then -1 else 0) - cc t j' * (if i' = i then 1 else if i' = j then -1 else 0) ≠ 0 ∧
    |cc t i' * (if j' = i then 1 else if j' = j then -1 else 0) - cc t j' * (if i' = i then 1 else if i' = j then -1 else 0)| ≤ 100) := by
  decide +kernel

open Classical in
theorem solinj_card {N : ℕ} [Fact N.Prime] (hN : 100 < N) (t : Bool) :
    N^3 ≤ (Finset.univ.filter (fun v : Fin 4 → ZMod N => Function.Injective v ∧ rl t v)).card + 16 * N^2 ∧
    (Finset.univ.filter (fun v : Fin 4 → ZMod N => Function.Injective v ∧ rl t v)).card ≤ N^3 := by
  constructor
  · rw [← sol_card (N := N) t]
    have h1 : (Finset.univ.filter (fun v : Fin 4 → ZMod N => rl t v)) ⊆
        (Finset.univ.filter (fun v : Fin 4 → ZMod N => Function.Injective v ∧ rl t v)) ∪
        (Finset.univ : Finset (Fin 4 × Fin 4)).biUnion (fun p => Finset.univ.filter (fun v : Fin 4 → ZMod N => p.1 ≠ p.2 ∧ v p.1 = v p.2 ∧ rl t v)) := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      by_cases h : Function.Injective v
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hv⟩)
      · refine Finset.mem_union_right _ ?_
        unfold Function.Injective at h
        push Not at h
        obtain ⟨i, j, h1, h2⟩ := h
        exact Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h1, hv⟩⟩
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (N^2) ?_).trans (by simp)
    rintro ⟨i, j⟩ _
    by_cases hij : i = j
    · simp [hij]
    · refine two_eqZ hN (cc t) (fun x => if x = i then 1 else if x = j then -1 else 0) (minor_e t i j hij) _ ?_
      intro v hv
      obtain ⟨_, _, h2, h3⟩ := Finset.mem_filter.1 hv
      refine ⟨h3, ?_⟩
      simp only at h2
      rw [Fintype.sum_eq_add i j hij (by
        intro x hx; rw [if_neg hx.1, if_neg hx.2]; simp)]
      simp [Ne.symm hij, h2]
  · rw [← sol_card (N := N) t]
    exact Finset.card_le_card (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2.2⟩)

theorem minor_pp : ∀ t t' : Bool, ∀ π : Equiv.Perm (Fin 4), (∃ i j : Fin 4,
    (cc t i * cc t' (π j) - cc t j * cc t' (π i) ≠ 0 ∧ |cc t i * cc t' (π j) - cc t j * cc t' (π i)| ≤ 100)) ∨
    (t = t' ∧ π ∈ Stb t) := by decide +kernel

def PE : Fin 10 → Fin 4 × Fin 4 := ![(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]
def EE (e : Fin 10) (x : Fin 4) : ℤ := (if (PE e).1 = x then 1 else 0) + (if (PE e).2 = x then 1 else 0)
def RW (e0 e1 e2 : Fin 10) (x : Fin 4) : ℤ := EE e0 x - 2 * EE e1 x + EE e2 x
theorem chk : ∀ e0 e1 e2 e3 : Fin 10, e0 ≠ e1 → e0 ≠ e2 → e0 ≠ e3 → e1 ≠ e2 → e1 ≠ e3 → e2 ≠ e3 →
    (∀ x, 0 < EE e0 x + EE e1 x + EE e2 x + EE e3 x) →
    (∃ i j : Fin 4, (RW e0 e1 e2 i * RW e1 e2 e3 j - RW e0 e1 e2 j * RW e1 e2 e3 i ≠ 0 ∧
      |RW e0 e1 e2 i * RW e1 e2 e3 j - RW e0 e1 e2 j * RW e1 e2 e3 i| ≤ 100)) ∨
    ∃ t : Bool, ∃ π : Equiv.Perm (Fin 4), (∀ x, RW e0 e1 e2 x = cc t (π x)) ∨ (∀ x, RW e0 e1 e2 x = - cc t (π x)) ∨
      (∀ x, RW e1 e2 e3 x = cc t (π x)) ∨ (∀ x, RW e1 e2 e3 x = - cc t (π x)) := by
  decide +kernel
theorem EI_ex : ∀ a b : Fin 4, ∃ e : Fin 10, ∀ x, EE e x = (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
  decide +kernel

theorem EE_nonneg (e : Fin 10) (x : Fin 4) : 0 ≤ EE e x := by
  unfold EE; split_ifs <;> norm_num

theorem RW_sum {N : ℕ} (u : Fin 4 → ZMod N) (e0 e1 e2 : Fin 10) : ∑ x, ((RW e0 e1 e2 x : ℤ) : ZMod N) * u x =
    ∑ x, ((EE e0 x : ℤ) : ZMod N) * u x - 2 * ∑ x, ((EE e1 x : ℤ) : ZMod N) * u x + ∑ x, ((EE e2 x : ℤ) : ZMod N) * u x := by
  unfold RW
  simp only [Fin.sum_univ_four]
  push_cast; ring

theorem image_comp_perm {β : Type*} [DecidableEq β] (u : Fin 4 → β) (ρ : Equiv.Perm (Fin 4)) :
    Finset.univ.image (u ∘ ρ) = Finset.univ.image u := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨ρ x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨ρ.symm x, by simp⟩

theorem perm_to_J {N : ℕ} [Fact N.Prime] (t : Bool) (π : Equiv.Perm (Fin 4)) (u : Fin 4 → ZMod N) (hu : Function.Injective u)
    (h : ∑ x, ((cc t (π x) : ℤ) : ZMod N) * u x = 0) : ∃ v ∈ Jt N t, Finset.univ.image v = Finset.univ.image u := by
  have h1 : rl t (u ∘ (π⁻¹ : Equiv.Perm (Fin 4))) := by
    unfold rl
    rw [← Equiv.sum_comp π, ← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have h2 : Function.Injective (u ∘ (π⁻¹ : Equiv.Perm (Fin 4))) := hu.comp (Equiv.injective _)
  obtain ⟨ρ, h3, h4⟩ := cn_surj t _ h2
  refine ⟨_, (mem_Jt t _).2 ⟨h2.comp ρ.injective, rl_perm t _ _ h3 h1, h4⟩, ?_⟩
  rw [image_comp_perm, image_comp_perm]

def CF : ℕ := Fintype.card (Fin 4 × Bool → Fin 4)

theorem k4_class {N : ℕ} [Fact N.Prime] (hN : 100 < N) (s : Finset (Wit N 4))
    (hs : ∀ w ∈ s, w.1.2 ≠ 0 ∧ (wS w).card = 4 ∧ ¬ ∃ t, ∃ v ∈ Jt N t, Finset.univ.image v = wS w) :
    s.card ≤ CF * N^2 := by
  classical
  have hv : ∀ w : Wit N 4, ∃ v : Fin 4 → ZMod N, ∃ f : Fin 4 × Bool → Fin 4, w ∈ s →
      Function.Injective v ∧ Finset.univ.image v = wS w ∧ ∀ p, v (f p) = sl w p := by
    intro w
    by_cases hw : w ∈ s
    · let eq := Finset.equivFinOfCardEq (hs w hw).2.1
      refine ⟨fun i => (eq.symm i).1, fun p => eq ⟨sl w p, (mem_wS _ _).2 ⟨p, rfl⟩⟩, fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro i j h
        exact eq.symm.injective (Subtype.ext h)
      · ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (eq.symm i).2
        · intro hy; exact ⟨eq ⟨y, hy⟩, by simp⟩
      · intro p; simp
    · exact ⟨fun _ => 0, fun _ => 0, fun h => absurd h hw⟩
  choose v f hvf using hv
  choose EI hEI using EI_ex
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  have : CF * N ^ 2 = ∑ P : Fin 4 × Bool → Fin 4, N^2 := by
    rw [Finset.sum_const, Finset.card_univ, CF, smul_eq_mul]
  rw [this]
  refine Finset.sum_le_sum fun f0 _ => ?_
  rcases (s.filter (fun w => f w = f0)).eq_empty_or_nonempty with h | ⟨w0, hw0⟩
  · rw [h, Finset.card_empty]; exact Nat.zero_le _
  · let ed : Fin 4 → Fin 10 := fun i => EI (f0 (i, true)) (f0 (i, false))
    have hsum : ∀ w ∈ s, f w = f0 → ∀ i, ∑ x, ((EE (ed i) x : ℤ) : ZMod N) * v w x = w.1.1 + (i.val : ZMod N) * w.1.2 := by
      intro w hw hf i
      have h1 := (hvf w hw).2.2 (i, true)
      have h2 := (hvf w hw).2.2 (i, false)
      rw [hf] at h1 h2
      simp only [sl, if_true, Bool.false_eq_true, if_false] at h1 h2
      rw [← wXY, ← h1, ← h2]
      simp only [ed, hEI, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.mem_filter] at hw0
    obtain ⟨g1, g2, g3⟩ := hs w0 hw0.1
    obtain ⟨u1, u2, u3⟩ := hvf w0 hw0.1
    have hs0 := hsum w0 hw0.1 hw0.2
    have hne : ∀ i j, i ≠ j → ed i ≠ ed j := by
      intro i j hij h
      apply hij
      apply ap_inj (N := N) (by omega) w0.1.1 w0.1.2 g1
      rw [← hs0, ← hs0, h]
    have hcov : ∀ x, 0 < EE (ed 0) x + EE (ed 1) x + EE (ed 2) x + EE (ed 3) x := by
      intro x
      have : v w0 x ∈ wS w0 := by rw [← u2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨⟨i, b⟩, hp⟩ := (mem_wS _ _).1 this
      rw [← u3, hw0.2] at hp
      have hp := u1 hp
      have h1 : 0 < EE (ed i) x := by
        simp only [ed, hEI]
        cases b <;> simp only [hp, if_true] <;> split_ifs <;> norm_num
      have n0 := EE_nonneg (ed 0) x
      have n1 := EE_nonneg (ed 1) x
      have n2 := EE_nonneg (ed 2) x
      have n3 := EE_nonneg (ed 3) x
      have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases h4 i with h | h | h | h <;> rw [h] at h1 <;> linarith
    have hrel : ∀ w ∈ s, f w = f0 → ∑ x, ((RW (ed 0) (ed 1) (ed 2) x : ℤ) : ZMod N) * v w x = 0 ∧
        ∑ x, ((RW (ed 1) (ed 2) (ed 3) x : ℤ) : ZMod N) * v w x = 0 := by
      intro w hw hf
      have h1 := hsum w hw hf
      rw [RW_sum, RW_sum, h1, h1, h1, h1]
      have z0 : ((0 : Fin 4).val : ZMod N) = 0 := by simp
      have z1 : ((1 : Fin 4).val : ZMod N) = 1 := by simp
      have z2 : ((2 : Fin 4).val : ZMod N) = 2 := by
        have : (2 : Fin 4).val = 2 := rfl
        rw [this]; norm_num
      have z3 : ((3 : Fin 4).val : ZMod N) = 3 := by
        have : (3 : Fin 4).val = 3 := rfl
        rw [this]; norm_num
      rw [z0, z1, z2, z3]
      constructor <;> ring
    rcases chk (ed 0) (ed 1) (ed 2) (ed 3) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) hcov with hM | ⟨t, π, hπ⟩
    · have hinj : Set.InjOn v (s.filter (fun w => f w = f0)) := by
        intro w hw w' hw' h
        rw [Finset.mem_coe, Finset.mem_filter] at hw hw'
        apply wit_ext (le_refl 4)
        funext p
        rw [← (hvf w hw.1).2.2, ← (hvf w' hw'.1).2.2, hw.2, hw'.2, h]
      rw [← Finset.card_image_of_injOn hinj]
      refine two_eqZ hN _ _ hM _ ?_
      intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
      rw [Finset.mem_filter] at hw
      exact hrel w hw.1 hw.2
    · exfalso
      apply g3
      obtain ⟨r1, r2⟩ := hrel w0 hw0.1 hw0.2
      rw [← u2]
      refine ⟨t, perm_to_J t π (v w0) u1 ?_⟩
      rcases hπ with h | h | h | h
      · simp only [h] at r1; exact r1
      · simp only [h, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at r1; exact r1
      · simp only [h] at r2; exact r2
      · simp only [h, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at r2; exact r2

theorem im4 {β : Type*} [DecidableEq β] (u : Fin 4 → β) : Finset.univ.image u = {u 0, u 1, u 2, u 3} := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    fin_cases x <;> simp
  · rintro (h | h | h | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩

theorem k4_conv {N : ℕ} [Fact N.Prime] (t : Bool) (v : Fin 4 → ZMod N) (hv : v ∈ Jt N t) :
    ∃ w : Wit N 4, w.1.2 ≠ 0 ∧ wS w = Finset.univ.image v := by
  obtain ⟨h1, h2, _⟩ := (mem_Jt t v).1 hv
  have hd : v 0 - v 1 ≠ 0 := by
    intro h; exact absurd (h1 (sub_eq_zero.1 h)) (by decide)
  cases t
  · rw [rl_false] at h2
    refine ⟨((2 * v 1, v 0 - v 1), ![v 1, v 1, v 0, v 2]), hd, ?_⟩
    have y0 : wY (N := N) (k := 4) ((2 * v 1, v 0 - v 1), ![v 1, v 1, v 0, v 2]) 0 = v 1 := by
      simp [wY]; ring
    have y1 : wY (N := N) (k := 4) ((2 * v 1, v 0 - v 1), ![v 1, v 1, v 0, v 2]) 1 = v 0 := by
      simp [wY]; ring
    have y2 : wY (N := N) (k := 4) ((2 * v 1, v 0 - v 1), ![v 1, v 1, v 0, v 2]) 2 = v 0 := by
      simp [wY]; ring
    have y3 : wY (N := N) (k := 4) ((2 * v 1, v 0 - v 1), ![v 1, v 1, v 0, v 2]) 3 = v 3 := by
      simp [wY]; linear_combination h2
    unfold wS
    rw [im4, im4, im4, y0, y1, y2, y3]
    ext y
    simp [wX]
    tauto
  · rw [rl_true] at h2
    refine ⟨((v 1 + v 3, v 0 - v 1), ![v 1, v 0, v 1, v 0]), hd, ?_⟩
    have y0 : wY (N := N) (k := 4) ((v 1 + v 3, v 0 - v 1), ![v 1, v 0, v 1, v 0]) 0 = v 3 := by
      simp [wY]
    have y1 : wY (N := N) (k := 4) ((v 1 + v 3, v 0 - v 1), ![v 1, v 0, v 1, v 0]) 1 = v 3 := by
      simp [wY]; try ring
    have y2 : wY (N := N) (k := 4) ((v 1 + v 3, v 0 - v 1), ![v 1, v 0, v 1, v 0]) 2 = v 2 := by
      simp [wY]; linear_combination h2
    have y3 : wY (N := N) (k := 4) ((v 1 + v 3, v 0 - v 1), ![v 1, v 0, v 1, v 0]) 3 = v 2 := by
      simp [wY]; linear_combination h2
    unfold wS
    rw [im4, im4, im4, y0, y1, y2, y3]
    ext y
    simp [wX]
    tauto

def CG : ℕ := Fintype.card (Equiv.Perm (Fin 4) × Bool × Bool)

theorem perm_of_image {β : Type*} [DecidableEq β] (v v' : Fin 4 → β) (h' : Function.Injective v')
    (h : Finset.univ.image v = Finset.univ.image v') : ∃ π : Equiv.Perm (Fin 4), v' = v ∘ π := by
  have h1 : ∀ i, ∃ j, v j = v' i := by
    intro i
    have : v' i ∈ Finset.univ.image v := by rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simpa using this
  choose g hg using h1
  have hgi : Function.Injective g := by
    intro i j hij; apply h'; rw [← hg, ← hg, hij]
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hgi), by funext i; simp [hg]⟩

theorem coll4 {N : ℕ} [Fact N.Prime] (hN : 100 < N) (C : Finset ((Fin 4 → ZMod N) × (Fin 4 → ZMod N)))
    (hC : ∀ p ∈ C, (∃ t, p.1 ∈ Jt N t) ∧ (∃ t, p.2 ∈ Jt N t) ∧ p.1 ≠ p.2 ∧ Finset.univ.image p.1 = Finset.univ.image p.2) :
    C.card ≤ CG * N^2 := by
  classical
  have hE : ∀ p : (Fin 4 → ZMod N) × (Fin 4 → ZMod N), ∃ e : Equiv.Perm (Fin 4) × Bool × Bool, p ∈ C →
      p.2 = p.1 ∘ e.1 ∧ p.1 ∈ Jt N e.2.1 ∧ p.2 ∈ Jt N e.2.2 := by
    intro p
    by_cases hp : p ∈ C
    · obtain ⟨⟨t, h1⟩, ⟨t', h2⟩, _, h3⟩ := hC p hp
      obtain ⟨π, hπ⟩ := perm_of_image p.1 p.2 ((mem_Jt _ _).1 h2).1 h3
      exact ⟨(π, t, t'), fun _ => ⟨hπ, h1, h2⟩⟩
    · exact ⟨(1, true, true), fun h => absurd h hp⟩
  choose E hE using hE
  rw [Finset.card_eq_sum_card_fiberwise (f := E) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  have : CG * N ^ 2 = ∑ P : Equiv.Perm (Fin 4) × Bool × Bool, N^2 := by
    rw [Finset.sum_const, Finset.card_univ, CG, smul_eq_mul]
  rw [this]
  refine Finset.sum_le_sum fun e _ => ?_
  rcases (C.filter (fun w => E w = e)).eq_empty_or_nonempty with h | ⟨p0, hp0⟩
  · rw [h, Finset.card_empty]; exact Nat.zero_le _
  · obtain ⟨π, t, t'⟩ := e
    rcases minor_pp t t' π⁻¹ with hM | ⟨rfl, h2⟩
    · have hinj : Set.InjOn Prod.fst (C.filter (fun w => E w = (π, t, t')) : Set ((Fin 4 → ZMod N) × (Fin 4 → ZMod N))) := by
        intro p hp p' hp' h
        rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
        refine Prod.ext h ?_
        rw [(hE p hp.1).1, (hE p' hp'.1).1, hp.2, hp'.2, h]
      rw [← Finset.card_image_of_injOn hinj]
      refine two_eqZ hN (cc t) (fun x => cc t' (π⁻¹ x)) hM _ ?_
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
      rw [Finset.mem_filter] at hp
      obtain ⟨a1, a2, a3⟩ := hE p hp.1
      rw [hp.2] at a1 a2 a3
      refine ⟨((mem_Jt _ _).1 a2).2.1, ?_⟩
      have := ((mem_Jt _ _).1 a3).2.1
      unfold rl at this
      rw [← this, ← Equiv.sum_comp π]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [a1]; simp
    · exfalso
      rw [Finset.mem_filter] at hp0
      obtain ⟨a1, a2, a3⟩ := hE p0 hp0.1
      rw [hp0.2] at a1 a2 a3
      simp only at a1 a2 a3
      have h3 := Stb_inv t _ h2
      rw [inv_inv] at h3
      have h4 := cn_rigid t p0.1 π h3 ((mem_Jt _ _).1 a2).2.2 (a1 ▸ ((mem_Jt _ _).1 a3).2.2)
      apply (hC p0 hp0.1).2.2.1
      rw [a1, h4]; rfl

theorem Jt_inter {N : ℕ} [Fact N.Prime] (hN : 100 < N) (s : Finset (Fin 4 → ZMod N))
    (hs : ∀ v ∈ s, v ∈ Jt N true ∧ v ∈ Jt N false) : s.card ≤ N^2 := by
  rcases minor_pp true false 1 with h | h
  · refine two_eqZ hN _ _ h s fun v hv => ?_
    exact ⟨((mem_Jt _ _).1 (hs v hv).1).2.1, ((mem_Jt _ _).1 (hs v hv).2).2.1⟩
  · exact absurd h.1 (by decide)

theorem expcnt : ∀ r : Fin 4, ∀ D : Finset (Fin 4), r ∉ D →
    (∑ i, (if i = r then 0 else if i ∈ D then 1 else 0)) = D.card ∧
    (∑ i, (if i = r then 0 else if i ∈ D then 0 else 1)) = 3 - D.card := by decide +kernel

theorem cntJ {N : ℕ} [Fact N.Prime] (hN : 100 < N) (S : Finset (ZMod N)) (hS : S.card = 4) (t : Bool) (D : Finset (Fin 4))
    (hD : D.card < 4) (s : Finset (Fin 4 → ZMod N)) (hs : ∀ v ∈ s, rl t v ∧ ∀ i ∈ D, v i ∈ S) :
    s.card ≤ 4^4 * N^(3 - D.card) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, r ∉ D := by
    by_contra hc
    push Not at hc
    have : D = Finset.univ := Finset.eq_univ_iff_forall.2 hc
    rw [this] at hD
    simp at hD
  let T : Fin 4 → Finset (ZMod N) := fun i => if i = r then {0} else if i ∈ D then S else Finset.univ
  have h1 : (Fintype.piFinset T).card ≤ 4^4 * N^(3 - D.card) := by
    rw [Fintype.card_piFinset]
    have h2 : ∀ i, (T i).card = 4^(if i = r then 0 else if i ∈ D then 1 else 0) * N^(if i = r then 0 else if i ∈ D then 0 else 1) := by
      intro i
      simp only [T]
      split_ifs <;> simp [hS, ZMod.card]
    simp only [h2]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, (expcnt r D hr).1, (expcnt r D hr).2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine le_trans (Finset.card_le_card_of_injOn (fun v => Function.update v r 0) ?_ ?_) h1
  · intro v hv
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    by_cases hi : i = r
    · subst hi; simp [T]
    · simp only [T, if_neg hi, Function.update_of_ne hi]
      split_ifs with h
      · exact (hs v hv).2 i h
      · exact Finset.mem_univ _
  · intro v hv v' hv' h
    have hoff : ∀ i, i ≠ r → v i = v' i := by
      intro i hi
      have := congrFun h i
      simpa [Function.update_of_ne hi] using this
    have e1 := (hs v hv).1
    have e2 := (hs v' hv').1
    unfold rl at e1 e2
    have e3 : ∑ i, ((cc t i : ℤ) : ZMod N) * (v i - v' i) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]; rw [e1, e2, sub_zero]
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _) (by
      intro i _ hi; rw [hoff i hi, sub_self, mul_zero])] at e3
    have h0 : cc t r ≠ 0 ∧ |cc t r| ≤ 100 := by
      have hc0 : ∀ (t : Bool) (r : Fin 4), cc t r ≠ 0 ∧ |cc t r| ≤ 100 := by decide +kernel
      exact hc0 t r
    have e4 := (mul_eq_zero.1 e3).resolve_left (zcast_ne hN _ h0.1 h0.2)
    funext i
    by_cases hi : i = r
    · rw [hi]; exact sub_eq_zero.1 e4
    · exact hoff i hi

def CH : ℕ := Fintype.card (Bool × Finset (Fin 4)) * 4^4

theorem ovJ {N : ℕ} [Fact N.Prime] (hN : 100 < N) {q R : ℝ} (h0 : 0 ≤ q) (hR : 0 ≤ R) (S : Finset (ZMod N)) (hS : S.card = 4)
    (K : Finset (Fin 4 → ZMod N)) (hK : ∀ v ∈ K, (∃ t, v ∈ Jt N t) ∧ ¬ Disjoint S (Finset.univ.image v) ∧ S ≠ Finset.univ.image v)
    (hb : ∀ s, 0 < s → s < 4 → (N:ℝ)^(6-s) * q^(8-s) ≤ R) :
    (N:ℝ)^3 * ∑ v ∈ K, q ^ (S ∪ Finset.univ.image v).card ≤ CH * R := by
  classical
  have hE : ∀ v : Fin 4 → ZMod N, ∃ t, v ∈ K → v ∈ Jt N t := by
    intro v
    by_cases hv : v ∈ K
    · obtain ⟨t, ht⟩ := (hK v hv).1; exact ⟨t, fun _ => ht⟩
    · exact ⟨true, fun h => absurd h hv⟩
  choose τ hτ using hE
  let g : (Fin 4 → ZMod N) → Bool × Finset (Fin 4) := fun v => (τ v, Finset.univ.filter (fun i => v i ∈ S))
  rw [← Finset.sum_fiberwise_of_maps_to (s := K) (t := Finset.univ) (g := g) (fun _ _ => Finset.mem_univ _),
    Finset.mul_sum]
  have : ((CH : ℕ) : ℝ) * R = ∑ P : Bool × Finset (Fin 4), (4^4 : ℝ) * R := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    unfold CH
    generalize Fintype.card (Bool × Finset (Fin 4)) = c
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  rw [this]
  refine Finset.sum_le_sum fun P _ => ?_
  rcases (K.filter (fun w => g w = P)).eq_empty_or_nonempty with h | ⟨w0, hw0⟩
  · rw [h, Finset.sum_empty, mul_zero]; positivity
  · have key : ∀ v ∈ K.filter (fun v => g v = P), (S ∩ Finset.univ.image v).card = P.2.card ∧
        (S ∪ Finset.univ.image v).card = 8 - P.2.card ∧ (Finset.univ.image v).card = 4 := by
      intro v hv
      rw [Finset.mem_filter] at hv
      have hvi := ((mem_Jt _ _).1 (hτ v hv.1)).1
      have a0 : (Finset.univ.image v).card = 4 := by rw [Finset.card_image_of_injective _ hvi]; simp
      have a1 : S ∩ Finset.univ.image v = P.2.image v := by
        rw [← hv.2]
        ext y
        simp only [g, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, i, rfl⟩; exact ⟨i, h1, rfl⟩
        · rintro ⟨i, h1, rfl⟩; exact ⟨h1, i, rfl⟩
      have a3 : (S ∩ Finset.univ.image v).card = P.2.card := by rw [a1, Finset.card_image_of_injective _ hvi]
      have a2 := Finset.card_union_add_card_inter S (Finset.univ.image v)
      exact ⟨a3, by omega, a0⟩
    obtain ⟨k0, k1, k2⟩ := key w0 hw0
    rw [Finset.mem_filter] at hw0
    obtain ⟨b1, b2, b3⟩ := hK w0 hw0.1
    have d1 : 0 < P.2.card := by
      rw [← k0, Finset.card_pos, Finset.nonempty_iff_ne_empty]
      exact fun h => b2 (Finset.disjoint_iff_inter_eq_empty.2 h)
    have d2 : P.2.card < 4 := by
      by_contra hc
      apply b3
      have h1 : S ∩ Finset.univ.image w0 = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : S ∩ Finset.univ.image w0 = Finset.univ.image w0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← h1]; exact h2
    have c2 : (K.filter (fun v => g v = P)).card ≤ 4^4 * N^(3 - P.2.card) := by
      refine cntJ hN S hS P.1 P.2 d2 _ ?_
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [← hv.2]
      refine ⟨((mem_Jt _ _).1 (hτ v hv.1)).2.1, fun i hi => (Finset.mem_filter.1 hi).2⟩
    rw [Finset.sum_congr rfl (fun v hv => by rw [(key v hv).2.1]), Finset.sum_const, nsmul_eq_mul]
    have c3 : ((K.filter (fun v => g v = P)).card : ℝ) ≤ 4^4 * (N:ℝ)^(3 - P.2.card) := by exact_mod_cast c2
    have e6 : 6 - P.2.card = 3 + (3 - P.2.card) := by omega
    calc _ ≤ (N:ℝ)^3 * ((4^4 * (N:ℝ)^(3 - P.2.card)) * q ^ (8 - P.2.card)) := by gcongr
      _ = 4^4 * ((N:ℝ)^(6 - P.2.card) * q ^ (8 - P.2.card)) := by rw [e6, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb _ d1 d2) (by positivity)

theorem exp_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    intro a b ha hab
    have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b-a)) := by rw [← Real.exp_add]; ring_nf
    have h3 := Real.add_one_le_exp (-(b-a))
    have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 := Real.exp_pos (-a)
    rw [h2]
    nlinarith
  rcases le_total a b with h | h
  · exact key a b ha h
  · rw [abs_sub_comm, abs_sub_comm a]; exact key b a hb h

theorem canon {N k : ℕ} [Fact N.Prime] (hN : 2 < N) (w : Wit N k) (hd : w.1.2 ≠ 0) (hc : (wS w).card = 2 * k) :
    ∃ w' ∈ Om N k, wS w' = wS w := by
  have h1 : ∃ w' : Wit N k, w'.1.2.val < (0 - w'.1.2).val ∧ wS w' = wS w := by
    rcases lt_trichotomy (w.1.2.val) ((0 - w.1.2).val) with h | h | h
    · exact ⟨w, h, rfl⟩
    · exfalso
      have h2 := ZMod.val_injective N h
      have h3 : (2 : ZMod N) * w.1.2 = 0 := by linear_combination h2
      exact (mul_ne_zero (two_ne hN) hd) h3
    · let w' : Wit N k := ((w.1.1 + ((k:ZMod N) - 1) * w.1.2, - w.1.2), fun i => w.2 (Fin.rev i))
      have e1 : ∀ i, wX w' i = wX w (Fin.rev i) := fun i => rfl
      have e2 : ∀ i, wY w' i = wY w (Fin.rev i) := by
        intro i
        have : (((Fin.rev i).val : ℕ) : ZMod N) = (k : ZMod N) - 1 - (i.val : ZMod N) := by
          rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring
        simp only [wY, this, w']; ring
      refine ⟨w', by simpa [w'] using h, ?_⟩
      ext u
      rw [mem_wS, mem_wS]
      constructor
      · rintro ⟨⟨i, b⟩, h⟩
        refine ⟨(Fin.rev i, b), ?_⟩
        rw [← h]; simp only [sl, e1, e2]
      · rintro ⟨⟨i, b⟩, h⟩
        refine ⟨(Fin.rev i, b), ?_⟩
        rw [← h]; simp only [sl, e1, e2, Fin.rev_rev]
  obtain ⟨w1, h2, h3⟩ := h1
  have h4 := sl_inj w1 (by rw [h3, hc])
  let w' : Wit N k := (w1.1, fun i => if (wX w1 i).val < (wY w1 i).val then wX w1 i else wY w1 i)
  have e1 : ∀ i, wX w' i = if (wX w1 i).val < (wY w1 i).val then wX w1 i else wY w1 i := fun i => rfl
  have e2 : ∀ i, wY w' i = if (wX w1 i).val < (wY w1 i).val then wY w1 i else wX w1 i := by
    intro i
    have h5 : wY w' i = w1.1.1 + (i.val : ZMod N) * w1.1.2 - wX w' i := rfl
    rw [h5, e1, ← wXY]
    split_ifs <;> ring
  have h6 : wS w' = wS w1 := by
    ext u
    rw [mem_wS, mem_wS]
    constructor
    · rintro ⟨⟨i, b⟩, h⟩
      by_cases hh : (wX w1 i).val < (wY w1 i).val
      · refine ⟨(i, b), ?_⟩
        rw [← h]; simp only [sl, e1, e2, if_pos hh]
      · refine ⟨(i, !b), ?_⟩
        rw [← h]; simp only [sl, e1, e2, if_neg hh]; cases b <;> rfl
    · rintro ⟨⟨i, b⟩, h⟩
      by_cases hh : (wX w1 i).val < (wY w1 i).val
      · refine ⟨(i, b), ?_⟩
        rw [← h]; simp only [sl, e1, e2, if_pos hh]
      · refine ⟨(i, !b), ?_⟩
        rw [← h]; simp only [sl, e1, e2, if_neg hh]; cases b <;> rfl
  refine ⟨w', ?_, by rw [h6, h3]⟩
  refine Finset.mem_filter.2 ⟨(mem_Om0 _).2 ⟨h2, ?_⟩, by rw [h6, h3, hc]⟩
  intro i
  rw [e1, e2]
  split_ifs with hh
  · exact hh
  · have : (wX w1 i).val ≠ (wY w1 i).val := by
      intro h
      have h7 := ZMod.val_injective N h
      have := @h4 (i, true) (i, false) (by simpa [sl] using h7)
      simp at this
    omega

theorem miss_eq {N k : ℕ} [Fact N.Prime] (hk : 4 ≤ k) (hkN : k ≤ N) (q : ℝ) :
    miss N k q = pr q (fun A : Finset (ZMod N) => ∀ w : Wit N k, w.1.2 ≠ 0 → ¬ wS w ⊆ A) := by
  classical
  have hP : ∀ A : Finset ℕ, hasProgression N k A ↔ ∃ w : Wit N k, w.1.2 ≠ 0 ∧ wS w ⊆ A.image (fun x : ℕ => (x : ZMod N)) := by
    intro A
    constructor
    · rintro ⟨a, d, hi, h⟩
      choose x hx y hy hxy using h
      refine ⟨((a, d), fun i => (x i : ZMod N)), ?_, ?_⟩
      · intro hd
        have hd : d = 0 := hd
        have := @hi ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [hd])
        simp at this
      · intro u hu
        obtain ⟨⟨i, b⟩, hp⟩ := (mem_wS _ _).1 hu
        cases b
        · rw [← hp]
          refine Finset.mem_image.2 ⟨y i, hy i, ?_⟩
          simp only [sl, wY, Bool.false_eq_true, if_false]
          rw [← hxy i]; ring
        · rw [← hp]
          exact Finset.mem_image.2 ⟨x i, hx i, rfl⟩
    · rintro ⟨w, hd, h⟩
      refine ⟨w.1.1, w.1.2, fun i j h => ap_inj hkN _ _ hd i j h, fun i => ?_⟩
      obtain ⟨x, hx, hx'⟩ := Finset.mem_image.1 (h (wX_mem w i))
      obtain ⟨y, hy, hy'⟩ := Finset.mem_image.1 (h (wY_mem w i))
      exact ⟨x, hx, y, hy, by rw [← wXY, ← hx', ← hy']⟩
  unfold miss pr
  refine Finset.sum_bij' (fun A _ => A.image (fun x : ℕ => (x : ZMod N))) (fun B _ => B.image ZMod.val) ?_ ?_ ?_ ?_ ?_
  · intro A _; exact Finset.mem_univ _
  · intro B _
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (ZMod.val_lt y)
  · intro A hA
    rw [Finset.mem_powerset] at hA
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := A)]
    refine Finset.image_congr fun x hx => ?_
    exact ZMod.val_cast_of_lt (Finset.mem_range.1 (hA hx))
  · intro B _
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := B)]
    refine Finset.image_congr fun x hx => ?_
    exact ZMod.natCast_zmod_val x
  · intro A hA
    rw [Finset.mem_powerset] at hA
    have hcard : (A.image (fun x : ℕ => (x : ZMod N))).card = A.card := by
      refine Finset.card_image_of_injOn fun x hx y hy h => ?_
      exact cast_inj_lt (Finset.mem_range.1 (hA hx)) (Finset.mem_range.1 (hA hy)) h
    simp only [hcard, ZMod.card]
    by_cases h : hasProgression N k A
    · rw [if_pos h, if_neg]
      obtain ⟨w, h1, h2⟩ := (hP A).1 h
      exact fun hh => hh w h1 h2
    · rw [if_neg h, if_pos]
      intro w h1 h2
      exact h ((hP A).2 ⟨w, h1, h2⟩)

noncomputable def JJ (N k : ℕ) [NeZero N] : Finset (Fin 4 → ZMod N) :=
  if k = 4 then Jt N true ∪ Jt N false else ∅

def SS (N k : ℕ) : Wit N k ⊕ (Fin 4 → ZMod N) → Finset (ZMod N)
  | Sum.inl w => wS w
  | Sum.inr v => Finset.univ.image v

noncomputable def II (N k : ℕ) [NeZero N] : Finset (Wit N k ⊕ (Fin 4 → ZMod N)) := (Om N k).disjSum (JJ N k)

theorem mem_JJ {N k : ℕ} [NeZero N] (v : Fin 4 → ZMod N) : v ∈ JJ N k ↔ k = 4 ∧ ∃ t, v ∈ Jt N t := by
  unfold JJ
  split_ifs with h
  · rw [Finset.mem_union]
    constructor
    · rintro (h1 | h1)
      · exact ⟨h, true, h1⟩
      · exact ⟨h, false, h1⟩
    · rintro ⟨_, t, h1⟩
      cases t
      · exact Or.inr h1
      · exact Or.inl h1
  · simp [h]

theorem JJ_img {N k : ℕ} [NeZero N] (v : Fin 4 → ZMod N) (hv : v ∈ JJ N k) : (Finset.univ.image v).card = 4 := by
  obtain ⟨_, t, h⟩ := (mem_JJ v).1 hv
  rw [Finset.card_image_of_injective _ ((mem_Jt _ _).1 h).1]; simp

theorem wS_le {N k : ℕ} (w : Wit N k) : (wS w).card ≤ 2 * k := by
  rw [wS_eq_image]
  refine Finset.card_image_le.trans ?_
  simp; omega

theorem red {N k : ℕ} [Fact N.Prime] (hk : 4 ≤ k) (hkN : k ≤ N) (hN : 100 < N) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    |miss N k q - pr q (fun A : Finset (ZMod N) => ∀ i ∈ II N k, ¬ SS N k i ⊆ A)| ≤ (CP k + CF) * RR k N q := by
  classical
  rw [miss_eq hk hkN]
  let B1 : Finset (Wit N k) := Finset.univ.filter (fun w => w.1.2 ≠ 0 ∧ (wS w).card < 2 * k ∧ ¬ (k = 4 ∧ (wS w).card = 4))
  let B2 : Finset (Wit N k) := Finset.univ.filter (fun w => k = 4 ∧ w.1.2 ≠ 0 ∧ (wS w).card = 4 ∧ ¬ ∃ t, ∃ v ∈ Jt N t, Finset.univ.image v = wS w)
  have hB1 : ∑ w ∈ B1, q ^ (wS w).card ≤ CP k * RR k N q :=
    bad_sum h0 (by omega) hk hkN B1 (fun w hw => (Finset.mem_filter.1 hw).2)
  have hB2 : ∑ w ∈ B2, q ^ (wS w).card ≤ CF * RR k N q := by
    by_cases h4 : k = 4
    · subst h4
      have c := k4_class hN B2 (fun w hw => (Finset.mem_filter.1 hw).2.2)
      have e : ∑ w ∈ B2, q ^ (wS w).card = B2.card * q^4 := by
        rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.1 hw).2.2.2.1]), Finset.sum_const, nsmul_eq_mul]
      rw [e]
      have c' : (B2.card : ℝ) ≤ CF * (N:ℝ)^2 := by exact_mod_cast c
      have r := RR_term (k := 4) (N := N) h0 2 4 (by norm_num) (by norm_num) (by norm_num)
      calc (B2.card : ℝ) * q^4 ≤ (CF * (N:ℝ)^2) * q^4 := by gcongr
        _ = CF * ((N:ℝ)^2 * q^4) := by ring
        _ ≤ _ := by gcongr
    · have : B2 = ∅ := Finset.filter_eq_empty_iff.2 (fun w _ h => h4 h.1)
      rw [this, Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg _) (RR_nonneg h0)
  have hU : ∑ w ∈ B1 ∪ B2, q ^ (wS w).card ≤ (CP k + CF) * RR k N q := by
    have h2 := Finset.sum_union_inter (s₁ := B1) (s₂ := B2) (f := fun w => q ^ (wS w).card)
    have h3 : 0 ≤ ∑ w ∈ B1 ∩ B2, q ^ (wS w).card := Finset.sum_nonneg fun _ _ => pow_nonneg h0 _
    rw [add_mul]; linarith
  have m1 : pr q (fun A : Finset (ZMod N) => ∀ w : Wit N k, w.1.2 ≠ 0 → ¬ wS w ⊆ A) ≤
      pr q (fun A : Finset (ZMod N) => ∀ i ∈ II N k, ¬ SS N k i ⊆ A) := by
    refine pr_mono h0 h1 fun A hA i hi => ?_
    rcases i with w | v
    · exact hA w (Om0_d w (Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hi)).1)
    · obtain ⟨h4, t, ht⟩ := (mem_JJ v).1 (Finset.inr_mem_disjSum.1 hi)
      subst h4
      obtain ⟨w, hw1, hw2⟩ := k4_conv t v ht
      have := hA w hw1
      rw [hw2] at this
      exact this
  have m2 := pr_union h0 h1 (fun A : Finset (ZMod N) => ∀ i ∈ II N k, ¬ SS N k i ⊆ A) (B1 ∪ B2) (fun w => wS w)
  have m3 : pr q (fun A : Finset (ZMod N) => (∀ i ∈ II N k, ¬ SS N k i ⊆ A) ∧ ∀ w ∈ B1 ∪ B2, ¬ wS w ⊆ A) ≤
      pr q (fun A : Finset (ZMod N) => ∀ w : Wit N k, w.1.2 ≠ 0 → ¬ wS w ⊆ A) := by
    refine pr_mono h0 h1 fun A hA w hw hs => ?_
    obtain ⟨a1, a2⟩ := hA
    rcases (wS_le w).lt_or_eq with hc | hc
    · by_cases h4 : k = 4 ∧ (wS w).card = 4
      · by_cases h5 : ∃ t, ∃ v ∈ Jt N t, Finset.univ.image v = wS w
        · obtain ⟨t, v, hv, hv'⟩ := h5
          refine a1 (Sum.inr v) (Finset.inr_mem_disjSum.2 ((mem_JJ v).2 ⟨h4.1, t, hv⟩)) ?_
          show Finset.univ.image v ⊆ A
          rw [hv']; exact hs
        · exact a2 w (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4.1, hw, h4.2, h5⟩)) hs
      · exact a2 w (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw, hc, h4⟩)) hs
    · obtain ⟨w', hw', hs'⟩ := canon (by omega) w hw hc
      refine a1 (Sum.inl w') (Finset.inl_mem_disjSum.2 hw') ?_
      show wS w' ⊆ A
      rw [hs']; exact hs
  rw [abs_le]
  constructor
  · linarith
  · linarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (CP k)) (Nat.cast_nonneg (α := ℝ) CF)) (RR_nonneg (k := k) (N := N) h0)]

theorem avg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M C m : ℝ) (hM : 0 < M) (hC : 0 ≤ C)
    (hcard : (s.card : ℝ) ≤ m * M) (h : ∀ i ∈ s, M * f i ≤ C) : ∑ i ∈ s, f i ≤ m * C := by
  have h1 : ∑ i ∈ s, f i ≤ ∑ i ∈ s, C / M := Finset.sum_le_sum fun i hi => by
    rw [le_div_iff₀ hM, mul_comm]; exact h i hi
  refine h1.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (s.card : ℝ) * (C / M) ≤ (m * M) * (C / M) := by gcongr
    _ = m * C := by field_simp

theorem Om_le {N k : ℕ} [Fact N.Prime] : (Om N k).card ≤ N^(k+2) := by
  refine (Finset.card_le_univ _).trans ?_
  simp [Wit, ZMod.card]
  apply le_of_eq; ring

theorem JJ_le {N k : ℕ} [Fact N.Prime] (hN : 100 < N) : (JJ N k).card ≤ 2 * N^3 := by
  classical
  unfold JJ
  split_ifs
  · refine (Finset.card_union_le _ _).trans ?_
    have h : ∀ t, (Jt N t).card ≤ N^3 := by
      intro t
      refine le_trans (Finset.card_le_card ?_) (solinj_card hN t).2
      intro v hv
      have := (mem_Jt _ _).1 hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1, this.2.1⟩
    have := h true
    have := h false
    omega
  · simp

theorem hbO {k N : ℕ} {q : ℝ} (h0 : 0 ≤ q) (hk : 4 ≤ k) (h l : ℕ) (a : 0 < 2*h+l) (b : h+l ≤ k) (c : 2*h+l < 2*k) :
    (N:ℝ)^(k + 2 + (2-h) + (k-(h+l))) * q^(2*k + 2*k - (2*h+l)) ≤ RR k N q := by
  refine RR_term h0 _ _ (by omega) (by omega) ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le b
  have e2 : k - (h+l) = r := by omega
  have e3 : 2*k+2*k-(2*h+l) = 2*h+3*l+4*r := by omega
  rw [e2, e3]
  have p1 : 4 * l ≤ k * l := Nat.mul_le_mul_right _ hk
  rcases h with _ | _ | h
  · have : (k+2)*(2*0+3*l+4*r) + 2*l = 2*k*(k+2+(2-0)+r) + k*l := by rw [hr]; ring
    simp only [Nat.zero_add] at *
    omega
  · have : (k+2)*(2*(0+1)+3*l+4*r) + 2*l + 4 = 2*k*(k+2+(2-(0+1))+r) + 2*k + k*l := by rw [hr]; ring
    omega
  · have e4 : 2 - (h+1+1) = 0 := by omega
    rw [e4]
    have : (k+2)*(2*(h+1+1)+3*l+4*r) + 2*l = 2*k*(k+2+0+r) + 4*(l+r) + k*l := by rw [hr]; ring
    omega

theorem OO {N k : ℕ} [Fact N.Prime] (hk : 4 ≤ k) (hkN : 2 * k ≤ N) {q : ℝ} (h0 : 0 ≤ q) :
    ∑ w ∈ Om N k, ∑ w' ∈ Om N k, (if w' ≠ w ∧ ¬ Disjoint (wS w) (wS w') then q ^ (wS w ∪ wS w').card else 0) ≤
      (CO k + CE k) * RR k N q := by
  classical
  have hNp : (0:ℝ) < N := by exact_mod_cast (Fact.out : N.Prime).pos
  have hR := RR_nonneg (k := k) (N := N) h0
  have hc : ∀ w ∈ Om N k, (wS w).card = 2 * k := fun w hw => (Finset.mem_filter.1 hw).2
  have p : ∀ w ∈ Om N k, ∀ w' ∈ Om N k, (if w' ≠ w ∧ ¬ Disjoint (wS w) (wS w') then q ^ (wS w ∪ wS w').card else 0) ≤
      (if ¬ Disjoint (wS w) (wS w') ∧ ¬ wS w' ⊆ wS w then q ^ (wS w ∪ wS w').card else 0) +
      (if w ≠ w' ∧ wS w = wS w' then q ^ (2*k) else 0) := by
    intro w hw w' hw'
    have p1 : 0 ≤ q ^ (wS w ∪ wS w').card := pow_nonneg h0 _
    have p2 : 0 ≤ q ^ (2*k) := pow_nonneg h0 _
    by_cases h1 : w' ≠ w ∧ ¬ Disjoint (wS w) (wS w')
    · rw [if_pos h1]
      by_cases h2 : wS w' ⊆ wS w
      · have h3 : wS w' = wS w := Finset.eq_of_subset_of_card_le h2 (by rw [hc w hw, hc w' hw'])
        rw [if_neg (fun h => h.2 h2), if_pos ⟨h1.1.symm, h3.symm⟩, h3, Finset.union_self, hc w hw, zero_add]
      · rw [if_pos ⟨h1.2, h2⟩]
        split_ifs <;> linarith
    · rw [if_neg h1]
      split_ifs <;> linarith
  refine (Finset.sum_le_sum fun w hw => Finset.sum_le_sum (p w hw)).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have := avg (Om N k) (fun w => ∑ w' ∈ Om N k, (if ¬ Disjoint (wS w) (wS w') ∧ ¬ wS w' ⊆ wS w then q ^ (wS w ∪ wS w').card else 0))
      ((N:ℝ)^(k+2)) (CO k * RR k N q) 1 (by positivity) (by positivity) (by rw [one_mul]; exact_mod_cast Om_le) ?_
    · rwa [one_mul] at this
    · intro w hw
      rw [← Finset.sum_filter]
      refine ov h0 hR (by omega) (by omega) (k+2) (wS w) (hc w hw).le _ ?_ ?_
      · intro w' hw'
        rw [Finset.mem_filter] at hw'
        exact ⟨hc w' hw'.1, hw'.2.1, hw'.2.2⟩
      · intro h l a b _ d
        rw [hc w hw]
        exact hbO h0 hk h l a b d
  · rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have c := coll hk hkN (((Om N k) ×ˢ (Om N k)).filter (fun p => p.1 ≠ p.2 ∧ wS p.1 = wS p.2)) (by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩)
    have c' : ((((Om N k) ×ˢ (Om N k)).filter (fun p => p.1 ≠ p.2 ∧ wS p.1 = wS p.2)).card : ℝ) ≤ CE k * (N:ℝ)^(k+1) := by
      exact_mod_cast c
    have r := RR_term (k := k) (N := N) h0 (k+1) (2*k) (by omega) (by omega) (by nlinarith)
    calc _ ≤ (CE k * (N:ℝ)^(k+1)) * q^(2*k) := by gcongr
      _ = CE k * ((N:ℝ)^(k+1) * q^(2*k)) := by ring
      _ ≤ _ := by gcongr

theorem JO {N k : ℕ} [Fact N.Prime] (hk : 4 ≤ k) (hkN : 2 * k ≤ N) (hN : 100 < N) {q : ℝ} (h0 : 0 ≤ q) :
    ∑ v ∈ JJ N k, ∑ w ∈ Om N k, (if ¬ Disjoint (Finset.univ.image v) (wS w) then q ^ (Finset.univ.image v ∪ wS w).card else 0) ≤
      2 * (CO k * RR k N q) := by
  classical
  have hNp : (0:ℝ) < N := by exact_mod_cast (Fact.out : N.Prime).pos
  have hR := RR_nonneg (k := k) (N := N) h0
  refine avg (JJ N k) _ ((N:ℝ)^3) (CO k * RR k N q) 2 (by positivity) (by positivity) (by exact_mod_cast JJ_le hN) ?_
  intro v hv
  have hc := JJ_img v hv
  obtain ⟨h4, _⟩ := (mem_JJ v).1 hv
  subst h4
  rw [← Finset.sum_filter]
  refine ov h0 hR (by omega) (by omega) 3 (Finset.univ.image v) (by omega) _ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw
    have h8 := (Finset.mem_filter.1 hw.1).2
    refine ⟨h8, hw.2, fun h => ?_⟩
    have := Finset.card_le_card h
    omega
  · intro h l a b c d
    rw [hc] at c ⊢
    refine RR_term h0 _ _ (by omega) (by omega) (by omega)

theorem JJJ {N k : ℕ} [Fact N.Prime] (hN : 100 < N) {q : ℝ} (h0 : 0 ≤ q) :
    ∑ v ∈ JJ N k, ∑ v' ∈ JJ N k, (if v' ≠ v ∧ ¬ Disjoint (Finset.univ.image v) (Finset.univ.image v') then
      q ^ (Finset.univ.image v ∪ Finset.univ.image v').card else 0) ≤ (2 * CH + CG) * RR k N q := by
  classical
  have hNp : (0:ℝ) < N := by exact_mod_cast (Fact.out : N.Prime).pos
  have hR := RR_nonneg (k := k) (N := N) h0
  by_cases h4 : k = 4
  swap
  · have : JJ N k = ∅ := by unfold JJ; rw [if_neg h4]
    rw [this, Finset.sum_empty]
    positivity
  subst h4
  have p : ∀ v ∈ JJ N 4, ∀ v' ∈ JJ N 4, (if v' ≠ v ∧ ¬ Disjoint (Finset.univ.image v) (Finset.univ.image v') then
      q ^ (Finset.univ.image v ∪ Finset.univ.image v').card else 0) ≤
      (if ¬ Disjoint (Finset.univ.image v) (Finset.univ.image v') ∧ Finset.univ.image v ≠ Finset.univ.image v' then q ^ (Finset.univ.image v ∪ Finset.univ.image v').card else 0) +
      (if v ≠ v' ∧ Finset.univ.image v = Finset.univ.image v' then q ^ 4 else 0) := by
    intro v hv v' hv'
    have p1 : 0 ≤ q ^ (Finset.univ.image v ∪ Finset.univ.image v').card := pow_nonneg h0 _
    have p2 : 0 ≤ q ^ 4 := pow_nonneg h0 _
    by_cases h1 : v' ≠ v ∧ ¬ Disjoint (Finset.univ.image v) (Finset.univ.image v')
    · rw [if_pos h1]
      by_cases h2 : Finset.univ.image v = Finset.univ.image v'
      · rw [if_neg (fun h => h.2 h2), if_pos ⟨h1.1.symm, h2⟩, ← h2, Finset.union_self, JJ_img v hv, zero_add]
      · rw [if_pos ⟨h1.2, h2⟩]
        split_ifs <;> linarith
    · rw [if_neg h1]
      split_ifs <;> linarith
  refine (Finset.sum_le_sum fun w hw => Finset.sum_le_sum (p w hw)).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    refine avg (JJ N 4) _ ((N:ℝ)^3) (CH * RR 4 N q) 2 (by positivity) (by positivity) (by exact_mod_cast JJ_le hN) ?_
    intro v hv
    rw [← Finset.sum_filter]
    refine ovJ hN h0 hR (Finset.univ.image v) (JJ_img v hv) _ ?_ ?_
    · intro v' hv'
      rw [Finset.mem_filter] at hv'
      exact ⟨((mem_JJ v').1 hv'.1).2, hv'.2.1, hv'.2.2⟩
    · intro s a b
      exact RR_term h0 _ _ (by omega) (by omega) (by omega)
  · rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have c := coll4 hN (((JJ N 4) ×ˢ (JJ N 4)).filter (fun p => p.1 ≠ p.2 ∧ Finset.univ.image p.1 = Finset.univ.image p.2)) (by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨((mem_JJ _).1 hp.1.1).2, ((mem_JJ _).1 hp.1.2).2, hp.2.1, hp.2.2⟩)
    have c' : ((((JJ N 4) ×ˢ (JJ N 4)).filter (fun p => p.1 ≠ p.2 ∧ Finset.univ.image p.1 = Finset.univ.image p.2)).card : ℝ) ≤ CG * (N:ℝ)^2 := by
      exact_mod_cast c
    have r := RR_term (k := 4) (N := N) h0 2 4 (by omega) (by omega) (by omega)
    calc _ ≤ (CG * (N:ℝ)^2) * q^4 := by gcongr
      _ = CG * ((N:ℝ)^2 * q^4) := by ring
      _ ≤ _ := by gcongr

theorem jerr {N k : ℕ} [Fact N.Prime] (hk : 4 ≤ k) (hkN : 2 * k ≤ N) (hN : 100 < N) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    |pr q (fun A : Finset (ZMod N) => ∀ i ∈ II N k, ¬ SS N k i ⊆ A) - Real.exp (-∑ i ∈ II N k, q ^ (SS N k i).card)| ≤
      (3 + (CO k + CE k) + 4 * CO k + (2 * CH + CG)) * RR k N q := by
  classical
  have J : |pr q (fun A : Finset (ZMod N) => ∀ i ∈ II N k, ¬ SS N k i ⊆ A) - Real.exp (-∑ i ∈ II N k, q ^ (SS N k i).card)| ≤
      ∑ i ∈ II N k, (q ^ (SS N k i).card)^2 +
      ∑ i ∈ II N k, ∑ j ∈ II N k with (j ≠ i ∧ ¬ Disjoint (SS N k i) (SS N k j)), q ^ (SS N k i ∪ SS N k j).card := by
    convert janson h0 h1 (II N k) (SS N k)
  refine J.trans ?_
  have hR := RR_nonneg (k := k) (N := N) h0
  have s1 : ∑ i ∈ II N k, (q ^ (SS N k i).card)^2 ≤ 3 * RR k N q := by
    rw [II, Finset.sum_disjSum]
    have a1 : ∑ w ∈ Om N k, (q ^ (SS N k (Sum.inl w)).card)^2 ≤ RR k N q := by
      have e : ∀ w ∈ Om N k, (q ^ (SS N k (Sum.inl w)).card)^2 = q^(4*k) := by
        intro w hw
        have : (SS N k (Sum.inl w)).card = 2 * k := (Finset.mem_filter.1 hw).2
        rw [this, ← pow_mul]; congr 1; ring
      rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
      have c : ((Om N k).card : ℝ) ≤ (N:ℝ)^(k+2) := by exact_mod_cast Om_le
      exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (RR_term h0 _ _ (by omega) (by omega) (by nlinarith))
    have a2 : ∑ v ∈ JJ N k, (q ^ (SS N k (Sum.inr v)).card)^2 ≤ 2 * RR k N q := by
      have e : ∀ v ∈ JJ N k, (q ^ (SS N k (Sum.inr v)).card)^2 = q^8 := by
        intro v hv
        have : (SS N k (Sum.inr v)).card = 4 := JJ_img v hv
        rw [this, ← pow_mul]
      rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
      by_cases h4 : k = 4
      · have c : ((JJ N k).card : ℝ) ≤ 2 * (N:ℝ)^3 := by exact_mod_cast JJ_le hN
        refine (mul_le_mul_of_nonneg_right c (by positivity)).trans ?_
        rw [mul_assoc]
        subst h4
        exact mul_le_mul_of_nonneg_left (RR_term h0 _ _ (by omega) (by omega) (by omega)) (by norm_num)
      · have : JJ N k = ∅ := by unfold JJ; rw [if_neg h4]
        rw [this]; simp; exact hR
    linarith
  have s2 : ∑ i ∈ II N k, ∑ j ∈ II N k with (j ≠ i ∧ ¬ Disjoint (SS N k i) (SS N k j)), q ^ (SS N k i ∪ SS N k j).card ≤
      ((CO k + CE k) + 4 * CO k + (2 * CH + CG)) * RR k N q := by
    simp only [Finset.sum_filter]
    rw [II]
    simp only [Finset.sum_disjSum, Finset.sum_add_distrib]
    have b1 := OO hk hkN h0 (N := N)
    have b2 := JO hk hkN hN h0 (N := N)
    have b3 := JJJ (k := k) hN h0
    have b4 : ∑ w ∈ Om N k, ∑ v ∈ JJ N k, (if ¬ Disjoint (wS w) (Finset.univ.image v) then q ^ (wS w ∪ Finset.univ.image v).card else 0) ≤
      2 * (CO k * RR k N q) := by
      rw [Finset.sum_comm]
      refine le_trans (le_of_eq ?_) b2
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      simp only [disjoint_comm (a := wS w), Finset.union_comm (wS w)]
    simp only [SS, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, true_and] at *
    linarith
  linarith

noncomputable def lam (k : ℕ) (c : ℝ) : ℝ := c^(2*k) / 2^(k+1) + if k = 4 then 2 * c^4/3 else 0

theorem lam_thr (N k : ℕ) (q : ℝ) : threshold N k q = Real.exp (-lam k (q * (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)))) := by
  unfold threshold lam
  simp only []
  congr 1
  ring

theorem J4 {N : ℕ} [Fact N.Prime] (hN : 100 < N) : |((JJ N 4).card : ℝ) - 2 * (N:ℝ)^3 / 3| ≤ 12 * (N:ℝ)^2 := by
  classical
  have e : JJ N 4 = Jt N true ∪ Jt N false := by unfold JJ; rw [if_pos rfl]
  have u := Finset.card_union_add_card_inter (Jt N true) (Jt N false)
  rw [← e] at u
  have i := Jt_inter hN (Jt N true ∩ Jt N false) (fun v hv => Finset.mem_inter.1 hv)
  have a := Jt_card (N := N) true
  have b := Jt_card (N := N) false
  rw [Stb_card.1] at a
  rw [Stb_card.2] at b
  obtain ⟨a1, a2⟩ := solinj_card hN true
  obtain ⟨b1, b2⟩ := solinj_card hN false
  rw [← a] at a1 a2
  rw [← b] at b1 b2
  have u' : ((JJ N 4).card : ℝ) + ((Jt N true ∩ Jt N false).card : ℝ) = (Jt N true).card + (Jt N false).card := by exact_mod_cast u
  have i' : ((Jt N true ∩ Jt N false).card : ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast i
  have i0 : (0:ℝ) ≤ ((Jt N true ∩ Jt N false).card : ℝ) := Nat.cast_nonneg _
  have a1' : (N:ℝ)^3 ≤ 2 * ((Jt N true).card : ℝ) + 16 * (N:ℝ)^2 := by exact_mod_cast a1
  have a2' : 2 * ((Jt N true).card : ℝ) ≤ (N:ℝ)^3 := by exact_mod_cast a2
  have b1' : (N:ℝ)^3 ≤ 6 * ((Jt N false).card : ℝ) + 16 * (N:ℝ)^2 := by exact_mod_cast b1
  have b2' : 6 * ((Jt N false).card : ℝ) ≤ (N:ℝ)^3 := by exact_mod_cast b2
  have n0 : (0:ℝ) ≤ (N:ℝ)^2 := by positivity
  rw [abs_le]; constructor <;> linarith

theorem cpow {N k : ℕ} (hk : 4 ≤ k) (q : ℝ) :
    (q * (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)))^(2*k) = (N:ℝ)^(k+2) * q^(2*k) := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  rw [mul_pow, ← Real.rpow_natCast ((N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ))), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
  congr 1
  rw [← Real.rpow_natCast]
  congr 1
  push_cast
  field_simp

theorem cpow4 {N : ℕ} (q : ℝ) :
    (q * (N:ℝ)^((1:ℝ)/2 + 1/((4:ℕ):ℝ)))^4 = (N:ℝ)^3 * q^4 := by
  rw [mul_pow, ← Real.rpow_natCast ((N:ℝ)^((1:ℝ)/2 + 1/((4:ℕ):ℝ))), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
  congr 1
  rw [← Real.rpow_natCast]
  congr 1
  push_cast
  norm_num

theorem mean {N k : ℕ} [Fact N.Prime] (hk : 4 ≤ k) (hkN : 2 * k ≤ N) (hN : 100 < N) {q : ℝ} (h0 : 0 ≤ q) :
    |∑ i ∈ II N k, q ^ (SS N k i).card - lam k (q * (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)))| ≤ ((CP k + (k+1)) + 12) * RR k N q := by
  have hR := RR_nonneg (k := k) (N := N) h0
  rw [II, Finset.sum_disjSum]
  have e1 : ∑ w ∈ Om N k, q ^ (SS N k (Sum.inl w)).card = (Om N k).card * q^(2*k) := by
    have e : ∀ w ∈ Om N k, q ^ (SS N k (Sum.inl w)).card = q^(2*k) := by
      intro w hw
      have : (SS N k (Sum.inl w)).card = 2 * k := (Finset.mem_filter.1 hw).2
      rw [this]
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
  have e2 : ∑ v ∈ JJ N k, q ^ (SS N k (Sum.inr v)).card = (JJ N k).card * q^4 := by
    have e : ∀ v ∈ JJ N k, q ^ (SS N k (Sum.inr v)).card = q^4 := by
      intro v hv
      have : (SS N k (Sum.inr v)).card = 4 := JJ_img v hv
      rw [this]
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
  rw [e1, e2, lam, cpow hk]
  have m1 : |((Om N k).card : ℝ) * q^(2*k) - (N:ℝ)^(k+2) * q^(2*k) / 2^(k+1)| ≤ (CP k + (k+1)) * RR k N q := by
    have h := Om_card (k := k) (N := N) (by omega) hk (by omega)
    have r := RR_term (k := k) (N := N) h0 (k+1) (2*k) (by omega) (by omega) (by nlinarith)
    have e : ((Om N k).card : ℝ) * q^(2*k) - (N:ℝ)^(k+2) * q^(2*k) / 2^(k+1) =
      (((Om N k).card : ℝ) - (N:ℝ)^(k+2)/2^(k+1)) * q^(2*k) := by ring
    rw [e, abs_mul, abs_of_nonneg (pow_nonneg h0 (2*k))]
    calc _ ≤ ((CP k + (k+1)) * (N:ℝ)^(k+1)) * q^(2*k) := by gcongr
      _ = (CP k + (k+1)) * ((N:ℝ)^(k+1) * q^(2*k)) := by ring
      _ ≤ _ := by gcongr
  have m2 : |((JJ N k).card : ℝ) * q^4 - (if k = 4 then 2 * (q * (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)))^4 / 3 else 0)| ≤ 12 * RR k N q := by
    by_cases h4 : k = 4
    · subst h4
      rw [if_pos rfl, cpow4]
      have r := RR_term (k := 4) (N := N) h0 2 4 (by omega) (by omega) (by omega)
      have e : ((JJ N 4).card : ℝ) * q^4 - 2 * ((N:ℝ)^3 * q^4) / 3 = (((JJ N 4).card : ℝ) - 2 * (N:ℝ)^3 / 3) * q^4 := by ring
      rw [e, abs_mul, abs_of_nonneg (pow_nonneg h0 4)]
      calc _ ≤ (12 * (N:ℝ)^2) * q^4 := by gcongr; exact J4 hN
        _ = 12 * ((N:ℝ)^2 * q^4) := by ring
        _ ≤ _ := by gcongr
    · have : JJ N k = ∅ := by unfold JJ; rw [if_neg h4]
      rw [this, if_neg h4]; simp; exact hR
  have := abs_add_le (((Om N k).card : ℝ) * q^(2*k) - (N:ℝ)^(k+2) * q^(2*k) / 2^(k+1)) (((JJ N k).card : ℝ) * q^4 - (if k = 4 then 2 * (q * (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)))^4 / 3 else 0))
  rw [add_mul]
  refine le_trans (le_of_eq ?_) (this.trans (add_le_add m1 m2))
  congr 1; ring

noncomputable def CT (k : ℕ) : ℝ := (CP k + CF) + (3 + (CO k + CE k) + 4 * CO k + (2 * CH + CG)) + ((CP k + (k+1)) + 12)

theorem CT_nonneg (k : ℕ) : 0 ≤ CT k := by unfold CT; positivity

theorem lam_nonneg (k : ℕ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ lam k c := by
  unfold lam
  split_ifs <;> positivity

theorem main_bound {N k : ℕ} [Fact N.Prime] (hk : 4 ≤ k) (hkN : 2 * k ≤ N) (hN : 100 < N) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    |miss N k q - threshold N k q| ≤ CT k * RR k N q := by
  have a := red hk (by omega) hN h0 h1
  have b := jerr hk hkN hN h0 h1
  have c := mean hk hkN hN h0
  have d := exp_lip (a := ∑ i ∈ II N k, q ^ (SS N k i).card) (b := lam k (q * (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ))))
    (Finset.sum_nonneg fun _ _ => pow_nonneg h0 _) (lam_nonneg k (by positivity))
  rw [lam_thr]
  have t1 := abs_sub_le (miss N k q) (pr q (fun A : Finset (ZMod N) => ∀ i ∈ II N k, ¬ SS N k i ⊆ A)) (Real.exp (-lam k (q * (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)))))
  have t2 := abs_sub_le (pr q (fun A : Finset (ZMod N) => ∀ i ∈ II N k, ¬ SS N k i ⊆ A)) (Real.exp (-∑ i ∈ II N k, q ^ (SS N k i).card)) (Real.exp (-lam k (q * (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)))))
  rw [CT, add_mul, add_mul]
  linarith

theorem RR_small (k : ℕ) (hk : 4 ≤ k) (C0 : ℝ) (hC : 0 ≤ C0) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q * (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)) ≤ C0 → RR k N q < η := by
  have hk' : (0:ℝ) < k := by positivity
  have T : Tendsto (fun N : ℕ => ∑ p ∈ (Finset.range (4*k+10) ×ˢ Finset.range (4*k+10)).filter (fun p => 2*k*p.1 < (k+2)*p.2),
      C0^p.2 * (N:ℝ)^(-(((1:ℝ)/2 + 1/(k:ℝ)) * p.2 - p.1))) atTop (nhds 0) := by
    have z : (0:ℝ) = ∑ p ∈ (Finset.range (4*k+10) ×ˢ Finset.range (4*k+10)).filter (fun p => 2*k*p.1 < (k+2)*p.2), (0:ℝ) :=
      Finset.sum_const_zero.symm
    refine Tendsto.mono_right (tendsto_finset_sum _ fun p hp => ?_) (le_of_eq (congrArg nhds z.symm))
    have h1 := (Finset.mem_filter.1 hp).2
    have h2 : (2:ℝ)*k*p.1 < (k+2)*p.2 := by exact_mod_cast h1
    have h3 : 0 < ((1:ℝ)/2 + 1/(k:ℝ)) * p.2 - p.1 := by
      have : ((1:ℝ)/2 + 1/(k:ℝ)) * p.2 - p.1 = ((k+2)*p.2 - 2*k*p.1) / (2*k) := by field_simp
      rw [this]
      exact div_pos (by linarith) (by positivity)
    have h4 := ((tendsto_rpow_neg_atTop h3).comp tendsto_natCast_atTop_atTop).const_mul (C0^p.2)
    rw [mul_zero] at h4
    exact h4
  filter_upwards [T.eventually (gt_mem_nhds hη), eventually_gt_atTop 0] with N hN hN0 q h0 hq
  refine lt_of_le_of_lt ?_ hN
  unfold RR
  refine Finset.sum_le_sum fun p _ => ?_
  have hNp : (0:ℝ) < N := by exact_mod_cast hN0
  have e : (N:ℝ)^(-(((1:ℝ)/2 + 1/(k:ℝ)) * p.2 - p.1)) = (N:ℝ)^p.1 * (((N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)))^p.2)⁻¹ := by
    rw [neg_sub, Real.rpow_sub hNp, Real.rpow_natCast, Real.rpow_mul hNp.le, Real.rpow_natCast, div_eq_mul_inv]
  have hpos : 0 < ((N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)))^p.2 := by positivity
  have h5 : q^p.2 * ((N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)))^p.2 ≤ C0^p.2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hq _
  rw [e]
  calc (N:ℝ)^p.1 * q^p.2 ≤ (N:ℝ)^p.1 * (C0^p.2 / ((N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)))^p.2) := by
        gcongr
        rwa [le_div_iff₀ hpos]
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem lam_big (k : ℕ) (hk : 4 ≤ k) (L c : ℝ) (hL : 1 ≤ L) (hc : 2 * L ≤ c) : L ≤ lam k c := by
  have h0 : 0 ≤ c := by linarith
  have h1 : L ≤ c^(2*k) / 2^(k+1) := by
    rw [le_div_iff₀ (by positivity)]
    calc L * 2^(k+1) ≤ L^(2*k) * 2^(2*k) := by
          gcongr
          · exact le_self_pow₀ hL (by omega)
          · norm_num
          · omega
      _ = (2*L)^(2*k) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  unfold lam
  split_ifs
  · have : 0 ≤ 2 * c^4/3 := by positivity
    linarith
  · linarith

end Prove2MeRandomSumsetAP.Proof_fixed_lengths

open Prove2MeRandomSumsetAP.Proof_fixed_lengths

theorem Prove2MeRandomSumsetAP.fixed_lengths (k : ℕ) (hk : 4 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, N.Prime → ∀ q ∈ Set.Icc (0 : ℝ) 1,
      |miss N k q - threshold N k q| < ε := by
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ Real.exp (-L) < ε / 4 := by
    refine ⟨1 + |Real.log (ε/4)|, by linarith [abs_nonneg (Real.log (ε/4))], ?_⟩
    rw [← Real.lt_log_iff_exp_lt (by positivity)]
    linarith [neg_abs_le (Real.log (ε/4))]
  have hCT := CT_nonneg k
  filter_upwards [RR_small k hk (2*L) (by linarith) (ε / (4 * (CT k + 1))) (by positivity), eventually_gt_atTop 100,
    eventually_ge_atTop (2*k)] with N hR hN hkN hp q hq
  haveI : Fact N.Prime := ⟨hp⟩
  have hNp : (0:ℝ) < N := by exact_mod_cast hp.pos
  have small : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → q * (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)) ≤ 2 * L →
      |miss N k q - threshold N k q| ≤ ε / 4 := by
    intro q h0 h1 h2
    refine (main_bound hk hkN hN h0 h1).trans ?_
    calc CT k * RR k N q ≤ (CT k + 1) * (ε / (4 * (CT k + 1))) :=
          mul_le_mul (by linarith) (hR q h0 h2).le (RR_nonneg h0) (by linarith)
      _ = ε / 4 := by field_simp
  obtain ⟨h0, h1⟩ := hq
  rcases le_or_gt (q * (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ))) (2*L) with h | h
  · linarith [small q h0 h1 h]
  · have hG : 0 < (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)) := by positivity
    have q1 : 2 * L / (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)) ≤ q := by rw [div_le_iff₀ hG]; exact h.le
    have q0 : 0 ≤ 2 * L / (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)) := by positivity
    have q2 : 2 * L / (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)) * (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ)) = 2 * L := by field_simp
    have s := small _ q0 (q1.trans h1) q2.le
    have t1 : threshold N k (2 * L / (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ))) ≤ Real.exp (-L) := by
      rw [lam_thr, q2]
      exact Real.exp_le_exp.2 (neg_le_neg (lam_big k hk L _ hL1 le_rfl))
    have t2 : threshold N k q ≤ Real.exp (-L) := by
      rw [lam_thr]
      exact Real.exp_le_exp.2 (neg_le_neg (lam_big k hk L _ hL1 h.le))
    have t3 : 0 < threshold N k q := by rw [lam_thr]; exact Real.exp_pos _
    have m1 : miss N k q ≤ miss N k (2 * L / (N:ℝ)^((1:ℝ)/2 + 1/(k:ℝ))) := by
      rw [miss_eq hk (by omega), miss_eq hk (by omega)]
      refine pr_anti q0 q1 h1 _ ?_
      intro A B hAB hB w hw hs
      exact hB w hw (hs.trans hAB)
    have m0 : 0 ≤ miss N k q := by
      rw [miss_eq hk (by omega)]; exact pr_nonneg h0 h1 _
    have s' := (abs_le.1 s).2
    rw [abs_lt]
    constructor <;> linarith
