-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeMalek.Proof_proper_degree_equality.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeMalek

open Prove2MeMalek

open scoped BigOperators

namespace Prove2MeMalek.Proof_proper_degree_equality

theorem sum_index_perm (n k : ℕ) (F : (Fin k → Fin n) → ℝ) :
    ∑ t : Index n k, ∑ σ : Equiv.Perm (Fin k),
      F (fun i => (t.val.orderIsoOfFin t.property (σ i) : Fin n)) =
    ∑ g : Fin k ↪ Fin n, F g := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_bijective
    (fun p => (⟨fun i => (p.1.val.orderIsoOfFin p.1.property (p.2 i) : Fin n), by
      intro a b hab
      have := Subtype.ext hab
      simpa using this⟩ : Fin k ↪ Fin n)) ?_ _ _ (fun _ => rfl)
  constructor
  · rintro ⟨t, σ⟩ ⟨t', σ'⟩ h
    have hf := congrArg (fun e : Fin k ↪ Fin n => (e : Fin k → Fin n)) h
    simp only at hf
    have ht : t = t' := by
      apply Subtype.ext
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := (t.val.orderIsoOfFin t.property).surjective ⟨x, hx⟩
        have h3 : ((t.val.orderIsoOfFin t.property (σ (σ.symm i))) : Fin n) =
            (t'.val.orderIsoOfFin t'.property (σ' (σ.symm i)) : Fin n) := congrFun hf (σ.symm i)
        rw [Equiv.apply_symm_apply, hi] at h3
        rw [show x = _ from h3]; exact Subtype.coe_prop _
      · intro hx
        obtain ⟨i, hi⟩ := (t'.val.orderIsoOfFin t'.property).surjective ⟨x, hx⟩
        have h3 : ((t.val.orderIsoOfFin t.property (σ (σ'.symm i))) : Fin n) =
            (t'.val.orderIsoOfFin t'.property (σ' (σ'.symm i)) : Fin n) := congrFun hf (σ'.symm i)
        rw [Equiv.apply_symm_apply, hi] at h3
        rw [show x = _ from h3.symm]; exact Subtype.coe_prop _
    subst ht
    simp only [Prod.mk.injEq, true_and]
    ext i
    have := congrFun hf i
    have h2 := (t.val.orderIsoOfFin t.property).injective (Subtype.ext this)
    rw [h2]
  · intro g
    have hc : (Finset.univ.map g).card = k := by simp
    let t : Index n k := ⟨Finset.univ.map g, hc⟩
    let f : Fin k → Fin k := fun i =>
      (t.val.orderIsoOfFin t.property).symm ⟨g i, by simp [t]⟩
    have hfi : Function.Injective f := by
      intro a b hab
      have := congrArg (fun x => ((t.val.orderIsoOfFin t.property x) : Fin n)) hab
      simp only [f, OrderIso.apply_symm_apply] at this
      exact g.injective this
    refine ⟨(t, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)), ?_⟩
    ext i
    simp [f]

theorem subperm_eq_emb {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    subpermanents A k = ∑ t : Index n k, ∑ g : Fin k ↪ Fin n,
      ∏ i, A (g i) (t.val.orderIsoOfFin t.property i) := by
  unfold subpermanents Matrix.permanent
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  exact sum_index_perm n k (fun f => ∏ i, A (f i) (t.val.orderIsoOfFin t.property i))

theorem sum_emb_perm {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (f : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    ∑ g : Fin k ↪ Fin n, ∏ i, A (g i) (f (σ i)) = ∑ g : Fin k ↪ Fin n, ∏ i, A (g i) (f i) := by
  refine Fintype.sum_equiv (Equiv.embeddingCongr σ (Equiv.refl _)) _ _ (fun g => ?_)
  rw [← Equiv.prod_comp σ.symm]
  simp

theorem subperm_sym {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (k.factorial : ℝ) * subpermanents A k =
      ∑ f : Fin k ↪ Fin n, ∑ g : Fin k ↪ Fin n, ∏ i, A (g i) (f i) := by
  rw [subperm_eq_emb, Finset.mul_sum]
  rw [← sum_index_perm n k (fun f => ∑ g : Fin k ↪ Fin n, ∏ i, A (g i) (f i))]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [sum_emb_perm A (fun i => (t.val.orderIsoOfFin t.property i : Fin n))]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem sum_emb_two {α : Type*} [Fintype α] [DecidableEq α] (F : α → α → ℝ) :
    ∑ e : Fin 2 ↪ α, F (e 0) (e 1) = ∑ a, ∑ b, if a ≠ b then F a b else 0 := by
  let E : (Fin 2 ↪ α) ≃ {p : α × α // p.1 ≠ p.2} :=
    { toFun := fun e => ⟨(e 0, e 1), fun h => by simpa using e.injective h⟩
      invFun := fun p => ⟨![p.1.1, p.1.2], by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp_all [p.2, Ne.symm p.2]⟩
      left_inv := fun e => by
        ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }
  rw [Fintype.sum_equiv E (fun e => F (e 0) (e 1)) (fun p => F p.1.1 p.1.2) (fun _ => rfl)]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) (fun p : α × α => F p.1 p.2)).symm

theorem sum_emb_three {α : Type*} [Fintype α] [DecidableEq α] (F : α → α → α → ℝ) :
    ∑ e : Fin 3 ↪ α, F (e 0) (e 1) (e 2) =
      ∑ a, ∑ b, ∑ c, if a ≠ b ∧ a ≠ c ∧ b ≠ c then F a b c else 0 := by
  let E : (Fin 3 ↪ α) ≃ {p : α × α × α // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2} :=
    { toFun := fun e => ⟨(e 0, e 1, e 2), by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simpa using e.injective h⟩
      invFun := fun p => ⟨![p.1.1, p.1.2.1, p.1.2.2], by
        obtain ⟨h1, h2, h3⟩ := p.2
        intro i j h
        fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h1, Ne.symm h2, Ne.symm h3]⟩
      left_inv := fun e => by
        ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }
  rw [Fintype.sum_equiv E (fun e => F (e 0) (e 1) (e 2)) (fun p => F p.1.1 p.1.2.1 p.1.2.2) (fun _ => rfl)]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : α × α × α => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)) (by simp) (fun p : α × α × α => F p.1 p.2.1 p.2.2)]
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.univ_product_univ, Finset.sum_product]

theorem subperm_three_raw {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    6 * subpermanents A 3 = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x ≠ y ∧ x ≠ z ∧ y ≠ z then A x a * A y b * A z c else 0) else 0) := by
  have h := subperm_sym A 3
  simp only [Fin.prod_univ_three] at h
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num] at h
  rw [h]
  rw [← sum_emb_three (fun a b c => ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x ≠ y ∧ x ≠ z ∧ y ≠ z then A x a * A y b * A z c else 0)]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  exact sum_emb_three (fun x y z => A x (f 0) * A y (f 1) * A z (f 2))

theorem ite_distinct3 {α : Type*} [DecidableEq α] (a b c : α) (X : ℝ) :
    (if a ≠ b ∧ a ≠ c ∧ b ≠ c then X else 0) =
      X - (if a = b then X else 0) - (if a = c then X else 0) - (if b = c then X else 0)
        + 2 * (if a = b then (if a = c then X else 0) else 0) := by
  by_cases h1 : a = b <;> by_cases h2 : a = c <;> by_cases h3 : b = c <;> simp_all <;> ring

theorem inner3 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ j, ∑ i, A i j = 1) (a b c : Fin n) :
    (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x ≠ y ∧ x ≠ z ∧ y ≠ z then A x a * A y b * A z c else 0) =
      1 - ∑ x, A x a * A x b - ∑ x, A x a * A x c - ∑ x, A x b * A x c
        + 2 * ∑ x, A x a * A x b * A x c := by
  simp only [ite_distinct3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hc]
  have e : ∑ x, ∑ x_1, A x a * A x_1 b * A x_1 c = ∑ x, A x b * A x c := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hc, one_mul]
  rw [e]
  simp only [mul_one]

theorem sum3_comm {m : ℕ} (f : Fin m → Fin m → Fin m → ℝ) :
    ∑ a, ∑ b, ∑ x, f a b x = ∑ x, ∑ a, ∑ b, f a b x := by
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  exact Finset.sum_comm

theorem sum4_comm {m : ℕ} (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ x, f a b c x = ∑ x, ∑ a, ∑ b, ∑ c, f a b c x := by
  rw [Finset.sum_congr rfl (fun a _ => sum3_comm (f a))]
  exact Finset.sum_comm

theorem subperm_three_ds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) :
    6 * subpermanents A 3 = (n:ℝ)^3 - 6 * n^2 + 10 * n + 3 * n * (∑ i, ∑ j, (A i j)^2) - 12 * (∑ i, ∑ j, (A i j)^2) + 4 * (∑ i, ∑ j, (A i j)^3) := by
  have hm : ∑ a : Fin n, ∑ b : Fin n, ∑ x : Fin n, A x a * A x b = n := by
    rw [sum3_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hr]; simp
  have hw : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ x : Fin n, A x a * A x b * A x c = n := by
    rw [sum4_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hr]
    rw [← hm, sum3_comm]; simp
  have h1 : ∑ a : Fin n, ∑ c : Fin n, ∑ x : Fin n, A x a * A x a * A x c = ∑ i, ∑ j, (A i j)^2 := by
    rw [sum3_comm]; simp_rw [← Finset.mul_sum, hr, mul_one, sq]
  have h2 : ∑ a : Fin n, ∑ c : Fin n, ∑ x : Fin n, A x a * A x c * A x a = ∑ i, ∑ j, (A i j)^2 := by
    have : ∀ x a c : Fin n, A x a * A x c * A x a = A x a * A x a * A x c := fun _ _ _ => by ring
    simp_rw [this]; exact h1
  have h3 : ∑ a : Fin n, ∑ c : Fin n, ∑ x : Fin n, A x a * A x c * A x c = ∑ i, ∑ j, (A i j)^2 := by
    rw [Finset.sum_comm]
    have : ∀ x a c : Fin n, A x c * A x a * A x a = A x a * A x a * A x c := fun _ _ _ => by ring
    simp_rw [this]; exact h1
  have h4 : ∑ a : Fin n, ∑ c : Fin n, ∑ x : Fin n, A x c * A x a = n := by
    rw [Finset.sum_comm]; exact hm
  have hp2 : ∑ a : Fin n, ∑ x : Fin n, A x a * A x a = ∑ i, ∑ j, (A i j)^2 := by
    rw [Finset.sum_comm]; simp_rw [sq]
  have hp3 : ∑ a : Fin n, ∑ x : Fin n, A x a * A x a * A x a = ∑ i, ∑ j, (A i j)^3 := by
    rw [Finset.sum_comm]; simp_rw [pow_three, mul_assoc]
  rw [subperm_three_raw]
  simp_rw [inner3 A hc]
  simp only [ite_distinct3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [hm, hw, hp2, hp3, h1, h2, h3, h4]
  ring

theorem subperm_two_raw {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    2 * subpermanents A 2 = ∑ a : Fin n, ∑ b : Fin n,
      (if a ≠ b then (∑ c : Fin n, ∑ d : Fin n, if c ≠ d then A c a * A d b else 0) else 0) := by
  have h := subperm_sym A 2
  simp only [Fin.prod_univ_two] at h
  rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num] at h
  rw [h]
  rw [← sum_emb_two (fun a b => ∑ c : Fin n, ∑ d : Fin n, if c ≠ d then A c a * A d b else 0)]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  exact sum_emb_two (fun c d => A c (f 0) * A d (f 1))

theorem ite_ne_eq_sub {α : Type*} [DecidableEq α] (a b : α) (X : ℝ) :
    (if a ≠ b then X else 0) = X - if a = b then X else 0 := by
  split_ifs <;> simp_all

theorem sum_two_formula {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
  ∑ a : Fin n, ∑ b : Fin n, (if a ≠ b then (∑ c : Fin n, ∑ d : Fin n, if c ≠ d then A c a * A d b else 0) else 0)
   = (∑ i, ∑ j, A i j)^2 - ∑ i, (∑ j, A i j)^2 - ∑ j, (∑ i, A i j)^2 + ∑ i, ∑ j, (A i j)^2 := by
  simp only [ite_ne_eq_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1 : ∑ x : Fin n, ∑ x_1 : Fin n, ∑ x_2 : Fin n, A x_2 x * A x_2 x_1 = ∑ i, (∑ j, A i j)^2 := by
    simp_rw [sq, Finset.sum_mul_sum]
    have : ∀ x : Fin n, ∑ x_1 : Fin n, ∑ x_2 : Fin n, A x_2 x * A x_2 x_1 = ∑ x_2 : Fin n, ∑ x_1 : Fin n, A x_2 x * A x_2 x_1 := fun x => Finset.sum_comm
    simp_rw [this]
    rw [Finset.sum_comm]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, A j i = ∑ i, ∑ j, A i j := Finset.sum_comm
  have h3 : ∑ i : Fin n, ∑ j : Fin n, A j i * A j i = ∑ i, ∑ j, A i j ^ 2 := by
    rw [Finset.sum_comm]; simp_rw [sq]
  rw [h1, h2, h3]
  simp_rw [sq]
  ring

theorem subperm_two_ds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) :
    2 * subpermanents A 2 = (n : ℝ)^2 - 2 * n + ∑ i, ∑ j, (A i j)^2 := by
  rw [subperm_two_raw, sum_two_formula]
  simp only [hr, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem negativeTransform_ds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (hn : 2 ≤ n) :
    DoublyStochastic (negativeTransform A) := by
  obtain ⟨h0, hr, hc⟩ := hA
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hle : ∀ i j, A i j ≤ 1 := by
    intro i j
    rw [← hr i]
    exact Finset.single_le_sum (fun j _ => h0 i j) (Finset.mem_univ j)
  refine ⟨fun i j => div_nonneg (by linarith [hle i j]) (by linarith), fun i => ?_, fun j => ?_⟩
  · simp only [negativeTransform, ← Finset.sum_div, Finset.sum_sub_distrib, hr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  · simp only [negativeTransform, ← Finset.sum_div, Finset.sum_sub_distrib, hc, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp

theorem p2_dev {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, A i j = 1) (hn : 0 < n) :
    ∑ i, ∑ j, (A i j - 1 / (n:ℝ))^2 = ∑ i, ∑ j, (A i j)^2 - 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have : ∀ i j, (A i j - 1 / (n:ℝ))^2 = (A i j)^2 - 2 / n * A i j + 1 / (n:ℝ)^2 := fun i j => by
    field_simp; ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem p3_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h0 : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j = 1) (hn : 0 < n) :
    2 * ∑ i, ∑ j, (A i j)^2 - 1 ≤ n * ∑ i, ∑ j, (A i j)^3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ i j, 0 ≤ (n:ℝ) * (A i j)^3 - 2 * (A i j)^2 + A i j / n := by
    intro i j
    have : (n:ℝ) * (A i j)^3 - 2 * (A i j)^2 + A i j / n = A i j * (n * A i j - 1)^2 / n := by
      field_simp; ring
    rw [this]; exact div_nonneg (mul_nonneg (h0 i j) (sq_nonneg _)) hn0.le
  have hs := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => key i j))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, hr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have : (n:ℝ) / n = 1 := div_self hn0.ne'
  linarith

theorem eq_of_p2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, A i j = 1) (hn : 0 < n)
    (h : ∑ i, ∑ j, (A i j)^2 = 1) : ∀ i j, A i j = 1 / (n : ℝ) := by
  have hdev : ∑ i, ∑ j, (A i j - 1 / (n:ℝ))^2 = 0 := by rw [p2_dev A hr hn, h]; ring
  intro i j
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => sq_nonneg (A i j - 1 / (n:ℝ))))).mp hdev i (Finset.mem_univ _)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A i j - 1 / (n:ℝ)))).mp hall j
    (Finset.mem_univ _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

theorem k2_case {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (hn : 3 ≤ n)
    (h : subpermanents (negativeTransform A) 2 = subpermanents A 2) :
    ∀ i j, A i j = 1 / (n : ℝ) := by
  obtain ⟨_, hr, hc⟩ := hA
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hBr : ∀ i, ∑ j, negativeTransform A i j = 1 := by
    intro i
    simp only [negativeTransform, ← Finset.sum_div, Finset.sum_sub_distrib, hr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have hBc : ∀ j, ∑ i, negativeTransform A i j = 1 := by
    intro j
    simp only [negativeTransform, ← Finset.sum_div, Finset.sum_sub_distrib, hc, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have eA := subperm_two_ds A hr hc
  have eB := subperm_two_ds _ hBr hBc
  set q := ∑ i, ∑ j, (A i j)^2 with hq
  have hsumA : ∑ i, ∑ j, A i j = n := by
    simp [hr]
  have hB2 : ∑ i, ∑ j, (negativeTransform A i j)^2 = ((n:ℝ)^2 - 2 * n + q) / ((n:ℝ) - 1)^2 := by
    simp only [negativeTransform, div_pow, ← Finset.sum_div]
    congr 1
    have : ∀ i j, (1 - A i j)^2 = 1 - 2 * A i j + (A i j)^2 := fun i j => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq]
    ring
  have hq1 : q = 1 := by
    rw [h, hB2] at eB
    have e2 : ((n:ℝ)^2 - 2 * n + q) / ((n:ℝ) - 1)^2 = q := by linarith
    rw [div_eq_iff (pow_ne_zero 2 h1)] at e2
    have : ((n:ℝ)^2 - 2*n) * (q - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h3 | h3
    · nlinarith
    · linarith
  have hdev : ∑ i, ∑ j, (A i j - 1 / (n:ℝ))^2 = 0 := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have : ∀ i j, (A i j - 1 / (n:ℝ))^2 = (A i j)^2 - 2 / n * A i j + 1 / (n:ℝ)^2 := fun i j => by
      field_simp; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hq, hq1]
    field_simp
    ring
  intro i j
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => sq_nonneg (A i j - 1 / (n:ℝ))))).mp hdev i (Finset.mem_univ _)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A i j - 1 / (n:ℝ)))).mp hall j
    (Finset.mem_univ _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

theorem k3_case {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (hn : 4 ≤ n)
    (h : subpermanents (negativeTransform A) 3 = subpermanents A 3) :
    ∀ i j, A i j = 1 / (n : ℝ) := by
  have hBds := negativeTransform_ds A hA (by omega)
  obtain ⟨h0, hr, hc⟩ := hA
  obtain ⟨_, hBr, hBc⟩ := hBds
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have eA := subperm_three_ds A hr hc
  have eB := subperm_three_ds _ hBr hBc
  set q := ∑ i, ∑ j, (A i j)^2 with hq
  set w := ∑ i, ∑ j, (A i j)^3 with hw
  have hB2 : ∑ i, ∑ j, (negativeTransform A i j)^2 = ((n:ℝ)^2 - 2 * n + q) / ((n:ℝ) - 1)^2 := by
    simp only [negativeTransform, div_pow, ← Finset.sum_div]
    congr 1
    have : ∀ i j, (1 - A i j)^2 = 1 - 2 * A i j + (A i j)^2 := fun i j => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq]
    ring
  have hB3 : ∑ i, ∑ j, (negativeTransform A i j)^3 = ((n:ℝ)^2 - 3 * n + 3 * q - w) / ((n:ℝ) - 1)^3 := by
    simp only [negativeTransform, div_pow, ← Finset.sum_div]
    congr 1
    have : ∀ i j, (1 - A i j)^3 = 1 - 3 * A i j + 3 * (A i j)^2 - (A i j)^3 := fun i j => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq, hw]
    ring
  rw [h, hB2, hB3] at eB
  have hq1 : 1 ≤ q := by
    have := p2_dev A hr (by omega)
    have : 0 ≤ ∑ i, ∑ j, (A i j - 1 / (n:ℝ))^2 := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    linarith
  have hw1 := p3_bound A h0 hr (by omega)
  rw [← hq, ← hw] at hw1
  have hN : (3*n^4 - 21*n^3 + 42*n^2 - 24*n - 12) * q + (4*n^3 - 12*n^2 + 12*n) * w
      + (-3*n^4 + 21*n^3 - 46*n^2 + 36*n) = (0:ℝ) := by
    have e := eA.symm.trans eB
    field_simp at e
    linear_combination e
  have hm : 0 ≤ (n:ℝ) - 4 := by linarith
  have hpos : 0 < 3*(n:ℝ)^4 - 21*n^3 + 50*n^2 - 48*n + 12 := by
    have e : 3*(n:ℝ)^4 - 21*n^3 + 50*n^2 - 48*n + 12 = 3*((n:ℝ)-4)^4 + 27*((n:ℝ)-4)^3 + 86*((n:ℝ)-4)^2 + 112*((n:ℝ)-4) + 44 := by ring
    rw [e]
    have := pow_nonneg hm 4
    have := pow_nonneg hm 3
    have := pow_nonneg hm 2
    linarith
  have hc2 : 0 < 4*(n:ℝ)^3 - 12*n^2 + 12*n := by
    have e : 4*(n:ℝ)^3 - 12*n^2 + 12*n = 4*((n:ℝ)-4)^3 + 36*((n:ℝ)-4)^2 + 108*((n:ℝ)-4) + 112 := by ring
    rw [e]
    have := pow_nonneg hm 3
    have := pow_nonneg hm 2
    linarith
  have hq2 : q ≤ 1 := by
    by_contra hcon
    have hcon' : 1 < q := lt_of_not_ge hcon
    have h5 := mul_le_mul_of_nonneg_left hw1 hc2.le
    have h6 := mul_pos (mul_pos hpos (sub_pos.mpr hcon')) (by linarith : (0:ℝ) < n)
    nlinarith
  exact eq_of_p2 A hr (by omega) (le_antisymm hq2 hq1)

theorem prod_one_sub_expand {k : ℕ} (x : Fin k → ℝ) :
    ∏ i, (1 - x i) = ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ)^t.card * ∏ i ∈ t, x i := by
  have h := Finset.prod_add (fun i => -x i) (fun _ => (1:ℝ)) (Finset.univ : Finset (Fin k))
  simp only [Finset.prod_const_one, mul_one] at h
  rw [show (∏ i, (1 - x i)) = ∏ i, (-x i + 1) from Finset.prod_congr rfl (fun i _ => by ring), h]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.prod_neg]

def fibre_equiv {n k : ℕ} (t : Finset (Fin k)) (h : t ↪ Fin n) :
    {g : Fin k ↪ Fin n // ∀ i : t, g i = h i} ≃ ({i // i ∉ t} ↪ {y // y ∉ Set.range h}) where
  toFun g := ⟨fun i => ⟨g.1 i.1, by
      rintro ⟨j, hj⟩
      rw [← g.2 j] at hj
      have := g.1.injective hj
      exact i.2 (this ▸ j.2)⟩, by
      intro a b hab
      simp only [Subtype.mk.injEq] at hab
      exact Subtype.ext (g.1.injective hab)⟩
  invFun e := ⟨⟨fun i => if hi : i ∈ t then h ⟨i, hi⟩ else (e ⟨i, hi⟩).1, by
      intro a b hab
      by_cases ha : a ∈ t <;> by_cases hb : b ∈ t <;> simp only [ha, hb, dite_true, dite_false] at hab
      · have := h.injective hab; simpa using this
      · exact absurd ⟨_, hab⟩ (e ⟨b, hb⟩).2
      · exact absurd ⟨_, hab.symm⟩ (e ⟨a, ha⟩).2
      · have := e.injective (Subtype.ext hab); simpa using this⟩, by
      intro i
      show (if hi : (i : Fin k) ∈ t then h ⟨i, hi⟩ else (e ⟨i, hi⟩).1) = h i
      rw [dif_pos i.2]⟩
  left_inv g := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    by_cases hi : i ∈ t
    · show (if hi : i ∈ t then h ⟨i, hi⟩ else _) = _
      rw [dif_pos hi, ← g.2 ⟨i, hi⟩]
    · show (if hi : i ∈ t then h ⟨i, hi⟩ else _) = _
      rw [dif_neg hi]; rfl
  right_inv e := by
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    show (if hi : (i : Fin k) ∈ t then h ⟨i, hi⟩ else (e ⟨i, hi⟩).1) = _
    rw [dif_neg i.2]

theorem fibre_card {n k : ℕ} (t : Finset (Fin k)) (h : t ↪ Fin n) :
    Fintype.card {g : Fin k ↪ Fin n // ∀ i : t, g i = h i} = (n - t.card).descFactorial (k - t.card) := by
  rw [Fintype.card_congr (fibre_equiv t h), Fintype.card_embedding_eq]
  congr 1
  · rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective h.injective]
    simp
  · rw [Fintype.card_subtype_compl]
    simp

theorem sum_emb_restrict {n k : ℕ} (t : Finset (Fin k)) (F : (t → Fin n) → ℝ) :
    ∑ g : Fin k ↪ Fin n, F (fun i => g i) =
      ((n - t.card).descFactorial (k - t.card) : ℝ) * ∑ h : t ↪ Fin n, F h := by
  classical
  let r : (Fin k ↪ Fin n) → (t ↪ Fin n) := fun g => ⟨fun i => g i, fun a b hab => Subtype.ext (g.injective hab)⟩
  rw [← Finset.sum_fiberwise Finset.univ r (fun g => F (fun i => g i)), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have e : ∀ g ∈ Finset.univ.filter (fun g => r g = h), F (fun i => g i) = F h := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [← hg]; rfl
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [← fibre_card t h, Fintype.card_subtype]
  congr 2
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro rfl i; rfl
  · intro hg; apply Function.Embedding.ext; intro i; exact hg i


theorem sum_emb_prod_one_sub {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ f : Fin k ↪ Fin n, ∑ g : Fin k ↪ Fin n, ∏ i, (1 - A (g i) (f i)) =
      ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ)^t.card *
        (((n - t.card).descFactorial (k - t.card) : ℝ)^2 *
          ∑ f : t ↪ Fin n, ∑ g : t ↪ Fin n, ∏ i : t, A (g i) (f i)) := by
  simp only [prod_one_sub_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl (fun f _ => Finset.sum_comm)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [← Finset.mul_sum]
  congr 1
  have h1 : ∀ f g : Fin k ↪ Fin n, ∏ i ∈ t, A (g i) (f i) = ∏ i : t, A (g i) (f i) := fun f g =>
    (Finset.prod_coe_sort t (fun i => A (g i) (f i))).symm
  simp only [h1]
  have h2 : ∀ g : Fin k ↪ Fin n, ∑ f : Fin k ↪ Fin n, ∏ i : t, A (g i) (f i) =
      ((n - t.card).descFactorial (k - t.card) : ℝ) * ∑ h : t ↪ Fin n, ∏ i : t, A (g i) (h i) :=
    fun g => sum_emb_restrict t (fun h => ∏ i : t, A (g i) (h i))
  rw [Finset.sum_congr rfl (fun g _ => h2 g), ← Finset.mul_sum]
  rw [sum_emb_restrict t (fun g' => ∑ h : t ↪ Fin n, ∏ i : t, A (g' i) (h i))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (t ↪ Fin n)))]
  ring

theorem sum_emb_subset {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : Finset (Fin k)) :
    ∑ f : t ↪ Fin n, ∑ g : t ↪ Fin n, ∏ i : t, A (g i) (f i) =
      (t.card.factorial : ℝ) * subpermanents A t.card := by
  rw [subperm_sym]
  let e : (t ↪ Fin n) ≃ (Fin t.card ↪ Fin n) := Equiv.embeddingCongr t.equivFin (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ (fun f => ?_)
  refine Fintype.sum_equiv e _ _ (fun g => ?_)
  rw [← Equiv.prod_comp t.equivFin.symm]
  simp [e]

theorem negT_expansion {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) :
    ((n:ℝ) - 1)^k * ((k.factorial : ℝ) * subpermanents (negativeTransform A) k) =
      ∑ r ∈ Finset.range (k+1), ((k.choose r : ℝ) * ((-1 : ℝ)^r *
        (((n - r).descFactorial (k - r) : ℝ)^2 * ((r.factorial : ℝ) * subpermanents A r)))) := by
  have hn' : (n:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [subperm_sym, Finset.mul_sum]
  have e1 : ∀ f g : Fin k ↪ Fin n, ((n:ℝ) - 1)^k * ∏ i, negativeTransform A (g i) (f i) =
      ∏ i, (1 - A (g i) (f i)) := by
    intro f g
    simp only [negativeTransform, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    field_simp
  simp only [Finset.mul_sum, e1]
  rw [sum_emb_prod_one_sub]
  simp only [sum_emb_subset]
  have := Finset.sum_powerset_apply_card (f := fun m => (-1 : ℝ)^m *
        (((n - m).descFactorial (k - m) : ℝ)^2 * ((m.factorial : ℝ) * subpermanents A m)))
        (x := (Finset.univ : Finset (Fin k)))
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

theorem prod_affine_expand {k : ℕ} (c d : ℝ) (x : Fin k → ℝ) :
    ∏ i, (c + d * x i) = ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset,
      c^(k - t.card) * d^t.card * ∏ i ∈ t, x i := by
  have h := Finset.prod_add (fun i => d * x i) (fun _ => c) (Finset.univ : Finset (Fin k))
  rw [show (∏ i, (c + d * x i)) = ∏ i, (d * x i + c) from Finset.prod_congr rfl (fun i _ => by ring), h]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin]
  ring

theorem sum_emb_prod_affine {n k : ℕ} (c d : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ f : Fin k ↪ Fin n, ∑ g : Fin k ↪ Fin n, ∏ i, (c + d * A (g i) (f i)) =
      ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset, c^(k - t.card) * d^t.card *
        (((n - t.card).descFactorial (k - t.card) : ℝ)^2 *
          ∑ f : t ↪ Fin n, ∑ g : t ↪ Fin n, ∏ i : t, A (g i) (f i)) := by
  simp only [prod_affine_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl (fun f _ => Finset.sum_comm)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [← Finset.mul_sum]
  congr 1
  have h1 : ∀ f g : Fin k ↪ Fin n, ∏ i ∈ t, A (g i) (f i) = ∏ i : t, A (g i) (f i) := fun f g =>
    (Finset.prod_coe_sort t (fun i => A (g i) (f i))).symm
  simp only [h1]
  have h2 : ∀ g : Fin k ↪ Fin n, ∑ f : Fin k ↪ Fin n, ∏ i : t, A (g i) (f i) =
      ((n - t.card).descFactorial (k - t.card) : ℝ) * ∑ h : t ↪ Fin n, ∏ i : t, A (g i) (h i) :=
    fun g => sum_emb_restrict t (fun h => ∏ i : t, A (g i) (h i))
  rw [Finset.sum_congr rfl (fun g _ => h2 g), ← Finset.mul_sum]
  rw [sum_emb_restrict t (fun g' => ∑ h : t ↪ Fin n, ∏ i : t, A (g' i) (h i))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (t ↪ Fin n)))]
  ring

theorem affine_expansion {n k : ℕ} (c d : ℝ) (A M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, M i j = c + d * A i j) :
    (k.factorial : ℝ) * subpermanents M k =
      ∑ r ∈ Finset.range (k+1), ((k.choose r : ℝ) * (c^(k - r) * d^r *
        (((n - r).descFactorial (k - r) : ℝ)^2 * ((r.factorial : ℝ) * subpermanents A r)))) := by
  rw [subperm_sym]
  simp only [hM]
  rw [sum_emb_prod_affine]
  simp only [sum_emb_subset]
  have := Finset.sum_powerset_apply_card (f := fun m => c^(k - m) * d^m *
        (((n - m).descFactorial (k - m) : ℝ)^2 * ((m.factorial : ℝ) * subpermanents A m)))
        (x := (Finset.univ : Finset (Fin k)))
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

theorem sum_emb_one {α : Type*} [Fintype α] (F : α → ℝ) :
    ∑ e : Fin 1 ↪ α, F (e 0) = ∑ a, F a := by
  let E : (Fin 1 ↪ α) ≃ α :=
    { toFun := fun e => e 0
      invFun := fun a => ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩
      left_inv := fun e => by ext i; fin_cases i; rfl
      right_inv := fun a => rfl }
  exact Fintype.sum_equiv E _ _ (fun _ => rfl)

theorem subperm_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    subpermanents A 1 = ∑ i, ∑ j, A i j := by
  have h := subperm_sym A 1
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, Fin.prod_univ_one] at h
  rw [h, sum_emb_one (fun a => ∑ g : Fin 1 ↪ Fin n, A (g 0) a)]
  rw [Finset.sum_congr rfl (fun a _ => sum_emb_one (fun b => A b a))]
  exact Finset.sum_comm

theorem subperm_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    subpermanents A 0 = 1 := by
  have h := subperm_sym A 0
  simp at h
  simpa using h

theorem diff_formula {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) :
    (k.factorial : ℝ) * (subpermanents (negativeTransform A) k - subpermanents A k) =
      ∑ r ∈ Finset.range (k+1), ((k.choose r : ℝ) * ((1 / (n:ℝ))^(k - r) * ((-1 / ((n:ℝ) - 1))^r - 1) *
        (((n - r).descFactorial (k - r) : ℝ)^2 * ((r.factorial : ℝ) *
          subpermanents (fun i j => A i j - 1 / (n:ℝ)) r)))) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n:ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n:ℝ) ≠ 0 := by linarith
  have eA := affine_expansion (k := k) (1 / (n:ℝ)) 1 (fun i j => A i j - 1 / (n:ℝ)) A
    (fun i j => by ring)
  have eB := affine_expansion (k := k) (1 / (n:ℝ)) (-1 / ((n:ℝ) - 1)) (fun i j => A i j - 1 / (n:ℝ))
    (negativeTransform A) (fun i j => by simp only [negativeTransform]; field_simp; ring)
  rw [mul_sub, eA, eB, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  ring

theorem E_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, A i j = 1) (hn : 0 < n) (i : Fin n) :
    ∑ j, (A i j - 1 / (n:ℝ)) = 0 := by
  have : (n:ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, hr]; simp; field_simp; ring

theorem E_cols {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ j, ∑ i, A i j = 1) (hn : 0 < n) (j : Fin n) :
    ∑ i, (A i j - 1 / (n:ℝ)) = 0 := by
  have : (n:ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, hc]; simp; field_simp; ring

theorem subperm_one_E {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, A i j = 1) (hn : 0 < n) :
    subpermanents (fun i j => A i j - 1 / (n:ℝ)) 1 = 0 := by
  refine (subperm_one (n := n) _).trans ?_
  simp only [E_rows A hr hn, Finset.sum_const_zero]

theorem subperm_two_E {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, A i j = 1)
    (hc : ∀ j, ∑ i, A i j = 1) (hn : 0 < n) :
    2 * subpermanents (fun i j => A i j - 1 / (n:ℝ)) 2 = ∑ i, ∑ j, (A i j - 1 / (n:ℝ))^2 := by
  refine ((subperm_two_raw (n := n) _).trans (sum_two_formula (n := n) _)).trans ?_
  have h1 : ∑ i, ∑ j, (A i j - 1 / (n:ℝ)) = 0 := by simp only [E_rows A hr hn, Finset.sum_const_zero]
  have h2 : ∑ i, (∑ j, (A i j - 1 / (n:ℝ)))^2 = 0 := by simp only [E_rows A hr hn]; simp
  have h3 : ∑ j, (∑ i, (A i j - 1 / (n:ℝ)))^2 = 0 := by simp only [E_cols A hc hn]; simp
  rw [h1, h2, h3]; ring

theorem sum_emb_four {α : Type*} [Fintype α] [DecidableEq α] (F : α → α → α → α → ℝ) :
    ∑ e : Fin 4 ↪ α, F (e 0) (e 1) (e 2) (e 3) =
      ∑ a, ∑ b, ∑ c, ∑ d, if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then F a b c d else 0 := by
  let P : α × α × α × α → Prop := fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
    p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2
  let E : (Fin 4 ↪ α) ≃ {p : α × α × α × α // P p} :=
    { toFun := fun e => ⟨(e 0, e 1, e 2, e 3), by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          simpa using e.injective h⟩
      invFun := fun p => ⟨![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2], by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := p.2
        intro i j h
        fin_cases i <;> fin_cases j <;>
          simp_all [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]⟩
      left_inv := fun e => by
        ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }
  rw [Fintype.sum_equiv E (fun e => F (e 0) (e 1) (e 2) (e 3)) (fun p => F p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) (fun _ => rfl)]
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) (fun p : α × α × α × α => F p.1 p.2.1 p.2.2.1 p.2.2.2)]
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← Finset.univ_product_univ, Finset.sum_product]

theorem subperm_four_raw {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    24 * subpermanents A 4 = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ w : Fin n,
        if x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w then A x a * A y b * A z c * A w d else 0) else 0) := by
  have h := subperm_sym A 4
  simp only [Fin.prod_univ_four] at h
  rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num] at h
  rw [h]
  rw [← sum_emb_four (fun a b c d => ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ w : Fin n,
        if x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w then A x a * A y b * A z c * A w d else 0)]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  exact sum_emb_four (fun x y z w => A x (f 0) * A y (f 1) * A z (f 2) * A w (f 3))

theorem ite_distinct4 {α : Type*} [DecidableEq α] (a b c d : α) (X : ℝ) :
    (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then X else 0) =
      X - (if a = b then X else 0) - (if a = c then X else 0) - (if a = d then X else 0)
        - (if b = c then X else 0) - (if b = d then X else 0) - (if c = d then X else 0)
        + (if a = b then (if c = d then X else 0) else 0)
        + (if a = c then (if b = d then X else 0) else 0)
        + (if a = d then (if b = c then X else 0) else 0)
        + 2 * (if a = b then (if a = c then X else 0) else 0)
        + 2 * (if a = b then (if a = d then X else 0) else 0)
        + 2 * (if a = c then (if a = d then X else 0) else 0)
        + 2 * (if b = c then (if b = d then X else 0) else 0)
        - 6 * (if a = b then (if a = c then (if a = d then X else 0) else 0) else 0) := by
  by_cases h1 : a = b <;> by_cases h2 : a = c <;> by_cases h3 : a = d <;> by_cases h4 : b = c <;>
    by_cases h5 : b = d <;> by_cases h6 : c = d <;> simp_all <;> ring

theorem inner4_zero {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ j, ∑ i, E i j = 0) (a b c d : Fin n) :
    (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ w : Fin n,
        if x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w then E x a * E y b * E z c * E w d else 0) =
      (∑ x, E x a * E x b) * (∑ x, E x c * E x d) + (∑ x, E x a * E x c) * (∑ x, E x b * E x d)
      + (∑ x, E x a * E x d) * (∑ x, E x b * E x c) - 6 * ∑ x, E x a * E x b * E x c * E x d := by
  simp only [ite_distinct4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hc, mul_zero, zero_mul, Finset.sum_const_zero]
  have t1 : ∑ x, ∑ x_1, ∑ x_2, E x a * E x_1 b * E x_2 c * E x_2 d = 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hc, zero_mul]
  have t3 : ∑ i, ∑ i_1, E i a * E i_1 b * E i_1 c * E i_1 d = 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hc, zero_mul]
  have p1 : ∑ x, ∑ x_1, E x a * E x b * E x_1 c * E x_1 d = (∑ x, E x a * E x b) * (∑ x, E x c * E x d) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have p2 : ∑ x, ∑ x_1, E x a * E x_1 b * E x c * E x_1 d = (∑ x, E x a * E x c) * (∑ x, E x b * E x d) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have p3 : ∑ x, (∑ i, E x a * E i b * E i c) * E x d = (∑ x, E x a * E x d) * (∑ x, E x b * E x c) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [t1, t3, p1, p2, p3]
  ring

def G4 {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) : ℝ :=
  (∑ x, E x a * E x b) * (∑ x, E x c * E x d) + (∑ x, E x a * E x c) * (∑ x, E x b * E x d)
      + (∑ x, E x a * E x d) * (∑ x, E x b * E x c) - 6 * ∑ x, E x a * E x b * E x c * E x d

theorem G4_last {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, E i j = 0) (a b c : Fin n) :
    ∑ d, G4 E a b c d = 0 := by
  unfold G4
  have hS : ∀ c, ∑ d, ∑ x, E x c * E x d = 0 := fun c => by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hr, mul_zero, Finset.sum_const_zero]
  have hQ : ∑ d, ∑ x, E x a * E x b * E x c * E x d = 0 := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hr, mul_zero, Finset.sum_const_zero]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hS, hQ]
  ring

theorem G4_swap12 {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) : G4 E a b c d = G4 E b a c d := by
  unfold G4
  simp only [show ∀ x, E x b * E x a = E x a * E x b from fun x => mul_comm _ _]
  ring

theorem G4_swap23 {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) : G4 E a b c d = G4 E a c b d := by
  unfold G4
  simp only [show ∀ x, E x c * E x b = E x b * E x c from fun x => mul_comm _ _,
    show ∀ x, E x a * E x c * E x b * E x d = E x a * E x b * E x c * E x d from fun x => by ring]
  ring

theorem G4_swap34 {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) : G4 E a b c d = G4 E a b d c := by
  unfold G4
  simp only [show ∀ x, E x d * E x c = E x c * E x d from fun x => mul_comm _ _,
    show ∀ x, E x a * E x b * E x d * E x c = E x a * E x b * E x c * E x d from fun x => by ring]
  ring

theorem outer4 {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, E i j = 0) :
   ∑ a, ∑ b, ∑ c, ∑ d, (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then G4 E a b c d else 0) =
     ∑ a, ∑ c, G4 E a a c c + ∑ a, ∑ b, G4 E a b a b + ∑ a, ∑ b, G4 E a b b a - 6 * ∑ a, G4 E a a a a := by
  have L := G4_last E hr
  have T : ∀ a b c, ∑ d, G4 E a b d c = 0 := fun a b c => by
    simp_rw [G4_swap34 E a b _ c]; exact L a b c
  have S : ∀ a b c, ∑ d, G4 E a d b c = 0 := fun a b c => by
    simp_rw [G4_swap23 E a _ b c]; exact T a b c
  have F : ∀ a b c, ∑ d, G4 E d a b c = 0 := fun a b c => by
    simp_rw [G4_swap12 E _ a b c]; exact S a b c
  simp only [ite_distinct4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e7 : ∑ x, ∑ x_1, ∑ x_2, G4 E x x_1 x_2 x_2 = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun y _ => S x y y)
  have e11 : ∑ i, ∑ i_1, G4 E i i_1 i_1 i_1 = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun y _ => F y y y)
  simp only [L, T, S, Finset.sum_const_zero, e7, e11]
  ring

theorem subperm_four_zero {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, E i j = 0)
    (hc : ∀ j, ∑ i, E i j = 0) :
    24 * subpermanents E 4 =
      ∑ a, ∑ c, G4 E a a c c + ∑ a, ∑ b, G4 E a b a b + ∑ a, ∑ b, G4 E a b b a - 6 * ∑ a, G4 E a a a a := by
  rw [subperm_four_raw]
  simp only [inner4_zero E hc]
  exact outer4 E hr

theorem inner3_zero {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ j, ∑ i, E i j = 0) (a b c : Fin n) :
    (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x ≠ y ∧ x ≠ z ∧ y ≠ z then E x a * E y b * E z c else 0) = 2 * ∑ x, E x a * E x b * E x c := by
  simp only [ite_distinct3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hc, mul_zero, zero_mul, Finset.sum_const_zero]
  have t1 : ∑ x, ∑ x_1, E x a * E x_1 b * E x_1 c = 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hc, zero_mul]
  simp only [t1]
  ring

theorem subperm_three_zero {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, E i j = 0)
    (hc : ∀ j, ∑ i, E i j = 0) :
    6 * subpermanents E 3 = 4 * ∑ i, ∑ j, (E i j)^3 := by
  rw [subperm_three_raw]
  simp only [inner3_zero E hc]
  simp only [ite_distinct3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have u1 : ∑ i, ∑ i_1, ∑ i_2, ∑ x, E x i * E x i_1 * E x i_2 = 0 := by
    rw [sum4_comm]; simp_rw [← Finset.mul_sum, hr, mul_zero, Finset.sum_const_zero]
  have u2 : ∑ i, ∑ i_1, ∑ x, E x i * E x i * E x i_1 = 0 := by
    rw [sum3_comm]; simp_rw [← Finset.mul_sum, hr, mul_zero, Finset.sum_const_zero]
  have u3 : ∑ i, ∑ i_1, ∑ x, E x i * E x i_1 * E x i = 0 := by
    rw [sum3_comm]
    simp_rw [show ∀ x i i_1, E x i * E x i_1 * E x i = E x i * E x i * E x i_1 from fun _ _ _ => by ring]
    simp_rw [← Finset.mul_sum, hr, mul_zero, Finset.sum_const_zero]
  have u4 : ∑ i, ∑ i_1, ∑ x, E x i * E x i_1 * E x i_1 = 0 := by
    rw [sum3_comm, Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
    simp_rw [show ∀ x i i_1, E x i * E x i_1 * E x i_1 = E x i_1 * E x i_1 * E x i from fun _ _ _ => by ring]
    simp_rw [← Finset.mul_sum, hr, mul_zero, Finset.sum_const_zero]
  have u5 : ∑ i, ∑ x, E x i * E x i * E x i = ∑ i, ∑ j, (E i j)^3 := by
    rw [Finset.sum_comm]; simp_rw [pow_three, mul_assoc]
  rw [u1, u2, u3, u4, u5]; ring

theorem diff4 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hn : 5 ≤ n) (hr : ∀ i, ∑ j, A i j = 1) :
    (24 : ℝ) * (subpermanents (negativeTransform A) 4 - subpermanents A 4) =
      6 * (1 / (n:ℝ))^2 * ((-1 / ((n:ℝ) - 1))^2 - 1) * (((n - 2).descFactorial 2 : ℝ)^2 *
          (2 * subpermanents (fun i j => A i j - 1 / (n:ℝ)) 2))
      + 4 * (1 / (n:ℝ)) * ((-1 / ((n:ℝ) - 1))^3 - 1) * (((n - 3 : ℕ) : ℝ)^2 *
          (6 * subpermanents (fun i j => A i j - 1 / (n:ℝ)) 3))
      + ((-1 / ((n:ℝ) - 1))^4 - 1) * (24 * subpermanents (fun i j => A i j - 1 / (n:ℝ)) 4) := by
  have h := diff_formula (k := 4) A (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [subperm_one_E A hr (by omega), show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num] at h
  rw [h]
  have c1 : ((Nat.choose 4 2 : ℕ) : ℝ) = 6 := by norm_num [Nat.choose]
  have c2 : ((Nat.choose 4 3 : ℕ) : ℝ) = 4 := by norm_num [Nat.choose]
  have c3 : ((Nat.choose 4 4 : ℕ) : ℝ) = 1 := by norm_num
  have f2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have f3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  have d3 : (n - 3).descFactorial (4 - 3) = n - 3 := by simp
  have d4 : (n - 4).descFactorial (4 - 4) = 1 := by simp
  rw [c1, c2, c3, f2, f3, d3, d4]
  simp only [show (4:ℕ) - 2 = 2 from rfl, show (4:ℕ) - 3 = 1 from rfl, show (4:ℕ) - 4 = 0 from rfl,
    show (4:ℕ) - 0 = 4 from rfl, show (4:ℕ) - 1 = 3 from rfl]
  ring

theorem sigma4_lower {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, E i j = 0)
    (hc : ∀ j, ∑ i, E i j = 0) :
    -18 * ∑ x, (∑ a, E x a * E x a)^2 - 18 * ∑ a, (∑ x, E x a * E x a)^2 ≤ 24 * subpermanents E 4 := by
  rw [subperm_four_zero E hr hc]
  have e2 : ∑ a, ∑ b, G4 E a b a b = ∑ a, ∑ c, G4 E a a c c := by
    simp_rw [G4_swap23 E _ _ _ _]
  have e3 : ∑ a, ∑ b, G4 E a b b a = ∑ a, ∑ c, G4 E a a c c := by
    simp_rw [G4_swap34 E _ _ _ _]
    exact e2
  have t1 : ∀ a c, -6 * ∑ x, E x a * E x a * E x c * E x c ≤ G4 E a a c c := by
    intro a c
    unfold G4
    have h1 : 0 ≤ ∑ x, E x a * E x a := Finset.sum_nonneg (fun x _ => mul_self_nonneg _)
    have h2 : 0 ≤ ∑ x, E x c * E x c := Finset.sum_nonneg (fun x _ => mul_self_nonneg _)
    have := mul_nonneg h1 h2
    have := mul_self_nonneg (∑ x, E x a * E x c)
    linarith
  have s1 : -6 * ∑ x, (∑ a, E x a * E x a)^2 ≤ ∑ a, ∑ c, G4 E a a c c := by
    have : ∑ x, (∑ a, E x a * E x a)^2 = ∑ a, ∑ c, ∑ x, E x a * E x a * E x c * E x c := by
      rw [sum3_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    rw [this, Finset.mul_sum]
    refine Finset.sum_le_sum (fun a _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun c _ => t1 a c)
  have s4 : ∑ a, G4 E a a a a ≤ 3 * ∑ a, (∑ x, E x a * E x a)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun a _ => ?_)
    unfold G4
    have : 0 ≤ ∑ x, E x a * E x a * E x a * E x a :=
      Finset.sum_nonneg (fun x _ => by nlinarith [mul_self_nonneg (E x a * E x a)])
    nlinarith
  rw [e2, e3]
  linarith

theorem row_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h0 : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j = 1) (hn : 0 < n) :
    ∑ x, (∑ a, (A x a - 1 / (n:ℝ)) * (A x a - 1 / (n:ℝ)))^2 ≤
      (1 - 1 / (n:ℝ)) * ∑ x, ∑ a, (A x a - 1 / (n:ℝ)) * (A x a - 1 / (n:ℝ)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun x _ => ?_)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hle : ∀ j, A x j ≤ 1 := by
    intro j
    rw [← hr x]
    exact Finset.single_le_sum (fun j _ => h0 x j) (Finset.mem_univ j)
  have e : ∑ a, (A x a - 1 / (n:ℝ)) * (A x a - 1 / (n:ℝ)) = ∑ a, A x a * A x a - 1 / n := by
    have : ∀ j, (A x j - 1 / (n:ℝ)) * (A x j - 1 / (n:ℝ)) = A x j * A x j - 2 / n * A x j + 1 / (n:ℝ)^2 := fun j => by
      field_simp; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have h1 : ∑ a, A x a * A x a ≤ 1 := by
    rw [← hr x]
    exact Finset.sum_le_sum (fun j _ => by nlinarith [h0 x j, hle j])
  have h2 : 0 ≤ ∑ a, (A x a - 1 / (n:ℝ)) * (A x a - 1 / (n:ℝ)) := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  set ρ := ∑ a, (A x a - 1 / (n:ℝ)) * (A x a - 1 / (n:ℝ))
  have h3 : ρ ≤ 1 - 1 / n := by linarith
  nlinarith

theorem p3E_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h0 : ∀ i j, 0 ≤ A i j) :
    -(1 / (n:ℝ)) * ∑ i, ∑ j, (A i j - 1 / (n:ℝ))^2 ≤ ∑ i, ∑ j, (A i j - 1 / (n:ℝ))^3 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have := h0 i j
  nlinarith [sq_nonneg (A i j - 1 / (n:ℝ))]

theorem k4_large {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (hn : 7 ≤ n)
    (h : subpermanents (negativeTransform A) 4 = subpermanents A 4) :
    ∀ i j, A i j = 1 / (n : ℝ) := by
  obtain ⟨h0, hr, hc⟩ := hA
  have hn0 : 0 < n := by omega
  have hx : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hd := diff4 A (by omega) hr
  rw [h, sub_self, mul_zero] at hd
  have h2 := subperm_two_E A hr hc hn0
  have h3 := subperm_three_zero (fun i j => A i j - 1 / (n:ℝ)) (E_rows A hr hn0) (E_cols A hc hn0)
  have h4 := sigma4_lower (fun i j => A i j - 1 / (n:ℝ)) (E_rows A hr hn0) (E_cols A hc hn0)
  beta_reduce at h3 h4
  rw [h2, h3] at hd
  have hR := row_bound A h0 hr hn0
  have hC := row_bound (fun i j => A j i) (fun i j => h0 j i) hc hn0
  beta_reduce at hC
  have hp3 := p3E_bound A h0
  have hD2 : (((n - 2).descFactorial 2 : ℕ) : ℝ) = ((n:ℝ) - 2) * ((n:ℝ) - 3) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    rw [show m + 7 - 2 = m + 5 by omega]
    simp [Nat.descFactorial]; ring
  have hD3 : (((n - 3 : ℕ)) : ℝ) = (n:ℝ) - 3 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    rw [show m + 7 - 3 = m + 4 by omega]
    simp; ring
  rw [hD2, hD3] at hd
  have hpd := p2_dev A hr hn0
  set x : ℝ := (n:ℝ) with hxdef
  set P2 := ∑ i, ∑ j, (A i j - 1 / x)^2 with hP2
  have eP : ∑ x_1, ∑ a, (A x_1 a - 1 / x) * (A x_1 a - 1 / x) = P2 := by
    simp only [hP2, sq]
  have eP' : ∑ x_1, ∑ a, (A a x_1 - 1 / x) * (A a x_1 - 1 / x) = P2 := by
    rw [Finset.sum_comm]; exact eP
  rw [eP] at hR
  rw [eP'] at hC
  set R := ∑ x_1, (∑ a, (A x_1 a - 1 / x) * (A x_1 a - 1 / x))^2 with hRdef
  set C := ∑ x_1, (∑ a, (A a x_1 - 1 / x) * (A a x_1 - 1 / x))^2 with hCdef
  set P3 := ∑ i, ∑ j, (A i j - 1 / x)^3 with hP3
  set Y := 24 * subpermanents (fun i j => A i j - 1 / x) 4 with hY
  set a := 4 * (1/x) * ((-1/(x-1))^3 - 1) with ha
  set b := (-1/(x-1))^4 - 1 with hb
  set c := 6 * (1/x)^2 * ((-1/(x-1))^2 - 1) with hcdef
  clear_value P2 P3 Y a b c R C
  have h1x : 0 < x - 1 := by linarith
  have hxpos : 0 < x := by linarith
  have ha0 : 0 < 1/(x-1) := by positivity
  have hb1 : 1/(x-1) < 1 := by rw [div_lt_one h1x]; linarith
  have hc3 : (-1/(x-1))^3 - 1 < 0 := by
    rw [neg_div, neg_pow, show (-1:ℝ)^3 = -1 by norm_num]
    have := pow_pos ha0 3
    linarith
  have hc4 : b < 0 := by
    rw [hb, neg_div, neg_pow, show (-1:ℝ)^4 = 1 by norm_num, one_mul]
    have : (1/(x-1))^4 < 1 := pow_lt_one₀ ha0.le hb1 (by norm_num)
    linarith
  have ha' : a ≤ 0 := by
    have : 0 < 4 * (1/x) := by positivity
    rw [ha]; nlinarith
  have i1 : (x-3)^2*(4*(-(1/x)*P2)) ≤ (x-3)^2*(4*P3) := by gcongr
  have i2 := mul_le_mul_of_nonpos_left i1 ha'
  have i3 : -36*(1-1/x)*P2 ≤ Y := by linarith
  have i4 := mul_le_mul_of_nonpos_left i3 hc4.le
  have hK : c*((x-2)*(x-3))^2 + a*((x-3)^2*(4*(-(1/x)))) + b*(-36*(1-1/x)) =
      -2 * (3*x^5 - 39*x^4 + 181*x^3 - 429*x^2 + 522*x - 252) / (x-1)^3 := by
    have h1 : x - 1 ≠ 0 := by linarith
    have h2 : x ≠ 0 := by linarith
    rw [hcdef, ha, hb]
    field_simp
    ring
  have hpos : 0 < 3*x^5 - 39*x^4 + 181*x^3 - 429*x^2 + 522*x - 252 := by
    have hm : 0 ≤ x - 7 := by linarith
    have e : 3*x^5 - 39*x^4 + 181*x^3 - 429*x^2 + 522*x - 252 =
      3*(x-7)^5 + 66*(x-7)^4 + 559*(x-7)^3 + 2196*(x-7)^2 + 3630*(x-7) + 1246 := by ring
    rw [e]; positivity
  have hKneg : c*((x-2)*(x-3))^2 + a*((x-3)^2*(4*(-(1/x)))) + b*(-36*(1-1/x)) < 0 := by
    rw [hK]
    have : 0 < (x-1)^3 := by positivity
    apply div_neg_of_neg_of_pos _ this
    linarith
  have hlin : 0 ≤ P2 * (c*((x-2)*(x-3))^2 + a*((x-3)^2*(4*(-(1/x)))) + b*(-36*(1-1/x))) := by
    have e1 : a * ((x-3)^2*(4*(-(1/x)*P2))) = P2 * (a*((x-3)^2*(4*(-(1/x))))) := by ring
    have e2 : b * (-36*(1-1/x)*P2) = P2 * (b*(-36*(1-1/x))) := by ring
    have e3 : c * (((x-2)*(x-3))^2 * P2) = P2 * (c*((x-2)*(x-3))^2) := by ring
    have e4 : P2 * (c*((x-2)*(x-3))^2 + a*((x-3)^2*(4*(-(1/x)))) + b*(-36*(1-1/x))) =
      P2 * (c*((x-2)*(x-3))^2) + P2 * (a*((x-3)^2*(4*(-(1/x))))) + P2 * (b*(-36*(1-1/x))) := by ring
    rw [e4, ← e1, ← e2, ← e3]
    linarith
  have hP2nn : 0 ≤ P2 := by
    rw [hP2]; exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hP20 : P2 = 0 := by
    by_contra hne
    have : 0 < P2 := lt_of_le_of_ne hP2nn (Ne.symm hne)
    have := mul_neg_of_pos_of_neg this hKneg
    linarith
  exact eq_of_p2 A hr hn0 (by linarith)

theorem sigma4_lower2 {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ j, E i j = 0)
    (hc : ∀ j, ∑ i, E i j = 0) :
    -15 * ∑ x, (∑ a, E x a * E x a)^2 - 12 * ∑ a, (∑ x, E x a * E x a)^2
      + 36 * ∑ a, ∑ x, E x a * E x a * E x a * E x a ≤ 24 * subpermanents E 4 := by
  rw [subperm_four_zero E hr hc]
  have e2 : ∑ a, ∑ b, G4 E a b a b = ∑ a, ∑ c, G4 E a a c c := by
    simp_rw [G4_swap23 E _ _ _ _]
  have e3 : ∑ a, ∑ b, G4 E a b b a = ∑ a, ∑ c, G4 E a a c c := by
    simp_rw [G4_swap34 E _ _ _ _]
    exact e2
  have t1 : ∀ a c, (∑ x, E x a * E x a) * (∑ x, E x c * E x c) + 2 * (if a = c then (∑ x, E x a * E x a)^2 else 0)
      - 6 * ∑ x, E x a * E x a * E x c * E x c ≤ G4 E a a c c := by
    intro a c
    unfold G4
    by_cases hac : a = c
    · subst hac; simp only [if_true]; nlinarith
    · simp only [hac, if_false]
      have := mul_self_nonneg (∑ x, E x a * E x c)
      linarith
  have hR : ∑ x, (∑ a, E x a * E x a)^2 = ∑ a, ∑ c, ∑ x, E x a * E x a * E x c * E x c := by
    rw [sum3_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have s1 : (∑ a, ∑ x, E x a * E x a)^2 + 2 * ∑ a, (∑ x, E x a * E x a)^2
      - 6 * ∑ x, (∑ a, E x a * E x a)^2 ≤ ∑ a, ∑ c, G4 E a a c c := by
    have hs := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => t1 a c))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at hs
    rw [hR, sq, Finset.sum_mul_sum]
    simpa [Finset.mul_sum] using hs
  have s4 : ∑ a, G4 E a a a a = 3 * ∑ a, (∑ x, E x a * E x a)^2 - 6 * ∑ a, ∑ x, E x a * E x a * E x a * E x a := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    unfold G4; ring
  have hP : ∑ x, (∑ a, E x a * E x a)^2 ≤ (∑ a, ∑ x, E x a * E x a)^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun x _ => Finset.sum_nonneg (fun a _ => mul_self_nonneg _))
  rw [e2, e3, s4]
  linarith

theorem row_cube {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h0 : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j = 1) (hn : 0 < n) :
    ∑ x, (∑ a, (A x a - 1 / (n:ℝ)) * (A x a - 1 / (n:ℝ)))^2 ≤
      ∑ x, ∑ a, ((A x a)^3 - 2 / (n:ℝ) * (A x a)^2 + A x a / (n:ℝ)^2) := by
  refine Finset.sum_le_sum (fun x _ => ?_)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e : ∑ a, (A x a - 1 / (n:ℝ)) * (A x a - 1 / (n:ℝ)) = ∑ a, (A x a)^2 - 1 / n := by
    have : ∀ j, (A x j - 1 / (n:ℝ)) * (A x j - 1 / (n:ℝ)) = (A x j)^2 - 2 / n * A x j + 1 / (n:ℝ)^2 := fun j => by
      field_simp; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have e2 : ∑ a, ((A x a)^3 - 2 / (n:ℝ) * (A x a)^2 + A x a / (n:ℝ)^2) =
      ∑ a, (A x a)^3 - 2 / (n:ℝ) * ∑ a, (A x a)^2 + 1 / (n:ℝ)^2 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, hr]
  rw [e, e2]
  have cs : (∑ a, (A x a)^2)^2 ≤ (∑ a, A x a) * ∑ a, (A x a)^3 := by
    have key : 0 ≤ ∑ a, ∑ b, A x a * A x b * (A x a - A x b)^2 :=
      Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
        mul_nonneg (mul_nonneg (h0 x a) (h0 x b)) (sq_nonneg _)))
    have ex : ∑ a, ∑ b, A x a * A x b * (A x a - A x b)^2 =
        2 * ((∑ a, A x a) * ∑ a, (A x a)^3) - 2 * (∑ a, (A x a)^2)^2 := by
      have : ∀ a b, A x a * A x b * (A x a - A x b)^2 =
          A x a * (A x b)^3 + (A x a)^3 * A x b - 2 * ((A x a)^2 * (A x b)^2) := fun a b => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sq (∑ a, (A x a)^2), Finset.sum_mul_sum]
      simp only [← Finset.sum_mul]
      ring
    linarith
  rw [hr x, one_mul] at cs
  have : (∑ a, (A x a)^2 - 1 / (n:ℝ))^2 = (∑ a, (A x a)^2)^2 - 2 / (n:ℝ) * ∑ a, (A x a)^2 + 1 / (n:ℝ)^2 := by ring
  rw [this]
  linarith

theorem k4_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (hn : 5 ≤ n)
    (h : subpermanents (negativeTransform A) 4 = subpermanents A 4)
    (hent : ∀ p : ℝ, 6 * (1 / (n:ℝ))^2 * ((-1 / ((n:ℝ) - 1))^2 - 1) * (((n - 2).descFactorial 2 : ℕ) : ℝ)^2 * (p - 1/(n:ℝ))^2
      + 4 * (1 / (n:ℝ)) * ((-1 / ((n:ℝ) - 1))^3 - 1) * (((n - 3 : ℕ) : ℝ))^2 * 4 * (p - 1/(n:ℝ))^3
      + ((-1 / ((n:ℝ) - 1))^4 - 1) * (36 * (p - 1/(n:ℝ))^4 - 27 * (p^3 - 2 / (n:ℝ) * p^2 + p / (n:ℝ)^2))
      ≤ -(p - 1/(n:ℝ))^2) :
    ∀ i j, A i j = 1 / (n : ℝ) := by
  obtain ⟨h0, hr, hc⟩ := hA
  have hn0 : 0 < n := by omega
  have hx : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hd := diff4 A hn hr
  rw [h, sub_self, mul_zero] at hd
  have h2 := subperm_two_E A hr hc hn0
  have h3 := subperm_three_zero (fun i j => A i j - 1 / (n:ℝ)) (E_rows A hr hn0) (E_cols A hc hn0)
  have h4 := sigma4_lower2 (fun i j => A i j - 1 / (n:ℝ)) (E_rows A hr hn0) (E_cols A hc hn0)
  beta_reduce at h3 h4
  rw [h2, h3] at hd
  have hR := row_cube A h0 hr hn0
  have hC := row_cube (fun i j => A j i) (fun i j => h0 j i) hc hn0
  beta_reduce at hC
  rw [Finset.sum_comm (f := fun x a => (A a x)^3 - 2 / (n:ℝ) * (A a x)^2 + A a x / (n:ℝ)^2)] at hC
  have hP4 : ∑ a, ∑ x, (A x a - 1 / (n:ℝ)) * (A x a - 1 / (n:ℝ)) * (A x a - 1 / (n:ℝ)) * (A x a - 1 / (n:ℝ))
      = ∑ i, ∑ j, (A i j - 1 / (n:ℝ))^4 := by
    rw [Finset.sum_comm]; simp only [pow_succ, pow_zero, one_mul]
  rw [hP4] at h4
  have hpd := p2_dev A hr hn0
  set x : ℝ := (n:ℝ) with hxdef
  set R := ∑ x_1, (∑ a, (A x_1 a - 1 / x) * (A x_1 a - 1 / x))^2 with hRdef
  set C := ∑ x_1, (∑ a, (A a x_1 - 1 / x) * (A a x_1 - 1 / x))^2 with hCdef
  set Q := ∑ i, ∑ j, ((A i j)^3 - 2 / x * (A i j)^2 + A i j / x^2) with hQ
  set P2 := ∑ i, ∑ j, (A i j - 1 / x)^2 with hP2
  set P3 := ∑ i, ∑ j, (A i j - 1 / x)^3 with hP3
  set P4 := ∑ i, ∑ j, (A i j - 1 / x)^4 with hP4'
  set Y := 24 * subpermanents (fun i j => A i j - 1 / x) 4 with hY
  set D2 := (((n - 2).descFactorial 2 : ℕ) : ℝ) with hD2
  set D3 := (((n - 3 : ℕ) : ℝ)) with hD3
  set a := 4 * (1/x) * ((-1/(x-1))^3 - 1) with ha
  set b := (-1/(x-1))^4 - 1 with hb
  set c := 6 * (1/x)^2 * ((-1/(x-1))^2 - 1) with hcdef
  have h1x : 0 < x - 1 := by linarith
  have ha0 : 0 < 1/(x-1) := by positivity
  have hb1 : 1/(x-1) < 1 := by rw [div_lt_one h1x]; linarith
  have hc4 : b < 0 := by
    rw [hb, neg_div, neg_pow, show (-1:ℝ)^4 = 1 by norm_num, one_mul]
    have : (1/(x-1))^4 < 1 := pow_lt_one₀ ha0.le hb1 (by norm_num)
    linarith
  have hY' : -27 * Q + 36 * P4 ≤ Y := by linarith
  have i4 := mul_le_mul_of_nonpos_left hY' hc4.le
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hent (A i j)))
  have eL : ∑ i, ∑ j, (c * D2^2 * (A i j - 1/x)^2 + a * D3^2 * 4 * (A i j - 1/x)^3
      + b * (36 * (A i j - 1/x)^4 - 27 * ((A i j)^3 - 2 / x * (A i j)^2 + A i j / x^2)))
      = c * (D2^2 * P2) + a * (D3^2 * (4 * P3)) + b * (-27 * Q + 36 * P4) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP2, hP3, hP4', hQ]
    ring
  have eR : ∑ i, ∑ j, -(A i j - 1/x)^2 = -P2 := by
    simp only [Finset.sum_neg_distrib, hP2]
  rw [eL, eR] at hsum
  have hP2nn : 0 ≤ P2 := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hP20 : P2 = 0 := by linarith
  exact eq_of_p2 A hr hn0 (by linarith)

theorem sq_div_add_le (x y p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (x + y)^2 / (p + q) ≤ x^2 / p + y^2 / q := by
  rw [div_add_div _ _ hp.ne' hq.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x*q - y*p), mul_pos hp hq]

noncomputable def esy {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℕ) (b : ι → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, b i

theorem esy_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → ℝ) : esy s 0 b = 1 := by
  simp [esy]

theorem esy_insert {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι) (hr : r ∉ s) (k : ℕ) (b : ι → ℝ) :
    esy (insert r s) (k+1) b = esy s (k+1) b + b r * esy s k b := by
  unfold esy
  rw [Finset.powersetCard_succ_insert hr, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.prod_insert (fun h => hr ((Finset.mem_powersetCard.1 ht).1 h))]
    · intro t ht t' ht' h
      have h1 : r ∉ t := fun h => hr ((Finset.mem_powersetCard.1 ht).1 h)
      have h2 : r ∉ t' := fun h => hr ((Finset.mem_powersetCard.1 ht').1 h)
      rw [← Finset.erase_insert h1, ← Finset.erase_insert h2]
      exact congrArg (fun z => Finset.erase z r) h
  · rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨t', _, rfl⟩ := Finset.mem_image.1 ht'
    exact hr ((Finset.mem_powersetCard.1 ht).1 (Finset.mem_insert_self _ _))

theorem esy_erase {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι) (hr : r ∈ s) (k : ℕ) (b : ι → ℝ) :
    esy s (k+1) b = esy (s.erase r) (k+1) b + b r * esy (s.erase r) k b := by
  conv_lhs => rw [← Finset.insert_erase hr]
  exact esy_insert _ _ (Finset.notMem_erase _ _) _ _

theorem esy_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℕ) (b : ι → ℝ) (hb : ∀ i ∈ s, 0 < b i) :
    0 ≤ esy s k b :=
  Finset.sum_nonneg fun _ ht => Finset.prod_nonneg fun i hi => (hb i ((Finset.mem_powersetCard.1 ht).1 hi)).le

theorem esy_pos {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℕ) (b : ι → ℝ) (hb : ∀ i ∈ s, 0 < b i)
    (hk : k ≤ s.card) : 0 < esy s k b :=
  Finset.sum_pos (fun _ ht => Finset.prod_pos fun i hi => (hb i ((Finset.mem_powersetCard.1 ht).1 hi)))
    (Finset.powersetCard_nonempty.2 hk)

theorem esy_euler {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → ℝ) (k : ℕ) :
    ∑ i ∈ s, b i * esy (s.erase i) k b = (k+1) * esy s (k+1) b := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have : Finset.powersetCard (k+1) (∅ : Finset ι) = ∅ := Finset.powersetCard_eq_empty.2 (by simp)
    simp [esy, this]
  | insert r s hr ih =>
    rw [Finset.sum_insert hr, Finset.erase_insert hr, esy_insert _ _ hr]
    cases k with
    | zero =>
      have := ih 0
      simp only [esy_zero] at this ⊢
      push_cast at this ⊢
      linarith
    | succ k =>
      have h1 : ∀ i ∈ s, b i * esy ((insert r s).erase i) (k+1) b =
          b i * esy (s.erase i) (k+1) b + b r * (b i * esy (s.erase i) k b) := by
        intro i hi
        have hne : r ≠ i := fun h => hr (h ▸ hi)
        rw [Finset.erase_insert_of_ne hne, esy_insert _ _ (fun h => hr (Finset.mem_of_mem_erase h))]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ih, ih]
      push_cast
      ring

noncomputable def rhoe {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℕ) (b : ι → ℝ) : ℝ :=
  esy s (k+1) b / esy s k b

theorem rhoe_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℕ) (b : ι → ℝ) (hb : ∀ i ∈ s, 0 < b i) :
    0 ≤ rhoe s k b := div_nonneg (esy_nonneg _ _ _ hb) (esy_nonneg _ _ _ hb)

theorem rhoe_rec {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℕ) (b : ι → ℝ) (hb : ∀ i ∈ s, 0 < b i)
    (hk : k + 1 ≤ s.card) :
    (k+2) * rhoe s (k+1) b = ∑ i ∈ s, (b i - b i ^2 / (b i + rhoe (s.erase i) k b)) := by
  have he := esy_euler s b (k+1)
  have hp := esy_pos s (k+1) b hb hk
  unfold rhoe
  rw [mul_div_assoc', show ((k:ℝ)+2) = ((k+1:ℕ):ℝ)+1 by push_cast; ring, ← he, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hb' : ∀ j ∈ s.erase i, 0 < b j := fun j hj => hb j (Finset.mem_of_mem_erase hj)
  have h1 : 0 < esy (s.erase i) k b := esy_pos _ _ _ hb' (by rw [Finset.card_erase_of_mem hi]; omega)
  have h2 := esy_nonneg (s.erase i) (k+1) b hb'
  have h3 := hb i hi
  have h4 := esy_erase s i hi k b
  have h5 : 0 < b i * esy (s.erase i) k b + esy (s.erase i) (k+1) b := by positivity
  rw [h4]
  field_simp
  ring

/-- Marcus–Lopes: `e_{k+1}/e_k` is superadditive. -/
theorem rhoe_super {ι : Type*} [DecidableEq ι] (k : ℕ) (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i ∈ s, 0 < x i)
    (hy : ∀ i ∈ s, 0 < y i) (hk : k ≤ s.card) :
    rhoe s k x + rhoe s k y ≤ rhoe s k (fun i => x i + y i) := by
  induction k generalizing s with
  | zero =>
    have : ∀ b : ι → ℝ, rhoe s 0 b = ∑ i ∈ s, b i := by
      intro b
      have := esy_euler s b 0
      simp only [esy_zero] at this
      simp only [rhoe, esy_zero]
      push_cast at this
      simp at this ⊢
      linarith
    rw [this, this, this, Finset.sum_add_distrib]
  | succ k ih =>
    have h := rhoe_rec s k (fun i => x i + y i) (fun i hi => add_pos (hx i hi) (hy i hi)) hk
    have h1 := rhoe_rec s k x hx hk
    have h2 := rhoe_rec s k y hy hk
    have : (k+2:ℝ) * (rhoe s (k+1) x + rhoe s (k+1) y) ≤ (k+2) * rhoe s (k+1) (fun i => x i + y i) := by
      rw [mul_add, h1, h2, h, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hx' : ∀ j ∈ s.erase i, 0 < x j := fun j hj => hx j (Finset.mem_of_mem_erase hj)
      have hy' : ∀ j ∈ s.erase i, 0 < y j := fun j hj => hy j (Finset.mem_of_mem_erase hj)
      have h3 := ih (s.erase i) hx' hy' (by rw [Finset.card_erase_of_mem hi]; omega)
      have r1 := rhoe_nonneg (s.erase i) k x hx'
      have r2 := rhoe_nonneg (s.erase i) k y hy'
      have p1 := hx i hi
      have p2 := hy i hi
      have h4 := sq_div_add_le (x i) (y i) (x i + rhoe (s.erase i) k x) (y i + rhoe (s.erase i) k y)
        (by linarith) (by linarith)
      have h5 : (x i + y i)^2 / (x i + y i + rhoe (s.erase i) k (fun i => x i + y i)) ≤
          (x i + y i)^2 / ((x i + rhoe (s.erase i) k x) + (y i + rhoe (s.erase i) k y)) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      linarith
    exact le_of_mul_le_mul_left this (by positivity)

theorem contr_tensor {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ v : Fin n → ℝ, ∑ i, (∑ j, X i j * v j)^2 ≤ ∑ j, v j ^2) (m : ℕ)
    (Φ Ψ : (Fin m → Fin n) → ℝ) :
    (∑ g, ∑ f, Φ g * Ψ f * ∏ i, X (g i) (f i))^2 ≤ (∑ g, Φ g ^2) * ∑ f, Ψ f ^2 := by
  have key : ∀ (m : ℕ) (Ψ : (Fin m → Fin n) → ℝ),
      ∑ g : Fin m → Fin n, (∑ f : Fin m → Fin n, Ψ f * ∏ i, X (g i) (f i))^2 ≤ ∑ f, Ψ f ^2 := by
    intro m
    induction m with
    | zero => intro Ψ; simp
    | succ m ih =>
      intro Ψ
      have e : ∀ F : (Fin (m+1) → Fin n) → ℝ, ∑ g, F g = ∑ a : Fin n, ∑ g' : Fin m → Fin n, F (Fin.cons a g') := by
        intro F
        rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Fin n)).sum_comp, Fintype.sum_prod_type]
        rfl
      rw [e, e]
      simp only [e, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      calc _ = ∑ g' : Fin m → Fin n, ∑ a, (∑ b, X a b * ∑ f' : Fin m → Fin n, Ψ (Fin.cons b f') * ∏ i, X (g' i) (f' i))^2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun a _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun f' _ => by ring
        _ ≤ ∑ g' : Fin m → Fin n, ∑ b, (∑ f' : Fin m → Fin n, Ψ (Fin.cons b f') * ∏ i, X (g' i) (f' i))^2 :=
            Finset.sum_le_sum fun g' _ => hX _
        _ = ∑ b, ∑ g' : Fin m → Fin n, (∑ f' : Fin m → Fin n, Ψ (Fin.cons b f') * ∏ i, X (g' i) (f' i))^2 := Finset.sum_comm
        _ ≤ _ := Finset.sum_le_sum fun b _ => ih _
  have h1 : ∑ g, ∑ f, Φ g * Ψ f * ∏ i, X (g i) (f i) = ∑ g, Φ g * ∑ f, Ψ f * ∏ i, X (g i) (f i) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [h1]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (key m Ψ) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem amgm_unif (N : ℕ) (hN : 0 < N) (y : Fin N → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∏ i, y i ≤ ((∑ i, y i) / N)^N := by
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1:ℝ)) y (by simp) (by simpa using hN) (fun i _ => hy i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] at h
  have h0 : 0 ≤ ∏ i, y i := Finset.prod_nonneg fun i _ => hy i
  have := pow_le_pow_left₀ (by positivity) h N
  rwa [Real.rpow_inv_natCast_pow h0 hN.ne'] at this

theorem esy_two_mul {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℕ) (b : ι → ℝ) (l : ℝ) :
    esy s k (fun i => l * b i) = l^k * esy s k b := by
  unfold esy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 ht).2]

theorem esy_congr {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℕ) (b b' : ι → ℝ) (h : ∀ i ∈ s, b i = b' i) :
    esy s k b = esy s k b' :=
  Finset.sum_congr rfl fun _ ht => Finset.prod_congr rfl fun i hi => h i ((Finset.mem_powersetCard.1 ht).1 hi)

theorem uvw_ineq (u v w h : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hh : 0 ≤ h) (huv : u + v ≤ 2*w) :
    u * v * (w+h)^2 ≤ (u+h)*(v+h)*w^2 := by
  have h1 : 4*(u*v) ≤ (u+v)^2 := by nlinarith [sq_nonneg (u-v)]
  have h2 : (u+v)^2 ≤ (2*w)*(u+v) := by nlinarith
  have h3 : (2*w)*(u+v) ≤ 4*w^2 := by nlinarith
  have h4 : 2*(u*v) ≤ w*(u+v) := by linarith
  have h5 : u*v ≤ w^2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hw.le hh), mul_le_mul_of_nonneg_left h5 (mul_nonneg hh hh)]

/-- `f(b+c) f(b-c) / f(b)^2` is nondecreasing in each coordinate of `b`, `f = e_{k+1}`. -/
theorem esy_ratio_step {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℕ) (b c : ι → ℝ) (r : ι) (hr : r ∈ s) (v : ℝ)
    (hk : k + 1 ≤ s.card) (hc : ∀ i ∈ s, |c i| < b i) (hv : b r ≤ v) :
    esy s (k+1) (fun i => b i + c i) * esy s (k+1) (fun i => b i - c i) * esy s (k+1) (Function.update b r v)^2 ≤
    esy s (k+1) (fun i => Function.update b r v i + c i) * esy s (k+1) (fun i => Function.update b r v i - c i)
      * esy s (k+1) b ^2 := by
  have hp : ∀ i ∈ s, 0 < b i + c i := fun i hi => by have := abs_lt.1 (hc i hi); linarith
  have hm : ∀ i ∈ s, 0 < b i - c i := fun i hi => by have := abs_lt.1 (hc i hi); linarith
  have hb : ∀ i ∈ s, 0 < b i := fun i hi => (abs_nonneg _).trans_lt (hc i hi)
  have hsub : ∀ i ∈ s.erase r, i ∈ s := fun i hi => Finset.mem_of_mem_erase hi
  have hcard : k ≤ (s.erase r).card := by rw [Finset.card_erase_of_mem hr]; omega
  have hu : ∀ i ∈ s.erase r, Function.update b r v i = b i := fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have key : ∀ x : ι → ℝ, (∀ i ∈ s, 0 < x i) →
      esy s (k+1) x = esy (s.erase r) k x * (x r + rhoe (s.erase r) k x) := by
    intro x hx
    have := esy_pos (s.erase r) k x (fun i hi => hx i (hsub i hi)) hcard
    rw [esy_erase s r hr]
    unfold rhoe
    field_simp
    ring
  have key2 : ∀ x y : ι → ℝ, (∀ i ∈ s, 0 < x i) → (∀ i ∈ s.erase r, y i = x i) →
      esy s (k+1) y = esy (s.erase r) k x * (y r + rhoe (s.erase r) k x) := by
    intro x y hx hxy
    have := esy_pos (s.erase r) k x (fun i hi => hx i (hsub i hi)) hcard
    rw [esy_erase s r hr, esy_congr _ _ _ _ hxy, esy_congr _ k _ _ hxy]
    unfold rhoe
    field_simp
    ring
  rw [key _ hp, key _ hm, key _ hb, key2 _ (Function.update b r v) hb hu,
    key2 _ (fun i => Function.update b r v i + c i) hp (fun i hi => by simp only [hu i hi]),
    key2 _ (fun i => Function.update b r v i - c i) hm (fun i hi => by simp only [hu i hi])]
  simp only [Function.update_self]
  have hsup := rhoe_super k (s.erase r) _ _ (fun i hi => hp i (hsub i hi)) (fun i hi => hm i (hsub i hi)) hcard
  have h2 : rhoe (s.erase r) k (fun i => (b i + c i) + (b i - c i)) = 2 * rhoe (s.erase r) k b := by
    have : (fun i => (b i + c i) + (b i - c i)) = fun i => 2 * b i := by funext i; ring
    rw [this]
    unfold rhoe
    rw [esy_two_mul, esy_two_mul]
    have := esy_pos (s.erase r) k b (fun i hi => hb i (hsub i hi)) hcard
    field_simp
    try ring
  rw [h2] at hsup
  have r1 := rhoe_nonneg (s.erase r) k _ (fun i hi => hp i (hsub i hi))
  have r2 := rhoe_nonneg (s.erase r) k _ (fun i hi => hm i (hsub i hi))
  have r3 := rhoe_nonneg (s.erase r) k _ (fun i hi => hb i (hsub i hi))
  have p1 := hp r hr
  have p2 := hm r hr
  have p3 := hb r hr
  have hfin := uvw_ineq (b r + c r + rhoe (s.erase r) k (fun i => b i + c i))
    (b r - c r + rhoe (s.erase r) k (fun i => b i - c i)) (b r + rhoe (s.erase r) k b) (v - b r)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have e1 := esy_nonneg (s.erase r) k _ (fun i hi => hp i (hsub i hi))
  have e2 := esy_nonneg (s.erase r) k _ (fun i hi => hm i (hsub i hi))
  have := mul_le_mul_of_nonneg_left hfin (mul_nonneg (mul_nonneg e1 e2) (sq_nonneg (esy (s.erase r) k b)))
  ring_nf at this ⊢
  exact this

theorem poly_form {F : Type*} [Field F] (K : Polynomial F) (hs : K.Splits) (h0 : K.eval 0 ≠ 0) :
    K = Polynomial.C (K.eval 0) * (K.roots.map (fun ρ => 1 - Polynomial.C ρ⁻¹ * Polynomial.X)).prod := by
  have h1 := hs.eq_prod_roots
  have hne : ∀ ρ ∈ K.roots, ρ ≠ 0 := by
    rintro ρ hρ rfl
    exact h0 (Polynomial.isRoot_of_mem_roots hρ)
  have h2 : ∀ M : Multiset F, (∀ ρ ∈ M, ρ ≠ 0) →
      (M.map (fun x => Polynomial.X - Polynomial.C x)).prod =
      Polynomial.C ((M.map (fun x => Polynomial.X - Polynomial.C x)).prod.eval 0) *
        (M.map (fun ρ => 1 - Polynomial.C ρ⁻¹ * Polynomial.X)).prod := by
    intro M
    induction M using Multiset.induction_on with
    | empty => intro _; simp
    | cons a M ih =>
      intro hM
      have ha : a ≠ 0 := hM a (Multiset.mem_cons_self _ _)
      have h3 := ih (fun ρ hρ => hM ρ (Multiset.mem_cons_of_mem hρ))
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, zero_sub, Polynomial.C_mul]
      conv_lhs => rw [h3]
      have h4 : (Polynomial.X - Polynomial.C a) = Polynomial.C (-a) * (1 - Polynomial.C a⁻¹ * Polynomial.X) := by
        have : Polynomial.C a * Polynomial.C a⁻¹ = (1 : Polynomial F) := by
          rw [← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1]
        rw [Polynomial.C_neg]
        linear_combination (-Polynomial.X) * this
      rw [h4]
      ring
  have h5 := h2 K.roots hne
  have h6 : K.eval 0 = K.leadingCoeff * (K.roots.map (fun x => Polynomial.X - Polynomial.C x)).prod.eval 0 := by
    conv_lhs => rw [h1]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
  rw [h6, Polynomial.C_mul, mul_assoc, ← h5]
  exact h1

theorem poly_form_coeff {F : Type*} [Field F] (M : Multiset F) :
    (M.map (fun ρ => 1 - Polynomial.C ρ⁻¹ * Polynomial.X)).prod.coeff 0 = 1 ∧
    (M.map (fun ρ => 1 - Polynomial.C ρ⁻¹ * Polynomial.X)).prod.coeff 1 = - (M.map (fun ρ => ρ⁻¹)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | cons a M ih =>
    obtain ⟨h0, h1⟩ := ih
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, sub_mul, one_mul, mul_assoc,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    constructor
    · simp [h0]
    · rw [show (1:ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul, h0, h1]
      ring

theorem aeval_cons_eq {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ) (z : Fin n → ℂ) (t : ℂ) :
    MvPolynomial.aeval (Fin.cons t z : Fin (n+1) → ℂ) p =
      Polynomial.eval t (Polynomial.map (MvPolynomial.aeval z).toRingHom (MvPolynomial.finSuccEquiv ℝ n p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

/-- quantitative stability on the right half-plane -/
def StabC {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).re) →
    MvPolynomial.eval (fun i => (z i).re) p ≤ ‖MvPolynomial.aeval z p‖

theorem hom_scale {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) (z : Fin n → ℂ) (l : ℂ) :
    MvPolynomial.aeval (fun i => l * z i) p = l^d * MvPolynomial.aeval z p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 := hp (MvPolynomial.mem_support_iff.1 hm)
  have h2 : ∑ i, m i = d := by
    rw [← h1]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h2]
  ring

theorem mv_pos {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hc : ∀ m, 0 ≤ p.coeff m) (h0 : p ≠ 0) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) : 0 < MvPolynomial.eval x p := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_pos (fun m hm => ?_) (MvPolynomial.support_nonempty.2 h0)
  exact mul_pos (lt_of_le_of_ne (hc m) (MvPolynomial.mem_support_iff.1 hm).symm)
    (Finset.prod_pos fun i _ => pow_pos (hx i) _)

theorem mv_nonneg {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hc : ∀ m, 0 ≤ p.coeff m) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ MvPolynomial.eval x p := by
  rw [MvPolynomial.eval_eq']
  exact Finset.sum_nonneg (fun m _ => mul_nonneg (hc m) (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _))

theorem aeval_real {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.aeval (fun i => (x i : ℂ)) p = ((MvPolynomial.eval x p : ℝ) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem poly_line {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x y : Fin n → ℂ) (t : ℂ) :
    (MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) p : Polynomial ℂ).eval t =
      MvPolynomial.aeval (fun i => x i + t * y i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

theorem stab_of_nonvanish {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d)
    (hpos : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → 0 < MvPolynomial.eval x p)
    (hnv : ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).re) → MvPolynomial.aeval z p ≠ 0) : StabC p := by
  intro z hz
  set K : Polynomial ℂ := MvPolynomial.aeval
    (fun i => Polynomial.C ((z i).re : ℂ) + Polynomial.X * Polynomial.C ((z i).im : ℂ)) p with hK
  have hev : ∀ t : ℂ, K.eval t = MvPolynomial.aeval (fun i => ((z i).re : ℂ) + t * ((z i).im : ℂ)) p :=
    fun t => poly_line p _ _ t
  have h0 : K.eval 0 = ((MvPolynomial.eval (fun i => (z i).re) p : ℝ) : ℂ) := by
    rw [hev, ← aeval_real]; simp
  have hp0 := hpos _ hz
  have h0' : K.eval 0 ≠ 0 := by rw [h0]; exact_mod_cast hp0.ne'
  have hf := poly_form K (IsAlgClosed.splits K) h0'
  have hroots : ∀ ρ ∈ K.roots, ρ.im = 0 := by
    intro ρ hρ
    have hr : K.eval ρ = 0 := Polynomial.isRoot_of_mem_roots hρ
    rw [hev] at hr
    by_contra him
    rcases lt_or_gt_of_ne him with h | h
    · refine hnv (fun i => (-Complex.I * (starRingEnd ℂ) ρ) * (((z i).re : ℂ) + ρ * ((z i).im : ℂ))) (fun i => ?_) ?_
      · have : ((-Complex.I * (starRingEnd ℂ) ρ) * (((z i).re : ℂ) + ρ * ((z i).im : ℂ))).re = -ρ.im * (z i).re := by
          simp [Complex.mul_re, Complex.mul_im]; ring
        rw [this]; exact mul_pos (by linarith) (hz i)
      · rw [hom_scale p hp, hr, mul_zero]
    · refine hnv (fun i => (Complex.I * (starRingEnd ℂ) ρ) * (((z i).re : ℂ) + ρ * ((z i).im : ℂ))) (fun i => ?_) ?_
      · have : ((Complex.I * (starRingEnd ℂ) ρ) * (((z i).re : ℂ) + ρ * ((z i).im : ℂ))).re = ρ.im * (z i).re := by
          simp [Complex.mul_re, Complex.mul_im]; ring
        rw [this]; exact mul_pos h (hz i)
      · rw [hom_scale p hp, hr, mul_zero]
  have hI : K.eval Complex.I = MvPolynomial.aeval z p := by
    rw [hev]
    congr 2
    funext i
    rw [mul_comm]; exact Complex.re_add_im (z i)
  have hprod : ∀ M : Multiset ℂ, (∀ ρ ∈ M, ρ.im = 0) →
      1 ≤ ‖((M.map (fun ρ => 1 - Polynomial.C ρ⁻¹ * Polynomial.X)).prod).eval Complex.I‖ := by
    intro M
    induction M using Multiset.induction_on with
    | empty => intro _; simp
    | cons a M ih =>
      intro hM
      have h1 := ih (fun ρ hρ => hM ρ (Multiset.mem_cons_of_mem hρ))
      have ha := hM a (Multiset.mem_cons_self _ _)
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, norm_mul]
      have h2 : 1 ≤ ‖(1 - Polynomial.C a⁻¹ * Polynomial.X).eval Complex.I‖ := by
        have h3 := Complex.abs_re_le_norm ((1 - Polynomial.C a⁻¹ * Polynomial.X).eval Complex.I)
        have h4 : ((1 - Polynomial.C a⁻¹ * Polynomial.X).eval Complex.I).re = 1 := by
          simp [Complex.inv_im, ha]
        rw [h4] at h3; simpa using h3
      nlinarith
  rw [← hI, hf, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, h0, Complex.norm_real, Real.norm_of_nonneg hp0.le]
  exact le_mul_of_one_le_right hp0.le (hprod _ hroots)

theorem stab_closed {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (h : StabC p) (z : Fin n → ℂ) (hz : ∀ i, 0 ≤ (z i).re) :
    MvPolynomial.eval (fun i => (z i).re) p ≤ ‖MvPolynomial.aeval z p‖ := by
  have c1 : Continuous (fun e : ℝ => MvPolynomial.eval (fun i => (z i).re + e) p) :=
    (MvPolynomial.continuous_eval p).comp (by fun_prop)
  have c2 : Continuous (fun e : ℝ => ‖MvPolynomial.aeval (fun i => z i + (e:ℂ)) p‖) := by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
    exact ((MvPolynomial.continuous_eval _).comp (by fun_prop)).norm
  have t1 := (c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have t2 := (c2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have := le_of_tendsto_of_tendsto t1 t2 (by
    filter_upwards [self_mem_nhdsWithin] with e he
    have he' : (0:ℝ) < e := he
    have := h (fun i => z i + (e:ℂ)) (fun i => by simp; linarith [hz i])
    simpa using this)
  simpa using this

/-- coefficient of `z_0^i`, as a polynomial in the remaining variables -/
noncomputable def dz {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ) (i : ℕ) : MvPolynomial (Fin n) ℝ :=
  (MvPolynomial.finSuccEquiv ℝ n p).coeff i

theorem dz_coeff_nonneg {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ) (hc : ∀ m, 0 ≤ p.coeff m) (i : ℕ) :
    ∀ m, 0 ≤ (dz p i).coeff m := by
  intro m
  rw [dz, MvPolynomial.finSuccEquiv_coeff_coeff]
  exact hc _

theorem real_lower {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ) (hc : ∀ m, 0 ≤ p.coeff m) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) (t : ℝ) (ht : 0 ≤ t) :
    MvPolynomial.eval x (dz p 0) + t * MvPolynomial.eval x (dz p 1) ≤ MvPolynomial.eval (Fin.cons t x : Fin (n+1) → ℝ) p := by
  rw [MvPolynomial.eval_eq_eval_mv_eval']
  set H := Polynomial.map (MvPolynomial.eval x) (MvPolynomial.finSuccEquiv ℝ n p) with hH
  have hco : ∀ i, H.coeff i = MvPolynomial.eval x (dz p i) := fun i => by simp [hH, dz]
  rw [← hco, ← hco, Polynomial.eval_eq_sum_range' (n := H.natDegree + 2) (by omega)]
  have : (Finset.range 2) ⊆ Finset.range (H.natDegree + 2) := Finset.range_subset_range.2 (by omega)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg this (fun i _ _ => ?_))
  · simp [Finset.sum_range_succ]; linarith
  · rw [hco]; exact mul_nonneg (mv_nonneg _ (dz_coeff_nonneg p hc i) _ (fun i => (hx i).le)) (pow_nonneg ht _)

/-- the stable class is closed under `p ↦ ∂_0 p |_{z_0 = 0}` -/
theorem stab_dz {n d : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ) (hc : ∀ m, 0 ≤ p.coeff m) (hh : p.IsHomogeneous (d+1))
    (hs : StabC p) : StabC (dz p 1) := by
  by_cases hq : dz p 1 = 0
  · intro z _; simp [hq]
  have hqc := dz_coeff_nonneg p hc 1
  have hqh : (dz p 1).IsHomogeneous d := hh.finSuccEquiv_coeff_isHomogeneous 1 d (by omega)
  have hp0 : p ≠ 0 := by rintro rfl; exact hq (by simp [dz])
  refine stab_of_nonvanish _ hqh (fun x hx => mv_pos _ hqc hq x hx) ?_
  intro z hz
  set H : Polynomial ℂ := Polynomial.map (MvPolynomial.aeval z).toRingHom (MvPolynomial.finSuccEquiv ℝ n p) with hH
  have hco : ∀ i, H.coeff i = MvPolynomial.aeval z (dz p i) := fun i => by simp [hH, dz]
  have hev : ∀ t, H.eval t = MvPolynomial.aeval (Fin.cons t z : Fin (n+1) → ℂ) p := fun t => (aeval_cons_eq p z t).symm
  have hre : ∀ t : ℂ, (fun i => ((Fin.cons t z : Fin (n+1) → ℂ) i).re) = Fin.cons t.re (fun i => (z i).re) := by
    intro t; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hbd : ∀ t : ℂ, 0 ≤ t.re → MvPolynomial.eval (Fin.cons t.re (fun i => (z i).re) : Fin (n+1) → ℝ) p ≤ ‖H.eval t‖ := by
    intro t ht
    rw [hev, ← hre]
    exact stab_closed p hs _ (fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp [ht, (hz _).le])
  have hq1 := mv_pos _ hqc hq _ hz
  set Q := MvPolynomial.eval (fun i => (z i).re) (dz p 1) with hQ
  have hlow : ∀ t : ℂ, 0 ≤ t.re → MvPolynomial.eval (fun i => (z i).re) (dz p 0) + t.re * Q ≤ ‖H.eval t‖ :=
    fun t ht => (real_lower p hc _ hz _ ht).trans (hbd t ht)
  have hq0 := mv_nonneg _ (dz_coeff_nonneg p hc 0) _ (fun i => (hz i).le)
  rw [← hco 1]
  by_cases h00 : dz p 0 = 0
  · have hH0 : H.coeff 0 = 0 := by rw [hco, h00]; simp
    have hdiv : ∀ t, H.eval t = t * H.divX.eval t := by
      intro t
      conv_lhs => rw [← Polynomial.divX_mul_X_add H, hH0]
      simp [mul_comm]
    have hc1 : H.coeff 1 = H.divX.eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
    have hcont : Continuous (fun t : ℝ => ‖H.divX.eval (t:ℂ)‖) :=
      (H.divX.continuous.comp Complex.continuous_ofReal).norm
    have t1 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h3 : Q ≤ ‖H.divX.eval ((0:ℝ):ℂ)‖ := by
      refine ge_of_tendsto t1 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0:ℝ) < t := ht
      have h4 := hlow (t:ℂ) (by simpa using ht'.le)
      rw [hdiv, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'.le, Complex.ofReal_re] at h4
      exact le_of_mul_le_mul_left (by linarith) ht'
    intro h5
    rw [hc1] at h5
    simp [h5] at h3
    linarith
  · have hq0' := mv_pos _ (dz_coeff_nonneg p hc 0) h00 _ hz
    have hH0 : H.eval 0 ≠ 0 := by
      intro h; have := hlow 0 (by simp); rw [h] at this; simp at this; linarith
    have hroot : ∀ ρ ∈ H.roots, ρ.re < 0 := by
      intro ρ hρ
      have hr : H.eval ρ = 0 := Polynomial.isRoot_of_mem_roots hρ
      by_contra hge
      have := hlow ρ (not_lt.1 hge)
      rw [hr, norm_zero] at this
      nlinarith [mul_nonneg (not_lt.1 hge) hq1.le]
    have hne : H.roots ≠ 0 := by
      intro h0
      have hf := poly_form H (IsAlgClosed.splits H) hH0
      rw [h0] at hf
      have h1 := hlow (((‖H.eval 0‖ / Q : ℝ)) : ℂ) (by rw [Complex.ofReal_re]; positivity)
      rw [hf] at h1
      simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Polynomial.eval_C, Complex.ofReal_re] at h1
      rw [div_mul_cancel₀ _ hq1.ne'] at h1
      linarith
    have hf := poly_form H (IsAlgClosed.splits H) hH0
    have hsum : ∀ M : Multiset ℂ, M ≠ 0 → (∀ ρ ∈ M, ρ.re < 0) → ((M.map (fun ρ => ρ⁻¹)).sum).re < 0 := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro h; exact absurd rfl h
      | cons a M ih =>
        intro _ hM
        have ha := hM a (Multiset.mem_cons_self _ _)
        have ha' : (a⁻¹).re < 0 := by
          rw [Complex.inv_re]
          exact div_neg_of_neg_of_pos ha (Complex.normSq_pos.2 (by rintro rfl; simp at ha))
        rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_re]
        by_cases hM0 : M = 0
        · subst hM0; simpa using ha'
        · linarith [ih hM0 (fun ρ hρ => hM ρ (Multiset.mem_cons_of_mem hρ))]
    have h7 := hsum _ hne hroot
    rw [hf, Polynomial.coeff_C_mul, (poly_form_coeff _).2]
    refine mul_ne_zero hH0 (neg_ne_zero.2 ?_)
    intro h8; rw [h8] at h7; simp at h7

theorem multiset_amgm (N : ℕ) (hN : 0 < N) (A : Multiset ℝ) (hA : ∀ a ∈ A, 0 ≤ a) (hcard : A.card ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    (A.map (fun a => 1 + a * t)).prod ≤ (1 + A.sum * t / N)^N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hS : 0 ≤ A.sum := Multiset.sum_nonneg hA
  set w : ℝ := 1 + A.sum * t / N with hw
  have hw0 : 0 < w := by have : 0 ≤ A.sum * t / N := by positivity
                         linarith
  have tan : ∀ y : ℝ, y ≤ w * Real.exp (y / w - 1) := by
    intro y
    have := Real.add_one_le_exp (y / w - 1)
    have h2 := mul_le_mul_of_nonneg_left this hw0.le
    have h3 : w * (y / w - 1 + 1) = y := by field_simp; ring
    linarith
  have key : ∀ B : Multiset ℝ, (∀ a ∈ B, 0 ≤ a) → (B.map (fun a => 1 + a * t)).prod ≤
      w ^ B.card * Real.exp ((B.card + B.sum * t) / w - B.card) := by
    intro B
    induction B using Multiset.induction_on with
    | empty => intro _; simp
    | cons a B ih =>
      intro hB
      have ha := hB a (Multiset.mem_cons_self _ _)
      have h1 := ih (fun b hb => hB b (Multiset.mem_cons_of_mem hb))
      have h2 := tan (1 + a * t)
      have h3 : 0 ≤ (B.map (fun a => 1 + a * t)).prod := Multiset.prod_nonneg (by
        intro y hy
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hy
        have := hB b (Multiset.mem_cons_of_mem hb)
        positivity)
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons]
      refine (mul_le_mul h2 h1 h3 (by positivity)).trans (le_of_eq ?_)
      rw [show w * Real.exp ((1 + a * t) / w - 1) * (w ^ B.card * Real.exp ((B.card + B.sum * t) / w - B.card)) =
        w^(B.card+1) * (Real.exp ((1 + a * t) / w - 1) * Real.exp ((B.card + B.sum * t) / w - B.card)) by ring, ← Real.exp_add]
      congr 2
      push_cast
      ring
  refine (key A hA).trans ?_
  have h1 : (1:ℝ) ≤ (w * Real.exp (1 / w - 1))^(N - A.card) := one_le_pow₀ (tan 1)
  have h2 : 0 ≤ w ^ A.card * Real.exp ((A.card + A.sum * t) / w - A.card) := by positivity
  refine (le_mul_of_one_le_right h2 h1).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_sub hcard]
  rw [show w ^ A.card * Real.exp ((A.card + A.sum * t) / w - A.card) * (w ^ (N - A.card) * Real.exp (((N:ℝ) - A.card) * (1 / w - 1))) =
    (w ^ A.card * w ^ (N - A.card)) * (Real.exp ((A.card + A.sum * t) / w - A.card) * Real.exp (((N:ℝ) - A.card) * (1 / w - 1))) by ring,
    ← pow_add, ← Real.exp_add, Nat.add_sub_cancel' hcard]
  have h5 : (A.card + A.sum * t) / w - A.card + ((N:ℝ) - A.card) * (1 / w - 1) = 0 := by
    have h6 : A.sum * t = N * (w - 1) := by rw [hw]; field_simp; ring
    rw [h6]; field_simp; ring
  rw [h5]; simp

/-- Gurvits' slice bound: `c ∏ (1 + a t) ≥ C t` forces `c ∑ a ≥ C (n/(n+1))^n`. -/
theorem slice_bound (n : ℕ) (hn : 1 ≤ n) (A : Multiset ℝ) (hA : ∀ a ∈ A, 0 ≤ a) (hcard : A.card ≤ n+1) (c C : ℝ) (hc : 0 < c)
    (hC : 0 ≤ C) (h : ∀ t : ℝ, 0 < t → C * t ≤ c * (A.map (fun a => 1 + a * t)).prod) :
    C * ((n:ℝ) / (n+1))^n ≤ c * A.sum := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hS : 0 ≤ A.sum := Multiset.sum_nonneg hA
  rcases hS.eq_or_lt with hS0 | hS0
  · by_cases hC0 : C = 0
    · simp [hC0, ← hS0]
    · have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have h1 := h ((c+1)/C) (by positivity)
      have h2 := multiset_amgm (n+1) (by omega) A hA hcard ((c+1)/C) (by positivity)
      rw [← hS0] at h2
      simp only [zero_mul, zero_div, add_zero, one_pow] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hc.le
      rw [mul_div_cancel₀ _ hCp.ne'] at h1
      linarith
  · set t : ℝ := (n+1) / (A.sum * n) with ht
    have htp : 0 < t := by positivity
    have h1 := h t htp
    have h2 := multiset_amgm (n+1) (by omega) A hA hcard t htp.le
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hc.le)
    have h4 : 1 + A.sum * t / ((n+1:ℕ):ℝ) = (n+1)/n := by
      rw [ht]; push_cast; field_simp
    rw [h4, pow_succ] at h3
    have h5 : C * t * (A.sum * (n / (n+1))) = C := by rw [ht]; field_simp
    have h6 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (A.sum * (n / (n+1))) * ((n:ℝ) / (n+1))^n by positivity)
    have h7 : C * t * ((A.sum * (n / (n+1))) * ((n:ℝ) / (n+1))^n) = C * ((n:ℝ) / (n+1))^n := by
      rw [← mul_assoc, h5]
    have h8 : c * (((n:ℝ)+1)/n)^n * ((n+1)/n) * ((A.sum * (n / (n+1))) * ((n:ℝ) / (n+1))^n) = c * A.sum := by
      have h9 : (((n:ℝ)+1)/n)^n * ((n:ℝ) / (n+1))^n = 1 := by
        rw [← mul_pow]; rw [show ((n:ℝ)+1)/n * (n/(n+1)) = 1 by field_simp]; simp
      have h10 : ((n:ℝ)+1)/n * (n/(n+1)) = 1 := by field_simp
      linear_combination (c * A.sum) * (((n:ℝ)+1)/n * (n/(n+1))) * h9 + c * A.sum * h10
    rw [h7] at h6
    calc _ ≤ _ := h6
      _ = _ := by rw [← h8]; ring

/-- For `x > 0` the slice `t ↦ p(t, x)` is `c ∏ (1 + a t)` with `a ≥ 0`. -/
theorem slice_factor {n d : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ) (hc : ∀ m, 0 ≤ p.coeff m) (hh : p.IsHomogeneous d)
    (hs : StabC p) (h0 : dz p 0 ≠ 0) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ A : Multiset ℝ, (∀ a ∈ A, 0 ≤ a) ∧ A.card ≤ d ∧
      (∀ t : ℝ, MvPolynomial.eval (Fin.cons t x : Fin (n+1) → ℝ) p =
        MvPolynomial.eval x (dz p 0) * (A.map (fun a => 1 + a * t)).prod) ∧
      MvPolynomial.eval x (dz p 1) = MvPolynomial.eval x (dz p 0) * A.sum := by
  have hp0 : p ≠ 0 := by rintro rfl; exact h0 (by simp [dz])
  set z : Fin n → ℂ := fun i => (x i : ℂ) with hz
  set H : Polynomial ℂ := Polynomial.map (MvPolynomial.aeval z).toRingHom (MvPolynomial.finSuccEquiv ℝ n p) with hH
  have hco : ∀ i, H.coeff i = ((MvPolynomial.eval x (dz p i) : ℝ) : ℂ) := fun i => by
    rw [← aeval_real]; simp [hH, dz, hz]
  have hev : ∀ t, H.eval t = MvPolynomial.aeval (Fin.cons t z : Fin (n+1) → ℂ) p := fun t => (aeval_cons_eq p z t).symm
  have hc0 := mv_pos _ (dz_coeff_nonneg p hc 0) h0 x hx
  have hH0' : H.eval 0 = ((MvPolynomial.eval x (dz p 0) : ℝ) : ℂ) := by
    rw [← hco, Polynomial.coeff_zero_eq_eval_zero]
  have hH0 : H.eval 0 ≠ 0 := by rw [hH0']; exact_mod_cast hc0.ne'
  have hnv : ∀ ρ l : ℂ, H.eval ρ = 0 → 0 < l.re → 0 < (l * ρ).re → False := by
    intro ρ l hr hl hlr
    have hpos : ∀ i, 0 < ((l * (Fin.cons ρ z : Fin (n+1) → ℂ) i)).re := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hlr
      · simp only [Fin.cons_succ, hz, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_pos hl (hx j)
    have h1 := hs _ hpos
    rw [hom_scale p hh, ← hev, hr, mul_zero, norm_zero] at h1
    exact absurd (mv_pos p hc hp0 _ hpos) (not_lt.2 h1)
  have hroot : ∀ ρ ∈ H.roots, ρ.im = 0 ∧ ρ.re ≤ 0 := by
    intro ρ hρ
    have hr : H.eval ρ = 0 := Polynomial.isRoot_of_mem_roots hρ
    have him : ρ.im = 0 := by
      by_contra him
      refine hnv ρ (1 - (((1 - ρ.re) / ρ.im : ℝ) : ℂ) * Complex.I) hr (by simp) ?_
      have : ((1 - (((1 - ρ.re) / ρ.im : ℝ) : ℂ) * Complex.I) * ρ).re = ρ.re + (1 - ρ.re) / ρ.im * ρ.im := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [this, div_mul_cancel₀ _ him]; linarith
    refine ⟨him, ?_⟩
    by_contra h
    exact hnv ρ 1 hr (by simp) (by simpa using not_le.1 h)
  have hf := poly_form H (IsAlgClosed.splits H) hH0
  have hinv : ∀ ρ ∈ H.roots, -ρ⁻¹ = (((-ρ⁻¹).re : ℝ) : ℂ) ∧ 0 ≤ (-ρ⁻¹).re := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := hroot ρ hρ
    refine ⟨?_, ?_⟩
    · apply Complex.ext <;> simp [Complex.inv_im, h1]
    · rw [Complex.neg_re, Complex.inv_re, ← neg_div]
      exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
  have hprod : ∀ M : Multiset ℂ, (∀ ρ ∈ M, -ρ⁻¹ = (((-ρ⁻¹).re : ℝ) : ℂ) ∧ 0 ≤ (-ρ⁻¹).re) → ∀ t : ℝ,
      ((M.map (fun ρ => 1 - Polynomial.C ρ⁻¹ * Polynomial.X)).prod).eval (t:ℂ) =
        ((((M.map (fun ρ => (-ρ⁻¹).re)).map (fun a => 1 + a * t)).prod : ℝ) : ℂ) ∧
      -(M.map (fun ρ => ρ⁻¹)).sum = (((M.map (fun ρ => (-ρ⁻¹).re)).sum : ℝ) : ℂ) := by
    intro M
    induction M using Multiset.induction_on with
    | empty => intro _ t; simp
    | cons a M ih =>
      intro hM t
      obtain ⟨i1, i2⟩ := ih (fun ρ hρ => hM ρ (Multiset.mem_cons_of_mem hρ)) t
      have ha := (hM a (Multiset.mem_cons_self _ _)).1
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Polynomial.eval_mul]
      constructor
      · rw [i1, Complex.ofReal_mul]
        congr 1
        rw [Complex.ofReal_add, Complex.ofReal_mul, ← ha]
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Complex.ofReal_one]
        ring
      · rw [neg_add, i2, Complex.ofReal_add, ← ha]
  refine ⟨H.roots.map (fun ρ => (-ρ⁻¹).re), ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 ha
    exact (hinv ρ hρ).2
  · rw [Multiset.card_map]
    refine (Polynomial.card_roots' H).trans (Polynomial.natDegree_map_le.trans ?_)
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hh.totalDegree_le
  · intro t
    have h1 : H.eval (t:ℂ) = ((MvPolynomial.eval (Fin.cons t x : Fin (n+1) → ℝ) p : ℝ) : ℂ) := by
      rw [hev, ← aeval_real]
      congr 2
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hz]
    rw [hf, Polynomial.eval_mul, Polynomial.eval_C, (hprod _ hinv t).1, hH0'] at h1
    exact_mod_cast h1.symm
  · have h1 := hco 1
    rw [hf, Polynomial.coeff_C_mul, (poly_form_coeff _).2, (hprod _ hinv 0).2, hH0'] at h1
    exact_mod_cast h1.symm

noncomputable def esyC {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℕ) (b : ι → ℂ) : ℂ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, b i

theorem esyC_insert {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι) (hr : r ∉ s) (k : ℕ) (b : ι → ℂ) :
    esyC (insert r s) (k+1) b = esyC s (k+1) b + b r * esyC s k b := by
  unfold esyC
  rw [Finset.powersetCard_succ_insert hr, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.prod_insert (fun h => hr ((Finset.mem_powersetCard.1 ht).1 h))]
    · intro t ht t' ht' h
      have h1 : r ∉ t := fun h => hr ((Finset.mem_powersetCard.1 ht).1 h)
      have h2 : r ∉ t' := fun h => hr ((Finset.mem_powersetCard.1 ht').1 h)
      rw [← Finset.erase_insert h1, ← Finset.erase_insert h2]
      exact congrArg (fun z => Finset.erase z r) h
  · rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 ht'
    exact hr ((Finset.mem_powersetCard.1 ht).1 (Finset.mem_insert_self _ _))

theorem esyC_erase {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι) (hr : r ∈ s) (k : ℕ) (b : ι → ℂ) :
    esyC s (k+1) b = esyC (s.erase r) (k+1) b + b r * esyC (s.erase r) k b := by
  conv_lhs => rw [← Finset.insert_erase hr]
  exact esyC_insert _ _ (Finset.notMem_erase _ _) _ _

theorem esyC_euler {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → ℂ) : ∀ (k : ℕ),
    ∑ i ∈ s, b i * esyC (s.erase i) k b = (k+1) * esyC s (k+1) b := by
  induction s using Finset.induction_on with
  | empty => intro k; simp [esyC]
             try (rw [Finset.powersetCard_eq_empty.2] <;> simp)
  | insert r s hr ih =>
    intro k
    rw [Finset.sum_insert hr, Finset.erase_insert hr]
    cases k with
    | zero =>
      have h0 : ∀ u : Finset ι, esyC u 0 b = 1 := fun u => by simp [esyC]
      have h1 := ih 0
      rw [esyC_insert _ _ hr]
      simp only [h0] at h1 ⊢
      rw [h1]; push_cast; ring
    | succ k =>
      have h1 := ih (k+1)
      have h2 := ih k
      have h3 : ∑ i ∈ s, b i * esyC ((insert r s).erase i) (k+1) b =
          ∑ i ∈ s, b i * esyC (s.erase i) (k+1) b + b r * ∑ i ∈ s, b i * esyC (s.erase i) k b := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ r := fun h => hr (h ▸ hi)
        rw [Finset.erase_insert_of_ne (Ne.symm hne), esyC_insert _ _ (fun h => hr (Finset.mem_of_mem_erase h))]
        ring
      rw [h3, h1, h2, esyC_insert _ _ hr]
      push_cast; ring

theorem esyC_ratio {ι : Type*} [DecidableEq ι] (b : ι → ℂ) (hb : ∀ i, 0 < (b i).re) : ∀ (k : ℕ) (s : Finset ι),
    k + 1 ≤ s.card → esyC s k b ≠ 0 ∧ 0 < (esyC s (k+1) b / esyC s k b).re := by
  have e0 : ∀ u : Finset ι, esyC u 0 b = 1 := fun u => by simp [esyC]
  intro k
  induction k with
  | zero =>
    intro s hs
    refine ⟨by rw [e0]; exact one_ne_zero, ?_⟩
    have h1 := esyC_euler s b 0
    simp only [e0] at h1
    have : esyC s (0+1) b = ∑ i ∈ s, b i := by
      have := h1.symm; push_cast at this; simpa using this
    rw [this, e0, div_one, Complex.re_sum]
    exact Finset.sum_pos (fun i _ => hb i) (Finset.card_pos.1 (by omega))
  | succ k ih =>
    intro s hs
    have key : ∀ i ∈ s, esyC s (k+1) b ≠ 0 ∧ 0 < (b i * esyC (s.erase i) (k+1) b / esyC s (k+1) b).re := by
      intro i hi
      obtain ⟨h1, h2⟩ := ih (s.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
      have h3 := esyC_erase s i hi k b
      set u := esyC (s.erase i) (k+1) b
      set v := esyC (s.erase i) k b
      have h4 : esyC s (k+1) b = v * (u / v + b i) := by rw [h3]; field_simp
      have hu : u / v ≠ 0 := fun h => by rw [h] at h2; simp at h2
      have hbi : b i ≠ 0 := fun h => by have := hb i; rw [h] at this; simp at this
      have h5 : u / v + b i ≠ 0 := fun h => by
        have := congrArg Complex.re h
        rw [Complex.add_re, Complex.zero_re] at this
        linarith [hb i]
      refine ⟨by rw [h4]; exact mul_ne_zero h1 h5, ?_⟩
      have h6 : b i * u / esyC s (k+1) b = ((b i)⁻¹ + (u/v)⁻¹)⁻¹ := by
        have hu0 : u ≠ 0 := fun h => hu (by rw [h, zero_div])
        rw [h4]
        have h7 : (b i)⁻¹ + (u/v)⁻¹ = (u/v + b i) / (b i * (u/v)) := by field_simp
        rw [h7, inv_div]; field_simp
      rw [h6]
      have inv_re : ∀ w : ℂ, 0 < w.re → 0 < (w⁻¹).re := fun w hw => by
        rw [Complex.inv_re]
        exact div_pos hw (Complex.normSq_pos.2 (fun h => by rw [h] at hw; simp at hw))
      apply inv_re
      rw [Complex.add_re]
      exact add_pos (inv_re _ (hb i)) (inv_re _ h2)
    obtain ⟨i0, hi0⟩ := Finset.card_pos.1 (show 0 < s.card by omega)
    refine ⟨(key i0 hi0).1, ?_⟩
    have h1 := esyC_euler s b (k+1)
    have h2 : esyC s (k+1+1) b / esyC s (k+1) b = ((1/((k:ℝ)+2) : ℝ) : ℂ) * ∑ i ∈ s, (b i * esyC (s.erase i) (k+1) b / esyC s (k+1) b) := by
      rw [← Finset.sum_div, h1]
      push_cast
      have : ((k:ℂ)+2) ≠ 0 := by
        have : ((k+2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        push_cast at this; exact this
      field_simp
      ring
    rw [h2, Complex.re_ofReal_mul, Complex.re_sum]
    exact mul_pos (by positivity) (Finset.sum_pos (fun i hi => (key i hi).2) ⟨i0, hi0⟩)

noncomputable def LL {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j

noncomputable def PP {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : MvPolynomial (Fin n) ℝ :=
  (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, LL A i) * (∑ j, MvPolynomial.X j)^(n-k)

theorem PP_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (z : Fin n → ℂ) :
    MvPolynomial.aeval z (PP A k) = esyC Finset.univ k (fun i => ∑ j, (A i j : ℂ) * z j) * (∑ j, z j)^(n-k) := by
  simp [PP, LL, esyC]

theorem LL_hom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : (LL A i).IsHomogeneous 1 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  have := (MvPolynomial.isHomogeneous_C (Fin n) (A i j)).mul (MvPolynomial.isHomogeneous_X ℝ j)
  simpa using this

theorem PP_hom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) : (PP A k).IsHomogeneous n := by
  have h1 : (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, LL A i).IsHomogeneous k := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
    have := MvPolynomial.IsHomogeneous.prod s (fun i => LL A i) (fun _ => 1) (fun i _ => LL_hom A i)
    simpa [(Finset.mem_powersetCard.1 hs).2] using this
  have h2 : (∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_X ℝ j
  have h3 := h1.mul (h2.pow (n-k))
  rw [show k + 1 * (n-k) = n by omega] at h3
  exact h3

def NNc {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop := ∀ m, 0 ≤ p.coeff m

theorem NNc_mul {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (hp : NNc p) (hq : NNc q) : NNc (p*q) := fun m => by
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

theorem NNc_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) (h : ∀ i ∈ s, NNc (f i)) : NNc (∑ i ∈ s, f i) := fun m => by
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun x hx => h x hx m

theorem NNc_one {n : ℕ} : NNc (1 : MvPolynomial (Fin n) ℝ) := fun m => by
  classical
  rw [MvPolynomial.coeff_one]; split_ifs <;> norm_num

theorem NNc_X {n : ℕ} (j : Fin n) : NNc (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) := fun m => by
  classical
  rw [MvPolynomial.coeff_X']; split_ifs <;> norm_num

theorem PP_nn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) : NNc (PP A k) := by
  classical
  have hL : ∀ i, NNc (LL A i) := fun i => NNc_sum _ _ fun j _ m => by
    rw [MvPolynomial.coeff_C_mul]; exact mul_nonneg (hA i j) (NNc_X j m)
  refine NNc_mul _ _ (NNc_sum _ _ fun s _ => ?_) ?_
  · refine Finset.prod_induction _ NNc (fun a b => NNc_mul a b) NNc_one (fun i _ => hL i)
  · induction (n-k) with
    | zero => rw [pow_zero]; exact NNc_one
    | succ m ih => rw [pow_succ]; exact NNc_mul _ _ ih (NNc_sum _ _ fun j _ => NNc_X j)

theorem xlogx_tangent (q q0 : ℝ) (h0 : 0 < q0) (h1 : q0 < 1) (hq : 0 < q) (hq1 : q ≤ 1) :
    q0 * Real.log q0 + (1 + Real.log q0) * (q - q0) + (q - q0)^2/2 ≤ q * Real.log q := by
  set f : ℝ → ℝ := fun x => x * Real.log x - (q0 * Real.log q0 + (1 + Real.log q0) * (x - q0) + (x - q0)^2/2) with hf
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt f (Real.log x - Real.log q0 - (x - q0)) x := by
    intro x hx
    have h1 := (Real.hasDerivAt_mul_log hx.ne')
    have h2 : HasDerivAt (fun x : ℝ => q0 * Real.log q0 + (1 + Real.log q0) * (x - q0) + (x - q0)^2/2)
        ((1 + Real.log q0) * 1 + (2 * (x - q0)^(2-1) * 1)/2) x := by
      have h3 : HasDerivAt (fun x : ℝ => x - q0) 1 x := (hasDerivAt_id x).sub_const q0
      exact ((h3.const_mul (1 + Real.log q0)).const_add (q0 * Real.log q0)).add ((h3.pow 2).div_const 2)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hf0 : f q0 = 0 := by simp [hf]
  suffices h : f q0 ≤ f q by
    rw [hf0] at h; simp only [hf] at h; linarith
  rcases le_total q0 q with hle | hle
  · have hm : MonotoneOn f (Set.Icc q0 q) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (hd x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        rw [(hd x hx0).deriv]
        have h2 := Real.log_le_sub_one_of_pos (div_pos h0 hx0)
        rw [Real.log_div h0.ne' hx0.ne'] at h2
        have h3 : x - q0 ≤ 1 - q0 / x := by
          rw [show 1 - q0/x = (x - q0)/x by field_simp, le_div_iff₀ hx0]
          nlinarith [hx.1, hx.2]
        linarith
    exact hm ⟨le_refl _, hle⟩ ⟨hle, le_refl _⟩ hle
  · have hm : AntitoneOn f (Set.Icc q q0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (hd x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        rw [(hd x hx0).deriv]
        have h2 := Real.log_le_sub_one_of_pos (div_pos hx0 h0)
        rw [Real.log_div hx0.ne' h0.ne'] at h2
        have h3 : x / q0 - 1 ≤ x - q0 := by
          rw [show x/q0 - 1 = (x - q0)/q0 by field_simp, div_le_iff₀ h0]
          nlinarith [hx.1, hx.2]
        linarith
    exact hm ⟨le_refl _, hle⟩ ⟨hle, le_refl _⟩ hle

theorem slice_opt (N : ℕ) (hN : 1 ≤ N) (a : Fin (N+1) → ℝ) (ha : ∀ i, 0 ≤ a i) (t : ℝ) (ht : 0 < t)
    (hs : ∑ i, a i * t / (1 + a i * t) = 1) :
    ((N:ℝ)/(N+1))^N * (1 + (∑ i, (a i * t / (1 + a i * t) - 1/((N:ℝ)+1))^2)/2) * ∏ i, (1 + a i * t) ≤ t * ∑ i, a i := by
  have hpos : ∀ i, 0 < 1 + a i * t := fun i => by have := mul_nonneg (ha i) ht.le; linarith
  set p : Fin (N+1) → ℝ := fun i => a i * t / (1 + a i * t) with hp
  have hq : ∀ i, 1 - p i = 1 / (1 + a i * t) := fun i => by
    have := hpos i; simp only [hp]; field_simp; ring
  have hq0 : ∀ i, 0 < 1 - p i := fun i => by rw [hq]; exact div_pos one_pos (hpos i)
  have hp0 : ∀ i, 0 ≤ p i := fun i => div_nonneg (mul_nonneg (ha i) ht.le) (hpos i).le
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  set q0 : ℝ := (N:ℝ)/(N+1) with hq0d
  have hq0p : 0 < q0 := by positivity
  have hq01 : q0 < 1 := by rw [hq0d, div_lt_one (by positivity)]; linarith
  have e0 : 1 - q0 = 1/((N:ℝ)+1) := by rw [hq0d]; field_simp; ring
  have hent : (N:ℝ) * Real.log q0 + (∑ i, (p i - 1/((N:ℝ)+1))^2)/2 ≤ ∑ i, (1 - p i) * Real.log (1 - p i) := by
    have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => xlogx_tangent (1 - p i) q0 hq0p hq01 (hq0 i) (by linarith [hp0 i]))
    refine le_trans (le_of_eq ?_) h1
    have h2 : ∑ i : Fin (N+1), (1 - p i - q0) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hs]
      simp [hq0d]; field_simp; ring
    have h2' : ∑ i : Fin (N+1), (1 + Real.log q0) * (1 - p i - q0) = 0 := by rw [← Finset.mul_sum, h2, mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2', Finset.sum_div]
    have h3 : ∀ i, (1 - p i - q0)^2/2 = (p i - 1/((N:ℝ)+1))^2/2 := fun i => by rw [← e0]; ring
    simp only [h3]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((N+1:ℕ):ℝ) * (q0 * Real.log q0) = N * Real.log q0 := by
      rw [← mul_assoc]; congr 1; rw [hq0d]; push_cast; field_simp
    rw [this]; ring
  have hcv : ∑ i, p i * (-Real.log (1 - p i)) ≤ Real.log (∑ i, p i * (1 + a i * t)) := by
    have := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (w := p) (p := fun i => 1 + a i * t)
      (fun i _ => hp0 i) hs (fun i _ => hpos i)
    simp only [smul_eq_mul] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
    rw [hq i, one_div, Real.log_inv, neg_neg]
  have hsum : ∑ i, p i * (1 + a i * t) = t * ∑ i, a i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hpos i; simp only [hp]; field_simp
  rw [hsum] at hcv
  have hprod : Real.log (∏ i, (1 + a i * t)) = ∑ i, -Real.log (1 - p i) := by
    rw [Real.log_prod (fun i _ => (hpos i).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq i, one_div, Real.log_inv, neg_neg]
  have hPi : 0 < ∏ i, (1 + a i * t) := Finset.prod_pos fun i _ => hpos i
  have hSpos : 0 < t * ∑ i, a i := by
    rw [← hsum]
    have : ∑ i, p i ≤ ∑ i, p i * (1 + a i * t) := Finset.sum_le_sum fun i _ => by
      have := mul_nonneg (ha i) ht.le
      nlinarith [hp0 i, mul_nonneg (hp0 i) this]
    rw [hs] at this; linarith
  have hfin : (N:ℝ) * Real.log q0 + (∑ i, (p i - 1/((N:ℝ)+1))^2)/2 + Real.log (∏ i, (1 + a i * t)) ≤ Real.log (t * ∑ i, a i) := by
    rw [hprod]
    have : ∑ i, (1 - p i) * Real.log (1 - p i) + ∑ i, -Real.log (1 - p i) = ∑ i, p i * (-Real.log (1 - p i)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have h5 := Real.exp_le_exp.2 hfin
  rw [Real.exp_add, Real.exp_add, Real.exp_log hSpos, Real.exp_log hPi, ← Real.log_pow, Real.exp_log (pow_pos hq0p N)] at h5
  refine le_trans ?_ h5
  have := Real.add_one_le_exp ((∑ i, (p i - 1/((N:ℝ)+1))^2)/2)
  gcongr
  linarith

theorem eval_cons_poly {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    MvPolynomial.eval (Fin.cons t x : Fin (n+1) → ℝ) p =
      Polynomial.eval t (Polynomial.map (MvPolynomial.eval x) (MvPolynomial.finSuccEquiv ℝ n p)) := by
  exact MvPolynomial.eval_eq_eval_mv_eval' x t p

theorem dz_hom {n d : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ) (hh : p.IsHomogeneous (d+1)) : (dz p 1).IsHomogeneous d := by
  intro m hm
  rw [dz, MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have h := hh hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h ⊢
  rw [Fin.sum_univ_succ] at h
  simp only [Finsupp.cons_zero, Finsupp.cons_succ, Pi.one_apply, smul_eq_mul, mul_one] at h ⊢
  omega

/-- linear lower bound passes to the first coefficient when the constant one vanishes -/
theorem slice_zero {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ) (h0 : dz p 0 = 0) (x : Fin n → ℝ) (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → C * t ≤ MvPolynomial.eval (Fin.cons t x : Fin (n+1) → ℝ) p) :
    C ≤ MvPolynomial.eval x (dz p 1) := by
  set q := Polynomial.map (MvPolynomial.eval x) (MvPolynomial.finSuccEquiv ℝ n p) with hq
  have hq0 : q.coeff 0 = 0 := by
    rw [hq, Polynomial.coeff_map]; change MvPolynomial.eval x (dz p 0) = 0; rw [h0, map_zero]
  have hq1 : q.coeff 1 = MvPolynomial.eval x (dz p 1) := by rw [hq, Polynomial.coeff_map]; rfl
  have e : ∀ t, q.eval t = t * q.divX.eval t := fun t => by
    conv_lhs => rw [← Polynomial.divX_mul_X_add q]
    simp [hq0, mul_comm]
  have h1 : q.divX.eval 0 = q.coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
  rw [← hq1, ← h1]
  have hc : Filter.Tendsto (fun t : ℝ => q.divX.eval t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (q.divX.eval 0)) :=
    (q.divX.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have h2 := h t ht'
  rw [eval_cons_poly, ← hq, e] at h2
  nlinarith

noncomputable def gc (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, ((i:ℝ)/(i+1))^i

theorem gc_pos (n : ℕ) : 0 < gc n := by
  refine Finset.prod_pos fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp
  · positivity

theorem gc_eq (n : ℕ) (hn : 1 ≤ n) : gc n * (n:ℝ)^n = n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => simp [gc]
  | succ n hn ih =>
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    unfold gc at ih ⊢
    rw [Finset.prod_range_succ, Nat.factorial_succ, div_pow]
    push_cast
    rw [← ih]
    field_simp
    try ring

theorem mv_slice {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ) (hc : ∀ m, 0 ≤ p.coeff m) (hh : p.IsHomogeneous (n+1))
    (hs : StabC p) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → C * t ≤ MvPolynomial.eval (Fin.cons t x : Fin (n+1) → ℝ) p) :
    C * ((n:ℝ) / (n+1))^n ≤ MvPolynomial.eval x (dz p 1) := by
  by_cases h0 : dz p 0 = 0
  · refine le_trans ?_ (slice_zero p h0 x C h)
    have : ((n:ℝ) / (n+1))^n ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
    nlinarith
  · obtain ⟨A, hA, hcard, h1, h2⟩ := slice_factor p hc hh hs h0 x hx
    have hpos := mv_pos _ (dz_coeff_nonneg p hc 0) h0 x hx
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, mul_one]
      rw [h2]
      have hform : ∀ t : ℝ, (A.map (fun a => 1 + a * t)).prod = 1 + A.sum * t := by
        intro t
        rcases Nat.lt_or_ge A.card 1 with h3 | h3
        · have : A = 0 := Multiset.card_eq_zero.1 (by omega)
          subst this; simp
        · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 (show A.card = 1 by omega)
          simp
      set c := MvPolynomial.eval x (dz p 0)
      by_contra hcon
      push_neg at hcon
      have h3 : 0 < C - c * A.sum := by linarith
      have h4 := h (2*c/(C - c * A.sum)) (by positivity)
      rw [h1, hform] at h4
      have h5 : (C - c * A.sum) * (2*c/(C - c * A.sum)) = 2 * c := by field_simp
      nlinarith
    · rw [h2]
      exact slice_bound n hn A hA hcard _ C hpos hC (fun t ht => by rw [← h1]; exact h t ht)

theorem gurvits : ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (_ : ∀ m, 0 ≤ p.coeff m) (_ : p.IsHomogeneous n)
    (_ : StabC p) (C : ℝ) (_ : 0 ≤ C) (_ : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → C * ∏ i, x i ≤ MvPolynomial.eval x p),
    C * gc n ≤ p.coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) := by
  intro n
  induction n with
  | zero =>
    intro p hc hh hs C hC h
    have h1 := h (fun i => i.elim0) (fun i => i.elim0)
    have e : MvPolynomial.eval (fun i : Fin 0 => (i.elim0 : ℝ)) p = p.coeff 0 := by
      rw [MvPolynomial.eq_C_of_isEmpty p]; simp
    rw [e] at h1
    have e2 : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 0 => 1)) = 0 := Subsingleton.elim _ _
    rw [e2]
    simpa [gc] using h1
  | succ n ih =>
    intro p hc hh hs C hC h
    have h1 := ih (dz p 1) (dz_coeff_nonneg p hc 1) (dz_hom p hh) (stab_dz p hc hh hs) (C * ((n:ℝ) / (n+1))^n) (by positivity)
      (fun x hx => by
        have hP : 0 ≤ ∏ i, x i := Finset.prod_nonneg fun i _ => (hx i).le
        have := mv_slice p hc hh hs x hx (C * ∏ i, x i) (by positivity) (fun t ht => by
          have h2 := h (Fin.cons t x) (fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp [ht, hx])
          rw [Fin.prod_univ_succ] at h2
          simp only [Fin.cons_zero, Fin.cons_succ] at h2
          linarith)
        linarith)
    rw [dz, MvPolynomial.finSuccEquiv_coeff_coeff] at h1
    have e : (Finsupp.cons 1 (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => 1)) : Fin (n+1) →₀ ℕ) =
        Finsupp.equivFunOnFinite.symm (fun _ => 1) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [e] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold gc
    rw [Finset.prod_range_succ]; ring

theorem ones_iff {n : ℕ} (p : Fin n → Fin n) :
    (∑ i, Finsupp.single (p i) 1 : Fin n →₀ ℕ) = Finsupp.equivFunOnFinite.symm (fun _ => 1) ↔ Function.Injective p := by
  have e : ∀ j, (∑ i, Finsupp.single (p i) 1 : Fin n →₀ ℕ) j = (Finset.univ.filter (fun i => p i = j)).card := by
    intro j
    rw [Finsupp.finset_sum_apply, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]
  constructor
  · intro h a b hab
    have h1 := e (p b)
    rw [h] at h1
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h1
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1.symm
    have ha : a ∈ Finset.univ.filter (fun i => p i = p b) := by simp [hab]
    have hb : b ∈ Finset.univ.filter (fun i => p i = p b) := by simp
    rw [hc, Finset.mem_singleton] at ha hb
    rw [ha, hb]
  · intro h
    ext j
    rw [e]
    obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 h) j
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [Finset.card_eq_one]
    exact ⟨i, by ext a; simp [h.eq_iff]⟩

theorem coeff_prod_lin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (∏ i, LL B i).coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) = ∑ g : Fin n ↪ Fin n, ∏ i, B i (g i) := by
  classical
  unfold LL
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  have e : ∀ p : Fin n → Fin n, (∏ i, (MvPolynomial.C (B i (p i)) * MvPolynomial.X (p i) : MvPolynomial (Fin n) ℝ)).coeff
      (Finsupp.equivFunOnFinite.symm (fun _ => 1)) = if Function.Injective p then ∏ i, B i (p i) else 0 := by
    intro p
    rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.coeff_C_mul]
    have : (∏ i, (MvPolynomial.X (p i) : MvPolynomial (Fin n) ℝ)) = MvPolynomial.monomial (∑ i, Finsupp.single (p i) 1) 1 := by
      rw [MvPolynomial.monomial_sum_one]; rfl
    rw [this, MvPolynomial.coeff_monomial]
    simp only [ones_iff]
    split_ifs <;> simp
  rw [Fintype.piFinset_univ, Finset.sum_congr rfl (fun p _ => e p), ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun g _ => (g : Fin n → Fin n)) (fun g _ => by simp [g.injective]) (fun a _ b _ h => DFunLike.coe_injective h)
    (fun p hp => ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)

theorem subperm_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    subpermanents A k = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ h : s ↪ Fin n, ∏ i : s, A i (h i) := by
  classical
  unfold subpermanents
  have h0 : ∀ F : Finset (Fin n) → ℝ, ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, F s = ∑ s : Index n k, F s.val := by
    intro F
    exact Finset.sum_subtype _ (fun s => by simp [Finset.mem_powersetCard]) F
  rw [h0]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ∀ t : Index n k, Matrix.permanent (fun (i j : Fin k) => A (s.val.orderIsoOfFin s.property i) (t.val.orderIsoOfFin t.property j)) =
      ∑ σ : Equiv.Perm (Fin k), ∏ i, A (s.val.orderIsoOfFin s.property i) (t.val.orderIsoOfFin t.property (σ i)) := by
    intro t
    exact Eq.trans (Matrix.permanent_transpose _).symm rfl
  simp only [h1]
  rw [sum_index_perm n k (fun g => ∏ i, A (s.val.orderIsoOfFin s.property i) (g i))]
  refine Fintype.sum_equiv (Equiv.embeddingCongr (s.val.orderIsoOfFin s.property).toEquiv (Equiv.refl _)) _ _ fun g => ?_
  refine Fintype.prod_equiv (s.val.orderIsoOfFin s.property).toEquiv _ _ fun i => ?_
  simp [Equiv.embeddingCongr]

theorem PP_coeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) :
    (PP A k).coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) = ((n-k).factorial : ℝ) * subpermanents A k := by
  classical
  unfold PP
  rw [Finset.sum_mul, MvPolynomial.coeff_sum, subperm_rows, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hc := (Finset.mem_powersetCard.1 hs).2
  have e1 : (∏ i ∈ s, LL A i) * (∑ j, MvPolynomial.X j)^(n-k) = ∏ i, LL (fun i j => if i ∈ s then A i j else 1) i := by
    rw [← Finset.prod_mul_prod_compl s]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [LL, hi]
    · rw [Finset.prod_congr rfl (g := fun _ => ∑ j, MvPolynomial.X j) (fun i hi => ?_), Finset.prod_const, Finset.card_compl, hc, Fintype.card_fin]
      simp [LL, Finset.mem_compl.1 hi]
  rw [e1]
  refine (coeff_prod_lin _).trans ?_
  have e2 : ∀ g : Fin n ↪ Fin n, ∏ i, (if i ∈ s then A i (g i) else 1) = ∏ i : s, A i (g i) := by
    intro g
    rw [Finset.prod_ite_mem, Finset.univ_inter, ← Finset.prod_coe_sort]
  simp only [e2]
  have h := sum_emb_restrict (n := n) s (fun h => ∏ i : s, A i (h i))
  rw [h, hc, Nat.descFactorial_self]

theorem esy_perm {n : ℕ} (k : ℕ) (z : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    esy Finset.univ k (fun i => z (σ i)) = esy Finset.univ k z := by
  unfold esy
  refine Finset.sum_equiv (Equiv.finsetCongr σ) (fun t => ?_) (fun t _ => ?_)
  · simp [Finset.mem_powersetCard]
  · simp

theorem rhoe_scale {n : ℕ} (k : ℕ) (hk : k ≤ n) (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) (l : ℝ) (hl : 0 < l) :
    rhoe Finset.univ k (fun i => l * z i) = l * rhoe Finset.univ k z := by
  unfold rhoe
  rw [esy_two_mul, esy_two_mul]
  have := esy_pos Finset.univ k z (fun i _ => hz i) (by simpa using hk)
  field_simp
  try ring

theorem rhoe_DS {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (k : ℕ) (hk : k ≤ n)
    (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) :
    (∀ i, 0 < ∑ j, A i j * z j) ∧ rhoe Finset.univ k z ≤ rhoe Finset.univ k (fun i => ∑ j, A i j * z j) := by
  have hmem : A ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    mem_doublyStochastic_iff_sum.2 hA
  rw [doublyStochastic_eq_convexHull_permMatrix] at hmem
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := {B | (∀ i, 0 < ∑ j, B i j * z j) ∧
    rhoe Finset.univ k z ≤ rhoe Finset.univ k (fun i => ∑ j, B i j * z j)}
  have hconv : Convex ℝ S := by
    intro B hB C hC a b ha hb hab
    have e : ∀ i, ∑ j, (a • B + b • C) i j * z j = a * (∑ j, B i j * z j) + b * ∑ j, C i j * z j := by
      intro i
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rcases ha.eq_or_lt with ha0 | ha0
    · have hb1 : b = 1 := by linarith
      subst hb1; subst ha0; simpa using hC
    rcases hb.eq_or_lt with hb0 | hb0
    · have ha1 : a = 1 := by linarith
      subst ha1; subst hb0; simpa using hB
    refine ⟨fun i => ?_, ?_⟩
    · rw [e]; exact add_pos (mul_pos ha0 (hB.1 i)) (mul_pos hb0 (hC.1 i))
    · simp only [e]
      have h := rhoe_super k Finset.univ (fun i => a * ∑ j, B i j * z j) (fun i => b * ∑ j, C i j * z j)
        (fun i _ => mul_pos ha0 (hB.1 i)) (fun i _ => mul_pos hb0 (hC.1 i)) (by simpa using hk)
      rw [rhoe_scale k hk _ hB.1 a ha0, rhoe_scale k hk _ hC.1 b hb0] at h
      refine le_trans ?_ h
      have h1 := mul_le_mul_of_nonneg_left hB.2 ha
      have h2 := mul_le_mul_of_nonneg_left hC.2 hb
      calc rhoe Finset.univ k z = a * rhoe Finset.univ k z + b * rhoe Finset.univ k z := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add h1 h2
  have hsub : {x | ∃ σ, Equiv.Perm.permMatrix ℝ σ = x} ⊆ S := by
    rintro _ ⟨σ, rfl⟩
    have e : ∀ i, ∑ j, (Equiv.Perm.permMatrix ℝ σ) i j * z j = z (σ i) := by
      intro i
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    refine ⟨fun i => by rw [e]; exact hz _, ?_⟩
    simp only [e]
    unfold rhoe
    rw [esy_perm, esy_perm]
  exact convexHull_min hsub hconv hmem

theorem esy_zero' {n : ℕ} (z : Fin n → ℝ) : esy Finset.univ 0 z = 1 := by simp [esy]

theorem esy_succ_rhoe {n : ℕ} (k : ℕ) (hk : k ≤ n) (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) :
    esy Finset.univ (k+1) z = esy Finset.univ k z * rhoe Finset.univ k z := by
  have := esy_pos Finset.univ k z (fun i _ => hz i) (by simpa using hk)
  unfold rhoe; field_simp

theorem esy_DS {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (k : ℕ) (hk : k ≤ n)
    (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) : esy Finset.univ k z ≤ esy Finset.univ k (fun i => ∑ j, A i j * z j) := by
  induction k with
  | zero => rw [esy_zero', esy_zero']
  | succ k ih =>
    obtain ⟨h1, h2⟩ := rhoe_DS A hA k (by omega) z hz
    rw [esy_succ_rhoe k (by omega) z hz, esy_succ_rhoe k (by omega) _ h1]
    have h3 := ih (by omega)
    have h4 := esy_pos Finset.univ k z (fun i _ => hz i) (by simp; omega)
    have h5 : 0 ≤ rhoe Finset.univ k z := div_nonneg (esy_pos Finset.univ (k+1) z (fun i _ => hz i) (by simpa using hk)).le h4.le
    exact mul_le_mul h3 h2 h5 (h4.le.trans h3)

theorem esy_const {n : ℕ} (k : ℕ) (c : ℝ) : esy (Finset.univ : Finset (Fin n)) k (fun _ => c) = (n.choose k : ℝ) * c^k := by
  unfold esy
  rw [Finset.sum_congr rfl (fun t ht => by rw [Finset.prod_const, (Finset.mem_powersetCard.1 ht).2])]
  simp

theorem rhoe_mean {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k ≤ n) (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) :
    rhoe Finset.univ k z * n.choose k ≤ n.choose (k+1) * ((∑ j, z j)/n) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hJ : DoublyStochastic (fun _ _ : Fin n => 1/(n:ℝ)) := by
    refine ⟨fun _ _ => by positivity, fun _ => ?_, fun _ => ?_⟩ <;> · simp; field_simp
  obtain ⟨_, h⟩ := rhoe_DS _ hJ k hk z hz
  have e : ∑ j, 1/(n:ℝ) * z j = (∑ j, z j)/n := by rw [← Finset.mul_sum]; ring
  simp only [e] at h
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS : 0 < (∑ j, z j)/n := div_pos (Finset.sum_pos (fun i _ => hz i) Finset.univ_nonempty) hn0
  set m := (∑ j, z j)/n
  unfold rhoe at h ⊢
  rw [esy_const, esy_const] at h
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  calc _ ≤ (n.choose (k+1) * m^(k+1)) / (n.choose k * m^k) * n.choose k := mul_le_mul_of_nonneg_right h hc.le
    _ = _ := by rw [pow_succ]; field_simp

theorem esy_top {ι : Type*} [DecidableEq ι] (z : ι → ℝ) (s : Finset ι) : esy s s.card z = ∏ i ∈ s, z i := by
  simp [esy, Finset.powersetCard_self]

theorem esy_sub_top {ι : Type*} [DecidableEq ι] (z : ι → ℝ) (hz : ∀ i, 0 < z i) (s : Finset ι) (m : ℕ) (hm : s.card = m+1) :
    esy s m z = (∏ i ∈ s, z i) * ∑ i ∈ s, 1 / z i := by
  induction m generalizing s with
  | zero =>
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hm
    have := hz a
    simp [esy]; field_simp
  | succ m ih =>
    obtain ⟨r, hr⟩ := Finset.card_pos.1 (show 0 < s.card by omega)
    have hc : (s.erase r).card = m+1 := by rw [Finset.card_erase_of_mem hr]; omega
    have hnm := Finset.notMem_erase r s
    rw [← Finset.insert_erase hr, esy_insert _ _ hnm, ih _ hc, Finset.prod_insert hnm, Finset.sum_insert hnm]
    have h1 := esy_top z (s.erase r)
    rw [hc] at h1
    rw [h1]
    have := hz r
    field_simp

theorem PP_low {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (k : ℕ) (hk : k < n)
    (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) :
    (n.choose k : ℝ) * (n:ℝ)^(n-k) * (((∑ j, z j) * ∑ j, 1 / z j) / (n:ℝ)^2) * ∏ i, z i ≤
      esy Finset.univ k (fun i => ∑ j, A i j * z j) * (∑ j, z j)^(n-k) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hS : 0 < ∑ j, z j := Finset.sum_pos (fun i _ => hz i) Finset.univ_nonempty
  set m := (∑ j, z j)/n with hm
  have hm0 : 0 < m := div_pos hS hn0
  have key : ∀ i, k + i ≤ n - 1 → esy Finset.univ (k+i) z * n.choose k ≤ esy Finset.univ k z * n.choose (k+i) * m^i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := rhoe_mean (by omega) (k+i) (by omega) z hz
      rw [← add_assoc, esy_succ_rhoe (k+i) (by omega) z hz]
      have hc : (0:ℝ) < n.choose (k+i) := by exact_mod_cast Nat.choose_pos (by omega)
      have h4 := esy_pos Finset.univ (k+i) z (fun i _ => hz i) (by simp; omega)
      have h5 := esy_pos Finset.univ k z (fun i _ => hz i) (by simp; omega)
      have h6 : 0 ≤ rhoe Finset.univ (k+i) z := div_nonneg (esy_pos Finset.univ (k+i+1) z (fun i _ => hz i) (by simp; omega)).le h4.le
      refine le_of_mul_le_mul_right ?_ hc
      have h7 := mul_le_mul h1 h2 (mul_nonneg h6 hc.le) (by positivity)
      calc _ = esy Finset.univ (k+i) z * n.choose k * (rhoe Finset.univ (k+i) z * n.choose (k+i)) := by ring
        _ ≤ _ := h7
        _ = _ := by rw [pow_succ]; ring
  have h1 := key (n-1-k) (by omega)
  rw [show k + (n-1-k) = n-1 by omega] at h1
  have h2 := esy_sub_top z hz Finset.univ (n-1) (by simp; omega)
  have h3 : (n.choose (n-1) : ℝ) = n := by
    have : n.choose (n-1) = n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
      simp
    rw [this]
  rw [h2, h3] at h1
  have h4 := esy_DS A hA k hk.le z hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (pow_pos hS _).le)
  have e1 : (∑ j, z j)^(n-k) = (n:ℝ)^(n-k) * (m^(n-1-k) * m) := by
    rw [← pow_succ, show n-1-k+1 = n-k by omega, ← mul_pow]; congr 1; rw [hm]; field_simp
  have e2 : (∑ j, z j) = n * m := by rw [hm]; field_simp
  rw [e1, e2]
  have h5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (n:ℝ)^(n-k) * m / n by positivity)
  refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_)) <;> field_simp

def B1 (m k : ℕ) : ℝ := match k with
  | 0 => 0
  | k+1 => ((m-1).choose k : ℝ)
def B2 (m k : ℕ) : ℝ := match k with
  | 0 => 0
  | 1 => 0
  | k+2 => ((m-2).choose k : ℝ)

theorem esy_taylor {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (s : Finset ι) : ∀ k : ℕ, ∃ r : ℝ → ℝ, Continuous r ∧
    ∀ e : ℝ, esy s k (fun i => 1 + e * c i) = (s.card.choose k : ℝ) + B1 s.card k * (∑ i ∈ s, c i) * e
      + B2 s.card k * (((∑ i ∈ s, c i)^2 - ∑ i ∈ s, c i^2)/2) * e^2 + e^3 * r e := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    refine ⟨fun _ => 0, continuous_const, fun e => ?_⟩
    cases k with
    | zero => simp [esy]
    | succ k =>
      have h0 : Finset.powersetCard (k+1) (∅ : Finset ι) = ∅ := Finset.powersetCard_eq_empty.2 (by simp)
      simp [esy, h0]
  | insert a s ha ih =>
    intro k
    cases k with
    | zero => exact ⟨fun _ => 0, continuous_const, fun e => by simp [esy, B1, B2]⟩
    | succ k =>
      obtain ⟨r1, hr1, h1⟩ := ih (k+1)
      obtain ⟨r0, hr0, h0⟩ := ih k
      rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.sum_insert ha]
      set S := ∑ i ∈ s, c i with hS
      set Q := ∑ i ∈ s, c i^2 with hQ
      refine ⟨fun e => r1 e + (1 + e * c a) * r0 e + c a * B2 s.card k * ((S^2 - Q)/2), by fun_prop, fun e => ?_⟩
      rw [esy_insert s a ha, h1, h0]
      have f1 : (B1 s.card (k+1) + B1 s.card k) * S = (s.card.choose k : ℝ) * S := by
        rcases hm : s.card with _ | m
        · rw [Finset.card_eq_zero.1 hm] at hS; simp [hS]
        · congr 1
          cases k with
          | zero => simp [B1]
          | succ k => simp only [B1, Nat.add_sub_cancel]; rw [Nat.choose_succ_succ]; push_cast; ring
      have f2 : (B2 s.card (k+1) + B2 s.card k) * ((S^2 - Q)/2) = B1 s.card k * ((S^2 - Q)/2) := by
        rcases hm : s.card with _ | _ | m
        · rw [Finset.card_eq_zero.1 hm] at hS hQ; simp [hS, hQ]
        · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hm
          rw [hb] at hS hQ; simp [hS, hQ]
        · congr 1
          rcases k with _ | _ | k
          · simp [B1, B2]
          · simp [B1, B2]
          · simp only [B1, B2, Nat.add_sub_cancel]
            rw [show m + 1 + 1 - 2 = m by omega, Nat.choose_succ_succ]; push_cast; ring
      have f3 : B1 (s.card+1) (k+1) = s.card.choose k := by simp [B1]
      have f4 : B2 (s.card+1) (k+1) = B1 s.card k := by
        cases k with
        | zero => simp [B1, B2]
        | succ k => simp only [B1, B2]; congr 2
      rw [f3, f4, Nat.choose_succ_succ]
      push_cast
      linear_combination e * f1 + e^2 * f2

theorem esy_compare {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) (b c : Fin n → ℝ) (M : ℝ) (hb : ∀ i, |c i| < b i) (hM : ∀ i, b i ≤ M) :
    esy Finset.univ k (fun i => b i + c i) * esy Finset.univ k (fun i => b i - c i) * esy Finset.univ k (fun _ : Fin n => M)^2 ≤
    esy Finset.univ k (fun i => M + c i) * esy Finset.univ k (fun i => M - c i) * esy Finset.univ k b ^2 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have key : ∀ T : Finset (Fin n),
      esy Finset.univ (k+1) (fun i => b i + c i) * esy Finset.univ (k+1) (fun i => b i - c i) * esy Finset.univ (k+1) (fun i => if i ∈ T then M else b i)^2 ≤
      esy Finset.univ (k+1) (fun i => (if i ∈ T then M else b i) + c i) * esy Finset.univ (k+1) (fun i => (if i ∈ T then M else b i) - c i) * esy Finset.univ (k+1) b ^2 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      set g : Fin n → ℝ := fun i => if i ∈ T then M else b i with hg
      have hgb : ∀ i, b i ≤ g i := fun i => by simp only [hg]; split_ifs; exacts [hM i, le_refl _]
      have hu : (fun i => if i ∈ insert a T then M else b i) = Function.update g a M := by
        funext i
        by_cases h : i = a
        · subst h; simp
        · simp [Function.update_of_ne h, hg, Finset.mem_insert, h]
      have hstep := esy_ratio_step Finset.univ k g c a (Finset.mem_univ a) M (by simpa using hk)
        (fun i _ => lt_of_lt_of_le (hb i) (hgb i)) (by simp only [hg, ha, if_false]; exact hM a)
      have hgpos : 0 < esy Finset.univ (k+1) g := esy_pos _ _ _ (fun i _ => lt_of_lt_of_le (lt_of_le_of_lt (abs_nonneg _) (hb i)) (hgb i)) (by simpa using hk)
      have e1 : ∀ i, (if i ∈ insert a T then M else b i) = Function.update g a M i := fun i => congrFun hu i
      simp only [e1]
      set U := esy Finset.univ (k+1) (fun i => Function.update g a M i + c i) * esy Finset.univ (k+1) (fun i => Function.update g a M i - c i)
      refine le_of_mul_le_mul_right ?_ (pow_pos hgpos 2)
      have h1 := mul_le_mul_of_nonneg_right ih (sq_nonneg (esy Finset.univ (k+1) (Function.update g a M)))
      have h2 := mul_le_mul_of_nonneg_right hstep (sq_nonneg (esy Finset.univ (k+1) b))
      have e2 : esy Finset.univ (k+1) (fun i => Function.update g a M i) = esy Finset.univ (k+1) (Function.update g a M) := rfl
      rw [e2]
      linarith
  have := key Finset.univ
  simpa using this

theorem B_rel (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    B1 n k * n = k * n.choose k ∧ B2 n k * (n * (n-1)) = k * (k-1) * n.choose k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq (m+1) (j+1)
  have h2 := Nat.add_one_mul_choose_eq m j
  have h1' : ((m:ℝ)+1+1) * ((m+1).choose (j+1)) = ((m+2).choose (j+2)) * (j+1+1) := by exact_mod_cast h1
  have h2' : ((m:ℝ)+1) * (m.choose j) = ((m+1).choose (j+1)) * (j+1) := by exact_mod_cast h2
  constructor
  · simp only [B1, show m+2-1 = m+1 by omega]; push_cast; linarith
  · simp only [B2, show m+2-2 = m by omega]; push_cast
    linear_combination (m+2:ℝ) * h2' + (j+1:ℝ) * h1'

theorem esy_final {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (b c : Fin n → ℝ) (M : ℝ) (hb : ∀ i, 0 < b i) (hM : ∀ i, b i ≤ M) (d : ℝ)
    (h : ∀ e : ℝ, 0 < e → e < 1 → (∀ i, |e * c i| < b i) →
      (1 - e^2 * d) * esy Finset.univ k b^2 ≤ esy Finset.univ k (fun i => b i + e * c i) * esy Finset.univ k (fun i => b i - e * c i)) :
    ((k:ℝ)*(k-1)/(n*(n-1))) / M^2 * ∑ i, c i^2 ≤ d := by
  have hM0 : 0 < M := lt_of_lt_of_le (hb ⟨0, by omega⟩) (hM _)
  obtain ⟨r, hr, ht⟩ := esy_taylor c (Finset.univ : Finset (Fin n)) k
  simp only [Finset.card_univ, Fintype.card_fin] at ht
  set S := ∑ i, c i
  set Q := ∑ i, c i^2
  obtain ⟨r1, r2⟩ := B_rel n k hk hkn
  set K0 : ℝ := (n.choose k : ℝ) with hK0
  have hK0p : 0 < K0 := by rw [hK0]; exact_mod_cast Nat.choose_pos hkn
  set K1 := B1 n k * S
  set K2 := B2 n k * ((S^2 - Q)/2)
  let R : ℝ → ℝ := fun e => K2^2 * e - K1 * e * (r e + r (-e)) - e^3 * r e * r (-e) + (K0 + K2*e^2) * (r e - r (-e))
  have hR : Continuous R := by fun_prop
  have hlim : Filter.Tendsto (fun e : ℝ => e * R e) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Filter.Tendsto (fun e : ℝ => e * R e) (nhds 0) (nhds (0 * R 0)) := (continuous_id.mul hR).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hmain : K1^2 - 2*K0*K2 - M^2*d*K0^2 ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    have ev1 : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i, |e * M * c i| < b i := by
      rw [Filter.eventually_all]
      intro i
      have : Filter.Tendsto (fun e : ℝ => |e * M * c i|) (nhds 0) (nhds (|0 * M * c i|)) :=
        (by fun_prop : Continuous (fun e : ℝ => |e * M * c i|)).tendsto 0
      simp only [zero_mul, abs_zero] at this
      exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const (hb i)
    have ev2 : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), e * M < 1 := by
      have : Filter.Tendsto (fun e : ℝ => e * M) (nhds 0) (nhds (0 * M)) := (by fun_prop : Continuous (fun e : ℝ => e * M)).tendsto 0
      rw [zero_mul] at this
      exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const one_pos
    filter_upwards [ev1, ev2, self_mem_nhdsWithin] with e h1 h2 h3
    have h3' : 0 < e := h3
    have h4 := h (e*M) (by positivity) h2 h1
    have h5 := esy_compare k (by omega) hkn b (fun i => e*M*c i) M h1 hM
    have hbp : 0 < esy Finset.univ k b := esy_pos _ _ _ (fun i _ => hb i) (by simpa using hkn)
    have e1 : esy Finset.univ k (fun i => M + e*M*c i) = M^k * (K0 + K1*e + K2*e^2 + e^3 * r e) := by
      rw [← ht e, ← esy_two_mul]; congr 1; funext i; ring
    have e2 : esy Finset.univ k (fun i => M - e*M*c i) = M^k * (K0 + K1*(-e) + K2*(-e)^2 + (-e)^3 * r (-e)) := by
      rw [← ht (-e), ← esy_two_mul]; congr 1; funext i; ring
    have e3 : esy Finset.univ k (fun _ : Fin n => M) = M^k * K0 := by
      have := ht 0
      simp only [zero_mul, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      rw [← this, ← esy_two_mul]; congr 1; funext i; ring
    rw [e1, e2, e3] at h5
    have h6 := (mul_le_mul_of_nonneg_right h4 (sq_nonneg (M^k*K0))).trans h5
    have hp : 0 < (M^k)^2 * esy Finset.univ k b^2 := by positivity
    have h7 : (1 - (e*M)^2*d) * K0^2 ≤ (K0 + K1*e + K2*e^2 + e^3 * r e) * (K0 + K1*(-e) + K2*(-e)^2 + (-e)^3 * r (-e)) := by
      refine le_of_mul_le_mul_right ?_ hp
      linarith
    refine le_of_mul_le_mul_right ?_ (pow_pos h3' 2)
    simp only [R]
    linarith
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have s1 : B1 n k = k/n * K0 := by field_simp; linarith
  have hn1 : (0:ℝ) < n - 1 := by linarith
  set al := (k:ℝ)*(k-1)/(n*(n-1)) with hal
  have s2 : B2 n k = al * K0 := by rw [hal]; field_simp; linarith
  have s3 : al ≤ (k/n)^2 := by
    rw [hal, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (k:ℝ) * n * (n - k) := by have : 0 ≤ (n:ℝ) - k := by linarith
                                         positivity
    nlinarith
  have h8 : al * Q * K0^2 ≤ M^2*d*K0^2 := by
    have : K1^2 - 2*K0*K2 = (((k:ℝ)/n)^2 - al) * S^2 * K0^2 + al * Q * K0^2 := by
      simp only [K1, K2, s1, s2]; ring
    have h9 : 0 ≤ (((k:ℝ)/n)^2 - al) * S^2 * K0^2 := by
      have : 0 ≤ ((k:ℝ)/n)^2 - al := by linarith
      positivity
    linarith
  have h10 := le_of_mul_le_mul_right h8 (pow_pos hK0p 2)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem weier {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hp : ∏ i ∈ s, (1 - x i) ≤ 1 := Finset.prod_le_one (fun i _ => by linarith [h1 i]) (fun i _ => by linarith [h0 i])
    nlinarith [h0 a, h1 a]

theorem d_low (N : ℕ) (hN : 1 ≤ N) (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hA : DoublyStochastic A) (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ N+1)
    (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) (t : ℝ) (ht : 0 < t) (a : Fin (N+1) → ℝ) (ha : ∀ i, 0 ≤ a i) (c0 : ℝ) (z : Fin (N+1) → ℝ)
    (hz : z = Fin.cons t x)
    (hrep : ∀ τ : ℝ, 0 < τ → esy Finset.univ k (fun i => ∑ j, A i j * (Fin.cons τ x : Fin (N+1) → ℝ) j) *
      (∑ j, (Fin.cons τ x : Fin (N+1) → ℝ) j)^(N+1-k) = c0 * ∏ i, (1 + a i * τ)) (M : ℝ) (hM : ∀ i, z i ≤ M) :
    ((k:ℝ)*(k-1)/(((N+1:ℕ):ℝ)*(((N+1:ℕ):ℝ)-1))) / M^2 * ∑ i, (∑ j, A i j * ((if j = 0 then t else 0) - z j/((N:ℝ)+1)))^2 ≤
      ∑ i, (a i * t / (1 + a i * t) - 1/((N:ℝ)+1))^2 := by
  have hzp : ∀ i, 0 < z i := fun i => by rw [hz]; refine Fin.cases ?_ (fun j => ?_) i <;> simp [ht, hx]
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  set w : Fin (N+1) → ℝ := fun j => (if j = 0 then t else 0) - z j/((N:ℝ)+1) with hw
  have hb : ∀ i, 0 < ∑ j, A i j * z j := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j, 0 < A i j := by
      by_contra hcon
      push_neg at hcon
      have := hA.2.1 i
      have h2 : ∑ j, A i j ≤ 0 := Finset.sum_nonpos fun j _ => hcon j
      linarith
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hA.1 i j) (hzp j).le) ⟨j, Finset.mem_univ _, mul_pos hj (hzp j)⟩
  refine esy_final k hk hkn (fun i => ∑ j, A i j * z j) (fun i => ∑ j, A i j * w j) M hb (fun i => ?_) _ ?_
  · calc ∑ j, A i j * z j ≤ ∑ j, A i j * M := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM j) (hA.1 i j)
      _ = M := by rw [← Finset.sum_mul, hA.2.1, one_mul]
  intro e he0 he1 hsm
  have hap : ∀ i, 0 < 1 + a i * t := fun i => by have := mul_nonneg (ha i) ht.le; linarith
  set u : Fin (N+1) → ℝ := fun i => a i * t / (1 + a i * t) - 1/((N:ℝ)+1) with hu
  set Sz := ∑ j, z j
  set Sw := ∑ j, w j
  have hQ : ∀ e : ℝ, |e| < 1 → esy Finset.univ k (fun i => ∑ j, A i j * z j + e * ∑ j, A i j * w j) * (Sz + e * Sw)^(N+1-k)
      = c0 * ((∏ i, (1 + a i * t)) * ∏ i, (1 + e * u i)) := by
    intro e he
    obtain ⟨he2, he3⟩ := abs_lt.1 he
    set r := 1 - e/((N:ℝ)+1) with hr
    have hrp : 0 < r := by rw [hr, sub_pos, div_lt_one (by positivity)]; linarith
    have hre : 0 < r + e := by
      have : r + e = (((N:ℝ)+1) + e * N)/(N+1) := by rw [hr]; field_simp; ring
      rw [this]; apply div_pos <;> nlinarith
    have hv : ∀ j, z j + e * w j = r * (Fin.cons (t*(r+e)/r) x : Fin (N+1) → ℝ) j := by
      intro j
      simp only [hw, hz]
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero, if_true]
        have : r * (t*(r+e)/r) = t * (r+e) := by field_simp
        rw [this, hr]; ring
      · simp only [Fin.cons_succ, Fin.succ_ne_zero, if_false]; rw [hr]; ring
    have h1 := hrep (t*(r+e)/r) (by positivity)
    have h2 : (fun i => ∑ j, A i j * z j + e * ∑ j, A i j * w j) = fun i => r * ∑ j, A i j * (Fin.cons (t*(r+e)/r) x : Fin (N+1) → ℝ) j := by
      funext i
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hv j
      linear_combination A i j * this
    have h3 : Sz + e * Sw = r * ∑ j, (Fin.cons (t*(r+e)/r) x : Fin (N+1) → ℝ) j := by
      simp only [Sz, Sw]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hv j
    rw [h2, h3, esy_two_mul, mul_pow]
    have h4 : (∏ i, (1 + a i * t)) * ∏ i, (1 + e * u i) = r^(N+1) * ∏ i, (1 + a i * (t*(r+e)/r)) := by
      have : r^(N+1) = ∏ _i : Fin (N+1), r := by simp
      rw [this, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := hap i
      have h5 : r * (1 + a i * (t*(r+e)/r)) = r + a i * t * (r+e) := by field_simp
      rw [h5]
      have h6 : (1 + a i * t) * (1 + e * u i) = (1 + a i * t) + e * (a i * t) - e * (1 + a i * t) / (N+1) := by
        simp only [hu]; field_simp
        try ring
      rw [h6, hr]; field_simp; ring
    have h5 : r^(N+1) = r^k * r^(N+1-k) := by rw [← pow_add]; congr 1; omega
    rw [h4, h5]
    linear_combination r^k * r^(N+1-k) * h1
  have q0 := hQ 0 (by simp)
  have q1 := hQ e (by rw [abs_of_pos he0]; exact he1)
  have q2 := hQ (-e) (by rw [abs_neg, abs_of_pos he0]; exact he1)
  simp only [zero_mul, add_zero, Finset.prod_const_one, mul_one] at q0
  have hneg : (fun i => ∑ j, A i j * z j + -e * ∑ j, A i j * w j) = fun i => ∑ j, A i j * z j - e * ∑ j, A i j * w j := by
    funext i; ring
  rw [hneg] at q2
  set F := esy Finset.univ k (fun i => ∑ j, A i j * z j)
  set F1 := esy Finset.univ k (fun i => ∑ j, A i j * z j + e * ∑ j, A i j * w j)
  set F2 := esy Finset.univ k (fun i => ∑ j, A i j * z j - e * ∑ j, A i j * w j)
  have hF1 : 0 < F1 := esy_pos _ _ _ (fun i _ => by have := (abs_lt.1 (hsm i)).1; linarith) (by simpa using hkn)
  have hF2 : 0 < F2 := esy_pos _ _ _ (fun i _ => by have := (abs_lt.1 (hsm i)).2; linarith) (by simpa using hkn)
  have hSz : 0 < Sz := Finset.sum_pos (fun i _ => hzp i) Finset.univ_nonempty
  have hSwz : |Sw| ≤ Sz := by
    have : Sw = t - Sz/((N:ℝ)+1) := by
      simp only [Sw, Sz, hw]; rw [Finset.sum_sub_distrib, Finset.sum_div]; simp
    have h1 : t ≤ Sz := by
      have h2 := Finset.single_le_sum (f := z) (fun i _ => (hzp i).le) (Finset.mem_univ 0)
      rw [hz, Fin.cons_zero, ← hz] at h2; exact h2
    have h3 : Sz/((N:ℝ)+1) ≤ Sz := div_le_self hSz.le (by linarith)
    have h4 : 0 ≤ Sz/((N:ℝ)+1) := by positivity
    rw [this, abs_le]; constructor <;> linarith
  have hprod : (∏ i, (1 + e * u i)) * ∏ i, (1 + -e * u i) = ∏ i, (1 - e^2 * u i^2) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring
  have hu1 : ∀ i, u i^2 ≤ 1 := by
    intro i
    have h1 : 0 ≤ a i * t / (1 + a i * t) := div_nonneg (mul_nonneg (ha i) ht.le) (hap i).le
    have h2 : a i * t / (1 + a i * t) ≤ 1 := by rw [div_le_one (hap i)]; linarith
    have h3 : 0 ≤ 1/((N:ℝ)+1) := by positivity
    have h4 : 1/((N:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    simp only [hu]; nlinarith
  have he2 : e^2 ≤ 1 := by nlinarith
  have hW := weier Finset.univ (fun i => e^2 * u i^2) (fun i => by positivity) (fun i => by nlinarith [hu1 i, sq_nonneg (u i), sq_nonneg e])
  rw [← Finset.mul_sum] at hW
  set D := ∑ i, u i^2
  have hSS : 0 ≤ (Sz + e*Sw) * (Sz + -e*Sw) ∧ (Sz + e*Sw) * (Sz + -e*Sw) ≤ Sz^2 := by
    have h1 : Sw^2 ≤ Sz^2 := sq_le_sq' (by linarith [(abs_le.1 hSwz).1]) (abs_le.1 hSwz).2
    constructor <;> nlinarith [sq_nonneg Sw, sq_nonneg e, mul_nonneg (sq_nonneg e) (sq_nonneg Sw)]
  have hfin : F1 * F2 * ((Sz + e*Sw) * (Sz + -e*Sw))^(N+1-k) = F^2 * (Sz^(N+1-k))^2 * ∏ i, (1 - e^2 * u i^2) := by
    rw [← hprod, mul_pow]
    calc _ = (F1 * (Sz + e*Sw)^(N+1-k)) * (F2 * (Sz + -e*Sw)^(N+1-k)) := by ring
      _ = (c0 * (∏ i, (1 + a i * t)))^2 * ((∏ i, (1 + e * u i)) * ∏ i, (1 + -e * u i)) := by rw [q1, q2]; ring
      _ = _ := by rw [← q0]; ring
  have h1 : F1 * F2 * ((Sz + e*Sw) * (Sz + -e*Sw))^(N+1-k) ≤ F1 * F2 * (Sz^(N+1-k))^2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← pow_mul, mul_comm _ 2, pow_mul]
    exact pow_le_pow_left₀ hSS.1 hSS.2 _
  rw [hfin] at h1
  have hSp : 0 < (Sz^(N+1-k))^2 := by positivity
  refine le_of_mul_le_mul_right ?_ hSp
  refine le_trans ?_ h1
  have := mul_le_mul_of_nonneg_left hW (show 0 ≤ F^2 * (Sz^(N+1-k))^2 by positivity)
  linarith

theorem onevar (n s : ℝ) (hn : 6 ≤ n) (hs : 0 < s) (hs1 : s ≤ 1) :
    11/(10*n) ≤ 2*(1-s)^2/((n-2)*s) + (2*(1+s^2)*n/(2*(1+s^2)*n + s^2*(n-2))) * (s*(s*(n-1)+1)/n)^2/2 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m, 0 ≤ m ∧ n = 6 + m := ⟨n-6, by linarith, by ring⟩
  have c0 : 0 ≤ 125*s^7 + 50*s^6 + 130*s^5 + 290*s^4 - 563*s^3 + 420*s^2 - 426*s + 180 := by
    have h : 0 ≤ (s-17/25)^2 * (29891492/78125 + 26032/125*s + 86672/125*s^2 + 1857/5*s^3 + 220*s^4 + 125*s^5) := by positivity
    nlinarith [h]
  have c1 : 0 ≤ 325*s^7 + 90*s^6 + 330*s^5 + 430*s^4 - 829*s^3 + 580*s^2 - 590*s + 240 := by
    have h : 0 ≤ (s-31/50)^2 * (3797802339/6250000 + 20533477/50000*s + 783009/625*s^2 + 81639/100*s^3 + 493*s^4 + 325*s^5) := by positivity
    nlinarith [h]
  have c2 : 0 ≤ 140*s^7 + 20*s^6 + 140*s^5 + 80*s^4 - 153*s^3 + 100*s^2 - 102*s + 40 := by
    have h : 0 ≤ (s-13/25)^2 * (241728974/1953125 + 1659343/15625*s + 1001764/3125*s^2 + 34296/125*s^3 + 828/5*s^4 + 140*s^5) := by positivity
    nlinarith [h]
  have c3 : 0 ≤ 10*s^5*(s^2+1) := by positivity
  have hD : 0 < 2*(1+s^2)*(6+m) + s^2*(6+m-2) := by nlinarith [sq_nonneg s, mul_nonneg hm (sq_nonneg s)]
  have hn2 : 0 < 6+m-2 := by linarith
  have hn0 : 0 < 6+m := by linarith
  have key : 2*(1-s)^2/((6+m-2)*s) + (2*(1+s^2)*(6+m)/(2*(1+s^2)*(6+m) + s^2*(6+m-2))) * (s*(s*(6+m-1)+1)/(6+m))^2/2 - 11/(10*(6+m))
     = (8*(125*s^7 + 50*s^6 + 130*s^5 + 290*s^4 - 563*s^3 + 420*s^2 - 426*s + 180) + 2*(325*s^7 + 90*s^6 + 330*s^5 + 430*s^4 - 829*s^3 + 580*s^2 - 590*s + 240)*m
      + (140*s^7 + 20*s^6 + 140*s^5 + 80*s^4 - 153*s^3 + 100*s^2 - 102*s + 40)*m^2 + (10*s^5*(s^2+1))*m^3) / (10*(6+m)*(6+m-2)*s*(2*(1+s^2)*(6+m) + s^2*(6+m-2))) := by
    field_simp
    ring
  have : 0 ≤ (8*(125*s^7 + 50*s^6 + 130*s^5 + 290*s^4 - 563*s^3 + 420*s^2 - 426*s + 180) + 2*(325*s^7 + 90*s^6 + 330*s^5 + 430*s^4 - 829*s^3 + 580*s^2 - 590*s + 240)*m
      + (140*s^7 + 20*s^6 + 140*s^5 + 80*s^4 - 153*s^3 + 100*s^2 - 102*s + 40)*m^2 + (10*s^5*(s^2+1))*m^3) / (10*(6+m)*(6+m-2)*s*(2*(1+s^2)*(6+m) + s^2*(6+m-2))) := by
    apply div_nonneg
    · have := mul_nonneg c1 hm
      have := mul_nonneg c2 (sq_nonneg m)
      have := mul_nonneg c3 (pow_nonneg hm 3)
      linarith
    · positivity
  linarith

theorem recip_cs {ι : Type*} (T : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 < x i) : (T.card:ℝ)^2 ≤ (∑ i ∈ T, x i) * ∑ i ∈ T, 1/x i := by
  have := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul T (r := fun _ => (1:ℝ)) (f := x) (g := fun i => 1/x i)
    (fun i _ => (hx i).le) (fun i _ => by have := hx i; positivity) (fun i _ => by have := hx i; field_simp)
  simpa using this

theorem G_low0 (N : ℕ) (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) (hx1 : ∀ i, x i ≤ 1) :
    ∑ i, (x i - 1)^2 ≤ (1 + ∑ i, x i) * (1 + ∑ i, 1/x i) - ((N:ℝ)+1)^2 := by
  have h1 := recip_cs Finset.univ x hx
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ∑ i, (x i - 1)^2 ≤ ∑ i, (x i + 1/x i - 2) := Finset.sum_le_sum fun i _ => by
    have := hx i
    have e : x i + 1/x i - 2 = (x i - 1)^2 / x i := by field_simp; ring
    rw [e, le_div_iff₀ this]; nlinarith [hx1 i, sq_nonneg (x i - 1)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  nlinarith

theorem G_low (N : ℕ) (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) (hx1 : ∀ i, x i ≤ 1) (j : Fin N) (hj : x j = 1) (s : ℝ) (hs : 0 < s) :
    (1+s^2)/s^2 * ∑ i, (x i - s)^2 + 2*N*(1-s)^2/s ≤ (s^2 + ∑ i, x i) * (1/s^2 + ∑ i, 1/x i) - ((N:ℝ)+1)^2 := by
  set T := (Finset.univ : Finset (Fin N)).erase j with hT
  have hc : (T.card:ℝ) = N - 1 := by
    have hN : 1 ≤ N := by have := j.2; omega
    rw [hT, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; push_cast [hN]; ring
  have h1 := recip_cs T x hx
  have h2 : ∑ i ∈ T, (2*(1-s)^2/s + (1+s^2)/s^2*(x i - s)^2) ≤ ∑ i ∈ T, ((1+1/s^2)*x i + (1+s^2)*(1/x i) - 4) := Finset.sum_le_sum fun i _ => by
    have := hx i
    have e : (1+1/s^2)*x i + (1+s^2)*(1/x i) - 4 = 2*(1-s)^2/s + ((1+s^2)/s^2*(x i - s)^2)/x i := by field_simp; ring
    rw [e]
    have h3 : (1+s^2)/s^2*(x i - s)^2 ≤ ((1+s^2)/s^2*(x i - s)^2)/x i := by
      rw [le_div_iff₀ this]
      have : 0 ≤ (1+s^2)/s^2*(x i - s)^2 := by positivity
      nlinarith [hx1 i]
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  simp only [Finset.sum_const, nsmul_eq_mul] at h2
  rw [hc] at h1 h2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ x (Finset.mem_univ j), ← Finset.add_sum_erase _ (fun i => 1/x i) (Finset.mem_univ j), hj, ← hT]
  set V := ∑ i ∈ T, (x i - s)^2
  set Sx := ∑ i ∈ T, x i
  set Tx := ∑ i ∈ T, 1/x i
  have e1 : (s^2 + (1 + Sx)) * (1/s^2 + (1/1 + Tx)) = (1-s^2)^2/s^2 + 4 + ((1+1/s^2)*Sx + (1+s^2)*Tx) + Sx*Tx := by field_simp; ring
  have e2 : (1-s^2)^2/s^2 = (1+s^2)/s^2*(1-s)^2 + 2*(1-s)^2/s := by field_simp; ring
  rw [e1, e2, mul_add]
  have e3 : 2*(N:ℝ)*(1-s)^2/s = ((N:ℝ)-1)*(2*(1-s)^2/s) + 2*(1-s)^2/s := by ring
  rw [e3]
  linarith

theorem scal (N : ℕ) (hN : 5 ≤ N) (X : Matrix (Fin (N+1)) (Fin (N+1)) ℝ)
    (hX : ∀ v : Fin (N+1) → ℝ, ∑ i, (∑ j, X i j * v j)^2 ≤ ∑ j, v j ^2) (hr : ∀ i, ∑ j, X i j = 0)
    (z : Fin (N+1) → ℝ) (hz : ∀ i, 0 < z i) (hz1 : ∀ i, z i ≤ 1) (h : Fin (N+1)) (hh : z h = 1) (al : ℝ) (ha0 : 0 ≤ al)
    (ha1 : al ≤ ((N:ℝ)-1)/(N+1)) (hrho : ∑ i, X i 0^2 ≤ (N:ℝ)/(N+1)) :
    11/(10*((N:ℝ)+1)) * al * ∑ i, X i 0^2 ≤ ((∑ j, z j) * ∑ j, 1/z j)/((N:ℝ)+1)^2 - 1 +
      al/2 * ∑ i, (∑ j, X i j * ((if j = 0 then z 0 else 0) - z j/((N:ℝ)+1)))^2 := by
  have hNr : (5:ℝ) ≤ N := by exact_mod_cast hN
  set n : ℝ := (N:ℝ)+1 with hn
  have hn0 : 0 < n := by linarith
  set s := Real.sqrt (z 0) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (hz 0)
  have hss : z 0 = s^2 := (Real.sq_sqrt (hz 0).le).symm
  have hs1 : s ≤ 1 := by have := hz1 0; rw [hss] at this; nlinarith
  set v : Fin (N+1) → ℝ := fun j => if j = 0 then 0 else z j - s with hv
  set tp := s*(s*N+1)/n with htp
  set rho := ∑ i, X i 0^2 with hrhod
  have hrho0 : 0 ≤ rho := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hW : ∑ j, v j^2 = ∑ j : Fin N, (z j.succ - s)^2 := by
    rw [Fin.sum_univ_succ]; simp [hv, Fin.succ_ne_zero]
  set W := ∑ j : Fin N, (z j.succ - s)^2 with hWd
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e1 : ∀ i, ∑ j, X i j * ((if j = 0 then z 0 else 0) - z j/n) = tp * X i 0 - (∑ j, X i j * v j)/n := by
    intro i
    have h1 : ∑ j, X i j * ((if j = 0 then z 0 else 0) - z j/n) = ∑ j, (X i j * (if j = 0 then tp else 0) - (X i j * v j)/n - (s/n) * X i j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = 0
      · subst hj
        simp only [hv, if_true]
        rw [hss, htp, hn]; field_simp; ring
      · simp only [hv, hj, if_false]; ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr, ← Finset.sum_div]
    simp [mul_comm]
  have hK : ∀ K : ℝ, 0 < K → K/(1+K)*tp^2*rho - K*W/n^2 ≤ ∑ i, (∑ j, X i j * ((if j = 0 then z 0 else 0) - z j/n))^2 := by
    intro K hK
    have h1 : ∀ i, K/(1+K)*tp^2*X i 0^2 - K/n^2*(∑ j, X i j * v j)^2 ≤ (∑ j, X i j * ((if j = 0 then z 0 else 0) - z j/n))^2 := by
      intro i
      rw [e1]
      set y := (∑ j, X i j * v j) with hy
      have : (tp * X i 0 - y/n)^2 - (K/(1+K)*tp^2*X i 0^2 - K/n^2*y^2) = (tp*X i 0 - (1+K)*(y/n))^2/(1+K) := by
        field_simp; ring
      have h2 : 0 ≤ (tp*X i 0 - (1+K)*(y/n))^2/(1+K) := by positivity
      linarith
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    refine le_trans ?_ h2
    have h3 := mul_le_mul_of_nonneg_left (hX v) (show 0 ≤ K/n^2 by positivity)
    rw [hW] at h3
    have : K*W/n^2 = K/n^2*W := by ring
    linarith
  set QQ := ∑ i, (∑ j, X i j * ((if j = 0 then z 0 else 0) - z j/n))^2
  have hN1 : (0:ℝ) < N - 1 := by linarith
  have hsum1 : ∑ j, z j = s^2 + ∑ j : Fin N, z j.succ := by rw [Fin.sum_univ_succ, hss]
  have hsum2 : ∑ j, 1/z j = 1/s^2 + ∑ j : Fin N, 1/z j.succ := by rw [Fin.sum_univ_succ, hss]
  rcases Fin.eq_zero_or_eq_succ h with rfl | ⟨j, rfl⟩
  · have hs' : s = 1 := by rw [hs, hh, Real.sqrt_one]
    have h1 := G_low0 N (fun j => z j.succ) (fun _ => hz _) (fun _ => hz1 _)
    have h2 := hK (2*n/(N-1)) (by positivity)
    have htp1 : tp = 1 := by rw [htp, hs', hn]; field_simp
    rw [htp1] at h2
    rw [hsum1, hsum2, hs']
    simp only [one_pow, div_one] at h2 ⊢
    rw [← hs', ← hWd] at h1
    rw [hs'] at h1
    set GG := (1 + ∑ j : Fin N, z j.succ) * (1 + ∑ j : Fin N, 1/z j.succ)
    have h3 : W/n^2 ≤ GG/n^2 - 1 := by
      have : GG/n^2 - 1 = (GG - n^2)/n^2 := by field_simp
      rw [this]; exact div_le_div_of_nonneg_right h1 (by positivity)
    have h4 : al/2 * (2*n/(N-1)*W/n^2) ≤ W/n^2 := by
      have : al/2 * (2*n/(N-1)*W/n^2) = (al*n/(N-1)) * (W/n^2) := by field_simp
      rw [this]
      have h5 : al*n/(N-1) ≤ 1 := by
        rw [div_le_one hN1]; rwa [le_div_iff₀ hn0] at ha1
      have : 0 ≤ W/n^2 := by positivity
      nlinarith
    have h6 : 2/3 ≤ 2*n/(N-1)/(1+2*n/(N-1)) := by
      rw [show 2*n/((N:ℝ)-1)/(1+2*n/(N-1)) = 2*n/((N-1)+2*n) by field_simp, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have h7 : 11/(10*n) ≤ 1/3 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h8 : 0 ≤ al * rho := mul_nonneg ha0 hrho0
    have h9 := mul_le_mul_of_nonneg_right h7 h8
    have h10 := mul_le_mul_of_nonneg_right h6 h8
    have h11 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ al/2 by linarith)
    linarith
  · have h1 := G_low N (fun j => z j.succ) (fun _ => hz _) (fun _ => hz1 _) j hh s hs0
    have h2 := hK (2*(1+s^2)*n/(s^2*(N-1))) (by positivity)
    rw [hsum1, hsum2]
    set GG := (s^2 + ∑ j : Fin N, z j.succ) * (1/s^2 + ∑ j : Fin N, 1/z j.succ)
    have h3 : ((1+s^2)/s^2*W + 2*N*(1-s)^2/s)/n^2 ≤ GG/n^2 - 1 := by
      have : GG/n^2 - 1 = (GG - n^2)/n^2 := by field_simp
      rw [this]; exact div_le_div_of_nonneg_right h1 (by positivity)
    have h4 : al/2 * (2*(1+s^2)*n/(s^2*(N-1))*W/n^2) ≤ (1+s^2)/s^2*W/n^2 := by
      have : al/2 * (2*(1+s^2)*n/(s^2*(N-1))*W/n^2) = (al*n/(N-1)) * ((1+s^2)/s^2*W/n^2) := by field_simp
      rw [this]
      have h5 : al*n/(N-1) ≤ 1 := by
        rw [div_le_one hN1]; rwa [le_div_iff₀ hn0] at ha1
      have : 0 ≤ (1+s^2)/s^2*W/n^2 := by positivity
      nlinarith
    have h6 := onevar n s (by linarith) hs0 hs1
    have e2 : n - 2 = N - 1 := by rw [hn]; ring
    have e3 : n - 1 = N := by rw [hn]; ring
    rw [e2, e3] at h6
    have e4 : 2*(1+s^2)*n/(s^2*(N-1))/(1+2*(1+s^2)*n/(s^2*(N-1))) = 2*(1+s^2)*n/(2*(1+s^2)*n + s^2*(N-1)) := by
      field_simp
      try ring
    rw [e4] at h2
    have h8 : 0 ≤ al * rho := mul_nonneg ha0 hrho0
    have h9 : al * rho * (2*(1-s)^2/((N-1)*s)) ≤ 2*N*(1-s)^2/s/n^2 := by
      have : al * rho ≤ ((N:ℝ)-1)/n * (N/n) := mul_le_mul ha1 hrho hrho0 (by positivity)
      have h10 := mul_le_mul_of_nonneg_right this (show 0 ≤ 2*(1-s)^2/((N-1)*s) by positivity)
      refine h10.trans (le_of_eq ?_)
      field_simp
    have h11 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ al/2 by linarith)
    have h12 := mul_le_mul_of_nonneg_left h6 h8
    rw [add_div] at h3
    rw [← htp] at h12
    linarith

noncomputable def ij {n m : ℕ} (g : Fin m → Fin n) : ℝ := if Function.Injective g then 1 else 0

theorem sum_emb_ij {n m : ℕ} (F : (Fin m → Fin n) → ℝ) : ∑ g : Fin m ↪ Fin n, F g = ∑ g : Fin m → Fin n, ij g * F g := by
  classical
  have : ∀ g : Fin m → Fin n, ij g * F g = if Function.Injective g then F g else 0 := fun g => by unfold ij; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun g _ => this g), ← Finset.sum_filter]
  exact Finset.sum_bij (fun g _ => (g : Fin m → Fin n)) (fun g _ => by simp [g.injective]) (fun a _ b _ h => DFunLike.coe_injective h)
    (fun p hp => ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)

theorem sum_cons {n m : ℕ} (F : (Fin (m+1) → Fin n) → ℝ) : ∑ g, F g = ∑ x, ∑ g' : Fin m → Fin n, F (Fin.cons x g') := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Fin n)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem ij_out {n m : ℕ} (g : Fin m → Fin n) (F : Fin n → ℝ) :
    ∑ x, ij (Fin.cons x g : Fin (m+1) → Fin n) * F x = ij g * (∑ x, F x - ∑ i, F (g i)) := by
  classical
  by_cases hg : Function.Injective g
  · have h1 : ∑ i, F (g i) = ∑ x, if x ∈ Set.range g then F x else 0 := by
      rw [← Finset.sum_filter]
      symm
      rw [show Finset.univ.filter (fun x => x ∈ Set.range g) = Finset.univ.image g by ext x; simp, Finset.sum_image (fun a _ b _ h => hg h)]
    rw [h1, ← Finset.sum_sub_distrib]
    simp only [ij, hg, if_true, one_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fin.cons_injective_iff, hg, and_true]
    by_cases hx : x ∈ Set.range g <;> simp only [hx, not_true, not_false_iff, if_true, if_false] <;> ring
  · simp [ij, hg, Fin.cons_injective_iff]

theorem QZ {n : ℕ} (v : Fin n → ℝ) (hv : ∑ x, v x = 0) : ∀ m : ℕ,
    (∑ g : Fin m → Fin n, ij g = n.descFactorial m) ∧
    ((∑ g : Fin m → Fin n, ij g * ∑ l, v (g l)^2) * n = m * n.descFactorial m * ∑ x, v x^2) ∧
    ((∑ g : Fin m → Fin n, ij g * (∑ l, v (g l))^2) * (n*(n-1)) = m * (n-m) * n.descFactorial m * ∑ x, v x^2) := by
  intro m
  have hd : ∀ m : ℕ, ((n.descFactorial (m+1) : ℕ) : ℝ) = (n - m) * n.descFactorial m := by
    intro m
    rw [Nat.descFactorial_succ]
    rcases le_or_gt m n with h | h
    · push_cast [h]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp
  induction m with
  | zero => simp [ij, Function.injective_of_subsingleton]
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    set V := ∑ x, v x^2
    have i1 : ∑ g : Fin (m+1) → Fin n, ij g = (n - m) * ∑ g : Fin m → Fin n, ij g := by
      rw [sum_cons, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have := ij_out g (fun _ => 1)
      simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      rw [this]; ring
    have i2 : ∑ g : Fin (m+1) → Fin n, ij g * ∑ l, v (g l)^2 = (n - m - 1) * (∑ g : Fin m → Fin n, ij g * ∑ l, v (g l)^2) + V * ∑ g : Fin m → Fin n, ij g := by
      rw [sum_cons, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      have := ij_out g (fun x => v x^2 + ∑ l, v (g l)^2)
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [this]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have i3 : ∑ g : Fin (m+1) → Fin n, ij g * (∑ l, v (g l))^2 = (n - m - 2) * (∑ g : Fin m → Fin n, ij g * (∑ l, v (g l))^2) + V * (∑ g : Fin m → Fin n, ij g) - ∑ g : Fin m → Fin n, ij g * ∑ l, v (g l)^2 := by
      rw [sum_cons, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      have := ij_out g (fun x => (v x + ∑ l, v (g l))^2)
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [this]
      have e : ∀ x, (v x + ∑ l, v (g l))^2 = v x^2 + 2*(∑ l, v (g l)) * v x + (∑ l, v (g l))^2 := fun x => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hv]
      ring
    refine ⟨by rw [i1, h1, hd], ?_, ?_⟩
    · rw [i2, hd, h1]; push_cast; linear_combination (n - m - 1 : ℝ) * h2
    · rw [i3, hd, h1]; push_cast; linear_combination (n - m - 2 : ℝ) * h3 - (n - 1 : ℝ) * h2

theorem sum6 {α β : Type*} [Fintype α] [Fintype β] (T : α → α → β → α → α → β → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, T a b c d e f = ∑ d, ∑ b, ∑ c, ∑ f, ∑ a, ∑ e, T a b c d e f := by
  have s1 : ∀ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, T a b c d e f = ∑ d, ∑ b, ∑ c, ∑ e, ∑ f, T a b c d e f := by
    intro a
    rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl (fun a _ => s1 a), Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  exact Finset.sum_comm

theorem ij_swap {n m : ℕ} (a b : Fin n) (g : Fin m → Fin n) :
    ij (Fin.cons a (Fin.cons b g : Fin (m+1) → Fin n) : Fin (m+2) → Fin n) = ij (Fin.cons b (Fin.cons a g : Fin (m+1) → Fin n) : Fin (m+2) → Fin n) := by
  unfold ij
  congr 1
  simp only [Fin.cons_injective_iff, Fin.range_cons, Set.mem_insert_iff, eq_iff_iff, not_or]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨Ne.symm h1, h3⟩, h2, h4⟩

theorem ij_sq {n m : ℕ} (g : Fin m → Fin n) (y : ℝ) : (ij g * y)^2 = ij g * y^2 := by
  unfold ij; split_ifs <;> ring

theorem tens {n : ℕ} (hn : 2 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ v : Fin n → ℝ, ∑ i, (∑ j, X i j * v j)^2 ≤ ∑ j, v j ^2) (hr : ∀ i, ∑ j, X i j = 0) (hc : ∀ j, ∑ i, X i j = 0) (m : ℕ) :
    |((m+2).factorial : ℝ) * subpermanents X (m+2)| ≤ (m+1) * (n-(m+1)) * n.descFactorial (m+1) / (n*(n-1)) * ∑ i, ∑ j, X i j^2 := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0:ℝ) < n * (n-1) := by apply mul_pos <;> linarith
  let Φ : Fin n → Fin n → (Fin m → Fin n) → ℝ := fun d b c => ∑ a, ij (Fin.cons a (Fin.cons b c : Fin (m+1) → Fin n) : Fin (m+2) → Fin n) * X a d
  let Ψ : Fin n → Fin n → (Fin m → Fin n) → ℝ := fun d b f => ∑ e, ij (Fin.cons d (Fin.cons e f : Fin (m+1) → Fin n) : Fin (m+2) → Fin n) * X b e
  have hS : ((m+2).factorial : ℝ) * subpermanents X (m+2) = ∑ d, ∑ b, ∑ c, ∑ f, Φ d b c * Ψ d b f * ∏ i, X (c i) (f i) := by
    rw [subperm_sym, Finset.sum_comm]
    rw [sum_emb_ij (fun g => ∑ f : Fin (m+2) ↪ Fin n, ∏ i, X (g i) (f i))]
    have h1 : ∀ g : Fin (m+2) → Fin n, ij g * ∑ f : Fin (m+2) ↪ Fin n, ∏ i, X (g i) (f i) = ∑ f : Fin (m+2) → Fin n, ij g * ij f * ∏ i, X (g i) (f i) := by
      intro g
      rw [sum_emb_ij (fun f => ∏ i, X (g i) (f i)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [Finset.sum_congr rfl (fun g _ => h1 g), sum_cons]
    simp only [sum_cons (m := m)]
    have h2 := sum6 (fun (a b : Fin n) (c : Fin m → Fin n) (d e : Fin n) (f : Fin m → Fin n) =>
      ij (Fin.cons a (Fin.cons b c : Fin (m+1) → Fin n) : Fin (m+2) → Fin n) * ij (Fin.cons d (Fin.cons e f : Fin (m+1) → Fin n) : Fin (m+2) → Fin n) *
        ∏ i, X ((Fin.cons a (Fin.cons b c : Fin (m+1) → Fin n) : Fin (m+2) → Fin n) i) ((Fin.cons d (Fin.cons e f : Fin (m+1) → Fin n) : Fin (m+2) → Fin n) i))
    have h3 : ∀ (F : (Fin (m+2) → Fin n) → ℝ), ∑ g, F g = ∑ d, ∑ e, ∑ f : Fin m → Fin n, F (Fin.cons d (Fin.cons e f : Fin (m+1) → Fin n)) := by
      intro F
      rw [sum_cons]
      exact Finset.sum_congr rfl fun d _ => sum_cons _
    simp only [h3]
    rw [h2]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f _ => ?_
    simp only [Φ, Ψ]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  have hb : ∀ d b, |∑ c, ∑ f, Φ d b c * Ψ d b f * ∏ i, X (c i) (f i)| ≤ (∑ c, Φ d b c^2 + ∑ f, Ψ d b f^2)/2 := by
    intro d b
    have h1 := contr_tensor X hX m (Φ d b) (Ψ d b)
    refine abs_le_of_sq_le_sq (h1.trans ?_) ?_
    · nlinarith [sq_nonneg (∑ c, Φ d b c^2 - ∑ f, Ψ d b f^2)]
    · have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => sq_nonneg (Φ d b c)
      have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => sq_nonneg (Ψ d b c)
      linarith
  set r2 := ∑ i, ∑ j, X i j^2 with hr2
  set Cn : ℝ := (m+1) * (n-(m+1)) * n.descFactorial (m+1) / (n*(n-1)) with hCn
  have hZ : ∀ v : Fin n → ℝ, ∑ x, v x = 0 → ∑ g : Fin (m+1) → Fin n, ij g * (∑ l, v (g l))^2 = Cn * ∑ x, v x^2 := by
    intro v hv
    have := (QZ v hv (m+1)).2.2
    rw [hCn, div_mul_eq_mul_div, eq_div_iff hn1.ne']
    push_cast at this; exact this
  have hP : ∑ d, ∑ b, ∑ c, Φ d b c^2 = Cn * r2 := by
    rw [hr2, Finset.sum_comm (f := fun i j => X i j^2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hZ (fun x => X x d) (hc d), sum_cons]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    have := ij_out (Fin.cons b c : Fin (m+1) → Fin n) (fun x => X x d)
    simp only [Φ]
    rw [this, ij_sq, hc d]; ring
  have hQ : ∑ d, ∑ b, ∑ f, Ψ d b f^2 = Cn * r2 := by
    rw [hr2, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hZ (fun x => X b x) (hr b), sum_cons]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => ?_
    have := ij_out (Fin.cons d f : Fin (m+1) → Fin n) (fun x => X b x)
    simp only [Ψ]
    rw [Finset.sum_congr rfl (fun e _ => by rw [ij_swap d e f]), this, ij_sq, hr b]; ring
  rw [hS]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun d _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hb d b)).trans (le_of_eq ?_)
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [hP, hQ]; ring

theorem contrX {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (v : Fin n → ℝ) :
    ∑ i, (∑ j, (A i j - 1/(n:ℝ)) * v j)^2 ≤ ∑ j, v j^2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set m := (∑ j, v j)/n with hm
  have e : ∀ i, ∑ j, (A i j - 1/(n:ℝ)) * v j = ∑ j, A i j * v j - m := by
    intro i
    rw [hm, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∀ i, (∑ j, A i j * v j)^2 ≤ ∑ j, A i j * v j^2 := by
    intro i
    have h := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_nonneg (hA.1 i j) (sq_nonneg (v j - ∑ l, A i l * v l))
    set c := ∑ l, A i l * v l
    have e2 : ∑ j, A i j * (v j - c)^2 = ∑ j, A i j * v j^2 - 2*c*(∑ j, A i j * v j) + c^2 * ∑ j, A i j := by
      have e3 : ∀ j, A i j * (v j - c)^2 = A i j * v j^2 - 2*c*(A i j * v j) + c^2 * A i j := fun j => by ring
      simp only [e3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [e2, hA.2.1 i] at h
    change 0 ≤ ∑ j, A i j * v j^2 - 2*c*c + c^2 * 1 at h
    linarith
  have h2 : ∑ i, ∑ j, A i j * v j = ∑ j, v j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hA.2.2, one_mul]
  have h3 : ∑ i, ∑ j, A i j * v j^2 = ∑ j, v j^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hA.2.2, one_mul]
  simp only [e]
  have e3 : ∑ i, (∑ j, A i j * v j - m)^2 = ∑ i, (∑ j, A i j * v j)^2 - n * m^2 := by
    have : ∀ i, (∑ j, A i j * v j - m)^2 = (∑ j, A i j * v j)^2 - 2*m*(∑ j, A i j * v j) + m^2 := fun i => by ring
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ j, v j = n * m := by rw [hm]; field_simp
    rw [this]; ring
  rw [e3, ← h3]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  have : 0 ≤ (n:ℝ) * m^2 := by positivity
  linarith

theorem PP_stab {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (k : ℕ) (hk : k < n) : StabC (PP A k) := by
  have hnv : ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).re) → MvPolynomial.aeval z (PP A k) ≠ 0 := by
    intro z hz
    rw [PP_aeval]
    refine mul_ne_zero (esyC_ratio _ (fun i => ?_) k _ (by simpa using hk)).1 (pow_ne_zero _ fun h => ?_)
    · rw [Complex.re_sum]
      simp only [Complex.re_ofReal_mul]
      obtain ⟨j, hj⟩ : ∃ j, 0 < A i j := by
        by_contra hcon
        push_neg at hcon
        have h1 := hA.2.1 i
        have h2 : ∑ j, A i j ≤ 0 := Finset.sum_nonpos fun j _ => hcon j
        linarith
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hA.1 i j) (hz j).le) ⟨j, Finset.mem_univ _, mul_pos hj (hz j)⟩
    · have h1 := congrArg Complex.re h
      rw [Complex.re_sum, Complex.zero_re] at h1
      have h2 : 0 < ∑ j, (z j).re := Finset.sum_pos (fun j _ => hz j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      linarith
  refine stab_of_nonvanish _ (PP_hom A k hk.le) (fun x hx => ?_) hnv
  refine lt_of_le_of_ne (mv_nonneg _ (PP_nn A hA.1 k) x (fun i => (hx i).le)) fun h => ?_
  refine hnv (fun i => (x i : ℂ)) (fun i => by simpa using hx i) ?_
  rw [aeval_real, ← h]; simp

theorem pad_ms (m : ℕ) (A : Multiset ℝ) (hA : ∀ a ∈ A, 0 ≤ a) (hc : A.card ≤ m) :
    ∃ a : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ A.sum = ∑ i, a i ∧ ∀ t : ℝ, (A.map (fun a => 1 + a * t)).prod = ∏ i, (1 + a i * t) := by
  obtain ⟨l, hl⟩ : ∃ l : List ℝ, (l : Multiset ℝ) = A + Multiset.replicate (m - A.card) 0 := Quotient.exists_rep _
  have hlen : l.length = m := by
    have := congrArg Multiset.card hl
    simp at this; omega
  subst hlen
  refine ⟨l.get, fun i => ?_, ?_, fun t => ?_⟩
  · have : l.get i ∈ (l : Multiset ℝ) := by simp
    rw [hl, Multiset.mem_add] at this
    rcases this with h | h
    · exact hA _ h
    · rw [Multiset.eq_of_mem_replicate h]
  · have := congrArg Multiset.sum hl
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_zero, add_zero, Multiset.sum_coe] at this
    rw [← this, ← Fin.sum_univ_getElem]; rfl
  · have := congrArg (fun B => (Multiset.map (fun a => 1 + a * t) B).prod) hl
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate, zero_mul, add_zero, one_pow, mul_one, Multiset.map_coe, Multiset.prod_coe] at this
    rw [← this, ← List.ofFn_getElem_eq_map, List.prod_ofFn]
    rfl

theorem exists_t (m : ℕ) (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (c K : ℝ) (hc : 0 < c) (hK : 0 < K)
    (h : ∀ t : ℝ, 0 < t → K * t^2 ≤ c * ∏ i, (1 + a i * t)) :
    ∃ t : ℝ, 0 < t ∧ ∑ i, a i * t / (1 + a i * t) = 1 := by
  have hnn : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ a i * t / (1 + a i * t) := fun t ht i =>
    div_nonneg (mul_nonneg (ha i) ht) (by have := mul_nonneg (ha i) ht; linarith)
  have key : ∃ t1 : ℝ, 0 < t1 ∧ 1 ≤ ∑ i, a i * t1 / (1 + a i * t1) := by
    by_cases h2 : ∃ i j, i ≠ j ∧ 0 < a i ∧ 0 < a j
    · obtain ⟨i, j, hij, hi, hj⟩ := h2
      refine ⟨max (1 / a i) (1 / a j), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
      set T := max (1 / a i) (1 / a j) with hT
      have hT0 : 0 < T := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      have half : ∀ l, 0 < a l → 1 / a l ≤ T → 1/2 ≤ a l * T / (1 + a l * T) := by
        intro l hl hlT
        have h1 : 1 ≤ a l * T := by
          rw [div_le_iff₀ hl] at hlT; linarith
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have h3 := Finset.add_le_sum (s := Finset.univ) (f := fun i => a i * T / (1 + a i * T)) (fun i _ => hnn T hT0.le i) (Finset.mem_univ i) (Finset.mem_univ j) hij
      have := half i hi (le_max_left _ _)
      have := half j hj (le_max_right _ _)
      linarith
    · exfalso
      push Not at h2
      have h3 : ∃ s : ℝ, 0 ≤ s ∧ ∀ t : ℝ, ∏ i, (1 + a i * t) = 1 + s * t := by
        by_cases h4 : ∃ i, 0 < a i
        · obtain ⟨i, hi⟩ := h4
          refine ⟨a i, hi.le, fun t => ?_⟩
          refine Finset.prod_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)
          have : a j = 0 := le_antisymm (h2 i j hj.symm hi) (ha j)
          rw [this]; ring
        · push Not at h4
          refine ⟨0, le_rfl, fun t => ?_⟩
          rw [Finset.prod_eq_one]; ring
          intro i _
          rw [le_antisymm (h4 i) (ha i)]; ring
      obtain ⟨s, hs, h3⟩ := h3
      set T := (c + c * s) / K + 1 with hT
      have hq : 0 ≤ (c + c * s) / K := by positivity
      have hT1 : 1 ≤ T := by linarith
      have h5 := h T (by linarith)
      rw [h3] at h5
      have h6 : K * T = c + c * s + K := by rw [hT]; field_simp
      have h7 : K * T^2 = (c + c * s + K) * T := by rw [← h6]; ring
      rw [h7] at h5
      nlinarith [mul_pos hK (by linarith : 0 < T), mul_nonneg hc.le (by linarith : 0 ≤ T - 1)]
  obtain ⟨t1, ht1, h1⟩ := key
  have hcont : ContinuousOn (fun t : ℝ => ∑ i, a i * t / (1 + a i * t)) (Set.Icc 0 t1) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    have := mul_nonneg (ha i) ht.1
    linarith
  have := intermediate_value_Icc ht1.le hcont
  obtain ⟨t, ht, hte⟩ := this (show (1:ℝ) ∈ Set.Icc _ _ from ⟨by simp, h1⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, hte⟩
  rintro rfl
  simp at hte

theorem PP_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (z : Fin n → ℝ) :
    MvPolynomial.eval z (PP A k) = esy Finset.univ k (fun i => ∑ j, A i j * z j) * (∑ j, z j)^(n-k) := by
  simp [PP, LL, esy, map_sum, map_prod]

theorem slice_t (N : ℕ) (hN : 1 ≤ N) (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hA : DoublyStochastic A)
    (k : ℕ) (hkn : k < N+1) (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ (a : Fin (N+1) → ℝ) (c t : ℝ), 0 < c ∧ 0 < t ∧ (∀ i, 0 ≤ a i) ∧ ∑ i, a i * t / (1 + a i * t) = 1 ∧
      (∀ τ : ℝ, MvPolynomial.eval (Fin.cons τ x : Fin (N+1) → ℝ) (PP A k) = c * ∏ i, (1 + a i * τ)) ∧
      MvPolynomial.eval x (dz (PP A k) 1) = c * ∑ i, a i := by
  have hc := PP_nn A hA.1 k
  have hh := PP_hom A k hkn.le
  have hs := PP_stab A hA k hkn
  have hPx : 0 < ∏ i, x i := Finset.prod_pos fun i _ => hx i
  have hn0 : (0:ℝ) < ((N+1:ℕ):ℝ) := by positivity
  have hch : (0:ℝ) < ((N+1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  set B : ℝ := ((N+1).choose k : ℝ) * ((N+1:ℕ):ℝ)^(N+1-k) with hB
  have hB0 : 0 < B := by positivity
  have hzpos : ∀ t : ℝ, 0 < t → ∀ i, 0 < (Fin.cons t x : Fin (N+1) → ℝ) i := fun t ht i => by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [ht, hx]
  have low : ∀ t : ℝ, 0 < t → B * (((t + ∑ j, x j) * (1/t + ∑ j, 1 / x j)) / ((N+1:ℕ):ℝ)^2) * (t * ∏ i, x i) ≤
      MvPolynomial.eval (Fin.cons t x : Fin (N+1) → ℝ) (PP A k) := fun t ht => by
    have := PP_low A hA k hkn _ (hzpos t ht)
    rw [PP_eval]
    refine le_trans (le_of_eq ?_) this
    simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hB]
  have hi0 : 0 < N := hN
  have s1 : x ⟨0, hi0⟩ ≤ ∑ j, x j := Finset.single_le_sum (fun i _ => (hx i).le) (Finset.mem_univ _)
  have s2 : 1 / x ⟨0, hi0⟩ ≤ ∑ j, 1 / x j :=
    Finset.single_le_sum (f := fun i => 1 / x i) (fun i _ => (one_div_pos.2 (hx i)).le) (Finset.mem_univ _)
  have hx0 := hx ⟨0, hi0⟩
  set x0 := x ⟨0, hi0⟩
  have low0 : ∀ t : ℝ, 0 < t → B / ((N+1:ℕ):ℝ)^2 * x0 * ∏ i, x i ≤ MvPolynomial.eval (Fin.cons t x : Fin (N+1) → ℝ) (PP A k) := fun t ht => by
    refine le_trans ?_ (low t ht)
    have h1 : x0 * (1/t) ≤ (t + ∑ j, x j) * (1/t + ∑ j, 1 / x j) := by
      have : 0 < 1/t := by positivity
      have : 0 < 1/x0 := by positivity
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    calc B / ((N+1:ℕ):ℝ)^2 * x0 * ∏ i, x i = B * ((x0 * (1/t)) / ((N+1:ℕ):ℝ)^2) * (t * ∏ i, x i) := by field_simp
      _ ≤ _ := by gcongr
  have low2 : ∀ t : ℝ, 0 < t → B / ((N+1:ℕ):ℝ)^2 * (1/x0) * (∏ i, x i) * t^2 ≤ MvPolynomial.eval (Fin.cons t x : Fin (N+1) → ℝ) (PP A k) := fun t ht => by
    refine le_trans ?_ (low t ht)
    have h1 : t * (1/x0) ≤ (t + ∑ j, x j) * (1/t + ∑ j, 1 / x j) := by
      have : 0 < 1/t := by positivity
      have : 0 < 1/x0 := by positivity
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    calc B / ((N+1:ℕ):ℝ)^2 * (1/x0) * (∏ i, x i) * t^2 = B * ((t * (1/x0)) / ((N+1:ℕ):ℝ)^2) * (t * ∏ i, x i) := by ring
      _ ≤ _ := by gcongr
  have h0 : dz (PP A k) 0 ≠ 0 := by
    intro h0
    have hct : Continuous fun t : ℝ => MvPolynomial.eval (Fin.cons t x : Fin (N+1) → ℝ) (PP A k) := by
      simp only [eval_cons_poly]
      exact Polynomial.continuous _
    have h00 : MvPolynomial.eval (Fin.cons 0 x : Fin (N+1) → ℝ) (PP A k) = 0 := by
      rw [eval_cons_poly, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      have : (MvPolynomial.finSuccEquiv ℝ N (PP A k)).coeff 0 = 0 := h0
      rw [this]; simp
    have ht := (hct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h2 := ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => low0 t ht)
    rw [h00] at h2
    have : 0 < B / ((N+1:ℕ):ℝ)^2 * x0 * ∏ i, x i := by positivity
    linarith
  obtain ⟨M, hM0, hMc, hMe, hM1⟩ := slice_factor (PP A k) hc hh hs h0 x hx
  obtain ⟨a, ha, hsum, hprod⟩ := pad_ms (N+1) M hM0 hMc
  have hc0 := mv_pos _ (dz_coeff_nonneg _ hc 0) h0 x hx
  have he : ∀ τ : ℝ, MvPolynomial.eval (Fin.cons τ x : Fin (N+1) → ℝ) (PP A k) = MvPolynomial.eval x (dz (PP A k) 0) * ∏ i, (1 + a i * τ) := fun τ => by
    rw [hMe, hprod]
  obtain ⟨t, ht, hte⟩ := exists_t (N+1) a ha _ (B / ((N+1:ℕ):ℝ)^2 * (1/x0) * (∏ i, x i)) hc0 (by positivity) (fun t ht => by
    rw [← he]; exact low2 t ht)
  exact ⟨a, _, t, hc0, ht, ha, hte, he, by rw [hM1, hsum]⟩

theorem proj_le {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (w : Fin n → ℝ) :
    ∑ i, (∑ j, (A i j - 1/(n:ℝ)) * w j)^2 ≤ ∑ i, (∑ j, A i j * w j)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : ∀ i, ∑ j, A i j * w j = ∑ j, (A i j - 1/(n:ℝ)) * w j + (∑ j, w j)/n := fun i => by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have z : ∑ i, ∑ j, (A i j - 1/(n:ℝ)) * w j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, E_cols A hA.2.2 hn, zero_mul]
  simp only [e, add_sq, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum, z]
  have : 0 ≤ ∑ i : Fin n, ((∑ j, w j)/(n:ℝ))^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem col_sq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (j : Fin n) :
    ∑ i, (A i j - 1/(n:ℝ))^2 ≤ 1 - 1/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ i, A i j ≤ 1 := fun i => by
    rw [← hA.2.2 j]; exact Finset.single_le_sum (fun i _ => hA.1 i j) (Finset.mem_univ i)
  calc ∑ i, (A i j - 1/(n:ℝ))^2 ≤ ∑ i, (A i j - 2/(n:ℝ) * A i j + (1/(n:ℝ))^2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := mul_nonneg (hA.1 i j) (sub_nonneg.2 (h1 i))
        have e : (A i j - 1/(n:ℝ))^2 = A i j^2 - 2/(n:ℝ) * A i j + (1/(n:ℝ))^2 := by ring
        rw [e]; nlinarith
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hA.2.2 j]
        simp; field_simp; ring

theorem final_alg (t q B E d G c T P S : ℝ) (ht : 0 < t) (hq0 : 0 ≤ q) (hB0 : 0 ≤ B) (hd0 : 0 ≤ d) (hc : 0 ≤ c) (hP : 0 ≤ P)
    (h8 : E ≤ (1 + d/2) * G) (hlow : B * G * (t * P) ≤ c * T) (hopt : q * (1 + d/2) * T ≤ t * S) :
    q * (B * E) * P ≤ c * S := by
  have h9 : t * (q * (B * E) * P) ≤ t * (c * S) := by
    calc t * (q * (B * E) * P)
        ≤ t * (q * (B * ((1 + d/2) * G)) * P) := by gcongr
      _ = q * (1 + d/2) * (B * G * (t * P)) := by ring
      _ ≤ q * (1 + d/2) * (c * T) := by gcongr
      _ = c * (q * (1 + d/2) * T) := by ring
      _ ≤ c * (t * S) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h9 ht

set_option maxHeartbeats 1000000 in
theorem slice_low (N : ℕ) (hN : 5 ≤ N) (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hA : DoublyStochastic A)
    (k : ℕ) (hk : 2 ≤ k) (hkn : k < N+1) (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) :
    ((N:ℝ)/(N+1))^N * (((N+1).choose k : ℝ) * ((N+1:ℕ):ℝ)^(N+1-k) * (1 + 11/(10*((N:ℝ)+1)) *
      ((k:ℝ)*(k-1)/(((N+1:ℕ):ℝ)*(((N+1:ℕ):ℝ)-1))) * ∑ i, (A i 0 - 1/((N+1:ℕ):ℝ))^2)) * ∏ i, x i ≤
      MvPolynomial.eval x (dz (PP A k) 1) := by
  obtain ⟨a, c, t, hc, ht, ha, hte, he, h1⟩ := slice_t N (by omega) A hA k hkn x hx
  have hPx : 0 < ∏ i, x i := Finset.prod_pos fun i _ => hx i
  set z : Fin (N+1) → ℝ := Fin.cons t x with hz
  have hz0 : z 0 = t := by simp [hz]
  have hzpos : ∀ i, 0 < z i := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [hz, ht, hx]
  have hopt := slice_opt N (by omega) a ha t ht hte
  have hlow := PP_low A hA k hkn z hzpos
  rw [← PP_eval, he t, show ∏ i, z i = t * ∏ i, x i by rw [Fin.prod_univ_succ]; simp [hz]] at hlow
  obtain ⟨h, -, hM⟩ := Finset.exists_max_image Finset.univ z ⟨0, Finset.mem_univ _⟩
  set M := z h with hMdef
  have hM0 : 0 < M := hzpos h
  have hd := d_low N (by omega) A hA k hk hkn.le x hx t ht a ha c z hz (fun τ _ => by rw [← PP_eval, he τ]) M (fun i => hM i (Finset.mem_univ i))
  set d := ∑ i, (a i * t / (1 + a i * t) - 1/((N:ℝ)+1))^2 with hddef
  have hd0 : 0 ≤ d := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hNN : ((N+1:ℕ):ℝ) = (N:ℝ)+1 := by push_cast; ring
  have hN' : (5:ℝ) ≤ N := by exact_mod_cast hN
  set al : ℝ := (k:ℝ)*(k-1)/(((N+1:ℕ):ℝ)*(((N+1:ℕ):ℝ)-1)) with hal
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkN : (k:ℝ) ≤ N := by exact_mod_cast (by omega : k ≤ N)
  have hal0 : 0 ≤ al := by
    rw [hal, hNN]; exact div_nonneg (by nlinarith) (by nlinarith)
  have hal1 : al ≤ ((N:ℝ)-1)/(N+1) := by
    rw [hal, hNN, div_le_div_iff₀ (by nlinarith) (by linarith)]
    have : (k:ℝ)*(k-1) ≤ N*(N-1) := by nlinarith
    nlinarith
  have hproj := proj_le (Nat.succ_pos N) A hA (fun j => ((if j = 0 then z 0 / M else 0) - (z j / M)/((N:ℝ)+1)))
  have hsc := scal N hN (fun i j => A i j - 1/((N+1:ℕ):ℝ)) (contrX (Nat.succ_pos N) A hA) (E_rows A hA.2.1 (Nat.succ_pos N))
    (fun i => z i / M) (fun i => div_pos (hzpos i) hM0) (fun i => (div_le_one hM0).2 (hM i (Finset.mem_univ i))) h (div_self hM0.ne') al hal0 hal1
    (by
      refine (col_sq (Nat.succ_pos N) A hA 0).trans (le_of_eq ?_)
      rw [Nat.succ_eq_add_one, hNN]; field_simp; ring)
  have hG : (∑ j, z j / M) * ∑ j, 1/(z j / M) = (∑ j, z j) * ∑ j, 1 / z j := by
    have e1 : ∑ j, z j / M = (∑ j, z j) / M := (Finset.sum_div _ _ _).symm
    have e2 : ∑ j, 1/(z j / M) = M * ∑ j, 1 / z j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      have := (hzpos j).ne'
      field_simp
    rw [e1, e2]; field_simp
  rw [hG] at hsc
  have hscale : ∑ i, (∑ j, A i j * ((if j = 0 then z 0 / M else 0) - (z j / M)/((N:ℝ)+1)))^2 =
      1 / M^2 * ∑ i, (∑ j, A i j * ((if j = 0 then t else 0) - z j/((N:ℝ)+1)))^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, A i j * ((if j = 0 then z 0 / M else 0) - (z j / M)/((N:ℝ)+1)) = 1 / M * ∑ j, A i j * ((if j = 0 then t else 0) - z j/((N:ℝ)+1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hz0]; split_ifs <;> ring
    rw [this]; ring
  rw [hscale] at hproj
  set G := ((∑ j, z j) * ∑ j, 1 / z j) with hGdef
  set R := ∑ i, (A i 0 - 1/((N+1:ℕ):ℝ))^2 with hR
  have hmain : 1 + 11/(10*((N:ℝ)+1)) * al * R ≤ G / ((N+1:ℕ):ℝ)^2 + d/2 := by
    have h5 := mul_le_mul_of_nonneg_left hproj (by linarith : 0 ≤ al/2)
    have h6 : al/2 * (1 / M^2 * ∑ i, (∑ j, A i j * ((if j = 0 then t else 0) - z j/((N:ℝ)+1)))^2) ≤ d/2 := by
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 2))
      ring
    have h7 := hsc.trans (add_le_add_right (h5.trans h6) _)
    rw [hNN]
    linarith
  have hGn : 1 ≤ G / ((N+1:ℕ):ℝ)^2 := by
    have := recip_cs Finset.univ z hzpos
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [le_div_iff₀ (by positivity)]; linarith
  set B : ℝ := ((N+1).choose k : ℝ) * ((N+1:ℕ):ℝ)^(N+1-k) with hB
  have hB0 : 0 ≤ B := by positivity
  set q : ℝ := ((N:ℝ)/(N+1))^N with hq
  have hq0 : 0 ≤ q := by positivity
  rw [h1]
  have h8 : 1 + 11/(10*((N:ℝ)+1)) * al * R ≤ (1 + d/2) * (G / ((N+1:ℕ):ℝ)^2) := by nlinarith
  exact final_alg t q B _ d _ c _ _ _ ht hq0 hB0 hd0 hc.le hPx.le h8 hlow hopt

theorem subperm_col {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    subpermanents (fun i j => A i (σ j)) k = subpermanents A k := by
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  refine mul_left_cancel₀ hf ?_
  refine (subperm_sym (n := n) _ k).trans (Eq.trans ?_ (subperm_sym A k).symm)
  refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl _) σ) _ _ (fun f => ?_)
  refine Finset.sum_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
  simp

theorem low0 (N : ℕ) (hN : 5 ≤ N) (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hA : DoublyStochastic A)
    (k : ℕ) (hk : 2 ≤ k) (hkn : k < N+1) :
    ((N+1).choose k : ℝ)^2 * k.factorial / ((N+1:ℕ):ℝ)^k * (1 + 11/(10*((N:ℝ)+1)) *
      ((k:ℝ)*(k-1)/(((N+1:ℕ):ℝ)*(((N+1:ℕ):ℝ)-1))) * ∑ i, (A i 0 - 1/((N+1:ℕ):ℝ))^2) ≤ subpermanents A k := by
  have hc := PP_nn A hA.1 k
  have hh := PP_hom A k hkn.le
  have hs := PP_stab A hA k hkn
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hN' : (5:ℝ) ≤ N := by exact_mod_cast hN
  have hNN : ((N+1:ℕ):ℝ) = (N:ℝ)+1 := by push_cast; ring
  set E : ℝ := 1 + 11/(10*((N:ℝ)+1)) *
      ((k:ℝ)*(k-1)/(((N+1:ℕ):ℝ)*(((N+1:ℕ):ℝ)-1))) * ∑ i, (A i 0 - 1/((N+1:ℕ):ℝ))^2 with hE
  have hE0 : 0 ≤ E := by
    have h1 : 0 ≤ (k:ℝ)*(k-1)/(((N+1:ℕ):ℝ)*(((N+1:ℕ):ℝ)-1)) := by
      rw [hNN]; exact div_nonneg (by nlinarith) (by nlinarith)
    have h2 : 0 ≤ ∑ i, (A i 0 - 1/((N+1:ℕ):ℝ))^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    positivity
  have h1 := gurvits (dz (PP A k) 1) (dz_coeff_nonneg _ hc 1) (dz_hom _ hh) (stab_dz _ hc hh hs) _
    (by positivity) (fun x hx => slice_low N hN A hA k hk hkn x hx)
  rw [dz, MvPolynomial.finSuccEquiv_coeff_coeff] at h1
  have e : (Finsupp.cons 1 (Finsupp.equivFunOnFinite.symm (fun _ : Fin N => 1)) : Fin (N+1) →₀ ℕ) =
      Finsupp.equivFunOnFinite.symm (fun _ => 1) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [e, PP_coeff A k hkn.le] at h1
  have hg : gc (N+1) = gc N * ((N:ℝ)/(N+1))^N := by
    unfold gc; rw [Finset.prod_range_succ]
  have hg2 := gc_eq (N+1) (by omega)
  have hf : (0:ℝ) < ((N+1-k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hch : ((N+1).choose k : ℝ) * k.factorial * (N+1-k).factorial = (N+1).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn.le
  have hn0 : (0:ℝ) < ((N+1:ℕ):ℝ) := by positivity
  have hpow : ((N+1:ℕ):ℝ)^(N+1) = ((N+1:ℕ):ℝ)^(N+1-k) * ((N+1:ℕ):ℝ)^k := by rw [← pow_add]; congr 1; omega
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h1) hf
  have h2 : gc (N+1) * ((N+1:ℕ):ℝ)^(N+1-k) = (N+1).factorial / ((N+1:ℕ):ℝ)^k := by
    rw [eq_div_iff (by positivity), ← hg2, hpow]; ring
  calc ((N+1-k).factorial : ℝ) * (((N+1).choose k : ℝ)^2 * k.factorial / ((N+1:ℕ):ℝ)^k * E)
      = ((N+1).choose k : ℝ) * E * ((((N+1).choose k : ℝ) * k.factorial * (N+1-k).factorial) / ((N+1:ℕ):ℝ)^k) := by ring
    _ = ((N+1).choose k : ℝ) * E * (gc (N+1) * ((N+1:ℕ):ℝ)^(N+1-k)) := by rw [hch, h2]
    _ = _ := by rw [hg]; ring

theorem low_final (n : ℕ) (hn : 6 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A)
    (k : ℕ) (hk : 2 ≤ k) (hkn : k < n) :
    (n.choose k : ℝ)^2 * k.factorial / (n:ℝ)^k * (1 + 11/(10*(n:ℝ)^2) *
      ((k:ℝ)*(k-1)/((n:ℝ)*((n:ℝ)-1))) * ∑ i, ∑ j, (A i j - 1/(n:ℝ))^2) ≤ subpermanents A k := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N+1 := ⟨n-1, by omega⟩
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hN' : (5:ℝ) ≤ N := by exact_mod_cast (by omega : 5 ≤ N)
  have hNN : ((N+1:ℕ):ℝ) = (N:ℝ)+1 := by push_cast; ring
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset (Fin (N+1))), (∑ i, ∑ j, (A i j - 1/((N+1:ℕ):ℝ))^2) / ((N+1:ℕ):ℝ) ≤ ∑ i, (A i j - 1/((N+1:ℕ):ℝ))^2 := by
    refine Finset.exists_le_of_sum_le ⟨0, Finset.mem_univ _⟩ (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_comm, nsmul_eq_mul]
    field_simp
  have h := low0 N (by omega) (fun i l => A i (Equiv.swap 0 j l))
    ⟨fun i l => hA.1 _ _, fun i => by rw [← hA.2.1 i]; exact Equiv.sum_comp (Equiv.swap 0 j) (fun l => A i l), fun l => hA.2.2 _⟩ k hk hkn
  rw [subperm_col] at h
  simp only [Equiv.swap_apply_left] at h
  refine le_trans ?_ h
  have h1 : 0 ≤ (k:ℝ)*(k-1)/(((N+1:ℕ):ℝ)*(((N+1:ℕ):ℝ)-1)) := by
    rw [hNN]; exact div_nonneg (by nlinarith) (by nlinarith)
  have h2 := mul_le_mul_of_nonneg_left hj (mul_nonneg (by positivity : 0 ≤ 11/(10*((N:ℝ)+1))) h1)
  refine mul_le_mul_of_nonneg_left (add_le_add_right (le_trans (le_of_eq ?_) h2) _) (by positivity)
  rw [← hNN]
  ring

theorem desc_succ (n r : ℕ) (h : r ≤ n) : (n.descFactorial (r+1) : ℝ) = ((n:ℝ) - r) * n.descFactorial r := by
  rw [Nat.descFactorial_succ]; push_cast [Nat.cast_sub h]; ring

theorem desc_small (n : ℕ) (h : 4 ≤ n) : (n.descFactorial 1 : ℝ) = n ∧ (n.descFactorial 2 : ℝ) = (n:ℝ)*(n-1) ∧
    (n.descFactorial 3 : ℝ) = (n:ℝ)*(n-1)*(n-2) ∧ (n.descFactorial 4 : ℝ) = (n:ℝ)*(n-1)*(n-2)*(n-3) := by
  have h1 : (n.descFactorial 1 : ℝ) = n := by simp
  have h2 : (n.descFactorial 2 : ℝ) = ((n:ℝ) - (1:ℕ)) * n.descFactorial 1 := desc_succ n 1 (by omega)
  have h3 : (n.descFactorial 3 : ℝ) = ((n:ℝ) - (2:ℕ)) * n.descFactorial 2 := desc_succ n 2 (by omega)
  have h4 : (n.descFactorial 4 : ℝ) = ((n:ℝ) - (3:ℕ)) * n.descFactorial 3 := desc_succ n 3 (by omega)
  rw [h1] at h2
  rw [h2] at h3
  rw [h3] at h4
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h2]; push_cast; ring
  · rw [h3]; push_cast; ring
  · rw [h4]; push_cast; ring

theorem choose_small (k : ℕ) (h : 4 ≤ k) : (k.choose 2 : ℝ) = (k:ℝ)*(k-1)/2 ∧
    (k.choose 3 : ℝ) = (k:ℝ)*(k-1)*(k-2)/6 ∧ (k.choose 4 : ℝ) = (k:ℝ)*(k-1)*(k-2)*(k-3)/24 := by
  obtain ⟨-, h2, h3, h4⟩ := desc_small k h
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h2 h3 h4
  push_cast [Nat.factorial] at h2 h3 h4
  refine ⟨?_, ?_, ?_⟩ <;> linarith

noncomputable def WW (n k r : ℕ) (u : ℝ) : ℝ := ((r:ℝ)-1) * k.choose r * u^r / n.descFactorial r

theorem WW_nonneg (n k r : ℕ) (u : ℝ) (hu : 0 ≤ u) (hr : 1 ≤ r) : 0 ≤ WW n k r u := by
  have : (1:ℝ) ≤ r := by exact_mod_cast hr
  unfold WW
  have : (0:ℝ) ≤ (r:ℝ) - 1 := by linarith
  positivity

theorem WW_step (n k r : ℕ) (u l : ℝ) (hu : 0 ≤ u) (hl : 0 ≤ l) (hr : 4 ≤ r) (hkn : k < n)
    (h : r < k → (r:ℝ) * (u * ((k:ℝ) - r)) ≤ l * (((r:ℝ)-1) * (r+1) * ((n:ℝ) - r))) :
    WW n k (r+1) u ≤ l * WW n k r u := by
  rcases Nat.lt_or_ge r k with hrk | hrk
  · have h' := h hrk
    have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
    have hrn : (r:ℝ) < n := by exact_mod_cast (by omega : r < n)
    have hrk' : (r:ℝ) < k := by exact_mod_cast hrk
    have hD : (0:ℝ) < n.descFactorial r := by exact_mod_cast Nat.descFactorial_pos.2 (by omega : r ≤ n)
    have hc : (k.choose (r+1) : ℝ) * (r+1) = k.choose r * ((k:ℝ) - r) := by
      have := Nat.choose_succ_right_eq k r
      rw [← Nat.cast_sub hrk.le]; exact_mod_cast this
    have hc' : (k.choose (r+1) : ℝ) = k.choose r * ((k:ℝ) - r) / (r+1) := by
      rw [eq_div_iff (by linarith)]; exact hc
    unfold WW
    rw [desc_succ n r (by omega), hc']
    have hnr : 0 < (n:ℝ) - r := by linarith
    have hr1 : 0 < (r:ℝ) + 1 := by linarith
    refine le_of_le_of_eq ((div_le_div_iff₀ (mul_pos hnr hD) hD).2 ?_) (mul_div_assoc _ _ _)
    push_cast
    have e1 : ((r:ℝ) + 1 - 1) * (k.choose r * ((k:ℝ) - r) / (r+1)) * u^(r+1) * n.descFactorial r =
        ((r:ℝ) * (u * ((k:ℝ) - r))) * (k.choose r * u^r * n.descFactorial r / (r+1)) := by rw [pow_succ]; ring
    have e2 : l * (((r:ℝ)-1) * k.choose r * u^r) * (((n:ℝ) - r) * n.descFactorial r) =
        (l * (((r:ℝ)-1) * (r+1) * ((n:ℝ) - r))) * (k.choose r * u^r * n.descFactorial r / (r+1)) := by field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right h' (by positivity)
  · have : WW n k (r+1) u = 0 := by unfold WW; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [this]
    exact mul_nonneg hl (WW_nonneg n k r u hu (by omega))

theorem WW_sum (n k : ℕ) (u l : ℝ) (hu : 0 ≤ u) (hl : 0 ≤ l) (hl1 : l < 1) (hkn : k < n)
    (h : ∀ r, 4 ≤ r → r < k → (r:ℝ) * (u * ((k:ℝ) - r)) ≤ l * (((r:ℝ)-1) * (r+1) * ((n:ℝ) - r))) (m : ℕ) :
    ∑ i ∈ Finset.range m, WW n k (4+i) u ≤ WW n k 4 u / (1 - l) := by
  have h1 : ∀ i, WW n k (4+i) u ≤ WW n k 4 u * l^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := WW_step n k (4+i) u l hu hl (by omega) hkn (h _ (by omega))
      calc WW n k (4+(i+1)) u ≤ l * WW n k (4+i) u := this
        _ ≤ l * (WW n k 4 u * l^i) := mul_le_mul_of_nonneg_left ih hl
        _ = _ := by ring
  have h4 := WW_nonneg n k 4 u hu (by norm_num)
  have h2 := geom_sum_mul_neg l m
  have h3 : ∑ i ∈ Finset.range m, l^i ≤ 1 / (1 - l) := by
    rw [le_div_iff₀ (by linarith), h2]
    have := pow_nonneg hl m
    linarith
  calc _ ≤ ∑ i ∈ Finset.range m, WW n k 4 u * l^i := Finset.sum_le_sum fun i _ => h1 i
    _ = WW n k 4 u * ∑ i ∈ Finset.range m, l^i := by rw [Finset.mul_sum]
    _ ≤ WW n k 4 u * (1 / (1 - l)) := mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

noncomputable def lamb (n : ℕ) : ℝ := if n = 6 then 4/25 else 4/15

theorem lamb_ok (n k : ℕ) (hn : 6 ≤ n) (hkn : k < n) (r : ℕ) (hr : 4 ≤ r) (hrk : r < k) :
    (r:ℝ) * ((n:ℝ)/((n:ℝ)-1) * ((k:ℝ) - r)) ≤ lamb n * (((r:ℝ)-1) * (r+1) * ((n:ℝ) - r)) := by
  unfold lamb
  split_ifs with h6
  · subst h6
    obtain rfl : r = 4 := by omega
    obtain rfl : k = 5 := by omega
    norm_num
  · have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
    have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
    have hkn' : (k:ℝ) + 1 ≤ n := by exact_mod_cast hkn
    have hrk' : (r:ℝ) + 1 ≤ k := by exact_mod_cast hrk
    have h1 : (n:ℝ)/((n:ℝ)-1) * ((k:ℝ) - r) ≤ (n:ℝ) - r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : (r:ℝ) ≤ 4/15 * (((r:ℝ)-1) * (r+1)) := by nlinarith
    calc (r:ℝ) * ((n:ℝ)/((n:ℝ)-1) * ((k:ℝ) - r)) ≤ r * ((n:ℝ) - r) := by gcongr
      _ ≤ (4/15 * (((r:ℝ)-1) * (r+1))) * ((n:ℝ) - r) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = _ := by ring

theorem scal_up (n : ℕ) (hn : 6 ≤ n) (u : ℝ) (hu : u = (n:ℝ)/((n:ℝ)-1)) :
    u^3/2 + 2/3*u^3*((n:ℝ)-3)/(((n:ℝ)-1)*((n:ℝ)-2)^2) + u^5/8 * (((n:ℝ)-4)/((n:ℝ)-2)) / (1 - lamb n) < 11/10 := by
  rcases Nat.lt_or_ge n 9 with h9 | h9
  · interval_cases n <;> rw [hu] <;> norm_num [lamb]
  · have hn' : (9:ℝ) ≤ n := by exact_mod_cast h9
    have hl : lamb n = 4/15 := by unfold lamb; rw [if_neg (by omega)]
    have hu0 : 0 ≤ u := by rw [hu]; exact div_nonneg (by linarith) (by linarith)
    have hu1 : u ≤ 9/8 := by rw [hu, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h3 : u^3 ≤ (9/8)^3 := by gcongr
    have h5 : u^5 ≤ (9/8)^5 := by gcongr
    have a1 : ((n:ℝ)-3)/(((n:ℝ)-1)*((n:ℝ)-2)^2) ≤ 1/56 := by
      rw [div_le_div_iff₀ (by nlinarith [sq_nonneg ((n:ℝ)-2), mul_pos (by linarith : 0 < (n:ℝ)-1) (by nlinarith : 0 < ((n:ℝ)-2)^2)]) (by norm_num)]
      have q1 : 7*((n:ℝ)-2) ≤ ((n:ℝ)-2)^2 := by nlinarith
      nlinarith [mul_le_mul (by linarith : (8:ℝ) ≤ (n:ℝ)-1) q1 (by linarith) (by linarith)]
    have a2 : ((n:ℝ)-4)/((n:ℝ)-2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have a1' : 0 ≤ ((n:ℝ)-3)/(((n:ℝ)-1)*((n:ℝ)-2)^2) := div_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
    have a2' : 0 ≤ ((n:ℝ)-4)/((n:ℝ)-2) := div_nonneg (by linarith) (by linarith)
    have b1 : 2/3*u^3*((n:ℝ)-3)/(((n:ℝ)-1)*((n:ℝ)-2)^2) ≤ 2/3*(9/8)^3*(1/56) := by
      rw [mul_div_assoc]; gcongr
    have b2 : u^5/8 * (((n:ℝ)-4)/((n:ℝ)-2)) ≤ (9/8)^5/8*1 := by gcongr
    rw [hl]
    have b3 : u^5/8 * (((n:ℝ)-4)/((n:ℝ)-2)) / (1 - 4/15) ≤ (9/8)^5/8*1 / (1 - 4/15) :=
      div_le_div_of_nonneg_right b2 (by norm_num)
    norm_num at *
    linarith

theorem r3_bound {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    - (∑ i, ∑ j, (A i j - 1/(n:ℝ))^3 : ℝ) ≤ (∑ i, ∑ j, (A i j - 1/(n:ℝ))^2) / n := by
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have := mul_nonneg (sq_nonneg (A i j - 1/(n:ℝ))) (hA i j)
  have e : (A i j - 1/(n:ℝ))^2 / n + (A i j - 1/(n:ℝ))^3 = (A i j - 1/(n:ℝ))^2 * A i j := by ring
  linarith

theorem term_norm (n k r : ℕ) (hr : r ≤ k) (hkn : k < n) (d Y : ℝ) :
    (k.choose r : ℝ) * ((1/(n:ℝ))^(k - r) * d^r * (((n - r).descFactorial (k - r) : ℝ)^2 * Y)) =
      (n.descFactorial k : ℝ)^2 / (n:ℝ)^k * ((k.choose r : ℝ) * ((n:ℝ)*d)^r / (n.descFactorial r : ℝ)^2 * Y) := by
  have h1 : ((n - r).descFactorial (k - r) : ℝ) * n.descFactorial r = n.descFactorial k := by
    exact_mod_cast Nat.descFactorial_mul_descFactorial hr
  have h2 : (0:ℝ) < n.descFactorial r := by exact_mod_cast Nat.descFactorial_pos.2 (by omega : r ≤ n)
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : (n:ℝ)^k = (n:ℝ)^(k-r) * (n:ℝ)^r := by rw [← pow_add]; congr 1; omega
  rw [← h1, h3, mul_pow (n:ℝ) d r, one_div, inv_pow]
  field_simp

set_option maxHeartbeats 2000000 in
theorem up_final (n : ℕ) (hn : 6 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A)
    (k : ℕ) (hk : 5 ≤ k) (hkn : k < n) :
    ∃ b : ℝ, b < 11/(10*(n:ℝ)^2) ∧ subpermanents (negativeTransform A) k ≤
      (n.choose k : ℝ)^2 * k.factorial / (n:ℝ)^k * (1 + b *
      ((k:ℝ)*(k-1)/((n:ℝ)*((n:ℝ)-1))) * ∑ i, ∑ j, (A i j - 1/(n:ℝ))^2) := by
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k:ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hn0 : 0 < n := by omega
  set u : ℝ := (n:ℝ)/((n:ℝ)-1) with hu
  have hu0 : 0 < u := div_pos (by linarith) (by linarith)
  set X : Matrix (Fin n) (Fin n) ℝ := fun i j => A i j - 1/(n:ℝ) with hX
  set r2 : ℝ := ∑ i, ∑ j, (A i j - 1/(n:ℝ))^2 with hr2
  have hr20 : 0 ≤ r2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  set al : ℝ := (k:ℝ)*(k-1)/((n:ℝ)*((n:ℝ)-1)) with hal
  have hal0 : 0 ≤ al := div_nonneg (by nlinarith) (by nlinarith)
  have hl0 : 0 ≤ lamb n := by unfold lamb; split_ifs <;> norm_num
  have hl1 : lamb n < 1 := by unfold lamb; split_ifs <;> norm_num
  set F : ℝ := u^3/2 + 2/3*u^3*((n:ℝ)-3)/(((n:ℝ)-1)*((n:ℝ)-2)^2) + u^5/8 * (((n:ℝ)-4)/((n:ℝ)-2)) / (1 - lamb n) with hF
  have hF1 : F < 11/10 := scal_up n hn u hu
  refine ⟨F / (n:ℝ)^2, ?_, ?_⟩
  · rw [show 11/(10*(n:ℝ)^2) = (11/10)/(n:ℝ)^2 by field_simp]
    exact div_lt_div_of_pos_right hF1 (by positivity)
  have hexp := affine_expansion (k := k) (1/(n:ℝ)) (-1/((n:ℝ)-1)) X (negativeTransform A) (fun i j => by
    simp only [negativeTransform, hX]
    have h1 : (n:ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n:ℝ) ≠ 0 := by linarith
    field_simp; ring)
  have hexp2 : (k.factorial : ℝ) * subpermanents (negativeTransform A) k = (n.descFactorial k : ℝ)^2 / (n:ℝ)^k *
      ∑ r ∈ Finset.range (k+1), ((k.choose r : ℝ) * ((n:ℝ)*(-1/((n:ℝ)-1)))^r / (n.descFactorial r : ℝ)^2 * ((r.factorial : ℝ) * subpermanents X r)) := by
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    exact term_norm n k r (by have := Finset.mem_range.1 hr; omega) hkn _ _
  have hud : (n:ℝ)*(-1/((n:ℝ)-1)) = -u := by rw [hu]; ring
  rw [hud] at hexp2
  set g : ℕ → ℝ := fun r => ((k.choose r : ℝ) * (-u)^r / (n.descFactorial r : ℝ)^2 * ((r.factorial : ℝ) * subpermanents X r)) with hg
  obtain ⟨-, d2, d3, d4⟩ := desc_small n (by omega)
  obtain ⟨c2, c3, c4⟩ := choose_small k (by omega)
  have n1 : (n:ℝ) - 1 ≠ 0 := by linarith
  have n2 : (n:ℝ) - 2 ≠ 0 := by linarith
  have n3 : (n:ℝ) - 3 ≠ 0 := by linarith
  have nn : (n:ℝ) ≠ 0 := by linarith
  have hr := E_rows A hA.2.1 hn0
  have hc := E_cols A hA.2.2 hn0
  have g0 : g 0 = 1 := by simp [hg, subperm_zero]
  have g1 : g 1 = 0 := by
    have : subpermanents X 1 = 0 := subperm_one_E A hA.2.1 hn0
    simp only [hg, this]; ring
  have g2 : g 2 = u^3/2 / (n:ℝ)^2 * al * r2 := by
    have h : 2 * subpermanents X 2 = r2 := subperm_two_E A hA.2.1 hA.2.2 hn0
    simp only [hg, c2, d2]
    norm_num [Nat.factorial]
    rw [h, hal, hu]; field_simp
  have g3 : g 3 ≤ 2/3*u^3*((n:ℝ)-3)/(((n:ℝ)-1)*((n:ℝ)-2)^2) / (n:ℝ)^2 * al * r2 := by
    have h : 6 * subpermanents X 3 = 4 * ∑ i, ∑ j, (X i j)^3 := subperm_three_zero X hr hc
    have h' := r3_bound hn0 A hA.1
    set s3 := ∑ i, ∑ j, (X i j)^3 with hs3
    have h'' : -s3 ≤ r2 / n := h'
    have e : g 3 = (k:ℝ)*(k-1)*(k-2)/6 * u^3 / ((n:ℝ)*(n-1)*(n-2))^2 * 4 * (-s3) := by
      simp only [hg, c3, d3]
      norm_num [Nat.factorial]
      rw [h]; ring
    have hco : 0 ≤ (k:ℝ)*(k-1)*(k-2)/6 * u^3 / ((n:ℝ)*(n-1)*(n-2))^2 * 4 := by
      have : 0 ≤ (k:ℝ)*(k-1)*(k-2) := mul_nonneg (by nlinarith) (by linarith)
      positivity
    have e2 : (k:ℝ)*(k-1)*(k-2)/6 * u^3 / ((n:ℝ)*(n-1)*(n-2))^2 * 4 * (r2/n) =
        (2/3*u^3/(((n:ℝ)-1)*((n:ℝ)-2)^2) / (n:ℝ)^2 * al * r2) * ((k:ℝ) - 2) := by
      rw [hal]; field_simp; ring
    have e3 : 2/3*u^3*((n:ℝ)-3)/(((n:ℝ)-1)*((n:ℝ)-2)^2) / (n:ℝ)^2 * al * r2 =
        (2/3*u^3/(((n:ℝ)-1)*((n:ℝ)-2)^2) / (n:ℝ)^2 * al * r2) * ((n:ℝ) - 3) := by ring
    rw [e, e3]
    refine (mul_le_mul_of_nonneg_left h'' hco).trans ?_
    rw [e2]
    have : 0 < (n:ℝ) - 1 := by linarith
    have hpz : 0 ≤ 2/3*u^3/(((n:ℝ)-1)*((n:ℝ)-2)^2) / (n:ℝ)^2 * al * r2 := by positivity
    have hkk : (k:ℝ) - 2 ≤ (n:ℝ) - 3 := by linarith
    exact mul_le_mul_of_nonneg_left hkk hpz
  have gt : ∀ i ∈ Finset.range (k-3), g (4+i) ≤ WW n k (4+i) u * (r2 / ((n:ℝ)*(n-1))) := by
    intro i hi
    have hik : 4 + i ≤ k := by have := Finset.mem_range.1 hi; omega
    have ht := tens (by omega) X (contrX hn0 A hA) hr hc (2+i)
    have hdp : (0:ℝ) < n.descFactorial (4+i) := by exact_mod_cast Nat.descFactorial_pos.2 (by omega : 4+i ≤ n)
    have hds := desc_succ n (3+i) (by omega)
    rw [show 2+i+2 = 4+i by ring, show 2+i+1 = 3+i by ring] at ht
    rw [show 3+i+1 = 4+i by ring] at hds
    have ht2 : |((4+i).factorial : ℝ) * subpermanents X (4+i)| ≤ ((3:ℝ)+i) * n.descFactorial (4+i) / (n*(n-1)) * r2 := by
      refine ht.trans (le_of_eq ?_)
      rw [hds]; push_cast; ring
    have hco : 0 ≤ (k.choose (4+i) : ℝ) * u^(4+i) / (n.descFactorial (4+i) : ℝ)^2 := by positivity
    calc g (4+i) ≤ |g (4+i)| := le_abs_self _
      _ = (k.choose (4+i) : ℝ) * u^(4+i) / (n.descFactorial (4+i) : ℝ)^2 * |((4+i).factorial : ℝ) * subpermanents X (4+i)| := by
          simp only [hg]
          rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hu0, Nat.abs_cast, abs_of_nonneg (sq_nonneg _)]
      _ ≤ (k.choose (4+i) : ℝ) * u^(4+i) / (n.descFactorial (4+i) : ℝ)^2 * (((3:ℝ)+i) * n.descFactorial (4+i) / (n*(n-1)) * r2) :=
          mul_le_mul_of_nonneg_left ht2 hco
      _ = _ := by
          unfold WW; push_cast; field_simp; ring
  have gts : ∑ i ∈ Finset.range (k-3), g (4+i) ≤ u^5/8 * (((n:ℝ)-4)/((n:ℝ)-2)) / (1 - lamb n) / (n:ℝ)^2 * al * r2 := by
    have hs := WW_sum n k u (lamb n) hu0.le hl0 hl1 hkn (fun r h4 hrk => lamb_ok n k hn hkn r h4 hrk) (k-3)
    have hq : 0 ≤ r2 / ((n:ℝ)*(n-1)) := div_nonneg hr20 (by nlinarith)
    have hl2 : 0 < 1 - lamb n := by linarith
    have hW4 : WW n k 4 u ≤ al * u^4/8 * (((n:ℝ)-4)/((n:ℝ)-2)) := by
      have e : WW n k 4 u = al * u^4/8 * (((k:ℝ)-2)*(k-3)/(((n:ℝ)-2)*(n-3))) := by
        unfold WW; rw [c4, d4, hal]; push_cast; field_simp; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
      have : ((k:ℝ)-2)*(k-3) ≤ ((n:ℝ)-3)*(n-4) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith
    calc _ ≤ ∑ i ∈ Finset.range (k-3), WW n k (4+i) u * (r2 / ((n:ℝ)*(n-1))) := Finset.sum_le_sum gt
      _ = (∑ i ∈ Finset.range (k-3), WW n k (4+i) u) * (r2 / ((n:ℝ)*(n-1))) := by rw [Finset.sum_mul]
      _ ≤ (al * u^4/8 * (((n:ℝ)-4)/((n:ℝ)-2))) / (1 - lamb n) * (r2 / ((n:ℝ)*(n-1))) :=
          mul_le_mul_of_nonneg_right (hs.trans (div_le_div_of_nonneg_right hW4 hl2.le)) hq
      _ = _ := by
          have : u^5 = u^4 * ((n:ℝ)/((n:ℝ)-1)) := by rw [← hu]; ring
          rw [this]; field_simp
  have hsum : ∑ r ∈ Finset.range (k+1), g r ≤ 1 + F / (n:ℝ)^2 * al * r2 := by
    rw [show k+1 = 4 + (k-3) by omega, Finset.sum_range_add]
    have : ∑ r ∈ Finset.range 4, g r = g 0 + g 1 + g 2 + g 3 := by simp [Finset.sum_range_succ]
    rw [this, g0, g1, g2]
    have e : F / (n:ℝ)^2 * al * r2 = u^3/2 / (n:ℝ)^2 * al * r2 + 2/3*u^3*((n:ℝ)-3)/(((n:ℝ)-1)*((n:ℝ)-2)^2) / (n:ℝ)^2 * al * r2
        + u^5/8 * (((n:ℝ)-4)/((n:ℝ)-2)) / (1 - lamb n) / (n:ℝ)^2 * al * r2 := by rw [hF]; ring
    rw [e]; linarith
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  refine le_of_mul_le_mul_left ?_ hf
  rw [hexp2]
  have hK : (n.descFactorial k : ℝ) = k.factorial * n.choose k := by exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  rw [hK]; ring

theorem k5_case {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (hk : 5 ≤ k) (hkn : k < n)
    (h : subpermanents (negativeTransform A) k = subpermanents A k) : ∀ i j, A i j = 1 / (n:ℝ) := by
  have hlow := low_final n (by omega) A hA k (by omega) hkn
  obtain ⟨b, hb, hup⟩ := up_final n (by omega) A hA k hk hkn
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hS : (0:ℝ) < (n.choose k : ℝ)^2 * k.factorial / (n:ℝ)^k := by
    have h1 : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
    have h2 : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    positivity
  have hal : 0 < (k:ℝ)*(k-1)/((n:ℝ)*((n:ℝ)-1)) := div_pos (by nlinarith) (by nlinarith)
  set al := (k:ℝ)*(k-1)/((n:ℝ)*((n:ℝ)-1))
  have h3 := le_of_mul_le_mul_left (hlow.trans (h ▸ hup)) hS
  have hr20 : 0 ≤ ∑ i, ∑ j, (A i j - 1/(n:ℝ))^2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h0 : ∑ i, ∑ j, (A i j - 1/(n:ℝ))^2 = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne hr20 (Ne.symm hne)
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hb hal) hpos
    linarith
  intro i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)).1 h0 i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 h1 j (Finset.mem_univ _)
  have := pow_eq_zero_iff (two_ne_zero) |>.1 h2
  linarith

end Prove2MeMalek.Proof_proper_degree_equality

open Prove2MeMalek.Proof_proper_degree_equality

theorem Prove2MeMalek.proper_degree_equality {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A)
    (k : ℕ) (hk : 2 ≤ k) (hkn : k < n) :
    subpermanents (negativeTransform A) k = subpermanents A k ↔
      (∀ i j, A i j = 1 / (n : ℝ)) := by
  constructor
  · intro h
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · obtain rfl : k = 2 := by omega
      exact k2_case A hA (by omega) h
    · rcases Nat.lt_or_ge k 4 with hk4 | hk4
      · obtain rfl : k = 3 := by omega
        exact k3_case A hA (by omega) h
      · rcases Nat.lt_or_ge k 5 with hk5 | hk5
        · obtain rfl : k = 4 := by omega
          rcases Nat.lt_or_ge n 7 with hn7 | hn7
          · obtain rfl | rfl : n = 5 ∨ n = 6 := by omega
            · refine k4_entry A hA (by norm_num) h ?_
              intro p
              norm_num [Nat.descFactorial]
              nlinarith [mul_nonneg (sq_nonneg (5*p-1)) (sq_nonneg (p - 36145/91800)), sq_nonneg (5*p-1)]
            · refine k4_entry A hA (by norm_num) h ?_
              intro p
              norm_num [Nat.descFactorial]
              nlinarith [mul_nonneg (sq_nonneg (6*p-1)) (sq_nonneg (p - 384/1872)), sq_nonneg (6*p-1)]
          · exact k4_large A hA hn7 h
        · exact k5_case A hA hk5 hkn h
  · intro h
    have hn : (1 : ℝ) < n := by
      have : 1 < n := by omega
      exact_mod_cast this
    have hNA : negativeTransform A = A := by
      funext i j
      simp only [negativeTransform, h i j]
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (n : ℝ) ≠ 0 := by linarith
      field_simp
    rw [hNA]
