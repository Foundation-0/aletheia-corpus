-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdos23VegaTemplate.Proof_sparse_improvement.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdos23VegaTemplate

open Prove2MeErdos23VegaTemplate

open scoped BigOperators

namespace Prove2MeErdos23VegaTemplate.Proof_sparse_improvement

noncomputable def EE {V : Type*} [Fintype V] (A : V → V → ℝ) (f g : V → ℝ) : ℝ :=
  ∑ u, ∑ v, A u v * (f u * g v)

theorem EE_symm {V : Type*} [Fintype V] (A : V → V → ℝ) (hs : ∀ u v, A u v = A v u)
    (f g : V → ℝ) : EE A f g = EE A g f := by
  unfold EE
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hs v u]; ring

theorem EE_add {V : Type*} [Fintype V] (A : V → V → ℝ) (hs : ∀ u v, A u v = A v u)
    (f g : V → ℝ) : EE A (fun v => f v + g v) (fun v => f v + g v)
      = EE A f f + EE A g g + 2 * EE A f g := by
  have h : EE A (fun v => f v + g v) (fun v => f v + g v)
      = EE A f f + EE A g g + EE A f g + EE A g f := by
    simp only [EE, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [h, EE_symm A hs g f]; ring

theorem EE_sub {V : Type*} [Fintype V] (A : V → V → ℝ) (hs : ∀ u v, A u v = A v u)
    (f g : V → ℝ) : EE A (fun v => f v - g v) (fun v => f v - g v)
      = EE A f f + EE A g g - 2 * EE A f g := by
  have h : EE A (fun v => f v - g v) (fun v => f v - g v)
      = EE A f f + EE A g g - EE A f g - EE A g f := by
    simp only [EE, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [h, EE_symm A hs g f]; ring

theorem round_step {V : Type*} [Fintype V] (A : V → V → ℝ) (hs : ∀ u v, A u v = A v u)
    (h0 : ∀ u, A u u = 0) (w : V → ℝ) (φ : V → ℝ) (hφ : ∀ v, |φ v| ≤ w v) (s : Finset V) :
    ∃ ψ : V → ℝ, (∀ v, |ψ v| ≤ w v) ∧ (∀ v ∈ s, ψ v = w v ∨ ψ v = - w v) ∧
      EE A ψ ψ ≤ EE A φ φ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨φ, hφ, by simp, le_refl _⟩
  | insert a s ha ih =>
    obtain ⟨ψ, h1, h2, h3⟩ := ih
    have key : ∀ t : ℝ, EE A (fun v => ψ v + (if v = a then t else 0))
        (fun v => ψ v + (if v = a then t else 0)) = EE A ψ ψ + t * (2 * ∑ u, A u a * ψ u) := by
      intro t
      rw [EE_add A hs]
      have e1 : EE A (fun v => if v = a then t else 0) (fun v => if v = a then t else 0) = 0 := by
        unfold EE
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        by_cases hu : u = a <;> by_cases hv : v = a <;> simp [hu, hv, h0]
      have e2 : EE A ψ (fun v => if v = a then t else 0) = t * ∑ u, A u a * ψ u := by
        unfold EE
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
      rw [e1, e2]; ring
    have hw := h1 a
    have hw' := abs_le.mp hw
    have fin : ∀ x : ℝ, (x = w a ∨ x = - w a) → (x - ψ a) * (2 * ∑ u, A u a * ψ u) ≤ 0 →
        ∃ ψ : V → ℝ, (∀ v, |ψ v| ≤ w v) ∧ (∀ v ∈ insert a s, ψ v = w v ∨ ψ v = - w v) ∧
      EE A ψ ψ ≤ EE A φ φ := by
      intro x hx hle
      refine ⟨fun v => ψ v + (if v = a then x - ψ a else 0), ?_, ?_, ?_⟩
      · intro v
        by_cases hv : v = a
        · subst hv
          have : (0:ℝ) ≤ w v := le_trans (abs_nonneg _) hw
          rcases hx with hx | hx <;> simp [hx, abs_of_nonneg this]
        · simp [hv, h1 v]
      · intro v hv
        by_cases hva : v = a
        · subst hva
          simpa using hx
        · have : v ∈ s := by simpa [hva] using hv
          simpa [hva] using h2 v this
      · rw [key]; linarith
    by_cases hL : (2 * ∑ u, A u a * ψ u) ≤ 0
    · exact fin (w a) (Or.inl rfl) (mul_nonpos_of_nonneg_of_nonpos (by linarith) hL)
    · exact fin (-w a) (Or.inr rfl) (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem rounding {V : Type*} [Fintype V] (G : SimpleGraph V) (A : V → V → ℝ)
    (hA : ∀ u v, (G.Adj u v ∧ A u v = 1) ∨ (¬ G.Adj u v ∧ A u v = 0))
    (w : V → ℝ) (φ : V → ℝ) (hφ : ∀ v, |φ v| ≤ w v) :
    ∃ c : V → Bool, badMass G w c ≤ (EE A w w + EE A φ φ) / 4 := by
  classical
  have hs : ∀ u v, A u v = A v u := by
    intro u v
    rcases hA u v with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hA v u with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h2, h4]
    · exact absurd h1.symm h3
    · exact absurd h3.symm h1
    · rw [h2, h4]
  have h0 : ∀ u, A u u = 0 := by
    intro u
    rcases hA u u with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1 (G.loopless.irrefl u)
    · exact h2
  obtain ⟨ψ, h1, h2, h3⟩ := round_step A hs h0 w φ hφ Finset.univ
  refine ⟨fun v => decide (ψ v = w v), ?_⟩
  have : badMass G w (fun v => decide (ψ v = w v)) = (EE A w w + EE A ψ ψ) / 4 := by
    unfold badMass EE
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases hA u v with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [hb]
      by_cases hu : ψ u = w u <;> by_cases hv : ψ v = w v
      · simp [ha, hu, hv]; ring
      · have hv' := (h2 v (Finset.mem_univ _)).resolve_left hv
        simp only [ha, hu, hv, hv']
        have : ¬ (-w v = w v) := by rw [← hv']; exact hv
        simp [this]
      · have hu' := (h2 u (Finset.mem_univ _)).resolve_left hu
        simp only [ha, hv, hu']
        have : ¬ (-w u = w u) := by rw [← hu']; exact hu
        simp [this]
      · have hv' := (h2 v (Finset.mem_univ _)).resolve_left hv
        have hu' := (h2 u (Finset.mem_univ _)).resolve_left hu
        simp only [ha, hu', hv']
        have t1 : ¬ (-w v = w v) := by rw [← hv']; exact hv
        have t2 : ¬ (-w u = w u) := by rw [← hu']; exact hu
        simp [t1, t2]; ring
    · rw [hb]; simp [ha]
  rw [this]; linarith

theorem shore {V : Type*} [Fintype V] (A : V → V → ℝ) (hs : ∀ u v, A u v = A v u)
    (h01 : ∀ u v, A u v = 0 ∨ A u v = 1)
    (htri : ∀ u v x, A u v * A x u * A x v = 0)
    (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (m : ℝ) (hm : ∑ v, f v = m) :
    ∃ φ : V → ℝ, (∀ v, |φ v| ≤ f v) ∧ EE A φ φ ≤ m ^ 2 - 3 * EE A f f := by
  classical
  let d : V → ℝ := fun x => ∑ y, A x y * f y
  have hEd : EE A f f = ∑ x, f x * d x := by
    simp only [EE, d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  let φ : V → V → ℝ := fun v u => f u * (1 - 2 * A v u)
  have hφ : ∀ v u, |φ v u| ≤ f u := by
    intro v u
    simp only [φ]
    rcases h01 v u with h | h <;> rw [h]
    · simp [abs_of_nonneg (hf u)]
    · norm_num [abs_of_nonneg (hf u)]
  have hE : ∀ v, EE A (φ v) (φ v) = EE A f f - 4 * ∑ x, A v x * (f x * d x) := by
    intro v
    have e1 : EE A (φ v) (φ v) = EE A f f - 2 * (∑ x, ∑ y, A x y * (A v x * f x * f y))
        - 2 * (∑ x, ∑ y, A x y * (A v y * f x * f y)) := by
      simp only [EE, φ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have := htri x y v
      linear_combination 4 * f x * f y * this
    have e2 : (∑ x, ∑ y, A x y * (A v y * f x * f y)) = ∑ x, ∑ y, A x y * (A v x * f x * f y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hs y x]; ring
    have e3 : (∑ x, ∑ y, A x y * (A v x * f x * f y)) = ∑ x, A v x * (f x * d x) := by
      simp only [d, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [e1, e2, e3]; ring
  have havg : ∑ v, f v * EE A (φ v) (φ v) ≤ ∑ v, f v * (m ^ 2 - 3 * EE A f f) := by
    have e1 : ∑ v, f v * EE A (φ v) (φ v) = m * EE A f f - 4 * ∑ x, f x * d x ^ 2 := by
      simp only [hE, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
      congr 1
      have : ∑ x, f x * d x ^ 2 = ∑ x, ∑ v, f v * (A v x * (f x * d x)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have : f x * d x ^ 2 = d x * (f x * d x) := by ring
        rw [this]
        conv_lhs => rw [show d x = ∑ y, A x y * f y from rfl, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hs x v]; ring
      rw [this, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    have e2 : 0 ≤ ∑ x, f x * (2 * d x - m) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hf x) (sq_nonneg _)
    have e3 : ∑ x, f x * (2 * d x - m) ^ 2
        = 4 * ∑ x, f x * d x ^ 2 - 4 * m * ∑ x, f x * d x + m ^ 2 * ∑ x, f x := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [e1, ← Finset.sum_mul, hm]
    rw [e3, hm, ← hEd] at e2
    nlinarith
  by_contra hcon
  push Not at hcon
  have hall : ∀ v, f v = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨v0, hv0⟩ := hne
    have : ∑ v, f v * (m ^ 2 - 3 * EE A f f) < ∑ v, f v * EE A (φ v) (φ v) := by
      refine Finset.sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left (hcon _ (hφ v)).le (hf v))
        ⟨v0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hcon _ (hφ v0))
          (lt_of_le_of_ne (hf v0) (Ne.symm hv0))⟩
    linarith
  have := hcon f (fun v => by rw [abs_of_nonneg (hf v)])
  have h0 : EE A f f = 0 := by simp [EE, hall]
  rw [h0] at this
  nlinarith [sq_nonneg m]

theorem split_rank {V : Type*} [Fintype V] (rk : V → ℕ) (k : V → ℝ) (hk : ∀ v, 0 ≤ k v)
    (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ ∑ v, k v) :
    ∃ p q : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∀ v, 0 ≤ q v) ∧ (∀ v, p v + q v = k v) ∧ ∑ v, p v = τ ∧
      ∀ u v, p u ≠ 0 → q v ≠ 0 → rk u ≤ rk v := by
  classical
  let F : ℝ → V → ℝ := fun θ v => k v * max 0 (min 1 (θ - rk v))
  let N : ℝ := (∑ v, rk v : ℕ) + 1
  have hc : Continuous fun θ => ∑ v, F θ v := by
    refine continuous_finset_sum _ fun v _ => ?_
    simp only [F]
    fun_prop
  have hN : (0:ℝ) ≤ N := by positivity
  have hmem : τ ∈ Set.Icc (∑ v, F 0 v) (∑ v, F N v) := by
    constructor
    · have : ∑ v, F 0 v = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        have : min 1 ((0:ℝ) - rk v) ≤ 0 := le_trans (min_le_right _ _) (by simp)
        simp only [F]
        rw [max_eq_left this, mul_zero]
      rw [this]; exact h0
    · have : ∑ v, F N v = ∑ v, k v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hle : rk v ≤ ∑ v, rk v := Finset.single_le_sum (f := rk) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        have hle' : (rk v : ℝ) ≤ ((∑ v, rk v : ℕ) : ℝ) := by exact_mod_cast hle
        have : min 1 (N - rk v) = 1 := min_eq_left (by simp only [N]; linarith)
        simp only [F]
        rw [this]; norm_num
      rw [this]; exact h1
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc hN hc.continuousOn hmem
  have b0 : ∀ v, 0 ≤ max 0 (min 1 (θ - rk v)) := fun v => le_max_left _ _
  have b1 : ∀ v, max 0 (min 1 (θ - rk v)) ≤ 1 := fun v => max_le zero_le_one (min_le_left _ _)
  refine ⟨F θ, fun v => k v - F θ v, fun v => mul_nonneg (hk v) (b0 v), ?_, fun v => by ring, hθ, ?_⟩
  · intro v
    have := mul_le_mul_of_nonneg_left (b1 v) (hk v)
    simp only [F]; linarith
  · intro u v hu hv
    have h1 : (rk u : ℝ) < θ := by
      by_contra h
      push Not at h
      apply hu
      simp only [F]
      rw [max_eq_left (le_trans (min_le_right _ _) (by linarith)), mul_zero]
    have h2 : θ < rk v + 1 := by
      by_contra h
      push Not at h
      apply hv
      simp only [F]
      rw [min_eq_left (by linarith)]; norm_num
    have : (rk u : ℝ) < (rk v + 1 : ℕ) := by push_cast; linarith
    have : rk u < rk v + 1 := by exact_mod_cast this
    omega

theorem balanced {V : Type*} [Fintype V] (A : V → V → ℝ) (hs : ∀ u v, A u v = A v u)
    (h01 : ∀ u v, A u v = 0 ∨ A u v = 1)
    (htri : ∀ u v x, A u v * A x u * A x v = 0)
    (f g : V → ℝ) (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (m : ℝ)
    (hfm : ∑ v, f v = m) (hgm : ∑ v, g v = m) (l μ : V → Fin 4) :
    ∃ φ : V → ℝ, (∀ v, |φ v| ≤ f v + g v) ∧
      (EE A (fun v => f v + g v) (fun v => f v + g v) + EE A φ φ) / 4 ≤ m ^ 2 / 11
        + EE A (fun v => f v + g v) (fun v => f v + g v) / 22
        + 6 / 11 * ((∑ u, ∑ v, A u v * (f u * f v * (if l u = l v then 1 else 0)
            + g u * g v * (if μ u = μ v then 1 else 0))) / 2
          + ∑ u, ∑ v, A u v * (f u * g v * (if l u = μ v then 0 else 1))) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨φf, hf1, hf2⟩ := shore A hs h01 htri f hf m hfm
  obtain ⟨φg, hg1, hg2⟩ := shore A hs h01 htri g hg m hgm
  have c1 := hcon (fun v => φf v + φg v) (fun v => (abs_add_le _ _).trans (add_le_add (hf1 v) (hg1 v)))
  have c2 := hcon (fun v => φf v - φg v) (fun v => (abs_sub _ _).trans (add_le_add (hf1 v) (hg1 v)))
  rw [EE_add A hs φf φg] at c1
  rw [EE_sub A hs φf φg] at c2
  let sg : Fin 3 → Fin 4 → ℝ := fun k i => if i = 3 ∨ i.val = k.val then 1 else -1
  have hsg : ∀ i j, sg 0 i * sg 0 j + sg 1 i * sg 1 j + sg 2 i * sg 2 j
      = 4 * (if i = j then 1 else 0) - 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [sg] <;> norm_num
  have hsa : ∀ k i, |sg k i| = 1 := by
    intro k i
    simp only [sg]
    split_ifs <;> simp
  let ψ : Fin 3 → V → ℝ := fun k v => f v * sg k (l v) - g v * sg k (μ v)
  have hψ : ∀ k v, |ψ k v| ≤ f v + g v := by
    intro k v
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, hsa, hsa, abs_of_nonneg (hf v), abs_of_nonneg (hg v)]
    simp
  have d0 := hcon _ (hψ 0)
  have d1 := hcon _ (hψ 1)
  have d2 := hcon _ (hψ 2)
  have swap : ∑ u, ∑ v, A u v * (g u * f v * (if l v = μ u then 0 else 1))
      = ∑ u, ∑ v, A u v * (f u * g v * (if l u = μ v then (0:ℝ) else 1)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hs v u]; ring
  have hsum : EE A (ψ 0) (ψ 0) + EE A (ψ 1) (ψ 1) + EE A (ψ 2) (ψ 2)
      = - EE A f f - EE A g g - 3 * EE A f g - 3 * EE A g f
        + 4 * (∑ u, ∑ v, A u v * (f u * f v * (if l u = l v then 1 else 0)
            + g u * g v * (if μ u = μ v then 1 else 0)))
        + 4 * (∑ u, ∑ v, A u v * (f u * g v * (if l u = μ v then 0 else 1)))
        + 4 * (∑ u, ∑ v, A u v * (g u * f v * (if l v = μ u then 0 else 1))) := by
    simp only [EE, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have t1 := hsg (l u) (l v)
    have t2 := hsg (μ u) (μ v)
    have t3 := hsg (l u) (μ v)
    have t4 := hsg (l v) (μ u)
    have e3 : (if l u = μ v then (0:ℝ) else 1) = 1 - (if l u = μ v then 1 else 0) := by
      split_ifs <;> norm_num
    have e4 : (if l v = μ u then (0:ℝ) else 1) = 1 - (if l v = μ u then 1 else 0) := by
      split_ifs <;> norm_num
    rw [e3, e4]
    simp only [ψ]
    linear_combination A u v * f u * f v * t1 + A u v * g u * g v * t2
      - A u v * f u * g v * t3 - A u v * g u * f v * t4
  rw [swap, EE_symm A hs g f] at hsum
  rw [EE_add A hs f g] at c1 c2 d0 d1 d2
  linarith

def fwd (a b : Fin 11) : Bool :=
  (decide (a.val < 3) && decide (b.val = (a.val + 1) % 3)) ||
  (decide (3 ≤ a.val) && decide (a.val < 6) && decide (6 ≤ b.val) && decide (b.val < 9)
    && decide (b.val ≠ a.val + 3)) ||
  (decide (3 ≤ a.val) && decide (a.val < 6) && decide (b.val + 3 = a.val)) ||
  (decide (6 ≤ a.val) && decide (a.val < 9) && decide (b.val + 6 = a.val)) ||
  (decide (a.val = 9) && decide (3 ≤ b.val) && decide (b.val < 6)) ||
  (decide (a.val = 10) && decide (6 ≤ b.val) && decide (b.val < 9)) ||
  (decide (a.val = 9) && decide (b.val = 10))

def adjb (a b : Fin 11) : Bool := fwd a b || fwd b a

def enc : Label → Fin 11
  | .core i => ⟨i.val, by omega⟩
  | .a i => ⟨3 + i.val, by omega⟩
  | .b i => ⟨6 + i.val, by omega⟩
  | .x => 9
  | .y => 10

theorem enc_fwd (p q : Label) (r s : ℕ) (h : Forward p q r s) :
    fwd (enc p) (enc q) = true ∧ ((enc p).val < 3 → (enc q).val < 3 → r < s) := by
  cases p with
  | core i => cases q with
    | core j =>
      obtain ⟨h1, h2⟩ := h
      subst h1
      refine ⟨?_, fun _ _ => h2⟩
      revert i; decide
    | _ => exact absurd h (by simp [Forward])
  | a i => cases q with
    | b j =>
      have h' : i ≠ j := h
      refine ⟨by clear h; revert i j; decide, fun h1 => absurd h1 (by simp only [enc]; omega)⟩
    | core j =>
      have h : i = j := h
      subst h
      refine ⟨by clear h; revert i; decide, fun h1 => absurd h1 (by simp only [enc]; omega)⟩
    | _ => exact absurd h (by simp [Forward])
  | b i => cases q with
    | core j =>
      have h : i = j := h
      subst h
      refine ⟨by clear h; revert i; decide, fun h1 => absurd h1 (by simp only [enc]; omega)⟩
    | _ => exact absurd h (by simp [Forward])
  | x => cases q with
    | a j => refine ⟨by clear h; revert j; decide, fun h1 => absurd h1 (by simp [enc])⟩
    | y => exact ⟨by decide, fun h1 => absurd h1 (by simp [enc])⟩
    | _ => exact absurd h (by simp [Forward])
  | y => cases q with
    | b j => refine ⟨by clear h; revert j; decide, fun h1 => absurd h1 (by simp [enc])⟩
    | _ => exact absurd h (by simp [Forward])

def Crown {V : Type*} (A : V → V → ℝ) (l : V → Fin 11) (rk : V → ℕ) : Prop :=
  ∀ u v, A u v ≠ 0 →
    (fwd (l u) (l v) = true ∧ ((l u).val < 3 → (l v).val < 3 → rk u < rk v)) ∨
    (fwd (l v) (l u) = true ∧ ((l v).val < 3 → (l u).val < 3 → rk v < rk u))

theorem Crown.adj {V : Type*} {A : V → V → ℝ} {l : V → Fin 11} {rk : V → ℕ}
    (hc : Crown A l rk) (u v : V) (h : A u v ≠ 0) : adjb (l u) (l v) = true := by
  unfold adjb
  rcases hc u v h with h | h <;> simp [h.1]

theorem tri_dec : ∀ a b c : Fin 11, adjb a b = true → adjb b c = true → adjb a c = true →
    a.val < 3 ∧ b.val < 3 ∧ c.val < 3 := by decide

theorem fwd_core : ∀ a b : Fin 11, a.val < 3 → b.val < 3 → fwd a b = true →
    b.val = (a.val + 1) % 3 := by decide

theorem Crown.tri {V : Type*} {A : V → V → ℝ} {l : V → Fin 11} {rk : V → ℕ}
    (hc : Crown A l rk) (hs : ∀ u v, A u v = A v u) (u v x : V) :
    A u v * A x u * A x v = 0 := by
  by_contra h
  have h1 : A u v ≠ 0 := fun h' => h (by rw [h']; ring)
  have h2 : A x u ≠ 0 := fun h' => h (by rw [h']; ring)
  have h3 : A x v ≠ 0 := fun h' => h (by rw [h']; ring)
  obtain ⟨a1, a2, a3⟩ := tri_dec _ _ _ (hc.adj x u h2) (hc.adj u v h1) (hc.adj x v h3)
  rcases hc u v h1 with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;> rcases hc x u h2 with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
    rcases hc x v h3 with ⟨p3, q3⟩ | ⟨p3, q3⟩ <;>
    first
    | (have r1 := q1 (by assumption) (by assumption)
       have r2 := q2 (by assumption) (by assumption)
       have r3 := q3 (by assumption) (by assumption)
       have s1 := fwd_core _ _ (by assumption) (by assumption) p1
       have s2 := fwd_core _ _ (by assumption) (by assumption) p2
       have s3 := fwd_core _ _ (by assumption) (by assumption) p3
       omega)

noncomputable def TT {V : Type*} [Fintype V] (A : V → V → ℝ) (w : V → ℝ) (l : V → Fin 11)
    (F : Fin 11 → Fin 11 → Bool) : ℝ :=
  ∑ u, ∑ v, A u v * (w u * w v * (if F (l u) (l v) = true then 1 else 0))

noncomputable def MS {V : Type*} [Fintype V] (w : V → ℝ) (l : V → Fin 11)
    (s : Fin 11 → Bool) : ℝ := ∑ v, if s (l v) = true then w v else 0

theorem cross_le {V : Type*} [Fintype V] (A : V → V → ℝ) (h01 : ∀ u v, A u v = 0 ∨ A u v = 1)
    (f g : V → ℝ) (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (l : V → Fin 11)
    (s t : Fin 11 → Bool) :
    ∑ u, ∑ v, A u v * (f u * g v * (if (s (l u) && t (l v)) = true then (1:ℝ) else 0))
      ≤ MS f l s * MS g l t := by
  unfold MS
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  have := mul_nonneg (hf u) (hg v)
  rcases h01 u v with h | h <;> rw [h] <;> cases s (l u) <;> cases t (l v) <;> simp [this]

theorem TT_flip {V : Type*} [Fintype V] (A : V → V → ℝ) (hs : ∀ u v, A u v = A v u)
    (w : V → ℝ) (l : V → Fin 11) (F : Fin 11 → Fin 11 → Bool) :
    TT A w l F = TT A w l (fun a b => F b a) := by
  unfold TT
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hs v u]; ring

theorem MS_eq {V : Type*} [Fintype V] (w : V → ℝ) (l : V → Fin 11) (s : Fin 11 → Bool) :
    MS w l s = ∑ j, if s j = true then MS w l (fun a => decide (a = j)) else 0 := by
  classical
  unfold MS
  have : ∀ j, (if s j = true then ∑ v, (if decide (l v = j) = true then w v else 0) else 0)
      = ∑ v, if s j = true then (if decide (l v = j) = true then w v else 0) else 0 := by
    intro j; split_ifs <;> simp
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (l v)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem crown_cmp {V : Type*} [Fintype V] (A : V → V → ℝ) (hs : ∀ u v, A u v = A v u)
    (h01 : ∀ u v, A u v = 0 ∨ A u v = 1) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (ht : ∑ v, w v = 1) (l : V → Fin 11) (rk : V → ℕ) (hc : Crown A l rk)
    (he : EE A w w ≤ 8 / 25)
    (H : ∀ φ : V → ℝ, (∀ v, |φ v| ≤ w v) → 4 * (399 / 10000) < EE A w w + EE A φ φ)
    (p q : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v)
    (hpq : ∀ v, p v + q v = if (l v).val < 3 then w v else 0)
    (hrk : ∀ u v, p u ≠ 0 → q v ≠ 0 → rk u ≤ rk v)
    (S : Fin 11 → Bool) (la mu : Fin 11 → Fin 4)
    (hS : ∀ a : Fin 11, a.val < 3 → S a = false)
    (hm : ∑ v, p v + MS w l S = 1 / 2)
    (FD FU : Fin 11 → Fin 11 → Bool)
    (c1 : ∀ a b, adjb a b = true → (a.val < 3 ∨ S a = true) → (b.val < 3 ∨ S b = true) →
      la a = la b → FD a b = true)
    (c2 : ∀ a b, adjb a b = true → S a = false → S b = false → mu a ≠ mu b)
    (c3 : ∀ a b, adjb a b = true → (a.val < 3 → b.val < 3 → fwd a b = true) →
      (a.val < 3 ∨ S a = true) → S b = false → la a ≠ mu b → FU a b = true) :
    289 / 60000 < TT A w l FD / 2 +
      ∑ u, ∑ v, A u v * ((p u + if S (l u) = true then w u else 0) *
        (q v + if (!S (l v) && decide (3 ≤ (l v).val)) = true then w v else 0) *
        (if FU (l u) (l v) = true then 1 else 0)) := by
  classical
  set f : V → ℝ := fun u => p u + if S (l u) = true then w u else 0 with hfdef
  set g : V → ℝ := fun v => q v + if (!S (l v) && decide (3 ≤ (l v).val)) = true then w v else 0
    with hgdef
  have hf : ∀ v, 0 ≤ f v := by
    intro v; simp only [f]; have := hp v; have := hw v; split_ifs <;> linarith
  have hg : ∀ v, 0 ≤ g v := by
    intro v; simp only [g]; have := hq v; have := hw v; split_ifs <;> linarith
  have hfg : ∀ v, f v + g v = w v := by
    intro v
    have h1 := hpq v
    simp only [f, g]
    by_cases h3 : (l v).val < 3
    · have := hS _ h3
      have h4 : ¬ (3 ≤ (l v).val) := by omega
      simp only [h3, if_true] at h1
      simp [this, h4, h1]
    · have h4 : (3 ≤ (l v).val) := by omega
      simp only [h3, if_false] at h1
      cases hSv : S (l v) <;> simp [h4] <;> linarith
  have hfw : (fun v => f v + g v) = w := funext hfg
  have hf0 : ∀ v, f v ≠ 0 → ((l v).val < 3 ∨ S (l v) = true) := by
    intro v h
    by_contra hcon
    push Not at hcon
    obtain ⟨h3, h4⟩ := hcon
    apply h
    have h1 := hpq v
    rw [if_neg (by omega)] at h1
    have := hp v; have := hq v
    simp only [f, h4]
    simp; linarith
  have hg0 : ∀ v, g v ≠ 0 → S (l v) = false := by
    intro v h
    by_contra hcon
    have h4 : S (l v) = true := by simpa using hcon
    apply h
    have h3 : ¬ (l v).val < 3 := fun h3 => by rw [hS _ h3] at h4; exact absurd h4 (by simp)
    have h1 := hpq v
    rw [if_neg h3] at h1
    have := hp v; have := hq v
    simp only [g, h4]
    simp; linarith
  have hfm : ∑ v, f v = 1 / 2 := by
    simp only [f, Finset.sum_add_distrib]; exact hm
  have hgm : ∑ v, g v = 1 / 2 := by
    have : ∑ v, (f v + g v) = 1 := by rw [Finset.sum_congr rfl fun v _ => hfg v, ht]
    rw [Finset.sum_add_distrib, hfm] at this; linarith
  obtain ⟨φ, h1, h2⟩ := balanced A hs h01 (hc.tri hs) f g hf hg (1 / 2) hfm hgm
    (fun v => la (l v)) (fun v => mu (l v))
  rw [hfw] at h2
  have h3 := H φ (fun v => by rw [← hfg v]; exact h1 v)
  have hD : (∑ u, ∑ v, A u v * (f u * f v * (if la (l u) = la (l v) then 1 else 0)
            + g u * g v * (if mu (l u) = mu (l v) then 1 else 0))) ≤ TT A w l FD := by
    unfold TT
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases hA : A u v = 0
    · simp [hA]
    have hadj := hc.adj u v hA
    have hA1 : A u v = 1 := (h01 u v).resolve_left hA
    rw [hA1, one_mul, one_mul]
    have g0 : g u * g v * (if mu (l u) = mu (l v) then 1 else 0) = 0 := by
      by_cases x1 : g u = 0
      · simp [x1]
      by_cases x2 : g v = 0
      · simp [x2]
      rw [if_neg (c2 _ _ hadj (hg0 u x1) (hg0 v x2)), mul_zero]
    rw [g0, add_zero]
    have wn : 0 ≤ w u * w v * (if FD (l u) (l v) = true then 1 else 0) := by
      have := mul_nonneg (hw u) (hw v)
      split_ifs <;> simp [this]
    by_cases x1 : f u = 0
    · simpa [x1] using wn
    by_cases x2 : f v = 0
    · simpa [x2] using wn
    by_cases x3 : la (l u) = la (l v)
    · rw [if_pos x3, if_pos (c1 _ _ hadj (hf0 u x1) (hf0 v x2) x3), mul_one, mul_one]
      exact mul_le_mul (by linarith [hfg u, hg u]) (by linarith [hfg v, hg v]) (hf v) (hw u)
    · rw [if_neg x3, mul_zero]; exact wn
  have hU : (∑ u, ∑ v, A u v * (f u * g v * (if la (l u) = mu (l v) then 0 else 1)))
      ≤ ∑ u, ∑ v, A u v * (f u * g v * (if FU (l u) (l v) = true then 1 else 0)) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases hA : A u v = 0
    · simp [hA]
    have hadj := hc.adj u v hA
    have hA1 : A u v = 1 := (h01 u v).resolve_left hA
    rw [hA1, one_mul, one_mul]
    by_cases x1 : f u = 0
    · simp [x1]
    by_cases x2 : g v = 0
    · simp [x2]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hf u) (hg v))
    by_cases x3 : la (l u) = mu (l v)
    · rw [if_pos x3]; split_ifs <;> norm_num
    · rw [if_neg x3, if_pos]
      refine c3 _ _ hadj ?_ (hf0 u x1) (hg0 v x2) x3
      intro y1 y2
      have pu : p u ≠ 0 := by
        have := hS _ y1
        simpa [f, this] using x1
      have qv : q v ≠ 0 := by
        have h4 : ¬ (3 ≤ (l v).val) := by omega
        simpa [g, h4] using x2
      have r := hrk u v pu qv
      rcases hc u v hA with ⟨z1, _⟩ | ⟨_, z2⟩
      · exact z1
      · have := z2 y2 y1; omega
  linarith

theorem avg {V : Type*} [Fintype V] (A : V → V → ℝ)
    (h01 : ∀ u v, A u v = 0 ∨ A u v = 1) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (l : V → Fin 11) (rk : V → ℕ) (hc : Crown A l rk)
    (H : ∀ φ : V → ℝ, (∀ v, |φ v| ≤ w v) → 4 * (399 / 10000) < EE A w w + EE A φ φ)
    (s : Fin 6 → Fin 11 → ℤ) (hs1 : ∀ k a, |s k a| = 1)
    (C : Fin 11 → Fin 11 → ℤ)
    (hC : ∀ a b, adjb a b = true → 6 + ∑ k, s k a * s k b ≤ C a b) :
    24 * (399 / 10000) < ∑ u, ∑ v, A u v * (w u * w v * (C (l u) (l v) : ℝ)) := by
  have h1 : ∀ k : Fin 6, 4 * (399 / 10000) < EE A w w
      + EE A (fun v => w v * (s k (l v) : ℝ)) (fun v => w v * (s k (l v) : ℝ)) := by
    intro k
    refine H _ fun v => ?_
    have : |(s k (l v) : ℝ)| = 1 := by exact_mod_cast hs1 k (l v)
    rw [abs_mul, this, abs_of_nonneg (hw v), mul_one]
  have h2 : ∑ k : Fin 6, (4 * (399 / 10000) : ℝ) < ∑ k : Fin 6, (EE A w w
      + EE A (fun v => w v * (s k (l v) : ℝ)) (fun v => w v * (s k (l v) : ℝ))) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => h1 k
  have h3 : ∑ k : Fin 6, (EE A w w
      + EE A (fun v => w v * (s k (l v) : ℝ)) (fun v => w v * (s k (l v) : ℝ)))
      = ∑ u, ∑ v, A u v * (w u * w v * ((6 + ∑ k, s k (l u) * s k (l v) : ℤ) : ℝ)) := by
    simp only [EE, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    push_cast
    simp only [Fin.sum_univ_six]
    ring
  have h4 : ∑ u, ∑ v, A u v * (w u * w v * ((6 + ∑ k, s k (l u) * s k (l v) : ℤ) : ℝ))
      ≤ ∑ u, ∑ v, A u v * (w u * w v * (C (l u) (l v) : ℝ)) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases hA : A u v = 0
    · simp [hA]
    have hA1 : A u v = 1 := (h01 u v).resolve_left hA
    rw [hA1, one_mul, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw u) (hw v))
    exact_mod_cast hC _ _ (hc.adj u v hA)
  rw [h3] at h2
  have h5 : ∑ k : Fin 6, (4 * (399 / 10000) : ℝ) = 24 * (399 / 10000) := by simp; norm_num
  linarith

theorem fin_big (c x y A B z K Q L h : ℝ) (hc : 0 ≤ c) (hc2 : c ≤ 1/2)
    (hz : 0 ≤ z) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : c + x + y + A + B = 1)
    (h1 : h ≤ x * y) (h2 : L ≤ x * A + y * B)
    (e0 : z + K + Q + L + h ≤ 4/25)
    (e1 : 399/10000 < c^2/44 + z/11 + Q/2)
    (e2 : 3 * (399/10000) < z + K + L + 3*h)
    (e3 : 3 * (399/10000) < z + K + 3/2*L) : False := by
  have k1 : L + h ≤ (1-c)^2/4 := by
    have : 1 - c = (x + B) + (y + A) := by linarith
    rw [this]
    nlinarith [sq_nonneg ((x+B)-(y+A)), mul_nonneg hA hB]
  have k2 : c^2 ≤ c/2 := by nlinarith
  have k3 := sq_nonneg c
  nlinarith

theorem fin_small_aux (c x y A B K L h : ℝ) (hc2 : 1/2 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ x)
    (hA : 867/10000 ≤ A) (hB : 867/10000 ≤ B)
    (hs : c + x + y + A + B = 1) (hK : 2 * (289/60000) ≤ K) (hh : 289/60000 ≤ h)
    (h1 : h ≤ x * y) (h2 : L ≤ x * A + y * B)
    (e : 3902/10000 < c^2 - 4*K + 5*L - 22*h) : False := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 867/10000 := ⟨_, rfl⟩
  obtain ⟨t, htt⟩ : ∃ t : ℝ, t = x + y := ⟨_, rfl⟩
  have L1 : L ≤ x * (1 - c - t) - (x - y) * r := by
    have : 0 ≤ (x - y) * (B - r) := mul_nonneg (by linarith) (by linarith)
    have hAB : 1 - c - t = A + B := by linarith
    rw [hAB]; nlinarith
  have ht : 138/1000 ≤ t := by
    by_contra hcon
    push Not at hcon
    have h0 : 0 ≤ t := by linarith
    have : 4 * (289/60000) ≤ t^2 := by rw [htt]; nlinarith [sq_nonneg (x-y)]
    nlinarith
  have ht2 : t ≤ 1/2 - 2*r := by linarith
  have E1 : (1 - 2*r - t)^2 + 5*(r*t) - 30*(289/60000) ≤ 3895/10000 := by
    rw [hr] at ht2 ⊢; nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 ht2)]
  have E2 : 1/4 + 5*(x * (1/2 - t) - (x-y)*r) - 22*h - 8*(289/60000) ≤ 38/100 := by
    have q : x * (1/2 - t) - (x-y)*r ≤ 57/1000 - h := by
      have : y ≤ (1/2 - 2*r)/2 := by linarith
      rw [htt, hr]; rw [hr] at this
      nlinarith [sq_nonneg (x - (1/2 - 867/10000)/2)]
    linarith
  have s1 : t + 2*r ≤ 1 - c := by linarith
  have key : 0 ≤ (1 - c - (t + 2*r)) * (1/2 - (1-c)) := mul_nonneg (by linarith) (by linarith)
  have hd : 0 < 1/2 - (t+2*r) ∨ 1/2 - (t+2*r) = 0 := by
    rcases lt_or_eq_of_le (show 0 ≤ 1/2 - (t+2*r) by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  have E1' : (1 - 2*r - t)^2 + 5*(x*(2*r) - (x-y)*r) - 22*h - 8*(289/60000) ≤ 3895/10000 := by
    have : x*(2*r) - (x-y)*r = r*t := by rw [htt]; ring
    rw [this]; linarith
  have G : c^2 + 5*(x * (1 - c - t) - (x - y) * r) - 22*h - 8*(289/60000) ≤ 3895/10000 := by
    rcases hd with hd | hd
    · have a1 := mul_le_mul_of_nonneg_left E1' (show 0 ≤ 1/2 - (1-c) by linarith)
      have a2 := mul_le_mul_of_nonneg_left E2 (show 0 ≤ 1-c - (t+2*r) by linarith)
      have a3 := mul_nonneg key hd.le
      refine le_of_mul_le_mul_left ?_ hd
      nlinarith
    · have : 1 - c = t + 2*r := by linarith
      have hc' : c = 1 - 2*r - t := by linarith
      rw [hc']
      have : 1 - (1 - 2*r - t) - t = 2*r := by ring
      rw [this]; exact E1'
  linarith

theorem fin_small (c x y A B z K Q L h : ℝ) (hc2 : 1/2 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : 867/10000 ≤ A) (hB : 867/10000 ≤ B)
    (hs : c + x + y + A + B = 1) (hK : 2 * (289/60000) ≤ K) (hh : 289/60000 ≤ h)
    (h1 : h ≤ x * y) (h2 : L ≤ x * A + y * B)
    (e0 : z + K + Q + L + h ≤ 4/25)
    (e1 : 399/10000 < c^2/44 + z/11 + Q/2)
    (e3 : 3 * (399/10000) < z + K + 3/2*L) : False := by
  have e : 3902/10000 < c^2 - 4*K + 5*L - 22*h := by linarith
  rcases le_total y x with hxy | hxy
  · exact fin_small_aux c x y A B K L h hc2 hx hy hxy hA hB hs hK hh h1 h2 e
  · exact fin_small_aux c y x B A K L h hc2 hy hx hxy hB hA (by linarith) hK hh (by linarith) (by linarith) e

theorem cs3 (a0 a1 a2 d0 d1 d2 : ℝ) (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
   (k0 : 0 ≤ d0) (k1 : 0 ≤ d1) (k2 : 0 ≤ d2) (hd : d0 + d1 + d2 = 1/2)
   (p0 : 289/60000 < a0 * d0) (p1 : 289/60000 < a1 * d1) (p2 : 289/60000 < a2 * d2) :
   867/10000 ≤ a0 + a1 + a2 := by
  have g : ∀ a d : ℝ, 0 ≤ a → 0 ≤ d → 289/60000 < a * d → 2 * (289/10000) - 289/60000*36*d ≤ a := by
    intro a d ha hd h
    have hd' : 0 < d := by
      rcases hd.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h; norm_num at h
    refine le_of_mul_le_mul_right ?_ hd'
    nlinarith [sq_nonneg (6*d - 1)]
  have := g a0 d0 h0 k0 p0
  have := g a1 d1 h1 k1 p1
  have := g a2 d2 h2 k2 p2
  linarith

def tz (a b : Fin 11) : Bool := decide (a.val < 3) && decide (b.val < 3)
def isA (a : Fin 11) : Bool := decide (3 ≤ a.val) && decide (a.val < 6)
def isB (a : Fin 11) : Bool := decide (6 ≤ a.val) && decide (a.val < 9)
def isX (a : Fin 11) : Bool := decide (a = 9)
def isY (a : Fin 11) : Bool := decide (a = 10)
def tk (a b : Fin 11) : Bool := (isA a && isB b) || (isB a && isA b)
def tl (a b : Fin 11) : Bool := (isX a && isA b) || (isA a && isX b) || (isY a && isB b) || (isB a && isY b)
def th (a b : Fin 11) : Bool := (isX a && isY b) || (isY a && isX b)
def tq (a b : Fin 11) : Bool := !(tz a b) && !(tk a b) && !(tl a b) && !(th a b)

theorem lin_types {V : Type*} [Fintype V] (A : V → V → ℝ) (w : V → ℝ) (l : V → Fin 11)
    (n0 n1 n2 n3 n4 : ℝ) (C : Fin 11 → Fin 11 → ℝ)
    (hC : ∀ a b, C a b = n0 * (if tz a b = true then 1 else 0) + n1 * (if tk a b = true then 1 else 0)
      + n2 * (if tq a b = true then 1 else 0) + n3 * (if tl a b = true then 1 else 0)
      + n4 * (if th a b = true then 1 else 0)) :
    ∑ u, ∑ v, A u v * (w u * w v * C (l u) (l v)) = n0 * TT A w l tz + n1 * TT A w l tk
      + n2 * TT A w l tq + n3 * TT A w l tl + n4 * TT A w l th := by
  simp only [TT, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hC]; ring

theorem EE_eq_types {V : Type*} [Fintype V] (A : V → V → ℝ) (w : V → ℝ) (l : V → Fin 11) :
    EE A w w = TT A w l tz + TT A w l tk + TT A w l tq + TT A w l tl + TT A w l th := by
  have h := lin_types A w l 1 1 1 1 1 (fun _ _ => 1) (by
    have : ∀ a b : Fin 11, (1:ℤ) = 1 * (if tz a b = true then 1 else 0) + 1 * (if tk a b = true then 1 else 0)
      + 1 * (if tq a b = true then 1 else 0) + 1 * (if tl a b = true then 1 else 0)
      + 1 * (if th a b = true then 1 else 0) := by decide
    intro a b
    exact_mod_cast this a b)
  simp only [mul_one, one_mul] at h
  exact h

theorem TT_le4 {V : Type*} [Fintype V] (A : V → V → ℝ) (h01 : ∀ u v, A u v = 0 ∨ A u v = 1)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (l : V → Fin 11) (F s1 t1 s2 t2 : Fin 11 → Fin 11 → Bool)
    (h : ∀ a b, F a b = true → s1 a b = true ∨ t1 a b = true ∨ s2 a b = true ∨ t2 a b = true) :
    TT A w l F ≤ TT A w l s1 + TT A w l t1 + TT A w l s2 + TT A w l t2 := by
  simp only [TT, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  have := mul_nonneg (hw u) (hw v)
  have h' := h (l u) (l v)
  rcases h01 u v with h | h <;> rw [h]
  · simp
  · cases hF : F (l u) (l v) <;> cases h1 : s1 (l u) (l v) <;> cases h2 : t1 (l u) (l v) <;>
      cases h3 : s2 (l u) (l v) <;> cases h4 : t2 (l u) (l v) <;>
      simp [hF, h1, h2, h3, h4] at h' ⊢ <;> linarith

theorem TT_ge4 {V : Type*} [Fintype V] (A : V → V → ℝ) (h01 : ∀ u v, A u v = 0 ∨ A u v = 1)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (l : V → Fin 11) (F s1 t1 s2 t2 : Fin 11 → Fin 11 → Bool)
    (h : ∀ a b, (if s1 a b = true then 1 else 0) + (if t1 a b = true then 1 else 0)
      + (if s2 a b = true then 1 else 0) + (if t2 a b = true then 1 else 0)
      ≤ (if F a b = true then (1:ℤ) else 0)) :
    TT A w l s1 + TT A w l t1 + TT A w l s2 + TT A w l t2 ≤ TT A w l F := by
  simp only [TT, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  have := mul_nonneg (hw u) (hw v)
  have h' : ((if s1 (l u) (l v) = true then 1 else 0) + (if t1 (l u) (l v) = true then 1 else 0)
      + (if s2 (l u) (l v) = true then 1 else 0) + (if t2 (l u) (l v) = true then 1 else 0)
      : ℝ) ≤ (if F (l u) (l v) = true then 1 else 0) := by exact_mod_cast h (l u) (l v)
  rcases h01 u v with h | h <;> rw [h]
  · simp
  · have := mul_le_mul_of_nonneg_left h' this
    linarith

theorem TT_nonneg {V : Type*} [Fintype V] (A : V → V → ℝ) (h01 : ∀ u v, A u v = 0 ∨ A u v = 1)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (l : V → Fin 11) (F : Fin 11 → Fin 11 → Bool) :
    0 ≤ TT A w l F := by
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  have := mul_nonneg (hw u) (hw v)
  rcases h01 u v with h | h <;> rw [h] <;> split_ifs <;> simp [this]

theorem MS_nonneg {V : Type*} [Fintype V] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (l : V → Fin 11)
    (s : Fin 11 → Bool) : 0 ≤ MS w l s :=
  Finset.sum_nonneg fun v _ => by have := hw v; split_ifs <;> simp [this]

theorem TT_none {V : Type*} [Fintype V] (A : V → V → ℝ) (w : V → ℝ) (l : V → Fin 11) :
    TT A w l (fun _ _ => false) = 0 := by simp [TT]

theorem cross_TT {V : Type*} [Fintype V] (A : V → V → ℝ) (h01 : ∀ u v, A u v = 0 ∨ A u v = 1)
    (f g w : V → ℝ) (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (hfw : ∀ v, f v ≤ w v)
    (hgw : ∀ v, g v ≤ w v) (l : V → Fin 11) (F : Fin 11 → Fin 11 → Bool) :
    ∑ u, ∑ v, A u v * (f u * g v * (if F (l u) (l v) = true then 1 else 0)) ≤ TT A w l F := by
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  have h1 := mul_le_mul (hfw u) (hgw v) (hg v) ((hf u).trans (hfw u))
  rcases h01 u v with h | h <;> rw [h] <;> split_ifs <;> simp [h1]

def laC : Fin 11 → Fin 4 := ![0,1,2, 2,0,1, 2,0,1, 3,3]
def muC : Fin 11 → Fin 4 := ![2,0,1, 0,1,2, 0,1,2, 3,3]

theorem core_bound {V : Type*} [Fintype V] (A : V → V → ℝ) (hs : ∀ u v, A u v = A v u)
    (h01 : ∀ u v, A u v = 0 ∨ A u v = 1) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (l : V → Fin 11) (rk : V → ℕ) (hc : Crown A l rk) :
    ∃ φ : V → ℝ, (∀ v, |φ v| ≤ if (l v).val < 3 then w v else 0) ∧
      (TT A w l tz + EE A φ φ) / 4 ≤ (MS w l (fun a => decide (a.val < 3))) ^ 2 / 44
        + TT A w l tz / 22 := by
  classical
  set c := MS w l (fun a => decide (a.val < 3)) with hcdef
  have hc0 : 0 ≤ c := MS_nonneg w hw l _
  have hk : ∑ v, (if (l v).val < 3 then w v else 0) = c := by simp [hcdef, MS]
  obtain ⟨p, q, hp, hq, hpq, hpm, hrk⟩ := split_rank rk (fun v => if (l v).val < 3 then w v else 0)
    (fun v => by have := hw v; split_ifs <;> simp [this]) (c / 2) (by linarith) (by rw [hk]; linarith)
  have hqm : ∑ v, q v = c / 2 := by
    have : ∑ v, (p v + q v) = c := by rw [Finset.sum_congr rfl fun v _ => hpq v]; exact hk
    rw [Finset.sum_add_distrib, hpm] at this; linarith
  obtain ⟨φ, h1, h2⟩ := balanced A hs h01 (hc.tri hs) p q hp hq (c / 2) hpm hqm
    (fun v => laC (l v)) (fun v => muC (l v))
  have hp0 : ∀ v, p v ≠ 0 → (l v).val < 3 := by
    intro v h
    by_contra h3
    have := hpq v; have := hp v; have := hq v
    simp only [h3, if_false] at *
    apply h; linarith
  have hq0 : ∀ v, q v ≠ 0 → (l v).val < 3 := by
    intro v h
    by_contra h3
    have := hpq v; have := hp v; have := hq v
    simp only [h3, if_false] at *
    apply h; linarith
  have E : (fun v => p v + q v) = fun v => if (l v).val < 3 then w v else 0 := funext hpq
  have hZ : EE A (fun v => p v + q v) (fun v => p v + q v) = TT A w l tz := by
    rw [E]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : (l u).val < 3 <;> by_cases h2 : (l v).val < 3 <;> simp [tz, h1, h2]
  have d1 : ∀ a b : Fin 11, a.val < 3 → b.val < 3 → adjb a b = true → laC a ≠ laC b ∧ muC a ≠ muC b := by
    decide
  have d2 : ∀ a b : Fin 11, a.val < 3 → b.val < 3 → fwd a b = true → laC a = muC b := by
    decide
  have hD : (∑ u, ∑ v, A u v * (p u * p v * (if laC (l u) = laC (l v) then 1 else 0)
            + q u * q v * (if muC (l u) = muC (l v) then (1:ℝ) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases hA : A u v = 0
    · simp [hA]
    have hadj := hc.adj u v hA
    have g1 : p u * p v * (if laC (l u) = laC (l v) then (1:ℝ) else 0) = 0 := by
      by_cases x1 : p u = 0
      · simp [x1]
      by_cases x2 : p v = 0
      · simp [x2]
      rw [if_neg (d1 _ _ (hp0 u x1) (hp0 v x2) hadj).1, mul_zero]
    have g2 : q u * q v * (if muC (l u) = muC (l v) then (1:ℝ) else 0) = 0 := by
      by_cases x1 : q u = 0
      · simp [x1]
      by_cases x2 : q v = 0
      · simp [x2]
      rw [if_neg (d1 _ _ (hq0 u x1) (hq0 v x2) hadj).2, mul_zero]
    rw [g1, g2]; simp
  have hU : (∑ u, ∑ v, A u v * (p u * q v * (if laC (l u) = muC (l v) then (0:ℝ) else 1))) = 0 := by
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases hA : A u v = 0
    · simp [hA]
    by_cases x1 : p u = 0
    · simp [x1]
    by_cases x2 : q v = 0
    · simp [x2]
    have r := hrk u v x1 x2
    have y1 := hp0 u x1
    have y2 := hq0 v x2
    have : fwd (l u) (l v) = true := by
      rcases hc u v hA with ⟨z1, _⟩ | ⟨_, z2⟩
      · exact z1
      · have := z2 y2 y1; omega
    rw [if_pos (d2 _ _ y1 y2 this)]; simp
  rw [hZ, hD, hU] at h2
  refine ⟨φ, fun v => by rw [← hpq v]; exact h1 v, ?_⟩
  linarith

theorem comp1 {V : Type*} [Fintype V] (A : V → V → ℝ) (hs : ∀ u v, A u v = A v u)
    (h01 : ∀ u v, A u v = 0 ∨ A u v = 1) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (l : V → Fin 11) (rk : V → ℕ) (hc : Crown A l rk)
    (H : ∀ φ : V → ℝ, (∀ v, |φ v| ≤ w v) → 4 * (399 / 10000) < EE A w w + EE A φ φ) :
    399 / 10000 < (MS w l (fun a => decide (a.val < 3))) ^ 2 / 44
        + TT A w l tz / 22 + TT A w l tq / 4 := by
  obtain ⟨φ, h1, h2⟩ := core_bound A hs h01 w hw l rk hc
  let sg : Fin 11 → ℤ := ![0,0,0,1,1,1,-1,-1,-1,-1,1]
  let σ : V → ℝ := fun v => w v * (sg (l v) : ℝ)
  have hsg0 : ∀ a : Fin 11, a.val < 3 → sg a = 0 := by decide
  have hsg1 : ∀ a : Fin 11, |sg a| ≤ 1 := by decide
  have hb : ∀ v, |φ v| + |σ v| ≤ w v := by
    intro v
    have e1 := h1 v
    by_cases h3 : (l v).val < 3
    · rw [if_pos h3] at e1
      simp only [σ, hsg0 _ h3]; simpa using e1
    · rw [if_neg h3] at e1
      have : |(sg (l v) : ℝ)| ≤ 1 := by exact_mod_cast hsg1 (l v)
      have e2 : |σ v| ≤ w v := by
        simp only [σ]; rw [abs_mul, abs_of_nonneg (hw v)]
        exact mul_le_of_le_one_right (hw v) this
      linarith
  have c1 := H (fun v => φ v + σ v) (fun v => (abs_add_le _ _).trans (hb v))
  have c2 := H (fun v => φ v - σ v) (fun v => (abs_sub _ _).trans (hb v))
  rw [EE_add A hs φ σ] at c1
  rw [EE_sub A hs φ σ] at c2
  have hσ : EE A σ σ = 0 * TT A w l tz + (-1) * TT A w l tk
      + 0 * TT A w l tq + (-1) * TT A w l tl + (-1) * TT A w l th := by
    rw [← lin_types A w l 0 (-1) 0 (-1) (-1) _ (fun a b => rfl)]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hA : A u v = 0
    · simp [hA]
    have hd : ∀ a b : Fin 11, adjb a b = true → sg a * sg b =
      0 * (if tz a b = true then 1 else 0) + (-1) * (if tk a b = true then 1 else 0)
      + 0 * (if tq a b = true then 1 else 0) + (-1) * (if tl a b = true then 1 else 0)
      + (-1) * (if th a b = true then 1 else 0) := by decide
    have hd' := hd _ _ (hc.adj u v hA)
    have : (sg (l u) : ℝ) * sg (l v) = 0 * (if tz (l u) (l v) = true then 1 else 0) + (-1) * (if tk (l u) (l v) = true then 1 else 0)
      + 0 * (if tq (l u) (l v) = true then 1 else 0) + (-1) * (if tl (l u) (l v) = true then 1 else 0)
      + (-1) * (if th (l u) (l v) = true then 1 else 0) := by exact_mod_cast hd'
    rw [← this]; simp only [σ]; ring
  rw [hσ, EE_eq_types A w l] at c1 c2
  linarith

theorem comp23 {V : Type*} [Fintype V] (A : V → V → ℝ)
    (h01 : ∀ u v, A u v = 0 ∨ A u v = 1) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (l : V → Fin 11) (rk : V → ℕ) (hc : Crown A l rk)
    (H : ∀ φ : V → ℝ, (∀ v, |φ v| ≤ w v) → 4 * (399 / 10000) < EE A w w + EE A φ φ) :
    24 * (399 / 10000) < 4 * TT A w l tz + 4 * TT A w l tk + 0 * TT A w l tq
      + 4 * TT A w l tl + 12 * TT A w l th ∧
    24 * (399 / 10000) < 4 * TT A w l tz + 4 * TT A w l tk + 0 * TT A w l tq
      + 6 * TT A w l tl + 0 * TT A w l th := by
  constructor
  · have h := avg A h01 w hw l rk hc H
      (![![1,-1,-1, -1,1,1, -1,1,1, -1,-1], ![-1,1,-1, 1,-1,1, 1,-1,1, -1,-1],
         ![-1,-1,1, 1,1,-1, 1,1,-1, -1,-1],
         ![1,-1,-1, -1,1,1, -1,1,1, -1,-1], ![-1,1,-1, 1,-1,1, 1,-1,1, -1,-1],
         ![-1,-1,1, 1,1,-1, 1,1,-1, -1,-1]]) (by decide)
      (fun a b => 4 * (if tz a b = true then 1 else 0) + 4 * (if tk a b = true then 1 else 0)
      + 0 * (if tq a b = true then 1 else 0) + 4 * (if tl a b = true then 1 else 0)
      + 12 * (if th a b = true then 1 else 0)) (by decide)
    rw [← lin_types A w l 4 4 0 4 12 _ (fun a b => rfl)]
    push_cast at h
    exact h
  · have h := avg A h01 w hw l rk hc H
      (![![1,-1,-1, -1,1,1, -1,1,1, 1,-1], ![-1,1,-1, 1,-1,1, 1,-1,1, 1,-1],
         ![-1,-1,1, 1,1,-1, 1,1,-1, 1,-1],
         ![1,-1,-1, -1,1,1, -1,1,1, -1,1], ![-1,1,-1, 1,-1,1, 1,-1,1, -1,1],
         ![-1,-1,1, 1,1,-1, 1,1,-1, -1,1]]) (by decide)
      (fun a b => 4 * (if tz a b = true then 1 else 0) + 4 * (if tk a b = true then 1 else 0)
      + 0 * (if tq a b = true then 1 else 0) + 6 * (if tl a b = true then 1 else 0)
      + 0 * (if th a b = true then 1 else 0)) (by decide)
    rw [← lin_types A w l 4 4 0 6 0 _ (fun a b => rfl)]
    push_cast at h
    exact h

theorem fin11 (f : Fin 11 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
    + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_castSucc, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  rfl

def sOut (a : Fin 11) : Bool := decide (3 ≤ a.val)
def sXA (a : Fin 11) : Bool := isX a || isA a
def sYB (a : Fin 11) : Bool := isY a || isB a
def fK1 (a b : Fin 11) : Bool := isA a && isB b && decide (b.val = 6 + (a.val - 3 + 1) % 3)
def fK2 (a b : Fin 11) : Bool := isB a && isA b && decide (b.val = 3 + (a.val - 6 + 1) % 3)

theorem outer_split {V : Type*} [Fintype V] (A : V → V → ℝ) (hs : ∀ u v, A u v = A v u)
    (h01 : ∀ u v, A u v = 0 ∨ A u v = 1) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (ht : ∑ v, w v = 1) (l : V → Fin 11) (rk : V → ℕ) (hc : Crown A l rk)
    (he : EE A w w ≤ 8 / 25)
    (H : ∀ φ : V → ℝ, (∀ v, |φ v| ≤ w v) → 4 * (399 / 10000) < EE A w w + EE A φ φ)
    (p q : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v)
    (hpq : ∀ v, p v + q v = if (l v).val < 3 then w v else 0)
    (hrk : ∀ u v, p u ≠ 0 → q v ≠ 0 → rk u ≤ rk v)
    (hm : ∑ v, p v + MS w l sOut = 1 / 2) (o c : Fin 11) (la : Fin 11 → Fin 4)
    (ho : 3 ≤ o.val)
    (c1 : ∀ a b, adjb a b = true → la a ≠ la b)
    (c3 : ∀ a b, adjb a b = true → (a.val < 3 → b.val < 3 → fwd a b = true) →
      b.val < 3 → la a ≠ muC b → a = o ∧ b = c) :
    289 / 60000 < MS w l (fun a => decide (a = o)) * MS q l (fun a => decide (a = c)) := by
  have h := crown_cmp A hs h01 w hw ht l rk hc he H p q hp hq hpq hrk sOut la muC (by decide) hm
    (fun _ _ => false) (fun a b => decide (a = o) && decide (b = c))
    (fun a b h1 _ _ h4 => absurd h4 (c1 a b h1)) (by decide)
    (fun a b h1 h2 _ h4 h5 => by
      have : b.val < 3 := by simpa [sOut] using h4
      simpa using c3 a b h1 h2 this h5)
  rw [TT_none, zero_div, zero_add] at h
  refine h.trans_le ?_
  have hpo : ∀ v, l v = o → p v = 0 := by
    intro v hv
    have h1 := hpq v
    rw [if_neg (by rw [hv]; omega)] at h1
    have := hp v; have := hq v; linarith
  refine le_trans (le_of_eq ?_) (cross_le A h01 w q hw hq l (fun a => decide (a = o)) (fun a => decide (a = c)))
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hu : l u = o
  · have : sOut o = true := by simpa [sOut] using ho
    have h2 : (!(sOut (l v)) && decide (3 ≤ (l v).val)) = false := by
      simp [sOut]
    simp [hu, this, hpo u hu, h2]
  · simp [hu]

theorem main_false {V : Type*} [Fintype V] (A : V → V → ℝ) (hs : ∀ u v, A u v = A v u)
    (h01 : ∀ u v, A u v = 0 ∨ A u v = 1) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (ht : ∑ v, w v = 1) (l : V → Fin 11) (rk : V → ℕ) (hc : Crown A l rk)
    (he : EE A w w ≤ 8 / 25)
    (H : ∀ φ : V → ℝ, (∀ v, |φ v| ≤ w v) → 4 * (399 / 10000) < EE A w w + EE A φ φ) : False := by
  classical
  have C1 := comp1 A hs h01 w hw l rk hc H
  obtain ⟨C2, C3⟩ := comp23 A h01 w hw l rk hc H
  have E := EE_eq_types A w l
  have nz := TT_nonneg A h01 w hw l tz
  have nk := TT_nonneg A h01 w hw l tk
  set M : Fin 11 → ℝ := fun j => MS w l (fun a => decide (a = j)) with hM
  have hM0 : ∀ j, 0 ≤ M j := fun j => MS_nonneg w hw l _
  have mtot : M 0 + M 1 + M 2 + M 3 + M 4 + M 5 + M 6 + M 7 + M 8 + M 9 + M 10 = 1 := by
    have h := MS_eq w l (fun _ => true)
    have h' : MS w l (fun _ => true) = 1 := by simp [MS, ht]
    rw [h', fin11] at h
    simp only [if_true] at h
    exact h.symm
  have mC : MS w l (fun a => decide (a.val < 3)) = M 0 + M 1 + M 2 := by
    rw [MS_eq, fin11]; simp [hM]
  have mA : MS w l isA = M 3 + M 4 + M 5 := by
    rw [MS_eq, fin11]; simp [hM, isA]
  have mB : MS w l isB = M 6 + M 7 + M 8 := by
    rw [MS_eq, fin11]; simp [hM, isB]
  have mX : MS w l isX = M 9 := rfl
  have mY : MS w l isY = M 10 := rfl
  have mO : MS w l sOut = M 3 + M 4 + M 5 + M 6 + M 7 + M 8 + M 9 + M 10 := by
    rw [MS_eq, fin11]; simp [hM, sOut]
  have mXA : MS w l sXA = M 9 + (M 3 + M 4 + M 5) := by
    rw [MS_eq, fin11]; simp [hM, sXA, isX, isA]; ring
  have mYB : MS w l sYB = M 10 + (M 6 + M 7 + M 8) := by
    rw [MS_eq, fin11]; simp [hM, sYB, isY, isB]; ring
  have hh : TT A w l th ≤ 2 * (M 9 * M 10) := by
    have h := TT_le4 A h01 w hw l th (fun a b => isX a && isY b) (fun a b => isY a && isX b)
      (fun _ _ => false) (fun _ _ => false) (by decide)
    have h1 := cross_le A h01 w w hw hw l isX isY
    have h2 := cross_le A h01 w w hw hw l isY isX
    rw [TT_none] at h
    rw [mX, mY] at h1 h2
    have h1' : TT A w l (fun a b => isX a && isY b) ≤ M 9 * M 10 := h1
    have h2' : TT A w l (fun a b => isY a && isX b) ≤ M 10 * M 9 := h2
    linarith
  have hl : TT A w l tl ≤ 2 * (M 9 * (M 3 + M 4 + M 5) + M 10 * (M 6 + M 7 + M 8)) := by
    have h := TT_le4 A h01 w hw l tl (fun a b => isX a && isA b) (fun a b => isA a && isX b)
      (fun a b => isY a && isB b) (fun a b => isB a && isY b) (by decide)
    have h1 := cross_le A h01 w w hw hw l isX isA
    have h2 := cross_le A h01 w w hw hw l isA isX
    have h3 := cross_le A h01 w w hw hw l isY isB
    have h4 := cross_le A h01 w w hw hw l isB isY
    rw [mX, mA] at h1 h2
    rw [mY, mB] at h3 h4
    have h1' : TT A w l (fun a b => isX a && isA b) ≤ _ := h1
    have h2' : TT A w l (fun a b => isA a && isX b) ≤ _ := h2
    have h3' : TT A w l (fun a b => isY a && isB b) ≤ _ := h3
    have h4' : TT A w l (fun a b => isB a && isY b) ≤ _ := h4
    linarith
  rw [mC] at C1
  have n0 := hM0 0
  have n1 := hM0 1
  have n2 := hM0 2
  have n3 := hM0 3
  have n4 := hM0 4
  have n5 := hM0 5
  have n6 := hM0 6
  have n7 := hM0 7
  have n8 := hM0 8
  have n9 := hM0 9
  have n10 := hM0 10
  rcases le_total (M 0 + M 1 + M 2) (1/2) with hcase | hcase
  · exact fin_big (M 0 + M 1 + M 2) (M 9) (M 10) (M 3 + M 4 + M 5) (M 6 + M 7 + M 8)
      (TT A w l tz / 2) (TT A w l tk / 2) (TT A w l tq / 2) (TT A w l tl / 2) (TT A w l th / 2)
      (by linarith) hcase (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have kn : ∀ v, 0 ≤ if (l v).val < 3 then w v else 0 := fun v => by
    have := hw v; split_ifs <;> simp [this]
  have ksum : ∑ v, (if (l v).val < 3 then w v else 0) = M 0 + M 1 + M 2 := by
    rw [← mC]; simp [MS]
  -- general split producer
  have spl : ∀ τ, 0 ≤ τ → τ ≤ 1/2 → ∃ p q : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∀ v, 0 ≤ q v) ∧
      (∀ v, p v + q v = if (l v).val < 3 then w v else 0) ∧ ∑ v, p v = τ ∧
      ∀ u v, p u ≠ 0 → q v ≠ 0 → rk u ≤ rk v := fun τ h1 h2 =>
    split_rank rk _ kn τ h1 (by rw [ksum]; linarith)
  -- crown bound
  have cross : ∀ (S : Fin 11 → Bool) (p q : V → ℝ), (∀ v, 0 ≤ p v) → (∀ v, 0 ≤ q v) →
      (∀ v, p v + q v = if (l v).val < 3 then w v else 0) → (∀ a : Fin 11, a.val < 3 → S a = false) →
      ∀ F, ∑ u, ∑ v, A u v * ((p u + if S (l u) = true then w u else 0) *
        (q v + if (!S (l v) && decide (3 ≤ (l v).val)) = true then w v else 0) *
        (if F (l u) (l v) = true then 1 else 0)) ≤ TT A w l F := by
    intro S p q hp hq hpq hS F
    refine cross_TT A h01 _ _ w ?_ ?_ ?_ ?_ l F
    · intro v; have := hp v; have := hw v; split_ifs <;> linarith
    · intro v; have := hq v; have := hw v; split_ifs <;> linarith
    · intro v
      have h1 := hpq v; have h2 := hp v; have h3 := hq v; have h4 := hw v
      by_cases h : (l v).val < 3
      · rw [if_pos h] at h1; rw [hS _ h]; simp; linarith
      · rw [if_neg h] at h1; split_ifs <;> linarith
    · intro v
      have h1 := hpq v; have h2 := hp v; have h3 := hq v; have h4 := hw v
      by_cases h : (l v).val < 3
      · have h5 : ¬ 3 ≤ (l v).val := by omega
        rw [if_pos h] at h1; simp [h5]; linarith
      · rw [if_neg h] at h1; split_ifs <;> linarith
  have K1 : 289/60000 < TT A w l fK1 := by
    obtain ⟨p, q, hp, hq, hpq, hpm, hrk⟩ := spl (1/2 - (M 9 + (M 3 + M 4 + M 5))) (by linarith) (by linarith)
    have h := crown_cmp A hs h01 w hw ht l rk hc he H p q hp hq hpq hrk sXA laC muC (by decide)
      (by rw [hpm, mXA]; ring) (fun _ _ => false) fK1 (by decide) (by decide) (by decide)
    rw [TT_none] at h
    have := cross sXA p q hp hq hpq (by decide) fK1
    linarith
  have K2 : 289/60000 < TT A w l fK2 := by
    obtain ⟨p, q, hp, hq, hpq, hpm, hrk⟩ := spl (1/2 - (M 10 + (M 6 + M 7 + M 8))) (by linarith) (by linarith)
    have h := crown_cmp A hs h01 w hw ht l rk hc he H p q hp hq hpq hrk sYB laC muC (by decide)
      (by rw [hpm, mYB]; ring) (fun _ _ => false) fK2 (by decide) (by decide) (by decide)
    rw [TT_none] at h
    have := cross sYB p q hp hq hpq (by decide) fK2
    linarith
  have K3 : 4 * (289/60000) ≤ TT A w l tk := by
    have h := TT_ge4 A h01 w hw l tk fK1 (fun a b => fK1 b a) fK2 (fun a b => fK2 b a) (by decide)
    rw [← TT_flip A hs w l fK1, ← TT_flip A hs w l fK2] at h
    linarith
  obtain ⟨p, q, hp, hq, hpq, hpm, hrk⟩ := spl (1/2 - (M 3 + M 4 + M 5 + M 6 + M 7 + M 8 + M 9 + M 10))
    (by linarith) (by linarith)
  have hm : ∑ v, p v + MS w l sOut = 1 / 2 := by rw [hpm, mO]; ring
  have Hh : 289/60000 < TT A w l th / 2 := by
    have h := crown_cmp A hs h01 w hw ht l rk hc he H p q hp hq hpq hrk sOut
      (![0,1,2, 2,0,1, 2,0,1, 3,3]) muC (by decide) hm th (fun _ _ => false)
      (by decide) (by decide) (by decide)
    simpa using h
  set d : Fin 11 → ℝ := fun j => MS q l (fun a => decide (a = j)) with hd
  have hd0 : ∀ j, 0 ≤ d j := fun j => MS_nonneg q hq l _
  have dsum : d 0 + d 1 + d 2 = 1/2 := by
    have e1 : MS q l (fun a => decide (a.val < 3)) = d 0 + d 1 + d 2 := by
      rw [MS_eq, fin11]; simp [hd]
    have e2 : MS q l (fun a => decide (a.val < 3)) = ∑ v, q v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have h1 := hpq v; have h2 := hp v; have h3 := hq v
      by_cases h : (l v).val < 3
      · simp [h]
      · rw [if_neg h] at h1; simp [h]; linarith
    have e3 : ∑ v, (p v + q v) = M 0 + M 1 + M 2 := by
      rw [Finset.sum_congr rfl fun v _ => hpq v]; exact ksum
    rw [Finset.sum_add_distrib, hpm] at e3
    linarith
  have os := outer_split A hs h01 w hw ht l rk hc he H p q hp hq hpq hrk hm
  have a0 := os 3 0 (![0,1,2, 3,0,1, 2,0,1, 2,3]) (by decide) (by decide) (by decide)
  have a1 := os 4 1 (![0,1,2, 2,3,1, 2,0,1, 0,3]) (by decide) (by decide) (by decide)
  have a2 := os 5 2 (![0,1,2, 2,0,3, 2,0,1, 1,3]) (by decide) (by decide) (by decide)
  have b0 := os 6 0 (![0,1,2, 2,0,1, 3,0,1, 3,2]) (by decide) (by decide) (by decide)
  have b1 := os 7 1 (![0,1,2, 2,0,1, 2,3,1, 3,0]) (by decide) (by decide) (by decide)
  have b2 := os 8 2 (![0,1,2, 2,0,1, 2,0,3, 3,1]) (by decide) (by decide) (by decide)
  have hA := cs3 (M 3) (M 4) (M 5) (d 0) (d 1) (d 2) n3 n4 n5 (hd0 0) (hd0 1) (hd0 2) dsum a0 a1 a2
  have hB := cs3 (M 6) (M 7) (M 8) (d 0) (d 1) (d 2) n6 n7 n8 (hd0 0) (hd0 1) (hd0 2) dsum b0 b1 b2
  exact fin_small (M 0 + M 1 + M 2) (M 9) (M 10) (M 3 + M 4 + M 5) (M 6 + M 7 + M 8)
      (TT A w l tz / 2) (TT A w l tk / 2) (TT A w l tq / 2) (TT A w l tl / 2) (TT A w l th / 2)
      hcase n9 n10 hA hB (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

end Prove2MeErdos23VegaTemplate.Proof_sparse_improvement

open Prove2MeErdos23VegaTemplate.Proof_sparse_improvement

theorem Prove2MeErdos23VegaTemplate.sparse_improvement {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : OrderedCrown G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (ht : (∑ v, w v)=1)
    (he : badMass G w (fun _ => false) ≤ 4/25) :
    ∃ c : V → Bool, badMass G w c ≤ 399/10000 := by
  classical
  obtain ⟨label, rank, hlr⟩ := hG
  let A : V → V → ℝ := fun u v => if G.Adj u v then 1 else 0
  have hA : ∀ u v, (G.Adj u v ∧ A u v = 1) ∨ (¬ G.Adj u v ∧ A u v = 0) := by
    intro u v
    by_cases h : G.Adj u v
    · exact Or.inl ⟨h, by simp [A, h]⟩
    · exact Or.inr ⟨h, by simp [A, h]⟩
  have hs : ∀ u v, A u v = A v u := by
    intro u v; simp only [A, G.adj_comm]
  have h01 : ∀ u v, A u v = 0 ∨ A u v = 1 := by
    intro u v
    rcases hA u v with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have hc : Crown A (fun v => enc (label v)) rank := by
    intro u v h
    have hadj : G.Adj u v := by
      rcases hA u v with h' | h'
      · exact h'.1
      · exact absurd h'.2 h
    rcases hlr u v hadj with h' | h'
    · exact Or.inl (enc_fwd _ _ _ _ h')
    · exact Or.inr (enc_fwd _ _ _ _ h')
  have hE : EE A w w ≤ 8 / 25 := by
    have : badMass G w (fun _ => false) = EE A w w / 2 := by
      unfold badMass EE
      congr 1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : G.Adj u v <;> simp [A, h]
    rw [this] at he; linarith
  by_contra hcon
  push Not at hcon
  refine main_false A hs h01 w hw ht _ rank hc hE fun φ hφ => ?_
  obtain ⟨c, hc'⟩ := rounding G A hA w φ hφ
  have := hcon c
  linarith
