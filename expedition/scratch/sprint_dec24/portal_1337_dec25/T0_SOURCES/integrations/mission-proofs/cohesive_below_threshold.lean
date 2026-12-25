-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MePermanentFace.Proof_cohesive_below_threshold.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MePermanentFace

open Prove2MePermanentFace

open scoped BigOperators

namespace Prove2MePermanentFace.Proof_cohesive_below_threshold

def pc {N : ℕ} (C : Fin N → Fin N → ℝ) : ℝ := ∑ σ : Equiv.Perm (Fin N), ∏ i, C i (σ i)

lemma pc_perm {N : ℕ} (C : Fin N → Fin N → ℝ) (τ : Equiv.Perm (Fin N)) :
    pc (fun i => C (τ i)) = pc C := by
  unfold pc
  rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp]
  exact Equiv.prod_comp τ (fun i => C i (σ i))

lemma pc_cons {N : ℕ} (u : Fin (N+1) → ℝ) (R : Fin N → Fin (N+1) → ℝ) :
    pc (Fin.cons u R) = ∑ p, u p * pc (fun i j => R i (Equiv.swap 0 p j.succ)) := by
  unfold pc
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fin.prod_univ_succ]
  simp

lemma pc_swap01 {N : ℕ} (u v : Fin (N+2) → ℝ) (R : Fin N → Fin (N+2) → ℝ) :
    pc (Fin.cons u (Fin.cons v R : Fin (N+1) → _)) = pc (Fin.cons v (Fin.cons u R : Fin (N+1) → _)) := by
  rw [← pc_perm (Fin.cons u (Fin.cons v R : Fin (N+1) → _)) (Equiv.swap 0 1)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · rw [Equiv.swap_apply_left]; rfl
  · rw [show (Fin.succ (0 : Fin (N+1))) = 1 from rfl, Equiv.swap_apply_right]; rfl
  · rw [Equiv.swap_apply_of_ne_of_ne]
    · rfl
    · exact Fin.succ_ne_zero _
    · intro h; exact Fin.succ_ne_zero i (Fin.succ_injective _ h)

lemma pc_pos {N : ℕ} (C : Fin N → Fin N → ℝ) (h : ∀ i j, 0 < C i j) : 0 < pc C :=
  Finset.sum_pos (fun _ _ => Finset.prod_pos fun _ _ => h _ _) ⟨1, Finset.mem_univ _⟩

lemma lorentz {N : ℕ} (M : Fin N → Fin N → ℝ) (symm : ∀ i j, M i j = M j i)
    (hpos : ∀ i j, i ≠ j → 0 < M i j) (hnn : ∀ i j, 0 ≤ M i j) (c g : Fin N → ℝ) (hc : ∀ i, 0 < c i)
    (hg : ∀ i, 0 < g i) (hgc : ∀ i, ∑ j, M i j * c j = g i)
    (h : ∀ u : Fin N → ℝ, ∑ i, u i * ∑ j, M i j * u j ≤ ∑ i, c i * (∑ j, M i j * u j)^2 / g i)
    (u : Fin N → ℝ) (hu : ∑ i, u i * g i = 0) : ∑ i, u i * ∑ j, M i j * u j ≤ 0 := by
  classical
  set s : Fin N → ℝ := fun i => √(c i / g i) with hs
  have sp : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (div_pos (hc i) (hg i))
  have s2 : ∀ i, s i * s i = c i / g i := fun i => Real.mul_self_sqrt (div_pos (hc i) (hg i)).le
  let K : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => s i * M i j * s j
  have hK : K.IsHermitian := by
    ext i j
    simp only [K, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [symm i j]; ring
  have key : ∀ k, hK.eigenvalues k * (∑ i, hK.eigenvectorBasis k i * (u i / s i))^2 ≤ 0 := by
    intro k
    set l := hK.eigenvalues k
    set v : Fin N → ℝ := (hK.eigenvectorBasis k).ofLp with hv
    have e1 : ∀ i, ∑ j, M i j * (s j * v j) = l * (s i * v i) * g i / c i := by
      intro i
      have := congrFun (hK.mulVec_eigenvectorBasis k) i
      simp only [Matrix.mulVec, dotProduct, K, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at this
      have h3 : s i * ∑ j, M i j * (s j * v j) = l * v i := by
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h4 : g i / c i = 1 / (s i * s i) := by rw [s2]; simp
      rw [mul_div_assoc, h4]
      have h9 := (sp i).ne'
      have h8 : ∑ j, M i j * (s j * v j) = l * v i / s i := by
        rw [eq_div_iff h9, mul_comm, h3]
      rw [h8]
      field_simp
    set y : Fin N → ℝ := fun i => s i * v i with hy
    have e1' : ∀ i, ∑ j, M i j * y j = l * y i * g i / c i := e1
    by_cases hl : l ≤ 0
    · exact mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg _)
    push Not at hl
    set W := ∑ i, y i ^ 2 * g i / c i with hW
    have h1 : ∑ i, y i * ∑ j, M i j * y j = l * W := by
      rw [hW, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [e1']; ring
    have h2 : l * W ≤ l^2 * W := by
      rw [← h1]
      refine (h y).trans (le_of_eq ?_)
      rw [hW, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e1']
      have := (hc i).ne'
      have := (hg i).ne'
      field_simp
    have hWn : 0 ≤ W := Finset.sum_nonneg fun i _ => by
      have := hc i
      have := hg i
      positivity
    have h5 : ∑ i, ∑ j, M i j * c i * c j * (y i / c i - y j / c j)^2 = 2 * W - 2 * (l * W) := by
      have t : ∀ i j, M i j * c i * c j * (y i / c i - y j / c j)^2 =
          y i ^2 / c i * (M i j * c j) + y j ^ 2 / c j * (M j i * c i) - 2 * (y i * (M i j * y j)) := by
        intro i j
        rw [symm j i]
        have := (hc i).ne'
        have := (hc j).ne'
        field_simp
        ring
      simp only [t, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => y j ^ 2 / c j * (M j i * c i))]
      simp only [← Finset.mul_sum, hgc, h1]
      rw [hW]
      have : ∀ i, y i ^ 2 / c i * g i = y i ^ 2 * g i / c i := fun i => by ring
      simp only [this]; ring
    have h6 : 2 * W - 2 * (l * W) ≤ 0 := by
      have : 0 ≤ (l * W) * (l - 1) := by nlinarith
      rcases hWn.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have := nonneg_of_mul_nonneg_right this (by positivity)
        nlinarith
    have tn : ∀ i j, 0 ≤ M i j * c i * c j * (y i / c i - y j / c j)^2 := fun i j => by
      have := hnn i j
      have := (hc i).le
      have := (hc j).le
      positivity
    have h7 : ∀ i j, y i / c i = y j / c j := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      have a1 : ∑ i, ∑ j, M i j * c i * c j * (y i / c i - y j / c j)^2 = 0 :=
        le_antisymm (h5 ▸ h6) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => tn i j)
      have a2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => tn i j)).1 a1 i (Finset.mem_univ _)
      have a3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => tn i j)).1 a2 j (Finset.mem_univ _)
      have a4 : 0 < M i j * c i * c j := mul_pos (mul_pos (hpos i j hij) (hc i)) (hc j)
      have a5 := (mul_eq_zero.1 a3).resolve_left a4.ne'
      have := pow_eq_zero_iff (two_ne_zero) |>.1 a5
      linarith
    have h8 : ∑ i, v i * (u i / s i) = 0 := by
      rcases isEmpty_or_nonempty (Fin N) with he | ⟨⟨i0⟩⟩
      · simp
      have : ∀ i, v i * (u i / s i) = (y i0 / c i0) * (u i * g i) := by
        intro i
        rw [h7 i0 i]
        have h4 : g i / c i = 1 / (s i * s i) := by rw [s2]; simp
        have : y i / c i * (u i * g i) = y i * u i * (g i / c i) := by ring
        rw [this, h4, hy]
        have := (sp i).ne'
        field_simp
      simp only [this, ← Finset.mul_sum, hu, mul_zero]
    rw [h8]; simp
  let z : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i => u i / s i)
  let z' : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (K.mulVec (fun i => u i / s i))
  have f1 := (hK.eigenvectorBasis).sum_inner_mul_inner z z'
  have f2 : inner ℝ z z' = ∑ i, u i * ∑ j, M i j * u j := by
    simp only [z, z', PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, K, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (sp i).ne'
    have := (sp j).ne'
    field_simp
  have f3 : ∀ k, inner ℝ z (hK.eigenvectorBasis k) = ∑ i, hK.eigenvectorBasis k i * (u i / s i) := by
    intro k
    simp only [z, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have f4 : ∀ k, inner ℝ (hK.eigenvectorBasis k) z' = hK.eigenvalues k * ∑ i, hK.eigenvectorBasis k i * (u i / s i) := by
    intro k
    simp only [z', PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have := hK.mulVec_eigenvectorBasis k
    have t : ∑ i, (K.mulVec (fun i => u i / s i)) i * hK.eigenvectorBasis k i
        = dotProduct (K.mulVec (fun i => u i / s i)) (hK.eigenvectorBasis k).ofLp := rfl
    rw [t, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hKt : K.transpose = K := by
      have := hK.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [hKt, this, smul_dotProduct]; rfl
  rw [← f2, ← f1]
  refine Finset.sum_nonpos fun k _ => ?_
  rw [f3, f4]
  have := key k
  nlinarith


def pq {k : ℕ} (u v : Fin (k+2) → ℝ) (R : Fin k → Fin (k+2) → ℝ) : ℝ :=
  pc (Fin.cons u (Fin.cons v R : Fin (k+1) → _))

lemma pq_symm {k : ℕ} (u v : Fin (k+2) → ℝ) (R : Fin k → Fin (k+2) → ℝ) : pq u v R = pq v u R :=
  pc_swap01 u v R

lemma pq_E1 {k : ℕ} (u v c : Fin (k+3) → ℝ) (R : Fin k → Fin (k+3) → ℝ) :
    pq u v (Fin.cons c R : Fin (k+1) → _) = ∑ i, u i * pq (fun p => v (Equiv.swap 0 i p.succ))
      (fun p => c (Equiv.swap 0 i p.succ)) (fun a p => R a (Equiv.swap 0 i p.succ)) := by
  unfold pq
  rw [pc_cons]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext a
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a <;> rfl

lemma pq_E2 {k : ℕ} (u v c : Fin (k+3) → ℝ) (R : Fin k → Fin (k+3) → ℝ) :
    pq u v (Fin.cons c R : Fin (k+1) → _) = ∑ i, c i * pq (fun p => u (Equiv.swap 0 i p.succ))
      (fun p => v (Equiv.swap 0 i p.succ)) (fun a p => R a (Equiv.swap 0 i p.succ)) := by
  rw [← pq_E1, pq_symm c u, pq_E1, pq_E1]
  exact Finset.sum_congr rfl fun i _ => by rw [pq_symm]

lemma AF_pos : ∀ (k : ℕ) (R : Fin k → Fin (k+2) → ℝ) (u v : Fin (k+2) → ℝ), (∀ i j, 0 < R i j) →
    (∀ i, 0 < v i) → pq u u R * pq v v R ≤ pq u v R ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro R u v _ _
    have : ∀ u v : Fin 2 → ℝ, pq u v R = u 0 * v 1 + u 1 * v 0 := by
      intro u v
      unfold pq
      rw [pc_cons]
      simp [Fin.sum_univ_two, pc, Fin.cons]
    rw [this, this, this]
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  | succ k ih =>
    intro R0 u v hR hv
    obtain ⟨c, R, rfl⟩ : ∃ c R, R0 = (Fin.cons c R : Fin (k+1) → _) :=
      ⟨R0 0, Fin.tail R0, (Fin.cons_self_tail R0).symm⟩
    have hc : ∀ i, 0 < c i := fun i => hR 0 i
    have hR' : ∀ a i, 0 < R a i := fun a i => hR a.succ i
    set e : Fin (k+3) → Fin (k+3) → ℝ := fun i p => if p = i then 1 else 0 with he
    set h : Fin (k+3) → (Fin (k+3) → ℝ) → ℝ := fun i v => pq (fun p => v (Equiv.swap 0 i p.succ))
      (fun p => c (Equiv.swap 0 i p.succ)) (fun a p => R a (Equiv.swap 0 i p.succ)) with hh
    set M : Fin (k+3) → Fin (k+3) → ℝ := fun i j => pq (e i) (e j) (Fin.cons c R : Fin (k+1) → _) with hM
    have hMe : ∀ i j, M i j = h i (e j) := by
      intro i j
      simp only [hM]
      rw [pq_E1]
      simp [he, hh]
    have hlin : ∀ i v, h i v = ∑ j, M i j * v j := by
      intro i v
      simp only [hMe]
      simp only [hh, pq]
      simp only [pc_cons (N := k+1), Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [he]
      ring
    have hB : ∀ u v, pq u v (Fin.cons c R : Fin (k+1) → _) = ∑ i, u i * ∑ j, M i j * v j := by
      intro u v
      rw [pq_E1]
      exact Finset.sum_congr rfl fun i _ => by rw [← hlin]
    have hpp : ∀ i p, 0 < pc (fun a j => (Fin.cons (fun p => c (Equiv.swap 0 i p.succ)) (fun a p => R a (Equiv.swap 0 i p.succ)) : Fin (k+1) → Fin (k+2) → ℝ) a (Equiv.swap 0 p j.succ)) := by
      intro i p
      apply pc_pos
      intro a j
      refine Fin.cases ?_ (fun a => ?_) a
      · exact hc _
      · exact hR' _ _
    have hMs : ∀ i j, M i j = ∑ p : Fin (k+2), e j (Equiv.swap 0 i p.succ) * pc (fun a j => (Fin.cons (fun p => c (Equiv.swap 0 i p.succ)) (fun a p => R a (Equiv.swap 0 i p.succ)) : Fin (k+1) → Fin (k+2) → ℝ) a (Equiv.swap 0 p j.succ)) := by
      intro i j
      rw [hMe]; simp only [hh, pq]; rw [pc_cons]
    have een : ∀ i j, 0 ≤ e i j := fun i j => by simp only [he]; split_ifs <;> norm_num
    have hnn : ∀ i j, 0 ≤ M i j := fun i j => by
      rw [hMs]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (een _ _) (hpp i p).le
    have hpos : ∀ i j, i ≠ j → 0 < M i j := fun i j hij => by
      rw [hMs]
      obtain ⟨p, hp⟩ : ∃ p : Fin (k+2), p.succ = Equiv.swap 0 i j := by
        apply Fin.exists_succ_eq.2
        intro h0
        have := congrArg (Equiv.swap 0 i) h0
        simp at this
        exact hij this.symm
      refine Finset.sum_pos' (fun p _ => mul_nonneg (een _ _) (hpp i p).le) ⟨p, Finset.mem_univ _, ?_⟩
      apply mul_pos _ (hpp i p)
      rw [hp]; simp [he]
    have hg : ∀ i, 0 < h i c := fun i => by
      apply pc_pos
      intro a j
      refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
      · exact hc _
      · exact hc _
      · exact hR' _ _
    have hQ : ∀ u : Fin (k+3) → ℝ, ∑ i, u i * ∑ j, M i j * u j ≤ ∑ i, c i * (∑ j, M i j * u j)^2 / h i c := by
      intro u
      rw [← hB, pq_E2]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hc i).le
      rw [le_div_iff₀ (hg i), ← hlin]
      exact ih _ _ _ (fun _ _ => hR' _ _) (fun _ => hc _)
    have hL := lorentz M (fun i j => pq_symm _ _ _) hpos hnn c (fun i => h i c) hc hg (fun i => (hlin i c).symm) hQ
    have hVp : 0 < ∑ i, v i * h i c := Finset.sum_pos (fun i _ => mul_pos (hv i) (hg i)) ⟨0, Finset.mem_univ _⟩
    set t := (∑ i, u i * h i c) / ∑ i, v i * h i c with ht
    have h1 := hL (fun i => u i - t * v i) (by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [ht]; field_simp; simp)
    have h2 : ∑ i, (u i - t * v i) * ∑ j, M i j * (u j - t * v j) = pq u u (Fin.cons c R : Fin (k+1) → _)
       - 2 * t * pq u v (Fin.cons c R : Fin (k+1) → _) + t^2 * pq v v (Fin.cons c R : Fin (k+1) → _) := by
      have : pq u v (Fin.cons c R : Fin (k+1) → _) * 2 = pq u v (Fin.cons c R : Fin (k+1) → _) + pq v u (Fin.cons c R : Fin (k+1) → _) := by
        rw [pq_symm v u]; ring
      rw [show 2 * t * pq u v (Fin.cons c R : Fin (k+1) → _) = t * (pq u v (Fin.cons c R : Fin (k+1) → _) * 2) by ring, this]
      simp only [hB]
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h2] at h1
    have hC : 0 < pq v v (Fin.cons c R : Fin (k+1) → _) := by
      apply pc_pos
      intro a j
      refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
      · exact hv _
      · exact hv _
      · exact hR _ _
    nlinarith [mul_le_mul_of_nonneg_right h1 hC.le, sq_nonneg (pq u v (Fin.cons c R : Fin (k+1) → _) - t * pq v v (Fin.cons c R : Fin (k+1) → _))]

lemma AF {N : ℕ} (C : Fin N → Fin N → ℝ) (hC : ∀ i j, 0 ≤ C i j) (a b : Fin N) (hab : a ≠ b) :
    pc (Function.update C b (C a)) * pc (Function.update C a (C b)) ≤ pc C ^ 2 := by
  have pos : ∀ C : Fin N → Fin N → ℝ, (∀ i j, 0 < C i j) →
      pc (Function.update C b (C a)) * pc (Function.update C a (C b)) ≤ pc C ^ 2 := by
    intro C hC
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := by
      have := a.2
      have := b.2
      have : a.val ≠ b.val := fun h => hab (Fin.ext h)
      exact ⟨N - 2, by omega⟩
    obtain ⟨τ, h0, h1⟩ : ∃ τ : Equiv.Perm (Fin (k+2)), τ 0 = a ∧ τ 1 = b := by
      refine ⟨Equiv.swap 0 a |>.trans (Equiv.swap (Equiv.swap 0 a 1) b), ?_, ?_⟩
      · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
        apply Equiv.swap_apply_of_ne_of_ne _ hab
        intro h
        have := congrArg (Equiv.swap 0 a) h
        simp at this
      · simp
    have key : ∀ D : Fin (k+2) → Fin (k+2) → ℝ, (∀ i, i ≠ a → i ≠ b → D i = C i) →
        pc D = pq (D a) (D b) (fun i => C (τ i.succ.succ)) := by
      intro D hD
      rw [← pc_perm D τ]
      unfold pq
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · rw [h0]; rfl
      · rw [show (Fin.succ (0 : Fin (k+1))) = 1 from rfl, h1]; rfl
      · rw [hD]
        · rfl
        · rw [← h0]; intro h; exact Fin.succ_ne_zero _ (τ.injective h)
        · rw [← h1]; intro h
          exact Fin.succ_ne_zero _ (Fin.succ_injective _ (τ.injective h))
    rw [key C (fun _ _ _ => rfl), key _ (fun i h1 h2 => Function.update_of_ne h2 _ _),
      key _ (fun i h1 h2 => Function.update_of_ne h1 _ _)]
    simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm]
    exact AF_pos k _ _ _ (fun _ _ => hC _ _) (fun _ => hC _ _)
  let D : ℝ → Fin N → Fin N → ℝ := fun ε i j => C i j + ε
  have cont : ∀ x y : Fin N, Continuous fun ε => pc (Function.update (D ε) x (D ε y)) := by
    intro x y
    unfold pc
    refine continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun i _ => ?_
    by_cases h : i = x
    · subst h; simp only [Function.update_self, D]; fun_prop
    · simp only [Function.update_of_ne h, D]; fun_prop
  have cont2 : Continuous fun ε => pc (D ε) := by
    have := cont a a
    simpa using this
  have hD0 : D 0 = C := by funext i j; simp [D]
  have t1 := ((cont b a).mul (cont a b)).continuousWithinAt (s := Set.Ioi 0) (x := 0)
  have t2 := (cont2.pow 2).continuousWithinAt (s := Set.Ioi 0) (x := 0)
  have := le_of_tendsto_of_tendsto t1 t2 (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact pos (D ε) (fun i j => add_pos_of_nonneg_of_pos (hC i j) hε))
  simpa [hD0] using this

noncomputable def Mn {N : ℕ} (C : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  ∑ σ : Equiv.Perm (Fin N), (if σ i = j then 1 else 0) * ∏ k ∈ Finset.univ.erase i, C k (σ k)

lemma pc_update {N : ℕ} (C : Fin N → Fin N → ℝ) (i : Fin N) (u : Fin N → ℝ) :
    pc (Function.update C i u) = ∑ j, u j * Mn C i j := by
  unfold pc Mn
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

lemma pc_row {N : ℕ} (C : Fin N → Fin N → ℝ) (i : Fin N) : ∑ j, C i j * Mn C i j = pc C := by
  rw [← pc_update, Function.update_eq_self]

lemma pc_col {N : ℕ} (C : Fin N → Fin N → ℝ) (j : Fin N) : ∑ i, C i j * Mn C i j = pc C := by
  unfold pc Mn
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp only [Equiv.apply_symm_apply, if_true, one_mul]
    rw [← Finset.mul_prod_erase _ (fun k => C k (σ k)) (Finset.mem_univ (σ.symm j))]
    simp
  · intro b _ hb
    rw [if_neg]; · simp
    intro h; apply hb; rw [← h]; simp
  · simp

lemma pc_deriv {N : ℕ} (C H : Fin N → Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => pc (fun i j => C i j + t * H i j)) (∑ i, ∑ j, H i j * Mn C i j) 0 := by
  have h1 : ∀ σ : Equiv.Perm (Fin N), HasDerivAt (fun t : ℝ => ∏ i, (C i (σ i) + t * H i (σ i)))
      (∑ i, (∏ k ∈ Finset.univ.erase i, C k (σ k)) * H i (σ i)) 0 := by
    intro σ
    have := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i (t : ℝ) => C i (σ i) + t * H i (σ i))
      (f' := fun i => H i (σ i)) (x := 0) (fun i _ => by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (H i (σ i))).const_add (C i (σ i)))
    simpa using this
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => h1 σ)
  refine h2.congr_deriv ?_
  symm
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Mn
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [mul_comm]

def GG {N : ℕ} (Q : Fin N → Fin N → Prop) (C : Fin N → Fin N → ℝ) : Prop :=
  (∀ i j, 0 ≤ C i j) ∧ (∀ i, ∑ j, C i j = 1) ∧ (∀ j, ∑ i, C i j = 1) ∧ ∀ i j, ¬ Q i j → C i j = 0

lemma FO {N : ℕ} (Q : Fin N → Fin N → Prop) (C H : Fin N → Fin N → ℝ)
    (hmin : ∀ B, GG Q B → pc C ≤ pc B) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ t, 0 < t → t < δ → GG Q (fun i j => C i j + t * H i j)) :
    0 ≤ ∑ i, ∑ j, H i j * Mn C i j := by
  have := (pc_deriv C H).tendsto_slope_zero_right
  refine ge_of_tendsto this ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have := hmin _ (h t ht.1 ht.2)
  simp only [zero_add, zero_mul, add_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 ht.1.le) (sub_nonneg.2 this)

lemma Mn_nonneg {N : ℕ} (C : Fin N → Fin N → ℝ) (h : ∀ i j, 0 ≤ C i j) (i j) : 0 ≤ Mn C i j :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num) (Finset.prod_nonneg fun _ _ => h _ _)

lemma Mn_pos {N : ℕ} (C : Fin N → Fin N → ℝ) (h : ∀ i j, 0 ≤ C i j) (i j) (hM : 0 < Mn C i j) :
    ∃ σ : Equiv.Perm (Fin N), σ i = j ∧ ∀ k, k ≠ i → 0 < C k (σ k) := by
  by_contra hc
  push Not at hc
  apply hM.ne'
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases hs : σ i = j
  · obtain ⟨k, hk, h0⟩ := hc σ hs
    rw [Finset.prod_eq_zero (f := fun k => C k (σ k)) (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) (le_antisymm h0 (h _ _)), mul_zero]
  · rw [if_neg hs, zero_mul]

lemma pc_posDS {N : ℕ} (Q) (C : Fin N → Fin N → ℝ) (h : GG Q C) : 0 < pc C := by
  obtain ⟨w, hw, hs, he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
    (M := Matrix.of C) (mem_doublyStochastic_iff_sum.2 ⟨h.1, h.2.1, h.2.2.1⟩)
  obtain ⟨σ, hσ⟩ : ∃ σ, 0 < w σ := by
    by_contra hc
    push Not at hc
    have := Finset.sum_nonpos (fun σ (_ : σ ∈ Finset.univ) => hc σ)
    linarith
  refine Finset.sum_pos' (fun σ _ => Finset.prod_nonneg fun i _ => h.1 _ _) ⟨σ, Finset.mem_univ _, ?_⟩
  refine Finset.prod_pos fun i _ => ?_
  have := congrFun (congrFun he i) (σ i)
  rw [Matrix.of_apply] at this
  rw [← this, Matrix.sum_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun τ => (w τ • Equiv.Perm.permMatrix ℝ τ) i (σ i)) (fun τ _ => ?_) (Finset.mem_univ σ))
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hσ]
  · simp only [Matrix.smul_apply, smul_eq_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    exact mul_nonneg (hw _) (by split_ifs <;> norm_num)

lemma KKT1 {N : ℕ} (Q) (C : Fin N → Fin N → ℝ) (h : GG Q C) (hmin : ∀ B, GG Q B → pc C ≤ pc B)
    (i j) (hij : 0 < C i j) : Mn C i j = pc C := by
  set P := pc C
  set S := ∑ i, ∑ j, |Mn C i j - P|
  have hS : ∀ i j, |Mn C i j - P| ≤ S := fun i j =>
    (Finset.single_le_sum (f := fun j => |Mn C i j - P|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |Mn C i j - P|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS i j)
  have r : ∀ i, ∑ j, C i j * (Mn C i j - P) = 0 := fun i => by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pc_row, h.2.1]; simp [P]
  have r' : ∀ j, ∑ i, C i j * (Mn C i j - P) = 0 := fun i => by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pc_col, h.2.2.1]; simp [P]
  have := FO Q C (fun i j => -(C i j * (Mn C i j - P))) hmin (1/(1+S)) (by positivity) (by
    intro t ht ht2
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, fun i j hq => ?_⟩
    · have h1 := (abs_le.1 (hS i j)).2
      have h2 : t * (1+S) < 1 := by rwa [lt_div_iff₀ (by positivity)] at ht2
      have : 0 ≤ C i j * (1 - t * (Mn C i j - P)) := mul_nonneg (h.1 _ _) (by nlinarith)
      nlinarith
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib, r, h.2.1]; simp
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib, r', h.2.2.1]; simp
    · beta_reduce; rw [h.2.2.2 i j hq]; simp)
  have e : ∑ i, ∑ j, C i j * (Mn C i j - P)^2 ≤ 0 := by
    have : ∑ i, ∑ j, C i j * (Mn C i j - P)^2 = - ∑ i, ∑ j, -(C i j * (Mn C i j - P)) * Mn C i j - P * ∑ i, ∑ j, C i j * (Mn C i j - P) := by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]; simp only [r]; simp only [Finset.sum_const_zero, mul_zero]; linarith
  have n : ∀ i j, 0 ≤ C i j * (Mn C i j - P)^2 := fun i j => mul_nonneg (h.1 _ _) (sq_nonneg _)
  have a1 := le_antisymm e (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => n i j)
  have a2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => n i j)).1 a1 i (Finset.mem_univ _)
  have a3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => n i j)).1 a2 j (Finset.mem_univ _)
  have := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 a3).resolve_left hij.ne')
  linarith

lemma KKTperm {N : ℕ} (Q) (C : Fin N → Fin N → ℝ) (h : GG Q C) (hmin : ∀ B, GG Q B → pc C ≤ pc B)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, Q i (σ i)) : 0 ≤ ∑ i, (Mn C i (σ i) - pc C) := by
  have := FO Q C (fun i j => (if σ i = j then 1 else 0) - C i j) hmin 1 one_pos (by
    intro t ht ht2
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, fun i j hq => ?_⟩
    · have := h.1 i j
      beta_reduce; split_ifs <;> nlinarith
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h.2.1]
    · have : ∀ i, σ i = j ↔ i = σ.symm j := fun i => by rw [Equiv.eq_symm_apply]
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h.2.2.1, this]
    · beta_reduce; rw [h.2.2.2 i j hq, if_neg (fun e : σ i = j => hq (e ▸ hσ i))]; simp)
  simp only [sub_mul, Finset.sum_sub_distrib, pc_row] at this
  simp only [Finset.sum_sub_distrib]
  simpa using this

lemma KKT2 {N : ℕ} (Q) (C : Fin N → Fin N → ℝ) (h : GG Q C) (hmin : ∀ B, GG Q B → pc C ≤ pc B)
    (hd : ∀ i, Q i i) (l : Fin N) (hl : ∀ i, Q i l ∧ Q l i) (p q) (hpq : Q p q) : pc C ≤ Mn C p q := by
  classical
  have hP := pc_posDS Q C h
  have k1 := KKT1 Q C h hmin
  have hQ : ∀ i j, 0 < C i j → Q i j := fun i j hc => by
    by_contra hq; rw [h.2.2.2 i j hq] at hc; exact lt_irrefl _ hc
  rcases (Mn_nonneg C h.1 p q).eq_or_lt with h0 | h0
  swap
  · obtain ⟨σ, hs, hk⟩ := Mn_pos C h.1 p q h0
    have := KKTperm Q C h hmin σ (fun i => by
      by_cases hi : i = p
      · rw [hi, hs]; exact hpq
      · exact hQ _ _ (hk i hi))
    rw [Finset.sum_eq_single p] at this
    · rw [hs] at this; linarith
    · intro b _ hb; rw [k1 _ _ (hk b hb)]; simp
    · simp
  exfalso
  let U : Fin N → Finset (Fin N) := fun i => Finset.univ.filter fun j => Q i j ∧ Mn C i j ≤ pc C
  let t : Fin N → Finset (Fin N) := fun i => if i = p then {q} else (U i).erase q
  by_cases H : ∀ s : Finset (Fin N), s.card ≤ (s.biUnion t).card
  · obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 H
    let σ : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
    have hs : ∀ i, σ i = f i := fun _ => rfl
    have hp : f p = q := by have := hft p; simpa [t] using this
    have hU : ∀ i, Q i (f i) ∧ Mn C i (f i) ≤ pc C := by
      intro i
      by_cases hi : i = p
      · rw [hi, hp, ← h0]; exact ⟨hpq, hP.le⟩
      · have := hft i
        simp only [t, if_neg hi, U, Finset.mem_erase, Finset.mem_filter] at this
        exact this.2.2
    have h1 := KKTperm Q C h hmin σ (fun i => (hU i).1)
    have h2 : ∑ i, (Mn C i (σ i) - pc C) < 0 := by
      refine Finset.sum_neg' (fun i _ => sub_nonpos.2 (hU i).2) ⟨p, Finset.mem_univ _, ?_⟩
      rw [hs, hp, ← h0]; linarith
    linarith
  push Not at H
  obtain ⟨s, hs⟩ := H
  let R := s.erase p
  let T := R.biUnion U
  have hTR : T.card ≤ R.card ∧ 0 < R.card := by
    have sub : T ⊆ insert q (s.biUnion t) := by
      intro j hj
      obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.1 hj
      by_cases hjq : j = q
      · rw [hjq]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_of_mem_erase hi, ?_⟩)
        simp only [t, if_neg (Finset.ne_of_mem_erase hi)]
        exact Finset.mem_erase.2 ⟨hjq, hj⟩
    have c1 := Finset.card_le_card sub
    by_cases hp : p ∈ s
    · have hq : q ∈ s.biUnion t := Finset.mem_biUnion.2 ⟨p, hp, by simp [t]⟩
      rw [Finset.insert_eq_of_mem hq] at c1
      have := Finset.card_erase_of_mem hp
      have := Finset.card_pos.2 ⟨q, hq⟩
      change _ ≤ (s.erase p).card ∧ 0 < (s.erase p).card
      omega
    · have c2 := Finset.card_insert_le q (s.biUnion t)
      have : R = s := Finset.erase_eq_of_notMem hp
      rw [this]; omega
  have hUm : ∀ i j, 0 < C i j → j ∈ U i := fun i j hc => by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hQ i j hc, (k1 i j hc).le⟩
  have hrow : ∀ i ∈ R, ∑ j ∈ T, C i j = 1 := by
    intro i hi
    rw [← h.2.1 i]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    by_contra hc
    exact hj (Finset.mem_biUnion.2 ⟨i, hi, hUm i j (lt_of_le_of_ne (h.1 _ _) (Ne.symm hc))⟩)
  have hmass : ∑ j ∈ T, ∑ i ∈ R, C i j = R.card := by
    rw [Finset.sum_comm, Finset.sum_congr rfl hrow]; simp
  have hcolle : ∀ j ∈ T, ∑ i ∈ R, C i j ≤ 1 := fun j _ => by
    rw [← h.2.2.1 j]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => h.1 _ _
  have hcard : R.card = T.card := by
    refine le_antisymm ?_ hTR.1
    have := Finset.sum_le_sum hcolle
    rw [hmass] at this
    simpa using this
  have hz : ∀ j ∈ T, ∀ i, i ∉ R → C i j = 0 := by
    intro j hj i hi
    have e : ∑ i ∈ R, C i j = 1 := by
      refine (Finset.sum_eq_sum_iff_of_le hcolle).1 ?_ j hj
      rw [hmass, hcard]; simp
    have : ∑ i ∈ insert i R, C i j ≤ 1 := by
      rw [← h.2.2.1 j]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => h.1 _ _
    rw [Finset.sum_insert hi, e] at this
    linarith [h.1 i j]
  have hno : ∀ i ∈ R, ∀ j, j ∉ T → ¬ Q i j := by
    intro i hi j hj hq
    have hM : 0 < Mn C i j := by
      by_contra hM
      exact hj (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq, by linarith⟩⟩)
    obtain ⟨σ, hs, hk⟩ := Mn_pos C h.1 i j hM
    have c1 : (insert i Rᶜ).card ≤ Tᶜ.card := by
      refine Finset.card_le_card_of_injOn σ ?_ σ.injective.injOn
      intro k hk'
      have hk' := Finset.mem_insert.1 (Finset.mem_coe.1 hk')
      refine Finset.mem_coe.2 (Finset.mem_compl.2 ?_)
      by_cases hki : k = i
      · rw [hki, hs]; exact hj
      · intro hT
        have := hz _ hT k (Finset.mem_compl.1 (hk'.resolve_left hki))
        have := hk k hki
        linarith
    rw [Finset.card_insert_of_notMem (by simpa using hi), Finset.card_compl, Finset.card_compl, hcard] at c1
    omega
  have hRT : R = T := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) hTR.1
    by_contra hc; exact hno i hi i hc (hd i)
  have hpR : p ∉ R := by simp [R]
  by_cases hlR : l ∈ R
  · exact hno l hlR p (hRT ▸ hpR) (hl p).2
  · obtain ⟨r, hr⟩ := Finset.card_pos.1 hTR.2
    exact hno r hr l (hRT ▸ hlR) (hl r).1

lemma pc_flip {N : ℕ} (C : Fin N → Fin N → ℝ) : pc (fun i j => C j i) = pc C := by
  have h1 : pc C = (Matrix.of C).permanent := by
    rw [← Matrix.permanent_transpose]; rfl
  rw [h1]; rfl

lemma avg_row {N : ℕ} (Q) (C : Fin N → Fin N → ℝ) (h : GG Q C) (hmin : ∀ B, GG Q B → pc C ≤ pc B)
    (hd : ∀ i, Q i i) (l : Fin N) (hl : ∀ i, Q i l ∧ Q l i) (a b : Fin N) (hab : a ≠ b)
    (ha : ∀ j, Q a j) (hb : ∀ j, Q b j) :
    GG Q (fun i j => if i = a ∨ i = b then (C a j + C b j)/2 else C i j) ∧
    pc (fun i j => if i = a ∨ i = b then (C a j + C b j)/2 else C i j) = pc C := by
  classical
  have hP := pc_posDS Q C h
  have k2 := KKT2 Q C h hmin hd l hl
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun j => ?_, fun i j hq => ?_⟩, ?_⟩
  · beta_reduce; split_ifs
    · linarith [h.1 a j, h.1 b j]
    · exact h.1 i j
  · by_cases hi : i = a ∨ i = b
    · simp only [if_pos hi, ← Finset.sum_div, Finset.sum_add_distrib, h.2.1]; norm_num
    · simp only [if_neg hi, h.2.1]
  · have : ∑ i, ((if i = a ∨ i = b then (C a j + C b j)/2 else C i j) - C i j) = 0 := by
      rw [Finset.sum_eq_add a b hab (fun c _ hc => by rw [if_neg (by tauto)]; simp) (by simp) (by simp)]
      simp; ring
    rw [Finset.sum_sub_distrib, h.2.2.1] at this
    linarith
  · beta_reduce
    rw [if_neg, h.2.2.2 i j hq]
    rintro (rfl | rfl)
    · exact hq (ha j)
    · exact hq (hb j)
  · have x1 : pc C ≤ pc (Function.update C b (C a)) := by
      rw [pc_update]
      calc pc C = ∑ j, C a j * pc C := by rw [← Finset.sum_mul, h.2.1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (k2 _ _ (hb j)) (h.1 _ _)
    have x2 : pc C ≤ pc (Function.update C a (C b)) := by
      rw [pc_update]
      calc pc C = ∑ j, C b j * pc C := by rw [← Finset.sum_mul, h.2.1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (k2 _ _ (ha j)) (h.1 _ _)
    have x3 := AF C h.1 a b hab
    have y1 : pc (Function.update C b (C a)) = pc C := by nlinarith
    have y2 : pc (Function.update C a (C b)) = pc C := by nlinarith
    let w : Fin N → ℝ := fun j => (C a j + C b j)/2
    have e : (fun i j => if i = a ∨ i = b then (C a j + C b j)/2 else C i j) =
        Function.update (Function.update C a w) b w := by
      funext i j
      by_cases h1 : i = b
      · subst h1; simp [w]
      · by_cases h2 : i = a
        · subst h2; simp [w, h1]
        · simp [h1, h2]
    have lin : ∀ (D : Fin N → Fin N → ℝ) i, pc (Function.update D i w) =
        (pc (Function.update D i (C a)) + pc (Function.update D i (C b)))/2 := by
      intro D i
      simp only [pc_update, w]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, lin, Function.update_comm hab, Function.update_comm hab, lin, lin]
    have z1 : Function.update (Function.update C b (C a)) a (C a) = Function.update C b (C a) := by
      rw [Function.update_comm hab.symm, Function.update_eq_self]
    have z2 : Function.update (Function.update C b (C b)) a (C a) = C := by
      rw [Function.update_eq_self, Function.update_eq_self]
    have z3 : Function.update (Function.update C b (C b)) a (C b) = Function.update C a (C b) := by
      rw [Function.update_eq_self]
    have z4 : pc (Function.update (Function.update C b (C a)) a (C b)) = pc C := by
      rw [← pc_perm C (Equiv.swap a b)]
      congr 1
      funext i
      by_cases h2 : i = a
      · subst h2; simp
      · by_cases h1 : i = b
        · subst h1; simp [h2]
        · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]; simp [h1, h2]
    rw [z1, z2, z3, z4, y1, y2]; ring

lemma SYM {N : ℕ} (Q : Fin N → Fin N → Prop) (hs : ∀ i j, Q i j → Q j i)
    (hd : ∀ i, Q i i) (l : Fin N) (hl : ∀ i, Q i l ∧ Q l i) :
    ∃ C, GG Q C ∧ (∀ B, GG Q B → pc C ≤ pc B) ∧
      (∀ a b, (∀ j, Q a j) → (∀ j, Q b j) → ∀ j, C a j = C b j ∧ C j a = C j b) := by
  classical
  let K : Set (Fin N → Fin N → ℝ) := {C | GG Q C}
  have cpc : Continuous (pc : (Fin N → Fin N → ℝ) → ℝ) := by unfold pc; fun_prop
  have hK : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin N → Fin N → ℝ)) (b := 1)) ?_ ?_
    · have : K = (⋂ i, ⋂ j, {C | 0 ≤ C i j}) ∩ ((⋂ i, {C | ∑ j, C i j = 1}) ∩ ((⋂ j, {C | ∑ i, C i j = 1}) ∩
          ⋂ i, ⋂ j, ⋂ (_ : ¬ Q i j), {C | C i j = 0})) := by
        ext C; simp [K, GG]
      rw [this]
      refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)) (IsClosed.inter (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const) (IsClosed.inter (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const) (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)))
    · intro C hC
      refine ⟨fun i j => hC.1 i j, fun i j => ?_⟩
      have := hC.2.1 i
      change C i j ≤ 1
      rw [← this]
      exact Finset.single_le_sum (f := fun j => C i j) (fun _ _ => hC.1 _ _) (Finset.mem_univ j)
  have hne : K.Nonempty := ⟨fun i j => if i = j then 1 else 0, fun i j => by beta_reduce; split_ifs <;> norm_num,
    by simp, by simp, fun i j hq => if_neg (fun e : i = j => hq (e ▸ hd i))⟩
  obtain ⟨C0, h0, hm0⟩ := hK.exists_isMinOn hne cpc.continuousOn
  have hK2 : IsCompact (K ∩ {C | pc C = pc C0}) := hK.inter_right (isClosed_eq cpc continuous_const)
  let sq : (Fin N → Fin N → ℝ) → ℝ := fun C => ∑ i, ∑ j, C i j ^ 2
  have csq : Continuous sq := by unfold sq; fun_prop
  obtain ⟨C, ⟨hC, hC0⟩, hm⟩ := hK2.exists_isMinOn ⟨C0, h0, rfl⟩ csq.continuousOn
  have hmin : ∀ B, GG Q B → pc C ≤ pc B := fun B hB => by rw [show pc C = pc C0 from hC0]; exact hm0 hB
  have gen : ∀ D : Fin N → Fin N → ℝ, GG Q D → pc D = pc C → (∀ B, GG Q B → pc B = pc C → sq D ≤ sq B) →
      ∀ a b, (∀ j, Q a j) → (∀ j, Q b j) → ∀ j, D a j = D b j := by
    intro D hD hDC hDm a b ha hb j
    by_cases hab : a = b
    · rw [hab]
    have := avg_row Q D hD (fun B hB => hDC ▸ hmin B hB) hd l hl a b hab ha hb
    have h2 := hDm _ this.1 (this.2.trans hDC)
    have h3 : ∑ i, ((∑ j, (if i = a ∨ i = b then (D a j + D b j)/2 else D i j)^2) - ∑ j, D i j ^2) =
        - ∑ j, (D a j - D b j)^2 / 2 := by
      rw [Finset.sum_eq_add a b hab (fun c _ hc => by simp only [if_neg (show ¬ (c = a ∨ c = b) by tauto)]; simp) (by simp) (by simp)]
      simp only [true_or, or_true, if_true]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_sub_distrib] at h3
    have h4 : ∑ j, (D a j - D b j)^2 / 2 ≤ 0 := by simp only [sq] at h2; linarith
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 (le_antisymm h4 (Finset.sum_nonneg fun j _ => by positivity)) j (Finset.mem_univ _)
    have : (D a j - D b j)^2 = 0 := by linarith
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  have fl : ∀ B, GG Q B → GG Q (fun i j => B j i) := fun B hB =>
    ⟨fun i j => hB.1 j i, hB.2.2.1, hB.2.1, fun i j hq => hB.2.2.2 j i (fun h => hq (hs _ _ h))⟩
  have hm' : ∀ B, GG Q B → pc B = pc C → sq C ≤ sq B := fun B hB h => hm ⟨hB, h.trans hC0⟩
  have fsq : ∀ B, sq (fun i j => B j i) = sq B := fun B => Finset.sum_comm
  refine ⟨C, hC, hmin, fun a b ha hb j => ⟨gen C hC rfl hm' a b ha hb j, ?_⟩⟩
  exact gen (fun i j => C j i) (fl C hC) (pc_flip C) (fun B hB h => by rw [fsq]; exact hm' B hB h) a b ha hb j

lemma Mn_eq {N : ℕ} (C : Fin N → Fin N → ℝ) (i j : Fin N) :
    Mn C i j = pc (Function.update C i (Pi.single j 1)) := by
  rw [pc_update]; simp [Pi.single_apply]

lemma Mn_zero {N : ℕ} (D : Fin N → Fin N → ℝ) (r i j : Fin N) (hi : i ≠ r) (hD : ∀ t, t ≠ j → D r t = 0) :
    Mn D i j = 0 := by
  unfold Mn
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases hs : σ i = j
  · rw [Finset.prod_eq_zero (f := fun k => D k (σ k)) (Finset.mem_erase.2 ⟨hi.symm, Finset.mem_univ r⟩), mul_zero]
    apply hD
    intro h; apply hi; exact σ.injective (hs.trans h.symm)
  · rw [if_neg hs, zero_mul]

lemma Mn_flip {N : ℕ} (C : Fin N → Fin N → ℝ) (i j : Fin N) : Mn (fun i j => C j i) i j = Mn C j i := by
  unfold Mn
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin N)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.inv_apply]
  by_cases h : σ j = i
  · subst h
    simp only [if_true, one_mul]
    rw [if_pos (by simp), one_mul]
    refine Finset.prod_bij (fun k _ => σ⁻¹ k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
      intro e; apply hk; rw [← e]; simp
    · intro a _ b _ h; exact σ⁻¹.injective h
    · intro b hb
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
      exact ⟨σ b, by simpa using hb, by simp⟩
    · intro k _; simp
  · rw [if_neg h, if_neg]
    · simp
    · intro e; apply h; rw [← e]; simp

lemma Mn_rows {N : ℕ} (D : Fin N → Fin N → ℝ) (r s j : Fin N) (h : D r = D s) : Mn D r j = Mn D s j := by
  by_cases hrs : r = s
  · rw [hrs]
  rw [Mn_eq, Mn_eq, ← pc_perm _ (Equiv.swap r s)]
  congr 1
  funext i
  by_cases h2 : i = r
  · subst h2; simp [hrs, h, Ne.symm hrs]
  · by_cases h1 : i = s
    · subst h1; simp
    · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]; simp [h1, h2]

lemma upd_swap {N : ℕ} (C : Fin N → Fin N → ℝ) (i k : Fin N) (hik : i ≠ k) (u v : Fin N → ℝ) :
    pc (Function.update (Function.update C i u) k v) = pc (Function.update (Function.update C i v) k u) := by
  rw [← pc_perm _ (Equiv.swap i k)]
  congr 1
  funext t
  by_cases h2 : t = i
  · subst h2; simp [hik]
  · by_cases h1 : t = k
    · subst h1; simp [hik]
    · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]; simp [h1, h2]

lemma EQX {n m : ℕ} (hm : 0 < m) (C : Fin (n+m) → Fin (n+m) → ℝ) (x d : Fin n → ℝ) (z : ℝ) (h0 : ∀ i j, 0 ≤ C i j)
    (c1 : ∀ i k, C (Fin.castAdd m i) (Fin.castAdd m k) = if i = k then d i else 0)
    (c2 : ∀ i j, C (Fin.castAdd m i) (Fin.natAdd n j) = x i)
    (c3 : ∀ i j, C (Fin.natAdd n j) (Fin.castAdd m i) = x i)
    (c4 : ∀ i j, C (Fin.natAdd n i) (Fin.natAdd n j) = z)
    (hP : 0 < pc C) (hx : ∀ i, 0 < x i) (hd : ∀ i, d i = 1 - m * x i) (hd0 : ∀ i, 0 ≤ d i)
    (k1 : ∀ i j, Mn C (Fin.castAdd m i) (Fin.natAdd n j) = pc C)
    (k2 : ∀ i, pc C ≤ Mn C (Fin.castAdd m i) (Fin.castAdd m i))
    (k3 : ∀ i, 0 < d i → Mn C (Fin.castAdd m i) (Fin.castAdd m i) = pc C)
    (i k : Fin n) (hlt : x k < x i) : False := by
  classical
  have hik : i ≠ k := by rintro rfl; exact lt_irrefl _ hlt
  set a := Fin.castAdd m i with ha
  set b := Fin.castAdd m k with hb
  have hab : a ≠ b := fun h => hik (Fin.castAdd_injective n m h)
  set F : (Fin (n+m) → ℝ) → (Fin (n+m) → ℝ) → ℝ := fun u v => pc (Function.update (Function.update C a u) b v) with hF
  have Fs : ∀ u v, F u v = F v u := fun u v => upd_swap C a b hab u v
  have Fl : ∀ u v w (s t : ℝ), F u (s • v + t • w) = s * F u v + t * F u w := by
    intro u v w s t
    simp only [hF, pc_update _ b, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  let o : Fin (n+m) → ℝ := Fin.addCases (fun _ => 0) (fun _ => 1)
  have rw1 : ∀ i, C (Fin.castAdd m i) = d i • (Pi.single (Fin.castAdd m i) 1 : Fin (n+m) → ℝ) + x i • o := by
    intro i; funext t
    refine Fin.addCases (fun t => ?_) (fun t => ?_) t
    · rw [c1]
      by_cases h : i = t
      · subst h; simp [o]
      · simp [o, Pi.single_apply, h, Ne.symm h]
    · rw [c2]
      have : (Fin.natAdd n t : Fin (n+m)) ≠ Fin.castAdd m i := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [o, Pi.single_apply, this]
  have ua : ∀ v, F (C a) v = pc (Function.update C b v) := fun v => by simp only [hF, Function.update_eq_self]
  have ub : ∀ u, F u (C b) = pc (Function.update C a u) := fun u => by
    simp only [hF]; rw [Function.update_comm hab, Function.update_eq_self]
  have uo : ∀ i, pc (Function.update C (Fin.castAdd m i) o) = m * pc C := by
    intro i
    rw [pc_update, Fin.sum_univ_add]
    simp [o, k1]
  set ea : Fin (n+m) → ℝ := Pi.single a 1
  set eb : Fin (n+m) → ℝ := Pi.single b 1
  have za : F ea ea = 0 := by
    simp only [hF]; rw [← Mn_eq]
    exact Mn_zero _ a b a hab.symm (fun t ht => by simp [ea, Pi.single_apply, ht])
  have zb : F eb eb = 0 := by
    simp only [hF]; rw [← Mn_eq]
    exact Mn_zero _ a b b hab.symm (fun t ht => by simp [eb, Pi.single_apply, ht])
  have R1 : m * pc C = d k * F eb o + x k * F o o := by
    rw [← uo i, ← ub, hb, rw1 k, Fl, Fs o]
  have R2 : m * pc C = d i * F ea o + x i * F o o := by
    rw [← uo k, ← ua, Fs, ha, rw1 i, Fl, Fs o]
  have R3 : Mn C a a = d k * F ea eb + x k * F ea o := by
    rw [Mn_eq, ← ub, hb, rw1 k, Fl]
  have R4 : Mn C b b = d i * F ea eb + x i * F eb o := by
    rw [Mn_eq, ← ua, Fs, ha, rw1 i, Fl, Fs ea]
  have R5 : x k * F eb o = x i * F ea o := by
    have e1 : Mn C a b = x k * F eb o := by
      rw [Mn_eq, ← ub, hb, rw1 k, Fl, zb]; ring
    have e2 : Mn C b a = x i * F ea o := by
      rw [Mn_eq, ← ua, Fs, ha, rw1 i, Fl, za]; ring
    have e3 : (fun i j => C j i) = C := by
      funext p q
      refine Fin.addCases (fun p => ?_) (fun p => ?_) p <;> refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · rw [c1, c1]; by_cases h : p = q
        · subst h; rfl
        · rw [if_neg h, if_neg (Ne.symm h)]
      · rw [c2, c3]
      · rw [c2, c3]
      · rw [c4, c4]
    rw [← e1, ← e2, ← Mn_flip, e3]
  set u : Fin (n+m) → ℝ := x i • ea + x k • eb with hu
  have o0 : ∀ t, 0 ≤ o t := fun t => by
    refine Fin.addCases (fun t => ?_) (fun t => ?_) t <;> simp [o]
  have u0 : ∀ t, 0 ≤ u t := fun t => by
    have := (hx i).le
    have := (hx k).le
    simp only [hu, ea, eb, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp <;> linarith
  have R6 : F u u * F o o ≤ F u o ^ 2 := by
    have := AF (Function.update (Function.update C a u) b o) (fun p q => by
      by_cases h1 : p = b
      · subst h1; simp [o0]
      · by_cases h2 : p = a
        · subst h2; simp [h1, u0]
        · simp [h1, h2, h0]) a b hab
    simp only [Function.update_self, Function.update_of_ne hab, Function.update_idem] at this
    rw [Function.update_comm hab.symm, Function.update_idem] at this
    exact this
  have R7 : F u u = 2 * x i * x k * F ea eb := by
    rw [hu, Fl, Fs _ ea, Fs _ eb, Fl, Fl, za, zb, Fs eb ea]; ring
  have R8 : F u o = x i * F ea o + x k * F eb o := by
    rw [Fs, hu, Fl, Fs o, Fs o]
  have hi := hx i
  have hk := hx k
  have di := hd0 i
  have dk : 0 < d k := by
    have := hd i
    have := hd k
    have : (0:ℝ) < m := by exact_mod_cast hm
    nlinarith
  have R9 := k2 i
  have R10 := k3 k dk
  rw [← ha, R3] at R9
  rw [← hb, R4] at R10
  rw [R7, R8] at R6
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨β, hβ⟩ : ∃ β, F ea o = x k * β := ⟨F ea o / x k, by field_simp⟩
  have hβ' : F eb o = x i * β := by
    rw [hβ] at R5
    have : x k * (F eb o - x i * β) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hk.ne'
    linarith
  rw [hβ, hβ'] at R6
  rw [hβ] at R2 R9
  rw [hβ'] at R1 R10
  rw [hd] at R1 R2 R9 R10
  rw [hd i] at di
  generalize F ea eb = α at *
  generalize F o o = Γ at *
  have g1 : Γ = β := by
    have : (x i - x k) * (β - Γ) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left (by linarith)
    linarith
  subst g1
  have g2 : 0 < Γ := by
    have : 0 < Γ * ((1 - m * x k) * x i + x k) := by
      have := mul_pos mp hP
      linarith
    refine pos_of_mul_pos_left this ?_
    rw [hd] at dk
    positivity
  have g3 : (x i + x k) * Γ ≤ m * α := by
    have : 0 ≤ (x i - x k) * (m * α - (x i + x k) * Γ) := by nlinarith
    have := nonneg_of_mul_nonneg_right this (by linarith)
    linarith
  have g4 : α ≤ 2 * (x i * x k) * Γ := by
    have : 0 ≤ (2 * x i * x k * Γ) * (2 * (x i * x k) * Γ - α) := by nlinarith
    have := nonneg_of_mul_nonneg_right this (by positivity)
    linarith
  have g5 : (x i + x k) * Γ ≤ m * (2 * (x i * x k) * Γ) := g3.trans (mul_le_mul_of_nonneg_left g4 mp.le)
  have g6 : x i + x k ≤ m * (2 * (x i * x k)) := by
    refine le_of_mul_le_mul_right ?_ g2
    linarith
  nlinarith

end Prove2MePermanentFace.Proof_cohesive_below_threshold

open Prove2MePermanentFace.Proof_cohesive_below_threshold

theorem Prove2MePermanentFace.cohesive_below_threshold (m n : ℕ) (hm : 0 < m) (hn : 1 < n)
    (hthreshold : (n : ℝ) < (m : ℝ) + Real.sqrt m) :
    ∃ A, Face m n A ∧ (∀ i j, Allowed n i j → 0 < A i j) ∧
      ∀ B, Face m n B → Matrix.permanent A ≤ Matrix.permanent B := by
  classical
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let j0 : Fin m := ⟨0, hm⟩
  let i0 : Fin n := ⟨0, by omega⟩
  set l0 : Fin (n+m) := Fin.natAdd n j0 with hl0
  let Q : Fin (n+m) → Fin (n+m) → Prop := Allowed n
  have q1 : ∀ j t, Q (Fin.natAdd n j) t := fun j t => Or.inl (by simp)
  have q2 : ∀ j t, Q t (Fin.natAdd n j) := fun j t => Or.inr (Or.inl (by simp))
  obtain ⟨C, hC, hmin, hsym⟩ := SYM Q (fun i j h => by
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)) (fun i => Or.inr (Or.inr rfl)) l0 (fun i => ⟨q2 _ _, q1 _ _⟩)
  have k1 := KKT1 Q C hC hmin
  have k2 := KKT2 Q C hC hmin (fun i => Or.inr (Or.inr rfl)) l0 (fun i => ⟨q2 _ _, q1 _ _⟩)
  have hP := pc_posDS Q C hC
  have ne : ∀ (i : Fin n) (j : Fin m), (Fin.castAdd m i : Fin (n+m)) ≠ Fin.natAdd n j := by
    intro i j h; have := congrArg Fin.val h; simp at this; omega
  have s1 : ∀ j j' t, C (Fin.natAdd n j) t = C (Fin.natAdd n j') t := fun j j' t => (hsym _ _ (q1 j) (q1 j') t).1
  have s2 : ∀ j j' t, C t (Fin.natAdd n j) = C t (Fin.natAdd n j') := fun j j' t => (hsym _ _ (q1 j) (q1 j') t).2
  let x : Fin n → ℝ := fun i => C (Fin.castAdd m i) l0
  let d : Fin n → ℝ := fun i => C (Fin.castAdd m i) (Fin.castAdd m i)
  let z : ℝ := C l0 l0
  have c1 : ∀ i k, C (Fin.castAdd m i) (Fin.castAdd m k) = if i = k then d i else 0 := by
    intro i k
    by_cases h : i = k
    · subst h; simp [d]
    · rw [if_neg h]
      apply hC.2.2.2
      rintro (h1 | h1 | h1)
      · simp at h1; omega
      · simp at h1; omega
      · exact h (Fin.castAdd_injective n m h1)
  have c2 : ∀ i j, C (Fin.castAdd m i) (Fin.natAdd n j) = x i := fun i j => s2 _ _ _
  have rs : ∀ i, d i + m * x i = 1 := by
    intro i
    rw [← hC.2.1 (Fin.castAdd m i), Fin.sum_univ_add]
    simp [c1, c2]
  have c3 : ∀ i j, C (Fin.natAdd n j) (Fin.castAdd m i) = x i := by
    intro i j
    have h1 := hC.2.2.1 (Fin.castAdd m i)
    rw [Fin.sum_univ_add] at h1
    simp only [c1, s1 _ j] at h1
    simp at h1
    have := rs i
    exact mul_left_cancel₀ mp.ne' (by linarith)
  have c4 : ∀ i j, C (Fin.natAdd n i) (Fin.natAdd n j) = z := fun i j => (s1 _ j0 _).trans (s2 _ _ _)
  have hx : ∀ i, 0 < x i := by
    intro i
    obtain ⟨σ, hs, hk⟩ := Mn_pos C hC.1 (Fin.castAdd m i) l0 (hP.trans_le (k2 _ _ (q2 _ _)))
    obtain ⟨t, ht⟩ := σ.surjective (Fin.castAdd m i)
    have hti : t ≠ Fin.castAdd m i := by
      rintro rfl; exact ne i j0 (ht.symm.trans hs)
    have := hk t hti
    rw [ht] at this
    revert this hti
    refine Fin.addCases (fun t => ?_) (fun t => ?_) t
    · intro h1 h2
      rw [c1, if_neg (fun h => h1 (by rw [h]))] at h2
      exact absurd h2 (lt_irrefl _)
    · intro _ h2; rwa [c3] at h2
  have hd0 : ∀ i, 0 ≤ d i := fun i => hC.1 _ _
  have hz0 : 0 ≤ z := hC.1 _ _
  have K1 : ∀ i j, Mn C (Fin.castAdd m i) (Fin.natAdd n j) = pc C := fun i j => k1 _ _ (by rw [c2]; exact hx i)
  have K2 : ∀ i, pc C ≤ Mn C (Fin.castAdd m i) (Fin.castAdd m i) := fun i => k2 _ _ (Or.inr (Or.inr rfl))
  have eqx := EQX hm C x d z hC.1 c1 c2 c3 c4 hP hx (fun i => by linarith [rs i]) hd0 K1 K2
    (fun i h => k1 _ _ h)
  have xe : ∀ i, x i = x i0 := by
    intro i
    rcases lt_trichotomy (x i) (x i0) with h | h | h
    · exact (eqx _ _ h).elim
    · exact h
    · exact (eqx _ _ h).elim
  have de : ∀ i, d i = d i0 := fun i => by linarith [rs i, rs i0, xe i, congrArg (fun t => (m:ℝ) * t) (xe i)]
  have zs : n * x i0 + m * z = 1 := by
    rw [← hC.2.1 l0, Fin.sum_univ_add]
    simp only [hl0, c3, c4, xe]
    simp
  let κ : Fin n → ℝ := fun i => pc (Function.update (Function.update C (Fin.castAdd m i) (Pi.single (Fin.castAdd m i) 1)) l0 (Pi.single l0 1))
  have hκ : ∀ i, pc C = m * x i0 * κ i := by
    intro i
    set E := Function.update C (Fin.castAdd m i) (Pi.single l0 1) with hE
    have e1 : pc E = pc C := by rw [hE, ← Mn_eq]; exact K1 i j0
    rw [← e1, ← pc_col E (Fin.castAdd m i), Fin.sum_univ_add]
    have e2 : ∀ k, E (Fin.castAdd m k) (Fin.castAdd m i) = 0 := by
      intro k
      by_cases h : k = i
      · subst h; simp [hE, Pi.single_apply, ne k j0, hl0]
      · rw [hE, Function.update_of_ne (fun h' => h (Fin.castAdd_injective n m h')), c1, if_neg h]
    have e3 : ∀ j, E (Fin.natAdd n j) = C (Fin.natAdd n j) := fun j => by
      rw [hE, Function.update_of_ne (ne i j).symm]
    have e4 : ∀ j, Mn E (Fin.natAdd n j) (Fin.castAdd m i) = κ i := by
      intro j
      rw [Mn_rows E (Fin.natAdd n j) l0 _ (by rw [e3, hl0, e3]; funext t; exact s1 _ _ _), Mn_eq, hE,
        upd_swap _ _ _ (ne i j0)]
    simp only [e2, e3, e4, c3, xe]
    simp; ring
  have x0 := hx i0
  have κe : ∀ i, κ i = κ i0 := fun i => by
    have := (hκ i).symm.trans (hκ i0)
    exact mul_left_cancel₀ (by positivity) this
  have κp : 0 < κ i0 := by
    have := hκ i0
    rw [this] at hP
    exact pos_of_mul_pos_right hP (by positivity)
  have hz : 0 < z := by
    refine lt_of_le_of_ne hz0 (fun hz => ?_)
    set D := Function.update C l0 (Pi.single l0 1) with hD
    have w1 : pc C ≤ pc D := by rw [hD, ← Mn_eq]; exact k2 _ _ (q1 _ _)
    have D1 : ∀ i, D (Fin.castAdd m i) = C (Fin.castAdd m i) := fun i => by
      rw [hD, Function.update_of_ne (ne i j0)]
    have D2 : ∀ i, Mn D (Fin.castAdd m i) (Fin.castAdd m i) = κ i0 := by
      intro i
      rw [Mn_eq, hD, Function.update_comm (ne i j0).symm, ← κe i]
    have D3 : ∀ j, ∑ i : Fin n, x i0 * Mn D (Fin.castAdd m i) (Fin.natAdd n j) = pc D - if j = j0 then pc D else 0 := by
      intro j
      by_cases h : j = j0
      · subst h
        rw [if_pos rfl, sub_self]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Mn_zero D l0 _ _ (ne i j0) (fun t ht => by simp [hD, Pi.single_apply]; exact ht), mul_zero]
      · rw [if_neg h, sub_zero, ← pc_col D (Fin.natAdd n j), Fin.sum_univ_add]
        simp only [D1, c2, xe]
        rw [left_eq_add]
        refine Finset.sum_eq_zero fun j' _ => ?_
        by_cases h' : j' = j0
        · subst h'
          have : (Fin.natAdd n j : Fin (n+m)) ≠ l0 := fun e => h (Fin.natAdd_injective m n e)
          simp [hD, ← hl0, Pi.single_apply, this]
        · rw [hD, Function.update_of_ne (fun e => h' (Fin.natAdd_injective m n e)), c4, ← hz, zero_mul]
    have D4 : (n:ℝ) * pc D = n * (d i0 * κ i0) + (m * pc D - pc D) := by
      have e1 : ∑ i : Fin n, pc D = ∑ i : Fin n, (d i0 * κ i0 + ∑ j : Fin m, x i0 * Mn D (Fin.castAdd m i) (Fin.natAdd n j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pc_row D (Fin.castAdd m i), Fin.sum_univ_add]
        simp only [D1, c1, c2, xe, de]
        congr 1
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, D2]
      rw [Finset.sum_add_distrib, Finset.sum_comm] at e1
      simp only [D3] at e1
      simpa using e1
    have r0 := rs i0
    have r1 := hd0 i0
    have r2 := hκ i0
    rw [← hz, mul_zero, add_zero] at zs
    have nm : (m:ℝ) ≤ n := by
      refine le_of_mul_le_mul_right ?_ x0
      linarith
    have t1 : ((n:ℝ) - m + 1) * (m * x i0 * κ i0) ≤ n * (d i0 * κ i0) := by
      rw [← r2]
      have := mul_le_mul_of_nonneg_left w1 (by linarith : (0:ℝ) ≤ (n:ℝ) - m + 1)
      linarith
    have t2 : ((n:ℝ) - m + 1) * (m * x i0) ≤ n * d i0 := by
      refine le_of_mul_le_mul_right ?_ κp
      linarith
    have t3 : ((n:ℝ) - m + 1) * m ≤ n * (n - m) := by
      have h1 := mul_le_mul_of_nonneg_left t2 np.le
      have h2 : (n:ℝ) * (((n:ℝ) - m + 1) * (m * x i0)) = ((n:ℝ) - m + 1) * m := by
        rw [show (n:ℝ) * (((n:ℝ) - m + 1) * (m * x i0)) = ((n:ℝ) - m + 1) * m * (n * x i0) by ring, zs, mul_one]
      have h3 : (n:ℝ) * d i0 = n - m := by
        rw [show d i0 = 1 - m * x i0 by linarith, show (n:ℝ) * (1 - m * x i0) = n - m * (n * x i0) by ring, zs, mul_one]
      rw [h2, h3] at h1
      exact h1
    have t4 := Real.sq_sqrt mp.le
    have t5 := Real.sqrt_nonneg (m:ℝ)
    nlinarith
  have hdp : 0 < d i0 := by
    refine lt_of_le_of_ne (hd0 i0) (fun hd => ?_)
    set D := Function.update C (Fin.castAdd m i0) (Pi.single (Fin.castAdd m i0) 1) with hD
    have w1 : pc C ≤ pc D := by rw [hD, ← Mn_eq]; exact K2 i0
    have D1 : ∀ j, D (Fin.natAdd n j) = C (Fin.natAdd n j) := fun j => by
      rw [hD, Function.update_of_ne (ne i0 j).symm]
    have D2 : ∀ j j', Mn D (Fin.natAdd n j) (Fin.natAdd n j') = κ i0 := by
      intro j j'
      rw [Mn_rows D (Fin.natAdd n j) l0 _ (by rw [D1, hl0, D1]; funext t; exact s1 _ _ _), ← Mn_flip,
        Mn_rows _ (Fin.natAdd n j') l0 _ (by
          funext t
          beta_reduce
          by_cases h : t = Fin.castAdd m i0
          · subst h; simp [hD, Pi.single_apply, hl0, (ne i0 _).symm]
          · rw [hD, Function.update_of_ne h]; exact s2 _ _ _), Mn_flip, Mn_eq]
    have D3 : ∀ k, ∑ j : Fin m, x i0 * Mn D (Fin.natAdd n j) (Fin.castAdd m k) = pc D - if k = i0 then pc D else 0 := by
      intro k
      by_cases h : k = i0
      · subst h
        rw [if_pos rfl, sub_self]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Mn_zero D (Fin.castAdd m i0) _ _ (ne i0 j).symm (fun t ht => by simp [hD, Pi.single_apply]; exact ht), mul_zero]
      · rw [if_neg h, sub_zero, ← pc_col D (Fin.castAdd m k), Fin.sum_univ_add]
        simp only [D1, c3, xe]
        rw [right_eq_add]
        refine Finset.sum_eq_zero fun k' _ => ?_
        by_cases h' : k' = i0
        · subst h'
          have : (Fin.castAdd m k : Fin (n+m)) ≠ Fin.castAdd m i0 := fun e => h (Fin.castAdd_injective n m e)
          simp only [hD, Function.update_self, Pi.single_apply, if_neg this, zero_mul]
        · rw [hD, Function.update_of_ne (fun e => h' (Fin.castAdd_injective n m e)), c1, de, ← hd]; simp
    have D4 : (m:ℝ) * pc D = (n * pc D - pc D) + m * (m * (z * κ i0)) := by
      have e1 : ∑ j : Fin m, pc D = ∑ j : Fin m, ((∑ k : Fin n, x i0 * Mn D (Fin.natAdd n j) (Fin.castAdd m k)) + m * (z * κ i0)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pc_row D (Fin.natAdd n j), Fin.sum_univ_add]
        simp only [D1, c3, c4, xe, D2]
        simp
      rw [Finset.sum_add_distrib, Finset.sum_comm] at e1
      simp only [D3] at e1
      simpa using e1
    have r0 := rs i0
    have r2 := hκ i0
    rw [← hd, zero_add] at r0
    rw [r0, one_mul] at r2
    have t1 : (m:ℝ) * (m * z) = m - n := by
      have : (m:ℝ) * z = 1 - n * x i0 := by linarith
      rw [this, show (m:ℝ) * (1 - n * x i0) = m - n * (m * x i0) by ring, r0, mul_one]
    have t2 : ((m:ℝ) - n + 1) * pc D = (m - n) * pc C := by
      have t1' : (m:ℝ) * (m * z) * κ i0 = (m - n) * κ i0 := by rw [t1]
      rw [r2]; linarith
    have t3 : (0:ℝ) < m - n := by rw [← t1]; positivity
    nlinarith
  have hper : ∀ B : Matrix (Fin (n+m)) (Fin (n+m)) ℝ, Matrix.permanent B = pc B := fun B => by
    rw [← Matrix.permanent_transpose]; rfl
  refine ⟨C, ⟨⟨hC.1, hC.2.1, hC.2.2.1⟩, hC.2.2.2⟩, ?_, ?_⟩
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro h
      rw [c1]
      rcases h with h | h | h
      · simp at h; omega
      · simp at h; omega
      · rw [if_pos (Fin.castAdd_injective n m h), de]; exact hdp
    · intro _; rw [c2]; exact hx _
    · intro _; rw [c3]; exact hx _
    · intro _; rw [c4]; exact hz
  · intro B hB
    exact (hper C).le.trans ((hmin B ⟨hB.1.1, hB.1.2.1, hB.1.2.2, hB.2⟩).trans (hper B).ge)
