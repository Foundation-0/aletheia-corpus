-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MePermanentFace.Proof_threshold_unique_minimizer.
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

namespace Prove2MePermanentFace.Proof_threshold_unique_minimizer

def pm {N : ℕ} (M : Fin N → Fin N → ℝ) : ℝ := ∑ σ : Equiv.Perm (Fin N), ∏ i, M i (σ i)

lemma pm_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Matrix.permanent M = pm (fun i j => M i j) :=
  (Matrix.permanent_transpose M).symm

lemma pm_T {N : ℕ} (M : Fin N → Fin N → ℝ) : pm (fun i j => M j i) = pm M := by
  have h := Matrix.permanent_transpose (Matrix.of fun i j => M i j)
  rw [pm_eq, pm_eq] at h
  exact h

lemma pm_perm {N : ℕ} (M : Fin N → Fin N → ℝ) (e : Equiv.Perm (Fin N)) : pm (fun i => M (e i)) = pm M := by
  have h := Matrix.permanent_permute_cols e (Matrix.of fun i j => M i j)
  rw [pm_eq, pm_eq] at h
  exact h

lemma pm_perm' {N : ℕ} (M : Fin N → Fin N → ℝ) (e : Equiv.Perm (Fin N)) : pm (fun i j => M i (e j)) = pm M := by
  rw [← pm_T, pm_perm (fun i j => M j i) e, pm_T]

lemma pm_succ {k : ℕ} (M : Fin (k+1) → Fin (k+1) → ℝ) :
    pm M = ∑ j, M 0 j * pm (fun i r => M i.succ (j.succAbove r)) := by
  unfold pm
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : ∀ x : Fin k, ∃ y, p.succAbove y = Equiv.swap 0 p x.succ := by
    intro x
    apply Fin.exists_succAbove_eq
    intro h
    have : x.succ = 0 := by
      apply (Equiv.swap 0 p).injective; rw [h]; simp
    exact Fin.succ_ne_zero _ this
  choose f hf using h1
  have finj : Function.Injective f := by
    intro a b hab
    have : Equiv.swap 0 p a.succ = Equiv.swap 0 p b.succ := by rw [← hf, ← hf, hab]
    exact Fin.succ_injective _ ((Equiv.swap 0 p).injective this)
  let π : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj)
  rw [← Equiv.sum_comp (Equiv.mulLeft π) (fun σ : Equiv.Perm (Fin k) => ∏ i, M i.succ (p.succAbove (σ i))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hf]; rfl

lemma pm_update {N : ℕ} (M : Fin N → Fin N → ℝ) (a : Fin N) (u : Fin N → ℝ) :
    pm (Function.update M a u) = ∑ σ : Equiv.Perm (Fin N), u (σ a) * ∏ i ∈ Finset.univ.erase a, M i (σ i) := by
  unfold pm
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma pm_lin {N : ℕ} (M : Fin N → Fin N → ℝ) (a : Fin N) (u v : Fin N → ℝ) (s t : ℝ) :
    pm (Function.update M a (fun j => s * u j + t * v j)) = s * pm (Function.update M a u) + t * pm (Function.update M a v) := by
  simp only [pm_update, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

lemma pm_nonneg {N : ℕ} (M : Fin N → Fin N → ℝ) (h : ∀ i j, 0 ≤ M i j) : 0 ≤ pm M :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => h _ _

lemma pm_pos {N : ℕ} (M : Fin N → Fin N → ℝ) (h : ∀ i j, 0 < M i j) : 0 < pm M :=
  Finset.sum_pos (fun _ _ => Finset.prod_pos fun _ _ => h _ _) ⟨1, Finset.mem_univ _⟩

lemma pm_mono {N : ℕ} (M M' : Fin N → Fin N → ℝ) (h : ∀ i j, 0 ≤ M i j) (h' : ∀ i j, M i j ≤ M' i j) : pm M ≤ pm M' :=
  Finset.sum_le_sum fun _ _ => Finset.prod_le_prod (fun _ _ => h _ _) fun _ _ => h' _ _

lemma pm_cont {N : ℕ} : Continuous (pm : (Fin N → Fin N → ℝ) → ℝ) := by
  unfold pm; fun_prop

lemma hyp_neg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hs : ∀ i j, M i j = M j i)
    (h0 : ∀ i j, 0 ≤ M i j) (hp : ∀ i j, i ≠ j → 0 < M i j) (c : Fin N → ℝ) (hc : ∀ i, 0 < c i)
    (hMc : ∀ i, 0 < ∑ j, M i j * c j)
    (hQ : ∀ y : Fin N → ℝ, ∑ i, y i * ∑ j, M i j * y j ≤ ∑ i, c i * (∑ j, M i j * y j)^2 / (∑ j, M i j * c j))
    (y : Fin N → ℝ) (hy : ∑ i, y i * ∑ j, M i j * c j = 0) :
    ∑ i, y i * ∑ j, M i j * y j ≤ 0 := by
  classical
  set p : Fin N → ℝ := fun i => (∑ j, M i j * c j) / c i with hpdef
  have pp : ∀ i, 0 < p i := fun i => div_pos (hMc i) (hc i)
  set q : Fin N → ℝ := fun i => Real.sqrt (p i) with hq
  have qp : ∀ i, 0 < q i := fun i => Real.sqrt_pos.mpr (pp i)
  have qq : ∀ i, q i * q i = p i := fun i => Real.mul_self_sqrt (pp i).le
  have qMc : ∀ i, ∑ j, M i j * c j = q i * q i * c i := fun i => by
    rw [qq]; simp only [hpdef]; field_simp [(hc i).ne']
  let T : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => M i j / (q i * q j)
  have hTa : ∀ i j, T i j = M i j / (q i * q j) := fun i j => rfl
  have hTh : T.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [hTa, hTa, hs i j, mul_comm (q i)]; simp
  have key : ∀ (z : Fin N → ℝ) (l : ℝ), (∑ i, z i ^ 2 = 1) → (∀ i, ∑ j, T i j * z j = l * z i) →
      l ≤ 0 ∨ ∃ t, ∀ i, z i = t * (q i * c i) := by
    intro z l hz hl
    have e1 : ∀ i, ∑ j, M i j * (z j / q j) = l * q i * z i := by
      intro i
      have := hl i
      calc ∑ j, M i j * (z j / q j) = q i * ∑ j, T i j * z j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [hTa]; field_simp [(qp i).ne', (qp j).ne']
        _ = _ := by rw [this]; ring
    have e2 := hQ (fun i => z i / q i)
    simp only [e1, qMc] at e2
    have e3 : ∑ i, z i / q i * (l * q i * z i) = l := by
      calc _ = ∑ i, l * z i ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            field_simp [(qp j).ne']
        _ = l := by rw [← Finset.mul_sum, hz, mul_one]
    have e4 : ∑ i, c i * (l * q i * z i)^2 / (q i * q i * c i) = l^2 := by
      calc _ = ∑ i, l^2 * z i ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            field_simp [(qp j).ne', (hc j).ne']
        _ = l^2 := by rw [← Finset.mul_sum, hz, mul_one]
    rw [e3, e4] at e2
    by_cases hl0 : l ≤ 0
    · exact Or.inl hl0
    right
    push Not at hl0
    have hl1 : 1 ≤ l := by nlinarith
    have e5 : ∑ i, ∑ j, M i j * (c i * c j) * (z i / (q i * c i) - z j / (q j * c j))^2 = 2 - 2 * l := by
      have a1 : ∀ i j, M i j * (c i * c j) * (z i / (q i * c i) - z j / (q j * c j))^2
          = (z i ^2 / (q i ^2 * c i)) * (M i j * c j) + (z j ^2 / (q j ^2 * c j)) * (M j i * c i)
            - 2 * (z i / q i * (M i j * (z j / q j))) := by
        intro i j
        rw [hs j i]
        field_simp [(qp i).ne', (hc i).ne', (qp j).ne', (hc j).ne']
        ring
      simp only [a1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => (z j ^2 / (q j ^2 * c j)) * (M j i * c i))]
      simp only [← Finset.mul_sum, e1, qMc]
      rw [e3]
      have a2 : ∑ i, z i ^2 / (q i ^2 * c i) * (q i * q i * c i) = 1 := by
        rw [← hz]; refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [(qp j).ne', (hc j).ne']
      rw [a2]; ring
    have nn : ∀ i j, 0 ≤ M i j * (c i * c j) * (z i / (q i * c i) - z j / (q j * c j))^2 := fun i j =>
      mul_nonneg (mul_nonneg (h0 i j) (mul_pos (hc i) (hc j)).le) (sq_nonneg _)
    have e6 : ∑ i, ∑ j, M i j * (c i * c j) * (z i / (q i * c i) - z j / (q j * c j))^2 = 0 :=
      le_antisymm (by rw [e5]; linarith) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn i j)
    rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨i0⟩⟩
    · exact ⟨0, fun i => (hN.false i).elim⟩
    refine ⟨z i0 / (q i0 * c i0), fun i => ?_⟩
    by_cases hi : i = i0
    · subst hi; field_simp [(qp i).ne', (hc i).ne']
    have e7 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => nn i j)).mp e6 i (Finset.mem_univ _)
    have e8 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp e7 i0 (Finset.mem_univ _)
    have e9 : (z i / (q i * c i) - z i0 / (q i0 * c i0)) = 0 := by
      have : M i i0 * (c i * c i0) ≠ 0 := (mul_pos (hp i i0 hi) (mul_pos (hc i) (hc i0))).ne'
      rcases mul_eq_zero.mp e8 with h | h
      · exact absurd h this
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
    have : z i / (q i * c i) = z i0 / (q i0 * c i0) := by linarith
    rw [← this]; field_simp [(qp i).ne', (hc i).ne']
  let b := hTh.eigenvectorBasis
  let Y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i => q i * y i)
  have hTb : ∀ k i, ∑ j, T i j * (b k) j = hTh.eigenvalues k * (b k) i := by
    intro k i
    have := congrFun (hTh.mulVec_eigenvectorBasis k) i
    simpa [Matrix.mulVec, dotProduct] using this
  have hbn : ∀ k, ∑ i, (b k) i ^ 2 = 1 := by
    intro k
    have := b.orthonormal.1 k
    rw [EuclideanSpace.norm_eq] at this
    have h2 : ∑ i, ‖(b k) i‖^2 = 1 := by
      have h3 := Real.sqrt_eq_one.mp this
      exact h3
    simpa using h2
  have hY : ∀ i, q i * y i = ∑ k, inner ℝ (b k) Y * (b k) i := by
    intro i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin N) => v i) (b.sum_repr' Y)
    simp at this
    exact this.symm
  have s2 : ∀ k, (inner ℝ (b k) Y : ℝ) = ∑ i, (b k) i * (q i * y i) := by
    intro k
    simp [PiLp.inner_apply, Y, mul_comm]
  have fin : ∑ i, y i * ∑ j, M i j * y j = ∑ k, hTh.eigenvalues k * (inner ℝ (b k) Y)^2 := by
    have s1 : ∀ i, ∑ j, M i j * y j = q i * ∑ k, inner ℝ (b k) Y * (hTh.eigenvalues k * (b k) i) := by
      intro i
      calc ∑ j, M i j * y j = q i * ∑ j, T i j * (q j * y j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [hTa]; field_simp [(qp i).ne', (qp j).ne']
        _ = q i * ∑ k, inner ℝ (b k) Y * ∑ j, T i j * (b k) j := by
            congr 1
            simp only [hY, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by simp only [hTb]
    calc ∑ i, y i * ∑ j, M i j * y j = ∑ i, ∑ k, hTh.eigenvalues k * inner ℝ (b k) Y * ((b k) i * (q i * y i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [s1, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, ← s2]; ring
  rw [fin]
  refine Finset.sum_nonpos fun k _ => ?_
  rcases key (b k) (hTh.eigenvalues k) (hbn k) (hTb k) with h | ⟨t, ht⟩
  · exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
  · have : (inner ℝ (b k) Y : ℝ) = 0 := by
      rw [s2]
      calc _ = t * ∑ i, y i * ∑ j, M i j * c j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [ht, qMc]; ring
        _ = 0 := by rw [hy, mul_zero]
    rw [this]; simp

open Matrix in
lemma AF0 : ∀ (k : ℕ) (C : Fin k → Fin (k+2) → ℝ), (∀ i j, 0 < C i j) → ∀ u v : Fin (k+2) → ℝ, (∀ i, 0 < v i) →
    pm (vecCons u (vecCons u C)) * pm (vecCons v (vecCons v C)) ≤ pm (vecCons u (vecCons v C)) ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro C hC u v hv
    have : ∀ a b : Fin 2 → ℝ, pm (vecCons a (vecCons b C)) = a 0 * b 1 + a 1 * b 0 := by
      intro a b
      rw [pm_succ, Fin.sum_univ_two, pm_succ, pm_succ]
      simp [pm]
    rw [this, this, this]
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  | succ k ih =>
    intro C hC u v hv
    set c := C 0 with hc
    set C' : Fin k → Fin (k+3) → ℝ := fun i => C i.succ with hC'
    have hCC : C = vecCons c C' := by
      funext i; refine Fin.cases rfl (fun a => rfl) i
    set B : (Fin (k+3) → ℝ) → (Fin (k+3) → ℝ) → ℝ := fun a b => pm (vecCons a (vecCons b C)) with hB
    set G : (Fin (k+3) → ℝ) → (Fin (k+3) → ℝ) → Fin (k+3) → ℝ := fun a b i =>
      pm (vecCons (fun r => a (i.succAbove r)) (vecCons (fun r => b (i.succAbove r)) (fun e r => C' e (i.succAbove r)))) with hG
    have gen : ∀ a b d, pm (vecCons a (vecCons b (vecCons d C'))) = ∑ i, a i * G b d i := by
      intro a b d
      rw [pm_succ]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (fun i r => (vecCons a (vecCons b (vecCons d C')) : Fin (k+3) → Fin (k+3) → ℝ) (Fin.succ i) (j.succAbove r)) =
        (vecCons (fun r => b (j.succAbove r)) (vecCons (fun r => d (j.succAbove r)) (fun e r => C' e (j.succAbove r)))) := by
        funext e; refine Fin.cases rfl (fun e => ?_) e; refine Fin.cases rfl (fun e => rfl) e
      rw [this]; rfl
    have hBG : ∀ a b, B a b = ∑ i, a i * G b c i := by
      intro a b; simp only [hB]; rw [hCC]; exact gen a b c
    have h20 : (Fin.succ (Fin.succ 0) : Fin (k+3)) = 2 := rfl
    have hsym : ∀ a b, B a b = B b a := by
      intro a b
      simp only [hB]
      rw [← pm_perm _ (Equiv.swap 0 1)]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · rw [Equiv.swap_apply_of_ne_of_ne]
          · rfl
          · exact Fin.succ_ne_zero _
          · intro h; have := congrArg Fin.val h; simp at this
    set M : Matrix (Fin (k+3)) (Fin (k+3)) ℝ := Matrix.of fun i j => B (Pi.single i 1) (Pi.single j 1) with hM
    have hs1 : ∀ i b, B (Pi.single i 1) b = G b c i := by
      intro i b; rw [hBG]; simp [Pi.single_apply]
    have hMG : ∀ b i, ∑ j, M i j * b j = G b c i := by
      intro b i
      rw [← hs1, hsym, hBG]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hs1, hsym]; simp [hM, mul_comm]
    have hBM : ∀ a b, B a b = ∑ i, a i * ∑ j, M i j * b j := by
      intro a b; rw [hBG]; simp only [hMG]
    have hcp : ∀ j, 0 < c j := fun j => hC 0 j
    have hGp : ∀ (b : Fin (k+3) → ℝ), (∀ i, 0 < b i) → ∀ i, 0 < G b c i := by
      intro b hb i
      apply pm_pos
      intro a r
      refine Fin.cases ?_ (fun a => ?_) a
      · exact hb _
      · refine Fin.cases ?_ (fun a => ?_) a
        · exact hcp _
        · exact hC _ _
    have hneg := hyp_neg M (fun i j => hsym _ _) (fun i j => by
        apply pm_nonneg
        intro a r
        refine Fin.cases ?_ (fun a => ?_) a
        · simp only [cons_val_zero, Pi.single_apply]; split_ifs <;> norm_num
        · refine Fin.cases ?_ (fun a => ?_) a
          · simp only [cons_val_succ, cons_val_zero, Pi.single_apply]; split_ifs <;> norm_num
          · exact (hC _ _).le) (fun i j hij => by
        change 0 < B (Pi.single i 1) (Pi.single j 1)
        rw [hs1]
        simp only [hG]
        rw [pm_succ]
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
        apply Finset.sum_pos'
        · intro r _
          apply mul_nonneg
          · simp only [cons_val_zero, Pi.single_apply]; split_ifs <;> norm_num
          · apply pm_nonneg
            intro a r
            simp only [cons_val_succ]
            refine Fin.cases ?_ (fun a => ?_) a
            · exact (hcp _).le
            · exact (hC _ _).le
        · refine ⟨r, Finset.mem_univ _, ?_⟩
          apply mul_pos
          · simp [hr]
          · apply pm_pos
            intro a r
            simp only [cons_val_succ]
            refine Fin.cases ?_ (fun a => ?_) a
            · exact (hcp _)
            · exact (hC _ _)) c hcp (fun i => by rw [hMG]; exact hGp c hcp i) (fun y => by
        simp only [hMG]
        have e1 : ∑ i, y i * G y c i = ∑ i, c i * G y y i := by
          rw [← gen, ← gen]
          let e : Equiv.Perm (Fin (k+3)) := Equiv.swap 0 2
          rw [← pm_perm _ e]
          congr 1
          funext i
          refine Fin.cases ?_ (fun i => ?_) i
          · simp [e]
          · refine Fin.cases ?_ (fun i => ?_) i
            · simp only [e]; rw [Equiv.swap_apply_of_ne_of_ne]
              · rfl
              · exact Fin.succ_ne_zero _
              · intro h; rw [← h20] at h; exact Fin.succ_ne_zero _ (Fin.succ_injective _ h).symm
            · refine Fin.cases ?_ (fun i => ?_) i
              · rw [h20]; simp [e]
              · simp only [e]; rw [Equiv.swap_apply_of_ne_of_ne]
                · rfl
                · exact Fin.succ_ne_zero _
                · intro h; rw [← h20] at h
                  exact Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ h))
        rw [e1]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [le_div_iff₀ (hGp c hcp i)]
        have := ih (fun e r => C' e (i.succAbove r)) (fun _ _ => hC _ _) (fun r => y (i.succAbove r)) (fun r => c (i.succAbove r)) (fun r => hcp _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left this (hcp i).le)
    simp only [← hBM] at hneg
    have hBc : 0 < B v c := by
      rw [hBG]; exact Finset.sum_pos (fun i _ => mul_pos (hv i) (hGp c hcp i)) ⟨0, Finset.mem_univ _⟩
    have hBv : 0 < B v v := by
      rw [hBG]; exact Finset.sum_pos (fun i _ => mul_pos (hv i) (hGp v hv i)) ⟨0, Finset.mem_univ _⟩
    set l := B u c / B v c with hl
    have lin : ∀ w, B (fun i => u i - l * v i) w = B u w - l * B v w := by
      intro w; rw [hBG, hBG, hBG, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 := hneg (fun i => u i - l * v i) (by rw [lin, hl]; field_simp; ring)
    rw [lin, hsym u, hsym v, lin, lin] at h2
    change B u u * B v v ≤ B u v ^ 2
    rw [hsym v u] at h2
    nlinarith [sq_nonneg (l * B v v - B u v), mul_le_mul_of_nonneg_right h2 hBv.le]

open Matrix in
lemma AF1 {N : ℕ} (M : Fin N → Fin N → ℝ) (hM : ∀ i j, 0 < M i j) (a b : Fin N) (hab : a ≠ b) (u v : Fin N → ℝ)
    (hv : ∀ i, 0 < v i) :
    pm (Function.update (Function.update M a u) b u) * pm (Function.update (Function.update M a v) b v) ≤
      pm (Function.update (Function.update M a u) b v) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := by
    have h1 := a.isLt; have h2 := b.isLt
    have h3 : a.val ≠ b.val := fun h => hab (Fin.ext h)
    exact ⟨N - 2, by omega⟩
  let e1 : Equiv.Perm (Fin (k+2)) := Equiv.swap 0 a
  let e2 : Equiv.Perm (Fin (k+2)) := Equiv.swap (e1 1) b
  let e : Equiv.Perm (Fin (k+2)) := e1.trans e2
  have h1 : e1 1 ≠ a := by
    intro h
    have : e1 1 = e1 0 := by rw [h]; simp [e1]
    have := e1.injective this
    simp at this
  have e0 : e 0 = a := by
    simp only [e, Equiv.trans_apply]
    have : e1 0 = a := by simp [e1]
    rw [this]; simp only [e2]; rw [Equiv.swap_apply_of_ne_of_ne h1.symm hab]
  have e1' : e 1 = b := by simp [e, e2]
  have key : ∀ x y : Fin (k+2) → ℝ, pm (Function.update (Function.update M a x) b y) =
      pm (vecCons x (vecCons y (fun i => M (e i.succ.succ)))) := by
    intro x y
    rw [← pm_perm _ e]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [e0, Function.update_of_ne hab, Function.update_self]; rfl
    · refine Fin.cases ?_ (fun i => ?_) i
      · have : (Fin.succ 0 : Fin (k+2)) = 1 := rfl
        rw [this, e1', Function.update_self]; rfl
      · rw [Function.update_of_ne, Function.update_of_ne]
        · rfl
        · rw [← e0]; intro h; have := e.injective h; exact Fin.succ_ne_zero _ this
        · rw [← e1']; intro h; have := e.injective h; have := congrArg Fin.val this; simp at this
  rw [key, key, key]
  exact AF0 k _ (fun _ _ => hM _ _) u v hv

lemma AF {N : ℕ} (M : Fin N → Fin N → ℝ) (hM : ∀ i j, 0 ≤ M i j) (a b : Fin N) (hab : a ≠ b) (u v : Fin N → ℝ)
    (hv : ∀ i, 0 ≤ v i) :
    pm (Function.update (Function.update M a u) b u) * pm (Function.update (Function.update M a v) b v) ≤
      pm (Function.update (Function.update M a u) b v) ^ 2 := by
  let Me : ℝ → Fin N → Fin N → ℝ := fun ε i j => M i j + ε
  let ve : ℝ → Fin N → ℝ := fun ε j => v j + ε
  have c1 : Continuous Me := by fun_prop
  have c2 : Continuous ve := by fun_prop
  have f1 : Continuous fun ε => pm (Function.update (Function.update (Me ε) a u) b u) * pm (Function.update (Function.update (Me ε) a (ve ε)) b (ve ε)) :=
    (pm_cont.comp ((c1.update a continuous_const).update b continuous_const)).mul (pm_cont.comp ((c1.update a c2).update b c2))
  have f2 : Continuous fun ε => pm (Function.update (Function.update (Me ε) a u) b (ve ε)) ^ 2 :=
    (pm_cont.comp ((c1.update a continuous_const).update b c2)).pow 2
  have := le_of_tendsto_of_tendsto (f1.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (f2.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
      AF1 (Me ε) (fun i j => add_pos_of_nonneg_of_pos (hM i j) hε) a b hab u (ve ε) (fun i => add_pos_of_nonneg_of_pos (hv i) hε))
  simpa [Me, ve] using this

lemma upd_swap {N : ℕ} (M : Fin N → Fin N → ℝ) (a b : Fin N) (hab : a ≠ b) (u v : Fin N → ℝ) :
    pm (Function.update (Function.update M a u) b v) = pm (Function.update (Function.update M a v) b u) := by
  rw [← pm_perm _ (Equiv.swap a b)]
  congr 1
  funext i
  by_cases h1 : i = a
  · subst h1; rw [Equiv.swap_apply_left, Function.update_self, Function.update_of_ne hab, Function.update_self]
  by_cases h2 : i = b
  · subst h2; rw [Equiv.swap_apply_right, Function.update_self, Function.update_of_ne hab, Function.update_self]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h1]

def bl {N : ℕ} (M : Fin N → Fin N → ℝ) (T : Finset (Fin N)) (z : Fin N → ℝ) : Fin N → Fin N → ℝ :=
  fun i => if i ∈ T then z else M i

lemma bl_insert {N : ℕ} (M : Fin N → Fin N → ℝ) (T : Finset (Fin N)) (z : Fin N → ℝ) (e : Fin N) :
    bl M (insert e T) z = Function.update (bl M T z) e z := by
  funext i
  by_cases h : i = e
  · subst h; simp [bl]
  · rw [Function.update_of_ne h]; simp [bl, h]

lemma bl_base {N : ℕ} (M : Fin N → Fin N → ℝ) (S T : Finset (Fin N)) (w z : Fin N → ℝ) (e : Fin N) (he : e ∈ S) (heT : e ∉ T) :
    bl (bl M S w) T z = Function.update (bl (bl M S w) T z) e w := by
  funext i
  by_cases h : i = e
  · subst h; simp [bl, he, heT]
  · rw [Function.update_of_ne h]

lemma bl_nonneg {N : ℕ} (M : Fin N → Fin N → ℝ) (T : Finset (Fin N)) (z : Fin N → ℝ) (hM : ∀ i j, 0 ≤ M i j) (hz : ∀ j, 0 ≤ z j) :
    ∀ i j, 0 ≤ bl M T z i j := by
  intro i j; unfold bl; split_ifs
  · exact hz j
  · exact hM i j

lemma upd_nonneg {N : ℕ} (M : Fin N → Fin N → ℝ) (e : Fin N) (z : Fin N → ℝ) (hM : ∀ i j, 0 ≤ M i j) (hz : ∀ j, 0 ≤ z j) :
    ∀ i j, 0 ≤ Function.update M e z i j := by
  intro i j
  by_cases h : i = e
  · subst h; simpa using hz j
  · rw [Function.update_of_ne h]; exact hM i j

lemma bl_sym {N : ℕ} (M : Fin N → Fin N → ℝ) (S : Finset (Fin N)) (w u : Fin N → ℝ) (a e : Fin N) (ha : a ∈ S) (he : e ∈ S) :
    pm (Function.update (bl M S w) e u) = pm (Function.update (bl M S w) a u) := by
  by_cases h : a = e
  · subst h; rfl
  have h1 : Function.update (bl M S w) e u = Function.update (Function.update (bl M S w) a w) e u := by
    congr 1
    funext i
    by_cases hi : i = a
    · subst hi; simp [bl, ha]
    · rw [Function.update_of_ne hi]
  have h2 : Function.update (bl M S w) a u = Function.update (Function.update (bl M S w) a u) e w := by
    funext i
    by_cases hi : i = e
    · subst hi; rw [Function.update_of_ne (Ne.symm h)]; simp [bl, he]
    · rw [Function.update_of_ne hi]
  rw [h1, h2, upd_swap _ _ _ h]

lemma tele {N : ℕ} (M : Fin N → Fin N → ℝ) (hM : ∀ i j, 0 ≤ M i j) (S : Finset (Fin N)) (w u : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (a : Fin N) (ha : a ∈ S) (s : ℝ) (hs : 0 < s)
    (z : Fin N → ℝ) (hz : z = fun j => 1 * w j + s * u j) (hc0 : 0 < pm (bl M S w)) :
    ∀ T ⊆ S, pm (bl M S w) ≤ pm (bl (bl M S w) T z) ∧
      (∀ e ∈ S, e ∉ T → pm (Function.update (bl (bl M S w) T z) e u) * pm (bl M S w) ≤ pm (bl (bl M S w) T z) * pm (Function.update (bl M S w) a u)) ∧
      pm (bl (bl M S w) T z) ≤ pm (bl M S w) * (1 + s * (pm (Function.update (bl M S w) a u) / pm (bl M S w))) ^ T.card := by
  have hz0 : ∀ j, 0 ≤ z j := fun j => by rw [hz]; have := hw j; have := mul_nonneg hs.le (hu j); simp only; linarith
  have hB := bl_nonneg M S w hM hw
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have : bl (bl M S w) ∅ z = bl M S w := by funext i; simp [bl]
    rw [this]
    refine ⟨le_refl _, fun e he _ => ?_, by simp⟩
    rw [bl_sym M S w u a e ha he, mul_comm]
  | insert f T hf ih =>
    intro hT
    have hfS : f ∈ S := hT (Finset.mem_insert_self _ _)
    obtain ⟨i1, i2, i3⟩ := ih (fun x hx => hT (Finset.mem_insert_of_mem hx))
    have hBT := bl_nonneg _ T z hB hz0
    have eK : pm (bl (bl M S w) (insert f T) z) = pm (bl (bl M S w) T z) + s * pm (Function.update (bl (bl M S w) T z) f u) := by
      rw [bl_insert, hz, pm_lin, ← hz, ← bl_base M S T w z f hfS hf, one_mul]
    have L0 : 0 ≤ pm (Function.update (bl (bl M S w) T z) f u) := pm_nonneg _ (upd_nonneg _ _ _ hBT hu)
    have i2f := i2 f hfS hf
    have Kpos := lt_of_lt_of_le hc0 i1
    refine ⟨by rw [eK]; nlinarith [mul_nonneg hs.le L0], ?_, ?_⟩
    · intro e he heT
      have hef : e ≠ f := fun h => heT (h ▸ Finset.mem_insert_self _ _)
      have heT' : e ∉ T := fun h => heT (Finset.mem_insert_of_mem h)
      have hAF := AF (bl (bl M S w) T z) hBT f e hef.symm u w hw
      have e0 : bl (bl M S w) T z = Function.update (bl (bl M S w) T z) f w := bl_base M S T w z f hfS hf
      have e00 : bl (bl M S w) T z = Function.update (bl (bl M S w) T z) e w := bl_base M S T w z e he heT'
      have e1 : pm (Function.update (Function.update (bl (bl M S w) T z) f w) e w) = pm (bl (bl M S w) T z) := by
        rw [← e0, ← e00]
      have e2 : pm (Function.update (Function.update (bl (bl M S w) T z) f u) e w) = pm (Function.update (bl (bl M S w) T z) e u) := by
        rw [upd_swap _ _ _ hef.symm, ← e0]
      have e3 : pm (Function.update (bl (bl M S w) (insert f T) z) e u) = pm (Function.update (bl (bl M S w) T z) e u)
          + s * pm (Function.update (Function.update (bl (bl M S w) T z) f u) e u) := by
        rw [bl_insert, Function.update_comm hef.symm, hz, pm_lin, ← hz, Function.update_comm hef, ← e0, one_mul, Function.update_comm hef]
      have e4 : pm (bl (bl M S w) (insert f T) z) = pm (bl (bl M S w) T z) + s * pm (Function.update (bl (bl M S w) T z) e u) := by
        rw [eK]; congr 2
        rw [← e2]; congr 1
        rw [Function.update_comm hef.symm, ← e00]
      rw [e1, e2] at hAF
      have i2e := i2 e he heT'
      rw [e3, e4]
      set K := pm (bl (bl M S w) T z)
      set L := pm (Function.update (bl (bl M S w) T z) e u)
      set F := pm (Function.update (Function.update (bl (bl M S w) T z) f u) e u)
      set c0 := pm (bl M S w)
      set c1 := pm (Function.update (bl M S w) a u)
      have Lnn : 0 ≤ L := pm_nonneg _ (upd_nonneg _ _ _ hBT hu)
      have : K * ((L + s * F) * c0) ≤ K * ((K + s * L) * c1) := by
        nlinarith [mul_le_mul_of_nonneg_left i2e Kpos.le, mul_le_mul_of_nonneg_left hAF (mul_pos hs hc0).le, mul_le_mul_of_nonneg_left i2e (mul_nonneg hs.le Lnn)]
      exact le_of_mul_le_mul_left this Kpos
    · rw [eK, Finset.card_insert_of_notMem hf, pow_succ]
      set K := pm (bl (bl M S w) T z)
      set L := pm (Function.update (bl (bl M S w) T z) f u)
      set c0 := pm (bl M S w)
      set c1 := pm (Function.update (bl M S w) a u)
      have hc1 : 0 ≤ c1 := pm_nonneg _ (upd_nonneg _ _ _ hB hu)
      have hL : L ≤ K * (c1 / c0) := by rw [← mul_div_assoc, le_div_iff₀ hc0]; exact i2f
      have h1 : 0 ≤ 1 + s * (c1 / c0) := by positivity
      calc K + s * L ≤ K * (1 + s * (c1/c0)) := by nlinarith [mul_le_mul_of_nonneg_left hL hs.le]
        _ ≤ (c0 * (1 + s * (c1/c0)) ^ T.card) * (1 + s * (c1/c0)) := mul_le_mul_of_nonneg_right i3 h1
        _ = _ := by ring

lemma K_ins {N : ℕ} (M : Fin N → Fin N → ℝ) (S T : Finset (Fin N)) (w u z : Fin N → ℝ) (s : ℝ)
    (hz : z = fun j => 1 * w j + s * u j) (f : Fin N) (hfS : f ∈ S) (hf : f ∉ T) :
    pm (bl (bl M S w) (insert f T) z) = pm (bl (bl M S w) T z) + s * pm (Function.update (bl (bl M S w) T z) f u) := by
  rw [bl_insert, hz, pm_lin, ← hz, ← bl_base M S T w z f hfS hf, one_mul]

lemma L_ins {N : ℕ} (M : Fin N → Fin N → ℝ) (S T : Finset (Fin N)) (w u z : Fin N → ℝ) (s : ℝ)
    (hz : z = fun j => 1 * w j + s * u j) (f e : Fin N) (hfS : f ∈ S) (hf : f ∉ T) (hef : e ≠ f) :
    pm (Function.update (bl (bl M S w) (insert f T) z) e u) = pm (Function.update (bl (bl M S w) T z) e u)
          + s * pm (Function.update (Function.update (bl (bl M S w) T z) f u) e u) := by
  have e0 : bl (bl M S w) T z = Function.update (bl (bl M S w) T z) f w := bl_base M S T w z f hfS hf
  rw [bl_insert, Function.update_comm hef.symm, hz, pm_lin, ← hz, Function.update_comm hef, ← e0, one_mul, Function.update_comm hef]

lemma L_sym {N : ℕ} (M : Fin N → Fin N → ℝ) (S T : Finset (Fin N)) (w u z : Fin N → ℝ)
    (f e : Fin N) (hfS : f ∈ S) (hf : f ∉ T) (heS : e ∈ S) (he : e ∉ T) (hef : e ≠ f) :
    pm (Function.update (bl (bl M S w) T z) e u) = pm (Function.update (bl (bl M S w) T z) f u) := by
  have e0 : bl (bl M S w) T z = Function.update (bl (bl M S w) T z) f w := bl_base M S T w z f hfS hf
  have e00 : bl (bl M S w) T z = Function.update (bl (bl M S w) T z) e w := bl_base M S T w z e heS he
  have h1 := upd_swap (bl (bl M S w) T z) f e hef.symm w u
  rw [← e0] at h1
  rw [h1]; congr 1
  rw [Function.update_comm hef.symm, ← e00]

lemma tele0 {N : ℕ} (M : Fin N → Fin N → ℝ) (hM : ∀ i j, 0 ≤ M i j) (S : Finset (Fin N)) (w u : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (a : Fin N) (ha : a ∈ S) (s : ℝ) (hs : 0 < s)
    (z : Fin N → ℝ) (hz : z = fun j => 1 * w j + s * u j) :
    ∀ T ⊆ S, pm (bl (bl M S w) T z) ≤ pm (bl M S w) + T.card * (s * pm (Function.update (bl M S z) a u)) := by
  have hwz : ∀ j, w j ≤ z j := fun j => by rw [hz]; have := mul_nonneg hs.le (hu j); simp only; linarith
  have hz0 : ∀ j, 0 ≤ z j := fun j => (hw j).trans (hwz j)
  have hB := bl_nonneg M S w hM hw
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have : bl (bl M S w) ∅ z = bl M S w := by funext i; simp [bl]
    rw [this]; simp
  | insert f T hf ih =>
    intro hT
    have hfS : f ∈ S := hT (Finset.mem_insert_self _ _)
    have i1 := ih (fun x hx => hT (Finset.mem_insert_of_mem hx))
    rw [K_ins M S T w u z s hz f hfS hf, Finset.card_insert_of_notMem hf]
    have : pm (Function.update (bl (bl M S w) T z) f u) ≤ pm (Function.update (bl M S z) a u) := by
      rw [← bl_sym M S z u a f ha hfS]
      apply pm_mono
      · exact upd_nonneg _ _ _ (bl_nonneg _ _ _ hB hz0) hu
      · intro i j
        by_cases h : i = f
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
          have hTS : i ∈ T → i ∈ S := fun hi => hT (Finset.mem_insert_of_mem hi)
          by_cases h1 : i ∈ T
          · simp [bl, h1, hTS h1]
          · by_cases h2 : i ∈ S
            · simp [bl, h1, h2, hwz]
            · simp [bl, h1, h2]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left this hs.le]

lemma step {N : ℕ} (M : Fin N → Fin N → ℝ) (hM : ∀ i j, 0 ≤ M i j) (S : Finset (Fin N)) (w u : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (a : Fin N) (ha : a ∈ S) (k : ℕ) (hk : 1 ≤ k) (hS : S.card = k + 1)
    (β : ℝ) (hβ : 0 < β) (h : ∀ s : ℝ, 0 < s → β * ((k:ℝ)+1)^(k+1) * s ≤ pm (bl M S (fun j => 1 * w j + s * u j))) :
    β * (k:ℝ)^k ≤ pm (Function.update (bl M S w) a u) ∧
    (pm (Function.update (bl M S w) a u) = β * (k:ℝ)^k → ∃ s : ℝ, 0 < s ∧
      pm (bl M S (fun j => 1 * w j + s * u j)) = β * ((k:ℝ)+1)^(k+1) * s ∧
      ∀ f ∈ S, f ≠ a → pm (Function.update (Function.update (bl M S (fun j => 1 * w j + s * u j)) f u) a u) *
         pm (bl M S (fun j => 1 * w j + s * u j)) = pm (Function.update (bl M S (fun j => 1 * w j + s * u j)) a u) ^ 2) := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hB := bl_nonneg M S w hM hw
  have hSS : ∀ z, bl (bl M S w) S z = bl M S z := by
    intro z; funext i; by_cases hi : i ∈ S <;> simp [bl, hi]
  rcases (pm_nonneg _ hB).eq_or_lt with hc0 | hc0
  · have h1 : β * ((k:ℝ)+1)^k ≤ pm (Function.update (bl M S w) a u) := by
      have cz : Continuous fun ε : ℝ => (fun j => 1 * w j + ε * u j) := by fun_prop
      have c1 : Continuous fun ε : ℝ => bl M S (fun j => 1 * w j + ε * u j) := by
        apply continuous_pi; intro i
        by_cases hi : i ∈ S
        · simp only [bl, hi, if_true]; exact cz
        · simp only [bl, hi, if_false]; exact continuous_const
      have c2 : Continuous fun ε : ℝ => pm (Function.update (bl M S (fun j => 1 * w j + ε * u j)) a u) :=
        pm_cont.comp (c1.update a continuous_const)
      have := ge_of_tendsto (c2.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => by
          have t1 := tele0 M hM S w u hw hu a ha ε hε _ rfl S (Finset.Subset.refl _)
          have t2 := h ε hε
          rw [hSS, ← hc0, hS] at t1
          have t3 := t2.trans t1
          have : (ε * ((k:ℝ)+1)) * (β * ((k:ℝ)+1)^k) ≤ (ε * ((k:ℝ)+1)) * pm (Function.update (bl M S (fun j => 1 * w j + ε * u j)) a u) := by
            push_cast at t3
            calc _ = β * ((k:ℝ)+1)^(k+1) * ε := by ring
              _ ≤ _ := t3
              _ = _ := by ring
          exact le_of_mul_le_mul_left this (by positivity))
      simpa using this
    have h2 : β * (k:ℝ)^k < β * ((k:ℝ)+1)^k := by
      apply mul_lt_mul_of_pos_left _ hβ
      exact pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
    exact ⟨h2.le.trans h1, fun h3 => absurd h3 (by linarith)⟩
  have T := fun s hs => tele M hM S w u hw hu a ha s hs _ rfl hc0
  have hc1 : 0 ≤ pm (Function.update (bl M S w) a u) := pm_nonneg _ (upd_nonneg _ _ _ hB hu)
  have hc1' : 0 < pm (Function.update (bl M S w) a u) := by
    rcases hc1.eq_or_lt with h0 | h0
    · exfalso
      set P := β * ((k:ℝ)+1)^(k+1) with hP
      have hPp : 0 < P := by positivity
      have hs : 0 < 2 * pm (bl M S w) / P := by positivity
      have t1 := (T _ hs S (Finset.Subset.refl _)).2.2
      have t2 := h _ hs
      rw [hSS, ← h0] at t1
      have : P * (2 * pm (bl M S w) / P) = 2 * pm (bl M S w) := by field_simp
      rw [this] at t2
      simp only [zero_div, mul_zero, add_zero, one_pow, mul_one] at t1
      linarith
    · exact h0
  set c0 := pm (bl M S w) with hc0d
  set c1 := pm (Function.update (bl M S w) a u) with hc1d
  have hs : 0 < c0 / (k * c1) := by positivity
  have t1 := (T _ hs S (Finset.Subset.refl _)).2.2
  have t2 := h _ hs
  rw [hSS, hS] at t1
  have e1 : 1 + c0 / (k * c1) * (c1 / c0) = ((k:ℝ)+1)/k := by field_simp
  have e2 : c0 * (1 + c0 / (k * c1) * (c1 / c0)) ^ (k+1) = (((k:ℝ)+1)^(k+1) * (c0/(k*c1))) * (c1 / k^k) := by
    rw [e1, div_pow]; field_simp; ring
  have hpp : 0 < ((k:ℝ)+1)^(k+1) * (c0/(k*c1)) := by positivity
  have hkk : (0:ℝ) < (k:ℝ)^k := by positivity
  refine ⟨?_, fun heq => ⟨c0 / (k*c1), hs, ?_, ?_⟩⟩
  · rw [e2] at t1
    have t3 := t2.trans t1
    have : β ≤ c1 / k^k := by
      apply le_of_mul_le_mul_left _ hpp
      calc _ = _ := by ring
        _ ≤ _ := t3
    exact (le_div_iff₀ hkk).mp this
  · apply le_antisymm _ t2
    refine t1.trans (le_of_eq ?_)
    rw [e2, heq]; field_simp
  · have hK : pm (bl M S (fun j => 1 * w j + c0 / (k*c1) * u j)) = c0 * (1 + c0 / (k * c1) * (c1 / c0)) ^ (k+1) := by
      apply le_antisymm t1
      refine le_trans (le_of_eq ?_) t2
      rw [e2, heq]; field_simp
    intro f hf hfa
    set s := c0 / (k*c1) with hsd
    set z : Fin N → ℝ := fun j => 1 * w j + s * u j with hz
    set T' := (S.erase a).erase f with hT'
    have fT' : f ∉ T' := by simp [T']
    have aT' : a ∉ T' := by simp [T']
    have i1 : insert f T' = S.erase a := Finset.insert_erase (Finset.mem_erase.mpr ⟨hfa, hf⟩)
    have i2 : insert a (insert f T') = S := by rw [i1]; exact Finset.insert_erase ha
    have a1 : a ∉ insert f T' := by rw [i1]; simp
    have sub1 : insert f T' ⊆ S := by rw [i1]; exact Finset.erase_subset _ _
    have sub2 : T' ⊆ S := (Finset.subset_insert _ _).trans sub1
    have cT : (insert f T').card = k := by rw [i1, Finset.card_erase_of_mem ha, hS]; rfl
    have cT' : T'.card = k - 1 := by
      have := Finset.card_insert_of_notMem fT'; omega
    obtain ⟨p1, p2, p3⟩ := T s hs _ sub1
    obtain ⟨q1, q2, q3⟩ := T s hs _ sub2
    have r1 := K_ins M S (insert f T') w u z s hz a ha a1
    have r2 := K_ins M S T' w u z s hz f hf fT'
    have r3 := L_ins M S T' w u z s hz f a hf fT' hfa.symm
    have r4 := L_sym M S T' w u z f a hf fT' ha aT' hfa.symm
    have g1 : pm (Function.update (bl M S z) a u) = pm (Function.update (bl (bl M S w) (insert f T') z) a u) := by
      congr 1; rw [i1]; funext i
      by_cases h1 : i = a
      · subst h1; simp
      · rw [Function.update_of_ne h1, Function.update_of_ne h1]
        by_cases h3 : i ∈ S <;> simp [bl, h1, h3]
    have g2 : pm (Function.update (Function.update (bl M S z) f u) a u) = pm (Function.update (Function.update (bl (bl M S w) T' z) f u) a u) := by
      congr 1
      funext i
      by_cases h1 : i = a
      · subst h1; simp
      by_cases h2 : i = f
      · subst h2; rw [Function.update_of_ne h1, Function.update_of_ne h1]; simp
      rw [Function.update_of_ne h1, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h2]
      by_cases h3 : i ∈ S <;> simp [bl, T', h1, h2, h3]
    rw [i2, hSS] at r1
    have p2' := p2 a ha a1
    have q2' := q2 f hf fT'
    rw [g1, g2, r1]
    rw [r1] at hK
    rw [cT] at p3
    rw [cT'] at q3
    set ρ := 1 + s * (c1 / c0) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hk1 : ρ ^ k = ρ ^ (k-1) * ρ := by rw [← pow_succ]; congr 1; omega
    rw [r4] at r3
    change _ * c0 ≤ _ * c1 at p2'
    change _ * c0 ≤ _ * c1 at q2'
    set K1 := pm (bl (bl M S w) (insert f T') z)
    set L1 := pm (Function.update (bl (bl M S w) (insert f T') z) a u)
    set K' := pm (bl (bl M S w) T' z)
    set L' := pm (Function.update (bl (bl M S w) T' z) f u)
    set F := pm (Function.update (Function.update (bl (bl M S w) T' z) f u) a u)
    have aux : ∀ K L R : ℝ, L * c0 ≤ K * c1 → K ≤ R → K + s * L = R * ρ → L * c0 = K * c1 ∧ K = R := by
      intro K L R h1 h2 h3
      have hρc : ρ * c0 = c0 + s * c1 := by rw [hρ]; field_simp
      have h4 : (K + s * L) * c0 = R * (c0 + s * c1) := by rw [h3, ← hρc]; ring
      have h5 : K = R := by
        apply le_antisymm h2
        by_contra hlt; push Not at hlt
        nlinarith [mul_le_mul_of_nonneg_left h1 hs.le, mul_pos hs hc1', mul_lt_mul_of_pos_right hlt (show 0 < c0 + s * c1 by positivity)]
      refine ⟨?_, h5⟩
      rw [← h5] at h4
      have : s * (L * c0) = s * (K * c1) := by linarith
      exact mul_left_cancel₀ hs.ne' this
    obtain ⟨u1, u2⟩ := aux K1 L1 (c0 * ρ^k) p2' p3 (by rw [hK]; ring)
    obtain ⟨v1, v2⟩ := aux K' L' (c0 * ρ^(k-1)) q2' q3 (by rw [← r2, u2, hk1]; ring)
    have v3 : F * c0 = L' * c1 := by
      rw [r3, r2] at u1
      have : s * (F * c0) = s * (L' * c1) := by linarith
      exact mul_left_cancel₀ hs.ne' this
    have v4 : F * K' = L' ^ 2 := by
      have : (F * K') * c0 = (L'^2) * c0 := by
        calc _ = (F * c0) * K' := by ring
          _ = L' * (K' * c1) := by rw [v3]; ring
          _ = _ := by rw [← v1]; ring
      exact mul_right_cancel₀ hc0.ne' this
    rw [r3, r2]
    linear_combination v4

lemma stage {N : ℕ} (M : Fin N → Fin N → ℝ) (hM : ∀ i j, 0 ≤ M i j) : ∀ (k : ℕ) (S : Finset (Fin N)), S.card = k + 1 →
    ∀ b : ℝ, 0 < b → (∀ x : Fin N → ℝ, (∀ i, 0 < x i) → b * ((k:ℝ)+1)^(k+1) * ∏ i ∈ S, x i ≤ pm (bl M S (fun c => ∑ i ∈ S, x i * M i c))) →
    b ≤ pm M ∧ ∀ a ∈ S, pm M = b → ∃ x : Fin N → ℝ, (∀ i, 0 < x i) ∧
      pm (bl M S (fun c => ∑ i ∈ S, x i * M i c)) = b * ((k:ℝ)+1)^(k+1) * ∏ i ∈ S, x i ∧
      ∀ f ∈ S, f ≠ a → pm (Function.update (Function.update (bl M S (fun c => ∑ i ∈ S, x i * M i c)) f (M a)) a (M a)) *
         pm (bl M S (fun c => ∑ i ∈ S, x i * M i c)) = pm (Function.update (bl M S (fun c => ∑ i ∈ S, x i * M i c)) a (M a)) ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro S hS b hb h
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
    have e : bl M {a} (fun c => ∑ i ∈ {a}, (fun _ => (1:ℝ)) i * M i c) = M := by
      funext i; by_cases hi : i = a
      · subst hi; simp [bl]
      · simp [bl, hi]
    have h1 := h (fun _ => 1) (fun _ => one_pos)
    rw [e] at h1
    simp at h1
    refine ⟨h1, fun a' ha' heq => ⟨fun _ => 1, fun _ => one_pos, by rw [e, heq]; simp, ?_⟩⟩
    intro f hf hfa
    rw [Finset.mem_singleton] at hf ha'
    exact absurd (hf.trans ha'.symm) hfa
  | succ k ih =>
    intro S hS b hb h
    have main : ∀ a ∈ S, ∀ x : Fin N → ℝ, (∀ i, 0 < x i) →
        (b * ∏ i ∈ S.erase a, x i) * ((k+1:ℕ):ℝ)^(k+1) ≤ pm (bl M (S.erase a) (fun c => ∑ i ∈ S.erase a, x i * M i c)) ∧
        (pm (bl M (S.erase a) (fun c => ∑ i ∈ S.erase a, x i * M i c)) = (b * ∏ i ∈ S.erase a, x i) * ((k+1:ℕ):ℝ)^(k+1) →
          ∃ x : Fin N → ℝ, (∀ i, 0 < x i) ∧
      pm (bl M S (fun c => ∑ i ∈ S, x i * M i c)) = b * (((k+1:ℕ):ℝ)+1)^(k+1+1) * ∏ i ∈ S, x i ∧
      ∀ f ∈ S, f ≠ a → pm (Function.update (Function.update (bl M S (fun c => ∑ i ∈ S, x i * M i c)) f (M a)) a (M a)) *
         pm (bl M S (fun c => ∑ i ∈ S, x i * M i c)) = pm (Function.update (bl M S (fun c => ∑ i ∈ S, x i * M i c)) a (M a)) ^ 2) := by
      intro a ha x hx
      set w : Fin N → ℝ := fun c => ∑ i ∈ S.erase a, x i * M i c with hw
      have zeq : ∀ s : ℝ, (fun c => ∑ i ∈ S, Function.update x a s i * M i c) = fun j => 1 * w j + s * M a j := by
        intro s; funext c
        rw [← Finset.add_sum_erase _ _ ha, Function.update_self, one_mul, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have peq : ∀ s : ℝ, ∏ i ∈ S, Function.update x a s i = s * ∏ i ∈ S.erase a, x i := by
        intro s
        rw [← Finset.mul_prod_erase _ _ ha, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have ueq : Function.update (bl M S w) a (M a) = bl M (S.erase a) w := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [bl]
        · rw [Function.update_of_ne hi]; simp [bl, hi]
      have xpos : ∀ s : ℝ, 0 < s → ∀ i, 0 < Function.update x a s i := by
        intro s hs i
        by_cases hi : i = a
        · subst hi; simpa using hs
        · rw [Function.update_of_ne hi]; exact hx i
      have hP : 0 < ∏ i ∈ S.erase a, x i := Finset.prod_pos fun i _ => hx i
      have st := step M hM S w (M a) (fun c => Finset.sum_nonneg fun i _ => mul_nonneg (hx i).le (hM i c)) (hM a) a ha (k+1) (by omega) hS
        (b * ∏ i ∈ S.erase a, x i) (mul_pos hb hP) (fun s hs => by
          have := h (Function.update x a s) (xpos s hs)
          rw [zeq, peq] at this
          refine le_trans (le_of_eq ?_) this
          ring)
      rw [ueq] at st
      refine ⟨st.1, fun he => ?_⟩
      obtain ⟨s, hs, s1, s2⟩ := st.2 he
      refine ⟨Function.update x a s, xpos s hs, ?_, ?_⟩
      · rw [zeq, peq, s1]; ring
      · rw [zeq]; exact s2
    have low : ∀ a ∈ S, _ := fun a ha => ih (S.erase a) (by rw [Finset.card_erase_of_mem ha, hS]; rfl) b hb (fun x hx => by
      refine le_trans (le_of_eq ?_) (main a ha x hx).1
      push_cast; ring)
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a0, ha0⟩ := hne
    refine ⟨(low a0 ha0).1, fun a ha heq => ?_⟩
    have hne' : (S.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha, hS]; omega)
    obtain ⟨a', ha'⟩ := hne'
    obtain ⟨x, hx, h1, _⟩ := (low a ha).2 a' ha' heq
    exact (main a ha x hx).2 (by rw [h1]; push_cast; ring)

noncomputable def Phi (x : ℝ) : ℝ := x * Real.log x - x

lemma logcvx (s a : ℝ) (hs : 0 < s) (ha : 0 ≤ a) : a * Real.log s ≤ Phi (s+a) - Phi s := by
  have h1 : 0 < s + a := by linarith
  have := Real.log_le_sub_one_of_pos (div_pos hs h1)
  rw [Real.log_div hs.ne' h1.ne'] at this
  have h2 : (s+a) * (s/(s+a) - 1) = - a := by field_simp; ring
  unfold Phi
  nlinarith [mul_le_mul_of_nonneg_left this h1.le]

def Law (M : ℕ) (p : ℕ → ℝ) (μ : ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ (∀ k, M < k → p k = 0) ∧ ∑ k ∈ Finset.range (M+1), p k = 1 ∧ ∑ k ∈ Finset.range (M+1), p k * k = μ ∧
  ∀ c : ℝ, 0 ≤ c → ∑ k ∈ Finset.range (M+1), p k * (∑ i ∈ Finset.range k, Real.log (c + 1 + i)) ≤ Phi (c+1+μ) - Phi (c+1)

lemma law_zero : Law 0 (fun k => if k = 0 then 1 else 0) 0 := by
  refine ⟨fun k => ?_, fun k hk => by simp; omega, by simp, by simp, fun c hc => by simp⟩
  show 0 ≤ (if k = 0 then (1:ℝ) else 0)
  split_ifs <;> norm_num

lemma law_succ (M : ℕ) (p : ℕ → ℝ) (μ : ℝ) (h : Law M p μ) (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1) :
    Law (M+1) (fun k => (1-π) * p k + π * (if k = 0 then 0 else p (k-1))) (μ + π) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  have gen : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.range (M+1+1), ((1-π) * p k + π * (if k = 0 then 0 else p (k-1))) * f k
      = (1-π) * ∑ k ∈ Finset.range (M+1), p k * f k + π * ∑ k ∈ Finset.range (M+1), p k * f (k+1) := by
    intro f
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ, a2 (M+1) (by omega), Finset.mul_sum]
      simp [mul_assoc]
    · rw [Finset.sum_range_succ', Finset.mul_sum]
      simp [mul_assoc]
  have hμ : 0 ≤ μ := by rw [← a4]; exact Finset.sum_nonneg fun k _ => mul_nonneg (a1 k) (Nat.cast_nonneg k)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have : 0 ≤ (if k = 0 then 0 else p (k-1)) := by split_ifs; exacts [le_refl _, a1 _]
    have := a1 k
    have : 0 ≤ 1 - π := by linarith
    positivity
  · intro k hk
    have : k ≠ 0 := by omega
    simp only [this, if_false]
    rw [a2 k (by omega), a2 (k-1) (by omega)]; ring
  · have := gen (fun _ => 1)
    simp only [mul_one] at this
    rw [this, a3]; ring
  · rw [gen (fun k => (k:ℝ)), a4]
    have : ∑ k ∈ Finset.range (M+1), p k * ((k+1 : ℕ) : ℝ) = μ + 1 := by
      push_cast; simp only [mul_add, Finset.sum_add_distrib, a4, mul_one, a3]
    rw [this]; ring
  · intro c hc
    rw [gen (fun k => ∑ i ∈ Finset.range k, Real.log (c + 1 + i))]
    have e1 : ∑ k ∈ Finset.range (M+1), p k * (∑ i ∈ Finset.range (k+1), Real.log (c + 1 + i)) =
      ∑ k ∈ Finset.range (M+1), p k * (∑ i ∈ Finset.range k, Real.log (c + 1 + i)) + ∑ k ∈ Finset.range (M+1), p k * Real.log (c+1+k) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_range_succ]; ring
    rw [e1]
    have hy : 0 < c + 1 + μ := by linarith
    have e2 : ∑ k ∈ Finset.range (M+1), p k * Real.log (c+1+k) ≤ Real.log (c+1+μ) := by
      have : ∀ k ∈ Finset.range (M+1), p k * Real.log (c+1+k) ≤ p k * (Real.log (c+1+μ) + ((c+1+k)/(c+1+μ) - 1)) := by
        intro k _
        apply mul_le_mul_of_nonneg_left _ (a1 k)
        have hk : (0:ℝ) < c + 1 + k := by positivity
        have := Real.log_le_sub_one_of_pos (div_pos hk hy)
        rw [Real.log_div hk.ne' hy.ne'] at this
        linarith
      refine (Finset.sum_le_sum this).trans ?_
      have e3 : ∑ k ∈ Finset.range (M+1), p k * (Real.log (c+1+μ) + ((c+1+k)/(c+1+μ) - 1)) =
         (Real.log (c+1+μ) - 1 + (c+1)/(c+1+μ)) * ∑ k ∈ Finset.range (M+1), p k + (1/(c+1+μ)) * ∑ k ∈ Finset.range (M+1), p k * k := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [e3, a3, a4]
      apply le_of_eq; field_simp; ring
    have e4 := logcvx (c+1+μ) π hy h0
    have e5 := a5 c hc
    rw [← add_assoc]
    nlinarith [mul_le_mul_of_nonneg_left e2 h0]

def bk (n N : ℕ) (d a b : ℕ → ℝ) (c : ℝ) : Fin N → Fin N → ℝ := fun i j =>
  if i.val < n then (if j.val < n then (if i.val = j.val then d i.val else 0) else a i.val) else
    (if j.val < n then b j.val else c)

lemma bk_zero (n N : ℕ) (d a b : ℕ → ℝ) (c : ℝ) :
    (fun i r => bk (n+1) (N+1) d a b c (Fin.succ i) ((0 : Fin (N+1)).succAbove r)) =
      bk n N (fun i => d (i+1)) (fun i => a (i+1)) (fun i => b (i+1)) c := by
  funext i r
  simp [bk]

lemma pm_succ' {k : ℕ} (M : Fin (k+1) → Fin (k+1) → ℝ) :
    pm M = ∑ i, M i 0 * pm (fun i' r => M (i.succAbove i') r.succ) := by
  rw [← pm_T, pm_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pm_T]

lemma succAbove_big {N : ℕ} (j : Fin (N+1)) (r : Fin N) (n : ℕ) (hj : n ≤ j.val) :
    ((j.succAbove r).val < n ↔ r.val < n) ∧ (r.val < n → (j.succAbove r).val = r.val) := by
  rw [Fin.succAbove]
  split_ifs with h
  · simp
  · have : j.val ≤ r.val := by simpa [Fin.lt_def] using h
    simp only [Fin.val_succ]
    constructor
    · constructor <;> intro _ <;> omega
    · intro _; omega

lemma count_ge (n N : ℕ) (h : n ≤ N) (x : ℝ) : ∑ i : Fin N, (if i.val < n then 0 else x) = (N - n : ℝ) * x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then (0:ℝ) else x) N]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have : ∑ i ∈ Finset.range n, (if i < n then (0:ℝ) else x) = 0 := Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.mp hi]
  rw [this]; simp

lemma bk_rec (n N : ℕ) (h : n ≤ N) (d a b : ℕ → ℝ) (c : ℝ) :
    pm (bk (n+1) (N+2) d a b c) = d 0 * pm (bk n (N+1) (fun i => d (i+1)) (fun i => a (i+1)) (fun i => b (i+1)) c)
      + ((N:ℝ)+1-n)^2 * (a 0 * b 0) * pm (bk n N (fun i => d (i+1)) (fun i => a (i+1)) (fun i => b (i+1)) c) := by
  have e00 : bk (n+1) (N+2) d a b c 0 0 = d 0 := by simp [bk]
  rw [pm_succ, Fin.sum_univ_succ, bk_zero, e00]
  congr 1
  set Q := pm (bk n N (fun i => d (i+1)) (fun i => a (i+1)) (fun i => b (i+1)) c)
  have key : ∀ j : Fin (N+1), bk (n+1) (N+2) d a b c 0 j.succ *
      pm (fun i r => bk (n+1) (N+2) d a b c i.succ (j.succ.succAbove r)) =
      if j.val < n then 0 else a 0 * (((N:ℝ)+1-n) * (b 0 * Q)) := by
    intro j
    by_cases hj : j.val < n
    · simp [bk, hj]
    rw [if_neg hj]
    have e1 : bk (n+1) (N+2) d a b c 0 j.succ = a 0 := by simp [bk, hj]
    rw [e1, pm_succ']
    congr 1
    have := count_ge n (N+1) (by omega) (b 0 * Q)
    push_cast at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 : j.succ.succAbove (0 : Fin (N+1)) = 0 := by simp
    rw [e2]
    by_cases hi : i.val < n
    · simp [bk, hi]
    rw [if_neg hi]
    have e3 : bk (n+1) (N+2) d a b c i.succ 0 = b 0 := by simp [bk, hi]
    rw [e3]
    congr 1
    show _ = pm _
    congr 1
    funext i' r
    obtain ⟨s1, s2⟩ := succAbove_big i i' n (by omega)
    obtain ⟨t1, t2⟩ := succAbove_big j r n (by omega)
    simp only [bk, Fin.succ_succAbove_succ, Fin.val_succ, Nat.add_lt_add_iff_right, s1, t1]
    by_cases h1 : i'.val < n <;> by_cases h2 : r.val < n
    · simp [h1, h2, s2 h1, t2 h2]
    · simp [h1, h2, s2 h1]
    · simp [h1, h2, t2 h2]
    · simp [h1, h2]
  rw [Finset.sum_congr rfl fun j _ => key j]
  have := count_ge n (N+1) (by omega) (a 0 * (((N:ℝ)+1-n) * (b 0 * Q)))
  push_cast at this
  rw [this]; ring

lemma bk_rec0 (n : ℕ) (d a b : ℕ → ℝ) (c : ℝ) :
    pm (bk (n+1) (n+1) d a b c) = d 0 * pm (bk n n (fun i => d (i+1)) (fun i => a (i+1)) (fun i => b (i+1)) c) := by
  rw [pm_succ, Fin.sum_univ_succ, bk_zero]
  have : ∑ i : Fin n, bk (n+1) (n+1) d a b c 0 i.succ * pm (fun i_1 r => bk (n+1) (n+1) d a b c i_1.succ (i.succ.succAbove r)) = 0 := by
    apply Finset.sum_eq_zero; intro i _; simp [bk]
  rw [this]; simp [bk]

open Polynomial in
noncomputable def Rp (n : ℕ) (d u : ℕ → ℝ) : ℝ[X] := ∏ i ∈ Finset.range n, (C (d i) + C (u i) * X)

noncomputable def Ws (n m : ℕ) (d u : ℕ → ℝ) (c : ℝ) : ℝ := ∑ k ∈ Finset.range (m+1), c^k / k.factorial * (Rp n d u).coeff (m-k)

open Polynomial in
lemma Rp_succ (n : ℕ) (d u : ℕ → ℝ) : Rp (n+1) d u = (C (d 0) + C (u 0) * X) * Rp n (fun i => d (i+1)) (fun i => u (i+1)) := by
  unfold Rp; rw [Finset.prod_range_succ', mul_comm]

open Polynomial in
lemma Ws_rec (n m : ℕ) (d u : ℕ → ℝ) (c : ℝ) : Ws (n+1) (m+1) d u c =
    d 0 * Ws n (m+1) (fun i => d (i+1)) (fun i => u (i+1)) c + u 0 * Ws n m (fun i => d (i+1)) (fun i => u (i+1)) c := by
  unfold Ws
  rw [Rp_succ]
  set Q := Rp n (fun i => d (i+1)) (fun i => u (i+1))
  have h1 : ∀ j, ((C (d 0) + C (u 0) * X) * Q).coeff (j+1) = d 0 * Q.coeff (j+1) + u 0 * Q.coeff j := by
    intro j; rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
  have h0 : ((C (d 0) + C (u 0) * X) * Q).coeff 0 = d 0 * Q.coeff 0 := by
    simp [add_mul, mul_assoc]
  rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m+1), Nat.sub_self, h0, mul_add, Finset.mul_sum, Finset.mul_sum]
  have : ∀ k ∈ Finset.range (m+1), c^k / k.factorial * ((C (d 0) + C (u 0) * X) * Q).coeff (m+1-k) =
     d 0 * (c^k / k.factorial * Q.coeff (m+1-k)) + u 0 * (c^k / k.factorial * Q.coeff (m-k)) := by
    intro k hk
    have : m + 1 - k = (m - k) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [this, h1]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]; ring

lemma pm_const (N : ℕ) (c : ℝ) : pm (fun (_ _ : Fin N) => c) = N.factorial * c ^ N := by
  simp [pm, Fintype.card_perm]

lemma bk_eval : ∀ (n m : ℕ) (d a b : ℕ → ℝ) (c : ℝ), pm (bk n (n+m) d a b c) = (m.factorial:ℝ)^2 * Ws n m d (fun i => a i * b i) c := by
  intro n
  induction n with
  | zero =>
    intro m d a b c
    have : bk 0 (0+m) d a b c = fun _ _ => c := by funext i j; simp [bk]
    rw [this, pm_const]
    unfold Ws Rp
    rw [Finset.sum_eq_single m]
    · simp; field_simp
    · intro k hk hkm
      have := Finset.mem_range.mp hk
      have : m - k ≠ 0 := by omega
      simp [Polynomial.coeff_one, this]
    · intro h; simp at h
  | succ n ih =>
    intro m d a b c
    cases m with
    | zero =>
      have := bk_rec0 n d a b c
      have h2 : pm (bk n n (fun i => d (i+1)) (fun i => a (i+1)) (fun i => b (i+1)) c) = _ := ih 0 (fun i => d (i+1)) (fun i => a (i+1)) (fun i => b (i+1)) c
      show pm (bk (n+1) (n+1) d a b c) = _
      rw [this, h2]
      simp [Ws, Rp_succ, add_mul, mul_assoc]
    | succ m =>
      have e : n + 1 + (m + 1) = (n + m) + 2 := by ring
      rw [e, bk_rec n (n+m) (by omega), Ws_rec]
      have h1 := ih (m+1) (fun i => d (i+1)) (fun i => a (i+1)) (fun i => b (i+1)) c
      have h2 := ih m (fun i => d (i+1)) (fun i => a (i+1)) (fun i => b (i+1)) c
      rw [← add_assoc] at h1
      rw [h1, h2, Nat.factorial_succ]; push_cast; ring

open Polynomial in
lemma splits_der (p : ℝ[X]) (h : p.Splits) : p.derivative.Splits := by
  rw [splits_iff_card_roots] at *
  have h1 := card_roots_le_derivative p
  have h2 := card_roots' p.derivative
  have h3 := natDegree_derivative_le p
  by_cases h0 : p.natDegree = 0
  · have : p.derivative.natDegree = 0 := by omega
    omega
  · omega

open Polynomial in
lemma law_ms (v : ℝ) (hv : 0 < v) (s : Multiset ℝ) : (∀ r ∈ s, r < 0) →
    Law s.card (fun k => (s.map (fun r => X - C r)).prod.coeff k * v^k / (s.map (fun r => X - C r)).prod.eval v) ((s.map (fun r => v/(v-r))).sum) ∧
    0 < (s.map (fun r => X - C r)).prod.eval v := by
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    refine ⟨?_, by simp⟩
    have e : (fun k => (((0 : Multiset ℝ).map (fun r => X - C r)).prod.coeff k * v^k / ((0 : Multiset ℝ).map (fun r => X - C r)).prod.eval v)) = (fun k => if k = 0 then (1:ℝ) else 0) := by
      funext k
      by_cases hk : k = 0
      · subst hk; simp
      · simp [coeff_one, hk]
    rw [e]
    simp only [Multiset.map_zero, Multiset.sum_zero]
    exact law_zero
  | cons r s ih =>
    intro h
    obtain ⟨i1, i2⟩ := ih (fun r hr => h r (Multiset.mem_cons_of_mem hr))
    have hr : r < 0 := h r (Multiset.mem_cons_self _ _)
    have hvr : 0 < v - r := by linarith
    set Q := (s.map (fun r => X - C r)).prod with hQ
    have := law_succ _ _ _ i1 (v/(v-r)) (by positivity) (by rw [div_le_one hvr]; linarith)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons]
    rw [← hQ]
    clear_value Q
    refine ⟨?_, by simp only [eval_mul, eval_sub, eval_X, eval_C]; exact mul_pos hvr i2⟩
    rw [add_comm (v/(v-r))]
    convert this using 1
    funext k
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    cases k with
    | zero => simp [sub_mul]; field_simp; ring
    | succ k => simp [sub_mul, coeff_X_mul]; field_simp; ring

open Polynomial in
lemma exists_law (m : ℕ) (f : ℝ[X]) (hf : f.Splits) (hd : f.natDegree = m) (hc : ∀ k, 0 ≤ f.coeff k) (h0 : 0 < f.coeff 0)
    (ρ : ℝ) (h1 : 0 < ρ) (h2 : ρ < m) : ∃ v : ℝ, 0 < v ∧ 0 < f.eval v ∧ Law m (fun k => f.coeff k * v^k / f.eval v) ρ := by
  have hf0 : f ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hneg : ∀ r ∈ f.roots, r < 0 := by
    intro r hr
    by_contra hr0; push Not at hr0
    have e := (mem_roots hf0).mp hr
    rw [IsRoot, eval_eq_sum_range, Finset.sum_range_succ'] at e
    have : 0 ≤ ∑ k ∈ Finset.range f.natDegree, f.coeff (k+1) * r^(k+1) := Finset.sum_nonneg fun k _ => mul_nonneg (hc _) (pow_nonneg hr0 _)
    simp at e; linarith
  have hcard : f.roots.card = m := by rw [← hd]; exact splits_iff_card_roots.mp hf
  have hprod : f = C f.leadingCoeff * (f.roots.map (fun r => X - C r)).prod := by
    exact (C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hcard, hd])).symm
  have hl : 0 < f.leadingCoeff := lt_of_le_of_ne (hc _) (leadingCoeff_ne_zero.mpr hf0).symm
  set F : ℝ → ℝ := fun v => (f.roots.map (fun r => v/(v-r))).sum with hF
  have cF : ContinuousOn F (Set.Ici 0) := by
    simp only [hF]
    apply continuousOn_multiset_sum
    intro r hr
    apply ContinuousOn.div continuousOn_id (by fun_prop)
    intro v hv; have := hneg r hr; have hv' : (0:ℝ) ≤ v := hv; exact (show (0:ℝ) < v - r by linarith).ne'
  have F0 : F 0 = 0 := by simp [hF]
  have Finf : Filter.Tendsto F Filter.atTop (nhds (m:ℝ)) := by
    have : Filter.Tendsto F Filter.atTop (nhds (f.roots.map (fun _ => (1:ℝ))).sum) := by
      apply tendsto_multiset_sum
      intro r hr
      have : Filter.Tendsto (fun v : ℝ => 1 + r * (v - r)⁻¹) Filter.atTop (nhds (1 + r * 0)) := by
        apply Filter.Tendsto.const_add
        apply Filter.Tendsto.const_mul
        exact tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id)
      rw [mul_zero, add_zero] at this
      refine this.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with v hv
      have := hneg r hr
      have : v - r ≠ 0 := (show (0:ℝ) < v - r by linarith).ne'
      field_simp; ring
    simpa [hcard] using this
  obtain ⟨V, hV1, hV2⟩ := ((Finf.eventually (lt_mem_nhds h2)).and (Filter.eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨v, hv, hvF⟩ := intermediate_value_Icc hV2.le (cF.mono (fun x hx => hx.1)) (show ρ ∈ Set.Icc (F 0) (F V) from ⟨by rw [F0]; exact h1.le, hV1.le⟩)
  have hv0 : 0 < v := lt_of_le_of_ne hv.1 (fun h => by rw [← h, F0] at hvF; linarith)
  obtain ⟨l1, l2⟩ := law_ms v hv0 f.roots hneg
  refine ⟨v, hv0, by rw [hprod, eval_mul, eval_C]; exact mul_pos hl l2, ?_⟩
  rw [hcard] at l1
  simp only [hF] at hvF
  rw [hvF] at l1
  convert l1 using 1
  funext k
  have e1 : f.coeff k = f.leadingCoeff * (f.roots.map (fun r => X - C r)).prod.coeff k := by
    conv_lhs => rw [hprod]
    rw [coeff_C_mul]
  have e2 : f.eval v = f.leadingCoeff * (f.roots.map (fun r => X - C r)).prod.eval v := by
    conv_lhs => rw [hprod]
    rw [eval_mul, eval_C]
  rw [e1, e2]; field_simp

open Polynomial in
lemma Rp_co (n : ℕ) (d u : ℕ → ℝ) (j : ℕ) : (Rp (n+1) d u).coeff (j+1) =
    d 0 * (Rp n (fun i => d (i+1)) (fun i => u (i+1))).coeff (j+1) + u 0 * (Rp n (fun i => d (i+1)) (fun i => u (i+1))).coeff j := by
  rw [Rp_succ, add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul]

open Polynomial in
lemma Rp_c0 (n : ℕ) (d u : ℕ → ℝ) : (Rp (n+1) d u).coeff 0 = d 0 * (Rp n (fun i => d (i+1)) (fun i => u (i+1))).coeff 0 := by
  rw [Rp_succ]; simp [add_mul, mul_assoc]

lemma Rp_big : ∀ (n : ℕ) (d u : ℕ → ℝ) (j : ℕ), n < j → (Rp n d u).coeff j = 0 := by
  intro n
  induction n with
  | zero => intro d u j hj; simp [Rp, Polynomial.coeff_one]; omega
  | succ n ih =>
    intro d u j hj
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
    rw [Rp_co, ih _ _ _ (by omega), ih _ _ _ (by omega)]; ring

lemma Rp_nonneg : ∀ (n : ℕ) (d u : ℕ → ℝ) (j : ℕ), (∀ i, 0 < d i) → (∀ i, 0 < u i) → 0 ≤ (Rp n d u).coeff j ∧ (j ≤ n → 0 < (Rp n d u).coeff j) := by
  intro n
  induction n with
  | zero => intro d u j hd hu; by_cases hj : j = 0 <;> simp [Rp, Polynomial.coeff_one, hj]
  | succ n ih =>
    intro d u j hd hu
    have I := fun j => ih (fun i => d (i+1)) (fun i => u (i+1)) j (fun i => hd _) (fun i => hu _)
    cases j with
    | zero => rw [Rp_c0]; exact ⟨mul_nonneg (hd 0).le (I 0).1, fun _ => mul_pos (hd 0) ((I 0).2 (by omega))⟩
    | succ j =>
      rw [Rp_co]
      refine ⟨add_nonneg (mul_nonneg (hd 0).le (I _).1) (mul_nonneg (hu 0).le (I _).1), fun h => ?_⟩
      exact add_pos_of_nonneg_of_pos (mul_nonneg (hd 0).le (I _).1) (mul_pos (hu 0) ((I _).2 (by omega)))

lemma Rp_rev : ∀ (n : ℕ) (d u : ℕ → ℝ) (i j : ℕ), i + j = n → (Rp n u d).coeff i = (Rp n d u).coeff j := by
  intro n
  induction n with
  | zero => intro d u i j h; have h1 : i = 0 := by omega
            have h2 : j = 0 := by omega
            subst h1; subst h2; simp [Rp]
  | succ n ih =>
    intro d u i j h
    have I := ih (fun i => d (i+1)) (fun i => u (i+1))
    cases i with
    | zero =>
      obtain rfl : j = n + 1 := by omega
      rw [Rp_c0, Rp_co, Rp_big n _ _ (n+1) (by omega), I 0 n (by omega)]; ring
    | succ i =>
      cases j with
      | zero =>
        obtain rfl : i = n := by omega
        rw [Rp_c0, Rp_co, Rp_big i _ _ (i+1) (by omega), I i 0 (by omega)]; ring
      | succ j =>
        rw [Rp_co, Rp_co, I (i+1) j (by omega), I i (j+1) (by omega)]; ring

lemma count_lt (n N : ℕ) (h : n ≤ N) (x y : ℝ) : ∑ i : Fin N, (if i.val < n then x else y) = n * x + (N - n : ℝ) * y := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then x else y) N]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have : ∑ i ∈ Finset.range n, (if i < n then x else y) = n * x := by
    rw [Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)]; simp
  rw [this]; simp

def tw (n m : ℕ) (g d : ℕ → ℝ) : Fin n → Fin n → ℝ := fun i j => if i.val < m then g j.val else d j.val

lemma tw_rec (n m : ℕ) (hm : m ≤ n + 1) (g d : ℕ → ℝ) : pm (tw (n+1) m g d) =
    m * (g 0 * pm (tw n (m-1) (fun i => g (i+1)) (fun i => d (i+1)))) + ((n:ℝ)+1-m) * (d 0 * pm (tw n m (fun i => g (i+1)) (fun i => d (i+1)))) := by
  rw [pm_succ']
  have := count_lt m (n+1) hm (g 0 * pm (tw n (m-1) (fun i => g (i+1)) (fun i => d (i+1)))) (d 0 * pm (tw n m (fun i => g (i+1)) (fun i => d (i+1))))
  push_cast at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < m
  · rw [if_pos hi]
    congr 1
    · simp [tw, hi]
    · congr 1; funext i' r
      have : (i.succAbove i').val < m ↔ i'.val < m - 1 := by
        rw [Fin.succAbove]; split_ifs with h
        · have : i'.val < i.val := by simpa [Fin.lt_def] using h
          simp; omega
        · simp; omega
      simp [tw, this]
  · rw [if_neg hi]
    congr 1
    · simp [tw, hi]
    · congr 1; funext i' r
      have := (succAbove_big i i' m (by omega)).1
      simp [tw, this]

lemma tw_eval : ∀ (n m D : ℕ) (g d : ℕ → ℝ), m + D = n → pm (tw n m g d) = m.factorial * D.factorial * (Rp n g d).coeff D := by
  intro n
  induction n with
  | zero =>
    intro m D g d h
    have h1 : m = 0 := by omega
    have h2 : D = 0 := by omega
    subst h1; subst h2; simp [pm, Rp]
  | succ n ih =>
    intro m D g d h
    rw [tw_rec n m (by omega)]
    have hD : ((n:ℝ)+1-m) = D := by have : ((m + D : ℕ):ℝ) = ((n+1:ℕ):ℝ) := by rw [h]
                                    push_cast at this; linarith
    rw [hD]
    cases m with
    | zero =>
      obtain rfl : D = n + 1 := by omega
      rw [Rp_co, Rp_big n _ _ (n+1) (by omega), ih 0 n _ _ (by omega), Nat.factorial_succ]; push_cast; ring
    | succ m =>
      cases D with
      | zero => rw [Rp_c0, Nat.add_sub_cancel, ih m 0 _ _ (by omega), Nat.factorial_succ]; push_cast; ring
      | succ D => rw [Rp_co, Nat.add_sub_cancel, ih m (D+1) _ _ (by omega), ih (m+1) D _ _ (by omega), Nat.factorial_succ m, Nat.factorial_succ D]; push_cast; ring

lemma jens {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 < x i) :
    ∑ i ∈ s, w i * Real.log (x i) ≤ Real.log (∑ i ∈ s, w i * x i) ∧ 0 < ∑ i ∈ s, w i * x i := by
  have hS : 0 < ∑ i ∈ s, w i * x i := by
    apply Finset.sum_pos' (fun i hi => mul_nonneg (hw i hi) (hx i hi).le)
    by_contra hcon; push Not at hcon
    have : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi => by
      have h2 := hcon i hi; have h3 := hx i hi; have h4 := hw i hi
      by_contra h5
      have : 0 < w i := lt_of_le_of_ne h4 (Ne.symm h5)
      nlinarith [mul_pos this h3]
    linarith
  refine ⟨?_, hS⟩
  set S := ∑ i ∈ s, w i * x i with hSd
  have : ∀ i ∈ s, w i * Real.log (x i) ≤ w i * (Real.log S - 1) + (1/S) * (w i * x i) := by
    intro i hi
    have := Real.log_le_sub_one_of_pos (div_pos (hx i hi) hS)
    rw [Real.log_div (hx i hi).ne' hS.ne'] at this
    calc _ ≤ w i * (Real.log S + (x i / S - 1)) := mul_le_mul_of_nonneg_left (by linarith) (hw i hi)
      _ = _ := by ring
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h1, ← hSd]
  apply le_of_eq; field_simp; ring

lemma pm_rows {N : ℕ} (z : Fin N → ℝ) : pm (fun _ j => z j) = N.factorial * ∏ j, z j := by
  unfold pm
  rw [Finset.sum_congr rfl fun σ _ => Equiv.prod_comp σ z]
  simp [Fintype.card_perm]

lemma gu (m D : ℕ) (hm : 0 < m) (hD : 0 < D) (g d : ℕ → ℝ) (hg : ∀ i, 0 < g i) (hd : ∀ i, 0 < d i) (B : ℝ) (hB : 0 < B)
    (h : ∀ y : ℝ, 0 < y → B * y^D ≤ ∏ i ∈ Finset.range (m+D), (g i + d i * y)) :
    ((m+D).factorial * (m:ℝ)^m * (D:ℝ)^D / (m.factorial * D.factorial * ((m:ℝ)+D)^(m+D))) * B ≤ (Rp (m+D) g d).coeff D := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have e := tw_eval (m+D) m D g d rfl
  set b : ℝ := (m+D).factorial * B * (m:ℝ)^m * (D:ℝ)^D / ((m:ℝ)+D)^(m+D) with hb
  have hbp : 0 < b := by positivity
  have ck : ((m+D-1:ℕ):ℝ) + 1 = (m:ℝ) + D := by
    have : m + D - 1 + 1 = m + D := by omega
    exact_mod_cast this
  have st := (stage (tw (m+D) m g d) (fun i j => by unfold tw; split_ifs; exacts [(hg _).le, (hd _).le]) (m+D-1) Finset.univ
    (by simp; omega) b hbp (fun x hx => by
      have e2 : m + D - 1 + 1 = m + D := by omega
      rw [ck, e2]
      have e3 : bl (tw (m+D) m g d) Finset.univ (fun c => ∑ i, x i * tw (m+D) m g d i c) = fun _ j => ∑ i, x i * tw (m+D) m g d i j := by
        funext i j; simp [bl]
      rw [e3, pm_rows]
      set α := ∑ i : Fin m, x (Fin.castAdd D i)
      set β := ∑ i : Fin D, x (Fin.natAdd m i)
      haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      haveI : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
      have hα : 0 < α := Finset.sum_pos (fun i _ => hx _) Finset.univ_nonempty
      have hβ : 0 < β := Finset.sum_pos (fun i _ => hx _) Finset.univ_nonempty
      have e4 : ∀ j : Fin (m+D), ∑ i, x i * tw (m+D) m g d i j = α * (g j + d j * (β/α)) := by
        intro j
        rw [Fin.sum_univ_add]
        simp only [tw, Fin.val_castAdd, Fin.is_lt, if_true, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right _ _), if_false]
        rw [← Finset.sum_mul, ← Finset.sum_mul]; change α * _ + β * _ = _; field_simp
      simp only [e4]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Fin.prod_univ_eq_prod_range (fun j => g j + d j * (β/α)) (m+D)]
      have e5 := h (β/α) (by positivity)
      have am : ∀ (k : ℕ), 0 < k → ∀ y : Fin k → ℝ, (∀ i, 0 < y i) → (k:ℝ)^k * ∏ i, y i ≤ (∑ i, y i)^k := by
        intro k hk y hy
        have hkr : (0:ℝ) < k := by exact_mod_cast hk
        obtain ⟨j1, j2⟩ := jens Finset.univ (fun _ : Fin k => 1/(k:ℝ)) y (fun _ _ => by positivity) (by simp; field_simp) (fun i _ => hy i)
        rw [← Finset.mul_sum] at j1 j2
        rw [← Finset.mul_sum, ← Real.log_prod (fun i _ => (hy i).ne')] at j1
        have hP : 0 < ∏ i, y i := Finset.prod_pos fun i _ => hy i
        have : Real.log (∏ i, y i) ≤ Real.log ((1/(k:ℝ) * ∑ i, y i)^k) := by
          rw [Real.log_pow]
          have := mul_le_mul_of_nonneg_left j1 hkr.le
          calc _ = (k:ℝ) * (1/k * Real.log (∏ i, y i)) := by field_simp
            _ ≤ _ := this
        have := (Real.log_le_log_iff hP (by positivity)).mp this
        rw [mul_pow, one_div, inv_pow] at this
        calc _ ≤ (k:ℝ)^k * (((k:ℝ)^k)⁻¹ * (∑ i, y i)^k) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by field_simp
      have a1 := am m hm (fun i => x (Fin.castAdd D i)) (fun i => hx _)
      have a2 := am D hD (fun i => x (Fin.natAdd m i)) (fun i => hx _)
      rw [Fin.prod_univ_add]
      set P1 := ∏ i : Fin m, x (Fin.castAdd D i)
      set P2 := ∏ i : Fin D, x (Fin.natAdd m i)
      have hP2 : 0 < P2 := Finset.prod_pos fun i _ => hx _
      calc b * ((m:ℝ)+D)^(m+D) * (P1 * P2) = ((m+D).factorial * B) * (((m:ℝ)^m * P1) * ((D:ℝ)^D * P2)) := by rw [hb]; field_simp
        _ ≤ ((m+D).factorial * B) * (α^m * β^D) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul a1 a2 (by positivity) (by positivity)
        _ = (m+D).factorial * (α^(m+D) * (B * (β/α)^D)) := by rw [div_pow, pow_add]; field_simp
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [Finset.card_univ, Fintype.card_fin]
            exact mul_le_mul_of_nonneg_left e5 (by positivity))).1
  rw [e] at st
  have hf : (0:ℝ) < m.factorial * D.factorial := by positivity
  apply le_of_mul_le_mul_left _ hf
  refine le_trans (le_of_eq ?_) st
  rw [hb]; field_simp

open Polynomial in
lemma Rp_splits (n : ℕ) (d u : ℕ → ℝ) : (Rp n d u).Splits := by
  unfold Rp
  apply Splits.prod
  intro i _
  apply Splits.of_natDegree_le_one
  compute_degree

open Polynomial in
lemma iter_splits (p : ℝ[X]) (h : p.Splits) (D : ℕ) : (derivative^[D] p).Splits := by
  induction D with
  | zero => exact h
  | succ D ih => rw [Function.iterate_succ_apply']; exact splits_der _ ih

open Polynomial in
lemma Rp_taylor (n D : ℕ) (u d : ℕ → ℝ) (v : ℝ) : (derivative^[D] (Rp n u d)).eval v = D.factorial * (Rp n (fun i => u i + d i * v) d).coeff D := by
  have h1 : taylor v (Rp n u d) = Rp n (fun i => u i + d i * v) d := by
    unfold Rp
    rw [← taylorAlgHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [taylorAlgHom_apply]
    simp only [map_add, taylor_mul, taylor_C, taylor_X, C_mul]; ring
  rw [← h1, taylor_coeff, ← factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul]

noncomputable def kap (m D : ℕ) : ℝ := ((m+D).factorial * (m:ℝ)^m * (D:ℝ)^D / (m.factorial * D.factorial * ((m:ℝ)+D)^(m+D)))

open Polynomial in
lemma W_main (m D : ℕ) (hm : 0 < m) (hD : 0 < D) (d u l : ℕ → ℝ) (c ρ : ℝ) (hc : 0 < c) (hl : ∀ i, 0 < l i) (hl1 : ∀ i, l i < 1)
    (hd : ∀ i, d i = 1 - l i) (hu : ∀ i, 0 < u i) (hρ : 0 < ρ) (hsum : ∑ i ∈ Finset.range (m+D), l i + ρ = m) :
    kap m D * Real.exp (∑ i ∈ Finset.range (m+D), l i * Real.log (u i / l i) + ρ * Real.log c - ρ * Real.log (ρ/(D+ρ)) - D * Real.log (D/(D+ρ))
      - (Phi (D+1+ρ) - Phi (D+1))) ≤ Ws (m+D) m d u c := by
  have hdp : ∀ i, 0 < d i := fun i => by rw [hd]; linarith [hl1 i]
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have hρm : ρ < m := by
    have : 0 < ∑ i ∈ Finset.range (m+D), l i := Finset.sum_pos (fun i _ => hl i) ⟨0, by simp; omega⟩
    linarith
  set f := derivative^[D] (Rp (m+D) u d) with hf
  have fco : ∀ k, f.coeff k = ((k+D).descFactorial D : ℝ) * (Rp (m+D) u d).coeff (k+D) := by
    intro k; rw [hf, coeff_iterate_derivative, nsmul_eq_mul]
  have fnn : ∀ k, 0 ≤ f.coeff k := fun k => by rw [fco]; exact mul_nonneg (by positivity) (Rp_nonneg _ _ _ _ hu hdp).1
  have fpos : ∀ k, k ≤ m → 0 < f.coeff k := fun k hk => by
    rw [fco]; apply mul_pos _ ((Rp_nonneg _ _ _ _ hu hdp).2 (by omega))
    have : 0 < (k+D).descFactorial D := Nat.descFactorial_pos.mpr (by omega)
    exact_mod_cast this
  have fdeg : f.natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk; rw [fco, Rp_big _ _ _ _ (by omega), mul_zero]
    · exact (fpos m le_rfl).ne'
  obtain ⟨v, hv, hfv, law⟩ := exists_law m f (iter_splits _ (Rp_splits _ _ _) D) fdeg fnn (fpos 0 (by omega)) ρ hρ hρm
  obtain ⟨a1, a2, a3, a4, a5⟩ := law
  have hDρ : 0 < D + ρ := by positivity
  -- lower bound of f v / D!
  set θ := ρ / (D+ρ) with hθ
  have hθ1 : 1 - θ = D/(D+ρ) := by rw [hθ]; field_simp; ring
  have hθp : 0 < θ := by positivity
  have hθ1p : 0 < 1 - θ := by rw [hθ1]; positivity
  have sd : ∑ i ∈ Finset.range (m+D), d i = D + ρ := by
    simp only [hd, Finset.sum_sub_distrib]; simp; linarith
  set B := Real.exp (∑ i ∈ Finset.range (m+D), l i * Real.log (u i / l i) + ρ * Real.log (v/θ) - D * Real.log (1-θ)) with hB
  have hBl : ∀ y : ℝ, 0 < y → B * y^D ≤ ∏ i ∈ Finset.range (m+D), ((u i + d i * v) + d i * y) := by
    intro y hy
    have t : ∀ i ∈ Finset.range (m+D), Real.exp (l i * Real.log (u i / l i) + d i * (θ * Real.log (v/θ) + (1-θ) * Real.log (y/(1-θ)))) ≤ (u i + d i * v) + d i * y := by
      intro i _
      obtain ⟨j1, j2⟩ := jens Finset.univ (![l i, d i * θ, d i * (1-θ)] : Fin 3 → ℝ) ![u i / l i, v/θ, y/(1-θ)]
        (by intro k _; have := hl i; have := hdp i; fin_cases k <;> simp <;> positivity)
        (by simp [Fin.sum_univ_three]; rw [hd]; ring)
        (by intro k _; have := hl i; have := hu i; fin_cases k <;> simp <;> positivity)
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val] at j1 j2
      have e : l i * (u i / l i) + d i * θ * (v/θ) + d i * (1-θ) * (y/(1-θ)) = (u i + d i * v) + d i * y := by
        have := (hl i).ne'; have := hθp.ne'; have := hθ1p.ne'; field_simp
      rw [e] at j1 j2
      rw [← Real.exp_log j2]
      apply Real.exp_le_exp.mpr
      refine le_trans (le_of_eq ?_) j1; ring
    refine le_trans (le_of_eq ?_) (Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) t)
    rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sd, hB, ← Real.exp_log (pow_pos hy D), ← Real.exp_add, Real.log_pow, Real.log_div hy.ne' hθ1p.ne']
    congr 1
    have e1 : (D + ρ) * θ = ρ := by rw [hθ]; field_simp
    have e2 : (D + ρ) * (1-θ) = D := by rw [hθ1]; field_simp
    calc _ = ∑ i ∈ Finset.range (m+D), l i * Real.log (u i / l i) + (ρ * Real.log (v/θ) + D * (Real.log y - Real.log (1-θ))) := by ring
      _ = ∑ i ∈ Finset.range (m+D), l i * Real.log (u i / l i) + (((D + ρ) * θ) * Real.log (v/θ) + ((D+ρ)*(1-θ)) * (Real.log y - Real.log (1-θ))) := by rw [e1, e2]
      _ = _ := by ring
  have g := gu m D hm hD (fun i => u i + d i * v) d (fun i => by have := hu i; have := hdp i; positivity) hdp B (Real.exp_pos _) hBl
  have ft := Rp_taylor (m+D) D u d v
  rw [← hf] at ft
  -- rewrite Ws
  set G : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, Real.log ((D:ℝ) + 1 + i) with hG
  have hA : ∀ k, Real.exp (G k) * D.factorial = (k+D).factorial := by
    intro k; induction k with
    | zero => simp [hG]
    | succ k ih =>
      have : G (k+1) = G k + Real.log ((D:ℝ)+1+k) := by simp [hG, Finset.sum_range_succ]
      rw [this, Real.exp_add, Real.exp_log (by positivity), show k+1+D = (k+D)+1 by ring, Nat.factorial_succ]
      push_cast; rw [← ih]; ring
  have hW : Ws (m+D) m d u c = (f.eval v / D.factorial) * ∑ k ∈ Finset.range (m+1), (f.coeff k * v^k / f.eval v) * Real.exp (k * Real.log (c/v) - G k) := by
    unfold Ws
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [← Rp_rev (m+D) d u (k+D) (m-k) (by omega), fco, Real.exp_sub, ← Real.log_pow, Real.exp_log (by positivity), div_pow]
    have h1 := hA k
    have h2 : (k.factorial:ℝ) * ((k+D).descFactorial D : ℝ) = (k+D).factorial := by
      have := Nat.factorial_mul_descFactorial (show D ≤ k + D by omega)
      rw [Nat.add_sub_cancel] at this; exact_mod_cast this
    have h3 : (((k+D).descFactorial D : ℕ):ℝ) = Real.exp (G k) * D.factorial / k.factorial := by
      rw [h1, ← h2]; field_simp
    rw [h3]
    have := Real.exp_pos (G k)
    field_simp
  have J := jens (Finset.range (m+1)) (fun k => f.coeff k * v^k / f.eval v) (fun k => Real.exp (k * Real.log (c/v) - G k)) (fun k _ => a1 k) a3 (fun k _ => Real.exp_pos _)
  obtain ⟨J1, J2⟩ := J
  simp only [Real.log_exp] at J1
  have J3 : ∑ k ∈ Finset.range (m+1), (f.coeff k * v^k / f.eval v) * (k * Real.log (c/v) - G k) = ρ * Real.log (c/v) - ∑ k ∈ Finset.range (m+1), (f.coeff k * v^k / f.eval v) * G k := by
    rw [← a4, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have J4 := a5 D hDr.le
  rw [J3] at J1
  have J5 : Real.exp (ρ * Real.log (c/v) - (Phi (D+1+ρ) - Phi (D+1))) ≤ ∑ k ∈ Finset.range (m+1), (f.coeff k * v^k / f.eval v) * Real.exp (k * Real.log (c/v) - G k) := by
    rw [← Real.exp_log J2]; apply Real.exp_le_exp.mpr; linarith
  rw [hW]
  have k1 : kap m D * B ≤ f.eval v / D.factorial := by
    rw [ft, mul_div_cancel_left₀ _ (by positivity)]; exact g
  refine le_trans (le_of_eq ?_) (mul_le_mul k1 J5 (Real.exp_pos _).le (by positivity))
  rw [hB, mul_assoc, ← Real.exp_add, ← hθ1, Real.log_div hv.ne' hθp.ne', Real.log_div hc.ne' hv.ne']
  congr 2; ring

def bot (n m : ℕ) : Finset (Fin (n+m)) := Finset.univ.filter (fun i => n ≤ i.val)
def top' (n m : ℕ) : Finset (Fin (n+m)) := Finset.univ.filter (fun i => i.val < n)

lemma mem_bot {n m : ℕ} (i : Fin (n+m)) : i ∈ bot n m ↔ n ≤ i.val := by simp [bot]
lemma mem_top' {n m : ℕ} (i : Fin (n+m)) : i ∈ top' n m ↔ i.val < n := by simp [top']

lemma sum_split (n m : ℕ) (f : Fin (n+m) → ℝ) : ∑ i, f i = ∑ i ∈ top' n m, f i + ∑ i ∈ bot n m, f i := by
  unfold top' bot
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n+m) => i.val < n)]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i; simp

lemma sum_top (n m : ℕ) (F : ℕ → ℝ) : ∑ i ∈ top' n m, F i.val = ∑ i ∈ Finset.range n, F i := by
  unfold top'
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < n then F i else 0) (n+m), Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range m)]
  · rw [add_zero]; exact Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
  · intro i _; simp

lemma bot_card (n m : ℕ) : (bot n m).card = m := by
  have h := sum_split n m (fun _ => 1)
  have h2 := sum_top n m (fun _ => 1)
  rw [h2] at h
  simp at h
  exact_mod_cast h.symm

noncomputable def dA {n m : ℕ} (A : Fin (n+m) → Fin (n+m) → ℝ) (i : ℕ) : ℝ := if h : i < n then A ⟨i, by omega⟩ ⟨i, by omega⟩ else 1/2
noncomputable def aA {n m : ℕ} (A : Fin (n+m) → Fin (n+m) → ℝ) (y : Fin (n+m) → ℝ) (i : ℕ) : ℝ := if h : i < n then ∑ j ∈ bot n m, y j * A ⟨i, by omega⟩ j else 1
noncomputable def bA {n m : ℕ} (A : Fin (n+m) → Fin (n+m) → ℝ) (x : Fin (n+m) → ℝ) (i : ℕ) : ℝ := if h : i < n then ∑ s ∈ bot n m, x s * A s ⟨i, by omega⟩ else 1
noncomputable def cA {n m : ℕ} (A : Fin (n+m) → Fin (n+m) → ℝ) (x y : Fin (n+m) → ℝ) : ℝ := ∑ j ∈ bot n m, y j * ∑ s ∈ bot n m, x s * A s j

def mrg {n m : ℕ} (A : Fin (n+m) → Fin (n+m) → ℝ) (x : Fin (n+m) → ℝ) : Fin (n+m) → Fin (n+m) → ℝ :=
  bl A (bot n m) (fun c => ∑ i ∈ bot n m, x i * A i c)

def tr {N : ℕ} (A : Fin N → Fin N → ℝ) : Fin N → Fin N → ℝ := fun i j => A j i

lemma pm_tr {N : ℕ} (A : Fin N → Fin N → ℝ) : pm (tr A) = pm A := pm_T A

lemma mrg_nonneg {n m : ℕ} (A : Fin (n+m) → Fin (n+m) → ℝ) (x : Fin (n+m) → ℝ) (hA : ∀ i j, 0 ≤ A i j) (hx : ∀ i, 0 < x i) : ∀ i j, 0 ≤ mrg A x i j :=
  bl_nonneg _ _ _ hA (fun c => Finset.sum_nonneg fun i _ => mul_nonneg (hx i).le (hA i c))

lemma mrg_bk {n m : ℕ} (A : Fin (n+m) → Fin (n+m) → ℝ) (x y : Fin (n+m) → ℝ)
    (h0 : ∀ i j : Fin (n+m), i.val < n → j.val < n → i ≠ j → A i j = 0) :
    tr (mrg (tr (mrg A x)) y) = bk n (n+m) (dA A) (aA A y) (bA A x) (cA A x y) := by
  funext i j
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · have hi' : i ∉ bot n m := by rw [mem_bot]; omega
    have hj' : j ∉ bot n m := by rw [mem_bot]; omega
    simp only [tr, mrg, bl, hi', hj', if_false, bk, hi, hj, if_true, dA, dif_pos]
    by_cases h : i = j
    · subst h; simp
    · rw [h0 i j hi hj h, if_neg (fun h' => h (Fin.ext h'))]
  · have hi' : i ∉ bot n m := by rw [mem_bot]; omega
    have hj' : j ∈ bot n m := by rw [mem_bot]; omega
    simp only [tr, mrg, bl, hi', hj', if_false, bk, hi, hj, if_true, aA, dif_pos]
  · have hi' : i ∈ bot n m := by rw [mem_bot]; omega
    have hj' : j ∉ bot n m := by rw [mem_bot]; omega
    simp only [tr, mrg, bl, hi', hj', if_false, bk, hi, hj, if_true, bA, dif_pos]
  · have hi' : i ∈ bot n m := by rw [mem_bot]; omega
    have hj' : j ∈ bot n m := by rw [mem_bot]; omega
    simp only [tr, mrg, bl, hi', hj', if_false, bk, hi, hj, if_true, cA]

lemma two (n m : ℕ) (hm : 0 < m) (A : Fin (n+m) → Fin (n+m) → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (h0 : ∀ i j : Fin (n+m), i.val < n → j.val < n → i ≠ j → A i j = 0) (b : ℝ) (hb : 0 < b)
    (h : ∀ x y : Fin (n+m) → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      b * ((m:ℝ)^m)^2 * (∏ i ∈ bot n m, x i) * (∏ i ∈ bot n m, y i) ≤ pm (bk n (n+m) (dA A) (aA A y) (bA A x) (cA A x y))) :
    b ≤ pm A ∧ (pm A = b → ∃ x : Fin (n+m) → ℝ, (∀ i, 0 < x i) ∧ ∀ a ∈ bot n m, ∃ y : Fin (n+m) → ℝ, (∀ i, 0 < y i) ∧
      pm (bk n (n+m) (dA A) (aA A y) (bA A x) (cA A x y)) = b * ((m:ℝ)^m)^2 * (∏ i ∈ bot n m, x i) * (∏ i ∈ bot n m, y i) ∧
      ∀ f ∈ bot n m, f ≠ a →
        pm (Function.update (Function.update (mrg (tr (mrg A x)) y) f (tr (mrg A x) a)) a (tr (mrg A x) a)) * pm (mrg (tr (mrg A x)) y)
         = pm (Function.update (mrg (tr (mrg A x)) y) a (tr (mrg A x) a)) ^ 2) := by
  have ck : ((m-1:ℕ):ℝ) + 1 = m := by have : m - 1 + 1 = m := by omega
                                      exact_mod_cast this
  have cm : m - 1 + 1 = m := by omega
  have hc : (bot n m).card = (m-1) + 1 := by rw [bot_card]; omega
  have hmp : (0:ℝ) < (m:ℝ)^m := by have : (0:ℝ) < m := by exact_mod_cast hm
                                   positivity
  have inner : ∀ x : Fin (n+m) → ℝ, (∀ i, 0 < x i) → _ := fun x hx =>
    stage (tr (mrg A x)) (fun i j => mrg_nonneg A x hA hx j i) (m-1) (bot n m) hc (b * (m:ℝ)^m * ∏ i ∈ bot n m, x i)
      (by have := Finset.prod_pos (s := bot n m) (fun i _ => hx i); positivity) (fun y hy => by
        rw [ck, cm]
        have := h x y hx hy
        rw [← mrg_bk A x y h0, pm_tr] at this
        refine le_trans (le_of_eq ?_) this
        ring)
  have outer := stage A hA (m-1) (bot n m) hc b hb (fun x hx => by
    rw [ck, cm]
    have := (inner x hx).1
    rw [pm_tr] at this
    exact this)
  refine ⟨outer.1, fun he => ?_⟩
  have hne : (bot n m).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a0, ha0⟩ := hne
  obtain ⟨x, hx, h1, _⟩ := outer.2 a0 ha0 he
  refine ⟨x, hx, fun a ha => ?_⟩
  rw [ck, cm] at h1
  obtain ⟨y, hy, h2, h3⟩ := (inner x hx).2 a ha (by rw [pm_tr]; exact h1)
  refine ⟨y, hy, ?_, h3⟩
  rw [ck, cm] at h2
  rw [← mrg_bk A x y h0, pm_tr]
  refine Eq.trans h2 ?_
  ring

noncomputable def Lam (n m D : ℕ) (A : Fin (n+m) → Fin (n+m) → ℝ) : ℝ :=
  ∑ i ∈ top' n m, (1 - A i i) * Real.log (1 - A i i) +
   ((D + ∑ s ∈ bot n m, ∑ j ∈ bot n m, A s j) * Real.log (D + ∑ s ∈ bot n m, ∑ j ∈ bot n m, A s j)) - D * Real.log D
   - (Phi (D+1+∑ s ∈ bot n m, ∑ j ∈ bot n m, A s j) - Phi (D+1))

lemma face_facts (n m : ℕ) (A : Fin (n+m) → Fin (n+m) → ℝ) (hA : Face m n A) :
    (∀ i j : Fin (n+m), i.val < n → j.val < n → i ≠ j → A i j = 0) ∧
    (∀ i : Fin (n+m), i.val < n → ∑ j ∈ bot n m, A i j = 1 - A i i) ∧
    (∀ i : Fin (n+m), i.val < n → ∑ s ∈ bot n m, A s i = 1 - A i i) ∧
    (∑ i ∈ top' n m, (1 - A i i) + ∑ s ∈ bot n m, ∑ j ∈ bot n m, A s j = m) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hA
  have h0 : ∀ i j : Fin (n+m), i.val < n → j.val < n → i ≠ j → A i j = 0 := by
    intro i j hi hj hij; apply h4; unfold Allowed; push Not; exact ⟨hi, hj, hij⟩
  have r : ∀ i : Fin (n+m), i.val < n → ∑ j ∈ bot n m, A i j = 1 - A i i := by
    intro i hi
    have := h2 i
    rw [sum_split, Finset.sum_eq_single_of_mem i ((mem_top' i).mpr hi) (fun j hj hji => h0 i j hi ((mem_top' j).mp hj) hji.symm)] at this
    linarith
  have r' : ∀ i : Fin (n+m), i.val < n → ∑ j ∈ bot n m, A j i = 1 - A i i := by
    intro i hi
    have := h3 i
    rw [sum_split, Finset.sum_eq_single_of_mem i ((mem_top' i).mpr hi) (fun j hj hji => h0 j i ((mem_top' j).mp hj) hi hji)] at this
    linarith
  refine ⟨h0, r, r', ?_⟩
  rw [Finset.sum_congr rfl fun i hi => (r i ((mem_top' i).mp hi)).symm, Finset.sum_comm, Finset.sum_comm (s := bot n m) (t := bot n m), ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ => ((sum_split n m (fun i => A i j)).symm.trans (h3 j))]
  simp [bot_card]

lemma lowA (n m D : ℕ) (hn : n = m + D) (hm : 0 < m) (hD : 0 < D) (A : Fin (n+m) → Fin (n+m) → ℝ) (hA : Face m n A)
    (hp : ∀ i j, Allowed n i j → 0 < A i j) :
    (m.factorial:ℝ)^2 * kap m D / ((m:ℝ)^m)^2 * Real.exp (Lam n m D A) ≤ pm A := by
  obtain ⟨h0, r, r', tot⟩ := face_facts n m A hA
  have nn := hA.1.1
  have csum := hA.1.2.2
  have rsum := hA.1.2.1
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have hne : (bot n m).Nonempty := Finset.card_pos.mp (by rw [bot_card]; exact hm)
  have pb : ∀ i j : Fin (n+m), j ∈ bot n m → 0 < A i j := fun i j hj => hp i j (Or.inr (Or.inl ((mem_bot j).mp hj)))
  have pb' : ∀ i j : Fin (n+m), j ∈ bot n m → 0 < A j i := fun i j hj => hp j i (Or.inl ((mem_bot j).mp hj))
  have hkap : 0 < kap m D := by unfold kap; positivity
  set ρ := ∑ s ∈ bot n m, ∑ j ∈ bot n m, A s j with hρd
  have hρ : 0 < ρ := Finset.sum_pos (fun s _ => Finset.sum_pos (fun j hj => pb s j hj) hne) hne
  refine (two n m hm A nn h0 _ (by positivity) ?_).1
  intro x y hx hy
  rw [bk_eval]
  set l : ℕ → ℝ := fun i => 1 - dA A i with hl
  have lt : ∀ i : Fin (n+m), i.val < n → l i.val = 1 - A i i := by
    intro i hi; simp [hl, dA, hi]
  have dpos : ∀ i, 0 < dA A i := by
    intro i; unfold dA; split_ifs with h
    · exact hp _ _ (Or.inr (Or.inr rfl))
    · norm_num
  have lpos : ∀ i, 0 < l i := by
    intro i
    by_cases h : i < n
    · have := lt ⟨i, by omega⟩ h
      simp only at this
      rw [this, ← r ⟨i, by omega⟩ h]
      exact Finset.sum_pos (fun j hj => pb _ j hj) hne
    · simp only [hl, dA, h, dif_neg, not_false_iff]; norm_num
  have apos : ∀ i, 0 < aA A y i := by
    intro i; unfold aA; split_ifs with h
    · exact Finset.sum_pos (fun j hj => mul_pos (hy j) (pb _ j hj)) hne
    · norm_num
  have bpos : ∀ i, 0 < bA A x i := by
    intro i; unfold bA; split_ifs with h
    · exact Finset.sum_pos (fun j hj => mul_pos (hx j) (pb' _ j hj)) hne
    · norm_num
  have cpos : 0 < cA A x y := Finset.sum_pos (fun j hj => mul_pos (hy j) (Finset.sum_pos (fun s hs => mul_pos (hx s) (pb s j hj)) hne)) hne
  have tl : ∀ F : ℕ → ℝ, ∑ i ∈ Finset.range (m+D), F i = ∑ i ∈ top' n m, F i.val := by
    intro F; rw [sum_top, hn]
  have W := W_main m D hm hD (dA A) (fun i => aA A y i * bA A x i) l (cA A x y) ρ cpos lpos (fun i => by simp only [hl]; linarith [dpos i])
    (fun i => by simp only [hl]; ring) (fun i => mul_pos (apos i) (bpos i)) hρ (by
      rw [tl, ← tot]; congr 1
      exact Finset.sum_congr rfl fun i hi => lt i ((mem_top' i).mp hi))
  have key1 : ∀ i ∈ top' n m, (1 - A i i) * Real.log (1 - A i i) + ∑ j ∈ bot n m, A i j * Real.log (y j) + ∑ s ∈ bot n m, A s i * Real.log (x s)
      ≤ l i.val * Real.log (aA A y i.val * bA A x i.val / l i.val) := by
    intro i hi
    have hi' := (mem_top' i).mp hi
    have lp := lpos i.val
    have e1 := lt i hi'
    have j1 := (jens (bot n m) (fun j => A i j / l i.val) y (fun j _ => div_nonneg (nn _ _) lp.le) (by rw [← Finset.sum_div, r i hi', ← e1]; field_simp) (fun j _ => hy j)).1
    have j2 := (jens (bot n m) (fun j => A j i / l i.val) x (fun j _ => div_nonneg (nn _ _) lp.le) (by rw [← Finset.sum_div, r' i hi', ← e1]; field_simp) (fun j _ => hx j)).1
    have a1 : ∑ j ∈ bot n m, A i j / l i.val * y j = aA A y i.val / l i.val := by
      simp only [aA, hi', dif_pos, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    have a2 : ∑ j ∈ bot n m, A j i / l i.val * x j = bA A x i.val / l i.val := by
      simp only [bA, hi', dif_pos, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [a1, Real.log_div (apos _).ne' lp.ne'] at j1
    rw [a2, Real.log_div (bpos _).ne' lp.ne'] at j2
    have b1 : l i.val * ∑ j ∈ bot n m, A i j / l i.val * Real.log (y j) = ∑ j ∈ bot n m, A i j * Real.log (y j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by field_simp
    have b2 : l i.val * ∑ j ∈ bot n m, A j i / l i.val * Real.log (x j) = ∑ j ∈ bot n m, A j i * Real.log (x j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by field_simp
    have c1 := mul_le_mul_of_nonneg_left j1 lp.le
    have c2 := mul_le_mul_of_nonneg_left j2 lp.le
    rw [b1] at c1; rw [b2] at c2
    rw [← e1, Real.log_div (mul_pos (apos _) (bpos _)).ne' lp.ne', Real.log_mul (apos _).ne' (bpos _).ne']
    linarith
  have key2 : ρ * Real.log ρ + ∑ s ∈ bot n m, ∑ j ∈ bot n m, A s j * (Real.log (x s) + Real.log (y j)) ≤ ρ * Real.log (cA A x y) := by
    have j1 := (jens (bot n m ×ˢ bot n m) (fun p => A p.1 p.2 / ρ) (fun p => x p.1 * y p.2) (fun p _ => div_nonneg (nn _ _) hρ.le)
      (by rw [← Finset.sum_div, Finset.sum_product, ← hρd]; field_simp) (fun p _ => mul_pos (hx _) (hy _))).1
    have a1 : ∑ p ∈ bot n m ×ˢ bot n m, A p.1 p.2 / ρ * (x p.1 * y p.2) = cA A x y / ρ := by
      rw [Finset.sum_product, Finset.sum_comm]; unfold cA
      simp only [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring
    rw [a1, Real.log_div cpos.ne' hρ.ne'] at j1
    have c1 := mul_le_mul_of_nonneg_left j1 hρ.le
    have b1 : ρ * ∑ p ∈ bot n m ×ˢ bot n m, A p.1 p.2 / ρ * Real.log (x p.1 * y p.2) = ∑ s ∈ bot n m, ∑ j ∈ bot n m, A s j * (Real.log (x s) + Real.log (y j)) := by
      rw [Finset.mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Real.log_mul (hx s).ne' (hy j).ne']; field_simp
    rw [b1] at c1; linarith
  have key3 := Finset.sum_le_sum key1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at key3
  have t1 : ∑ i ∈ top' n m, ∑ j ∈ bot n m, A i j * Real.log (y j) + ∑ s ∈ bot n m, ∑ j ∈ bot n m, A s j * Real.log (y j) = ∑ j ∈ bot n m, Real.log (y j) := by
    rw [← sum_split n m (fun i => ∑ j ∈ bot n m, A i j * Real.log (y j)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, csum j, one_mul]
  have t2 : ∑ i ∈ top' n m, ∑ s ∈ bot n m, A s i * Real.log (x s) + ∑ s ∈ bot n m, ∑ j ∈ bot n m, A s j * Real.log (x s) = ∑ s ∈ bot n m, Real.log (x s) := by
    rw [Finset.sum_comm (s := bot n m) (t := bot n m), ← sum_split n m (fun i => ∑ s ∈ bot n m, A s i * Real.log (x s)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, rsum j, one_mul]
  simp only [mul_add, Finset.sum_add_distrib] at key2
  have hfin : Real.exp (Lam n m D A) * (∏ i ∈ bot n m, x i) * (∏ i ∈ bot n m, y i) ≤ Real.exp (∑ i ∈ Finset.range (m+D), l i * Real.log ((aA A y i * bA A x i) / l i) + ρ * Real.log (cA A x y) - ρ * Real.log (ρ/(D+ρ)) - D * Real.log (D/(D+ρ))
      - (Phi (D+1+ρ) - Phi (D+1))) := by
    rw [← Real.exp_log (Finset.prod_pos (s := bot n m) fun i _ => hx i), ← Real.exp_log (Finset.prod_pos (s := bot n m) fun i _ => hy i), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Real.log_prod (fun i _ => (hx i).ne'), Real.log_prod (fun i _ => (hy i).ne'), tl, Real.log_div hρ.ne' (by positivity), Real.log_div hDr.ne' (by positivity)]
    unfold Lam
    rw [← hρd]
    nlinarith
  calc _ = (m.factorial:ℝ)^2 * (kap m D * (Real.exp (Lam n m D A) * (∏ i ∈ bot n m, x i) * (∏ i ∈ bot n m, y i))) := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := (mul_le_mul_of_nonneg_left hfin hkap.le).trans W
      rwa [show Ws (m+D) m = Ws n m from by rw [hn]] at this

lemma fam_face (n m : ℕ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a + m * b = 1) (h2 : n * b + m * c = 1) :
    Face m n (bk n (n+m) (fun _ => a) (fun _ => b) (fun _ => b) c) := by
  have ct : (top' n m).card = n := by
    have := sum_top n m (fun _ => 1)
    simp at this; exact_mod_cast this
  have hs : ∀ i j : Fin (n+m), bk n (n+m) (fun _ => a) (fun _ => b) (fun _ => b) c i j = bk n (n+m) (fun _ => a) (fun _ => b) (fun _ => b) c j i := by
    intro i j
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp [bk, hi, hj, eq_comm]
  have hr : ∀ i, ∑ j, bk n (n+m) (fun _ => a) (fun _ => b) (fun _ => b) c i j = 1 := by
    intro i
    rw [sum_split]
    by_cases hi : i.val < n
    · rw [Finset.sum_eq_single_of_mem i ((mem_top' i).mpr hi)]
      · have : ∑ j ∈ bot n m, bk n (n+m) (fun _ => a) (fun _ => b) (fun _ => b) c i j = ∑ j ∈ bot n m, b := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have : ¬ j.val < n := by rw [mem_bot] at hj; omega
          simp [bk, hi, this]
        rw [this]; simp [bot_card, bk, hi]; exact h1
      · intro j hj hji
        have hj' := (mem_top' j).mp hj
        have : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        simp [bk, hi, hj', this]
    · have e1 : ∑ j ∈ top' n m, bk n (n+m) (fun _ => a) (fun _ => b) (fun _ => b) c i j = ∑ j ∈ top' n m, b := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have := (mem_top' j).mp hj
        simp [bk, hi, this]
      have e2 : ∑ j ∈ bot n m, bk n (n+m) (fun _ => a) (fun _ => b) (fun _ => b) c i j = ∑ j ∈ bot n m, c := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have : ¬ j.val < n := by rw [mem_bot] at hj; omega
        simp [bk, hi, this]
      rw [e1, e2]; simp [bot_card, ct]; exact h2
  refine ⟨⟨?_, hr, ?_⟩, ?_⟩
  · intro i j; unfold bk; split_ifs <;> first | assumption | exact le_rfl
  · intro j; rw [← hr j]; exact Finset.sum_congr rfl fun i _ => hs i j
  · intro i j h
    unfold Allowed at h; push Not at h
    have : i.val ≠ j.val := fun h' => h.2.2 (Fin.ext h')
    simp [bk, h.1, h.2.1, this]

lemma lowA' (n m D : ℕ) (hn : n = m + D) (hm : 0 < m) (hD : 0 < D) (A : Fin (n+m) → Fin (n+m) → ℝ) (hA : Face m n A) :
    (m.factorial:ℝ)^2 * kap m D / ((m:ℝ)^m)^2 * Real.exp (Lam n m D A) ≤ pm A := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have hnr : (n:ℝ) = m + D := by rw [hn]; push_cast; ring
  have hnp : (0:ℝ) < n := by rw [hnr]; positivity
  have ha : 0 < 1 - (m:ℝ)/(2*n) := by
    rw [sub_pos, div_lt_one (by positivity)]; rw [hnr]; linarith
  set Ac := bk n (n+m) (fun _ => 1 - (m:ℝ)/(2*n)) (fun _ => 1/(2*(n:ℝ))) (fun _ => 1/(2*(n:ℝ))) (1/(2*(m:ℝ))) with hAc
  have fc : Face m n Ac := fam_face n m _ _ _ ha.le (by positivity) (by positivity) (by field_simp; ring) (by field_simp; ring)
  have pc : ∀ i j, Allowed n i j → 0 < Ac i j := by
    intro i j h
    have h1 : (0:ℝ) < 1/(2*(n:ℝ)) := by positivity
    have h2 : (0:ℝ) < 1/(2*(m:ℝ)) := by positivity
    rw [hAc]; unfold bk
    split_ifs with a1 a2 a3
    · exact ha
    · exfalso; rcases h with h | h | h
      · omega
      · omega
      · exact a3 (congrArg Fin.val h)
    · exact h1
    · exact h1
    · exact h2
  let Ae : ℝ → Fin (n+m) → Fin (n+m) → ℝ := fun ε i j => (1-ε) * A i j + ε * Ac i j
  have cAe : ∀ i j, Continuous fun ε => Ae ε i j := fun i j => by fun_prop
  have cA' : Continuous Ae := by fun_prop
  have cml : ∀ g : ℝ → ℝ, Continuous g → Continuous fun ε => g ε * Real.log (g ε) := fun g hg => Real.continuous_mul_log.comp hg
  have cρ : Continuous fun ε => ∑ s ∈ bot n m, ∑ j ∈ bot n m, Ae ε s j := continuous_finset_sum _ fun s _ => continuous_finset_sum _ fun j _ => cAe s j
  have cL : Continuous fun ε => Lam n m D (Ae ε) := by
    unfold Lam Phi
    refine ((((continuous_finset_sum _ fun i _ => cml _ (continuous_const.sub (cAe i i))).add (cml _ (continuous_const.add cρ))).sub continuous_const).sub ?_)
    exact ((cml _ (continuous_const.add cρ)).sub (continuous_const.add cρ)).sub continuous_const
  have := le_of_tendsto_of_tendsto (((continuous_const.mul (Real.continuous_exp.comp cL)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioo 0 1)))
    (((pm_cont.comp cA').tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioo 0 1))) (f := fun ε => (m.factorial:ℝ)^2 * kap m D / ((m:ℝ)^m)^2 * Real.exp (Lam n m D (Ae ε)))
    (b := nhdsWithin 0 (Set.Ioo (0:ℝ) 1)) (hb := by
      apply mem_closure_iff_nhdsWithin_neBot.mp
      rw [closure_Ioo (by norm_num)]; simp)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : ε ∈ Set.Ioo (0:ℝ) 1) => by
      have e1 : 0 < 1 - ε := by linarith [hε.2]
      refine lowA n m D hn hm hD (Ae ε) ⟨⟨?_, ?_, ?_⟩, ?_⟩ ?_
      · intro i j; exact add_nonneg (mul_nonneg e1.le (hA.1.1 i j)) (mul_nonneg hε.1.le (fc.1.1 i j))
      · intro i; simp only [Ae, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hA.1.2.1 i, fc.1.2.1 i]; ring
      · intro i; simp only [Ae, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hA.1.2.2 i, fc.1.2.2 i]; ring
      · intro i j h; simp only [Ae]; rw [hA.2 i j h, fc.2 i j h]; ring
      · intro i j h; exact add_pos_of_nonneg_of_pos (mul_nonneg e1.le (hA.1.1 i j)) (mul_pos hε.1 (pc i j h)))
  have e0 : Ae 0 = A := by funext i j; simp [Ae]
  simpa [e0] using this

lemma tang (l q : ℝ) (hl : 0 ≤ l) (hq : 0 < q) : l * Real.log q + l - q ≤ l * Real.log l ∧ (l * Real.log q + l - q = l * Real.log l → l = q) := by
  rcases hl.eq_or_lt with h | h
  · rw [← h]; simp; exact ⟨hq.le, fun h => by linarith⟩
  · have e : l * (q/l) = q := by field_simp
    have hp : 0 < q/l := by positivity
    refine ⟨?_, fun heq => ?_⟩
    · have := Real.log_le_sub_one_of_pos hp
      rw [Real.log_div hq.ne' h.ne'] at this
      nlinarith [mul_le_mul_of_nonneg_left this h.le]
    · by_contra hne
      have := Real.log_lt_sub_one_of_pos hp (fun h1 => hne (by field_simp at h1; exact h1.symm))
      rw [Real.log_div hq.ne' h.ne'] at this
      nlinarith [mul_lt_mul_of_pos_left this h]

noncomputable def HH (m D : ℝ) (r : ℝ) : ℝ := ((m - r) * Real.log (m - r) - (m-r) * Real.log (m+D)) + (D+r) * Real.log (D+r) - D * Real.log D - (Phi (D+1+r) - Phi (D+1))

lemma HH_mono (m D : ℝ) (hm : 0 < m) (hD : 0 < D) (hmD : m ≤ D^2) (r : ℝ) (h0 : 0 < r) (h1 : r ≤ m) : HH m D 0 < HH m D r := by
  have cml : ∀ g : ℝ → ℝ, Continuous g → Continuous fun ε => g ε * Real.log (g ε) := fun g hg => Real.continuous_mul_log.comp hg
  have mono : StrictMonoOn (HH m D) (Set.Icc 0 m) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 m)
    · apply Continuous.continuousOn
      unfold HH Phi
      have c1 : Continuous fun r : ℝ => m - r := by fun_prop
      have c2 : Continuous fun r : ℝ => D + r := by fun_prop
      have c3 : Continuous fun r : ℝ => D + 1 + r := by fun_prop
      exact ((((cml _ c1).sub (c1.mul continuous_const)).add (cml _ c2)).sub continuous_const).sub (((cml _ c3).sub c3).sub continuous_const)
    · intro x hx
      rw [interior_Icc] at hx
      have a1 : 0 < m - x := by linarith [hx.2]
      have a2 : 0 < D + x := by linarith [hx.1]
      have a3 : 0 < D + 1 + x := by linarith [hx.1]
      have d1 : HasDerivAt (fun r : ℝ => m - r) (-1) x := by simpa using (hasDerivAt_id x).const_sub m
      have d2 : HasDerivAt (fun r : ℝ => D + r) 1 x := by simpa using (hasDerivAt_id x).const_add D
      have d3 : HasDerivAt (fun r : ℝ => D + 1 + r) 1 x := by simpa using (hasDerivAt_id x).const_add (D+1)
      have H := ((((d1.mul (d1.log a1.ne')).sub (d1.mul_const (Real.log (m+D)))).add (d2.mul (d2.log a2.ne'))).sub_const (D * Real.log D)).sub
        (((d3.mul (d3.log a3.ne')).sub d3).sub_const (Phi (D+1)))
      have H' : HasDerivAt (HH m D) _ x := H
      rw [H'.deriv]
      have key : Real.log ((m-x) * (D+1+x)) < Real.log ((D+x) * (m+D)) := by
        apply Real.log_lt_log (by positivity)
        nlinarith [mul_pos hx.1 hD, mul_pos hx.1 hx.1, hx.1]
      rw [Real.log_mul a1.ne' a3.ne', Real.log_mul a2.ne' (by positivity)] at key
      have b1 : (m - x) * (-1/(m-x)) = -1 := by field_simp
      have b2 : (D + x) * (1/(D+x)) = 1 := by field_simp
      have b3 : (D + 1 + x) * (1/(D+1+x)) = 1 := by field_simp
      rw [b1, b2, b3]; linarith
  exact mono ⟨le_rfl, hm.le⟩ ⟨h0.le, h1⟩ h0

lemma Lam_low (n m D : ℕ) (hn : n = m + D) (hm : 0 < m) (hD : 0 < D) (hmD : (m:ℝ) ≤ (D:ℝ)^2) (A : Fin (n+m) → Fin (n+m) → ℝ) (hA : Face m n A) :
    m * Real.log (m/n) ≤ Lam n m D A ∧ (Lam n m D A = m * Real.log (m/n) →
      (∀ s ∈ bot n m, ∀ j ∈ bot n m, A s j = 0) ∧ ∀ i ∈ top' n m, 1 - A i i = m/n) := by
  obtain ⟨h0, r, r', tot⟩ := face_facts n m A hA
  have nn := hA.1.1
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have hnr : (n:ℝ) = m + D := by rw [hn]; push_cast; ring
  have hnp : (0:ℝ) < n := by rw [hnr]; positivity
  have ct : ((top' n m).card : ℝ) = n := by
    have := sum_top n m (fun _ => 1)
    simpa using this
  unfold Lam
  set ρ := ∑ s ∈ bot n m, ∑ j ∈ bot n m, A s j with hρd
  have hρ : 0 ≤ ρ := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => nn s j
  have lnn : ∀ i ∈ top' n m, 0 ≤ 1 - A i i := fun i hi => by
    rw [← r i ((mem_top' i).mp hi)]; exact Finset.sum_nonneg fun j _ => nn i j
  have hσ : 0 ≤ ∑ i ∈ top' n m, (1 - A i i) := Finset.sum_nonneg lnn
  have hσe : ∑ i ∈ top' n m, (1 - A i i) = m - ρ := by linarith
  have H0 : HH m D 0 = m * Real.log (m/n) := by
    unfold HH; rw [Real.log_div hmr.ne' hnp.ne', hnr]; simp; ring
  have S : (m - ρ) * Real.log (m-ρ) - (m-ρ) * Real.log (m+D) ≤ ∑ i ∈ top' n m, (1 - A i i) * Real.log (1 - A i i) := by
    rcases (show 0 ≤ m - ρ by linarith).eq_or_lt with h | h
    · rw [← h]
      rw [← h] at hσe
      have := (Finset.sum_eq_zero_iff_of_nonneg lnn).mp hσe
      rw [Finset.sum_eq_zero fun i hi => by rw [this i hi]; simp]; simp
    · have := Finset.sum_le_sum fun i hi => (tang (1 - A i i) ((m-ρ)/n) (lnn i hi) (by positivity)).1
      refine le_trans (le_of_eq ?_) this
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hσe]
      simp only [Finset.sum_const, nsmul_eq_mul, ct]
      rw [Real.log_div h.ne' hnp.ne', hnr]; field_simp; ring
  rcases hρ.eq_or_lt with h | h
  · rw [← h]; rw [← h] at S hσe
    have e1 : ∀ x : ℝ, x + ((D:ℝ) + 0) * Real.log (D + 0) - D * Real.log D - (Phi (D+1+0) - Phi (D+1)) = x := by intro x; simp
    rw [e1]
    have e2 : ((m:ℝ) - 0) * Real.log (m-0) - (m-0) * Real.log (m+D) = m * Real.log (m/n) := by
      rw [Real.log_div hmr.ne' hnp.ne', hnr]; simp; ring
    rw [e2] at S
    refine ⟨S, fun heq => ⟨?_, ?_⟩⟩
    · intro s hs j hj
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => Finset.sum_nonneg fun j _ => nn s j)).mp h.symm s hs
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn s j)).mp this j hj
    · intro i hi
      have t := fun i hi => tang (1 - A i i) (m/n) (lnn i hi) (by positivity)
      have e3 : ∑ i ∈ top' n m, ((1 - A i i) * Real.log (m/n) + (1 - A i i) - m/n) = ∑ i ∈ top' n m, (1 - A i i) * Real.log (1 - A i i) := by
        rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hσe]
        simp only [Finset.sum_const, nsmul_eq_mul, ct]; field_simp; ring
      exact (t i hi).2 ((Finset.sum_eq_sum_iff_of_le fun i hi => (t i hi).1).mp e3 i hi)
  · have M := HH_mono m D hmr hDr hmD ρ h (by linarith)
    rw [H0] at M
    unfold HH at M
    have : m * Real.log (m/n) < ∑ i ∈ top' n m, (1 - A i i) * Real.log (1 - A i i) + ((D + ρ) * Real.log (D + ρ)) - D * Real.log D - (Phi (D+1+ρ) - Phi (D+1)) := by linarith
    exact ⟨this.le, fun heq => absurd heq this.ne'⟩

lemma pm_exp {N : ℕ} (M : Fin N → Fin N → ℝ) (a : Fin N) (q : Fin N → ℝ) :
    pm (Function.update M a q) = ∑ c, q c * pm (Function.update M a (Pi.single c 1)) := by
  simp only [pm_update, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (σ a)]
  · simp
  · intro c _ hc; simp [Pi.single_apply, hc.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pm_scale {N : ℕ} (M : Fin N → Fin N → ℝ) (ρ γ : Fin N → ℝ) :
    pm (fun r c => ρ r * M r c * γ c) = (∏ r, ρ r) * (∏ c, γ c) * pm M := by
  unfold pm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp σ γ]; ring

lemma core (n m : ℕ) (hn : 1 < n) (δ ζ : ℝ) (b z u : Fin (n+m) → ℝ) (hb : ∀ i, 0 < b i) (hb1 : ∀ i : Fin (n+m), ¬ i.val < n → b i = 1)
    (f a : Fin (n+m)) (hf : ¬ f.val < n) (ha : ¬ a.val < n) (hfa : f ≠ a) (Q : Fin (n+m) → Fin (n+m) → ℝ)
    (Q1 : ∀ r c : Fin (n+m), r.val < n → c.val < n → Q r c = if r = c then δ else 0)
    (Q2 : ∀ r c : Fin (n+m), r.val < n → ¬ c.val < n → Q r c = b r)
    (Q3 : ∀ r c : Fin (n+m), ¬ r.val < n → Q r c = z c)
    (hz0 : ∀ c : Fin (n+m), ¬ c.val < n → z c = 0) (hz : ∀ c : Fin (n+m), c.val < n → z c * b c = ζ)
    (hu0 : ∀ c : Fin (n+m), ¬ c.val < n → u c = 0) (hQ : pm Q ≠ 0)
    (hAF : pm (Function.update (Function.update Q f u) a u) * pm Q = pm (Function.update Q a u) ^ 2) :
    ∃ C, ∀ c : Fin (n+m), c.val < n → u c * b c = C := by
  classical
  set R0 : Fin (n+m) → Fin (n+m) → ℝ := fun r c => if r.val < n then (if c.val < n then (if r = c then δ else 0) else 1) else (if c.val < n then ζ else 0) with hR0
  set G : (Fin (n+m) → ℝ) → (Fin (n+m) → ℝ) → ℝ := fun p q => pm (Function.update (Function.update R0 f p) a q) with hG
  have hscale : ∀ p q : Fin (n+m) → ℝ, pm (Function.update (Function.update Q f p) a q) = G (fun c => p c * b c) (fun c => q c * b c) := by
    intro p q
    have h1 := pm_scale (Function.update (Function.update Q f p) a q) (fun r => (b r)⁻¹) b
    rw [← Finset.prod_mul_distrib, Finset.prod_eq_one (fun i _ => inv_mul_cancel₀ (hb i).ne'), one_mul] at h1
    rw [← h1]; simp only [hG]; congr 1
    funext r c
    by_cases hra : r = a
    · subst hra; simp [hb1 _ ha]
    · rw [Function.update_of_ne hra, Function.update_of_ne hra]
      by_cases hrf : r = f
      · subst hrf; simp [hb1 _ hf]
      · rw [Function.update_of_ne hrf, Function.update_of_ne hrf]
        have hbr := (hb r).ne'
        by_cases hr : r.val < n <;> by_cases hc : c.val < n
        · rw [Q1 r c hr hc]; simp only [hR0, hr, hc, if_true]
          by_cases hrc : r = c
          · subst hrc; simp; field_simp
          · simp [hrc]
        · rw [Q2 r c hr hc, hb1 c hc]; simp only [hR0, hr, hc, if_true, if_false]; field_simp
        · rw [Q3 r c hr, hb1 r hr]; simp only [hR0, hr, hc, if_true, if_false]; rw [← hz c hc]; simp
        · rw [Q3 r c hr, hz0 c hc]; simp [hR0, hr, hc]
  have bil : ∀ p q, G p q = ∑ i, ∑ k, p i * q k * G (Pi.single i 1) (Pi.single k 1) := by
    intro p q
    simp only [hG]
    rw [pm_exp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Function.update_comm hfa, pm_exp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.update_comm hfa.symm]; ring
  have diag : ∀ i, G (Pi.single i 1) (Pi.single i 1) = 0 := by
    intro i
    simp only [hG, pm]
    apply Finset.sum_eq_zero
    intro σ _
    by_cases h : σ a = i
    · apply Finset.prod_eq_zero (Finset.mem_univ f)
      rw [Function.update_of_ne hfa, Function.update_self]
      have : σ f ≠ i := fun h' => hfa (σ.injective (h'.trans h.symm))
      simp [Pi.single_apply, this]
    · apply Finset.prod_eq_zero (Finset.mem_univ a)
      simp [Pi.single_apply, h]
  have symm : ∀ i k i' k' : Fin (n+m), i.val < n → k.val < n → i'.val < n → k'.val < n → i ≠ k → i' ≠ k' →
      G (Pi.single i 1) (Pi.single k 1) = G (Pi.single i' 1) (Pi.single k' 1) := by
    intro i k i' k' hi hk hi' hk' h h'
    let e1 : Equiv.Perm (Fin (n+m)) := Equiv.swap i i'
    let e2 : Equiv.Perm (Fin (n+m)) := Equiv.swap (e1 k) k'
    let e : Equiv.Perm (Fin (n+m)) := e1.trans e2
    have e1i : e1 i = i' := by simp [e1]
    have h1 : i' ≠ e1 k := by rw [← e1i]; exact fun h2 => h (e1.injective h2)
    have ei : e i = i' := by simp only [e, Equiv.trans_apply, e1i]; simp only [e2]; exact Equiv.swap_apply_of_ne_of_ne h1 h'
    have ek : e k = k' := by simp [e, e2]
    have swt : ∀ x y w : Fin (n+m), x.val < n → y.val < n → ((Equiv.swap x y w).val < n ↔ w.val < n) ∧ (¬ w.val < n → Equiv.swap x y w = w) := by
      intro x y w hx hy
      by_cases w1 : w = x
      · subst w1; simp [hx, hy]
      by_cases w2 : w = y
      · subst w2; simp [hx, hy]
      rw [Equiv.swap_apply_of_ne_of_ne w1 w2]; simp
    have e1k : (e1 k).val < n := ((swt i i' k hi hi').1).mpr hk
    have et : ∀ w, ((e w).val < n ↔ w.val < n) := fun w => ((swt (e1 k) k' (e1 w) e1k hk').1).trans (swt i i' w hi hi').1
    have eb : ∀ w : Fin (n+m), ¬ w.val < n → e w = w := by
      intro w hw
      have h3 := (swt i i' w hi hi').2 hw
      show e2 (e1 w) = w
      have h4 : e1 w = w := h3
      rw [h4]; exact (swt (e1 k) k' w e1k hk').2 hw
    simp only [hG]
    have hh1 := pm_perm (Function.update (Function.update R0 f (Pi.single i' 1)) a (Pi.single k' 1)) e
    have hh2 := pm_perm' (fun i => (Function.update (Function.update R0 f (Pi.single i' 1)) a (Pi.single k' 1)) (e i)) e
    rw [← hh1, ← hh2]
    congr 1
    funext r c
    by_cases hra : r = a
    · subst hra; rw [eb r ha]; simp only [Function.update_self, Pi.single_apply]
      have hh : (e c = k') ↔ (c = k) := ⟨fun h5 => e.injective (h5.trans ek.symm), fun h5 => by rw [h5]; exact ek⟩
      simp only [hh]
    · have hra' : e r ≠ a := fun h5 => hra (e.injective (h5.trans (eb a ha).symm))
      rw [Function.update_of_ne hra, Function.update_of_ne hra']
      by_cases hrf : r = f
      · subst hrf; rw [eb r hf]; simp only [Function.update_self, Pi.single_apply]
        have hh : (e c = i') ↔ (c = i) := ⟨fun h5 => e.injective (h5.trans ei.symm), fun h5 => by rw [h5]; exact ei⟩
        simp only [hh]
      · have hrf' : e r ≠ f := fun h5 => hrf (e.injective (h5.trans (eb f hf).symm))
        rw [Function.update_of_ne hrf, Function.update_of_ne hrf']
        have h6 : (e r = e c) ↔ (r = c) := e.injective.eq_iff
        simp only [hR0, et r, et c, h6]
  let i0 : Fin (n+m) := ⟨0, by omega⟩
  let k0 : Fin (n+m) := ⟨1, by omega⟩
  have hik : i0 ≠ k0 := by intro h; have := congrArg Fin.val h; simp [i0, k0] at this
  set κ := G (Pi.single i0 1) (Pi.single k0 1) with hκ
  have form : ∀ p q : Fin (n+m) → ℝ, (∀ c : Fin (n+m), ¬ c.val < n → p c = 0) → (∀ c : Fin (n+m), ¬ c.val < n → q c = 0) →
      G p q = κ * ((∑ i, p i) * (∑ i, q i) - ∑ i, p i * q i) := by
    intro p q hp hq
    rw [bil, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : p i * q i = ∑ k, if k = i then p i * q k else 0 := by simp
    rw [this, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hki : k = i
    · subst hki; rw [diag]; simp
    · rw [if_neg hki]
      by_cases hi : i.val < n
      · by_cases hk : k.val < n
        · rw [symm i k i0 k0 hi hk (by simp [i0]; omega) (by simp [k0]; omega) (Ne.symm hki) hik]; ring
        · rw [hq k hk]; ring
      · rw [hp i hi]; ring
  have q1 : Function.update Q f z = Q := by
    funext r; by_cases h : r = f
    · subst h; rw [Function.update_self]; funext c; exact (Q3 _ c hf).symm
    · rw [Function.update_of_ne h]
  have q2 : Function.update Q a z = Q := by
    funext r; by_cases h : r = a
    · subst h; rw [Function.update_self]; funext c; exact (Q3 _ c ha).symm
    · rw [Function.update_of_ne h]
  set U : Fin (n+m) → ℝ := fun c => u c * b c with hU
  set Z : Fin (n+m) → ℝ := fun c => z c * b c with hZ
  have U0 : ∀ c : Fin (n+m), ¬ c.val < n → U c = 0 := fun c hc => by simp [hU, hu0 c hc]
  have Z0 : ∀ c : Fin (n+m), ¬ c.val < n → Z c = 0 := fun c hc => by simp [hZ, hz0 c hc]
  have g1 := hscale z z
  rw [q1, q2] at g1
  have g2 := hscale z u
  rw [q1] at g2
  have g3 := hscale u u
  rw [g1, g2, g3] at hAF
  rw [g1] at hQ
  change G U U * G Z Z = G Z U ^ 2 at hAF
  change G Z Z ≠ 0 at hQ
  have ct : ((top' n m).card : ℝ) = n := by
    have := sum_top n m (fun _ => 1)
    simpa using this
  have sm : ∀ F : Fin (n+m) → ℝ, (∀ c : Fin (n+m), ¬ c.val < n → F c = 0) → ∑ c, F c = ∑ c ∈ top' n m, F c := by
    intro F hF; rw [sum_split, Finset.sum_eq_zero (s := bot n m), add_zero]
    intro c hc; exact hF c (by rw [mem_bot] at hc; omega)
  have s1 : ∑ c, Z c = n * ζ := by
    rw [sm Z Z0, Finset.sum_congr rfl fun c hc => hz c ((mem_top' c).mp hc)]; simp [ct]
  have s2 : ∑ c, Z c * Z c = n * ζ^2 := by
    have h7 : ∀ c ∈ top' n m, Z c * Z c = ζ^2 := fun c hc => by rw [show Z c = ζ from hz c ((mem_top' c).mp hc)]; ring
    rw [sm _ (fun c hc => by rw [Z0 c hc]; ring), Finset.sum_congr rfl h7]; simp [ct]
  have s3 : ∑ c, Z c * U c = ζ * ∑ c, U c := by
    rw [sm _ (fun c hc => by rw [Z0 c hc]; ring), sm U U0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c hc => by rw [show Z c = ζ from hz c ((mem_top' c).mp hc)]
  rw [form U U U0 U0, form Z Z Z0 Z0, form Z U Z0 U0, s1, s2, s3] at hAF
  rw [form Z Z Z0 Z0, s1, s2] at hQ
  have hκ0 : κ ≠ 0 := fun h => hQ (by rw [h]; ring)
  have hζ0 : ζ ≠ 0 := fun h => hQ (by rw [h]; ring)
  have hnr : (1:ℝ) < n := by exact_mod_cast hn
  set W := ∑ c, U c with hW
  set V := ∑ c, U c * U c with hV
  have e1 : (n:ℝ) * V = W^2 := by
    have : (κ^2 * ζ^2 * (n - 1)) * (n * V) = (κ^2 * ζ^2 * (n-1)) * W^2 := by linear_combination -hAF
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hκ0) (pow_ne_zero 2 hζ0)) (by linarith : (0:ℝ) < n - 1).ne') this
  have e2 : ∑ c ∈ top' n m, (n * U c - W)^2 = 0 := by
    have a1 : ∑ c ∈ top' n m, U c = W := (sm U U0).symm
    have a2 : ∑ c ∈ top' n m, U c * U c = V := (sm _ (fun c hc => by rw [U0 c hc]; ring)).symm
    calc _ = ∑ c ∈ top' n m, ((n:ℝ)^2 * (U c * U c) - 2 * n * W * U c + W^2) := Finset.sum_congr rfl fun c _ => by ring
      _ = (n:ℝ)^2 * V - 2 * n * W * W + n * W^2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a1, a2]; simp [ct]
      _ = 0 := by linear_combination (n:ℝ) * e1
  refine ⟨W / n, fun c hc => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg _)).mp e2 c ((mem_top' c).mpr hc)
  have h5 : n * U c - W = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp this
  have : U c = W / n := by rw [eq_div_iff (by positivity)]; linarith
  exact this

lemma jens_eq {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (h1 : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 < x i)
    (he : ∑ i ∈ s, w i * Real.log (x i) = Real.log (∑ i ∈ s, w i * x i)) : ∀ i ∈ s, x i = ∑ i ∈ s, w i * x i := by
  have hS := (jens s w x (fun i hi => (hw i hi).le) h1 hx).2
  set S := ∑ i ∈ s, w i * x i with hSd
  have le : ∀ i ∈ s, w i * Real.log (x i) ≤ w i * (Real.log S + (x i / S - 1)) := by
    intro i hi
    have := Real.log_le_sub_one_of_pos (div_pos (hx i hi) hS)
    rw [Real.log_div (hx i hi).ne' hS.ne'] at this
    exact mul_le_mul_of_nonneg_left (by linarith) (hw i hi).le
  have tot : ∑ i ∈ s, w i * Real.log (x i) = ∑ i ∈ s, w i * (Real.log S + (x i / S - 1)) := by
    rw [he]
    have : ∑ i ∈ s, w i * (Real.log S + (x i / S - 1)) = (Real.log S - 1) * ∑ i ∈ s, w i + (1/S) * ∑ i ∈ s, w i * x i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, h1, ← hSd]; field_simp; ring
  intro i hi
  have e := (Finset.sum_eq_sum_iff_of_le le).mp tot i hi
  have e' := mul_left_cancel₀ (hw i hi).ne' e
  by_contra hne
  have := Real.log_lt_sub_one_of_pos (div_pos (hx i hi) hS) (fun h => hne ((div_eq_one_iff_eq hS.ne').mp h))
  rw [Real.log_div (hx i hi).ne' hS.ne'] at this
  linarith

lemma avg {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (i : Fin n) : ∑ σ : Equiv.Perm (Fin n), f (σ i) = (n.factorial / n : ℝ) * ∑ j, f j := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have ind : ∀ i', ∑ σ : Equiv.Perm (Fin n), f (σ i') = ∑ σ : Equiv.Perm (Fin n), f (σ i) := by
    intro i'
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i i')) (fun σ => f (σ i))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp
  have h1 : ∑ i', ∑ σ : Equiv.Perm (Fin n), f (σ i') = n.factorial * ∑ j, f j := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun σ _ => Equiv.sum_comp σ f]; simp [Fintype.card_perm]
  rw [Finset.sum_congr rfl fun i' _ => ind i'] at h1
  simp at h1
  field_simp; linarith

lemma sym_low (n m D : ℕ) (hn : n = m + D) (hm : 0 < m) (hD : 0 < D) (δ : ℝ) (hδ : 0 < δ) (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) :
    n.factorial * δ^D * Real.exp ((m/n:ℝ) * ∑ i ∈ Finset.range n, Real.log (u i)) ≤ pm (tw n D (fun _ => δ) u) ∧
    (n.factorial * δ^D * Real.exp ((m/n:ℝ) * ∑ i ∈ Finset.range n, Real.log (u i)) = pm (tw n D (fun _ => δ) u) → ∀ p q, p < n → q < n → u p = u q) := by
  have hn0 : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  set X : Equiv.Perm (Fin n) → ℝ := fun σ => ∏ i, tw n D (fun _ => δ) u i (σ i) with hX
  have tp : ∀ i j, 0 < tw n D (fun _ => δ) u i j := by intro i j; unfold tw; split_ifs; exacts [hδ, hu _]
  have Xp : ∀ σ, 0 < X σ := fun σ => Finset.prod_pos fun i _ => tp _ _
  have hf : (0:ℝ) < n.factorial := by positivity
  have hw1 : ∑ σ : Equiv.Perm (Fin n), (1/(n.factorial:ℝ)) = 1 := by simp [Fintype.card_perm]; field_simp
  have L : ∑ σ : Equiv.Perm (Fin n), (1/(n.factorial:ℝ)) * Real.log (X σ) = D * Real.log δ + (m/n:ℝ) * ∑ i ∈ Finset.range n, Real.log (u i) := by
    rw [← Finset.mul_sum]
    have : ∀ σ, Real.log (X σ) = ∑ i, Real.log (tw n D (fun _ => δ) u i (σ i)) := fun σ => Real.log_prod (fun i _ => (tp _ _).ne')
    simp only [this]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => avg hn0 (fun j => Real.log (tw n D (fun _ => δ) u i j)) i]
    have h2 : ∀ i : Fin n, (n.factorial / n : ℝ) * ∑ j, Real.log (tw n D (fun _ => δ) u i j) = if i.val < D then (n.factorial / n : ℝ) * (n * Real.log δ) else (n.factorial / n : ℝ) * ∑ i ∈ Finset.range n, Real.log (u i) := by
      intro i; split_ifs with h
      · simp [tw, h]
      · simp only [tw, h, if_false]; rw [Fin.sum_univ_eq_sum_range (fun j => Real.log (u j)) n]
    rw [Finset.sum_congr rfl fun i _ => h2 i, count_lt D n (by omega)]
    have : (n:ℝ) - D = m := by rw [hn]; push_cast; ring
    rw [this]; field_simp
  have pmX : ∑ σ : Equiv.Perm (Fin n), (1/(n.factorial:ℝ)) * X σ = (1/(n.factorial:ℝ)) * pm (tw n D (fun _ => δ) u) := by
    rw [← Finset.mul_sum]; rfl
  have J := jens Finset.univ (fun _ : Equiv.Perm (Fin n) => 1/(n.factorial:ℝ)) X (fun _ _ => by positivity) hw1 (fun σ _ => Xp σ)
  have hexp : δ^D * Real.exp ((m/n:ℝ) * ∑ i ∈ Finset.range n, Real.log (u i)) = Real.exp (D * Real.log δ + (m/n:ℝ) * ∑ i ∈ Finset.range n, Real.log (u i)) := by
    rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [mul_assoc, hexp, ← L]
  obtain ⟨J1, J2⟩ := J
  constructor
  · have := Real.exp_le_exp.mpr J1
    rw [Real.exp_log J2, pmX] at this
    calc _ ≤ (n.factorial:ℝ) * ((1/(n.factorial:ℝ)) * pm (tw n D (fun _ => δ) u)) := mul_le_mul_of_nonneg_left this hf.le
      _ = _ := by field_simp
  · intro he p q hp hq
    have he' : ∑ σ : Equiv.Perm (Fin n), (1/(n.factorial:ℝ)) * Real.log (X σ) = Real.log (∑ σ : Equiv.Perm (Fin n), (1/(n.factorial:ℝ)) * X σ) := by
      rw [pmX, ← he, ← mul_assoc, one_div, inv_mul_cancel₀ hf.ne', one_mul, Real.log_exp]
    have E := jens_eq Finset.univ (fun _ : Equiv.Perm (Fin n) => 1/(n.factorial:ℝ)) X (fun _ _ => by positivity) hw1 (fun σ _ => Xp σ) he'
    by_cases hpq : p = q
    · rw [hpq]
    let P : Fin n := ⟨p, hp⟩
    let R : Fin n := ⟨q, hq⟩
    have hPR : P ≠ R := fun h => hpq (congrArg Fin.val h)
    let i0 : Fin n := ⟨0, hn0⟩
    let i1 : Fin n := ⟨n-1, by omega⟩
    have h01 : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp only [i1, i0] at this; omega
    let e1 : Equiv.Perm (Fin n) := Equiv.swap i1 P
    let σ : Equiv.Perm (Fin n) := e1.trans (Equiv.swap (e1 i0) R)
    have e1i : e1 i1 = P := by simp [e1]
    have s1 : σ i1 = P := by
      simp only [σ, Equiv.trans_apply, e1i]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => h01 (e1.injective (e1i.trans h))) hPR
    have s0 : σ i0 = R := by simp [σ]
    let τ : Equiv.Perm (Fin n) := (Equiv.swap i0 i1).trans σ
    have t1 : τ i1 = R := by simp only [τ, Equiv.trans_apply, Equiv.swap_apply_right]; exact s0
    have t0 : τ i0 = P := by simp only [τ, Equiv.trans_apply, Equiv.swap_apply_left]; exact s1
    have eq := (E σ (Finset.mem_univ _)).trans (E τ (Finset.mem_univ _)).symm
    simp only [hX] at eq
    have mem : i0 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i1), ← Finset.mul_prod_erase _ _ mem,
      ← Finset.mul_prod_erase _ (fun i => tw n D (fun _ => δ) u i (τ i)) (Finset.mem_univ i1), ← Finset.mul_prod_erase _ (fun i => tw n D (fun _ => δ) u i (τ i)) mem] at eq
    have rest : ∏ i ∈ (Finset.univ.erase i1).erase i0, tw n D (fun _ => δ) u i (τ i) = ∏ i ∈ (Finset.univ.erase i1).erase i0, tw n D (fun _ => δ) u i (σ i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have h3 := Finset.ne_of_mem_erase hi
      have h4 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      congr 1
      simp only [τ, Equiv.trans_apply]; rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
    rw [rest, s1, s0, t1, t0] at eq
    have rp : 0 < ∏ i ∈ (Finset.univ.erase i1).erase i0, tw n D (fun _ => δ) u i (σ i) := Finset.prod_pos fun i _ => tp _ _
    have v1 : ∀ j, tw n D (fun _ => δ) u i1 j = u j.val := by
      intro j; have : ¬ (n - 1 < D) := by omega
      simp [tw, i1, this]
    have v0 : ∀ j, tw n D (fun _ => δ) u i0 j = δ := by intro j; simp [tw, i0, hD]
    rw [v1, v1, v0, v0] at eq
    exact mul_right_cancel₀ (mul_pos hδ rp).ne' eq

noncomputable def PP (n m D : ℕ) : ℝ := (m.factorial:ℝ)^2 * kap m D / ((m:ℝ)^m)^2 * Real.exp (m * Real.log (m/n))

lemma PP_eq (n m D : ℕ) (hn : n = m + D) (hm : 0 < m) (hD : 0 < D) :
    PP n m D * ((m:ℝ)^m)^2 = (m.factorial:ℝ)^2 * (n.factorial * ((D:ℝ)/n)^D / (D.factorial * m.factorial)) * Real.exp ((m/n:ℝ) * (n * (2 * Real.log (m/n)))) := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have hnr : (n:ℝ) = m + D := by rw [hn]; push_cast; ring
  have hnp : (0:ℝ) < n := by rw [hnr]; positivity
  have e1 : Real.exp (m * Real.log (m/n)) = ((m:ℝ)/n)^m := by rw [← Real.log_pow, Real.exp_log (by positivity)]
  have e2 : (m/n:ℝ) * (n * (2 * Real.log (m/n))) = (2*m : ℕ) * Real.log (m/n) := by push_cast; field_simp
  have e3 : Real.exp ((m/n:ℝ) * (n * (2 * Real.log (m/n)))) = ((m:ℝ)/n)^(2*m) := by rw [e2, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [e3]; unfold PP kap; rw [e1, ← hnr, ← hn]
  have : (n:ℝ)^n = (n:ℝ)^m * (n:ℝ)^D := by rw [← pow_add, ← hn]
  rw [this]
  rw [div_pow, div_pow, div_pow, pow_mul, pow_mul]
  field_simp
  try ring

lemma pm_bk0 (n m D : ℕ) (hn : n = m + D) (d a b : ℕ → ℝ) (δ : ℝ) (hd : ∀ i, i < n → d i = δ) :
    pm (bk n (n+m) d a b 0) = (m.factorial:ℝ)^2 * (pm (tw n D (fun _ => δ) (fun i => a i * b i)) / (D.factorial * m.factorial)) := by
  rw [bk_eval, tw_eval n D m _ _ (by omega)]
  congr 1
  have : Rp n d (fun i => a i * b i) = Rp n (fun _ => δ) (fun i => a i * b i) := by
    unfold Rp; refine Finset.prod_congr rfl fun i hi => by rw [hd i (Finset.mem_range.mp hi)]
  unfold Ws
  rw [this, Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp; field_simp
  · intro k _; simp

lemma uniqL (n m D : ℕ) (hn : n = m + D) (hm : 0 < m) (hD : 0 < D) (hn1 : 1 < n) (A : Fin (n+m) → Fin (n+m) → ℝ) (hA : Face m n A)
    (M0 : ∀ s ∈ bot n m, ∀ j ∈ bot n m, A s j = 0) (ll : ∀ i ∈ top' n m, 1 - A i i = m/n) (hP : pm A = PP n m D) :
    ∀ i ∈ top' n m, ∀ a ∈ bot n m, A i a = 1/n := by
  obtain ⟨h0, r, r', tot⟩ := face_facts n m A hA
  have nn := hA.1.1
  have csum := hA.1.2.2
  have rsum := hA.1.2.1
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have hnr : (n:ℝ) = m + D := by rw [hn]; push_cast; ring
  have hnp : (0:ℝ) < n := by rw [hnr]; positivity
  have hkap : 0 < kap m D := by unfold kap; positivity
  have hPP : 0 < PP n m D := by unfold PP; positivity
  have lp : (0:ℝ) < m/n := by positivity
  have hδ : (0:ℝ) < D/n := by positivity
  have hAd : ∀ i ∈ top' n m, A i i = D/n := by
    intro i hi; have := ll i hi
    have h2 : (D:ℝ)/n = 1 - m/n := by rw [hnr]; field_simp; ring
    rw [h2]; linarith
  have hdA : ∀ i, i < n → dA A i = D/n := by
    intro i hi; simp only [dA, hi, dif_pos]; exact hAd _ ((mem_top' _).mpr hi)
  have hcA : ∀ x y, cA A x y = 0 := by
    intro x y; unfold cA
    exact Finset.sum_eq_zero fun j hj => by rw [Finset.sum_eq_zero fun s hs => by rw [M0 s hs j hj, mul_zero], mul_zero]
  have apos : ∀ y : Fin (n+m) → ℝ, (∀ i, 0 < y i) → ∀ i, 0 < aA A y i := by
    intro y hy i; unfold aA; split_ifs with h
    · by_contra hcon
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hy j).le (nn _ j))).mp (le_antisymm (not_lt.mp hcon) (Finset.sum_nonneg (fun j _ => mul_nonneg (hy j).le (nn _ j))))
      have h3 := r ⟨i, by omega⟩ h
      rw [ll _ ((mem_top' _).mpr h), Finset.sum_eq_zero fun j hj => (mul_eq_zero.mp (hz j hj)).resolve_left (hy j).ne'] at h3
      linarith
    · norm_num
  have bpos : ∀ y : Fin (n+m) → ℝ, (∀ i, 0 < y i) → ∀ i, 0 < bA A y i := by
    intro y hy i; unfold bA; split_ifs with h
    · by_contra hcon
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hy j).le (nn j _))).mp (le_antisymm (not_lt.mp hcon) (Finset.sum_nonneg (fun j _ => mul_nonneg (hy j).le (nn j _))))
      have h3 := r' ⟨i, by omega⟩ h
      rw [ll _ ((mem_top' _).mpr h), Finset.sum_eq_zero fun j hj => (mul_eq_zero.mp (hz j hj)).resolve_left (hy j).ne'] at h3
      linarith
    · norm_num
  have logb : ∀ x y : Fin (n+m) → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      n * (2 * Real.log (m/n)) * (m/n:ℝ) + (∑ s ∈ bot n m, Real.log (x s) + ∑ j ∈ bot n m, Real.log (y j)) ≤ (m/n:ℝ) * ∑ i ∈ Finset.range n, Real.log (aA A y i * bA A x i) := by
    intro x y hx hy
    have each : ∀ i ∈ top' n m, (m/n:ℝ) * (2 * Real.log (m/n)) + (∑ s ∈ bot n m, A s i * Real.log (x s) + ∑ j ∈ bot n m, A i j * Real.log (y j)) ≤ (m/n:ℝ) * Real.log (aA A y i.val * bA A x i.val) := by
      intro i hi
      have hi' := (mem_top' i).mp hi
      have j1 := (jens (bot n m) (fun j => A i j / (m/n)) y (fun j _ => div_nonneg (nn _ _) lp.le) (by rw [← Finset.sum_div, r i hi', ll i hi]; field_simp) (fun j _ => hy j)).1
      have j2 := (jens (bot n m) (fun j => A j i / (m/n)) x (fun j _ => div_nonneg (nn _ _) lp.le) (by rw [← Finset.sum_div, r' i hi', ll i hi]; field_simp) (fun j _ => hx j)).1
      have a1 : ∑ j ∈ bot n m, A i j / (m/n) * y j = aA A y i.val / (m/n) := by
        simp only [aA, hi', dif_pos]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      have a2 : ∑ j ∈ bot n m, A j i / (m/n) * x j = bA A x i.val / (m/n) := by
        simp only [bA, hi', dif_pos]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [a1, Real.log_div (apos y hy _).ne' lp.ne'] at j1
      rw [a2, Real.log_div (bpos x hx _).ne' lp.ne'] at j2
      have b1 : (m/n:ℝ) * ∑ j ∈ bot n m, A i j / (m/n) * Real.log (y j) = ∑ j ∈ bot n m, A i j * Real.log (y j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by field_simp
      have b2 : (m/n:ℝ) * ∑ j ∈ bot n m, A j i / (m/n) * Real.log (x j) = ∑ j ∈ bot n m, A j i * Real.log (x j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by field_simp
      have c1 := mul_le_mul_of_nonneg_left j1 lp.le
      have c2 := mul_le_mul_of_nonneg_left j2 lp.le
      rw [b1] at c1; rw [b2] at c2
      rw [Real.log_mul (apos y hy _).ne' (bpos x hx _).ne']
      linarith
    have S := Finset.sum_le_sum each
    have ct : ((top' n m).card : ℝ) = n := by
      have := sum_top n m (fun _ => 1)
      simpa using this
    rw [← Finset.mul_sum, sum_top n m (fun i => Real.log (aA A y i * bA A x i)), Finset.sum_add_distrib, Finset.sum_add_distrib] at S
    have t1 : ∑ i ∈ top' n m, ∑ j ∈ bot n m, A i j * Real.log (y j) = ∑ j ∈ bot n m, Real.log (y j) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj => ?_
      have := csum j
      rw [sum_split, Finset.sum_eq_zero (s := bot n m) (fun s hs => M0 s hs j hj), add_zero] at this
      rw [← Finset.sum_mul, this, one_mul]
    have t2 : ∑ i ∈ top' n m, ∑ j ∈ bot n m, A j i * Real.log (x j) = ∑ j ∈ bot n m, Real.log (x j) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj => ?_
      have := rsum j
      rw [sum_split, Finset.sum_eq_zero (s := bot n m) (fun s hs => M0 j hj s hs), add_zero] at this
      rw [← Finset.sum_mul, this, one_mul]
    rw [t1, t2] at S
    simp only [Finset.sum_const, nsmul_eq_mul, ct] at S
    linarith
  have low : ∀ x y : Fin (n+m) → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      PP n m D * ((m:ℝ)^m)^2 * (∏ i ∈ bot n m, x i) * (∏ i ∈ bot n m, y i) ≤ (m.factorial:ℝ)^2 * ((n.factorial * ((D:ℝ)/n)^D * Real.exp ((m/n:ℝ) * ∑ i ∈ Finset.range n, Real.log (aA A y i * bA A x i))) / (D.factorial * m.factorial)) := by
    intro x y hx hy
    rw [PP_eq n m D hn hm hD, ← Real.exp_log (Finset.prod_pos (s := bot n m) fun i _ => hx i), ← Real.exp_log (Finset.prod_pos (s := bot n m) fun i _ => hy i),
      Real.log_prod (fun i _ => (hx i).ne'), Real.log_prod (fun i _ => (hy i).ne'), mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    have := Real.exp_le_exp.mpr (logb x y hx hy)
    calc _ = (m.factorial:ℝ)^2 * (n.factorial * ((D:ℝ)/n)^D / (D.factorial * m.factorial)) * Real.exp (n * (2 * Real.log (m/n)) * (m/n:ℝ) + (∑ s ∈ bot n m, Real.log (x s) + ∑ j ∈ bot n m, Real.log (y j))) := by
          rw [mul_assoc]; congr 3; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have sl := fun x y (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) => sym_low n m D hn hm hD (D/n) hδ (fun i => aA A y i * bA A x i) (fun i => mul_pos (apos y hy i) (bpos x hx i))
  have T := two n m hm A nn h0 (PP n m D) hPP (fun x y hx hy => by
    rw [hcA, pm_bk0 n m D hn _ _ _ (D/n) hdA]
    refine (low x y hx hy).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_right (sl x y hx hy).1 (by positivity))
  obtain ⟨x, hx, hy'⟩ := T.2 hP
  have main : ∀ a ∈ bot n m, ∃ C, ∀ c : Fin (n+m), c.val < n → A c a * bA A x c.val = C := by
    intro a ha
    obtain ⟨y, hy, e1, e2⟩ := hy' a ha
    by_cases hm1 : m = 1
    · have : bot n m = {a} := by
        obtain ⟨a', ha'⟩ := Finset.card_eq_one.mp ((bot_card n m).trans hm1)
        rw [ha'] at ha ⊢; rw [Finset.mem_singleton.mp ha]
      refine ⟨(m/n) * (x a * (m/n)), fun c hc => ?_⟩
      have h1 := r c hc
      have h2 := r' c hc
      rw [ll c ((mem_top' c).mpr hc), this, Finset.sum_singleton] at h1 h2
      simp only [bA, hc, dif_pos, this, Finset.sum_singleton]
      rw [h1, h2]
    obtain ⟨f, hf, hfa⟩ := Finset.exists_mem_ne (show 1 < (bot n m).card by rw [bot_card]; omega) a
    have e3 := e2 f hf hfa
    have pq : pm (mrg (tr (mrg A x)) y) = pm (bk n (n+m) (dA A) (aA A y) (bA A x) (cA A x y)) := by rw [← mrg_bk A x y h0, pm_tr]
    have uc := (sl x y hx hy).2 (by
      have g1 := low x y hx hy
      have g2 := (sl x y hx hy).1
      rw [← e1, hcA, pm_bk0 n m D hn _ _ _ (D/n) hdA] at g1
      have g3 := le_of_mul_le_mul_left g1 (by positivity)
      exact le_antisymm g2 ((div_le_div_iff_of_pos_right (by positivity)).mp g3))
    have hf' : ¬ f.val < n := by rw [mem_bot] at hf; omega
    have ha' : ¬ a.val < n := by rw [mem_bot] at ha; omega
    have res := core n m hn1 (D/n) (aA A y 0 * bA A x 0) (fun i => bA A x i.val) (fun c => if c.val < n then aA A y c.val else 0) (tr (mrg A x) a)
      (fun i => bpos x hx _) (fun i hi => by simp [bA, hi]) f a hf' ha' hfa (mrg (tr (mrg A x)) y)
      (fun r c hr hc => by
        have h1 : r ∉ bot n m := by rw [mem_bot]; omega
        have h2 : c ∉ bot n m := by rw [mem_bot]; omega
        simp only [mrg, bl, tr, h1, h2, if_false]
        by_cases h : r = c
        · subst h; simp [hAd r ((mem_top' r).mpr hr)]
        · rw [if_neg h]; exact h0 c r hc hr (Ne.symm h))
      (fun r c hr hc => by
        have h1 : r ∉ bot n m := by rw [mem_bot]; omega
        have h2 : c ∈ bot n m := by rw [mem_bot]; omega
        simp only [mrg, bl, tr, h1, h2, if_false, if_true, bA, hr, dif_pos])
      (fun r c hr => by
        have h1 : r ∈ bot n m := by rw [mem_bot]; omega
        by_cases hc : c.val < n
        · have h2 : c ∉ bot n m := by rw [mem_bot]; omega
          simp only [mrg, bl, tr, h1, h2, if_false, if_true, aA, hc, dif_pos]
        · have h2 : c ∈ bot n m := by rw [mem_bot]; omega
          simp only [mrg, bl, tr, h1, h2, if_true, hc, if_false]
          exact Finset.sum_eq_zero fun j hj => by rw [Finset.sum_eq_zero fun s hs => by rw [M0 s hs j hj, mul_zero], mul_zero])
      (fun c hc => by simp [hc]) (fun c hc => by simp only [hc, if_true]; exact uc c.val 0 hc (by omega))
      (fun c hc => by
        have h2 : c ∈ bot n m := by rw [mem_bot]; omega
        simp only [mrg, bl, tr, h2, if_true]
        exact Finset.sum_eq_zero fun s hs => by rw [M0 s hs a ha, mul_zero])
      (by rw [pq, e1]
          have := Finset.prod_pos (s := bot n m) (fun i _ => hx i)
          have := Finset.prod_pos (s := bot n m) (fun i _ => hy i)
          positivity) e3
    obtain ⟨C, hC⟩ := res
    refine ⟨C, fun c hc => ?_⟩
    have h2 : c ∉ bot n m := by rw [mem_bot]; omega
    have := hC c hc
    simpa only [mrg, bl, tr, h2, if_false] using this
  choose! C hC using main
  have bc : ∀ i ∈ top' n m, bA A x i.val = (∑ a ∈ bot n m, C a) / (m/n) := by
    intro i hi
    have hi' := (mem_top' i).mp hi
    rw [eq_div_iff lp.ne', ← ll i hi, ← r i hi', Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [← hC a ha i hi']; ring
  intro i hi a ha
  have ct : ((top' n m).card : ℝ) = n := by
    have := sum_top n m (fun _ => 1)
    simpa using this
  have same : ∀ k ∈ top' n m, A k a = A i a := by
    intro k hk
    have h1 := hC a ha k ((mem_top' k).mp hk)
    have h2 := hC a ha i ((mem_top' i).mp hi)
    rw [bc k hk, ← bc i hi] at h1
    exact mul_right_cancel₀ (bpos x hx i.val).ne' (h1.trans h2.symm)
  have := csum a
  rw [sum_split, Finset.sum_eq_zero (s := bot n m) (fun s hs => M0 s hs a ha), add_zero, Finset.sum_congr rfl same] at this
  simp only [Finset.sum_const, nsmul_eq_mul, ct] at this
  field_simp; linarith

lemma min_bk (n m D : ℕ) (hn : n = m + D) : (fun i j => boundaryMinimizer m n i j) = bk n (n+m) (fun _ => (D:ℝ)/n) (fun _ => 1/(n:ℝ)) (fun _ => 1/(n:ℝ)) 0 := by
  funext i j
  have : (n:ℝ) - m = D := by rw [hn]; push_cast; ring
  unfold boundaryMinimizer bk
  rw [this]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp [hi, hj, Fin.ext_iff]

end Prove2MePermanentFace.Proof_threshold_unique_minimizer

open Prove2MePermanentFace.Proof_threshold_unique_minimizer

theorem Prove2MePermanentFace.threshold_unique_minimizer (m n : ℕ) (hm : 0 < m) (hn : 1 < n)
    (hthreshold : (m : ℝ) + Real.sqrt m ≤ n) :
    let A₀ := boundaryMinimizer m n
    Face m n A₀ ∧
    Matrix.permanent A₀ =
      ((n.factorial : ℝ) * m.factorial * ((n : ℝ)-m)^(n-m)) /
        ((n-m).factorial * (n : ℝ)^(n+m)) ∧
    ∀ A, Face m n A → Matrix.permanent A₀ ≤ Matrix.permanent A ∧
      (Matrix.permanent A₀ = Matrix.permanent A → A = A₀) := by
  intro A₀
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hsq : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmr
  have hmn : m < n := by have : (m:ℝ) < n := by linarith
                         exact_mod_cast this
  obtain ⟨D, hD⟩ : ∃ D, n = m + D := ⟨n - m, by omega⟩
  have hD0 : 0 < D := by omega
  have hDr : (0:ℝ) < D := by exact_mod_cast hD0
  have hnr : (n:ℝ) = m + D := by rw [hD]; push_cast; ring
  have hnp : (0:ℝ) < n := by rw [hnr]; positivity
  have hmD : (m:ℝ) ≤ (D:ℝ)^2 := by
    have h1 : Real.sqrt m ≤ D := by linarith
    calc (m:ℝ) = Real.sqrt m ^ 2 := (Real.sq_sqrt hmr.le).symm
      _ ≤ _ := pow_le_pow_left₀ hsq.le h1 2
  have hA0 : (fun i j => A₀ i j) = bk n (n+m) (fun _ => (D:ℝ)/n) (fun _ => 1/(n:ℝ)) (fun _ => 1/(n:ℝ)) 0 := min_bk n m D hD
  have F0 : Face m n A₀ := by
    have := fam_face n m ((D:ℝ)/n) (1/n) 0 (by positivity) (by positivity) le_rfl (by rw [hnr]; field_simp; ring) (by field_simp; ring)
    rw [← hA0] at this; exact this
  have val : pm (fun i j => A₀ i j) = (m.factorial:ℝ)^2 * ((n.factorial * ((D:ℝ)/n)^D * (1/(n:ℝ) * (1/n))^m) / (D.factorial * m.factorial)) := by
    rw [hA0, pm_bk0 n m D hD _ _ _ ((D:ℝ)/n) (fun _ _ => rfl)]
    congr 2
    have : tw n D (fun _ => (D:ℝ)/n) (fun _ => 1/(n:ℝ) * (1/n)) = fun i j => (if i.val < D then (D:ℝ)/n else 1/(n:ℝ) * (1/n)) := by
      funext i j; simp [tw]
    rw [this, ← pm_T, pm_rows, Fin.prod_univ_eq_prod_range (fun i => if i < D then (D:ℝ)/n else 1/(n:ℝ) * (1/n)) n]
    have h2 : Finset.range n = Finset.range (D + m) := by congr 1; omega
    rw [h2, Finset.prod_range_add, Finset.prod_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)]
    simp; ring
  have valP : pm (fun i j => A₀ i j) = PP n m D := by
    have h1 := PP_eq n m D hD hm hD0
    have e2 : (m/n:ℝ) * (n * (2 * Real.log (m/n))) = (2*m : ℕ) * Real.log (m/n) := by push_cast; field_simp
    rw [e2, ← Real.log_pow, Real.exp_log (by positivity)] at h1
    have hmp : ((m:ℝ)^m)^2 ≠ 0 := by positivity
    apply mul_right_cancel₀ hmp
    rw [h1, val, div_pow _ _ (2*m), pow_mul, pow_mul, mul_pow, one_div, inv_pow]
    field_simp
    ring
  refine ⟨F0, ?_, ?_⟩
  · rw [pm_eq, val, show n - m = D by omega, show (n:ℝ) - m = D by rw [hnr]; ring]
    have : (n:ℝ)^(n+m) = (n:ℝ)^D * ((n:ℝ)^m * (n:ℝ)^m) := by rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this, div_pow, mul_pow, one_div, inv_pow]; field_simp
  · intro A hA
    have hA' : Face m n (fun i j => A i j) := hA
    have L1 := lowA' n m D hD hm hD0 _ hA'
    obtain ⟨L2, L3⟩ := Lam_low n m D hD hm hD0 hmD _ hA'
    have hkap : 0 < kap m D := by unfold kap; positivity
    have hK : 0 < (m.factorial:ℝ)^2 * kap m D / ((m:ℝ)^m)^2 := by positivity
    have L4 : PP n m D ≤ (m.factorial:ℝ)^2 * kap m D / ((m:ℝ)^m)^2 * Real.exp (Lam n m D (fun i j => A i j)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr L2) hK.le
    rw [pm_eq, pm_eq, valP]
    refine ⟨L4.trans L1, fun he => ?_⟩
    have L5 : Real.exp (Lam n m D (fun i j => A i j)) = Real.exp (m * Real.log (m/n)) := by
      have : (m.factorial:ℝ)^2 * kap m D / ((m:ℝ)^m)^2 * Real.exp (Lam n m D (fun i j => A i j)) = (m.factorial:ℝ)^2 * kap m D / ((m:ℝ)^m)^2 * Real.exp (m * Real.log (m/n)) :=
        le_antisymm (L1.trans he.symm.le) L4
      exact mul_left_cancel₀ hK.ne' this
    obtain ⟨M0, ll⟩ := L3 (Real.exp_injective L5)
    have uL := uniqL n m D hD hm hD0 hn _ hA' M0 ll he.symm
    have hAt : Face m n (tr (fun i j => A i j)) := by
      refine ⟨⟨fun i j => hA.1.1 j i, hA.1.2.2, hA.1.2.1⟩, fun i j h => hA.2 j i ?_⟩
      intro h2; apply h
      rcases h2 with h2 | h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h2.symm)
    have uK := uniqL n m D hD hm hD0 hn _ hAt (fun s hs j hj => M0 j hj s hs) ll (by rw [pm_tr]; exact he.symm)
    have h0 := (face_facts n m _ hA').1
    ext i j
    have hv := congrFun (congrFun hA0 i) j
    simp only at hv
    rw [hv]
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · by_cases hij : i = j
      · subst hij
        have := ll i ((mem_top' i).mpr hi)
        simp only [bk, hi, if_true]
        have h2 : (D:ℝ)/n = 1 - m/n := by rw [hnr]; field_simp; ring
        rw [h2]; linarith
      · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp only [bk, hi, hj, if_true, this, if_false]
        exact h0 i j hi hj hij
    · simp only [bk, hi, hj, if_true, if_false]
      exact uL i ((mem_top' i).mpr hi) j ((mem_bot j).mpr (by omega))
    · simp only [bk, hi, hj, if_true, if_false]
      exact uK j ((mem_top' j).mpr hj) i ((mem_bot i).mpr (by omega))
    · simp only [bk, hi, hj, if_false]
      exact M0 i ((mem_bot i).mpr (by omega)) j ((mem_bot j).mpr (by omega))
