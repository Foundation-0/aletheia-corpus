-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeSimplexCover.Proof_improve_ball_cover.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeSimplexCover

open scoped Classical

open Prove2MeSimplexCover

namespace Prove2MeSimplexCover.Proof_improve_ball_cover

theorem size_lemma (n a b : ℕ) (hn : 5 ≤ n) (hab : a + b ≤ n) (ha : 0 < a) (hb : 0 < b)
    (h : (n/2) * ((n+1)/2) * ((n+1-a) * (n+1-b)) ≤ a * b * ((n/2+1) * ((n+1)/2+1))) :
    a + b = n ∧ (a = n/2 ∨ a = (n+1)/2) := by
  obtain ⟨r, s, hr, hs, hrs, h1⟩ : ∃ r s, n/2 = r ∧ (n+1)/2 = s ∧ r + s = n ∧ (r = s ∨ s = r+1) :=
    ⟨_, _, rfl, rfl, by omega, by omega⟩
  rw [hr, hs] at h ⊢
  obtain ⟨c, hc⟩ : ∃ c, n = a + b + c := ⟨n - a - b, by omega⟩
  have e1 : n + 1 - a = b + c + 1 := by omega
  have e2 : n + 1 - b = a + c + 1 := by omega
  rw [e1, e2] at h
  have key : a * b ≤ r * s := by
    zify at *
    have h4 : 4 * ((a:ℤ) * b) ≤ ((r:ℤ)+s)^2 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
    rcases h1 with h1 | h1 <;> rw [h1] at h4 ⊢ <;> ring_nf at h4 ⊢ <;> omega
  have h2 : r * s * (c+1) ≤ a * b := by
    have : (n+1) * (r * s * (c+1)) ≤ (n+1) * (a * b) := by
      have e3 : (b+c+1)*(a+c+1) = a*b + (c+1)*(n+1) := by rw [hc]; ring
      have e4 : (r+1)*(s+1) = r*s + (n+1) := by rw [← hrs]; ring
      rw [e3, e4] at h
      nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hrs0 : 0 < r * s := Nat.mul_pos (by omega) (by omega)
  have hc0 : c = 0 := by
    by_contra hne
    have : 1 ≤ c := by omega
    nlinarith
  subst hc0
  have h5 : a * b = r * s := by nlinarith
  refine ⟨by omega, ?_⟩
  have : ((a:ℤ) - r) * (a - s) = 0 := by
    zify at *
    have : (b:ℤ) = r + s - a := by linarith
    rw [this] at h5
    linarith
  rcases mul_eq_zero.1 this with h | h
  · left; omega
  · right; omega

noncomputable def FF {N : ℕ} (L : ℝ) (α β : Fin N → ℝ) : ℝ :=
  ∑ j, α j * β j - (∑ j, α j) * (∑ j, β j) / N
   + L / 2 * ((∑ j, α j ^ 2 - (∑ j, α j)^2 / N) + (∑ j, β j ^ 2 - (∑ j, β j)^2 / N))

theorem FF_shift {N : ℕ} (hN : 2 ≤ N) (L : ℝ) (α β : Fin N → ℝ) (j : Fin N) (s : ℝ) :
    FF L (fun k => α k + if k = j then s else 0) (fun k => β k - if k = j then s else 0)
     = FF L α β + s * ((β j - α j) - ((∑ k, β k) - ∑ k, α k)/N
        + L * (α j - β j) - L * ((∑ k, α k) - ∑ k, β k)/N) - s^2 * ((1 - L) * (1 - 1/N)) := by
  have hN0 : (N:ℝ) ≠ 0 := by positivity
  have e1 : ∑ k, (α k + if k = j then s else 0) = ∑ k, α k + s := by
    simp [Finset.sum_add_distrib]
  have e2 : ∑ k, (β k - if k = j then s else 0) = ∑ k, β k - s := by
    simp [Finset.sum_sub_distrib]
  have e3 : ∑ k, (α k + if k = j then s else 0)^2 = ∑ k, α k^2 + 2 * s * α j + s^2 := by
    have : ∀ k, (α k + if k = j then s else 0)^2 = α k^2 + if k = j then 2 * s * α j + s^2 else 0 := by
      intro k; split_ifs with h
      · subst h; ring
      · ring
    simp only [this, Finset.sum_add_distrib]; simp; ring
  have e4 : ∑ k, (β k - if k = j then s else 0)^2 = ∑ k, β k^2 - 2 * s * β j + s^2 := by
    have : ∀ k, (β k - if k = j then s else 0)^2 = β k^2 + if k = j then - 2 * s * β j + s^2 else 0 := by
      intro k; split_ifs with h
      · subst h; ring
      · ring
    simp only [this, Finset.sum_add_distrib]; simp; ring
  have e5 : ∑ k, (α k + if k = j then s else 0) * (β k - if k = j then s else 0)
      = ∑ k, α k * β k + s * (β j - α j) - s^2 := by
    have : ∀ k, (α k + if k = j then s else 0) * (β k - if k = j then s else 0)
       = α k * β k + if k = j then s * (β j - α j) - s^2 else 0 := by
      intro k; split_ifs with h
      · subst h; ring
      · ring
    simp only [this, Finset.sum_add_distrib]; simp; ring
  unfold FF
  rw [e1, e2, e3, e4, e5]
  field_simp
  ring

theorem FF_nonneg {N : ℕ} (hN : 2 ≤ N) (L : ℝ) (hL : L < 1) (i : Fin N)
    (hd : ∀ α β : Fin N → ℝ, (∀ j, 0 ≤ α j) → (∀ j, 0 ≤ β j) → α i = 0 → β i = 0 →
      (∀ j, α j * β j = 0) → 0 ≤ FF L α β) :
    ∀ m : ℕ, ∀ α β : Fin N → ℝ, (∀ j, 0 ≤ α j) → (∀ j, 0 ≤ β j) → α i = 0 → β i = 0 →
      (Finset.univ.filter (fun j => α j * β j ≠ 0)).card = m →
      0 ≤ FF L α β ∧ (FF L α β = 0 → ∀ j, α j * β j = 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro α β hα hβ hαi hβi hm
  by_cases hall : ∀ j, α j * β j = 0
  · exact ⟨hd α β hα hβ hαi hβi hall, fun _ => hall⟩
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  have hαj : 0 < α j := lt_of_le_of_ne (hα j) (fun h => hj (by rw [← h]; ring))
  have hβj : 0 < β j := lt_of_le_of_ne (hβ j) (fun h => hj (by rw [← h]; ring))
  have hij : i ≠ j := by rintro rfl; exact absurd hαi hαj.ne'
  have hκ : 0 < (1 - L) * (1 - 1/(N:ℝ)) := by
    have : (1:ℝ)/N < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast hN
    exact mul_pos (by linarith) (by linarith)
  have step : ∀ s : ℝ, -α j ≤ s → s ≤ β j → (α j + s = 0 ∨ β j - s = 0) →
      0 ≤ FF L (fun k => α k + if k = j then s else 0) (fun k => β k - if k = j then s else 0) := by
    intro s h1 h2 h3
    refine (ih _ ?_ _ _ ?_ ?_ ?_ ?_ rfl).1
    · rw [← hm]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j, by simpa using hj, ?_⟩
        rcases h3 with h3 | h3 <;> simp [h3]
      · intro k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hk : k = j
        · subst hk; intro _; exact hj
        · simp [hk]
    · intro k; by_cases hk : k = j
      · subst hk; simp; linarith
      · simp [hk, hα k]
    · intro k; by_cases hk : k = j
      · subst hk; simp; linarith
      · simp [hk, hβ k]
    · simp [hij, hαi]
    · simp [hij, hβi]
  have pos : 0 < FF L α β := by
    have s1 := step (-α j) le_rfl (by linarith) (by left; ring)
    have s2 := step (β j) (by linarith) le_rfl (by right; ring)
    rw [FF_shift hN] at s1 s2
    set d := ((β j - α j) - ((∑ k, β k) - ∑ k, α k)/N
        + L * (α j - β j) - L * ((∑ k, α k) - ∑ k, β k)/N)
    have k1 : 0 < (-α j)^2 * ((1 - L) * (1 - 1/(N:ℝ))) := mul_pos (by nlinarith) hκ
    have k2 : 0 < (β j)^2 * ((1 - L) * (1 - 1/(N:ℝ))) := mul_pos (by positivity) hκ
    rcases le_total 0 d with h | h
    · nlinarith
    · nlinarith
  exact ⟨pos.le, fun h => absurd h pos.ne'⟩

theorem disj_bound {N : ℕ} (α : Fin N → ℝ) (A B : Finset (Fin N)) (hN : A.card + B.card < N)
   (hA : ∀ j, j ∉ A → α j = 0) :
   (∑ j, α j)^2 * ((N - A.card : ℝ)/ (A.card * N)) ≤ ∑ j, α j ^2 - (∑ j, α j)^2/N ∧
   (∑ j, α j)^2 * ((N - A.card : ℝ)/ (A.card * N)) + ∑ j ∈ A, (α j - (∑ j, α j)/A.card)^2 = ∑ j, α j ^2 - (∑ j, α j)^2/N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have e1 : ∑ j, α j = ∑ j ∈ A, α j := (Finset.sum_subset (Finset.subset_univ A) (fun j _ h => hA j h)).symm
  have e2 : ∑ j, α j^2 = ∑ j ∈ A, α j^2 := (Finset.sum_subset (Finset.subset_univ A) (fun j _ h => by rw [hA j h]; simp)).symm
  have main : (∑ j, α j)^2 * ((N - A.card : ℝ)/ (A.card * N)) + ∑ j ∈ A, (α j - (∑ j, α j)/A.card)^2 = ∑ j, α j ^2 - (∑ j, α j)^2/N := by
    rw [e1, e2]
    set P := ∑ j ∈ A, α j
    rcases Nat.eq_zero_or_pos A.card with h | h
    · have : A = ∅ := Finset.card_eq_zero.1 h
      simp [P, this]
    · have ha : (0:ℝ) < A.card := by exact_mod_cast h
      have : ∑ j ∈ A, (α j - P/A.card)^2 = ∑ j ∈ A, α j^2 - 2 * (P/A.card) * P + A.card * (P/A.card)^2 := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        congr 2
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      field_simp
      ring
  exact ⟨by rw [← main]; have := Finset.sum_nonneg (fun j (_ : j ∈ A) => sq_nonneg (α j - (∑ j, α j)/A.card)); linarith, main⟩

noncomputable def lam (n : ℕ) : ℝ :=
  Real.sqrt (((n/2 : ℕ):ℝ) * (((n+1)/2 : ℕ):ℝ) / ((((n/2 : ℕ):ℝ)+1) * ((((n+1)/2 : ℕ):ℝ)+1)))

theorem lam_facts (n : ℕ) (hn : 5 ≤ n) : 0 < lam n ∧ lam n < 1 ∧
   (lam n)^2 * ((((n/2 : ℕ):ℝ)+1) * ((((n+1)/2 : ℕ):ℝ)+1)) = ((n/2 : ℕ):ℝ) * (((n+1)/2 : ℕ):ℝ) := by
  have hr : (0:ℝ) < ((n/2 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n/2)
  have hs : (0:ℝ) < (((n+1)/2 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < (n+1)/2)
  unfold lam
  refine ⟨by positivity, ?_, ?_⟩
  · rw [Real.sqrt_lt' one_pos, div_lt_iff₀ (by positivity)]; nlinarith
  · rw [Real.sq_sqrt (by positivity)]; field_simp

theorem size_real (n a b : ℕ) (hn : 5 ≤ n) (hab : a + b ≤ n) (ha : 0 < a) (hb : 0 < b)
    (h : (lam n)^2 * (((n+1:ℕ):ℝ) - a) * (((n+1:ℕ):ℝ) - b) ≤ a * b) :
    a + b = n ∧ (a = n/2 ∨ a = (n+1)/2) ∧ (lam n)^2 * (((n+1:ℕ):ℝ) - a) * (((n+1:ℕ):ℝ) - b) = a * b := by
  obtain ⟨h0, h1, h2⟩ := lam_facts n hn
  have key := size_lemma n a b hn hab ha hb (by
    have c1 : (((n+1-a : ℕ)):ℝ) = ((n+1:ℕ):ℝ) - a := by rw [Nat.cast_sub (by omega)]
    have c2 : (((n+1-b : ℕ)):ℝ) = ((n+1:ℕ):ℝ) - b := by rw [Nat.cast_sub (by omega)]
    have : ((n/2 : ℕ):ℝ) * (((n+1)/2 : ℕ):ℝ) * (((n+1-a : ℕ):ℝ) * ((n+1-b : ℕ):ℝ)) ≤ a * b * ((((n/2 : ℕ):ℝ)+1) * ((((n+1)/2 : ℕ):ℝ)+1)) := by
      rw [c1, c2, ← h2]
      have : (0:ℝ) < (((n/2 : ℕ):ℝ)+1) * ((((n+1)/2 : ℕ):ℝ)+1) := by positivity
      nlinarith
    exact_mod_cast this)
  refine ⟨key.1, key.2, ?_⟩
  have hrs : n/2 + (n+1)/2 = n := by omega
  have hrs' : ((n/2 : ℕ):ℝ) + (((n+1)/2 : ℕ):ℝ) = n := by exact_mod_cast hrs
  have hab' : (a:ℝ) + b = n := by exact_mod_cast key.1
  rcases key.2 with h | h
  · have h3 : b = (n+1)/2 := by omega
    rw [← h, ← h3] at h2
    push_cast
    rw [← h2]; rw [← hab']; ring
  · have h3 : b = n/2 := by omega
    rw [← h, ← h3] at h2
    push_cast
    rw [mul_comm (a:ℝ) b, ← h2, ← hab']; ring

def gN : ℕ → ℕ → ℝ
  | 0, 1 => 1
  | 1, 2 => 1
  | 2, 0 => 1
  | 1, 0 => -1
  | 2, 1 => -1
  | 0, 2 => -1
  | _, _ => 0

theorem gN_big (i j : ℕ) (h : 3 ≤ i ∨ 3 ≤ j) : gN i j = 0 := by
  match i, j, h with
  | k+3, _, _ => rfl
  | 0, k+3, _ => rfl
  | 1, k+3, _ => rfl
  | 2, k+3, _ => rfl

theorem gN_props : (∀ i j, gN i j = - gN j i) ∧ (∀ i, gN 0 i + (gN 1 i + gN 2 i) = 0) ∧
    (∀ i i' j, i ≠ i' → gN i j * gN i' j ≤ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases h : 3 ≤ i ∨ 3 ≤ j
    · rw [gN_big i j h, gN_big j i h.symm]; simp
    · have h1 : i < 3 := by omega
      have h2 : j < 3 := by omega
      interval_cases i <;> interval_cases j <;> simp [gN]
  · intro i
    by_cases h : 3 ≤ i
    · simp [gN_big _ i (Or.inr h)]
    · have h2 : i < 3 := by omega
      interval_cases i <;> simp [gN]
  · intro i i' j hii
    by_cases h : 3 ≤ i ∨ 3 ≤ j
    · rw [gN_big i j h]; simp
    by_cases h' : 3 ≤ i'
    · rw [gN_big i' j (Or.inl h')]; simp
    have h1 : i < 3 := by omega
    have h2 : j < 3 := by omega
    have h3 : i' < 3 := by omega
    interval_cases i <;> interval_cases i' <;> first | exact absurd rfl hii | (interval_cases j <;> simp [gN])

theorem flow_g (N r s : ℕ) (hN : N = r + s + 1) (hr : 2 ≤ r) (hs : 3 ≤ s) :
      ∃ g : Fin N → Fin N → ℝ, (∀ i j, g i j = - g j i) ∧ (∀ i, ∑ j, g j i = 0) ∧
        (∀ i i' j, i ≠ i' → g i j * g i' j ≤ 0) ∧
        ∃ T U V : Finset (Fin N), Disjoint U V ∧ Disjoint U T ∧ Disjoint V T ∧ (∀ x, x ∈ U ∨ x ∈ V ∨ x ∈ T) ∧
        U.card = r - 1 ∧ V.card = s - 1 ∧ (∀ i j, i ∉ T → g i j = 0) ∧
        (∀ j ∈ T, ∀ i ∈ T, ∀ i' ∈ T, i ≠ j → i' ≠ j → i ≠ i' → ∀ l ∈ T, l = j ∨ l = i ∨ l = i') ∧
        ∃ i1 i2, i1 ∈ T ∧ i2 ∈ T ∧ g i1 i2 ≠ 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
  refine ⟨fun i j => gN i.val j.val, ?_, ?_, ?_, Finset.univ.filter (fun x => x.val < 3),
    Finset.univ.filter (fun x => 3 ≤ x.val ∧ x.val < r + 2), Finset.univ.filter (fun x => r + 2 ≤ x.val),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩
  · intro i j
    exact gN_props.1 _ _
  · intro i
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have : ∑ x : Fin M, gN x.succ.succ.succ.val i.val = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      exact gN_big _ _ (Or.inl (by simp))
    rw [this, add_zero]
    exact gN_props.2.1 _
  · intro i i' j hii
    exact gN_props.2.2 _ _ _ (fun h => hii (Fin.ext h))
  · rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · have : (Finset.univ.filter (fun x : Fin (M+3) => 3 ≤ x.val ∧ x.val < r + 2)) = Finset.Ico (⟨3, by omega⟩ : Fin (M+3)) ⟨r+2, by omega⟩ := by
      ext x; simp [Fin.le_def, Fin.lt_def]
    rw [this, Fin.card_Ico]; simp
  · have : (Finset.univ.filter (fun x : Fin (M+3) => r + 2 ≤ x.val)) = Finset.Ici (⟨r+2, by omega⟩ : Fin (M+3)) := by
      ext x; simp [Fin.le_def]
    rw [this, Fin.card_Ici]; simp; omega
  · intro i j hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact gN_big _ _ (Or.inl (by omega))
  · intro j hj i hi i' hi' h1 h2 h3 l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, ne_eq] at *
    omega
  · simp
  · simp
  · simp [gN]

theorem flow_h (N r s : ℕ) (hN : N = r + s + 1) (hr : 2 ≤ r) (hs : 3 ≤ s) :
    ∃ h : Finset (Fin N) → Fin N → ℝ,
      (∀ A, ∑ i ∈ Aᶜ, h A i = 0) ∧
      (∀ A i, i ∉ A → h A i + h (insert i A)ᶜ i = 0) ∧
      (∀ A, ∀ j ∈ A, (∑ i ∈ Aᶜ, h (insert i A)ᶜ j)^2 ≤ ∑ i ∈ Aᶜ, (h (insert i A)ᶜ j)^2) ∧
      ∃ A i, A.card = r ∧ i ∉ A ∧ h A i ≠ 0 := by
  obtain ⟨g, hg1, hg2, hg3, T, U, V, hUV, hUT, hVT, hun, hU, hV, hgT, hT3, i1, i2, hi1, hi2, hi12⟩ :=
    flow_g N r s hN hr hs
  have hgT' : ∀ i j, j ∉ T → g i j = 0 := by
    intro i j hj; rw [hg1, hgT _ _ hj]; simp
  have hgd : ∀ i, g i i = 0 := fun i => by have := hg1 i i; linarith
  obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨v1, hv1, v2, hv2, hv12⟩ : ∃ v1 ∈ V, ∃ v2 ∈ V, v1 ≠ v2 :=
    Finset.one_lt_card.1 (by omega)
  rw [Finset.disjoint_left] at hUV hUT hVT
  refine ⟨fun A i => if (A \ T = U ∨ A \ T = V) then ∑ j ∈ A, g j i else 0, ?_, ?_, ?_, ?_⟩
  · intro A
    dsimp only
    split_ifs
    · have h1 : ∑ i, ∑ j ∈ A, g j i = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro j _
        have := hg2 j
        rw [Finset.sum_congr rfl (fun x _ => hg1 j x), Finset.sum_neg_distrib, this, neg_zero]
      have h2 : ∑ i ∈ A, ∑ j ∈ A, g j i = 0 := by
        have h3 : ∑ i ∈ A, ∑ j ∈ A, g j i = ∑ i ∈ A, ∑ j ∈ A, g i j := Finset.sum_comm
        have h4 : ∑ i ∈ A, ∑ j ∈ A, g j i = - ∑ i ∈ A, ∑ j ∈ A, g i j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => hg1 j i
        linarith
      have := Finset.sum_add_sum_compl A (fun i => ∑ j ∈ A, g j i)
      linarith
    · simp
  · intro A i hi
    dsimp only
    by_cases hiT : i ∈ T
    · have e : ((insert i A)ᶜ \ T = U ∨ (insert i A)ᶜ \ T = V) ↔ (A \ T = U ∨ A \ T = V) := by
        constructor
        · rintro (h | h)
          · right; ext x; have := Finset.ext_iff.1 h x; have := hun x; have := @hUV x; have := @hVT x
            simp at *; grind
          · left; ext x; have := Finset.ext_iff.1 h x; have := hun x; have := @hUV x; have := @hUT x
            simp at *; grind
        · rintro (h | h)
          · right; ext x; have := Finset.ext_iff.1 h x; have := hun x; have := @hUV x; have := @hVT x
            simp at *; grind
          · left; ext x; have := Finset.ext_iff.1 h x; have := hun x; have := @hUV x; have := @hUT x
            simp at *; grind
      simp only [e]
      split_ifs
      · have := Finset.sum_add_sum_compl (insert i A) (fun j => g j i)
        rw [Finset.sum_insert hi, hgd, hg2] at this
        linarith
      · simp
    · have : ∀ X : Finset (Fin N), ∑ j ∈ X, g j i = 0 := fun X =>
        Finset.sum_eq_zero fun j _ => hgT' _ _ hiT
      simp [this]
  · intro A j hj
    have gen : ∀ x : Fin N → ℝ, (∀ i ∈ Aᶜ, ∀ i' ∈ Aᶜ, i ≠ i' → x i * x i' ≤ 0) →
        (∑ i ∈ Aᶜ, x i)^2 ≤ ∑ i ∈ Aᶜ, (x i)^2 := by
      intro x hx
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      calc ∑ i' ∈ Aᶜ, x i * x i' ≤ ∑ i' ∈ Aᶜ, if i' = i then x i ^ 2 else 0 := by
            refine Finset.sum_le_sum fun i' hi' => ?_
            split_ifs with h
            · rw [h]; exact (sq _).symm.le
            · exact hx i hi i' hi' (fun h' => h h'.symm)
        _ = _ := by rw [Finset.sum_ite_eq']; simp [hi]
    apply gen
    intro i hi i' hi' hii
    dsimp only
    rw [Finset.mem_compl] at hi hi'
    split_ifs with h1 h2
    · by_cases hjT : j ∈ T
      · by_cases hh : i ∈ T ∧ i' ∈ T
        · obtain ⟨hiT, hiT'⟩ := hh
          have key : ∀ i i', i ∉ A → i' ∉ A → i ∈ T → i' ∈ T → i ≠ i' →
              ∑ l ∈ (insert i A)ᶜ, g l j = g i' j := by
            intro i i' hi hi' hiT hiT' hii
            apply Finset.sum_eq_single i'
            · intro l hl hl'
              by_cases hlT : l ∈ T
              · rcases hT3 j hjT i hiT i' hiT' (by rintro rfl; exact hi hj) (by rintro rfl; exact hi' hj) hii l hlT with h | h | h
                · rw [h, hgd]
                · simp [h] at hl
                · exact absurd h hl'
              · exact hgT _ _ hlT
            · intro h; exfalso; apply h; simp [hi', Ne.symm hii]
          rw [key i i' hi hi' hiT hiT' hii, key i' i hi' hi hiT' hiT hii.symm]
          exact hg3 _ _ _ hii.symm
        · exfalso
          have f : ∀ (i : Fin N) (X : Finset (Fin N)), (insert i A)ᶜ \ T = X → ∀ x, (x ≠ i ∧ x ∉ A ∧ x ∉ T ↔ x ∈ X) := by
            intro i X h x
            rw [← h]; simp; tauto
          have a1 := @hUV v1; have a2 := @hUV v2; have a3 := @hUV u
          have b1 := @hVT v1 hv1; have b2 := @hVT v2 hv2; have b3 := @hUT u hu
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          · have k1 := f _ _ h1; have k2 := f _ _ h2
            have := k1 i; have := k1 i'; have := k1 v1; have := k1 v2; have := k1 u
            have := k2 i; have := k2 i'; have := k2 v1; have := k2 v2; have := k2 u
            clear k1 k2 h1 h2 f gen
            grind
      · have : ∀ X : Finset (Fin N), ∑ l ∈ X, g l j = 0 := fun X =>
          Finset.sum_eq_zero fun l _ => hgT' _ _ hjT
        simp [this]
    · simp
    · simp
    · simp
  · have h1 : i1 ∉ U := fun h => hUT h hi1
    refine ⟨insert i1 U, i2, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem h1]; omega
    · rw [Finset.mem_insert, not_or]
      refine ⟨?_, fun h => hUT h hi2⟩
      rintro rfl; exact hi12 (hgd _)
    · have : insert i1 U \ T = U := by
        ext x; have := @hUT x; simp; grind
      simp only [this, true_or, if_true]
      rw [Finset.sum_insert h1, Finset.sum_eq_zero (fun j hj => hgT _ _ (hUT hj)), add_zero]
      exact hi12

theorem disj_ge (n : ℕ) (hn : 5 ≤ n) (i : Fin (n+1)) (α β : Fin (n+1) → ℝ) (hαi : α i = 0) (hβi : β i = 0)
    (hd : ∀ j, α j * β j = 0) : 0 ≤ FF (lam n) α β := by
  obtain ⟨h0, h1, h2⟩ := lam_facts n hn
  set A := Finset.univ.filter (fun j => α j ≠ 0) with hA
  set B := Finset.univ.filter (fun j => β j ≠ 0) with hB
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro j; simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and]
    intro ha hb; exact mul_ne_zero ha hb (hd j)
  have hc : A.card + B.card < n + 1 := by
    rw [← Finset.card_union_of_disjoint hAB]
    have : (A ∪ B).card < (Finset.univ : Finset (Fin (n+1))).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_univ_iff]
      intro h; have := Finset.mem_univ i; rw [← h] at this; simp [hA, hB, hαi, hβi] at this
    simpa using this
  obtain ⟨u1, _⟩ := disj_bound α A B hc (by intro j; simp [hA])
  obtain ⟨v1, _⟩ := disj_bound β B A (by omega) (by intro j; simp [hB])
  unfold FF
  rw [Finset.sum_eq_zero (fun j _ => hd j)]
  set P := ∑ j, α j
  set Q := ∑ j, β j
  set Sa := ∑ j, α j ^ 2 - P^2 / ((n+1 : ℕ):ℝ)
  set Sb := ∑ j, β j ^ 2 - Q^2 / ((n+1 : ℕ):ℝ)
  have hN : (0:ℝ) < ((n+1 : ℕ):ℝ) := by positivity
  have hac : (A.card:ℝ) < ((n+1 : ℕ):ℝ) := by exact_mod_cast (by omega : A.card < n+1)
  have hbc : (B.card:ℝ) < ((n+1 : ℕ):ℝ) := by exact_mod_cast (by omega : B.card < n+1)
  have ha1 : 0 ≤ (((n+1 : ℕ):ℝ) - A.card)/(A.card * ((n+1 : ℕ):ℝ)) := div_nonneg (by linarith) (by positivity)
  have hb1 : 0 ≤ (((n+1 : ℕ):ℝ) - B.card)/(B.card * ((n+1 : ℕ):ℝ)) := div_nonneg (by linarith) (by positivity)
  have hSa : 0 ≤ Sa := le_trans (by positivity) u1
  have hSb : 0 ≤ Sb := le_trans (by positivity) v1
  suffices P * Q / ((n+1 : ℕ):ℝ) ≤ lam n / 2 * (Sa + Sb) by linarith
  rcases Nat.eq_zero_or_pos A.card with ha | ha
  · have : P = 0 := by
      have h5 : A = ∅ := Finset.card_eq_zero.1 ha
      apply Finset.sum_eq_zero; intro j _
      by_contra h; have h6 : j ∈ A := by simp [hA, h]
      rw [h5] at h6; exact absurd h6 (Finset.notMem_empty _)
    rw [this]; simp; positivity
  rcases Nat.eq_zero_or_pos B.card with hb | hb
  · have : Q = 0 := by
      have h5 : B = ∅ := Finset.card_eq_zero.1 hb
      apply Finset.sum_eq_zero; intro j _
      by_contra h; have h6 : j ∈ B := by simp [hB, h]
      rw [h5] at h6; exact absurd h6 (Finset.notMem_empty _)
    rw [this]; simp; positivity
  have key : (A.card:ℝ) * B.card ≤ (lam n)^2 * (((n+1:ℕ):ℝ) - A.card) * (((n+1:ℕ):ℝ) - B.card) := by
    by_contra h
    push Not at h
    have := (size_real n A.card B.card hn (by omega) ha hb h.le).2.2
    linarith
  have ha' : (0:ℝ) < A.card := by exact_mod_cast ha
  have hb' : (0:ℝ) < B.card := by exact_mod_cast hb
  apply le_of_sq_le_sq _ (by positivity)
  have e1 := mul_le_mul u1 v1 (by positivity) hSa
  have e2 : (P * Q / ((n+1 : ℕ):ℝ))^2 ≤ (lam n)^2 * (Sa * Sb) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e1 (by positivity))
    have : (lam n)^2 * (P ^ 2 * ((((n+1 : ℕ):ℝ) - A.card)/(A.card * ((n+1 : ℕ):ℝ))) * (Q ^ 2 * ((((n+1 : ℕ):ℝ) - B.card)/(B.card * ((n+1 : ℕ):ℝ)))))
      = (P * Q / ((n+1 : ℕ):ℝ))^2 * ((lam n)^2 * (((n+1:ℕ):ℝ) - A.card) * (((n+1:ℕ):ℝ) - B.card) / (A.card * B.card)) := by
      field_simp
    rw [this]
    apply le_mul_of_one_le_right (by positivity)
    rw [le_div_iff₀ (by positivity)]; linarith
  nlinarith [mul_nonneg (sq_nonneg (lam n)) (sq_nonneg (Sa - Sb))]

theorem eq_real (n a b : ℕ) (hn : 5 ≤ n) (hab : a + b ≤ n) (ha : 0 < a) (hb : 0 < b) (N P Q : ℝ)
    (hNdef : N = ((n+1:ℕ):ℝ)) (hPQ : lam n ≤ P * Q / N)
    (hU1 : P^2 * ((N - a)/(a * N)) ≤ 1) (hV1 : Q^2 * ((N - b)/(b * N)) ≤ 1) :
    a + b = n ∧ (a = n/2 ∨ a = (n+1)/2) ∧ (lam n)^2 * (N - a) * (N - b) = a * b ∧
    P^2 * ((N - a)/(a * N)) = 1 ∧ Q^2 * ((N - b)/(b * N)) = 1 := by
  obtain ⟨h0, h1, h2⟩ := lam_facts n hn
  have hN : 0 < N := by rw [hNdef]; positivity
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hac : (a:ℝ) < N := by rw [hNdef]; exact_mod_cast (by omega : a < n+1)
  have hbc : (b:ℝ) < N := by rw [hNdef]; exact_mod_cast (by omega : b < n+1)
  have hUV : (P * Q / N)^2 * ((N - a) * (N - b)) = (P^2 * ((N - a)/(a * N))) * (Q^2 * ((N - b)/(b * N))) * (a * b) := by
    field_simp
  have hU0 : 0 ≤ P^2 * ((N - a)/(a * N)) := mul_nonneg (sq_nonneg _) (div_nonneg (by linarith) (by positivity))
  have hV0 : 0 ≤ Q^2 * ((N - b)/(b * N)) := mul_nonneg (sq_nonneg _) (div_nonneg (by linarith) (by positivity))
  generalize P^2 * ((N - a)/(a * N)) = U at *
  generalize Q^2 * ((N - b)/(b * N)) = V at *
  have hUV1 : U * V ≤ 1 := by nlinarith
  have hl : (lam n)^2 * ((N - a) * (N - b)) ≤ U * V * (a * b) := by
    rw [← hUV]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by linarith) (by linarith))
    exact pow_le_pow_left₀ h0.le hPQ 2
  have hz := size_real n a b hn hab ha hb (by
    rw [← hNdef]
    have : U * V * (a * b) ≤ 1 * (a * b) := mul_le_mul_of_nonneg_right hUV1 (by positivity)
    linarith)
  rw [← hNdef] at hz
  have hUV2 : 1 ≤ U * V := by
    have h5 : (0:ℝ) < a * b := by positivity
    by_contra h; push Not at h
    have := mul_lt_mul_of_pos_right h h5
    linarith [hz.2.2]
  exact ⟨hz.1, hz.2.1, hz.2.2, by nlinarith, by nlinarith⟩

set_option maxHeartbeats 1600000 in
theorem crit (n : ℕ) (hn : 5 ≤ n) (x y : Fin (n+1) → ℝ) (hx0 : ∑ j, x j = 0) (hy0 : ∑ j, y j = 0)
    (hx1 : ∑ j, x j^2 = 1) (hy1 : ∑ j, y j^2 = 1) (i : Fin (n+1)) (hxi : ∀ j, x i ≤ x j) (hyi : ∀ j, y i ≤ y j)
    (hxy : ∑ j, x j * y j ≤ - lam n) :
    ∃ A : Finset (Fin (n+1)), i ∉ A ∧ (A.card = n/2 ∨ A.card = (n+1)/2) ∧
      (lam n)^2 * (((n+1:ℕ):ℝ) - A.card) * (((n+1:ℕ):ℝ) - ((insert i A)ᶜ).card) = A.card * ((insert i A)ᶜ).card ∧
      (∃ μ > 0, ∀ j, x j = μ * (if j ∈ A then 1 - (A.card:ℝ)/((n+1:ℕ):ℝ) else - (A.card:ℝ)/((n+1:ℕ):ℝ))) ∧
      (∃ μ > 0, ∀ j, y j = μ * (if j ∈ (insert i A)ᶜ then 1 - (((insert i A)ᶜ).card:ℝ)/((n+1:ℕ):ℝ) else - (((insert i A)ᶜ).card:ℝ)/((n+1:ℕ):ℝ))) := by
  obtain ⟨h0, h1, h2⟩ := lam_facts n hn
  have hN : (0:ℝ) < ((n+1 : ℕ):ℝ) := by positivity
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((n+1 : ℕ):ℝ) := ⟨_, rfl⟩
  rw [← hNdef] at hN ⊢
  have hcardN : ((Finset.univ : Finset (Fin (n+1))).card : ℝ) = N := by rw [hNdef]; simp
  set α : Fin (n+1) → ℝ := fun j => x j - x i with hα
  set β : Fin (n+1) → ℝ := fun j => y j - y i with hβ
  have P1 : ∑ j, α j = - N * x i := by
    simp only [hα, Finset.sum_sub_distrib, hx0, Finset.sum_const, nsmul_eq_mul, hcardN]; ring
  have Q1 : ∑ j, β j = - N * y i := by
    simp only [hβ, Finset.sum_sub_distrib, hy0, Finset.sum_const, nsmul_eq_mul, hcardN]; ring
  have P2 : ∑ j, α j^2 = 1 + N * x i^2 := by
    simp only [hα, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hx1, ← Finset.sum_mul, ← Finset.mul_sum, hx0, Finset.sum_const, nsmul_eq_mul, hcardN]
    ring
  have Q2 : ∑ j, β j^2 = 1 + N * y i^2 := by
    simp only [hβ, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hy1, ← Finset.sum_mul, ← Finset.mul_sum, hy0, Finset.sum_const, nsmul_eq_mul, hcardN]
    ring
  have PQ : ∑ j, α j * β j = ∑ j, x j * y j + N * x i * y i := by
    have : ∀ j, α j * β j = x j * y j - x i * y j - x j * y i + x i * y i := by intro j; simp only [hα, hβ]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hx0, hy0, Finset.sum_const, nsmul_eq_mul, hcardN]
    ring
  have Sa : ∑ j, α j^2 - (∑ j, α j)^2 / N = 1 := by rw [P1, P2]; field_simp; ring
  have Sb : ∑ j, β j^2 - (∑ j, β j)^2 / N = 1 := by rw [Q1, Q2]; field_simp; ring
  have hF : FF (lam n) α β = ∑ j, x j * y j + lam n := by
    unfold FF
    rw [← hNdef, Sa, Sb, PQ, P1, Q1]; field_simp; ring
  have hαi : α i = 0 := by simp [hα]
  have hβi : β i = 0 := by simp [hβ]
  have hα0 : ∀ j, 0 ≤ α j := fun j => by simp [hα, hxi j]
  have hβ0 : ∀ j, 0 ≤ β j := fun j => by simp [hβ, hyi j]
  obtain ⟨g1, g2⟩ := FF_nonneg (by omega : 2 ≤ n+1) (lam n) h1 i
    (fun α β _ _ hi hi' hd => disj_ge n hn i α β hi hi' hd) _ α β hα0 hβ0 hαi hβi rfl
  have hd := g2 (by linarith)
  have hxα : ∀ j, x j = α j + x i := fun j => by simp [hα]
  have hyβ : ∀ j, y j = β j + y i := fun j => by simp [hβ]
  clear_value α β
  obtain ⟨A, hA⟩ : ∃ A, A = Finset.univ.filter (fun j => α j ≠ 0) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Finset.univ.filter (fun j => β j ≠ 0) := ⟨_, rfl⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro j; simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and]
    intro ha hb; exact mul_ne_zero ha hb (hd j)
  have hiA : i ∉ A := by simp [hA, hαi]
  have hiB : i ∉ B := by simp [hB, hβi]
  have hsub : B ⊆ (insert i A)ᶜ := by
    intro j hj; rw [Finset.mem_compl, Finset.mem_insert, not_or]
    exact ⟨by rintro rfl; exact hiB hj, fun h => Finset.disjoint_left.1 hAB h hj⟩
  have hcc : ((insert i A)ᶜ).card = n - A.card := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hiA]; simp
  have hAn : A.card ≤ n := by
    have := Finset.card_le_univ (insert i A); rw [Finset.card_insert_of_notMem hiA] at this; simpa using this
  have hBc := Finset.card_le_card hsub
  have hc : A.card + B.card < n + 1 := by omega
  obtain ⟨u1, u2⟩ := disj_bound α A B hc (by intro j; simp [hA])
  obtain ⟨v1, v2⟩ := disj_bound β B A (by omega) (by intro j; simp [hB])
  rw [← hNdef, Sa] at u1 u2
  rw [← hNdef, Sb] at v1 v2
  rw [Finset.sum_eq_zero (fun j _ => hd j)] at PQ
  have hP0 : 0 ≤ ∑ j, α j := Finset.sum_nonneg fun j _ => hα0 j
  have hQ0 : 0 ≤ ∑ j, β j := Finset.sum_nonneg fun j _ => hβ0 j
  have ha : ∑ j, α j ≠ 0 → 0 < A.card := by
    intro hP
    rw [Finset.card_pos]; by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hP; apply Finset.sum_eq_zero; intro j _; by_contra h'
    have : j ∈ A := by simp [hA, h']
    rw [h] at this; simp at this
  have hb : ∑ j, β j ≠ 0 → 0 < B.card := by
    intro hQ
    rw [Finset.card_pos]; by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hQ; apply Finset.sum_eq_zero; intro j _; by_contra h'
    have : j ∈ B := by simp [hB, h']
    rw [h] at this; simp at this
  generalize ∑ j, α j = P at *
  generalize ∑ j, β j = Q at *
  have hPQ : lam n ≤ P * Q / N := by
    have : P * Q / N = N * x i * y i := by rw [P1, Q1]; field_simp
    rw [this]; linarith
  have hPQ' : 0 < P * Q := by
    have : 0 < P * Q / N := by linarith
    by_contra h; push Not at h
    have := div_nonpos_of_nonpos_of_nonneg h hN.le
    linarith
  have hP : 0 < P := lt_of_le_of_ne hP0 (by rintro h; rw [← h] at hPQ'; simp at hPQ')
  have hQ : 0 < Q := lt_of_le_of_ne hQ0 (by rintro h; rw [← h] at hPQ'; simp at hPQ')
  replace ha := ha hP.ne'
  replace hb := hb hQ.ne'
  have ha' : (0:ℝ) < A.card := by exact_mod_cast ha
  have hb' : (0:ℝ) < B.card := by exact_mod_cast hb
  obtain ⟨z1, z2, z3, z4, z5⟩ := eq_real n A.card B.card hn (by omega) ha hb N P Q hNdef hPQ u1 v1
  have hBeq : B = (insert i A)ᶜ := Finset.eq_of_subset_of_card_le hsub (by omega)
  have zA : ∑ j ∈ A, (α j - P/A.card)^2 = 0 := by linarith
  have zB : ∑ j ∈ B, (β j - Q/B.card)^2 = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at zA zB
  have hxi' : x i = - P / N := by rw [P1]; field_simp
  have hyi' : y i = - Q / N := by rw [Q1]; field_simp
  have f1 : ∀ a P : ℝ, 0 < a → P / a + -P / N = P / a * (1 - a / N) := by
    intro a P ha; field_simp; ring
  have f2 : ∀ a P : ℝ, 0 < a → 0 + -P / N = P / a * (-a / N) := by
    intro a P ha; field_simp; ring
  refine ⟨A, hiA, z2, ?_, ⟨P/A.card, div_pos hP ha', ?_⟩, ?_⟩
  · rw [← hBeq]; exact z3
  · intro j
    rw [hxα j, hxi']
    split_ifs with hj
    · have := pow_eq_zero_iff (two_ne_zero) |>.1 (zA j hj)
      rw [show α j = P/A.card by linarith]; exact f1 _ _ ha'
    · have : α j = 0 := by simpa [hA] using hj
      rw [this]; exact f2 _ _ ha'
  · rw [← hBeq]
    refine ⟨Q/B.card, div_pos hQ hb', ?_⟩
    intro j
    rw [hyβ j, hyi']
    split_ifs with hj
    · have := pow_eq_zero_iff (two_ne_zero) |>.1 (zB j hj)
      rw [show β j = Q/B.card by linarith]; exact f1 _ _ hb'
    · have : β j = 0 := by simpa [hB] using hj
      rw [this]; exact f2 _ _ hb'

noncomputable def QQ {N : ℕ} (h : Finset (Fin N) → Fin N → ℝ) (A : Finset (Fin N)) (j : Fin N) : ℝ :=
  ∑ i ∈ Aᶜ, h (insert i A)ᶜ j

noncomputable def cc {N : ℕ} (h : Finset (Fin N) → Fin N → ℝ) (A B : Finset (Fin N)) (i : Fin N) : ℝ :=
  (B.card:ℝ) / (2 * (B.card + 1)) * ∑ j ∈ Aᶜ, h A j ^ 2 + (A.card:ℝ) / (2 * (A.card + 1)) * ∑ j ∈ Bᶜ, h B j ^ 2
   - h A i ^ 2 - 1 / (2 * B.card * (B.card + 1)) * ∑ j ∈ A, QQ h A j ^ 2
   - 1 / (2 * A.card * (A.card + 1)) * ∑ j ∈ B, QQ h B j ^ 2

abbrev mp {N : ℕ} (σ : Equiv.Perm (Fin N)) (A : Finset (Fin N)) : Finset (Fin N) := A.map σ.toEmbedding

theorem mp_compl {N : ℕ} (σ : Equiv.Perm (Fin N)) (A : Finset (Fin N)) : mp σ Aᶜ = (mp σ A)ᶜ := by
  ext x; simp [mp, Finset.mem_map_equiv]

theorem mp_insert {N : ℕ} (σ : Equiv.Perm (Fin N)) (i) (A : Finset (Fin N)) : mp σ (insert i A) = insert (σ i) (mp σ A) := by
  simp [mp]

theorem mp_mul {N : ℕ} (σ π : Equiv.Perm (Fin N)) (A : Finset (Fin N)) : mp (σ * π) A = mp σ (mp π A) := by
  ext x; simp only [mp, Finset.mem_map_equiv]; rfl

theorem reidx {N : ℕ} (F : Finset (Fin N) → Fin N → ℝ) (S : Finset (Fin N)) (j : Fin N) (π : Equiv.Perm (Fin N)) :
    ∑ σ : Equiv.Perm (Fin N), F (mp σ (mp π S)) (σ (π j)) = ∑ σ : Equiv.Perm (Fin N), F (mp σ S) (σ j) := by
  rw [← Equiv.sum_comp (Equiv.mulRight π) (fun σ => F (mp σ S) (σ j))]
  apply Finset.sum_congr rfl; intro σ _
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply]
  rw [mp_mul]

theorem mp_swap {N : ℕ} (S : Finset (Fin N)) (i j : Fin N) (hi : i ∉ S) (hj : j ∉ S) : mp (Equiv.swap i j) S = S := by
  ext x
  simp only [mp, Finset.mem_map_equiv, Equiv.symm_swap]
  by_cases h1 : x = i
  · subst h1; simp [hi, hj]
  by_cases h2 : x = j
  · subst h2; simp [hi, hj]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem sum_h {N : ℕ} (h : Finset (Fin N) → Fin N → ℝ) (A : Finset (Fin N)) (i : Fin N) (hi : i ∉ A) :
    ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ (mp σ A)ᶜ, h (mp σ A) j ^ 2 = (Aᶜ.card:ℝ) * ∑ σ : Equiv.Perm (Fin N), h (mp σ A) (σ i) ^ 2 := by
  have : ∀ σ : Equiv.Perm (Fin N), ∑ j ∈ (mp σ A)ᶜ, h (mp σ A) j ^ 2 = ∑ j ∈ Aᶜ, h (mp σ A) (σ j) ^ 2 := by
    intro σ; rw [← mp_compl]; simp only [mp]; rw [Finset.sum_map]; rfl
  simp only [this]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl; intro j hj
  have := reidx (fun S j => h S j ^ 2) A i (Equiv.swap i j)
  rw [mp_swap A i j hi (by simpa using hj)] at this
  simpa using this

theorem sum_Q {N : ℕ} (h : Finset (Fin N) → Fin N → ℝ)
    (hq : ∀ A, ∀ j ∈ A, (∑ i ∈ Aᶜ, h (insert i A)ᶜ j)^2 ≤ ∑ i ∈ Aᶜ, (h (insert i A)ᶜ j)^2)
    (A : Finset (Fin N)) (i : Fin N) (hi : i ∉ A) :
    ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ mp σ A, QQ h (mp σ A) j ^ 2 ≤
      (A.card : ℝ) * ((Aᶜ.card:ℝ) * ∑ σ : Equiv.Perm (Fin N), h (mp σ (insert i A)ᶜ) (σ i) ^ 2) := by
  have : ∀ σ : Equiv.Perm (Fin N), ∑ j ∈ mp σ A, QQ h (mp σ A) j ^ 2 ≤
      ∑ j ∈ A, ∑ l ∈ Aᶜ, h (mp σ (insert l A)ᶜ) (σ j) ^ 2 := by
    intro σ
    refine (Finset.sum_le_sum fun j hj => hq (mp σ A) j hj).trans (le_of_eq ?_)
    rw [← mp_compl]; simp only [mp]; rw [Finset.sum_map]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl; intro l _
    have := mp_compl σ (insert l A)
    rw [mp_insert] at this
    simp only [mp] at this
    rw [this]; rfl
  refine (Finset.sum_le_sum fun σ _ => this σ).trans (le_of_eq ?_)
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl; intro j hj
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl; intro l hl
  rw [Finset.mem_compl] at hl
  have hij : i ≠ j := by rintro rfl; exact hi hj
  have hlj : l ≠ j := by rintro rfl; exact hl hj
  have := reidx (fun S j => h S j ^ 2) (insert i A)ᶜ i (Equiv.swap l j * Equiv.swap i l)
  have e : mp (Equiv.swap l j * Equiv.swap i l) (insert i A)ᶜ = (insert l A)ᶜ := by
    have e1 : mp (Equiv.swap i l) A = A := mp_swap A i l hi hl
    have e2 : mp (Equiv.swap l j) (insert l A)ᶜ = (insert l A)ᶜ := mp_swap _ _ _ (by simp) (by simp [hj])
    rw [mp_mul, mp_compl, mp_insert, e1, Equiv.swap_apply_left, e2]
  rw [e] at this
  simpa using this

theorem avg_pos {N : ℕ} (h : Finset (Fin N) → Fin N → ℝ)
    (ha : ∀ A i, i ∉ A → h A i + h (insert i A)ᶜ i = 0)
    (hq : ∀ A, ∀ j ∈ A, (∑ i ∈ Aᶜ, h (insert i A)ᶜ j)^2 ≤ ∑ i ∈ Aᶜ, (h (insert i A)ᶜ j)^2)
    (A B : Finset (Fin N)) (i : Fin N) (hi : i ∉ A) (hB : B = (insert i A)ᶜ)
    (h2 : 2 ≤ A.card) (h3 : 3 ≤ B.card) (h4 : B.card = A.card ∨ B.card = A.card + 1)
    (hpos : ∃ σ : Equiv.Perm (Fin N), h (mp σ A) (σ i) ≠ 0) :
    0 < ∑ σ : Equiv.Perm (Fin N), cc h (mp σ A) (mp σ B) (σ i) := by
  have hiB : i ∉ B := by simp [hB]
  have hAB : A = (insert i B)ᶜ := by rw [hB]; ext x; simp; grind
  have cA : (Aᶜ.card:ℝ) = B.card + 1 := by
    have : Aᶜ = insert i B := by rw [hAB]; simp
    rw [this, Finset.card_insert_of_notMem hiB]; simp
  have cB : (Bᶜ.card:ℝ) = A.card + 1 := by
    have : Bᶜ = insert i A := by rw [hB]; simp
    rw [this, Finset.card_insert_of_notMem hi]; simp
  have s1 := sum_h h A i hi
  have s2 := sum_h h B i hiB
  have s3 := sum_Q h hq A i hi
  have s4 := sum_Q h hq B i hiB
  rw [← hB] at s3
  rw [← hAB] at s4
  have eX : ∑ σ : Equiv.Perm (Fin N), h (mp σ B) (σ i) ^ 2 = ∑ σ : Equiv.Perm (Fin N), h (mp σ A) (σ i) ^ 2 := by
    apply Finset.sum_congr rfl; intro σ _
    have := ha (mp σ A) (σ i) (by simpa [mp] using hi)
    rw [← mp_insert, ← mp_compl, ← hB] at this
    have e : h (mp σ B) (σ i) = - h (mp σ A) (σ i) := by linarith
    rw [e]; ring
  have X0 : 0 < ∑ σ : Equiv.Perm (Fin N), h (mp σ A) (σ i) ^ 2 := by
    obtain ⟨σ, hσ⟩ := hpos
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨σ, Finset.mem_univ _, by positivity⟩
  rw [cA] at s1 s3
  rw [cB, eX] at s2
  rw [cB] at s4
  rw [eX] at s3
  set X := ∑ σ : Equiv.Perm (Fin N), h (mp σ A) (σ i) ^ 2
  unfold cc
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.card_map, ← Finset.mul_sum]
  rw [s1, s2]
  have ha2 : (2:ℝ) ≤ A.card := by exact_mod_cast h2
  have hb3 : (3:ℝ) ≤ B.card := by exact_mod_cast h3
  have h4' : (B.card:ℝ) = A.card ∨ (B.card:ℝ) = A.card + 1 := by
    rcases h4 with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  generalize (A.card:ℝ) = a at *
  generalize (B.card:ℝ) = b at *
  have t3 : 1 / (2 * b * (b+1)) * ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ mp σ A, QQ h (mp σ A) j ^ 2 ≤ a / (2 * b) * X := by
    refine (mul_le_mul_of_nonneg_left s3 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have t4 : 1 / (2 * a * (a+1)) * ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ mp σ B, QQ h (mp σ B) j ^ 2 ≤ b / (2 * a) * X := by
    refine (mul_le_mul_of_nonneg_left s4 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have t1 : b / (2 * (b+1)) * ((b+1) * X) = b/2 * X := by field_simp
  have t2 : a / (2 * (a+1)) * ((a+1) * X) = a/2 * X := by field_simp
  rw [t1, t2]
  have key : 0 < b/2 + a/2 - 1 - a/(2*b) - b/(2*a) := by
    have : b/2 + a/2 - 1 - a/(2*b) - b/(2*a) = (b^2*a + a^2*b - 2*a*b - a^2 - b^2)/(2*a*b) := by
      field_simp
    rw [this]
    apply div_pos _ (by positivity)
    rcases h4' with h | h
    · rw [h] at hb3 ⊢
      nlinarith [mul_pos (by linarith : (0:ℝ) < a) (by linarith : (0:ℝ) < a)]
    · rw [h]
      nlinarith [mul_pos (by linarith : (0:ℝ) < a) (by linarith : (0:ℝ) < a), mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a) (by linarith : (0:ℝ) ≤ a)) (by linarith : (0:ℝ) ≤ a - 2)]
  have := mul_pos key X0
  nlinarith

def WW {N : ℕ} (A0 B0 : Finset (Fin N)) (i0 : Fin N) (g : Equiv.Perm (Fin N) → ℝ) : Prop :=
  ∃ k : Finset (Fin N) → Fin N → ℝ, (∀ A, ∑ i ∈ Aᶜ, k A i = 0) ∧
    ∀ σ, g σ = k (mp σ A0) (σ i0) + k (mp σ B0) (σ i0)

noncomputable def DD {N : ℕ} (A0 B0 : Finset (Fin N)) (i0 : Fin N) (τ σ : Equiv.Perm (Fin N)) : ℝ :=
  if σ i0 = τ i0 then (if mp σ A0 = mp τ A0 then 1 else 0) + (if mp σ A0 = mp τ B0 then 1 else 0) else 0

theorem WW_step {N : ℕ} (A0 B0 : Finset (Fin N)) (i0 : Fin N) (hi : i0 ∉ A0) (hB : B0 = (insert i0 A0)ᶜ)
    (τ : Equiv.Perm (Fin N)) (j : Fin N) :
    WW A0 B0 i0 (fun σ => DD A0 B0 i0 τ σ - DD A0 B0 i0 (τ * Equiv.swap i0 j) σ) := by
  have hiB : i0 ∉ B0 := by simp [hB]
  have hA : A0 = (insert i0 B0)ᶜ := by rw [hB]; ext x; simp; grind
  have ksum : ∀ X : Finset (Fin N), τ i0 ∉ X → τ j ∉ X → ∀ A : Finset (Fin N),
     ∑ l ∈ Aᶜ, (if A = X then (if l = τ i0 then (1:ℝ) else 0) - (if l = τ j then 1 else 0) else 0) = 0 := by
    intro X h1 h2 A
    by_cases h : A = X
    · subst h; simp [Finset.sum_sub_distrib, h1, h2]
    · simp [h]
  have e0 : (τ * Equiv.swap i0 j) i0 = τ j := by simp
  by_cases hjA : j ∈ A0
  · have hjB : j ∉ B0 := by simp [hB, hjA]
    have eB : mp (τ * Equiv.swap i0 j) B0 = mp τ B0 := by rw [mp_mul, mp_swap _ _ _ hiB hjB]
    refine ⟨fun A l => if A = mp τ B0 then (if l = τ i0 then (1:ℝ) else 0) - (if l = τ j then 1 else 0) else 0,
      ksum _ (by simpa [mp] using hiB) (by simpa [mp] using hjB), ?_⟩
    intro σ
    have q : ∀ τ, DD A0 B0 i0 τ σ =
      if σ i0 = τ i0 then (if mp σ B0 = mp τ B0 then 1 else 0) + (if mp σ A0 = mp τ B0 then 1 else 0) else 0 := by
      intro τ
      unfold DD
      by_cases h : σ i0 = τ i0
      · have : mp σ A0 = mp τ A0 ↔ mp σ B0 = mp τ B0 := by
          constructor
          · intro h'; rw [hB, mp_compl, mp_compl, mp_insert, mp_insert, h, h']
          · intro h'; rw [hA, mp_compl, mp_compl, mp_insert, mp_insert, h, h']
        rw [if_pos h, if_pos h]
        simp only [this]
      · rw [if_neg h, if_neg h]
    dsimp only
    rw [q, q, eB, e0]
    split_ifs <;> norm_num
  · by_cases hij : j = i0
    · subst hij
      refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro σ
      have : τ * Equiv.swap j j = τ := by rw [Equiv.swap_self]; exact mul_one τ
      rw [this]; simp
    · have eA : mp (τ * Equiv.swap i0 j) A0 = mp τ A0 := by rw [mp_mul, mp_swap _ _ _ hi hjA]
      refine ⟨fun A l => if A = mp τ A0 then (if l = τ i0 then (1:ℝ) else 0) - (if l = τ j then 1 else 0) else 0,
        ksum _ (by simpa [mp] using hi) (by simpa [mp] using hjA), ?_⟩
      intro σ
      have q : ∀ τ, DD A0 B0 i0 τ σ =
        if σ i0 = τ i0 then (if mp σ A0 = mp τ A0 then 1 else 0) + (if mp σ B0 = mp τ A0 then 1 else 0) else 0 := by
        intro τ
        unfold DD
        by_cases h : σ i0 = τ i0
        · have eB : ∀ σ : Equiv.Perm (Fin N), mp σ B0 = (insert (σ i0) (mp σ A0))ᶜ := by
            intro σ; rw [← mp_insert, ← mp_compl, ← hB]
          have eA : ∀ σ : Equiv.Perm (Fin N), mp σ A0 = (insert (σ i0) (mp σ B0))ᶜ := by
            intro σ; rw [← mp_insert, ← mp_compl, ← hA]
          have : mp σ A0 = mp τ B0 ↔ mp σ B0 = mp τ A0 :=
            ⟨fun h' => by rw [eB σ, eA τ, h, h'], fun h' => by rw [eA σ, eB τ, h, h']⟩
          rw [if_pos h, if_pos h]
          simp only [this]
        · rw [if_neg h, if_neg h]
      dsimp only
      rw [q, q, eA, e0]
      split_ifs <;> norm_num

theorem WW_comb {N : ℕ} {ι : Type*} (s : Finset ι) (A0 B0 : Finset (Fin N)) (i0 : Fin N) (a : ι → ℝ) (g : ι → Equiv.Perm (Fin N) → ℝ)
    (hg : ∀ t, WW A0 B0 i0 (g t)) : WW A0 B0 i0 (fun σ => ∑ t ∈ s, a t * g t σ) := by
  choose k hk1 hk2 using hg
  refine ⟨fun A i => ∑ t ∈ s, a t * k t A i, ?_, ?_⟩
  · intro A; rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro t _; rw [← Finset.mul_sum, hk1, mul_zero]
  · intro σ; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro t _; rw [hk2]; ring

theorem WW_add {N : ℕ} (A0 B0 : Finset (Fin N)) (i0 : Fin N) (g g' : Equiv.Perm (Fin N) → ℝ)
    (hg : WW A0 B0 i0 g) (hg' : WW A0 B0 i0 g') : WW A0 B0 i0 (fun σ => g σ + g' σ) := by
  obtain ⟨k, h1, h2⟩ := hg
  obtain ⟨k', h1', h2'⟩ := hg'
  refine ⟨fun A i => k A i + k' A i, ?_, ?_⟩
  · intro A; rw [Finset.sum_add_distrib, h1, h1', add_zero]
  · intro σ; dsimp only; rw [h2, h2']; ring

theorem WW_all {N : ℕ} (A0 B0 : Finset (Fin N)) (i0 : Fin N) (hi : i0 ∉ A0) (hB : B0 = (insert i0 A0)ᶜ)
    (ρ : Equiv.Perm (Fin N)) : ∀ τ : Equiv.Perm (Fin N),
    WW A0 B0 i0 (fun σ => DD A0 B0 i0 τ σ - DD A0 B0 i0 (τ * ρ) σ) := by
  have trans : ∀ a b : Equiv.Perm (Fin N), (∀ τ, WW A0 B0 i0 (fun σ => DD A0 B0 i0 τ σ - DD A0 B0 i0 (τ * a) σ)) →
      (∀ τ, WW A0 B0 i0 (fun σ => DD A0 B0 i0 τ σ - DD A0 B0 i0 (τ * b) σ)) →
      (∀ τ, WW A0 B0 i0 (fun σ => DD A0 B0 i0 τ σ - DD A0 B0 i0 (τ * (a * b)) σ)) := by
    intro a b h1 h2 τ
    have := WW_add _ _ _ _ _ (h1 τ) (h2 (τ * a))
    simpa [mul_assoc] using this
  have st := WW_step A0 B0 i0 hi hB
  refine Equiv.Perm.swap_induction_on ρ ?_ ?_
  · intro τ; refine ⟨fun _ _ => 0, by simp, ?_⟩; intro σ; simp
  · intro f x y hxy hf
    apply trans _ _ _ hf
    by_cases hx : x = i0
    · subst hx; exact fun τ => st τ y
    by_cases hy : y = i0
    · subst hy; rw [Equiv.swap_comm]; exact fun τ => st τ x
    have : Equiv.swap x y = Equiv.swap i0 x * (Equiv.swap i0 y * Equiv.swap i0 x) := by
      ext z; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
    rw [this]
    exact trans _ _ (fun τ => st τ x) (trans _ _ (fun τ => st τ y) (fun τ => st τ x))

theorem exists_k {N : ℕ} (A0 B0 : Finset (Fin N)) (i0 : Fin N) (hi : i0 ∉ A0) (hB : B0 = (insert i0 A0)ᶜ)
    (c : Equiv.Perm (Fin N) → ℝ)
    (hinv : ∀ σ τ : Equiv.Perm (Fin N), σ i0 = τ i0 → (mp σ A0 = mp τ A0 ∨ mp σ A0 = mp τ B0) → c τ = c σ)
    (hpos : 0 < ∑ σ, c σ) :
    ∃ k : Finset (Fin N) → Fin N → ℝ, (∀ A, ∑ i ∈ Aᶜ, k A i = 0) ∧ ∃ ε > 0,
      ∀ σ : Equiv.Perm (Fin N), k (mp σ A0) (σ i0) + k (mp σ B0) (σ i0) + ε = c σ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; exact_mod_cast Fintype.card_pos
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ σ, c σ := ⟨_, rfl⟩
  rw [← hC] at hpos
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∑ ρ : Equiv.Perm (Fin N), DD A0 B0 i0 ρ 1 := ⟨_, rfl⟩
  have mσ : ∀ σ : Equiv.Perm (Fin N), ∑ τ, DD A0 B0 i0 τ σ = m := by
    intro σ
    rw [hm, ← Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => DD A0 B0 i0 τ σ)]
    apply Finset.sum_congr rfl; intro ρ _
    have inj : Function.Injective (mp σ) := Finset.map_injective _
    have one : ∀ S : Finset (Fin N), mp 1 S = S := by intro S; ext x; simp only [mp, Finset.mem_map_equiv]; rfl
    simp only [DD, Equiv.coe_mulLeft, mp_mul, Equiv.Perm.mul_apply, inj.eq_iff, one, σ.injective.eq_iff, Equiv.Perm.one_apply]
  have D0 : ∀ τ σ, 0 ≤ DD A0 B0 i0 τ σ := by
    intro τ σ; unfold DD; split_ifs <;> norm_num
  have m0 : 0 < m := by
    rw [hm]
    apply Finset.sum_pos' (fun ρ _ => D0 _ _) ⟨1, Finset.mem_univ _, ?_⟩
    unfold DD; simp only [if_true]; split_ifs <;> norm_num
  have key := WW_comb Finset.univ A0 B0 i0 (fun τ => (C/M - c τ)/m) (fun τ σ => DD A0 B0 i0 1 σ - DD A0 B0 i0 τ σ)
    (fun τ => by simpa using WW_all A0 B0 i0 hi hB τ 1)
  obtain ⟨k, hk1, hk2⟩ := key
  refine ⟨k, hk1, C/M, by positivity, ?_⟩
  intro σ
  rw [← hk2]
  have e1 : ∀ τ, (C/M - c τ)/m * (DD A0 B0 i0 1 σ - DD A0 B0 i0 τ σ) = (C/M - c τ) * (DD A0 B0 i0 1 σ/m) - (C/M - c σ) / m * DD A0 B0 i0 τ σ := by
    intro τ
    have : c τ * DD A0 B0 i0 τ σ = c σ * DD A0 B0 i0 τ σ := by
      by_cases h : DD A0 B0 i0 τ σ = 0
      · rw [h]; simp
      · congr 1
        unfold DD at h
        split_ifs at h with h1 h2 h3 h3
        · exact hinv σ τ h1 (Or.inl h2)
        · exact hinv σ τ h1 (Or.inl h2)
        · exact hinv σ τ h1 (Or.inr h3)
        · simp at h
        · simp at h
    linear_combination (1/m) * this
  simp only [e1]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mσ, Finset.sum_sub_distrib, ← hC]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hM]
  field_simp
  ring

theorem sm {Ω : Type*} {F : Filter Ω} {R f g : Ω → ℝ} (hf : Filter.Tendsto f F (nhds 0)) (hg : Asymptotics.IsBigO F g R) :
    Asymptotics.IsLittleO F (fun ω => f ω * g ω) R := by
  have := ((Asymptotics.isLittleO_one_iff ℝ).2 hf).mul_isBigO hg
  simpa using this

theorem bigO_of_le {Ω : Type*} {F : Filter Ω} {R f : Ω → ℝ} (h : ∀ᶠ ω in F, |f ω| ≤ R ω) : Asymptotics.IsBigO F f R := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [h] with ω h0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
  exact h0.trans (le_abs_self _)

theorem sqrt_lower (N a b L α β : ℝ) (ha : 0 < a) (hb : 0 < b) (hN : N = a + b + 1) (hL : 0 < L)
    (hLL : L^2 * (N - a) * (N - b) = a * b) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    a * b / N + b / (2*(b+1)) * α + a / (2*(a+1)) * β - a*b/N * ((α/(a * (b+1)/N) + β/(b * (a+1)/N) + α/(a * (b+1)/N) * (β/(b * (a+1)/N))) * (α/(a * (b+1)/N) + β/(b * (a+1)/N) + α/(a * (b+1)/N) * (β/(b * (a+1)/N))))
      ≤ L * Real.sqrt ((a * (b+1)/N + α) * (b * (a+1)/N + β)) := by
  have hN0 : 0 < N := by linarith
  obtain ⟨VA, hVA⟩ : ∃ VA, VA = a * (b+1)/N := ⟨_, rfl⟩
  obtain ⟨VB, hVB⟩ : ∃ VB, VB = b * (a+1)/N := ⟨_, rfl⟩
  have hA : 0 < VA := by rw [hVA]; positivity
  have hB : 0 < VB := by rw [hVB]; positivity
  have e7 : a*b/N * (α/VA/2) = b / (2*(b+1)) * α := by rw [hVA]; field_simp
  have e8 : a*b/N * (β/VB/2) = a / (2*(a+1)) * β := by rw [hVB]; field_simp
  have e2 : L * Real.sqrt (VA * VB) = a * b / N := by
    have : L = Real.sqrt (L^2) := (Real.sqrt_sq hL.le).symm
    rw [this, ← Real.sqrt_mul (sq_nonneg L)]
    have : L^2 * (VA * VB) = (a*b/N)^2 := by
      have e3 : N - a = b + 1 := by linarith
      have e4 : N - b = a + 1 := by linarith
      rw [e3, e4] at hLL
      have : L^2 * (VA * VB) = (L^2 * (b+1) * (a+1)) * (a * b) / N^2 := by rw [hVA, hVB]; field_simp
      rw [this, hLL]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  rw [← hVA, ← hVB]
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = α/VA + β/VB + α/VA * (β/VB) := ⟨_, rfl⟩
  have hξ0 : 0 ≤ ξ := by rw [hξ]; positivity
  have e1 : (VA + α) * (VB + β) = (VA * VB) * (1 + ξ) := by rw [hξ]; field_simp; ring
  rw [← hξ, e1, Real.sqrt_mul (by positivity), ← mul_assoc L, e2]
  have e5 : 1 + ξ/2 - ξ*ξ ≤ Real.sqrt (1 + ξ) := by
    by_cases h : 1 + ξ/2 - ξ*ξ ≤ 0
    · exact h.trans (Real.sqrt_nonneg _)
    · push Not at h
      apply Real.le_sqrt_of_sq_le
      have : ξ ≤ 2 := by nlinarith
      nlinarith [mul_nonneg hξ0 hξ0, mul_nonneg (mul_nonneg hξ0 hξ0) hξ0, mul_nonneg (mul_nonneg hξ0 hξ0) (by linarith : 0 ≤ 2 - ξ)]
  have e6 := mul_le_mul_of_nonneg_left e5 (by positivity : 0 ≤ a * b / N)
  have e9 : 0 ≤ a*b/N * ((α/VA * (β/VB))/2) := by positivity
  have e10 : a*b/N * (1 + ξ/2 - ξ*ξ) = a*b/N + a*b/N * (α/VA/2) + a*b/N * (β/VB/2) + a*b/N * ((α/VA * (β/VB))/2) - a*b/N*(ξ*ξ) := by
    rw [hξ]; ring
  rw [e7, e8] at e10
  linarith

theorem quad_lower {N : ℕ} (A B : Finset (Fin N)) (a b ε K1 HA HB K2 : ℝ) (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
   (qa qb : Fin N → ℝ)
   (hc : b / (2 * (b + 1)) * HA + a / (2 * (a + 1)) * HB - K1 - 1 / (2 * b * (b + 1)) * ∑ j ∈ A, qa j ^ 2
     - 1 / (2 * a * (a + 1)) * ∑ j ∈ B, qb j ^ 2 = K2 + ε) :
   ∃ κ > 0, ∀ (t E E' : ℝ) (p q : Fin N → ℝ), 0 ≤ E → 0 ≤ E' →
     κ * (t^2 + ∑ j ∈ A, p j^2 + ∑ j ∈ B, q j^2 + E + E') + ε/2 * t^2 ≤
      -t^2 * K2 - t^2 * K1 + (t * ∑ j ∈ A, p j * qa j + E)/(b+1) + (t * ∑ j ∈ B, q j * qb j + E')/(a+1)
       + b/(2*(b+1)) * (∑ j ∈ A, p j^2 + t^2 * HA) + a/(2*(a+1)) * (∑ j ∈ B, q j^2 + t^2 * HB) := by
  set SA := ∑ j ∈ A, qa j ^ 2 with hSA
  set SB := ∑ j ∈ B, qb j ^ 2 with hSB
  have hSA0 : 0 ≤ SA := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSB0 : 0 ≤ SB := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key : ∀ (C : Finset (Fin N)) (b : ℝ) (hb : 0 < b) (qa : Fin N → ℝ) (κ : ℝ) (hκ : 0 < κ) (h1 : κ ≤ b/(4*(b+1)))
     (t : ℝ) (p : Fin N → ℝ),
      κ * ∑ j ∈ C, p j^2 - 2 * κ * t^2 / b^2 * ∑ j ∈ C, qa j^2 ≤ b/(2*(b+1)) * ∑ j ∈ C, p j^2 + (t * ∑ j ∈ C, p j * qa j)/(b+1) + t^2 * (1/(2*b*(b+1)) * ∑ j ∈ C, qa j^2) := by
    intro C b hb qa κ hκ h1 t p
    have : ∀ j ∈ C, κ * p j^2 - 2 * κ * t^2 / b^2 * qa j^2 ≤ b/(2*(b+1)) * p j^2 + t * (p j * qa j)/(b+1) + t^2 * (1/(2*b*(b+1)) * qa j^2) := by
      intro j _
      have e : b/(2*(b+1)) * p j^2 + t * (p j * qa j)/(b+1) + t^2 * (1/(2*b*(b+1)) * qa j^2) = b/(2*(b+1)) * (p j + t * qa j / b)^2 := by
        field_simp; ring
      rw [e]
      have e2 : κ * p j^2 - 2 * κ * t^2 / b^2 * qa j^2 ≤ 2 * κ * (p j + t * qa j / b)^2 := by
        have : 2 * κ * (p j + t * qa j / b)^2 - (κ * p j^2 - 2 * κ * t^2 / b^2 * qa j^2) = κ * (p j + 2 * (t * qa j / b))^2 := by
          field_simp; ring
        have h3 : 0 ≤ κ * (p j + 2 * (t * qa j / b))^2 := by positivity
        linarith
      refine e2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have : b/(2*(b+1)) = 2 * (b/(4*(b+1))) := by field_simp; norm_num
      linarith
    have := Finset.sum_le_sum this
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at this
    exact this
  set G := 1 + 2 * SA / b^2 + 2 * SB / a^2 with hG
  have hG1 : 0 < G := by positivity
  obtain ⟨κ, hκ0, k1, k2, k3, k4, k5⟩ : ∃ κ > 0, κ ≤ b/(4*(b+1)) ∧ κ ≤ a/(4*(a+1)) ∧ κ ≤ 1/(b+1) ∧ κ ≤ 1/(a+1) ∧ κ * G ≤ ε/2 := by
    refine ⟨min (b/(4*(b+1))) (min (a/(4*(a+1))) (min (1/(b+1)) (min (1/(a+1)) (ε/2/G)))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lt_min_iff, gt_iff_lt]; refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
    · simp
    · simp
    · simp
    · simp
    · rw [← le_div_iff₀ hG1]; simp
  refine ⟨κ, hκ0, ?_⟩
  intro t E E' p q hE hE'
  have u1 := key A b hb qa κ hκ0 k1 t p
  have u2 := key B a ha qb κ hκ0 k2 t q
  rw [← hSA] at u1
  rw [← hSB] at u2
  have u3 : κ * E ≤ E/(b+1) := by have := mul_le_mul_of_nonneg_right k3 hE; rwa [one_div_mul_eq_div] at this
  have u4 : κ * E' ≤ E'/(a+1) := by have := mul_le_mul_of_nonneg_right k4 hE'; rwa [one_div_mul_eq_div] at this
  have u5 := mul_le_mul_of_nonneg_right k5 (sq_nonneg t)
  have u6 : κ * G * t^2 = κ * t^2 + 2 * κ * t^2 / b^2 * SA + 2 * κ * t^2 / a^2 * SB := by rw [hG]; field_simp
  have u7 : t^2 * K2 + t^2 * ε = t^2 * (b / (2 * (b + 1)) * HA + a / (2 * (a + 1)) * HB - K1 - 1 / (2 * b * (b + 1)) * SA - 1 / (2 * a * (a + 1)) * SB) := by
    rw [hc]; ring
  rw [add_div, add_div]
  nlinarith

noncomputable def ell {N : ℕ} (h k : Finset (Fin N) → Fin N → ℝ) (A : Finset (Fin N)) (t : ℝ) (p : Fin N → ℝ) (j : Fin N) : ℝ :=
  h A j + ∑ l ∈ A, p l * h (insert j A)ᶜ l + t * k A j

noncomputable def eps {N : ℕ} (h k : Finset (Fin N) → Fin N → ℝ) (A : Finset (Fin N)) (i : Fin N) (t : ℝ) (p w : Fin N → ℝ) (j : Fin N) : ℝ :=
  (w j - t * ell h k A t p j) - (w i - t * ell h k A t p i)

theorem side_id {N : ℕ} (h k : Finset (Fin N) → Fin N → ℝ) (A : Finset (Fin N)) (i : Fin N) (b : ℝ) (hb : 0 < b)
    (hc : (Aᶜ.card : ℝ) = b + 1) (h1 : ∑ j ∈ Aᶜ, h A j = 0) (k1 : ∑ j ∈ Aᶜ, k A j = 0) (t : ℝ) (p w : Fin N → ℝ)
    (hw : ∑ j ∈ Aᶜ, w j = 0) :
    w i - t * ell h k A t p i = - (t * ∑ l ∈ A, p l * QQ h A l + ∑ j ∈ Aᶜ, eps h k A i t p w j)/(b+1) := by
  have e1 : ∑ j ∈ Aᶜ, ell h k A t p j = ∑ l ∈ A, p l * QQ h A l := by
    simp only [ell, Finset.sum_add_distrib, h1, ← Finset.mul_sum, k1, QQ]
    rw [Finset.sum_comm]; simp [Finset.mul_sum]
  have e2 : ∑ j ∈ Aᶜ, eps h k A i t p w j = - t * ∑ l ∈ A, p l * QQ h A l - (b+1) * (w i - t * ell h k A t p i) := by
    simp only [eps, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, hw, Finset.sum_const, nsmul_eq_mul, hc]; ring
  rw [e2]; field_simp; ring

theorem side_O {N : ℕ} {Ω : Type*} (F : Filter Ω) (h k : Finset (Fin N) → Fin N → ℝ) (A : Finset (Fin N)) (i : Fin N) (b : ℝ) (hb : 0 < b)
    (hc : (Aᶜ.card : ℝ) = b + 1) (h1 : ∑ j ∈ Aᶜ, h A j = 0) (k1 : ∑ j ∈ Aᶜ, k A j = 0) (t R : Ω → ℝ) (p w : Ω → Fin N → ℝ)
    (hw : ∀ ω, ∑ j ∈ Aᶜ, w ω j = 0)
    (ht : Asymptotics.IsBigO F (fun ω => t ω * t ω) R)
    (htp : ∀ l ∈ A, Asymptotics.IsBigO F (fun ω => t ω * p ω l) R)
    (hE : ∀ j ∈ Aᶜ, Asymptotics.IsBigO F (fun ω => eps h k A i (t ω) (p ω) (w ω) j) R) :
    ∀ j ∈ Aᶜ, Asymptotics.IsBigO F (fun ω => w ω j - t ω * h A j) R := by
  intro j hj
  have o1 : Asymptotics.IsBigO F (fun ω => ∑ l ∈ A, (t ω * p ω l) * h (insert j A)ᶜ l) R := by
    refine Asymptotics.IsBigO.fun_sum fun l hl => ?_
    simpa [mul_comm] using (htp l hl).const_mul_left (h (insert j A)ᶜ l)
  have o2 : Asymptotics.IsBigO F (fun ω => ∑ l ∈ A, (t ω * p ω l) * QQ h A l) R := by
    refine Asymptotics.IsBigO.fun_sum fun l hl => ?_
    simpa [mul_comm] using (htp l hl).const_mul_left (QQ h A l)
  have o3 : Asymptotics.IsBigO F (fun ω => ∑ j ∈ Aᶜ, eps h k A i (t ω) (p ω) (w ω) j) R :=
    Asymptotics.IsBigO.fun_sum fun l hl => hE l hl
  have o4 := ((o2.add o3).const_mul_left (-1/(b+1)))
  refine ((((hE j hj).add o4).add o1).add (ht.const_mul_left (k A j))).congr_left ?_
  intro ω
  have := side_id h k A i b hb hc h1 k1 (t ω) (p ω) (w ω) (hw ω)
  have e1 : ∑ l ∈ A, (t ω * p ω l) * QQ h A l = t ω * ∑ l ∈ A, p ω l * QQ h A l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ l ∈ A, (t ω * p ω l) * h (insert j A)ᶜ l = t ω * ∑ l ∈ A, p ω l * h (insert j A)ᶜ l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  try dsimp only
  rw [e1, e2]
  have e3 : -1/(b+1) * (t ω * ∑ l ∈ A, p ω l * QQ h A l + ∑ j ∈ Aᶜ, eps h k A i (t ω) (p ω) (w ω) j) =
     - (t ω * ∑ l ∈ A, p ω l * QQ h A l + ∑ j ∈ Aᶜ, eps h k A i (t ω) (p ω) (w ω) j)/(b+1) := by ring
  rw [e3, ← this]
  simp only [eps, ell]; ring

theorem abs_mul_le_sq (x y : ℝ) : |x * y| ≤ x^2 + y^2 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]

set_option maxHeartbeats 4000000 in
theorem local_alg {N : ℕ} {Ω : Type*} (F : Filter Ω) (h k : Finset (Fin N) → Fin N → ℝ) (A B : Finset (Fin N)) (i : Fin N)
    (hi : i ∉ A) (hB : B = (insert i A)ᶜ) (ha0 : 0 < A.card) (hb0 : 0 < B.card) (L ε : ℝ) (hL : 0 < L)
    (hLL : L^2 * ((N:ℝ) - A.card) * ((N:ℝ) - B.card) = A.card * B.card) (hε : 0 < ε)
    (hh : h A i + h B i = 0) (hAs : ∑ j ∈ Aᶜ, h A j = 0) (hBs : ∑ j ∈ Bᶜ, h B j = 0)
    (kAs : ∑ j ∈ Aᶜ, k A j = 0) (kBs : ∑ j ∈ Bᶜ, k B j = 0)
    (hc : cc h A B i = k A i + k B i + ε)
    (t : Ω → ℝ) (p w q v : Ω → Fin N → ℝ) (tt : Filter.Tendsto t F (nhds 0))
    (tp : ∀ j ∈ A, Filter.Tendsto (fun ω => p ω j) F (nhds 0)) (tw : ∀ j ∈ Aᶜ, Filter.Tendsto (fun ω => w ω j) F (nhds 0))
    (tq : ∀ j ∈ B, Filter.Tendsto (fun ω => q ω j) F (nhds 0)) (tv : ∀ j ∈ Bᶜ, Filter.Tendsto (fun ω => v ω j) F (nhds 0))
    (hw : ∀ ω, ∑ j ∈ Aᶜ, w ω j = 0) (hv : ∀ ω, ∑ j ∈ Bᶜ, v ω j = 0)
    (cw : ∀ᶠ ω in F, ∀ j ∈ Aᶜ, 0 ≤ eps h k A i (t ω) (p ω) (w ω) j)
    (cv : ∀ᶠ ω in F, ∀ j ∈ Bᶜ, 0 ≤ eps h k B i (t ω) (q ω) (v ω) j) :
    ∀ᶠ ω in F, ε/2 * t ω^2 ≤ (-((A.card:ℝ) * B.card / N) - w ω i - v ω i + ∑ j ∈ A, p ω j * v ω j + ∑ j ∈ B, q ω j * w ω j + w ω i * v ω i)
      + L * Real.sqrt (((A.card:ℝ) * (B.card + 1)/N + (∑ j ∈ A, p ω j^2 + ∑ j ∈ Aᶜ, w ω j^2)) * ((B.card:ℝ) * (A.card + 1)/N + (∑ j ∈ B, q ω j^2 + ∑ j ∈ Bᶜ, v ω j^2))) := by
  have hiB : i ∉ B := by simp [hB]
  have hAB : A = (insert i B)ᶜ := by rw [hB]; ext x; simp; grind
  have cA : (Aᶜ.card:ℝ) = B.card + 1 := by
    have : Aᶜ = insert i B := by rw [hAB]; simp
    rw [this, Finset.card_insert_of_notMem hiB]; simp
  have cB : (Bᶜ.card:ℝ) = A.card + 1 := by
    have : Bᶜ = insert i A := by rw [hB]; simp
    rw [this, Finset.card_insert_of_notMem hi]; simp
  have hN : (N:ℝ) = A.card + B.card + 1 := by
    have := Finset.card_add_card_compl A
    rw [Fintype.card_fin] at this
    have h2 : (A.card : ℝ) + Aᶜ.card = N := by exact_mod_cast this
    rw [← h2, cA]; ring
  have ha : (0:ℝ) < A.card := by exact_mod_cast ha0
  have hb : (0:ℝ) < B.card := by exact_mod_cast hb0
  have hAsub : ∀ j ∈ A, j ∈ Bᶜ := by intro j hj; simp [hB, hj]
  have hBsub : ∀ j ∈ B, j ∈ Aᶜ := by intro j hj; rw [hB] at hj; simp at hj; simp [hj]
  have hiA' : i ∈ Aᶜ := by simpa using hi
  have hiB' : i ∈ Bᶜ := by simpa using hiB
  have hc' := hc
  unfold cc at hc'
  generalize (A.card:ℝ) = a at *
  generalize (B.card:ℝ) = b at *
  obtain ⟨κ, hκ, hquad⟩ := quad_lower A B a b ε (h A i^2) (∑ j ∈ Aᶜ, h A j ^ 2) (∑ j ∈ Bᶜ, h B j ^ 2) (k A i + k B i)
    ha hb hε (QQ h A) (QQ h B) hc'
  obtain ⟨E, hE⟩ : ∃ E : Ω → ℝ, E = fun ω => ∑ j ∈ Aᶜ, eps h k A i (t ω) (p ω) (w ω) j := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E : Ω → ℝ, E = fun ω => ∑ j ∈ Bᶜ, eps h k B i (t ω) (q ω) (v ω) j := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Ω → ℝ, R = fun ω => t ω^2 + ∑ j ∈ A, p ω j^2 + ∑ j ∈ B, q ω j^2 + E ω + E' ω := ⟨_, rfl⟩
  have E0 : ∀ᶠ ω in F, 0 ≤ E ω := by
    filter_upwards [cw] with ω h1; rw [hE]; exact Finset.sum_nonneg h1
  have E0' : ∀ᶠ ω in F, 0 ≤ E' ω := by
    filter_upwards [cv] with ω h1; rw [hE']; exact Finset.sum_nonneg h1
  have sp : ∀ ω, 0 ≤ ∑ j ∈ A, p ω j^2 := fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sq' : ∀ ω, 0 ≤ ∑ j ∈ B, q ω j^2 := fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have lp : ∀ ω, ∀ l ∈ A, p ω l^2 ≤ ∑ j ∈ A, p ω j^2 := fun ω l hl => Finset.single_le_sum (f := fun j => p ω j^2) (fun _ _ => sq_nonneg _) hl
  have lq : ∀ ω, ∀ l ∈ B, q ω l^2 ≤ ∑ j ∈ B, q ω j^2 := fun ω l hl => Finset.single_le_sum (f := fun j => q ω j^2) (fun _ _ => sq_nonneg _) hl
  have oT : Asymptotics.IsBigO F (fun ω => t ω * t ω) R := by
    apply bigO_of_le; filter_upwards [E0, E0'] with ω h1 h2
    rw [abs_of_nonneg (mul_self_nonneg _), hR]; dsimp only; nlinarith [sp ω, sq' ω]
  have oTp : ∀ l ∈ A, Asymptotics.IsBigO F (fun ω => t ω * p ω l) R := by
    intro l hl; apply bigO_of_le; filter_upwards [E0, E0'] with ω h1 h2
    refine (abs_mul_le_sq _ _).trans ?_
    rw [hR]; dsimp only
    linarith [sp ω, sq' ω, lp ω l hl]
  have oTq : ∀ l ∈ B, Asymptotics.IsBigO F (fun ω => t ω * q ω l) R := by
    intro l hl; apply bigO_of_le; filter_upwards [E0, E0'] with ω h1 h2
    refine (abs_mul_le_sq _ _).trans ?_
    rw [hR]; dsimp only
    linarith [sp ω, sq' ω, lq ω l hl]
  have oPP : Asymptotics.IsBigO F (fun ω => ∑ j ∈ A, p ω j^2) R := by
    apply bigO_of_le; filter_upwards [E0, E0'] with ω h1 h2
    rw [abs_of_nonneg (sp ω), hR]; dsimp only; nlinarith [sq' ω, sq_nonneg (t ω)]
  have oQQ : Asymptotics.IsBigO F (fun ω => ∑ j ∈ B, q ω j^2) R := by
    apply bigO_of_le; filter_upwards [E0, E0'] with ω h1 h2
    rw [abs_of_nonneg (sq' ω), hR]; dsimp only; nlinarith [sp ω, sq_nonneg (t ω)]
  have oE : ∀ j ∈ Aᶜ, Asymptotics.IsBigO F (fun ω => eps h k A i (t ω) (p ω) (w ω) j) R := by
    intro j hj; apply bigO_of_le; filter_upwards [cw, E0'] with ω h1 h2
    have h3 := Finset.single_le_sum (f := fun j => eps h k A i (t ω) (p ω) (w ω) j) h1 hj
    rw [abs_of_nonneg (h1 j hj), hR]; dsimp only
    rw [hE]; dsimp only at h3 ⊢; nlinarith [sp ω, sq' ω, sq_nonneg (t ω)]
  have oE' : ∀ j ∈ Bᶜ, Asymptotics.IsBigO F (fun ω => eps h k B i (t ω) (q ω) (v ω) j) R := by
    intro j hj; apply bigO_of_le; filter_upwards [cv, E0] with ω h1 h2
    have h3 := Finset.single_le_sum (f := fun j => eps h k B i (t ω) (q ω) (v ω) j) h1 hj
    rw [abs_of_nonneg (h1 j hj), hR]; dsimp only
    rw [hE']; dsimp only at h3 ⊢; nlinarith [sp ω, sq' ω, sq_nonneg (t ω)]
  have OA := side_O F h k A i b hb cA hAs kAs t R p w hw oT oTp oE
  have OB := side_O F h k B i a ha cB hBs kBs t R q v hv oT oTq oE'
  have r1 : Asymptotics.IsLittleO F (fun ω => ∑ j ∈ A, p ω j * (v ω j - t ω * h B j)) R :=
    Asymptotics.IsLittleO.fun_sum fun j hj => sm (tp j hj) (OB j (hAsub j hj))
  have r2 : Asymptotics.IsLittleO F (fun ω => ∑ j ∈ B, q ω j * (w ω j - t ω * h A j)) R :=
    Asymptotics.IsLittleO.fun_sum fun j hj => sm (tq j hj) (OA j (hBsub j hj))
  have tc : ∀ c : ℝ, Filter.Tendsto (fun ω => t ω * c) F (nhds 0) := by
    intro c; simpa using tt.mul_const c
  have r3 : Asymptotics.IsLittleO F (fun ω => (t ω * h A i) * (v ω i - t ω * h B i) + v ω i * (w ω i - t ω * h A i)) R :=
    (sm (tc _) (OB i hiB')).add (sm (tv i hiB') (OA i hiA'))
  have r4 : Asymptotics.IsLittleO F (fun ω => ∑ j ∈ Aᶜ, (w ω j + t ω * h A j) * (w ω j - t ω * h A j)) R :=
    Asymptotics.IsLittleO.fun_sum fun j hj => sm (by simpa using (tw j hj).add (tc (h A j))) (OA j hj)
  have r5 : Asymptotics.IsLittleO F (fun ω => ∑ j ∈ Bᶜ, (v ω j + t ω * h B j) * (v ω j - t ω * h B j)) R :=
    Asymptotics.IsLittleO.fun_sum fun j hj => sm (by simpa using (tv j hj).add (tc (h B j))) (OB j hj)
  have i4 : ∀ ω, ∑ j ∈ Aᶜ, (w ω j + t ω * h A j) * (w ω j - t ω * h A j) = ∑ j ∈ Aᶜ, w ω j^2 - t ω^2 * ∑ j ∈ Aᶜ, h A j^2 := by
    intro ω; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have i5 : ∀ ω, ∑ j ∈ Bᶜ, (v ω j + t ω * h B j) * (v ω j - t ω * h B j) = ∑ j ∈ Bᶜ, v ω j^2 - t ω^2 * ∑ j ∈ Bᶜ, h B j^2 := by
    intro ω; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have oα : Asymptotics.IsBigO F (fun ω => ∑ j ∈ A, p ω j^2 + ∑ j ∈ Aᶜ, w ω j^2) R := by
    refine ((oPP.add r4.isBigO).add (oT.const_mul_left (∑ j ∈ Aᶜ, h A j^2))).congr_left fun ω => ?_
    rw [i4]; ring
  have oβ : Asymptotics.IsBigO F (fun ω => ∑ j ∈ B, q ω j^2 + ∑ j ∈ Bᶜ, v ω j^2) R := by
    refine ((oQQ.add r5.isBigO).add (oT.const_mul_left (∑ j ∈ Bᶜ, h B j^2))).congr_left fun ω => ?_
    rw [i5]; ring
  have tsq : ∀ (C : Finset (Fin N)) (f : Ω → Fin N → ℝ), (∀ j ∈ C, Filter.Tendsto (fun ω => f ω j) F (nhds 0)) →
      Filter.Tendsto (fun ω => ∑ j ∈ C, f ω j^2) F (nhds 0) := by
    intro C f hf
    have := tendsto_finset_sum C (fun j hj => (hf j hj).pow 2)
    simpa using this
  have tα : Filter.Tendsto (fun ω => ∑ j ∈ A, p ω j^2 + ∑ j ∈ Aᶜ, w ω j^2) F (nhds 0) := by
    simpa using (tsq A p tp).add (tsq Aᶜ w tw)
  have tβ : Filter.Tendsto (fun ω => ∑ j ∈ B, q ω j^2 + ∑ j ∈ Bᶜ, v ω j^2) F (nhds 0) := by
    simpa using (tsq B q tq).add (tsq Bᶜ v tv)
  have α0 : ∀ ω, 0 ≤ ∑ j ∈ A, p ω j^2 + ∑ j ∈ Aᶜ, w ω j^2 := fun ω => by positivity
  have β0 : ∀ ω, 0 ≤ ∑ j ∈ B, q ω j^2 + ∑ j ∈ Bᶜ, v ω j^2 := fun ω => by positivity
  obtain ⟨α, hα⟩ : ∃ α : Ω → ℝ, α = fun ω => ∑ j ∈ A, p ω j^2 + ∑ j ∈ Aᶜ, w ω j^2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Ω → ℝ, β = fun ω => ∑ j ∈ B, q ω j^2 + ∑ j ∈ Bᶜ, v ω j^2 := ⟨_, rfl⟩
  have hα' : ∀ ω, α ω = ∑ j ∈ A, p ω j^2 + ∑ j ∈ Aᶜ, w ω j^2 := fun ω => by rw [hα]
  have hβ' : ∀ ω, β ω = ∑ j ∈ B, q ω j^2 + ∑ j ∈ Bᶜ, v ω j^2 := fun ω => by rw [hβ]
  rw [← hα] at oα tα
  rw [← hβ] at oβ tβ
  simp only [← hα', ← hβ'] at α0 β0 ⊢
  obtain ⟨VA, hVA⟩ : ∃ VA, VA = a * (b+1)/N := ⟨_, rfl⟩
  obtain ⟨VB, hVB⟩ : ∃ VB, VB = b * (a+1)/N := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Ω → ℝ, ξ = fun ω => α ω/VA + β ω/VB + α ω/VA * (β ω/VB) := ⟨_, rfl⟩
  have tαV : Filter.Tendsto (fun ω => α ω/VA) F (nhds 0) := by simpa using tα.div_const VA
  have tβV : Filter.Tendsto (fun ω => β ω/VB) F (nhds 0) := by simpa using tβ.div_const VB
  have oαV : Asymptotics.IsBigO F (fun ω => α ω/VA) R := by simpa [div_eq_inv_mul] using oα.const_mul_left (VA⁻¹)
  have oβV : Asymptotics.IsBigO F (fun ω => β ω/VB) R := by simpa [div_eq_inv_mul] using oβ.const_mul_left (VB⁻¹)
  have tξ : Filter.Tendsto ξ F (nhds 0) := by rw [hξ]; simpa using (tαV.add tβV).add (tαV.mul tβV)
  have oξ : Asymptotics.IsBigO F ξ R := by rw [hξ]; exact (oαV.add oβV).add (sm tαV oβV).isBigO
  have r6 := sm tξ oξ
  have rtot := ((((r1.add r2).add r3).add (r4.const_mul_left (b/(2*(b+1))))).add (r5.const_mul_left (a/(2*(a+1))))).add (r6.const_mul_left (-(a*b/N)))
  have hbound := rtot.bound hκ
  filter_upwards [hbound, E0, E0'] with ω h1 h2 h3
  have R0 : 0 ≤ R ω := by rw [hR]; dsimp only; have := sp ω; have := sq' ω; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg R0] at h1
  have h4 := (abs_le.1 h1).1
  have h5 := hquad (t ω) (E ω) (E' ω) (p ω) (q ω) h2 h3
  have h6 := sqrt_lower N a b L (α ω) (β ω) ha hb hN hL hLL (α0 ω) (β0 ω)
  rw [← hVA, ← hVB] at h6 ⊢
  have h7 : ξ ω = α ω/VA + β ω/VB + α ω/VA * (β ω/VB) := by rw [hξ]
  rw [← h7] at h6
  have h8 := side_id h k A i b hb cA hAs kAs (t ω) (p ω) (w ω) (hw ω)
  have h9 := side_id h k B i a ha cB hBs kBs (t ω) (q ω) (v ω) (hv ω)
  have h8' : ∑ j ∈ Aᶜ, eps h k A i (t ω) (p ω) (w ω) j = E ω := by rw [hE]
  have h9' : ∑ j ∈ Bᶜ, eps h k B i (t ω) (q ω) (v ω) j = E' ω := by rw [hE']
  rw [h8'] at h8
  rw [h9'] at h9
  unfold ell at h8 h9
  rw [← hB] at h8
  rw [← hAB] at h9
  have hR' : R ω = t ω^2 + ∑ j ∈ A, p ω j^2 + ∑ j ∈ B, q ω j^2 + E ω + E' ω := by rw [hR]
  rw [← hR'] at h5
  have j1 : ∑ j ∈ A, p ω j * (v ω j - t ω * h B j) = ∑ j ∈ A, p ω j * v ω j - t ω * ∑ j ∈ A, p ω j * h B j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have j2 : ∑ j ∈ B, q ω j * (w ω j - t ω * h A j) = ∑ j ∈ B, q ω j * w ω j - t ω * ∑ j ∈ B, q ω j * h A j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [j1, j2, i4, i5] at h4
  have hhB : h B i = - h A i := by linarith
  rw [hhB] at h4 h9
  have a1 := hα' ω
  have a2 := hβ' ω
  rw [neg_div] at h8 h9
  have g1 : b/(2*(b+1)) * α ω = b/(2*(b+1)) * (∑ j ∈ A, p ω j^2 + t ω^2 * ∑ j ∈ Aᶜ, h A j^2) + b/(2*(b+1)) * (∑ j ∈ Aᶜ, w ω j^2 - t ω^2 * ∑ j ∈ Aᶜ, h A j^2) := by
    rw [a1]; ring
  have g2 : a/(2*(a+1)) * β ω = a/(2*(a+1)) * (∑ j ∈ B, q ω j^2 + t ω^2 * ∑ j ∈ Bᶜ, h B j^2) + a/(2*(a+1)) * (∑ j ∈ Bᶜ, v ω j^2 - t ω^2 * ∑ j ∈ Bᶜ, h B j^2) := by
    rw [a2]; ring
  rw [g1, g2] at h6
  linarith

theorem cc_symm {N : ℕ} (h : Finset (Fin N) → Fin N → ℝ) (A B : Finset (Fin N)) (i : Fin N) (hh : h A i + h B i = 0) :
    cc h A B i = cc h B A i := by
  have : h B i = - h A i := by linarith
  unfold cc; rw [this]; ring

theorem perm_trans {N : ℕ} (A0 A : Finset (Fin N)) (i0 i : Fin N) (h0 : i0 ∉ A0) (h : i ∉ A) (hc : A0.card = A.card) :
    ∃ σ : Equiv.Perm (Fin N), mp σ A0 = A ∧ σ i0 = i := by
  obtain ⟨π, h1⟩ : ∃ π : Equiv.Perm (Fin N), mp π A0 = A := by
    let e : {x // x ∈ A0} ≃ {x // x ∈ A} := Finset.equivOfCardEq hc
    refine ⟨e.extendSubtype, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mp, Finset.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact e.extendSubtype_mem y hy
    · simp [mp, hc]
  have h2 : π i0 ∉ A := by
    rw [← h1]; simpa [mp] using h0
  refine ⟨Equiv.swap (π i0) i * π, ?_, by simp⟩
  rw [mp_mul, h1, mp_swap _ _ _ h2 h]

theorem edge_data (n : ℕ) (hn : 5 ≤ n) : ∃ (h k : Finset (Fin (n+1)) → Fin (n+1) → ℝ), ∃ ε > 0,
    (∀ A, ∑ i ∈ Aᶜ, h A i = 0) ∧ (∀ A, ∑ i ∈ Aᶜ, k A i = 0) ∧
    (∀ A i, i ∉ A → h A i + h (insert i A)ᶜ i = 0) ∧
    ∀ A i, i ∉ A → (A.card = n/2 ∨ A.card = (n+1)/2) → cc h A (insert i A)ᶜ i = k A i + k (insert i A)ᶜ i + ε := by
  obtain ⟨h, h1, h2, h3, A0, i0, hc, hi, hne⟩ := flow_h (n+1) (n/2) ((n+1)/2) (by omega) (by omega) (by omega)
  obtain ⟨B0, hB⟩ : ∃ B0, B0 = (insert i0 A0)ᶜ := ⟨_, rfl⟩
  have hcB : B0.card = (n+1)/2 := by
    rw [hB, Finset.card_compl, Finset.card_insert_of_notMem hi, hc]; simp; omega
  have one : ∀ S : Finset (Fin (n+1)), mp 1 S = S := by intro S; ext x; simp only [mp, Finset.mem_map_equiv]; rfl
  have hA : A0 = (insert i0 B0)ᶜ := by rw [hB]; ext x; simp; grind
  have eB : ∀ σ : Equiv.Perm (Fin (n+1)), mp σ B0 = (insert (σ i0) (mp σ A0))ᶜ := by
    intro σ; rw [← mp_insert, ← mp_compl, ← hB]
  have eA : ∀ σ : Equiv.Perm (Fin (n+1)), mp σ A0 = (insert (σ i0) (mp σ B0))ᶜ := by
    intro σ; rw [← mp_insert, ← mp_compl, ← hA]
  have hσi : ∀ σ : Equiv.Perm (Fin (n+1)), σ i0 ∉ mp σ A0 := by intro σ; simpa [mp] using hi
  have hhσ : ∀ σ : Equiv.Perm (Fin (n+1)), h (mp σ A0) (σ i0) + h (mp σ B0) (σ i0) = 0 := by
    intro σ; rw [eB]; exact h2 _ _ (hσi σ)
  have hpos := avg_pos h h2 h3 A0 B0 i0 hi hB (by omega) (by omega) (by omega) ⟨1, by rw [one]; simpa using hne⟩
  obtain ⟨k, k1, ε, hε, k2⟩ := exists_k A0 B0 i0 hi hB (fun σ => cc h (mp σ A0) (mp σ B0) (σ i0)) (by
    intro σ τ e1 e2
    try dsimp only
    rcases e2 with e2 | e2
    · rw [eB σ, eB τ, e1, e2]
    · have : mp σ B0 = mp τ A0 := by rw [eB σ, eA τ, e1, e2]
      rw [e1, e2, this]
      exact cc_symm _ _ _ _ (hhσ τ)) hpos
  refine ⟨h, k, ε, hε, h1, k1, h2, ?_⟩
  intro A i hiA hcA
  have hcc : ((insert i A)ᶜ).card = n - A.card := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hiA]; simp
  by_cases hcA' : A.card = n/2
  · obtain ⟨σ, s1, s2⟩ := perm_trans A0 A i0 i hi hiA (by omega)
    have := k2 σ
    try dsimp only at this
    rw [eB, s1, s2] at this
    linarith
  · obtain ⟨σ, s1, s2⟩ := perm_trans A0 (insert i A)ᶜ i0 i hi (by simp) (by omega)
    have := k2 σ
    try dsimp only at this
    have e : (insert i (insert i A)ᶜ)ᶜ = A := by ext x; simp; grind
    rw [eB, s1, s2, e] at this
    rw [cc_symm _ _ _ _ (h2 A i hiA)]
    linarith

theorem expand_sq {N : ℕ} (A : Finset (Fin N)) (b : ℝ) (hN : (N:ℝ) = A.card + b + 1) (hN0 : (0:ℝ) < N) (p w : Fin N → ℝ)
    (hp : ∑ j ∈ A, p j = 0) (hw : ∑ j ∈ Aᶜ, w j = 0) (X : Fin N → ℝ)
    (h1 : ∀ j ∈ A, X j = 1 - (A.card:ℝ)/N + p j) (h2 : ∀ j ∈ Aᶜ, X j = -(A.card:ℝ)/N + w j) :
    ∑ j, X j^2 = (A.card:ℝ) * (b+1)/N + (∑ j ∈ A, p j^2 + ∑ j ∈ Aᶜ, w j^2) := by
  rw [← Finset.sum_add_sum_compl A]
  have cA : (Aᶜ.card:ℝ) = b + 1 := by
    have := Finset.card_add_card_compl A
    rw [Fintype.card_fin] at this
    have h2 : (A.card : ℝ) + Aᶜ.card = N := by exact_mod_cast this
    linarith
  have s1 : ∑ j ∈ A, X j^2 = A.card * (1 - (A.card:ℝ)/N)^2 + ∑ j ∈ A, p j^2 := by
    have : ∀ j ∈ A, X j^2 = (1 - (A.card:ℝ)/N)^2 + 2 * (1 - (A.card:ℝ)/N) * p j + p j^2 := by
      intro j hj; rw [h1 j hj]; ring
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp, Finset.sum_const, nsmul_eq_mul]; ring
  have s2 : ∑ j ∈ Aᶜ, X j^2 = (b+1) * ((A.card:ℝ)/N)^2 + ∑ j ∈ Aᶜ, w j^2 := by
    have : ∀ j ∈ Aᶜ, X j^2 = ((A.card:ℝ)/N)^2 + 2 * (-(A.card:ℝ)/N) * w j + w j^2 := by
      intro j hj; rw [h2 j hj]; ring
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw, Finset.sum_const, nsmul_eq_mul, cA]; ring
  rw [s1, s2]
  generalize (A.card:ℝ) = a at *
  have hb : b = N - a - 1 := by linarith
  rw [hb]; field_simp; ring

theorem expand_xy {N : ℕ} (A B : Finset (Fin N)) (i : Fin N) (hi : i ∉ A) (hB : B = (insert i A)ᶜ)
    (hN : (N:ℝ) = A.card + B.card + 1) (hN0 : (0:ℝ) < N) (p w q v : Fin N → ℝ)
    (hp : ∑ j ∈ A, p j = 0) (hw : ∑ j ∈ Aᶜ, w j = 0) (hq : ∑ j ∈ B, q j = 0) (hv : ∑ j ∈ Bᶜ, v j = 0) (X Y : Fin N → ℝ)
    (h1 : ∀ j ∈ A, X j = 1 - (A.card:ℝ)/N + p j) (h2 : ∀ j ∈ Aᶜ, X j = -(A.card:ℝ)/N + w j)
    (h1' : ∀ j ∈ B, Y j = 1 - (B.card:ℝ)/N + q j) (h2' : ∀ j ∈ Bᶜ, Y j = -(B.card:ℝ)/N + v j) :
    ∑ j, X j * Y j = -((A.card:ℝ) * B.card / N) - w i - v i + ∑ j ∈ A, p j * v j + ∑ j ∈ B, q j * w j + w i * v i := by
  have hiB : i ∉ B := by simp [hB]
  have eA : Aᶜ = insert i B := by rw [hB]; ext x; simp; grind
  have eB : Bᶜ = insert i A := by rw [hB]; simp
  have hAsub : ∀ j ∈ A, j ∈ Bᶜ := by intro j hj; simp [hB, hj]
  have hBsub : ∀ j ∈ B, j ∈ Aᶜ := by intro j hj; rw [hB] at hj; simp at hj; simp [hj]
  have w1 : ∑ j ∈ B, w j = - w i := by rw [eA, Finset.sum_insert hiB] at hw; linarith
  have v1 : ∑ j ∈ A, v j = - v i := by rw [eB, Finset.sum_insert hi] at hv; linarith
  have x1 := h2 i (by simpa using hi)
  have y1 := h2' i (by simpa using hiB)
  rw [← Finset.sum_add_sum_compl A, eA, Finset.sum_insert hiB, x1, y1]
  have s1 : ∑ j ∈ A, X j * Y j = A.card * ((1 - (A.card:ℝ)/N) * (-(B.card:ℝ)/N)) + (1 - (A.card:ℝ)/N) * (- v i) + ∑ j ∈ A, p j * v j := by
    have : ∀ j ∈ A, X j * Y j = (1 - (A.card:ℝ)/N) * (-(B.card:ℝ)/N) + (1 - (A.card:ℝ)/N) * v j + (-(B.card:ℝ)/N) * p j + p j * v j := by
      intro j hj; rw [h1 j hj, h2' j (hAsub j hj)]; ring
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp, v1, Finset.sum_const, nsmul_eq_mul]; ring
  have s2 : ∑ j ∈ B, X j * Y j = B.card * ((1 - (B.card:ℝ)/N) * (-(A.card:ℝ)/N)) + (1 - (B.card:ℝ)/N) * (- w i) + ∑ j ∈ B, q j * w j := by
    have : ∀ j ∈ B, X j * Y j = (1 - (B.card:ℝ)/N) * (-(A.card:ℝ)/N) + (1 - (B.card:ℝ)/N) * w j + (-(A.card:ℝ)/N) * q j + q j * w j := by
      intro j hj; rw [h2 j (hBsub j hj), h1' j hj]; ring
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hq, w1, Finset.sum_const, nsmul_eq_mul]; ring
  rw [s1, s2]
  generalize (A.card:ℝ) = a at *
  generalize (B.card:ℝ) = b at *
  have hb : b = N - a - 1 := by linarith
  rw [hb]; field_simp; ring

noncomputable def sA {N : ℕ} (A : Finset (Fin N)) (x : Fin N → ℝ) : ℝ := (N:ℝ)/(A.card * (N - A.card)) * ∑ l ∈ A, x l

noncomputable def GG {N : ℕ} (h k : Finset (Fin N) → Fin N → ℝ) (A : Finset (Fin N)) (t : ℝ) (x : Fin N → ℝ) (j : Fin N) : ℝ :=
  if j ∈ A then x j else x j - t * (sA A x * h A j + ∑ l ∈ A, (x l - sA A x * (1 - (A.card:ℝ)/N)) * h (insert j A)ᶜ l + t * (sA A x * k A j))

theorem sA_cont {N : ℕ} (A : Finset (Fin N)) : Continuous (sA A) := by
  unfold sA; fun_prop

theorem GG_cont {N : ℕ} (h k : Finset (Fin N) → Fin N → ℝ) (A : Finset (Fin N)) (j : Fin N) :
    Continuous (fun z : ℝ × (Fin N → ℝ) => GG h k A z.1 z.2 j) := by
  have := sA_cont A
  unfold GG
  split_ifs <;> fun_prop

theorem GG_lt {N : ℕ} (h k : Finset (Fin N) → Fin N → ℝ) (x0 : Fin N → ℝ) (i j : Fin N) (hx : x0 j < x0 i) :
    ∀ᶠ z : ℝ × (Fin N → ℝ) in nhds (0, x0), ∀ A, GG h k A z.1 z.2 j < GG h k A z.1 z.2 i := by
  rw [Filter.eventually_all]
  intro A
  have e : ∀ j, GG h k A 0 x0 j = x0 j := by intro j; unfold GG; split_ifs <;> simp
  exact ((GG_cont h k A j).tendsto (0, x0)).eventually_lt ((GG_cont h k A i).tendsto (0, x0)) (by simpa [e] using hx)

theorem eps_GG {N : ℕ} (h k : Finset (Fin N) → Fin N → ℝ) (A : Finset (Fin N)) (i j : Fin N) (hi : i ∉ A) (hj : j ∉ A) (t : ℝ)
    (x : Fin N → ℝ) (hs : 0 < sA A x) (hG : GG h k A t x i ≤ GG h k A t x j) :
    0 ≤ eps h k A i t (fun l => x l / sA A x - (1 - (A.card:ℝ)/N)) (fun l => x l / sA A x + (A.card:ℝ)/N) j := by
  have e : ∀ j, j ∉ A → GG h k A t x j = sA A x * ((x j / sA A x + (A.card:ℝ)/N) - t * ell h k A t (fun l => x l / sA A x - (1 - (A.card:ℝ)/N)) j) - sA A x * ((A.card:ℝ)/N) := by
    intro j hj
    unfold GG ell
    rw [if_neg hj]
    generalize sA A x = s at *
    have : ∑ l ∈ A, (x l - s * (1 - (A.card:ℝ)/N)) * h (insert j A)ᶜ l = s * ∑ l ∈ A, (x l / s - (1 - (A.card:ℝ)/N)) * h (insert j A)ᶜ l := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _
      have : x l = s * (x l / s) := by field_simp
      linear_combination (h (insert j A)ᶜ l) * this
    rw [this]
    have h2 : x j = s * (x j / s) := by field_simp
    generalize ∑ l ∈ A, (x l / s - (1 - (A.card:ℝ)/N)) * h (insert j A)ᶜ l = Z
    linear_combination h2
  rw [e i hi, e j hj] at hG
  unfold eps
  have := le_of_mul_le_mul_left (by linarith : sA A x * ((x i / sA A x + (A.card:ℝ)/N) - t * ell h k A t (fun l => x l / sA A x - (1 - (A.card:ℝ)/N)) i) ≤ sA A x * ((x j / sA A x + (A.card:ℝ)/N) - t * ell h k A t (fun l => x l / sA A x - (1 - (A.card:ℝ)/N)) j)) hs
  linarith

theorem side_sums {N : ℕ} (A : Finset (Fin N)) (h0 : 0 < A.card) (h1 : A.card < N) (x : Fin N → ℝ) (hx : ∑ j, x j = 0) (hs : 0 < sA A x) :
    ∑ l ∈ A, (x l / sA A x - (1 - (A.card:ℝ)/N)) = 0 ∧ ∑ l ∈ Aᶜ, (x l / sA A x + (A.card:ℝ)/N) = 0 := by
  have ha : (0:ℝ) < A.card := by exact_mod_cast h0
  have hN : (A.card:ℝ) < N := by exact_mod_cast h1
  have cA : (Aᶜ.card:ℝ) = N - A.card := by
    have := Finset.card_add_card_compl A
    rw [Fintype.card_fin] at this
    have h2 : (A.card : ℝ) + Aᶜ.card = N := by exact_mod_cast this
    linarith
  have e1 : ∑ l ∈ A, x l = sA A x * (A.card * (N - A.card) / N) := by
    unfold sA
    have h3 : (N:ℝ) - A.card ≠ 0 := by linarith
    have h4 : (N:ℝ) ≠ 0 := by linarith
    field_simp
  have e2 : ∑ l ∈ Aᶜ, x l = - ∑ l ∈ A, x l := by
    have := Finset.sum_add_sum_compl A x; linarith
  have h4 : (N:ℝ) ≠ 0 := by linarith
  constructor
  · rw [Finset.sum_sub_distrib, ← Finset.sum_div, e1]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp; ring
  · rw [Finset.sum_add_distrib, ← Finset.sum_div, e2, e1]
    simp only [Finset.sum_const, nsmul_eq_mul, cA]
    field_simp; ring

theorem side_lim {N : ℕ} (A : Finset (Fin N)) (h0 : 0 < A.card) (h1 : A.card < N) (x0 : Fin N → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hx : ∀ j, x0 j = μ * (if j ∈ A then 1 - (A.card:ℝ)/N else -(A.card:ℝ)/N)) :
    sA A x0 = μ ∧ (∀ᶠ x in nhds x0, ∀ j, 0 < x j ↔ j ∈ A) ∧
    (∀ j ∈ A, Filter.Tendsto (fun x : Fin N → ℝ => x j / sA A x - (1 - (A.card:ℝ)/N)) (nhds x0) (nhds 0)) ∧
    (∀ j ∈ Aᶜ, Filter.Tendsto (fun x : Fin N → ℝ => x j / sA A x + (A.card:ℝ)/N) (nhds x0) (nhds 0)) := by
  have ha : (0:ℝ) < A.card := by exact_mod_cast h0
  have hN : (A.card:ℝ) < N := by exact_mod_cast h1
  have hN0 : (0:ℝ) < N := by linarith
  have h3 : (N:ℝ) - A.card ≠ 0 := by linarith
  have e : sA A x0 = μ := by
    unfold sA
    rw [Finset.sum_congr rfl (fun j hj => by rw [hx j, if_pos hj] : ∀ j ∈ A, x0 j = μ * (1 - (A.card:ℝ)/N))]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have lim : ∀ j, Filter.Tendsto (fun x : Fin N → ℝ => x j / sA A x) (nhds x0) (nhds (x0 j / μ)) := by
    intro j
    have h5 := (sA_cont A).tendsto x0
    rw [e] at h5
    exact ((continuous_apply j).tendsto x0).div h5 hμ.ne'
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [Filter.eventually_all]; intro j
    by_cases hj : j ∈ A
    · have : 0 < x0 j := by
        rw [hx j, if_pos hj]; apply mul_pos hμ
        rw [sub_pos, div_lt_one hN0]; exact hN
      filter_upwards [((continuous_apply j).tendsto x0).eventually (lt_mem_nhds this)] with x hx'
      exact ⟨fun _ => hj, fun _ => hx'⟩
    · have : x0 j < 0 := by
        rw [hx j, if_neg hj]; apply mul_neg_of_pos_of_neg hμ
        exact div_neg_of_neg_of_pos (by linarith) hN0
      filter_upwards [((continuous_apply j).tendsto x0).eventually (gt_mem_nhds this)] with x hx'
      exact ⟨fun h => absurd h (not_lt.2 (le_of_lt hx')), fun h => absurd h hj⟩
  · intro j hj
    have := (lim j).sub_const (1 - (A.card:ℝ)/N)
    rw [hx j, if_pos hj, mul_div_cancel_left₀ _ hμ.ne', sub_self] at this
    exact this
  · intro j hj
    have := (lim j).add_const ((A.card:ℝ)/N)
    rw [hx j, if_neg (by simpa using hj), mul_div_cancel_left₀ _ hμ.ne', neg_div, neg_add_cancel] at this
    exact this

theorem exists_J (n : ℕ) : ∃ J : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n+1)), ∀ x, ∑ j, J x j = 0 := by
  let v : EuclideanSpace ℝ (Fin (n+1)) := WithLp.toLp 2 (fun _ => 1)
  have hv : v ≠ 0 := by
    intro h
    have := congrArg (fun u : EuclideanSpace ℝ (Fin (n+1)) => u 0) h
    simp [v] at this
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n + 1) := ⟨by simp⟩
  let ob := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n hv
  refine ⟨(Submodule.subtypeₗᵢ _).comp ob.repr.symm.toLinearIsometry, ?_⟩
  intro x
  have h1 := (ob.repr.symm x).2
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h1
  rw [PiLp.inner_apply] at h1
  simpa [v] using h1

theorem final_geom (n : ℕ) (Λ : ℝ) (h0 : 0 ≤ Λ) (G : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ)
    (hG : ∀ x y : Fin (n+1) → ℝ, ∑ j, x j = 0 → ∑ j, x j^2 = 1 → ∑ j, y j = 0 → ∑ j, y j^2 = 1 → ∀ i,
      (∀ j, G x i ≤ G x j) → (∀ j, G y i ≤ G y j) → -Λ ≤ ∑ j, x j * y j) :
      ∃ C : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin n)),
        (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 → ∃ i, x ∈ C i) ∧
        ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ Real.sqrt (2 + 2 * Λ) := by
  obtain ⟨J, hJ⟩ := exists_J n
  refine ⟨fun i => {x | ‖x‖ ≤ 1 ∧ (x = 0 ∨ ∀ j, G (fun l => J (‖x‖⁻¹ • x) l) i ≤ G (fun l => J (‖x‖⁻¹ • x) l) j)}, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Finite.exists_min (G (fun l => J (‖x‖⁻¹ • x) l))
    exact ⟨i, hx, Or.inr hi⟩
  · rintro i x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    have key : -Λ ≤ inner ℝ x y := by
      by_cases x0 : x = 0
      · rw [x0, inner_zero_left]; linarith
      by_cases y0 : y = 0
      · rw [y0, inner_zero_right]; linarith
      have hx1 := hx'.resolve_left x0
      have hy1 := hy'.resolve_left y0
      have nx : 0 < ‖x‖ := norm_pos_iff.2 x0
      have ny : 0 < ‖y‖ := norm_pos_iff.2 y0
      have unit : ∀ x : EuclideanSpace ℝ (Fin n), 0 < ‖x‖ → ∑ j, (J (‖x‖⁻¹ • x) j)^2 = 1 := by
        intro x nx
        have h1 : ‖J (‖x‖⁻¹ • x)‖ = 1 := by
          rw [J.norm_map, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nx.ne']
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
        simp only [Real.norm_eq_abs, sq_abs] at h1
        exact h1
      have h2 := hG _ _ (hJ _) (unit x nx) (hJ _) (unit y ny) i hx1 hy1
      have h3 : ∑ j, J (‖x‖⁻¹ • x) j * J (‖y‖⁻¹ • y) j = ‖x‖⁻¹ * (‖y‖⁻¹ * inner ℝ x y) := by
        have h4 := J.inner_map_map (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
        rw [inner_smul_left, inner_smul_right, PiLp.inner_apply] at h4
        simp only [conj_trivial] at h4
        rw [← h4]
        apply Finset.sum_congr rfl; intro j _
        simp [mul_comm]
      rw [h3] at h2
      have h5 : inner ℝ x y = (‖x‖ * ‖y‖) * (‖x‖⁻¹ * (‖y‖⁻¹ * inner ℝ x y)) := by field_simp
      have h6 : ‖x‖ * ‖y‖ ≤ 1 := by nlinarith
      have h7 : 0 < ‖x‖ * ‖y‖ := by positivity
      rw [h5]
      generalize (‖x‖⁻¹ * (‖y‖⁻¹ * inner ℝ x y)) = u at *
      nlinarith
    apply Real.le_sqrt_of_sq_le
    rw [dist_eq_norm, @norm_sub_sq_real]
    nlinarith [norm_nonneg x, norm_nonneg y]

noncomputable def ps {N : ℕ} (x : Fin N → ℝ) : Finset (Fin N) := Finset.univ.filter (fun j => 0 < x j)

set_option maxHeartbeats 2000000 in
theorem near {N : ℕ} (h k : Finset (Fin N) → Fin N → ℝ) (A B : Finset (Fin N)) (i : Fin N)
    (hi : i ∉ A) (hB : B = (insert i A)ᶜ) (ha0 : 0 < A.card) (hb0 : 0 < B.card) (L ε : ℝ) (hL : 0 < L)
    (hLL : L^2 * ((N:ℝ) - A.card) * ((N:ℝ) - B.card) = A.card * B.card) (hε : 0 < ε)
    (hh : h A i + h B i = 0) (hAs : ∀ A, ∑ j ∈ Aᶜ, h A j = 0)
    (kAs : ∀ A, ∑ j ∈ Aᶜ, k A j = 0)
    (hc : cc h A B i = k A i + k B i + ε) (x0 y0 : Fin N → ℝ) (μ ν : ℝ) (hμ : 0 < μ) (hν : 0 < ν)
    (hx : ∀ j, x0 j = μ * (if j ∈ A then 1 - (A.card:ℝ)/N else -(A.card:ℝ)/N))
    (hy : ∀ j, y0 j = ν * (if j ∈ B then 1 - (B.card:ℝ)/N else -(B.card:ℝ)/N)) :
    ∀ᶠ z : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) in nhds (0, (x0, y0)), 0 < z.1 →
      ∑ j, z.2.1 j = 0 → ∑ j, z.2.1 j^2 = 1 → ∑ j, z.2.2 j = 0 → ∑ j, z.2.2 j^2 = 1 →
      (∀ j, GG h k (ps z.2.1) z.1 z.2.1 i ≤ GG h k (ps z.2.1) z.1 z.2.1 j) →
      (∀ j, GG h k (ps z.2.2) z.1 z.2.2 i ≤ GG h k (ps z.2.2) z.1 z.2.2 j) →
      -L + z.1^3 ≤ ∑ j, z.2.1 j * z.2.2 j := by
  have hiB : i ∉ B := by simp [hB]
  have hcard : A.card + B.card + 1 = N := by
    have h1 := Finset.card_add_card_compl (insert i A)
    rw [← hB, Finset.card_insert_of_notMem hi, Fintype.card_fin] at h1; omega
  have hN : (N:ℝ) = A.card + B.card + 1 := by exact_mod_cast hcard.symm
  have hN0 : (0:ℝ) < N := by rw [hN]; positivity
  obtain ⟨l1, l2, l3, l4⟩ := side_lim A ha0 (by omega) x0 μ hμ hx
  obtain ⟨m1, m2, m3, m4⟩ := side_lim B hb0 (by omega) y0 ν hν hy
  let Z := ℝ × ((Fin N → ℝ) × (Fin N → ℝ))
  let cond : Z → Prop := fun z => (∑ j, z.2.1 j = 0 ∧ ∑ j, z.2.2 j = 0) ∧ (0 < sA A z.2.1 ∧ 0 < sA B z.2.2) ∧
    (∀ j, GG h k A z.1 z.2.1 i ≤ GG h k A z.1 z.2.1 j) ∧ (∀ j, GG h k B z.1 z.2.2 i ≤ GG h k B z.1 z.2.2 j)
  let F : Filter {z : Z // cond z} := Filter.comap Subtype.val (nhds (0, (x0, y0)))
  have tx : Filter.Tendsto (fun z : Z => z.2.1) (nhds (0, (x0, y0))) (nhds x0) :=
    (by fun_prop : Continuous (fun z : Z => z.2.1)).tendsto' _ _ rfl
  have ty : Filter.Tendsto (fun z : Z => z.2.2) (nhds (0, (x0, y0))) (nhds y0) :=
    (by fun_prop : Continuous (fun z : Z => z.2.2)).tendsto' _ _ rfl
  have tz : Filter.Tendsto (fun z : Z => z.1) (nhds (0, (x0, y0))) (nhds 0) :=
    continuous_fst.tendsto' _ _ rfl
  have tF : Filter.Tendsto (Subtype.val : {z : Z // cond z} → Z) F (nhds (0, (x0, y0))) := Filter.tendsto_comap
  have main := local_alg F h k A B i hi hB ha0 hb0 L ε hL hLL hε hh (hAs A) (hAs B) (kAs A) (kAs B) hc
    (fun ω => ω.1.1)
    (fun ω l => ω.1.2.1 l / sA A ω.1.2.1 - (1 - (A.card:ℝ)/N)) (fun ω l => ω.1.2.1 l / sA A ω.1.2.1 + (A.card:ℝ)/N)
    (fun ω l => ω.1.2.2 l / sA B ω.1.2.2 - (1 - (B.card:ℝ)/N)) (fun ω l => ω.1.2.2 l / sA B ω.1.2.2 + (B.card:ℝ)/N)
    (tz.comp tF) (fun j hj => (l3 j hj).comp (tx.comp tF)) (fun j hj => (l4 j hj).comp (tx.comp tF))
    (fun j hj => (m3 j hj).comp (ty.comp tF)) (fun j hj => (m4 j hj).comp (ty.comp tF))
    (fun ω => (side_sums A ha0 (by omega) ω.1.2.1 ω.2.1.1 ω.2.2.1.1).2)
    (fun ω => (side_sums B hb0 (by omega) ω.1.2.2 ω.2.1.2 ω.2.2.1.2).2)
    (Filter.Eventually.of_forall fun ω j hj => eps_GG h k A i j hi (by simpa using hj) _ _ ω.2.2.1.1 (ω.2.2.2.1 j))
    (Filter.Eventually.of_forall fun ω j hj => eps_GG h k B i j hiB (by simpa using hj) _ _ ω.2.2.1.2 (ω.2.2.2.2 j))
  rw [Filter.eventually_comap] at main
  have cx : Filter.Tendsto (fun z : Z => sA A z.2.1) (nhds (0, (x0, y0))) (nhds μ) := by
    have := ((sA_cont A).tendsto x0).comp tx; rwa [l1] at this
  have cy : Filter.Tendsto (fun z : Z => sA B z.2.2) (nhds (0, (x0, y0))) (nhds ν) := by
    have := ((sA_cont B).tendsto y0).comp ty; rwa [m1] at this
  have ct : ∀ᶠ z : Z in nhds (0, (x0, y0)), z.1 < sA A z.2.1 * sA B z.2.2 * (ε/2) :=
    tz.eventually_lt ((cx.mul cy).mul_const (ε/2)) (by positivity)
  filter_upwards [main, cx.eventually (lt_mem_nhds hμ), cy.eventually (lt_mem_nhds hν), ct, tx.eventually l2, ty.eventually m2] with z h1 h2 h3 h4 h5 h6
  intro t0 X0 X1 Y0 Y1 g1 g2
  have pA : ps z.2.1 = A := by ext j; simp [ps, h5 j]
  have pB : ps z.2.2 = B := by ext j; simp [ps, h6 j]
  rw [pA] at g1
  rw [pB] at g2
  have h7 := h1 ⟨z, ⟨X0, Y0⟩, ⟨h2, h3⟩, g1, g2⟩ rfl
  dsimp only at h7
  obtain ⟨sp, sw⟩ := side_sums A ha0 (by omega) z.2.1 X0 h2
  obtain ⟨sq', sv⟩ := side_sums B hb0 (by omega) z.2.2 Y0 h3
  have eX := expand_sq A B.card hN hN0 _ _ sp sw (fun j => z.2.1 j / sA A z.2.1) (fun j _ => by ring) (fun j _ => by ring)
  have eY := expand_sq B A.card (by rw [hN]; ring) hN0 _ _ sq' sv (fun j => z.2.2 j / sA B z.2.2) (fun j _ => by ring) (fun j _ => by ring)
  have eXY := expand_xy A B i hi hB hN hN0 _ _ _ _ sp sw sq' sv (fun j => z.2.1 j / sA A z.2.1) (fun j => z.2.2 j / sA B z.2.2)
    (fun j _ => by ring) (fun j _ => by ring) (fun j _ => by ring) (fun j _ => by ring)
  rw [← eX, ← eY, ← eXY] at h7
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = sA A z.2.1 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = sA B z.2.2 := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact h2
  have hτ0 : 0 < τ := by rw [hτ]; exact h3
  have h4' : z.1 < σ * τ * (ε/2) := by rw [hσ, hτ]; exact h4
  rw [← hσ, ← hτ] at h7
  have q1 : ∑ j, (z.2.1 j / σ)^2 = 1/σ^2 := by simp only [div_pow, ← Finset.sum_div, X1]
  have q2 : ∑ j, (z.2.2 j / τ)^2 = 1/τ^2 := by simp only [div_pow, ← Finset.sum_div, Y1]
  have q3 : ∑ j, (z.2.1 j / σ) * (z.2.2 j / τ) = (∑ j, z.2.1 j * z.2.2 j)/(σ * τ) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by field_simp
  have q4 : Real.sqrt (1/σ^2 * (1/τ^2)) = 1/(σ*τ) := by
    have : 1/σ^2 * (1/τ^2) = (1/(σ*τ))^2 := by field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  rw [q1, q2, q3, q4] at h7
  have q5 : 0 < σ * τ := by positivity
  have q6 := mul_le_mul_of_nonneg_left h7 q5.le
  have q7 : σ * τ * ((∑ j, z.2.1 j * z.2.2 j)/(σ * τ) + L * (1/(σ*τ))) = (∑ j, z.2.1 j * z.2.2 j) + L := by field_simp
  rw [q7] at q6
  have q8 := mul_le_mul_of_nonneg_right h4'.le (sq_nonneg z.1)
  have q9 : z.1^3 = z.1 * z.1^2 := by ring
  have q10 : σ * τ * (ε/2 * z.1^2) = σ * τ * (ε/2) * z.1^2 := by ring
  rw [q10] at q6
  rw [q9]
  linarith

theorem unit_compact (N : ℕ) : IsCompact {x : Fin N → ℝ | ∑ j, x j = 0 ∧ ∑ j, x j^2 = 1} := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (fun _ : Fin N => (-1:ℝ)) (fun _ => 1)))
  · apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  · rintro x ⟨_, hx⟩
    have : ∀ j, x j^2 ≤ 1 := fun j => by
      rw [← hx]; exact Finset.single_le_sum (f := fun j => x j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    constructor
    · intro j; have := this j; dsimp only; nlinarith
    · intro j; have := this j; dsimp only; nlinarith

theorem core (n : ℕ) (hn : 5 ≤ n) : ∃ Λ, 0 ≤ Λ ∧ Λ < lam n ∧ ∃ G : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ,
    ∀ x y : Fin (n+1) → ℝ, ∑ j, x j = 0 → ∑ j, x j^2 = 1 → ∑ j, y j = 0 → ∑ j, y j^2 = 1 → ∀ i,
      (∀ j, G x i ≤ G x j) → (∀ j, G y i ≤ G y j) → -Λ ≤ ∑ j, x j * y j := by
  obtain ⟨h, k, ε, hε, d1, d2, d3, d4⟩ := edge_data n hn
  obtain ⟨L0, L1, L2⟩ := lam_facts n hn
  have key := ((unit_compact (n+1)).prod (unit_compact (n+1))).eventually_forall_of_forall_eventually (x₀ := (0:ℝ))
    (P := fun t xy => ∀ i, 0 < t → ∑ j, xy.1 j = 0 → ∑ j, xy.1 j^2 = 1 → ∑ j, xy.2 j = 0 → ∑ j, xy.2 j^2 = 1 →
      (∀ j, GG h k (ps xy.1) t xy.1 i ≤ GG h k (ps xy.1) t xy.1 j) →
      (∀ j, GG h k (ps xy.2) t xy.2 i ≤ GG h k (ps xy.2) t xy.2 j) →
      -lam n + t^3 ≤ ∑ j, xy.1 j * xy.2 j) (by
    rintro ⟨x0, y0⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rw [Filter.eventually_all]
    intro i
    dsimp only at hx0 hx1 hy0 hy1
    by_cases c1 : -lam n < ∑ j, x0 j * y0 j
    · have e1 : Filter.Tendsto (fun z : ℝ × ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) => -lam n + z.1^3) (nhds (0, (x0, y0))) (nhds (-lam n)) :=
        (by fun_prop : Continuous (fun z : ℝ × ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) => -lam n + z.1^3)).tendsto' _ _ (by simp)
      have e2 : Filter.Tendsto (fun z : ℝ × ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) => ∑ j, z.2.1 j * z.2.2 j) (nhds (0, (x0, y0))) (nhds (∑ j, x0 j * y0 j)) :=
        (by fun_prop : Continuous (fun z : ℝ × ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) => ∑ j, z.2.1 j * z.2.2 j)).tendsto' _ _ rfl
      filter_upwards [e1.eventually_lt e2 c1] with z hz
      intros; exact hz.le
    push Not at c1
    by_cases c2 : ∀ j, x0 i ≤ x0 j
    · by_cases c3 : ∀ j, y0 i ≤ y0 j
      · obtain ⟨A, hiA, hcA, hLL, ⟨μ, hμ, hx⟩, ⟨ν, hν, hy⟩⟩ := crit n hn x0 y0 hx0 hy0 hx1 hy1 i c2 c3 c1
        have hcc : ((insert i A)ᶜ).card = n - A.card := by
          rw [Finset.card_compl, Finset.card_insert_of_notMem hiA]; simp
        exact near h k A (insert i A)ᶜ i hiA rfl (by omega) (by omega) (lam n) ε L0 hLL hε (d3 A i hiA) d1 d2 (d4 A i hiA hcA)
          x0 y0 μ ν hμ hν (by simpa only [neg_div] using hx) (by simpa only [neg_div] using hy)
      · push Not at c3
        obtain ⟨j, hj⟩ := c3
        have t1 : Filter.Tendsto (fun z : ℝ × ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) => (z.1, z.2.2)) (nhds (0, (x0, y0))) (nhds (0, y0)) :=
          (by fun_prop : Continuous (fun z : ℝ × ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) => (z.1, z.2.2))).tendsto' _ _ rfl
        filter_upwards [t1.eventually (GG_lt h k y0 i j hj)] with z hz
        intro _ _ _ _ _ _ g
        exact absurd (g j) (not_le.2 (hz _))
    · push Not at c2
      obtain ⟨j, hj⟩ := c2
      have t1 : Filter.Tendsto (fun z : ℝ × ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) => (z.1, z.2.1)) (nhds (0, (x0, y0))) (nhds (0, x0)) :=
        (by fun_prop : Continuous (fun z : ℝ × ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) => (z.1, z.2.1))).tendsto' _ _ rfl
      filter_upwards [t1.eventually (GG_lt h k x0 i j hj)] with z hz
      intro _ _ _ _ _ g _
      exact absurd (g j) (not_le.2 (hz _)))
  have key2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), _ := key.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := (key2.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  refine ⟨max (lam n - t^3) 0, le_max_right _ _, max_lt (by have := pow_pos ht0 3; linarith) L0, fun x => GG h k (ps x) t x, ?_⟩
  intro x y hx0 hx1 hy0 hy1 i g1 g2
  have := ht (x, y) ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ i ht0 hx0 hx1 hy0 hy1 g1 g2
  have h2 := le_max_left (lam n - t^3) 0
  linarith

end Prove2MeSimplexCover.Proof_improve_ball_cover

open Prove2MeSimplexCover.Proof_improve_ball_cover

theorem Prove2MeSimplexCover.improve_ball_cover (n : ℕ) (hn : 5 ≤ n) :
    ∃ d : ℝ, 0 ≤ d ∧ d < benchmark n ∧
      ∃ C : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin n)),
        (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 → ∃ i, x ∈ C i) ∧
        ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ d := by
  obtain ⟨Λ, h0, h1, G, hG⟩ := core n hn
  refine ⟨Real.sqrt (2 + 2 * Λ), Real.sqrt_nonneg _, ?_, final_geom n Λ h0 G hG⟩
  have h2 : benchmark n = Real.sqrt (2 + 2 * lam n) := rfl
  rw [h2]
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
