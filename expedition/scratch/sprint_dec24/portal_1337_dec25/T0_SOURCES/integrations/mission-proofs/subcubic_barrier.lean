-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeStableDominationThreshold.Proof_subcubic_barrier.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeStableDominationThreshold

open Prove2MeStableDominationThreshold

open scoped BigOperators

namespace Prove2MeStableDominationThreshold.Proof_subcubic_barrier

def pN {m : ℕ} (σ π : Equiv.Perm (Fin m)) (β : Bool) (x : Fin m × Fin 15) : List (Fin m × Fin 15) :=
  match x.2 with
  | 0 => [(x.1,11),(x.1,1),(π.symm x.1,13)]
  | 1 => [(x.1,0),(x.1,2),(x.1,12)]
  | 2 => [(x.1,1),(x.1,3)]
  | 3 => [(x.1,2),(x.1,4),(σ.symm x.1,12)]
  | 4 => [(x.1,3),(x.1,5),(x.1,13)]
  | 5 => [(x.1,4),(x.1,6)]
  | 6 => if β then [(x.1,5),(x.1,7)] else [(x.1,5),(x.1,7),(x.1,14)]
  | 7 => if β then [(x.1,6),(x.1,8),(x.1,14)] else [(x.1,6),(x.1,8)]
  | 8 => [(x.1,7),(x.1,9)]
  | 9 => [(x.1,8),(x.1,10)]
  | 10 => [(x.1,9),(x.1,11)]
  | 11 => [(x.1,10),(x.1,0)]
  | 12 => [(x.1,1),(σ x.1,3)]
  | 13 => [(x.1,4),(π x.1,0)]
  | 14 => if β then [(x.1,7)] else [(x.1,6)]

theorem pN_symm {m : ℕ} (σ π : Equiv.Perm (Fin m)) (β : Bool) (x : Fin m × Fin 15) :
    ∀ y ∈ pN σ π β x, x ∈ pN σ π β y := by
  obtain ⟨i, r⟩ := x
  cases β <;> fin_cases r <;> simp [pN]

def pC (β : Bool) (r : Fin 15) : Bool :=
  match r with
  | 0 => true | 1 => false | 2 => true | 3 => false | 4 => true | 5 => false
  | 6 => true | 7 => false | 8 => true | 9 => false | 10 => true | 11 => false
  | 12 => true | 13 => false | 14 => β

theorem pN_color {m : ℕ} (σ π : Equiv.Perm (Fin m)) (β : Bool) (x : Fin m × Fin 15) :
    ∀ y ∈ pN σ π β x, pC β x.2 ≠ pC β y.2 := by
  obtain ⟨i, r⟩ := x
  cases β <;> fin_cases r <;> simp [pN, pC]

theorem pN_len {m : ℕ} (σ π : Equiv.Perm (Fin m)) (β : Bool) (x : Fin m × Fin 15) :
    (pN σ π β x).length ≤ 3 := by
  obtain ⟨i, r⟩ := x
  cases β <;> fin_cases r <;> simp [pN]

def pH {m : ℕ} (σ π : Equiv.Perm (Fin m)) (β : Bool) : SimpleGraph (Fin m × Fin 15) where
  Adj x y := y ∈ pN σ π β x
  symm := ⟨fun x y h => pN_symm σ π β x y h⟩
  loopless := ⟨fun x h => pN_color σ π β x x h rfl⟩

def pT (β : Bool) (r : Fin 15) : Bool :=
  if β then (r = 1 ∨ r = 4 ∨ r = 7 ∨ r = 10) else (r = 0 ∨ r = 3 ∨ r = 6 ∨ r = 9)

theorem pT_dom {m : ℕ} (σ π : Equiv.Perm (Fin m)) (β : Bool) (x : Fin m × Fin 15) :
    pT β x.2 = true ∨ ∃ y ∈ pN σ π β x, pT β y.2 = true := by
  obtain ⟨i, r⟩ := x
  cases β <;> fin_cases r <;> simp [pN, pT]

open Finset in
theorem few_sets (m k t : ℕ) (hk : k ≤ m) :
    ((univ : Finset (Finset (Fin m))).filter (fun X => X.card ≤ k)).card * (t+1)^(m-k) ≤ (t+2)^m := by
  have h := Finset.sum_pow_mul_eq_add_pow (1:ℕ) (t+1) (univ : Finset (Fin m))
  rw [card_univ, Fintype.card_fin, powerset_univ] at h
  have h2 : (1 + (t+1)) = t+2 := by ring
  rw [h2] at h
  rw [← h, ← smul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum (fun X hX => ?_)) (sum_le_sum_of_subset (filter_subset _ _))
  rw [one_pow, one_mul]
  exact Nat.pow_le_pow_right (by omega) (by have := (mem_filter.1 hX).2; omega)

open Finset in
theorem perm_count {m : ℕ} (A B : Finset (Fin m)) (hAB : A.card = B.card) :
    ((univ : Finset (Equiv.Perm (Fin m))).filter (fun σ : Equiv.Perm (Fin m) => A.image σ = B)).card * m.choose A.card
      = m.factorial := by
  have key : ∀ B' ∈ powersetCard A.card (univ : Finset (Fin m)),
      ((univ : Finset (Equiv.Perm (Fin m))).filter (fun σ : Equiv.Perm (Fin m) => A.image σ = B')).card =
      ((univ : Finset (Equiv.Perm (Fin m))).filter (fun σ : Equiv.Perm (Fin m) => A.image σ = B)).card := by
    intro B' hB'
    have hc : B'.card = B.card := by rw [← hAB]; exact (mem_powersetCard.1 hB').2
    obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin m), B'.image τ = B := by
      have e : {x // x ∈ B'} ≃ {x // x ∈ B} := Finset.equivOfCardEq hc
      refine ⟨e.extendSubtype, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        exact e.extendSubtype_mem x hx
      · rw [card_image_of_injective _ (Equiv.injective _), hc]
    apply card_bij (fun σ _ => τ * σ)
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [← hτ, ← hσ, image_image]; rfl
    · intro a _ b _ h; exact mul_left_cancel h
    · intro ρ hρ
      refine ⟨τ⁻¹ * ρ, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hρ ⊢
      apply Finset.image_injective τ.injective
      rw [hτ, image_image, ← hρ]
      congr 1
      ext x; simp
  have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin m))))
    (f := fun σ : Equiv.Perm (Fin m) => A.image σ) (t := powersetCard A.card univ) (by
      intro σ _
      simp [mem_powersetCard, card_image_of_injective _ (Equiv.injective σ)])
  rw [sum_congr rfl key, sum_const, card_powersetCard, card_univ, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul] at h1
  rw [h1, mul_comm]

open Finset in
theorem choose_big (m a c : ℕ) (h1 : c ≤ a) (h2 : a + c ≤ m) : 2^c ≤ m.choose a := by
  have aux : ∀ a m : ℕ, 2*a ≤ m → 2^a ≤ m.choose a := by
    intro a m h
    refine le_trans ?_ (Nat.choose_le_choose a h)
    have h3 : ∀ a : ℕ, 2^a ≤ Nat.centralBinom a := by
      intro a
      induction a with
      | zero => simp
      | succ n ih =>
        have := Nat.succ_mul_centralBinom_succ n
        rw [pow_succ]
        by_contra hc
        push Not at hc
        nlinarith
    exact h3 a
  rcases le_total (2*a) m with h | h
  · exact le_trans (Nat.pow_le_pow_right (by norm_num) h1) (aux a m h)
  · rw [← Nat.choose_symm (by omega : a ≤ m)]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (aux (m-a) m (by omega))

def leav {m : ℕ} (σ : Equiv.Perm (Fin m)) (A : Finset (Fin m)) : ℕ :=
  (A.filter (fun i => σ i ∉ A)).card

open Finset in
theorem bad_count {m : ℕ} (b : ℕ) (A : Finset (Fin m)) :
    ((univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => leav σ A ≤ b)).card * m.choose A.card
      ≤ ((univ : Finset (Finset (Fin m))).filter (fun X => X.card ≤ 2*b)).card * m.factorial := by
  have hsub : (univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => leav σ A ≤ b) ⊆
      ((univ : Finset (Finset (Fin m))).filter (fun X => X.card ≤ 2*b)).biUnion
        (fun X => (univ : Finset (Equiv.Perm (Fin m))).filter
          (fun σ : Equiv.Perm (Fin m) => A.image σ = symmDiff A X)) := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hσ ⊢
    refine ⟨symmDiff A (A.image σ), ?_, by simp⟩
    have hc : (A.image σ).card = A.card := card_image_of_injective _ σ.injective
    have h1 : (A.image σ \ A).card ≤ b := by
      refine le_trans ?_ hσ
      refine le_trans (card_le_card ?_) (card_image_le (f := σ))
      intro y hy
      obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy1
      exact mem_image_of_mem _ (mem_filter.2 ⟨hx, hy2⟩)
    have h2 : (A \ A.image σ).card = (A.image σ \ A).card := card_sdiff_comm hc.symm
    have h3 : (symmDiff A (A.image σ)).card ≤ (A \ A.image σ).card + (A.image σ \ A).card := by
      rw [symmDiff_def]; exact card_union_le _ _
    omega
  refine le_trans (Nat.mul_le_mul_right _ (le_trans (card_le_card hsub) card_biUnion_le)) ?_
  rw [sum_mul]
  refine le_trans (sum_le_card_nsmul _ _ m.factorial ?_) (by rw [smul_eq_mul])
  intro X _
  by_cases h : A.card = (symmDiff A X).card
  · exact (perm_count A _ h).le
  · rw [filter_eq_empty_iff.2]
    · simp
    · intro σ _ h'
      apply h
      rw [← h', card_image_of_injective _ σ.injective]

theorem num_bound : 301 * 101^600 < 2^100 * 100^596 := by
  have h1 : (301:ℕ) * ((101^10)^10)^6 < 2^100 * (((100^10)^10)^5 * (100^48)^2) := by norm_num
  calc _ = (301:ℕ) * ((101^10)^10)^6 := by rw [← pow_mul, ← pow_mul]
    _ < _ := h1
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]

open Finset in
theorem exists_expander (b : ℕ) (hb : 0 < b) : ∃ σ π : Equiv.Perm (Fin (300*b)),
    ∀ A : Finset (Fin (300*b)), 100*b ≤ A.card → A.card ≤ 200*b → b < leav σ A ∨ b < leav π A := by
  by_contra hcon
  push Not at hcon
  set m := 300*b with hm
  set V := ((univ : Finset (Finset (Fin m))).filter (fun X => X.card ≤ 2*b)).card with hV
  let N : Finset (Fin m) → Finset (Equiv.Perm (Fin m)) := fun A => univ.filter (fun σ => leav σ A ≤ b)
  let R : Finset (Finset (Fin m)) := univ.filter (fun A => 100*b ≤ A.card ∧ A.card ≤ 200*b)
  have hcov : (univ : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin m))) ⊆ R.biUnion (fun A => N A ×ˢ N A) := by
    rintro ⟨σ, π⟩ _
    obtain ⟨A, h1, h2, h3, h4⟩ := hcon σ π
    simp only [mem_biUnion, mem_product, R, N, mem_filter, mem_univ, true_and]
    exact ⟨A, ⟨h1, h2⟩, h3, h4⟩
  have h1 := le_trans (card_le_card hcov) card_biUnion_le
  rw [card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at h1
  have hfac : (0:ℚ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h2 : ∀ A ∈ R, (((N A ×ˢ N A).card : ℕ) : ℚ) ≤ (V^2 * (m.factorial:ℚ)^2 / 2^(100*b)) * (1 / (m.choose A.card : ℚ)) := by
    intro A hA
    simp only [R, mem_filter, mem_univ, true_and] at hA
    have hc : (2:ℚ)^(100*b) ≤ m.choose A.card := by
      exact_mod_cast choose_big m A.card (100*b) hA.1 (by omega)
    have hp : (0:ℚ) < 2^(100*b) := by positivity
    have hb1 : ((N A).card : ℚ) * m.choose A.card ≤ V * m.factorial := by
      exact_mod_cast bad_count b A
    have hcp : (0:ℚ) < m.choose A.card := lt_of_lt_of_le hp hc
    rw [card_product, div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
    push_cast
    calc ((N A).card : ℚ) * (N A).card * (2^(100*b) * m.choose A.card)
        ≤ ((N A).card : ℚ) * (N A).card * (m.choose A.card * m.choose A.card) := by gcongr
      _ = (((N A).card : ℚ) * m.choose A.card)^2 := by ring
      _ ≤ (V * m.factorial)^2 := by gcongr
      _ = _ := by ring
  have h3 : ∑ A : Finset (Fin m), (1 / (m.choose A.card : ℚ)) = m + 1 := by
    have := Finset.sum_powerset_apply_card (x := (univ : Finset (Fin m))) (fun k => (1 / (m.choose k : ℚ)))
    rw [powerset_univ, card_univ, Fintype.card_fin] at this
    rw [this]
    rw [sum_congr rfl (g := fun _ => (1:ℚ))]
    · simp
    · intro k hk
      have : (0:ℚ) < m.choose k := by exact_mod_cast Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hk)
      rw [nsmul_eq_mul]; field_simp
  have h4 : ((m.factorial : ℚ))^2 ≤ (V^2 * (m.factorial:ℚ)^2 / 2^(100*b)) * (m+1) := by
    rw [← h3, mul_sum]
    calc ((m.factorial : ℚ))^2 = ((m.factorial * m.factorial : ℕ) : ℚ) := by push_cast; ring
      _ ≤ ((∑ A ∈ R, (N A ×ˢ N A).card : ℕ) : ℚ) := by exact_mod_cast h1
      _ = ∑ A ∈ R, (((N A ×ˢ N A).card : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ _ := le_trans (sum_le_sum h2) (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity))
  have h5 : (2:ℚ)^(100*b) ≤ V^2 * (m+1) := by
    have hp : (0:ℚ) < 2^(100*b) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hp] at h4
    have : (m.factorial:ℚ)^2 * 2^(100*b) ≤ (m.factorial:ℚ)^2 * (V^2*(m+1)) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h6 : 2^(100*b) ≤ V^2 * (m+1) := by exact_mod_cast h5
  have h7 : V * 100^(298*b) ≤ 101^(300*b) := by
    have := few_sets m (2*b) 99 (by omega)
    rw [show m - 2*b = 298*b by omega] at this
    exact this
  have h8 : m + 1 ≤ 301^b := by
    have h := one_add_mul_le_pow (R := ℤ) (a := 300) (by norm_num) b
    norm_num at h
    have h' : 1 + b * 300 ≤ 301^b := by exact_mod_cast h
    omega
  have h9 : (2^100 * 100^596)^b ≤ (301 * 101^600)^b := by
    calc (2^100 * 100^596)^b = 2^(100*b) * (100^(298*b))^2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; congr 2; ring
      _ ≤ (V^2 * 301^b) * (100^(298*b))^2 := by
          exact Nat.mul_le_mul_right _ (le_trans h6 (Nat.mul_le_mul_left _ h8))
      _ = 301^b * (V * 100^(298*b))^2 := by ring
      _ ≤ 301^b * (101^(300*b))^2 := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
  exact absurd h9 (not_le.2 (Nat.pow_lt_pow_left num_bound (by omega)))

theorem sum15 (f : Fin 15 → ℕ) : ∑ r, f r = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
  simp only [Fin.sum_univ_castSucc, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  rfl

def ind {α : Type} [DecidableEq α] (D : Finset α) (x : α) : ℕ := if x ∈ D then 1 else 0

theorem ind_one {α : Type} [DecidableEq α] (D : Finset α) (x : α) : x ∈ D ↔ ind D x = 1 := by
  unfold ind; split_ifs <;> simp_all

theorem local_gadget (β : Bool) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 p s c d u : ℕ)
    (h0 : 1 ≤ d0 + (d11 + d1 + p)) (h1 : 1 ≤ d1 + (d0 + d2 + c)) (h2 : 1 ≤ d2 + (d1 + d3))
    (h3 : 1 ≤ d3 + (d2 + d4 + s)) (h4 : 1 ≤ d4 + (d3 + d5 + d)) (h5 : 1 ≤ d5 + (d4 + d6))
    (h6 : 1 ≤ d6 + (d5 + d7 + (if β then 0 else u))) (h7 : 1 ≤ d7 + (d6 + d8 + (if β then u else 0)))
    (h8 : 1 ≤ d8 + (d7 + d9)) (h9 : 1 ≤ d9 + (d8 + d10)) (h10 : 1 ≤ d10 + (d9 + d11)) (h11 : 1 ≤ d11 + (d10 + d0)) :
    8 ≤ 2*(d0+d1+d2+d3+d4+d5+d6+d7+d8+d9+d10+d11) + (p+s+c+d+u) ∧
    (2*(d0+d1+d2+d3+d4+d5+d6+d7+d8+d9+d10+d11) + (p+s+c+d+u) ≤ 8 →
      c = 0 ∧ d = 0 ∧ u = 0 ∧ d3 = d0 ∧ d6 = d0 ∧ d1 + d0 ≤ 1 ∧ d4 + d0 ≤ 1 ∧ d7 + d0 ≤ 1) := by
  have hsum : 12 ≤ 3*(d0+d1+d2+d3+d4+d5+d6+d7+d8+d9+d10+d11) + (p+s+c+d+u) := by
    cases β <;> simp at h6 h7 <;> omega
  refine ⟨by omega, fun h => ?_⟩
  have hy : p+s+c+d+u = 0 := by omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : p = 0 ∧ s = 0 ∧ c = 0 ∧ d = 0 ∧ u = 0 := by omega
  simp at h6 h7
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem core {m b : ℕ} (σ π : Equiv.Perm (Fin m)) (β : Bool) (t : ℕ) (D : Finset (Fin m × Fin 15))
    (hdom : ∀ x : Fin m × Fin 15, (x.2 ≠ 14 ∨ x.1.val < t) → x ∈ D ∨ ∃ y ∈ D, y ∈ pN σ π β x)
    (hc : 4*D.card ≤ 16*m+b) : ∃ Bad : Finset (Fin m), 2*Bad.card ≤ b ∧ ∀ i, i ∉ Bad →
      (i,12) ∉ D ∧ (i,13) ∉ D ∧ (i,14) ∉ D ∧ ((i,3) ∈ D ↔ (i,0) ∈ D) ∧ ((i,6) ∈ D ↔ (i,0) ∈ D) ∧
      ((i,1) ∈ D → (i,0) ∉ D) ∧ ((i,4) ∈ D → (i,0) ∉ D) ∧ ((i,7) ∈ D → (i,0) ∉ D) := by
  have hd : ∀ x : Fin m × Fin 15, (x.2 ≠ 14 ∨ x.1.val < t) → 1 ≤ ind D x + ((pN σ π β x).map (ind D)).sum := by
    intro x hx
    rcases hdom x hx with h | ⟨y, hy, hy'⟩
    · rw [ind_one] at h; omega
    · rw [ind_one] at hy
      have : ind D y ≤ ((pN σ π β x).map (ind D)).sum := List.single_le_sum (by simp) _ (List.mem_map_of_mem hy')
      omega
  let X : Fin m → ℕ := fun i => ind D (i,0) + ind D (i,1) + ind D (i,2) + ind D (i,3) + ind D (i,4) + ind D (i,5)
    + ind D (i,6) + ind D (i,7) + ind D (i,8) + ind D (i,9) + ind D (i,10) + ind D (i,11)
  let W : Fin m → ℕ := fun i => 2 * X i + (ind D (π.symm i,13) + ind D (σ.symm i,12) + ind D (i,12) + ind D (i,13) + ind D (i,14))
  have hcard : D.card = ∑ i, (X i + ind D (i,12) + ind D (i,13) + ind D (i,14)) := by
    have : D.card = ∑ x, ind D x := by simp [ind]
    rw [this, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => sum15 _)
  have hW : ∑ i, W i ≤ 2 * D.card := by
    have e1 : ∑ i, ind D (π.symm i,13) = ∑ i, ind D (i,13) := Equiv.sum_comp π.symm (fun i => ind D (i,13))
    have e2 : ∑ i, ind D (σ.symm i,12) = ∑ i, ind D (i,12) := Equiv.sum_comp σ.symm (fun i => ind D (i,12))
    rw [hcard]
    simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2]
    omega
  have hloc : ∀ i, 8 ≤ W i ∧ (W i ≤ 8 → ind D (i,12) = 0 ∧ ind D (i,13) = 0 ∧ ind D (i,14) = 0 ∧
      ind D (i,3) = ind D (i,0) ∧ ind D (i,6) = ind D (i,0) ∧ ind D (i,1) + ind D (i,0) ≤ 1 ∧
      ind D (i,4) + ind D (i,0) ≤ 1 ∧ ind D (i,7) + ind D (i,0) ≤ 1) := by
    intro i
    have H : ∀ r : Fin 15, r ≠ 14 → _ := fun r hr => hd (i,r) (Or.inl hr)
    apply local_gadget β
    · simpa [pN, add_assoc] using H 0 (by decide)
    · simpa [pN, add_assoc] using H 1 (by decide)
    · simpa [pN, add_assoc] using H 2 (by decide)
    · simpa [pN, add_assoc] using H 3 (by decide)
    · simpa [pN, add_assoc] using H 4 (by decide)
    · simpa [pN, add_assoc] using H 5 (by decide)
    · have := H 6 (by decide)
      cases β <;> simpa [pN, add_assoc] using this
    · have := H 7 (by decide)
      cases β <;> simpa [pN, add_assoc] using this
    · simpa [pN, add_assoc] using H 8 (by decide)
    · simpa [pN, add_assoc] using H 9 (by decide)
    · simpa [pN, add_assoc] using H 10 (by decide)
    · simpa [pN, add_assoc] using H 11 (by decide)
  refine ⟨Finset.univ.filter (fun i => ¬ W i ≤ 8), ?_, ?_⟩
  · have : ∑ i : Fin m, (8 + if ¬ W i ≤ 8 then 1 else 0) ≤ ∑ i, W i := by
      apply Finset.sum_le_sum
      intro i _
      have := (hloc i).1
      split_ifs <;> omega
    rw [Finset.sum_add_distrib, ← Finset.card_filter] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  · intro i hi
    have hi' : W i ≤ 8 := by simpa using hi
    have := (hloc i).2 hi'
    simp only [ind_one]
    omega

theorem core_leav {m b : ℕ} (σ π : Equiv.Perm (Fin m)) (β : Bool) (t : ℕ) (D : Finset (Fin m × Fin 15))
    (hdom : ∀ x : Fin m × Fin 15, (x.2 ≠ 14 ∨ x.1.val < t) → x ∈ D ∨ ∃ y ∈ D, y ∈ pN σ π β x)
    (hc : 4*D.card ≤ 16*m+b) (A : Finset (Fin m)) (hA : ∀ i, i ∈ A ↔ (i,0) ∈ D) :
    leav σ A ≤ b ∧ leav π A ≤ b ∧ (t = m → β = false → m ≤ A.card + b) ∧ (t = m → β = true → A.card ≤ b) := by
  obtain ⟨Bad, hB, hg⟩ := core σ π β t D hdom hc
  have gen : ∀ ρ : Equiv.Perm (Fin m), (∀ i, i ∉ Bad → ρ i ∉ Bad → i ∈ A → ρ i ∈ A) → leav ρ A ≤ b := by
    intro ρ h
    have : A.filter (fun i => ρ i ∉ A) ⊆ Bad ∪ Bad.image ρ.symm := by
      intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      by_contra hn
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hn
      exact h2 (h i hn.1 (fun h' => hn.2 _ h' (by simp)) h1)
    have h1 := Finset.card_le_card this
    have h2 := Finset.card_union_le Bad (Bad.image ρ.symm)
    have h3 := Finset.card_image_le (s := Bad) (f := ρ.symm)
    unfold leav
    omega
  refine ⟨gen σ ?_, gen π ?_, ?_, ?_⟩
  · intro i hi hj hiA
    rw [hA] at hiA ⊢
    have g1 := hg i hi
    have g2 := hg _ hj
    have := hdom (i,12) (Or.inl (by simp))
    simp [pN] at this
    aesop
  · intro i hi hj hiA
    rw [hA] at hiA ⊢
    have g1 := hg i hi
    have g2 := hg _ hj
    have := hdom (i,13) (Or.inl (by simp))
    simp [pN] at this
    aesop
  · rintro rfl rfl
    have : (Finset.univ : Finset (Fin t)) ⊆ A ∪ Bad := by
      intro i _
      by_contra hn
      simp only [Finset.mem_union, not_or, hA] at hn
      have g1 := hg i hn.2
      have := hdom (i,14) (Or.inr i.2)
      simp [pN] at this
      aesop
    have h1 := Finset.card_le_card this
    have h2 := Finset.card_union_le A Bad
    simp at h1
    omega
  · rintro rfl rfl
    have : A ⊆ Bad := by
      intro i hi
      by_contra hn
      rw [hA] at hi
      have g1 := hg i hn
      have := hdom (i,14) (Or.inr i.2)
      simp [pN] at this
      aesop
    have h1 := Finset.card_le_card this
    omega

def pe (m : ℕ) (hm : 0 < m) (v : ℕ) : Fin m × Fin 15 :=
  if v < 14*m then (⟨v/14 % m, Nat.mod_lt _ hm⟩, ⟨v%14, by omega⟩) else (⟨(v-14*m)%m, Nat.mod_lt _ hm⟩, 14)

theorem pe_inj (m : ℕ) (hm : 0 < m) (v w : ℕ) (hv : v < 15*m) (hw : w < 15*m) (h : pe m hm v = pe m hm w) : v = w := by
  unfold pe at h
  split_ifs at h with h1 h2 h2
  · simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · have := congrArg (fun x => x.2.val) h
    simp at this; omega
  · have := congrArg (fun x => x.2.val) h
    simp at this; omega
  · simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem pe_surj (m : ℕ) (hm : 0 < m) (t : ℕ) (x : Fin m × Fin 15) (hx : x.2 ≠ 14 ∨ x.1.val < t) :
    ∃ v < 14*m+t, pe m hm v = x := by
  obtain ⟨⟨i, hi⟩, ⟨r, hr⟩⟩ := x
  by_cases h : r = 14
  · subst h
    have hx' : i < t := by
      rcases hx with h | h
      · exact absurd rfl h
      · exact h
    refine ⟨14*m+i, by omega, ?_⟩
    unfold pe
    rw [if_neg (by omega)]
    simp only [Prod.mk.injEq, Fin.mk.injEq]
    refine ⟨?_, rfl⟩
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · refine ⟨14*i+r, by omega, ?_⟩
    unfold pe
    rw [if_pos (by omega)]
    simp only [Prod.mk.injEq, Fin.mk.injEq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

def pG {m : ℕ} (hm : 0 < m) (σ π : Equiv.Perm (Fin m)) (β : Bool) (n : ℕ) : SimpleGraph (Fin n) :=
  (pH σ π β).comap (fun v : Fin n => pe m hm v.val)

theorem pG_deg {m : ℕ} (hm : 0 < m) (σ π : Equiv.Perm (Fin m)) (β : Bool) (n : ℕ) (hn : n ≤ 15*m) :
    BoundedDegree (pG hm σ π β n) 3 := by
  intro v
  refine le_trans ?_ (le_trans (List.toFinset_card_le _) (pN_len σ π β (pe m hm v.val)))
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun w : Fin n => pe m hm w.val)
  · intro w hw
    simp only [List.coe_toFinset]
    exact hw
  · intro a _ c _ h
    exact Fin.ext (pe_inj m hm _ _ (by omega) (by omega) h)

theorem pG_bip {m : ℕ} (hm : 0 < m) (σ π : Equiv.Perm (Fin m)) (β : Bool) (n : ℕ) :
    (pG hm σ π β n).IsBipartite := by
  have C : (pG hm σ π β n).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun v => pC β (pe m hm v.val).2) (fun {v w} h => pN_color σ π β _ _ h)
  exact C.colorable

theorem pG_opt {m : ℕ} (hm : 0 < m) (σ π : Equiv.Perm (Fin m)) (β : Bool) (t : ℕ) (ht : t ≤ m) :
    optimum (pG hm σ π β (14*m+t)) ≤ 4*m := by
  let D : Finset (Fin (14*m+t)) := Finset.univ.filter (fun v => pT β (pe m hm v.val).2 = true)
  have h1 : optimum (pG hm σ π β (14*m+t)) ≤ D.card := by
    apply Nat.sInf_le
    refine ⟨D, ?_, rfl⟩
    intro v
    rcases pT_dom σ π β (pe m hm v.val) with h | ⟨y, hy, hy'⟩
    · left; simpa [D] using h
    · right
      have : y.2 ≠ 14 := by
        intro h; rw [h] at hy'; revert hy'; cases β <;> decide
      obtain ⟨w, hw, rfl⟩ := pe_surj m hm t y (Or.inl this)
      exact ⟨⟨w, hw⟩, by simpa [D] using hy', hy⟩
  refine le_trans h1 ?_
  have h2 : D.card ≤ ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ.filter (fun r => pT β r = true))).card := by
    apply Finset.card_le_card_of_injOn (fun w => pe m hm w.val)
    · intro w hw
      simpa [D] using hw
    · intro a _ c _ h
      exact Fin.ext (pe_inj m hm _ _ (by omega) (by omega) h)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (Finset.univ.filter (fun r => pT β r = true)).card = 4 := by cases β <;> decide
  rw [h3] at h2
  omega

theorem pG_zero {m : ℕ} (hm : 0 < m) (σ π : Equiv.Perm (Fin m)) :
    pG hm σ π true (14*m) = pG hm σ π false (14*m) := by
  ext v w
  have key : ∀ x y : Fin m × Fin 15, x.2 ≠ 14 → y.2 ≠ 14 → (y ∈ pN σ π true x ↔ y ∈ pN σ π false x) := by
    rintro ⟨i, r⟩ ⟨j, s⟩ hx hy
    fin_cases r <;> simp_all [pN]
  have h14 : ∀ v : Fin (14*m), (pe m hm v.val).2 ≠ 14 := by
    intro v h
    have := congrArg Fin.val h
    simp [pe] at this
    omega
  exact key _ _ (h14 v) (h14 w)

def pA {m : ℕ} (hm : 0 < m) {n : ℕ} (D : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => ∃ v ∈ D, pe m hm v.val = (i,0))

theorem pA_rec {m : ℕ} (hm : 0 < m) (S : Strategy) {n : ℕ} (G : SimpleGraph (Fin (n+1))) :
    (pA hm (S n (previous G))).card ≤ (pA hm (S (n+1) G)).card + recourse S G ∧
    (pA hm (S (n+1) G)).card ≤ (pA hm (S n (previous G))).card + recourse S G := by
  have h1 : pA hm (S n (previous G)) ⊆ pA hm (S (n+1) G) ∪
      (Prove2MeStableDominationThreshold.lift (S n (previous G)) \ S (n+1) G).image (fun v => (pe m hm v.val).1) := by
    intro i hi
    simp only [pA, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨v, hv, hv'⟩ := hi
    by_cases h : v.castSucc ∈ S (n+1) G
    · apply Finset.mem_union_left
      simp only [pA, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, h, hv'⟩
    · apply Finset.mem_union_right
      refine Finset.mem_image.2 ⟨v.castSucc, Finset.mem_sdiff.2 ⟨?_, h⟩, ?_⟩
      · exact Finset.mem_map.2 ⟨v, hv, rfl⟩
      · simp [hv']
  have h2 : pA hm (S (n+1) G) ⊆ pA hm (S n (previous G)) ∪
      (S (n+1) G \ Prove2MeStableDominationThreshold.lift (S n (previous G))).image (fun v => (pe m hm v.val).1) := by
    intro i hi
    simp only [pA, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨v, hv, hv'⟩ := hi
    by_cases h : v ∈ Prove2MeStableDominationThreshold.lift (S n (previous G))
    · apply Finset.mem_union_left
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 h
      simp only [pA, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨w, hw, hv'⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.2 ⟨v, Finset.mem_sdiff.2 ⟨hv, h⟩, by simp [hv']⟩
  have c1 := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
  have c2 := le_trans (Finset.card_le_card h2) (Finset.card_union_le _ _)
  have d1 := Finset.card_image_le (s := Prove2MeStableDominationThreshold.lift (S n (previous G)) \ S (n+1) G) (f := fun v => (pe m hm v.val).1)
  have d2 := Finset.card_image_le (s := S (n+1) G \ Prove2MeStableDominationThreshold.lift (S n (previous G))) (f := fun v => (pe m hm v.val).1)
  have hr : recourse S G = (Prove2MeStableDominationThreshold.lift (S n (previous G)) \ S (n+1) G).card + (S (n+1) G \ Prove2MeStableDominationThreshold.lift (S n (previous G))).card := rfl
  omega

theorem main_step (S : Strategy) (hS : ∀ n (G : SimpleGraph (Fin n)), BoundedDegree G 3 → G.IsBipartite →
        Dominates G (S n G) ∧ ((S n G).card : ℝ) ≤ (1+1/4800)*optimum G)
    {b m : ℕ} (hmb : m = 300*b) (hm : 0 < m) (σ π : Equiv.Perm (Fin m))
    (hex : ∀ A : Finset (Fin m), 100*b ≤ A.card → A.card ≤ 200*b → b < leav σ A ∨ b < leav π A)
    (β : Bool) (t : ℕ) (ht : t ≤ m) (A : Finset (Fin m))
    (hAd : A = pA hm (S (14*m+t) (pG hm σ π β (14*m+t)))) :
    (A.card < 100*b ∨ 200*b < A.card) ∧ (t = m → β = false → 200*b < A.card) ∧
    (t = m → β = true → A.card < 100*b) := by
  set G := pG hm σ π β (14*m+t) with hG
  obtain ⟨h1, h2⟩ := hS _ G (pG_deg hm σ π β _ (by omega)) (pG_bip hm σ π β _)
  have h3 : optimum G ≤ 4*m := pG_opt hm σ π β t ht
  have h4 : 4*(S _ G).card ≤ 16*m+b := by
    have h3' : (optimum G : ℝ) ≤ 4*m := by exact_mod_cast h3
    have hm' : (m:ℝ) = 300*b := by rw [hmb]; push_cast; ring
    have : (4:ℝ)*(S _ G).card ≤ 16*m+b := by nlinarith
    exact_mod_cast this
  let D : Finset (Fin m × Fin 15) := (S _ G).image (fun v => pe m hm v.val)
  have hD : 4*D.card ≤ 16*m+b := by
    have : D.card ≤ (S _ G).card := Finset.card_image_le
    omega
  have hdom : ∀ x : Fin m × Fin 15, (x.2 ≠ 14 ∨ x.1.val < t) → x ∈ D ∨ ∃ y ∈ D, y ∈ pN σ π β x := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := pe_surj m hm t x hx
    rcases h1 ⟨v, hv⟩ with h | ⟨u, hu, hu'⟩
    · left; exact Finset.mem_image.2 ⟨_, h, rfl⟩
    · right; exact ⟨_, Finset.mem_image.2 ⟨u, hu, rfl⟩, hu'⟩
  have hA : ∀ i, i ∈ A ↔ (i,0) ∈ D := by
    intro i
    rw [hAd]
    simp only [pA, D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  obtain ⟨g1, g2, g3, g4⟩ := core_leav σ π β t D hdom hD A hA
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    push Not at hn
    rcases hex A hn.1 hn.2 with h | h <;> omega
  · intro e1 e2; have := g3 e1 e2; omega
  · intro e1 e2; have := g4 e1 e2; omega

end Prove2MeStableDominationThreshold.Proof_subcubic_barrier

open Prove2MeStableDominationThreshold.Proof_subcubic_barrier

theorem Prove2MeStableDominationThreshold.subcubic_barrier :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ S : Strategy,
      (∀ n (G : SimpleGraph (Fin n)), BoundedDegree G 3 → G.IsBipartite →
        Dominates G (S n G) ∧ ((S n G).card : ℝ) ≤ (1+ε)*optimum G) →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n+1 ∧ ∃ G : SimpleGraph (Fin (n+1)),
        BoundedDegree G 3 ∧ G.IsBipartite ∧ c*((n+1 : ℕ) : ℝ) ≤ (recourse S G : ℝ) := by
  refine ⟨1/4800, 1/45, by norm_num, by norm_num, ?_⟩
  intro S hS N
  obtain ⟨b, hb, hbN⟩ : ∃ b : ℕ, 0 < b ∧ N ≤ b := ⟨N+1, by omega, by omega⟩
  have hm : 0 < 300*b := by omega
  obtain ⟨σ, π, hex⟩ := exists_expander b hb
  let a : Bool → ℕ → ℕ := fun β t => (pA hm (S (14*(300*b)+t) (pG hm σ π β (14*(300*b)+t)))).card
  have hstep : ∀ β t, t ≤ 300*b → (a β t < 100*b ∨ 200*b < a β t) ∧ (t = 300*b → β = false → 200*b < a β t) ∧
    (t = 300*b → β = true → a β t < 100*b) := fun β t ht => main_step S hS rfl hm σ π hex β t ht _ rfl
  have h0 : a true 0 = a false 0 := by
    show (pA hm (S (14*(300*b)) (pG hm σ π true (14*(300*b))))).card = (pA hm (S (14*(300*b)) (pG hm σ π false (14*(300*b))))).card
    rw [pG_zero]
  have hjump : ∃ β t, t < 300*b ∧ (a β t + 100*b ≤ a β (t+1) ∨ a β (t+1) + 100*b ≤ a β t) := by
    by_contra hn
    push Not at hn
    rcases (hstep true 0 (by omega)).1 with h | h
    · have : ∀ t, t ≤ 300*b → a false t < 100*b := by
        intro t
        induction t with
        | zero => intro _; omega
        | succ t ih =>
          intro ht
          have i1 := ih (by omega)
          have i2 := (hstep false (t+1) ht).1
          have i3 := hn false t (by omega)
          omega
      have i1 := this _ le_rfl
      have i2 := (hstep false _ le_rfl).2.1 rfl rfl
      omega
    · have : ∀ t, t ≤ 300*b → 200*b < a true t := by
        intro t
        induction t with
        | zero => intro _; omega
        | succ t ih =>
          intro ht
          have i1 := ih (by omega)
          have i2 := (hstep true (t+1) ht).1
          have i3 := hn true t (by omega)
          omega
      have i1 := this _ le_rfl
      have i2 := (hstep true _ le_rfl).2.2 rfl rfl
      omega
  obtain ⟨β, t, ht, hj⟩ := hjump
  refine ⟨14*(300*b)+t, by omega, pG hm σ π β (14*(300*b)+t+1), pG_deg hm σ π β _ (by omega), pG_bip hm σ π β _, ?_⟩
  have hr := pA_rec hm S (pG hm σ π β (14*(300*b)+t+1))
  have hr1 : (a β t) ≤ a β (t+1) + recourse S (pG hm σ π β (14*(300*b)+t+1)) := hr.1
  have hr2 : (a β (t+1)) ≤ a β t + recourse S (pG hm σ π β (14*(300*b)+t+1)) := hr.2
  have hfin : 14*(300*b)+t+1 ≤ 45 * recourse S (pG hm σ π β (14*(300*b)+t+1)) := by omega
  have hfin' : ((14*(300*b)+t+1 : ℕ) : ℝ) ≤ 45 * (recourse S (pG hm σ π β (14*(300*b)+t+1)) : ℝ) := by exact_mod_cast hfin
  linarith
