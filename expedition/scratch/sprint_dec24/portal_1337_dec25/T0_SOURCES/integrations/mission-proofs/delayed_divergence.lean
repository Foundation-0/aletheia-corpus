-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeBKSPackingCutoff.Proof_delayed_divergence.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeBKSPackingCutoff

open Prove2MeBKSPackingCutoff

open scoped BigOperators

namespace Prove2MeBKSPackingCutoff.Proof_delayed_divergence

def XExt {α : Type} [DecidableEq α] (R : α → α → Prop) (S : Finset α) : Set (α → ℕ) :=
  {f | (∀ u ∈ S, f u < S.card) ∧ (∀ u, u ∉ S → f u = 0) ∧ (∀ u ∈ S, ∀ v ∈ S, f u = f v → u = v) ∧
    ∀ u ∈ S, ∀ v ∈ S, R u v → f u < f v}

lemma xext_fin {α : Type} [DecidableEq α] [Fintype α] (R : α → α → Prop) (S : Finset α) :
    (XExt R S).Finite := by
  refine Set.Finite.subset (Set.Finite.pi' (fun _ : α => Set.finite_Iic S.card)) ?_
  intro f hf u
  by_cases hu : u ∈ S
  · exact (hf.1 u hu).le
  · simp [hf.2.1 u hu]

lemma xext_piece {α : Type} [DecidableEq α] [Fintype α] (R : α → α → Prop) (S : Finset α)
    (m : α) (hmS : m ∈ S) (hm : ∀ u ∈ S, ¬ R m u) :
    {f | f ∈ XExt R S ∧ f m = S.card - 1}.ncard = (XExt R (S.erase m)).ncard := by
  have hc : (S.erase m).card = S.card - 1 := Finset.card_erase_of_mem hmS
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨m, hmS⟩
  have himg : {f | f ∈ XExt R S ∧ f m = S.card - 1} =
      (fun g : α → ℕ => Function.update g m (S.card - 1)) '' XExt R (S.erase m) := by
    ext f
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      refine ⟨Function.update f m 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro u hu
        obtain ⟨hu1, hu2⟩ := Finset.mem_erase.mp hu
        rw [Function.update_of_ne hu1, hc]
        have := h1 u hu2
        have : f u ≠ S.card - 1 := fun h => hu1 (h3 u hu2 m hmS (h.trans h5.symm))
        omega
      · intro u hu
        by_cases hum : u = m
        · subst hum; simp
        · rw [Function.update_of_ne hum]
          exact h2 u (fun h => hu (Finset.mem_erase.mpr ⟨hum, h⟩))
      · intro u hu v hv
        obtain ⟨hu1, hu2⟩ := Finset.mem_erase.mp hu
        obtain ⟨hv1, hv2⟩ := Finset.mem_erase.mp hv
        rw [Function.update_of_ne hu1, Function.update_of_ne hv1]
        exact h3 u hu2 v hv2
      · intro u hu v hv
        obtain ⟨hu1, hu2⟩ := Finset.mem_erase.mp hu
        obtain ⟨hv1, hv2⟩ := Finset.mem_erase.mp hv
        rw [Function.update_of_ne hu1, Function.update_of_ne hv1]
        exact h4 u hu2 v hv2
      · simp [← h5]
    · rintro ⟨g, ⟨h1, h2, h3, h4⟩, rfl⟩
      have h1' : ∀ u ∈ S, u ≠ m → g u < S.card - 1 := fun u hu hum => by
        have := h1 u (Finset.mem_erase.mpr ⟨hum, hu⟩)
        omega
      refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp⟩
      · intro u hu
        by_cases hum : u = m
        · subst hum; simp only [Function.update_self]; omega
        · simp only [Function.update_of_ne hum]
          have := h1' u hu hum
          omega
      · intro u hu
        have hum : u ≠ m := fun h => hu (h ▸ hmS)
        simp only [Function.update_of_ne hum]
        exact h2 u (fun h => hu (Finset.mem_of_mem_erase h))
      · intro u hu v hv
        by_cases hum : u = m <;> by_cases hvm : v = m
        · intro _; rw [hum, hvm]
        · subst hum
          simp only [Function.update_of_ne hvm, Function.update_self]
          have := h1' v hv hvm
          intro h; omega
        · subst hvm
          simp only [Function.update_of_ne hum, Function.update_self]
          have := h1' u hu hum
          intro h; omega
        · simp only [Function.update_of_ne hum, Function.update_of_ne hvm]
          exact h3 u (Finset.mem_erase.mpr ⟨hum, hu⟩) v (Finset.mem_erase.mpr ⟨hvm, hv⟩)
      · intro u hu v hv hR
        by_cases hum : u = m
        · subst hum; exact absurd hR (hm v hv)
        · by_cases hvm : v = m
          · subst hvm
            simp only [Function.update_of_ne hum, Function.update_self]
            exact h1' u hu hum
          · simp only [Function.update_of_ne hum, Function.update_of_ne hvm]
            exact h4 u (Finset.mem_erase.mpr ⟨hum, hu⟩) v (Finset.mem_erase.mpr ⟨hvm, hv⟩) hR
  rw [himg]
  apply Set.InjOn.ncard_image
  intro g hg g' hg' h
  funext u
  by_cases hum : u = m
  · subst hum
    rw [hg.2.1 u (by simp), hg'.2.1 u (by simp)]
  · have := congrFun h u
    simpa [Function.update_of_ne hum] using this

open Classical in
lemma xext_step {α : Type} [DecidableEq α] [Fintype α] (R : α → α → Prop) (S : Finset α)
    (hS : S.Nonempty) :
    (XExt R S).ncard = ∑ m ∈ S.filter (fun m => ∀ u ∈ S, ¬ R m u), (XExt R (S.erase m)).ncard := by
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  have hU : XExt R S = ⋃ m ∈ (↑(S.filter (fun m => ∀ u ∈ S, ¬ R m u)) : Set α),
      {f | f ∈ XExt R S ∧ f m = S.card - 1} := by
    ext f
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hf
      have hsurj : ∃ m ∈ S, f m = S.card - 1 := by
        have := Finset.surj_on_of_inj_on_of_card_le (s := S) (t := Finset.range S.card)
          (fun u _ => f u) (fun u hu => Finset.mem_range.mpr (hf.1 u hu))
          (fun u v hu hv h => hf.2.2.1 u hu v hv h) (by simp) (S.card - 1)
          (Finset.mem_range.mpr (by omega))
        obtain ⟨m, hm, h⟩ := this
        exact ⟨m, hm, h.symm⟩
      obtain ⟨m, hm, h⟩ := hsurj
      refine ⟨m, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm, fun u hu hR => ?_⟩), hf, h⟩
      have h1 := hf.2.2.2 m hm u hu hR
      have h2 := hf.1 u hu
      omega
    · rintro ⟨m, _, hf, _⟩
      exact hf
  conv_lhs => rw [hU]
  rw [Set.Finite.ncard_biUnion (Finset.finite_toSet _), finsum_mem_coe_finset]
  · apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
    exact xext_piece R S m h1 h2
  · intro m _
    exact (xext_fin R S).subset (fun f hf => hf.1)
  · intro m hm m' hm' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro f ⟨hf, h1⟩ ⟨_, h2⟩
    exact hne (hf.2.2.1 m (Finset.mem_filter.mp hm).1 m' (Finset.mem_filter.mp hm').1
      (h1.trans h2.symm))

def xT : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _+1 => 0
  | p+1, q+1 => xT p (q+1) + if q ≤ p then xT (p+1) q else 0

lemma xT_zero (p : ℕ) : xT p 0 = 1 := by cases p <;> simp [xT]

lemma xT_gt (p : ℕ) : ∀ q, p < q → xT p q = 0 := by
  induction p with
  | zero => intro q hq; obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'; simp [xT]
  | succ p ih =>
    intro q hq
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    simp only [Nat.succ_eq_add_one, xT]
    rw [ih _ (by omega), if_neg (by omega)]

lemma xT_rec (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (h : q ≤ p) :
    xT p q = xT (p-1) q + xT p (q-1) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  simp only [Nat.succ_eq_add_one, xT, Nat.add_sub_cancel]
  rw [if_pos (by omega)]

lemma xT_choose (n : ℕ) : ∀ p q, p + q = n → q ≤ p →
    xT p (q+1) + (p+q+1).choose q = (p+q+1).choose (q+1) := by
  induction n with
  | zero =>
    intro p q h _
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    simp [xT]
  | succ n ih =>
    intro p q h hq
    rcases Nat.eq_or_lt_of_le hq with rfl | hlt
    · rw [xT_gt _ _ (by omega), Nat.zero_add]
      exact Nat.choose_symm_of_eq_add (by omega)
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    rw [xT_rec _ _ (by omega) (by omega) (by omega)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have e : p + 1 + q + 1 = (p + q + 1) + 1 := by ring
    have h1 : xT p (q+1) + (p+q+1).choose q = (p+q+1).choose (q+1) :=
      ih p q (by omega) (by omega)
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [xT_zero, e]
      simp at h1 ⊢
      omega
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0.ne'
      have h2 := ih (p+1) q (by omega) (by omega)
      simp only [Nat.succ_eq_add_one] at *
      rw [e, Nat.choose_succ_succ (p+(q+1)+1) q, Nat.choose_succ_succ (p+(q+1)+1) (q+1)]
      have e2 : p + 1 + q + 1 = p + (q+1) + 1 := by ring
      rw [e2] at h2
      simp only [Nat.succ_eq_add_one]
      omega

lemma xT_cat (n : ℕ) : xT n n = Prove2MeBKSPackingCutoff.catalan n := by
  unfold Prove2MeBKSPackingCutoff.catalan
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [xT]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := xT_choose _ (m+1) m rfl (by omega)
  simp only [Nat.succ_eq_add_one] at *
  have e : m + 1 + m + 1 = 2 * (m+1) := by ring
  rw [e] at h
  have h2 := Nat.choose_succ_right_eq (2*(m+1)) m
  have e3 : 2 * (m+1) - m = m + 2 := by omega
  rw [e3] at h2
  symm
  apply Nat.div_eq_of_eq_mul_left (by omega)
  nlinarith

def XR (s0 s1 A B j N : ℕ) (u v : Fin N) : Prop :=
  (u.val % 3 = v.val % 3 ∧ u.val < v.val) ∨
  (u.val % 3 = s0 ∧ v.val % 3 = s1 ∧ v.val / 3 < j ∧ u.val / 3 = A + v.val / 3) ∨
  (u.val % 3 = s1 ∧ v.val % 3 = 2 ∧ v.val / 3 < j ∧ u.val / 3 = B + v.val / 3)

def XV (A B C j a b c : ℕ) : Prop :=
  a ≤ A + j ∧ b ≤ B + j ∧ c ≤ C + j ∧ (0 < b → A + min b j ≤ a) ∧ (0 < c → B + min c j ≤ b)

def XI (s0 s1 N a b c : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun u => (u.val % 3 = s0 ∧ u.val / 3 < a) ∨ (u.val % 3 = s1 ∧ u.val / 3 < b) ∨
    (u.val % 3 = 2 ∧ u.val / 3 < c))

lemma xkeyA (s0 s1 A B C j N a b c : ℕ) (hs : (s0 = 0 ∧ s1 = 1) ∨ (s0 = 1 ∧ s1 = 0)) (hj : 1 ≤ j)
    (hNA : 3 * (A + j - 1) + s0 < N) (hNB : 3 * (B + j - 1) + s1 < N)
    (hV : XV A B C j a b c) (m : Fin N) (hm : m ∈ XI s0 s1 N a b c) (hm0 : m.val % 3 = s0) :
    (∀ u ∈ XI s0 s1 N a b c, ¬ XR s0 s1 A B j N m u) ↔ (m.val / 3 = a - 1 ∧ XV A B C j (a-1) b c) := by
  obtain ⟨V1, V2, V3, V4, V5⟩ := hV
  have hma : m.val / 3 < a := by
    simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    omega
  constructor
  · intro h
    have h1 : m.val / 3 = a - 1 := by
      by_contra hne
      refine h ⟨3 * (a-1) + s0, by omega⟩ ?_ (Or.inl ?_)
      · simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · dsimp only; omega
    refine ⟨h1, by omega, V2, V3, ?_, V5⟩
    intro hb
    by_contra hlt
    refine h ⟨3 * (min b j - 1) + s1, by omega⟩ ?_ (Or.inr (Or.inl ?_))
    · simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · dsimp only; omega
  · rintro ⟨h1, W1, W2, W3, W4, W5⟩ u hu hR
    simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hR with hR | hR | hR <;> omega

lemma xkeyB (s0 s1 A B C j N a b c : ℕ) (hs : (s0 = 0 ∧ s1 = 1) ∨ (s0 = 1 ∧ s1 = 0)) (hj : 1 ≤ j)
    (hNB : 3 * (B + j - 1) + s1 < N) (hNC : 3 * (C + j - 1) + 2 < N)
    (hV : XV A B C j a b c) (m : Fin N) (hm : m ∈ XI s0 s1 N a b c) (hm0 : m.val % 3 = s1) :
    (∀ u ∈ XI s0 s1 N a b c, ¬ XR s0 s1 A B j N m u) ↔ (m.val / 3 = b - 1 ∧ XV A B C j a (b-1) c) := by
  obtain ⟨V1, V2, V3, V4, V5⟩ := hV
  have hma : m.val / 3 < b := by
    simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    omega
  constructor
  · intro h
    have h1 : m.val / 3 = b - 1 := by
      by_contra hne
      refine h ⟨3 * (b-1) + s1, by omega⟩ ?_ (Or.inl ?_)
      · simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · dsimp only; omega
    refine ⟨h1, V1, by omega, V3, by omega, ?_⟩
    intro hb
    by_contra hlt
    refine h ⟨3 * (min c j - 1) + 2, by omega⟩ ?_ (Or.inr (Or.inr ?_))
    · simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · dsimp only; omega
  · rintro ⟨h1, W1, W2, W3, W4, W5⟩ u hu hR
    simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hR with hR | hR | hR <;> omega

lemma xkeyC (s0 s1 A B C j N a b c : ℕ) (hs : (s0 = 0 ∧ s1 = 1) ∨ (s0 = 1 ∧ s1 = 0)) (hj : 1 ≤ j)
    (hNC : 3 * (C + j - 1) + 2 < N)
    (hV : XV A B C j a b c) (m : Fin N) (hm : m ∈ XI s0 s1 N a b c) (hm0 : m.val % 3 = 2) :
    (∀ u ∈ XI s0 s1 N a b c, ¬ XR s0 s1 A B j N m u) ↔ (m.val / 3 = c - 1 ∧ XV A B C j a b (c-1)) := by
  obtain ⟨V1, V2, V3, V4, V5⟩ := hV
  have hma : m.val / 3 < c := by
    simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    omega
  constructor
  · intro h
    have h1 : m.val / 3 = c - 1 := by
      by_contra hne
      refine h ⟨3 * (c-1) + 2, by omega⟩ ?_ (Or.inl ?_)
      · simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · dsimp only; omega
    exact ⟨h1, V1, V2, by omega, V4, by omega⟩
  · rintro ⟨h1, W1, W2, W3, W4, W5⟩ u hu hR
    simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hR with hR | hR | hR <;> omega

def XG (A B j a b c : ℕ) : ℕ :=
  xT (a-A) (min b j) * xT (b-B) (min c j) +
    if j = B + 2 ∧ 0 < c ∧ a = A + j then xT (j-1) (j-1) * xT (b-B-1) (min c j - 1) else 0

lemma xT_diag (j : ℕ) (hj : 1 ≤ j) : xT j j = xT j (j-1) := by
  rw [xT_rec j j hj hj le_rfl, xT_gt (j-1) j (by omega), Nat.zero_add]

open Classical in
lemma XG_rec (A B C j a b c : ℕ) (hj : 1 ≤ j) (hB : 1 ≤ B) (hjB : j ≤ B + 2) (hV : XV A B C j a b c)
    (hpos : 0 < a + b + c) :
    XG A B j a b c = (if 0 < a ∧ XV A B C j (a-1) b c then XG A B j (a-1) b c else 0) +
      ((if 0 < b ∧ XV A B C j a (b-1) c then XG A B j a (b-1) c else 0) +
      (if 0 < c ∧ XV A B C j a b (c-1) then XG A B j a b (c-1) else 0)) := by
  obtain ⟨V1, V2, V3, V4, V5⟩ := hV
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [if_pos (c := 0 < a ∧ _) ⟨by omega, by unfold XV; omega⟩]
      simp [XG, xT_zero]
    · have V4 := V4 hb
      rw [if_pos (c := 0 < b ∧ _) ⟨by omega, by unfold XV; omega⟩, if_neg (c := 0 < 0 ∧ _) (by omega)]
      simp only [XG, lt_irrefl, false_and, and_false, if_false, Nat.zero_min, xT_zero, mul_one, add_zero]
      by_cases hbj : b ≤ j
      · rw [min_eq_left hbj, min_eq_left (by omega), xT_rec (a-A) b (by omega) hb (by omega)]
        congr 1
        split_ifs with h
        · congr 1; omega
        · apply xT_gt
          unfold XV at h; omega
      · rw [min_eq_right (by omega), min_eq_right (by omega), if_neg (by unfold XV; omega)]
        omega
  · have V5 := V5 hc
    have hb : 0 < b := by omega
    have V4 := V4 hb
    by_cases hbj : j ≤ b
    · obtain rfl : a = A + j := by omega
      rw [if_neg (c := 0 < A + j ∧ _) (by unfold XV; omega),
        if_pos (c := 0 < c ∧ _) ⟨hc, by unfold XV; omega⟩, Nat.zero_add]
      have ea : A + j - A = j := by omega
      by_cases hcj : c ≤ j
      · have hr : 1 ≤ b - B := by omega
        have e1 := xT_rec (b-B) c (by omega) hc (by omega)
        have hBt : (if 0 < b ∧ XV A B C j (A+j) (b-1) c then XG A B j (A+j) (b-1) c else 0) =
            xT j j * xT (b-B-1) c + if j = B + 2 then xT (j-1) (j-1) * (if c ≤ b - B - 1 then xT (b-B-2) (c-1) else 0) else 0 := by
          by_cases hv : c ≤ b - B - 1
          · rw [if_pos ⟨hb, by unfold XV; omega⟩]
            unfold XG
            rw [min_eq_left hcj, ea]
            have e2 : b - 1 - B = b - B - 1 := by omega
            have e3 : b - 1 - B - 1 = b - B - 2 := by omega
            have e4 : xT j (min (b-1) j) = xT j j := by
              by_cases h : j ≤ b - 1
              · rw [min_eq_right h]
              · rw [min_eq_left (by omega), xT_diag j hj]; congr 1; omega
            rw [e3, e2, e4, if_pos hv]
            simp [hc]
          · rw [if_neg (c := 0 < b ∧ _) (by unfold XV; omega), xT_gt (b-B-1) c (by omega), if_neg hv]
            simp
        rw [hBt]
        unfold XG
        rw [min_eq_left hcj, min_eq_left (show c - 1 ≤ j by omega), min_eq_right hbj, ea, e1]
        by_cases hjb : j = B + 2
        · have hc2 : c = 1 ∨ 2 ≤ c := by omega
          rcases hc2 with rfl | hc2
          · simp [hjb, xT_zero]
            rw [if_pos (by omega)]; ring
          · have e5 := xT_rec (b-B-1) (c-1) (by omega) (by omega) (by omega)
            have e6 : (if c ≤ b - B - 1 then xT (b-B-2) (c-1) else 0) = xT (b-B-1-1) (c-1) := by
              split_ifs with h
              · rfl
              · rw [xT_gt _ _ (by omega)]
            rw [e6, if_pos (c := j = B + 2 ∧ 0 < c ∧ _) ⟨hjb, hc, rfl⟩, if_pos (c := j = B + 2) hjb,
              if_pos (c := j = B + 2 ∧ 0 < c - 1 ∧ _) ⟨hjb, by omega, rfl⟩, e5]
            ring
        · simp [hjb]; ring
      · rw [if_neg (by unfold XV; omega), Nat.zero_add]
        unfold XG
        rw [min_eq_right (show j ≤ c by omega), min_eq_right (show j ≤ c - 1 by omega)]
        have : 0 < c - 1 := by omega
        simp [hc, this]
    · obtain rfl : c = 1 := by omega
      obtain rfl : b = B + 1 := by omega
      obtain rfl : j = B + 2 := by omega
      rw [if_neg (c := 0 < B + 1 ∧ _) (by unfold XV; omega),
        if_pos (c := 0 < 1 ∧ _) ⟨hc, by unfold XV; omega⟩, Nat.zero_add]
      have t1 : xT 1 1 = 1 := by simp [xT]
      have m1 : min (B+1) (B+2) = B+1 := by omega
      have m2 : min 1 (B+2) = 1 := by omega
      have ha : a = A + B + 1 ∨ a = A + (B + 2) := by omega
      rcases ha with rfl | rfl
      · rw [if_neg (by unfold XV; omega)]
        unfold XG
        rw [m1, m2, if_neg (by omega), if_neg (by omega)]
        simp [t1, xT_zero]
      · rw [if_pos ⟨by omega, by unfold XV; omega⟩]
        unfold XG
        rw [m1, m2, if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        have e1 : A + (B+2) - 1 - A = B + 1 := by omega
        rw [e1]
        simp [t1, xT_zero]
        ring

lemma xone {N : ℕ} (h : Fin N → ℕ) (F : Finset (Fin N)) (m0 : Fin N) (p : Prop) [Decidable p]
    (val : ℕ) (hF : ∀ m, m ∈ F ↔ (m = m0 ∧ p)) (hv : p → h m0 = val) :
    ∑ m ∈ F, h m = if p then val else 0 := by
  by_cases hp : p
  · have : F = {m0} := by ext m; rw [hF]; simp [hp]
    rw [this, if_pos hp, Finset.sum_singleton, hv hp]
  · have : F = ∅ := by ext m; rw [hF]; simp [hp]
    rw [this, if_neg hp, Finset.sum_empty]

lemma xcount (s0 s1 A B C j N : ℕ) (hs : (s0 = 0 ∧ s1 = 1) ∨ (s0 = 1 ∧ s1 = 0)) (hj : 1 ≤ j)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hjB : j ≤ B + 2)
    (hNA : 3 * (A + j - 1) + s0 < N) (hNB : 3 * (B + j - 1) + s1 < N) (hNC : 3 * (C + j - 1) + 2 < N) :
    ∀ n a b c, a + b + c = n → XV A B C j a b c →
      (XExt (XR s0 s1 A B j N) (XI s0 s1 N a b c)).ncard = XG A B j a b c := by
  classical
  intro n
  induction n with
  | zero =>
    intro a b c h _
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    obtain rfl : c = 0 := by omega
    have h1 : XI s0 s1 N 0 0 0 = ∅ := by simp [XI]
    have h2 : XExt (XR s0 s1 A B j N) ∅ = {fun _ => 0} := by
      ext f
      simp only [XExt, Set.mem_singleton_iff]
      constructor
      · intro h; funext u; exact h.2.1 u (by simp)
      · rintro rfl; exact ⟨by simp, by simp, by simp, by simp⟩
    rw [h1, h2, Set.ncard_singleton]
    simp [XG, xT_zero]
  | succ n ih =>
    intro a b c h hV
    have hV' := hV
    obtain ⟨V1, V2, V3, V4, V5⟩ := hV'
    have ha : 0 < a := by omega
    have hne : (XI s0 s1 N a b c).Nonempty :=
      ⟨⟨3 * (a-1) + s0, by omega⟩, by
        simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
    rw [xext_step _ _ hne, XG_rec A B C j a b c hj hB hjB hV (by omega)]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun m : Fin N => m.val % 3 = s0)]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.filter (fun m : Fin N => ¬ m.val % 3 = s0) _) (fun m : Fin N => m.val % 3 = s1)]
    congr 1
    · apply xone _ _ ⟨3 * (a-1) + s0, by omega⟩
      · intro m
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          obtain ⟨h4, h5⟩ := (xkeyA s0 s1 A B C j N a b c hs hj hNA hNB hV m h1 h3).1 h2
          exact ⟨Fin.ext (by dsimp only; omega), ha, h5⟩
        · rintro ⟨h1, h2, h3⟩
          have h4 : m.val = 3 * (a-1) + s0 := by rw [h1]
          have h5 : m ∈ XI s0 s1 N a b c := by
            simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have h6 : m.val % 3 = s0 := by omega
          exact ⟨⟨h5, (xkeyA s0 s1 A B C j N a b c hs hj hNA hNB hV m h5 h6).2 ⟨by omega, h3⟩⟩, h6⟩
      · rintro ⟨h1, h2⟩
        rw [← ih (a-1) b c (by omega) h2]
        congr 2
        ext u
        simp only [XI, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
        omega
    congr 1
    · apply xone _ _ ⟨3 * (b-1) + s1, by omega⟩
      · intro m
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, _⟩, h3⟩
          obtain ⟨h4, h5⟩ := (xkeyB s0 s1 A B C j N a b c hs hj hNB hNC hV m h1 h3).1 h2
          have hb : 0 < b := by
            simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and] at h1; omega
          exact ⟨Fin.ext (by dsimp only; omega), hb, h5⟩
        · rintro ⟨h1, h2, h3⟩
          have h4 : m.val = 3 * (b-1) + s1 := by rw [h1]
          have h5 : m ∈ XI s0 s1 N a b c := by
            simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have h6 : m.val % 3 = s1 := by omega
          exact ⟨⟨⟨h5, (xkeyB s0 s1 A B C j N a b c hs hj hNB hNC hV m h5 h6).2 ⟨by omega, h3⟩⟩,
            by omega⟩, h6⟩
      · rintro ⟨h1, h2⟩
        rw [← ih a (b-1) c (by omega) h2]
        congr 2
        ext u
        simp only [XI, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
        omega
    · apply xone _ _ ⟨3 * (c-1) + 2, by omega⟩
      · intro m
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h7⟩, h8⟩
          have h3 : m.val % 3 = 2 := by omega
          obtain ⟨h4, h5⟩ := (xkeyC s0 s1 A B C j N a b c hs hj hNC hV m h1 h3).1 h2
          have hb : 0 < c := by
            simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and] at h1; omega
          exact ⟨Fin.ext (by dsimp only; omega), hb, h5⟩
        · rintro ⟨h1, h2, h3⟩
          have h4 : m.val = 3 * (c-1) + 2 := by rw [h1]
          have h5 : m ∈ XI s0 s1 N a b c := by
            simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have h6 : m.val % 3 = 2 := by omega
          exact ⟨⟨⟨h5, (xkeyC s0 s1 A B C j N a b c hs hj hNC hV m h5 h6).2 ⟨by omega, h3⟩⟩,
            by omega⟩, by omega⟩
      · rintro ⟨h1, h2⟩
        rw [← ih a b (c-1) (by omega) h2]
        congr 2
        ext u
        simp only [XI, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
        omega

lemma xperm (s0 s1 A B L K : ℕ) (hL : 2 ≤ L) (hK : K = 3 * L + 1)
    (hs : (s0 = 0 ∧ s1 = 1 ∧ A = L ∧ B = L - 1) ∨ (s0 = 1 ∧ s1 = 0 ∧ A = L - 1 ∧ B = L)) :
    ∃ P : Equiv.Perm (Fin K), (∀ u : Fin K, u.val % 3 = s0 → (P u).val = u.val / 3) ∧
      (∀ u : Fin K, u.val % 3 = s1 → (P u).val = A + 1 + u.val / 3) ∧
      (∀ u : Fin K, u.val % 3 = 2 → (P u).val = A + B + 2 + u.val / 3) := by
  let g : Fin K → Fin K := fun u => ⟨if u.val % 3 = s0 then u.val / 3 else
    if u.val % 3 = s1 then A + 1 + u.val / 3 else A + B + 2 + u.val / 3, by
      have := u.isLt
      split_ifs <;> omega⟩
  have hg : Function.Injective g := by
    intro u v h
    have h := congrArg Fin.val h
    have h1 := u.isLt
    have h2 := v.isLt
    apply Fin.ext
    simp only [g] at h
    split_ifs at h <;> omega
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg), ?_, ?_, ?_⟩
  · intro u hu
    simp [g, hu]
  · intro u hu
    have : ¬ s1 = s0 := by omega
    simp [g, hu, this]
  · intro u hu
    have h1 : ¬ 2 = s0 := by omega
    have h2 : ¬ 2 = s1 := by omega
    simp [g, hu, h1, h2]

lemma xadm (s0 s1 A B L K : ℕ) (hL : 2 ≤ L) (hK : K = 3 * L + 1)
    (hs : (s0 = 0 ∧ s1 = 1 ∧ A = L ∧ B = L - 1) ∨ (s0 = 1 ∧ s1 = 0 ∧ A = L - 1 ∧ B = L))
    (P : Equiv.Perm (Fin K)) (h0 : ∀ u : Fin K, u.val % 3 = s0 → (P u).val = u.val / 3)
    (h1 : ∀ u : Fin K, u.val % 3 = s1 → (P u).val = A + 1 + u.val / 3)
    (h2 : ∀ u : Fin K, u.val % 3 = 2 → (P u).val = A + B + 2 + u.val / 3) : Admissible P 3 := by
  refine ⟨by omega, by omega, ?_⟩
  intro i j hi hj
  have key : ∀ u : Fin K, ∀ hu : u.val + 3 < K, (P ⟨u.val+3, hu⟩).val = (P u).val + 1 := by
    intro u hu
    have : u.val % 3 = s0 ∨ u.val % 3 = s1 ∨ u.val % 3 = 2 := by omega
    rcases this with h | h | h
    · rw [h0 u h, h0 _ (by dsimp only; omega)]; dsimp only; omega
    · rw [h1 u h, h1 _ (by dsimp only; omega)]; dsimp only; omega
    · rw [h2 u h, h2 _ (by dsimp only; omega)]; dsimp only; omega
  rw [Fin.lt_def, Fin.lt_def, key i hi, key j hj]
  omega

lemma xwin_to (s0 s1 A B L K j : ℕ) (hL : 2 ≤ L) (hK : K = 3 * L + 1) (hj : 1 ≤ j)
    (hs : (s0 = 0 ∧ s1 = 1 ∧ A = L ∧ B = L - 1) ∨ (s0 = 1 ∧ s1 = 0 ∧ A = L - 1 ∧ B = L))
    (P : Equiv.Perm (Fin K)) (h0 : ∀ u : Fin K, u.val % 3 = s0 → (P u).val = u.val / 3)
    (h1 : ∀ u : Fin K, u.val % 3 = s1 → (P u).val = A + 1 + u.val / 3)
    (h2 : ∀ u : Fin K, u.val % 3 = 2 → (P u).val = A + B + 2 + u.val / 3)
    (w : Equiv.Perm (Fin (K + (j-1) * 3))) (hw : ∀ t : ℕ, t < j → HasWindow P w (t * 3)) :
    ∀ u v, XR s0 s1 A B j (K + (j-1)*3) u v → w u < w v := by
  have hw' : ∀ t < j, ∀ i i' : Fin K, (P i).val < (P i').val → ∀ u v : Fin (K + (j-1)*3),
      u.val = t * 3 + i.val → v.val = t * 3 + i'.val → w u < w v := by
    intro t ht i i' hP u v hu hv
    obtain ⟨u', v', hu', hv', h⟩ := hw t ht i i'
    obtain rfl : u = u' := Fin.ext (by omega)
    obtain rfl : v = v' := Fin.ext (by omega)
    exact h.1 hP
  have hstep : ∀ u v : Fin (K + (j-1)*3), v.val = u.val + 3 → w u < w v := by
    intro u v huv
    have hv := v.isLt
    obtain ⟨t, ht, ht1, ht2⟩ : ∃ t < j, t * 3 ≤ u.val ∧ u.val - t * 3 + 3 < K := by
      by_cases h : u.val / 3 < j
      · exact ⟨u.val / 3, h, by omega, by omega⟩
      · exact ⟨j - 1, by omega, by omega, by omega⟩
    refine hw' t ht ⟨u.val - t * 3, by omega⟩ ⟨u.val - t * 3 + 3, ht2⟩ ?_ u v
      (by dsimp only; omega) (by dsimp only; omega)
    have : (u.val - t * 3) % 3 = s0 ∨ (u.val - t * 3) % 3 = s1 ∨ (u.val - t * 3) % 3 = 2 := by omega
    rcases this with h | h | h
    · rw [h0 _ h, h0 _ (by dsimp only; omega)]; dsimp only; omega
    · rw [h1 _ h, h1 _ (by dsimp only; omega)]; dsimp only; omega
    · rw [h2 _ h, h2 _ (by dsimp only; omega)]; dsimp only; omega
  have hchain : ∀ d : ℕ, ∀ u v : Fin (K + (j-1)*3), v.val = u.val + 3 * d + 3 → w u < w v := by
    intro d
    induction d with
    | zero => intro u v h; exact hstep u v (by omega)
    | succ d ih =>
      intro u v h
      have hv := v.isLt
      exact (ih u ⟨u.val + 3 * d + 3, by omega⟩ rfl).trans (hstep _ v (by dsimp only; omega))
  intro u v hR
  have hu := u.isLt
  have hv := v.isLt
  rcases hR with ⟨e1, e2⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · exact hchain ((v.val - u.val) / 3 - 1) u v (by omega)
  · refine hw' (v.val / 3) e3 ⟨3 * A + s0, by omega⟩ ⟨s1, by omega⟩ ?_ u v
      (by dsimp only; omega) (by dsimp only; omega)
    rw [h0 _ (by dsimp only; omega), h1 _ (by dsimp only; omega)]; dsimp only; omega
  · refine hw' (v.val / 3) e3 ⟨3 * B + s1, by omega⟩ ⟨2, by omega⟩ ?_ u v
      (by dsimp only; omega) (by dsimp only; omega)
    rw [h1 _ (by dsimp only; omega), h2 _ (by dsimp only)]; dsimp only; omega

lemma xwin_of (s0 s1 A B L K j : ℕ) (hL : 2 ≤ L) (hK : K = 3 * L + 1) (hj : 1 ≤ j)
    (hs : (s0 = 0 ∧ s1 = 1 ∧ A = L ∧ B = L - 1) ∨ (s0 = 1 ∧ s1 = 0 ∧ A = L - 1 ∧ B = L))
    (P : Equiv.Perm (Fin K)) (h0 : ∀ u : Fin K, u.val % 3 = s0 → (P u).val = u.val / 3)
    (h1 : ∀ u : Fin K, u.val % 3 = s1 → (P u).val = A + 1 + u.val / 3)
    (h2 : ∀ u : Fin K, u.val % 3 = 2 → (P u).val = A + B + 2 + u.val / 3)
    (w : Equiv.Perm (Fin (K + (j-1) * 3)))
    (hw : ∀ u v, XR s0 s1 A B j (K + (j-1)*3) u v → w u < w v) :
    ∀ t : ℕ, t < j → HasWindow P w (t * 3) := by
  intro t ht
  have hle : ∀ u v : Fin (K + (j-1)*3), u.val % 3 = v.val % 3 → u.val ≤ v.val → w u ≤ w v := by
    intro u v e1 e2
    rcases Nat.eq_or_lt_of_le e2 with h | h
    · rw [Fin.ext h]
    · exact (hw u v (Or.inl ⟨e1, h⟩)).le
  have key : ∀ i i' : Fin K, P i < P i' → ∀ u v : Fin (K + (j-1)*3),
      u.val = t * 3 + i.val → v.val = t * 3 + i'.val → w u < w v := by
    intro i i' hP u v hu hv
    have hi := i.isLt
    have hi' := i'.isLt
    have hul := u.isLt
    have hvl := v.isLt
    rw [Fin.lt_def] at hP
    have h01 : w ⟨3 * (A + t) + s0, by omega⟩ < w ⟨3 * t + s1, by omega⟩ :=
      hw _ _ (Or.inr (Or.inl (by dsimp only; omega)))
    have h12 : w ⟨3 * (B + t) + s1, by omega⟩ < w ⟨3 * t + 2, by omega⟩ :=
      hw _ _ (Or.inr (Or.inr (by dsimp only; omega)))
    have hc : i.val % 3 = s0 ∨ i.val % 3 = s1 ∨ i.val % 3 = 2 := by omega
    have hc' : i'.val % 3 = s0 ∨ i'.val % 3 = s1 ∨ i'.val % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hc' with h' | h' | h'
    · rw [h0 _ h, h0 _ h'] at hP
      exact hw u v (Or.inl (by omega))
    · exact (hle u _ (by dsimp only; omega) (by dsimp only; omega)).trans_lt
        (h01.trans_le (hle _ v (by dsimp only; omega) (by dsimp only; omega)))
    · exact (hle u _ (by dsimp only; omega) (by dsimp only; omega)).trans_lt
        (h01.trans_le ((hle _ _ (by dsimp only; omega) (by dsimp only; omega)).trans
          (h12.le.trans (hle _ v (by dsimp only; omega) (by dsimp only; omega)))))
    · rw [h1 _ h, h0 _ h'] at hP
      omega
    · rw [h1 _ h, h1 _ h'] at hP
      exact hw u v (Or.inl (by omega))
    · exact (hle u _ (by dsimp only; omega) (by dsimp only; omega)).trans_lt
        (h12.trans_le (hle _ v (by dsimp only; omega) (by dsimp only; omega)))
    · rw [h2 _ h, h0 _ h'] at hP
      omega
    · rw [h2 _ h, h1 _ h'] at hP
      omega
    · rw [h2 _ h, h2 _ h'] at hP
      exact hw u v (Or.inl (by omega))
  intro i i'
  have hi := i.isLt
  have hi' := i'.isLt
  refine ⟨⟨t * 3 + i.val, by omega⟩, ⟨t * 3 + i'.val, by omega⟩, rfl, rfl, ?_⟩
  constructor
  · intro h; exact key i i' h _ _ rfl rfl
  · intro h
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.1 hn) with h3 | h3
    · exact lt_asymm h (key i' i h3 _ _ rfl rfl)
    · have := P.injective h3
      subst this
      exact lt_irrefl _ h

lemma xbridge (s0 s1 A B L K j : ℕ) (hL : 2 ≤ L) (hK : K = 3 * L + 1) (hj : 1 ≤ j) (hjB : j ≤ B + 2)
    (hs : (s0 = 0 ∧ s1 = 1 ∧ A = L ∧ B = L - 1) ∨ (s0 = 1 ∧ s1 = 0 ∧ A = L - 1 ∧ B = L))
    (P : Equiv.Perm (Fin K)) (h0 : ∀ u : Fin K, u.val % 3 = s0 → (P u).val = u.val / 3)
    (h1 : ∀ u : Fin K, u.val % 3 = s1 → (P u).val = A + 1 + u.val / 3)
    (h2 : ∀ u : Fin K, u.val % 3 = 2 → (P u).val = A + B + 2 + u.val / 3) :
    packCount P 3 j = XG A B j (A + j) (B + j) (L - 1 + j) := by
  rw [← xcount s0 s1 A B (L-1) j (K + (j-1)*3) (by omega) hj (by omega) (by omega) (by omega) hjB
    (by omega) (by omega) (by omega) _ _ _ _ rfl (by unfold XV; omega)]
  have hI : XI s0 s1 (K + (j-1)*3) (A+j) (B+j) (L-1+j) = Finset.univ := by
    ext u
    have := u.isLt
    simp only [XI, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [hI]
  have himg : XExt (XR s0 s1 A B j (K + (j-1)*3)) Finset.univ =
      (fun (w : Equiv.Perm (Fin (K + (j-1)*3))) (u : Fin (K + (j-1)*3)) => (w u).val) ''
        {w | ∀ t : ℕ, t < j → HasWindow P w (t * 3)} := by
    ext f
    constructor
    · rintro ⟨f1, _, f3, f4⟩
      have f1' : ∀ u, f u < K + (j-1)*3 := fun u => by simpa using f1 u (Finset.mem_univ _)
      have hinj : Function.Injective (fun u => (⟨f u, f1' u⟩ : Fin (K + (j-1)*3))) := by
        intro u v h
        exact f3 u (Finset.mem_univ _) v (Finset.mem_univ _) (congrArg Fin.val h)
      refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), ?_, ?_⟩
      · apply xwin_of s0 s1 A B L K j hL hK hj hs P h0 h1 h2
        intro u v hR
        exact f4 u (Finset.mem_univ _) v (Finset.mem_univ _) hR
      · funext u; rfl
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun u _ => by simp, fun u hu => absurd (Finset.mem_univ u) hu, ?_, ?_⟩
      · intro u _ v _ h
        exact w.injective (Fin.ext h)
      · intro u _ v _ hR
        exact xwin_to s0 s1 A B L K j hL hK hj hs P h0 h1 h2 w hw u v hR
  rw [himg, Set.InjOn.ncard_image]
  · rfl
  · intro w _ w' _ h
    ext u
    exact congrFun h u

lemma xval1 (A B C j : ℕ) (hj : 1 ≤ j) (hjB : j ≤ B + 1) (hC : 1 ≤ C) :
    XG A B j (A + j) (B + j) (C + j) = (Prove2MeBKSPackingCutoff.catalan j)^2 := by
  unfold XG
  rw [if_neg (by omega), min_eq_right (by omega), min_eq_right (by omega), Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left, xT_cat]
  ring

lemma xval2 (A B C j : ℕ) (hj : 1 ≤ j) (hjB : j = B + 2) (hC : 1 ≤ C) :
    XG A B j (A + j) (B + j) (C + j) = (Prove2MeBKSPackingCutoff.catalan j)^2 +
      (Prove2MeBKSPackingCutoff.catalan (j-1))^2 := by
  unfold XG
  rw [if_pos (by omega), min_eq_right (by omega), min_eq_right (by omega), Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left, xT_cat, xT_cat]
  ring

end Prove2MeBKSPackingCutoff.Proof_delayed_divergence

open Prove2MeBKSPackingCutoff.Proof_delayed_divergence

theorem Prove2MeBKSPackingCutoff.delayed_divergence (L : ℕ) (hL : 2 ≤ L) :
    let K := 3*L+1
    ∃ P Q : Equiv.Perm (Fin K), Admissible P 3 ∧ Admissible Q 3 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ L → packCount P 3 j=(catalan j)^2 ∧ packCount Q 3 j=(catalan j)^2) ∧
      packCount P 3 (L+1)=(catalan (L+1))^2+(catalan L)^2 ∧
      packCount Q 3 (L+1)=(catalan (L+1))^2 := by
  intro K
  obtain ⟨P, p0, p1, p2⟩ := xperm 0 1 L (L-1) L K hL rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  obtain ⟨Q, q0, q1, q2⟩ := xperm 1 0 (L-1) L L K hL rfl (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  refine ⟨P, Q, xadm 0 1 L (L-1) L K hL rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩) P p0 p1 p2,
    xadm 1 0 (L-1) L L K hL rfl (Or.inr ⟨rfl, rfl, rfl, rfl⟩) Q q0 q1 q2, ?_, ?_, ?_⟩
  · intro j hj hjL
    rw [xbridge 0 1 L (L-1) L K j hL rfl hj (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) P p0 p1 p2,
      xbridge 1 0 (L-1) L L K j hL rfl hj (by omega) (Or.inr ⟨rfl, rfl, rfl, rfl⟩) Q q0 q1 q2]
    exact ⟨xval1 _ _ _ _ hj (by omega) (by omega), xval1 _ _ _ _ hj (by omega) (by omega)⟩
  · rw [xbridge 0 1 L (L-1) L K (L+1) hL rfl (by omega) (by omega)
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) P p0 p1 p2]
    exact xval2 _ _ _ _ (by omega) (by omega) (by omega)
  · rw [xbridge 1 0 (L-1) L L K (L+1) hL rfl (by omega) (by omega)
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) Q q0 q1 q2]
    exact xval1 _ _ _ _ (by omega) (by omega) (by omega)
