-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeLargestTerminalAvoidance.Proof_explicit_leading_term.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeLargestTerminalAvoidance

open Prove2MeLargestTerminalAvoidance

open scoped BigOperators

namespace Prove2MeLargestTerminalAvoidance.Proof_explicit_leading_term

def qP : ℕ → ℕ → List ℕ → Prop
  | 0, x, l => ∀ e ∈ l, x < e
  | (_+1), _, [] => True
  | (j+1), t, (x::l) => qP (j+1) t l ∧ (t < x → qP j x l)

def good : ℕ → ℕ → ℕ → List ℕ → Prop
  | _, _, _, [] => True
  | t1, t2, t3, (x::l) => if x < t1 then good x t2 t3 l else if x < t2 then good t1 x t3 l
      else if x < t3 then good t1 t2 x l else (x::l).Pairwise (· < ·)

lemma qP_mono {j t t' : ℕ} (h : t ≤ t') (l : List ℕ) : qP (j+1) t l → qP (j+1) t' l := by
  induction l with
  | nil => intro _; trivial
  | cons x l ih =>
    intro hq
    exact ⟨ih hq.1, fun hx => hq.2 (lt_of_le_of_lt h hx)⟩

lemma qP_of_pairwise (l : List ℕ) : ∀ j t, l.Pairwise (· < ·) → qP (j+1) t l := by
  induction l with
  | nil => intro _ _ _; trivial
  | cons x l ih =>
    intro j t h
    rw [List.pairwise_cons] at h
    refine ⟨ih j t h.2, fun _ => ?_⟩
    cases j with
    | zero => simp only [qP]; exact h.1
    | succ j => exact ih j x h.2

lemma pairwise_of_q1 (l : List ℕ) (t : ℕ) : qP 1 t l → (∀ e ∈ l, t < e) → l.Pairwise (· < ·) := by
  induction l with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons x l ih =>
    intro h ht
    rw [List.pairwise_cons]
    have h2 := h.2 (ht x (by simp))
    simp only [qP] at h2
    exact ⟨h2, ih h.1 (fun e he => ht e (by simp [he]))⟩

lemma good_iff (l : List ℕ) : ∀ t1 t2 t3, t1 ≤ t2 → t2 ≤ t3 →
    (∀ x ∈ l, 0 < x ∧ x ≠ t1 ∧ x ≠ t2 ∧ x ≠ t3) → l.Nodup →
    (good t1 t2 t3 l ↔ qP 4 0 l ∧ qP 3 t1 l ∧ qP 2 t2 l ∧ qP 1 t3 l) := by
  induction l with
  | nil => intro t1 t2 t3 _ _ _ _; simp [good, qP]
  | cons x l ih =>
    intro t1 t2 t3 h12 h23 hx hn
    rw [List.nodup_cons] at hn
    obtain ⟨hx0, hx1, hx2, hx3⟩ := hx x (by simp)
    have hne : ∀ y ∈ l, y ≠ x := fun y hy h => hn.1 (h ▸ hy)
    have hl : ∀ y ∈ l, 0 < y ∧ y ≠ t1 ∧ y ≠ t2 ∧ y ≠ t3 := fun y hy => hx y (by simp [hy])
    by_cases c1 : x < t1
    · have := ih x t2 t3 (by omega) h23 (fun y hy => ⟨(hl y hy).1, hne y hy, (hl y hy).2.2⟩) hn.2
      simp only [good, c1, if_true, this, qP]
      constructor
      · rintro ⟨a, b, c, d⟩
        exact ⟨⟨a, fun _ => b⟩, ⟨qP_mono c1.le l b, fun h => by omega⟩, ⟨c, fun h => by omega⟩, ⟨d, fun h => by omega⟩⟩
      · rintro ⟨a, b, c, d⟩
        exact ⟨a.1, a.2 hx0, c.1, d.1⟩
    by_cases c2 : x < t2
    · have := ih t1 x t3 (by omega) (by omega) (fun y hy => ⟨(hl y hy).1, (hl y hy).2.1, hne y hy, (hl y hy).2.2.2⟩) hn.2
      simp only [good, c1, c2, if_true, if_false, this, qP]
      constructor
      · rintro ⟨a, b, c, d⟩
        exact ⟨⟨a, fun _ => qP_mono (by omega) l b⟩, ⟨b, fun h => c⟩, ⟨qP_mono c2.le l c, fun h => by omega⟩, ⟨d, fun h => by omega⟩⟩
      · rintro ⟨a, b, c, d⟩
        exact ⟨a.1, b.1, b.2 (by omega), d.1⟩
    by_cases c3 : x < t3
    · have := ih t1 t2 x (by omega) (by omega) (fun y hy => ⟨(hl y hy).1, (hl y hy).2.1, (hl y hy).2.2.1, hne y hy⟩) hn.2
      simp only [good, c1, c2, c3, if_true, if_false, this, qP]
      constructor
      · rintro ⟨a, b, c, d⟩
        exact ⟨⟨a, fun _ => qP_mono (by omega) l b⟩, ⟨b, fun h => qP_mono (by omega) l c⟩, ⟨c, fun h => d⟩, ⟨qP_mono c3.le l d, fun h => by omega⟩⟩
      · rintro ⟨a, b, c, d⟩
        exact ⟨a.1, b.1, c.1, c.2 (by omega)⟩
    · have hg : good t1 t2 t3 (x::l) ↔ (x::l).Pairwise (· < ·) := by
        simp only [good, c1, c2, c3, if_false]
      rw [hg]
      constructor
      · intro h
        exact ⟨qP_of_pairwise _ _ _ h, qP_of_pairwise _ _ _ h, qP_of_pairwise _ _ _ h, qP_of_pairwise _ _ _ h⟩
      · rintro ⟨a, b, c, d⟩
        have h0 := d.2 (by omega)
        simp only [qP] at h0
        rw [List.pairwise_cons]
        exact ⟨h0, pairwise_of_q1 l t3 d.1 (fun e he => by have := h0 e he; omega)⟩

lemma q1_iff (l : List ℕ) (t : ℕ) : qP 1 t l ↔ ∀ d e, List.Sublist [d,e] l → t < d → d < e := by
  induction l with
  | nil => simp [qP]
  | cons x l ih =>
    simp only [qP, ih]
    constructor
    · rintro ⟨h1, h2⟩ d e hs ht
      rcases List.sublist_cons_iff.1 hs with h | ⟨r, hr, h⟩
      · exact h1 d e h ht
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
        exact h2 ht e (List.singleton_sublist.1 h)
    · intro h
      exact ⟨fun d e hs => h d e (hs.cons _), fun htx e he => h x e ((List.singleton_sublist.2 he).cons_cons _) htx⟩

lemma q2_iff (l : List ℕ) (t : ℕ) : qP 2 t l ↔ ∀ c d e, List.Sublist [c,d,e] l → t < c → c < d → d < e := by
  induction l with
  | nil => simp [qP]
  | cons x l ih =>
    simp only [qP, ih, q1_iff]
    constructor
    · rintro ⟨h1, h2⟩ c d e hs ht
      rcases List.sublist_cons_iff.1 hs with h | ⟨r, hr, h⟩
      · exact h1 c d e h ht
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
        exact h2 ht d e h
    · intro h
      exact ⟨fun c d e hs => h c d e (hs.cons _), fun htx d e he => h x d e (he.cons_cons _) htx⟩

lemma q3_iff (l : List ℕ) (t : ℕ) : qP 3 t l ↔ ∀ b c d e, List.Sublist [b,c,d,e] l → t < b → b < c → c < d → d < e := by
  induction l with
  | nil => simp [qP]
  | cons x l ih =>
    simp only [qP, ih, q2_iff]
    constructor
    · rintro ⟨h1, h2⟩ b c d e hs ht
      rcases List.sublist_cons_iff.1 hs with h | ⟨r, hr, h⟩
      · exact h1 b c d e h ht
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
        exact h2 ht c d e h
    · intro h
      exact ⟨fun b c d e hs => h b c d e (hs.cons _), fun htx c d e he => h x c d e (he.cons_cons _) htx⟩

lemma q4_iff (l : List ℕ) (t : ℕ) : qP 4 t l ↔ ∀ a b c d e, List.Sublist [a,b,c,d,e] l → t < a → a < b → b < c → c < d → d < e := by
  induction l with
  | nil => simp [qP]
  | cons x l ih =>
    simp only [qP, ih, q3_iff]
    constructor
    · rintro ⟨h1, h2⟩ a b c d e hs ht
      rcases List.sublist_cons_iff.1 hs with h | ⟨r, hr, h⟩
      · exact h1 a b c d e h ht
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
        exact h2 ht b c d e h
    · intro h
      exact ⟨fun a b c d e hs => h a b c d e (hs.cons _), fun htx b c d e he => h x b c d e (he.cons_cons _) htx⟩

def wd {n : ℕ} (p : Perm n) : List ℕ := List.ofFn (fun i => (p i).val + 1)

lemma allowed_iff {n : ℕ} (p : Perm n) : Allowed p 4 5 ↔ qP 4 0 (wd p) := by
  have key : ∀ pos : Fin 5 ↪o Fin n, StrictMono (fun i : Fin 4 => p (pos i.castSucc)) →
      ((Finset.univ.filter (fun i : Fin 5 => p (pos i) < p (pos (Fin.last 4)))).card + 1 = 5 ↔
        p (pos 3) < p (pos 4)) := by
    intro pos hm
    have hsub : Finset.univ.filter (fun i : Fin 5 => p (pos i) < p (pos (Fin.last 4))) ⊆
        Finset.univ.erase (Fin.last 4) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true] at hi ⊢
      rintro rfl
      exact lt_irrefl _ hi
    have hc : (Finset.univ.erase (Fin.last 4)).card = 4 := by decide
    constructor
    · intro h
      have := Finset.eq_of_subset_of_card_le hsub (by omega)
      have h3 : (3 : Fin 5) ∈ Finset.univ.erase (Fin.last 4) := by decide
      rw [← this] at h3
      exact (Finset.mem_filter.1 h3).2
    · intro h
      have : Finset.univ.filter (fun i : Fin 5 => p (pos i) < p (pos (Fin.last 4))) =
        Finset.univ.erase (Fin.last 4) := by
        apply Finset.Subset.antisymm hsub
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true] at hi ⊢
        refine lt_of_le_of_lt ?_ h
        have h1 := hm.monotone (show (i.castPred hi) ≤ (3 : Fin 4) from Fin.le_last _)
        simpa using h1
      rw [this, hc]
  rw [q4_iff]
  constructor
  · intro h a b c d e hs _ hab hbc hcd
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 hs
    have hlen : (wd p).length = n := by simp [wd]
    let g : Fin 5 ↪o Fin n := f.trans (Fin.castOrderIso hlen).toOrderEmbedding
    have hg : ∀ i : Fin 5, [a,b,c,d,e].get i = (p (g i)).val + 1 := by
      intro i
      rw [hf i]
      simp [wd, g]
      rfl
    have e0 : a = _ := hg 0
    have e1 : b = _ := hg 1
    have e2 : c = _ := hg 2
    have e3 : d = _ := hg 3
    have e4 : e = _ := hg 4
    have hm : StrictMono (fun i : Fin 4 => p (g i.castSucc)) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      · show p (g 0) < p (g 1); rw [Fin.lt_def]; omega
      · show p (g 1) < p (g 2); rw [Fin.lt_def]; omega
      · show p (g 2) < p (g 3); rw [Fin.lt_def]; omega
    have := (key g hm).1 (h g hm)
    rw [Fin.lt_def] at this
    omega
  · intro h pos hm
    refine (key pos hm).2 ?_
    have hs : List.Sublist [(p (pos 0)).val+1, (p (pos 1)).val+1, (p (pos 2)).val+1, (p (pos 3)).val+1, (p (pos 4)).val+1] (wd p) := by
      rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
      have hlen : n = (wd p).length := by simp [wd]
      refine ⟨pos.trans (Fin.castOrderIso hlen).toOrderEmbedding, ?_⟩
      intro i
      simp only [wd, List.get_ofFn]
      fin_cases i <;> rfl
    have h01 : p (pos 0) < p (pos 1) := hm (show (0 : Fin 4) < 1 by decide)
    have h12 : p (pos 1) < p (pos 2) := hm (show (1 : Fin 4) < 2 by decide)
    have h23 : p (pos 2) < p (pos 3) := hm (show (2 : Fin 4) < 3 by decide)
    rw [Fin.lt_def] at *
    have := h _ _ _ _ _ hs (by omega) (by omega) (by omega) (by omega)
    omega

def W : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | (m+1), a, b, c => if a + b + c = 0 then 1 else
      (∑ i ∈ Finset.range a, W m i (a-1-i+b) c) + (∑ i ∈ Finset.range b, W m a i (b-1-i+c))
        + ∑ i ∈ Finset.range c, W m a b i

def LF : ℕ → Finset ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | (m+1), R => R.biUnion (fun x => (LF m (R.erase x)).image (List.cons x))

lemma mem_LF : ∀ (m : ℕ) (R : Finset ℕ) (l : List ℕ), R.card = m →
    (l ∈ LF m R ↔ l.Nodup ∧ l.toFinset = R) := by
  intro m
  induction m with
  | zero =>
    intro R l h
    rw [Finset.card_eq_zero] at h
    subst h
    simp only [LF, Finset.mem_singleton, List.toFinset_eq_empty_iff]
    constructor
    · rintro rfl; simp
    · exact fun h => h.2
  | succ m ih =>
    intro R l h
    simp only [LF, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, l', hl', rfl⟩
      rw [ih _ _ (by rw [Finset.card_erase_of_mem hx]; omega)] at hl'
      refine ⟨?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨fun hh => ?_, hl'.1⟩
        have : x ∈ l'.toFinset := List.mem_toFinset.2 hh
        rw [hl'.2] at this
        simp at this
      · rw [List.toFinset_cons, hl'.2, Finset.insert_erase hx]
    · rintro ⟨hn, hR⟩
      cases l with
      | nil => simp at hR; subst hR; simp at h
      | cons x l =>
        rw [List.nodup_cons] at hn
        have hx : x ∈ R := by rw [← hR]; simp
        refine ⟨x, hx, l, ?_, rfl⟩
        rw [ih _ _ (by rw [Finset.card_erase_of_mem hx]; omega)]
        refine ⟨hn.2, ?_⟩
        rw [← hR, List.toFinset_cons, Finset.erase_insert]
        simpa using hn.1

open Classical in
noncomputable def cnt (P : List ℕ → Prop) (m : ℕ) (R : Finset ℕ) : ℕ := ((LF m R).filter P).card

lemma cnt_succ (P : List ℕ → Prop) (m : ℕ) (R : Finset ℕ) :
    cnt P (m+1) R = ∑ x ∈ R, cnt (fun l => P (x::l)) m (R.erase x) := by
  classical
  unfold cnt
  simp only [LF, Finset.filter_biUnion]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    rw [Finset.filter_image, Finset.card_image_of_injective _ (List.cons_injective)]
  · intro x _ y _ hxy
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
    obtain ⟨⟨l1, _, rfl⟩, _⟩ := h1
    obtain ⟨⟨l2, _, h⟩, _⟩ := h2
    exact hxy (List.cons.inj h).1.symm

lemma cnt_congr (P Q : List ℕ → Prop) (m : ℕ) (R : Finset ℕ) (h : ∀ l ∈ LF m R, P l ↔ Q l) :
    cnt P m R = cnt Q m R := by
  classical
  unfold cnt
  congr 1
  exact Finset.filter_congr h

lemma cnt_sorted (m : ℕ) (R : Finset ℕ) (h : R.card = m) :
    cnt (fun l => l.Pairwise (· < ·)) m R = 1 := by
  classical
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨R.sort (· ≤ ·), ?_⟩
  ext l
  simp only [Finset.mem_filter, Finset.mem_singleton, mem_LF m R l h]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    apply List.Perm.eq_of_pairwise (le := (· < ·)) _ h3 (Finset.sortedLT_sort R).pairwise
    · apply List.perm_of_nodup_nodup_toFinset_eq h1 (Finset.sort_nodup R (· ≤ ·))
      rw [h2, Finset.sort_toFinset]
    · intro a b _ _ hab hba; omega
  · rintro rfl
    exact ⟨⟨Finset.sort_nodup R (· ≤ ·), Finset.sort_toFinset R (· ≤ ·)⟩, (Finset.sortedLT_sort R).pairwise⟩

lemma rank_sum (F : ℕ → ℕ) (A : Finset ℕ) :
    ∑ x ∈ A, F ((A.filter (· < x)).card) = ∑ i ∈ Finset.range A.card, F i := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have ha : a ∉ s := fun h => lt_irrefl _ (hs a h)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_range_succ, ← ih, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro x hx
      congr 2
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, h2⟩
        · have := hs x hx; omega
        · exact ⟨h, h2⟩
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
    · congr 2
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, h2⟩
        · omega
        · exact h
      · intro h; exact ⟨Or.inr h, hs y h⟩

lemma cnt_good : ∀ (m : ℕ) (R : Finset ℕ) (t1 t2 t3 : ℕ), R.card = m → t1 ≤ t2 → t2 ≤ t3 →
    (∀ x ∈ R, x ≠ t1 ∧ x ≠ t2 ∧ x ≠ t3) →
    cnt (good t1 t2 t3) m R = W m (R.filter (fun x => x < t1)).card
      (R.filter (fun x => t1 < x ∧ x < t2)).card (R.filter (fun x => t2 < x ∧ x < t3)).card := by
  intro m
  induction m with
  | zero =>
    intro R t1 t2 t3 _ _ _ _
    classical
    simp only [cnt, LF, W, Finset.card_eq_one]
    exact ⟨[], by ext l; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, by subst h; trivial⟩⟩⟩
  | succ m ih =>
    intro R t1 t2 t3 hR h12 h23 hne
    set R1 := R.filter (fun x => x < t1) with hR1
    set R2 := R.filter (fun x => t1 < x ∧ x < t2) with hR2
    set R3 := R.filter (fun x => t2 < x ∧ x < t3) with hR3
    by_cases h0 : R1.card + R2.card + R3.card = 0
    · have e1 : R1 = ∅ := Finset.card_eq_zero.1 (by omega)
      have e2 : R2 = ∅ := Finset.card_eq_zero.1 (by omega)
      have e3 : R3 = ∅ := Finset.card_eq_zero.1 (by omega)
      have hbig : ∀ x ∈ R, t3 < x := by
        intro x hx
        by_contra hc
        have h := hne x hx
        have a1 : ¬ x < t1 := fun h' => by
          have : x ∈ R1 := Finset.mem_filter.2 ⟨hx, h'⟩
          rw [e1] at this; simp at this
        have a2 : ¬ (t1 < x ∧ x < t2) := fun h' => by
          have : x ∈ R2 := Finset.mem_filter.2 ⟨hx, h'⟩
          rw [e2] at this; simp at this
        have a3 : ¬ (t2 < x ∧ x < t3) := fun h' => by
          have : x ∈ R3 := Finset.mem_filter.2 ⟨hx, h'⟩
          rw [e3] at this; simp at this
        omega
      simp only [W, h0, if_true]
      refine Eq.trans ?_ (cnt_sorted (m+1) R hR)
      apply cnt_congr
      intro l hl
      rw [mem_LF _ _ _ hR] at hl
      cases l with
      | nil => simp [good]
      | cons x l =>
        have := hbig x (by rw [← hl.2]; simp)
        simp only [good]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · simp only [W, h0, if_false]
      rw [cnt_succ]
      set F : ℕ → ℕ := fun x => cnt (fun l => good t1 t2 t3 (x::l)) m (R.erase x) with hF
      have hsplit : ∑ x ∈ R, F x = ∑ x ∈ R1, F x + ∑ x ∈ R2, F x + ∑ x ∈ R3, F x := by
        rw [hR1, hR2, hR3, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        have h := hne x hx
        by_cases c1 : x < t1
        · rw [if_pos c1, if_neg (by omega), if_neg (by omega)]; rfl
        by_cases c2 : x < t2
        · rw [if_neg c1, if_pos (by omega), if_neg (by omega)]; omega
        by_cases c3 : x < t3
        · rw [if_neg c1, if_neg (by omega), if_pos (by omega)]; omega
        rw [if_neg c1, if_neg (by omega), if_neg (by omega)]
        have : (R1 ∪ R2 ∪ R3).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro he
          have : R1 = ∅ ∧ R2 = ∅ ∧ R3 = ∅ := by
            simpa [Finset.union_eq_empty, and_assoc] using he
          rw [this.1, this.2.1, this.2.2] at h0
          simp at h0
        obtain ⟨y, hy⟩ := this
        have hy2 : y ∈ R ∧ y < t3 := by
          simp only [hR1, hR2, hR3, Finset.mem_union, Finset.mem_filter] at hy
          constructor
          · tauto
          · omega
        simp only [hF]
        unfold cnt
        classical
        rw [show (0+0+0:ℕ) = 0 from rfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro l hl hg
        rw [mem_LF _ _ _ (by rw [Finset.card_erase_of_mem hx]; omega)] at hl
        simp only [good, c1, c2, c3, if_false] at hg
        rw [List.pairwise_cons] at hg
        have : y ∈ l := by
          rw [← List.mem_toFinset, hl.2, Finset.mem_erase]
          exact ⟨by omega, hy2.1⟩
        have := hg.1 y this
        omega
      rw [hsplit]
      have hc : ∀ x ∈ R, (R.erase x).card = m := fun x hx => by rw [Finset.card_erase_of_mem hx]; omega
      congr 1
      · congr 1
        · rw [← rank_sum]
          apply Finset.sum_congr rfl
          intro x hx
          rw [hR1, Finset.mem_filter] at hx
          have h1 : F x = cnt (good x t2 t3) m (R.erase x) := by
            simp only [hF]
            apply cnt_congr
            intro l _
            simp only [good]
            rw [if_pos hx.2]
          rw [h1, ih _ _ _ _ (hc x hx.1) (by omega) h23 (fun y hy => by
            rw [Finset.mem_erase] at hy
            have := hne y hy.2
            exact ⟨hy.1, this.2⟩)]
          have g1 : (R.erase x).filter (fun y => y < x) = R1.filter (· < x) := by
            ext y; simp only [hR1, Finset.mem_filter, Finset.mem_erase]; constructor
            · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨b, by omega⟩, c⟩
            · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨by omega, a⟩, c⟩
          have g3 : (R.erase x).filter (fun y => t2 < y ∧ y < t3) = R3 := by
            ext y; simp only [hR3, Finset.mem_filter, Finset.mem_erase]; constructor
            · rintro ⟨⟨a, b⟩, c⟩; exact ⟨b, c⟩
            · rintro ⟨a, b⟩; exact ⟨⟨by omega, a⟩, b⟩
          have g2 : ((R.erase x).filter (fun y => x < y ∧ y < t2)).card = R1.card - 1 - (R1.filter (· < x)).card + R2.card := by
            have hu : insert x (R1.filter (· < x)) ∪ (R.erase x).filter (fun y => x < y ∧ y < t2) = R1 ∪ R2 := by
              ext y
              simp only [hR1, hR2, Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ((rfl | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c, d⟩)
                · exact Or.inl hx
                · exact Or.inl ⟨a, b⟩
                · have := hne y b
                  by_cases hh : y < t1
                  · exact Or.inl ⟨b, hh⟩
                  · exact Or.inr ⟨b, by omega, d⟩
              · rintro (⟨a, b⟩ | ⟨a, b, c⟩)
                · rcases lt_trichotomy y x with h | h | h
                  · exact Or.inl (Or.inr ⟨⟨a, b⟩, h⟩)
                  · exact Or.inl (Or.inl h)
                  · exact Or.inr ⟨⟨by omega, a⟩, h, by omega⟩
                · exact Or.inr ⟨⟨by omega, a⟩, by omega, c⟩
            have hd1 : Disjoint (insert x (R1.filter (· < x))) ((R.erase x).filter (fun y => x < y ∧ y < t2)) := by
              rw [Finset.disjoint_left]; intro y h1 h2
              simp only [Finset.mem_insert, Finset.mem_filter] at h1 h2
              omega
            have hd2 : Disjoint R1 R2 := by
              rw [Finset.disjoint_left]; intro y h1 h2
              simp only [hR1, hR2, Finset.mem_filter] at h1 h2
              omega
            have := congrArg Finset.card hu
            rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, Finset.card_insert_of_notMem (by simp)] at this
            have hle : (R1.filter (· < x)).card < R1.card := by
              apply Finset.card_lt_card
              rw [Finset.filter_ssubset]
              exact ⟨x, Finset.mem_filter.2 hx, by omega⟩
            omega
          rw [g1, g2, g3]
        · rw [← rank_sum]
          apply Finset.sum_congr rfl
          intro x hx
          rw [hR2, Finset.mem_filter] at hx
          have h1 : F x = cnt (good t1 x t3) m (R.erase x) := by
            simp only [hF]
            apply cnt_congr
            intro l _
            simp only [good]
            rw [if_neg (by omega), if_pos hx.2.2]
          rw [h1, ih _ _ _ _ (hc x hx.1) (by omega) (by omega) (fun y hy => by
            rw [Finset.mem_erase] at hy
            have := hne y hy.2
            exact ⟨this.1, hy.1, this.2.2⟩)]
          have g1 : (R.erase x).filter (fun y => t1 < y ∧ y < x) = R2.filter (· < x) := by
            ext y; simp only [hR2, Finset.mem_filter, Finset.mem_erase]; constructor
            · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨b, c, by omega⟩, d⟩
            · rintro ⟨⟨a, b, d⟩, c⟩; exact ⟨⟨by omega, a⟩, b, c⟩
          have g3 : (R.erase x).filter (fun y => y < t1) = R1 := by
            ext y; simp only [hR1, Finset.mem_filter, Finset.mem_erase]; constructor
            · rintro ⟨⟨a, b⟩, c⟩; exact ⟨b, c⟩
            · rintro ⟨a, b⟩; exact ⟨⟨by omega, a⟩, b⟩
          have g2 : ((R.erase x).filter (fun y => x < y ∧ y < t3)).card = R2.card - 1 - (R2.filter (· < x)).card + R3.card := by
            have hu : insert x (R2.filter (· < x)) ∪ (R.erase x).filter (fun y => x < y ∧ y < t3) = R2 ∪ R3 := by
              ext y
              simp only [hR2, hR3, Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ((rfl | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c, d⟩)
                · exact Or.inl hx
                · exact Or.inl ⟨a, b⟩
                · have := hne y b
                  by_cases hh : y < t2
                  · exact Or.inl ⟨b, by omega, hh⟩
                  · exact Or.inr ⟨b, by omega, d⟩
              · rintro (⟨a, b, e⟩ | ⟨a, b, c⟩)
                · rcases lt_trichotomy y x with h | h | h
                  · exact Or.inl (Or.inr ⟨⟨a, b, e⟩, h⟩)
                  · exact Or.inl (Or.inl h)
                  · exact Or.inr ⟨⟨by omega, a⟩, h, by omega⟩
                · exact Or.inr ⟨⟨by omega, a⟩, by omega, c⟩
            have hd1 : Disjoint (insert x (R2.filter (· < x))) ((R.erase x).filter (fun y => x < y ∧ y < t3)) := by
              rw [Finset.disjoint_left]; intro y h1 h2
              simp only [Finset.mem_insert, Finset.mem_filter] at h1 h2
              omega
            have hd2 : Disjoint R2 R3 := by
              rw [Finset.disjoint_left]; intro y h1 h2
              simp only [hR2, hR3, Finset.mem_filter] at h1 h2
              omega
            have := congrArg Finset.card hu
            rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, Finset.card_insert_of_notMem (by simp)] at this
            have hle : (R2.filter (· < x)).card < R2.card := by
              apply Finset.card_lt_card
              rw [Finset.filter_ssubset]
              exact ⟨x, Finset.mem_filter.2 hx, by omega⟩
            omega
          rw [g1, g2, g3]
      · rw [← rank_sum]
        apply Finset.sum_congr rfl
        intro x hx
        rw [hR3, Finset.mem_filter] at hx
        have h1 : F x = cnt (good t1 t2 x) m (R.erase x) := by
          simp only [hF]
          apply cnt_congr
          intro l _
          simp only [good]
          rw [if_neg (by omega), if_neg (by omega), if_pos hx.2.2]
        rw [h1, ih _ _ _ _ (hc x hx.1) (by omega) (by omega) (fun y hy => by
          rw [Finset.mem_erase] at hy
          have := hne y hy.2
          exact ⟨this.1, this.2.1, hy.1⟩)]
        congr 2
        · ext y; simp only [hR1, Finset.mem_filter, Finset.mem_erase]; constructor
          · rintro ⟨⟨a, b⟩, c⟩; exact ⟨b, c⟩
          · rintro ⟨a, b⟩; exact ⟨⟨by omega, a⟩, b⟩
        · ext y; simp only [hR2, Finset.mem_filter, Finset.mem_erase]; constructor
          · rintro ⟨⟨a, b⟩, c⟩; exact ⟨b, c⟩
          · rintro ⟨a, b⟩; exact ⟨⟨by omega, a⟩, b⟩
        · ext y; simp only [hR3, Finset.mem_filter, Finset.mem_erase]; constructor
          · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨b, c, by omega⟩, d⟩
          · rintro ⟨⟨a, b, d⟩, c⟩; exact ⟨⟨by omega, a⟩, b, c⟩

lemma avoid_eq_W (n : ℕ) : avoidanceCount n 4 5 = W n n 0 0 := by
  classical
  have h := cnt_good n (Finset.Icc 1 n) (n+1) (n+1) (n+1) (by simp) le_rfl le_rfl (by
    intro x hx; rw [Finset.mem_Icc] at hx; omega)
  have a1 : (Finset.Icc 1 n).filter (fun x => x < n+1) = Finset.Icc 1 n := by
    apply Finset.filter_true_of_mem; intro x hx; rw [Finset.mem_Icc] at hx; omega
  have a2 : (Finset.Icc 1 n).filter (fun x => n+1 < x ∧ x < n+1) = ∅ := by
    apply Finset.filter_false_of_mem; intro x hx; omega
  rw [a1, a2] at h
  simp only [Nat.card_Icc, Finset.card_empty, Nat.add_sub_cancel] at h
  rw [← h]
  unfold avoidanceCount cnt
  have hcard : (Finset.Icc 1 n).card = n := by simp
  apply Finset.card_bij (fun p _ => wd p)
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    have hnd : (wd p).Nodup := by
      unfold wd
      rw [List.nodup_ofFn]
      intro i j hij
      apply p.injective
      apply Fin.ext
      simpa using hij
    have hset : (wd p).toFinset = Finset.Icc 1 n := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [List.mem_toFinset] at hx
        simp only [wd, List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        rw [Finset.mem_Icc]
        have := (p i).isLt
        omega
      · rw [List.toFinset_card_of_nodup hnd]; simp [wd]
    have hbd : ∀ x ∈ wd p, 0 < x ∧ x < n+1 := by
      intro x hx
      rw [← List.mem_toFinset, hset, Finset.mem_Icc] at hx
      omega
    refine ⟨(mem_LF n _ _ hcard).2 ⟨hnd, hset⟩, ?_⟩
    rw [good_iff _ _ _ _ le_rfl le_rfl (fun x hx => by have := hbd x hx; omega) hnd]
    have hq := (allowed_iff p).1 hp.2
    refine ⟨hq, ?_, ?_, ?_⟩
    · rw [q3_iff]
      intro b c d e hs ht
      have := hbd b (hs.subset (by simp)); omega
    · rw [q2_iff]
      intro b c d hs ht
      have := hbd b (hs.subset (by simp)); omega
    · rw [q1_iff]
      intro b c hs ht
      have := hbd b (hs.subset (by simp)); omega
  · intro p _ q _ hpq
    simp only [wd] at hpq
    have := List.ofFn_injective hpq
    ext i
    have h := congrFun this i
    simpa using h
  · intro l hl
    rw [Finset.mem_filter, mem_LF n _ _ hcard] at hl
    obtain ⟨⟨hn, hs⟩, hg⟩ := hl
    have hbd : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n := by
      intro x hx
      rw [← List.mem_toFinset, hs, Finset.mem_Icc] at hx
      exact hx
    have hlen : l.length = n := by
      rw [← List.toFinset_card_of_nodup hn, hs, hcard]
    let f : Fin n → Fin n := fun i => ⟨l.get (i.cast hlen.symm) - 1, by
      have := hbd _ (l.get_mem (i.cast hlen.symm)); have := i.isLt; omega⟩
    have hf : Function.Injective f := by
      intro i j hij
      have h1 : l.get (i.cast hlen.symm) - 1 = l.get (j.cast hlen.symm) - 1 := congrArg Fin.val hij
      have h2 := hbd _ (l.get_mem (i.cast hlen.symm))
      have h3 := hbd _ (l.get_mem (j.cast hlen.symm))
      have h4 : l.get (i.cast hlen.symm) = l.get (j.cast hlen.symm) := by omega
      have := (List.nodup_iff_injective_get.1 hn) h4
      exact Fin.ext (by simpa using congrArg Fin.val this)
    let p : Perm n := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
    have hp : wd p = l := by
      apply List.ext_get
      · simp [wd, hlen]
      · intro i h1 h2
        simp only [wd, List.get_ofFn]
        have := hbd _ (l.get_mem ⟨i, h2⟩)
        show l.get _ - 1 + 1 = _
        have : l.get ⟨i, h2⟩ - 1 + 1 = l.get ⟨i, h2⟩ := by omega
        exact this
    refine ⟨p, ?_, hp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [allowed_iff, hp]
    exact ((good_iff l _ _ _ le_rfl le_rfl (fun x hx => by have := hbd x hx; omega) hn).1 hg).1

abbrev LR := AddMonoidAlgebra ℝ (ℤ×ℤ×ℤ)
noncomputable def mo (a b c : ℤ) : LR := AddMonoidAlgebra.single (a,b,c) 1
lemma mo_mul (a b c a' b' c' : ℤ) : mo a b c * mo a' b' c' = mo (a+a') (b+b') (c+c') := by
  simp [mo, AddMonoidAlgebra.single_mul_single]
lemma mo_one : mo 0 0 0 = 1 := rfl
lemma mo_pow (a b c : ℤ) (n : ℕ) : mo a b c ^ n = mo (n*a) (n*b) (n*c) := by
  induction n with
  | zero => simp [mo_one]
  | succ n ih => rw [pow_succ, ih, mo_mul]; congr 1 <;> push_cast <;> ring
noncomputable def CT : LR →ₗ[ℝ] ℝ where
  toFun f := f.coeff 0
  map_add' f g := by simp
  map_smul' r f := by simp
lemma CT_mo (a b c : ℤ) : CT (mo a b c) = if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0 := by
  change (Finsupp.single (a,b,c) (1:ℝ)) 0 = _
  rw [Finsupp.single_apply]
  congr 1
  simp [Prod.ext_iff]
lemma LR_ext {V : Type*} [AddCommGroup V] [Module ℝ V] (f g : LR →ₗ[ℝ] V) (h : ∀ a b c, f (mo a b c) = g (mo a b c)) : f = g := by
  apply AddMonoidAlgebra.lhom_ext'
  rintro ⟨a,b,c⟩
  ext
  exact h a b c
noncomputable def s12 : LR ≃ₐ[ℝ] LR := AddMonoidAlgebra.domCongr ℝ ℝ
  { toFun := fun p => (p.2.1, p.1, p.2.2), invFun := fun p => (p.2.1, p.1, p.2.2), left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
noncomputable def s23 : LR ≃ₐ[ℝ] LR := AddMonoidAlgebra.domCongr ℝ ℝ
  { toFun := fun p => (p.1, p.2.2, p.2.1), invFun := fun p => (p.1, p.2.2, p.2.1), left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
lemma s12_mo (a b c : ℤ) : s12 (mo a b c) = mo b a c := by simp [s12, mo]
lemma s23_mo (a b c : ℤ) : s23 (mo a b c) = mo a c b := by simp [s23, mo]
lemma CT_s12 (f : LR) : CT (s12 f) = CT f := by
  have : CT ∘ₗ s12.toAlgHom.toLinearMap = CT := by
    apply LR_ext
    intro a b c
    show CT (s12 (mo a b c)) = _
    rw [s12_mo, CT_mo, CT_mo]
    congr 1
    apply propext; tauto
  exact LinearMap.congr_fun this f
lemma CT_s23 (f : LR) : CT (s23 f) = CT f := by
  have : CT ∘ₗ s23.toAlgHom.toLinearMap = CT := by
    apply LR_ext
    intro a b c
    show CT (s23 (mo a b c)) = _
    rw [s23_mo, CT_mo, CT_mo]
    congr 1
    apply propext; tauto
  exact LinearMap.congr_fun this f

noncomputable def x1 : LR := mo 1 0 0
noncomputable def x2 : LR := mo 0 1 0
noncomputable def x3 : LR := mo 0 0 1
noncomputable def y1 : LR := mo (-1) 0 0
noncomputable def y2 : LR := mo 0 (-1) 0
noncomputable def y3 : LR := mo 0 0 (-1)
lemma xy1 : x1 * y1 = 1 := by simp [x1, y1, mo_mul, mo_one]
lemma xy2 : x2 * y2 = 1 := by simp [x2, y2, mo_mul, mo_one]
lemma xy3 : x3 * y3 = 1 := by simp [x3, y3, mo_mul, mo_one]
noncomputable def ak {R : Type*} [CommRing R] (k : ℕ) (a b c : R) : R :=
  b*c^(k+2) - a*c^(k+2) - c*b^(k+2) + a*b^(k+2) + c*a^(k+2) - b*a^(k+2)
noncomputable def Ak (k : ℕ) : LR := ak k x1 x2 x3 * y2 * y3^2
noncomputable def e1 : LR := x1 + x2 + x3

lemma coeff_divX_iter {R : Type*} [CommRing R] (k n : ℕ) (P : Polynomial R) :
    (Polynomial.divX^[k] P).coeff n = P.coeff (n+k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Polynomial.coeff_divX, ih]; congr 1; omega

noncomputable def dE {R : Type*} [CommRing R] (e : R) (k : ℕ) : Polynomial R →ₗ[R] R where
  toFun P := (Polynomial.divX^[k] P).eval e
  map_add' P Q := by
    rw [← Polynomial.eval_add]; congr 1; ext n
    simp only [coeff_divX_iter, Polynomial.coeff_add]
  map_smul' c P := by
    rw [RingHom.id_apply, ← Polynomial.eval_smul]; congr 1; ext n
    simp only [coeff_divX_iter, Polynomial.coeff_smul]

lemma dE_map {R S : Type*} [CommRing R] [CommRing S] (s : R →+* S) (e : R) (k : ℕ) (P : Polynomial R) :
    s (dE e k P) = dE (s e) k (P.map s) := by
  have : Polynomial.divX^[k] (P.map s) = (Polynomial.divX^[k] P).map s := by
    ext n; simp only [coeff_divX_iter, Polynomial.coeff_map]
  show s ((Polynomial.divX^[k] P).eval e) = (Polynomial.divX^[k] (P.map s)).eval (s e)
  rw [this, Polynomial.eval_map, Polynomial.eval₂_at_apply]

lemma dE_step {R : Type*} [CommRing R] (e : R) (k : ℕ) (P : Polynomial R) :
    e * dE e (k+1) P = dE e k P - P.coeff k := by
  show e * (Polynomial.divX^[k+1] P).eval e = (Polynomial.divX^[k] P).eval e - P.coeff k
  have h := Polynomial.divX_mul_X_add (Polynomial.divX^[k] P)
  have h2 := congrArg (Polynomial.eval e) h
  rw [Function.iterate_succ_apply', ← h2, coeff_divX_iter]
  simp
  ring

lemma dE_X_mul {R : Type*} [CommRing R] (e : R) (k : ℕ) (P : Polynomial R) :
    dE e (k+1) (Polynomial.X * P) = dE e k P := by
  show (Polynomial.divX^[k+1] _).eval e = (Polynomial.divX^[k] P).eval e
  congr 1
  ext n
  rw [coeff_divX_iter, coeff_divX_iter, ← add_assoc, Polynomial.coeff_X_mul]

noncomputable def Ph {R : Type*} [CommRing R] (y1 y2 y3 : R) (a b c : ℕ) : Polynomial R :=
  (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2 + Polynomial.X * Polynomial.C y1)^a
   * (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2)^b
   * (1 + Polynomial.X * Polynomial.C y3)^c

lemma Ph_map {R S : Type*} [CommRing R] [CommRing S] (s : R →+* S) (y1 y2 y3 : R) (a b c : ℕ) :
    (Ph y1 y2 y3 a b c).map s = Ph (s y1) (s y2) (s y3) a b c := by
  simp [Ph]

noncomputable def Vk (k a b c : ℕ) : ℝ := CT (dE e1 k (Ph y1 y2 y3 a b c) * Ak k)

lemma T1 (a b c : ℕ) : Polynomial.X * ∑ i ∈ Finset.range a, Ph y1 y2 y3 i (a-1-i+b) c
    = x1 • (Ph y1 y2 y3 a b c - Ph y1 y2 y3 0 (a+b) c) := by
  have h := geom_sum₂_mul (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2 + Polynomial.X * Polynomial.C y1)
    (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2) a
  have hC : Polynomial.C x1 * Polynomial.C y1 = (1 : Polynomial LR) := by rw [← Polynomial.C_mul, xy1, Polynomial.C_1]
  have hs : ∑ i ∈ Finset.range a, Ph y1 y2 y3 i (a-1-i+b) c =
     (∑ i ∈ Finset.range a, (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2 + Polynomial.X * Polynomial.C y1)^i *
    (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2)^(a-1-i)) * ((1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2)^b * (1 + Polynomial.X * Polynomial.C y3)^c) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Ph, pow_add]; ring
  rw [hs, Polynomial.smul_eq_C_mul]
  simp only [Ph, pow_add, pow_zero, one_mul]
  generalize (∑ i ∈ Finset.range a, (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2 + Polynomial.X * Polynomial.C y1)^i *
    (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2)^(a-1-i)) = S at *
  generalize (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2 + Polynomial.X * Polynomial.C y1)^a = P at *
  generalize (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2)^a = Q at *
  generalize ((1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2)^b) = U at *
  generalize ((1 + Polynomial.X * Polynomial.C y3)^c) = U' at *
  linear_combination (Polynomial.C x1 * U * U') * h - (S * Polynomial.X * U * U') * hC

lemma T2 (a b c : ℕ) : Polynomial.X * ∑ i ∈ Finset.range b, Ph y1 y2 y3 a i (b-1-i+c)
    = x2 • (Ph y1 y2 y3 a b c - Ph y1 y2 y3 a 0 (b+c)) := by
  have h := geom_sum₂_mul (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2)
    (1 + Polynomial.X * Polynomial.C y3) b
  have hC : Polynomial.C x2 * Polynomial.C y2 = (1 : Polynomial LR) := by rw [← Polynomial.C_mul, xy2, Polynomial.C_1]
  have hs : ∑ i ∈ Finset.range b, Ph y1 y2 y3 a i (b-1-i+c) =
     (∑ i ∈ Finset.range b, (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2)^i *
    (1 + Polynomial.X * Polynomial.C y3)^(b-1-i)) * ((1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2 + Polynomial.X * Polynomial.C y1)^a * (1 + Polynomial.X * Polynomial.C y3)^c) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Ph, pow_add]; ring
  rw [hs, Polynomial.smul_eq_C_mul]
  simp only [Ph, pow_add, pow_zero, mul_one]
  generalize (∑ i ∈ Finset.range b, (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2)^i *
    (1 + Polynomial.X * Polynomial.C y3)^(b-1-i)) = S at *
  generalize (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2 + Polynomial.X * Polynomial.C y1)^a = P at *
  generalize (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2)^b = Q at *
  generalize ((1 + Polynomial.X * Polynomial.C y3)^b) = U at *
  generalize ((1 + Polynomial.X * Polynomial.C y3)^c) = U' at *
  linear_combination (Polynomial.C x2 * P * U') * h - (S * Polynomial.X * P * U') * hC

lemma T3 (a b c : ℕ) : Polynomial.X * ∑ i ∈ Finset.range c, Ph y1 y2 y3 a b i
    = x3 • (Ph y1 y2 y3 a b c - Ph y1 y2 y3 a b 0) := by
  have h := geom_sum_mul (1 + Polynomial.X * Polynomial.C y3) c
  have hC : Polynomial.C x3 * Polynomial.C y3 = (1 : Polynomial LR) := by rw [← Polynomial.C_mul, xy3, Polynomial.C_1]
  simp only [Ph]
  rw [← Finset.mul_sum, Polynomial.smul_eq_C_mul]
  simp only [pow_zero, mul_one]
  generalize (∑ i ∈ Finset.range c, (1 + Polynomial.X * Polynomial.C y3)^i) = S at *
  generalize (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2 + Polynomial.X * Polynomial.C y1)^a = P at *
  generalize (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2)^b = Q at *
  generalize ((1 + Polynomial.X * Polynomial.C y3)^c) = U at *
  linear_combination (Polynomial.C x3 * P * Q) * h - (S * Polynomial.X * P * Q) * hC

noncomputable def iot : AddMonoidAlgebra ℝ (ℕ×ℤ×ℤ) →ₐ[ℝ] LR :=
  AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ
    { toFun := fun p => ((p.1:ℤ), p.2.1, p.2.2), map_zero' := rfl, map_add' := by rintro ⟨a,b,c⟩ ⟨a',b',c'⟩; simp }

lemma iot_s (a : ℕ) (b c : ℤ) : iot (AddMonoidAlgebra.single (a,b,c) 1) = mo a b c := by
  simp [iot, mo]

lemma CT_iot (f : AddMonoidAlgebra ℝ (ℕ×ℤ×ℤ)) : CT (x1 * iot f) = 0 := by
  have : (CT ∘ₗ LinearMap.mulLeft ℝ x1) ∘ₗ iot.toLinearMap = 0 := by
    apply AddMonoidAlgebra.lhom_ext'
    rintro ⟨a,b,c⟩
    ext
    show CT (x1 * iot (AddMonoidAlgebra.single (a,b,c) 1)) = 0
    rw [iot_s, x1, mo_mul, CT_mo, if_neg]
    omega
  exact LinearMap.congr_fun this f

lemma kill1 (k n c : ℕ) : CT (x1 * dE e1 (k+1) (Ph y1 y2 y3 0 n c) * Ak k) = 0 := by
  let z1 : AddMonoidAlgebra ℝ (ℕ×ℤ×ℤ) := AddMonoidAlgebra.single (1,0,0) 1
  let z2 : AddMonoidAlgebra ℝ (ℕ×ℤ×ℤ) := AddMonoidAlgebra.single (0,1,0) 1
  let z3 : AddMonoidAlgebra ℝ (ℕ×ℤ×ℤ) := AddMonoidAlgebra.single (0,0,1) 1
  let w2 : AddMonoidAlgebra ℝ (ℕ×ℤ×ℤ) := AddMonoidAlgebra.single (0,-1,0) 1
  let w3 : AddMonoidAlgebra ℝ (ℕ×ℤ×ℤ) := AddMonoidAlgebra.single (0,0,-1) 1
  have h1 : iot z1 = x1 := iot_s _ _ _
  have h2 : iot z2 = x2 := iot_s _ _ _
  have h3 : iot z3 = x3 := iot_s _ _ _
  have h4 : iot w2 = y2 := iot_s _ _ _
  have h5 : iot w3 = y3 := iot_s _ _ _
  have h := dE_map iot.toRingHom (z1+z2+z3) (k+1) (Ph 0 w2 w3 0 n c)
  have hp : (Ph 0 w2 w3 0 n c).map iot.toRingHom = Ph y1 y2 y3 0 n c := by
    rw [Ph_map]
    show Ph (iot 0) (iot w2) (iot w3) 0 n c = _
    rw [h4, h5]
    simp [Ph]
  rw [hp] at h
  have he : iot.toRingHom (z1+z2+z3) = e1 := by
    show iot (z1+z2+z3) = e1
    rw [map_add, map_add, h1, h2, h3, e1]
  rw [he] at h
  have := CT_iot (dE (z1+z2+z3) (k+1) (Ph 0 w2 w3 0 n c) * (ak k z1 z2 z3 * w2 * w3^2))
  rw [map_mul iot] at this
  have h' : iot (dE (z1+z2+z3) (k+1) (Ph 0 w2 w3 0 n c)) = dE e1 (k+1) (Ph y1 y2 y3 0 n c) := h
  rw [h'] at this
  rw [← this]
  congr 1
  rw [mul_assoc]
  congr 2
  simp only [ak, map_mul, map_add, map_sub, map_pow, h1, h2, h3, h4, h5, Ak]

lemma s12_x : s12 x1 = x2 ∧ s12 x2 = x1 ∧ s12 x3 = x3 ∧ s12 y1 = y2 ∧ s12 y2 = y1 ∧ s12 y3 = y3 :=
  ⟨s12_mo _ _ _, s12_mo _ _ _, s12_mo _ _ _, s12_mo _ _ _, s12_mo _ _ _, s12_mo _ _ _⟩
lemma s23_x : s23 x1 = x1 ∧ s23 x2 = x3 ∧ s23 x3 = x2 ∧ s23 y1 = y1 ∧ s23 y2 = y3 ∧ s23 y3 = y2 :=
  ⟨s23_mo _ _ _, s23_mo _ _ _, s23_mo _ _ _, s23_mo _ _ _, s23_mo _ _ _, s23_mo _ _ _⟩

lemma s12_dE (k a n : ℕ) : s12 (dE e1 k (Ph y1 y2 y3 a 0 n)) = dE e1 k (Ph y1 y2 y3 a 0 n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := s12_x
  have h := dE_map s12.toAlgHom.toRingHom e1 k (Ph y1 y2 y3 a 0 n)
  rw [Ph_map] at h
  have h' : s12 (dE e1 k (Ph y1 y2 y3 a 0 n)) = dE (s12 e1) k (Ph (s12 y1) (s12 y2) (s12 y3) a 0 n) := h
  have he : s12 e1 = e1 := by rw [e1, map_add, map_add, h1, h2, h3]; ring
  have hP : Ph y2 y1 y3 a 0 n = Ph y1 y2 y3 a 0 n := by
    simp only [Ph, pow_zero]
    rw [show (1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y1 + Polynomial.X * Polynomial.C y2 : Polynomial LR) = 1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2 + Polynomial.X * Polynomial.C y1 by ring]
  rw [h', he, h4, h5, h6, hP]

lemma s23_dE (k a n : ℕ) : s23 (dE e1 k (Ph y1 y2 y3 a n 0)) = dE e1 k (Ph y1 y2 y3 a n 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := s23_x
  have h := dE_map s23.toAlgHom.toRingHom e1 k (Ph y1 y2 y3 a n 0)
  rw [Ph_map] at h
  have h' : s23 (dE e1 k (Ph y1 y2 y3 a n 0)) = dE (s23 e1) k (Ph (s23 y1) (s23 y2) (s23 y3) a n 0) := h
  have he : s23 e1 = e1 := by rw [e1, map_add, map_add, h1, h2, h3]; ring
  have hP : Ph y1 y3 y2 a n 0 = Ph y1 y2 y3 a n 0 := by
    simp only [Ph, pow_zero]
    rw [show (1 + Polynomial.X * Polynomial.C y2 + Polynomial.X * Polynomial.C y3 : Polynomial LR) = 1 + Polynomial.X * Polynomial.C y3 + Polynomial.X * Polynomial.C y2 by ring]
  rw [h', he, h4, h5, h6, hP]

lemma kill2 (k a n : ℕ) : CT (x2 * dE e1 (k+1) (Ph y1 y2 y3 a 0 n) * Ak k) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := s12_x
  have hF := s12_dE (k+1) a n
  generalize dE e1 (k+1) (Ph y1 y2 y3 a 0 n) = F at *
  have e : x2 * F * Ak k = F * ak k x1 x2 x3 * y3^2 := by
    rw [Ak]; linear_combination (F * ak k x1 x2 x3 * y3^2) * xy2
  rw [e]
  have hs := CT_s12 (F * ak k x1 x2 x3 * y3^2)
  have hs2 : s12 (F * ak k x1 x2 x3 * y3^2) = - (F * ak k x1 x2 x3 * y3^2) := by
    simp only [ak, map_mul, map_add, map_sub, map_pow, h1, h2, h3, h6, hF]
    ring
  rw [hs2, map_neg] at hs
  linarith

lemma kill3 (k a n : ℕ) : CT (x3 * dE e1 (k+1) (Ph y1 y2 y3 a n 0) * Ak k) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := s23_x
  have hF := s23_dE (k+1) a n
  generalize dE e1 (k+1) (Ph y1 y2 y3 a n 0) = F at *
  have e : x3 * F * Ak k = F * ak k x1 x2 x3 * (y2 * y3) := by
    rw [Ak]; linear_combination (F * ak k x1 x2 x3 * y2 * y3) * xy3
  rw [e]
  have hs := CT_s23 (F * ak k x1 x2 x3 * (y2 * y3))
  have hs2 : s23 (F * ak k x1 x2 x3 * (y2 * y3)) = - (F * ak k x1 x2 x3 * (y2 * y3)) := by
    simp only [ak, map_mul, map_add, map_sub, map_pow, h1, h2, h3, h5, h6, hF]
    ring
  rw [hs2, map_neg] at hs
  linarith

noncomputable def kap : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] LR := MvPolynomial.aeval ![y1, y2, y3]
noncomputable def rho : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] Polynomial ℝ := MvPolynomial.aeval ![0, 0, Polynomial.X]

lemma mo_congr {a b c a' b' c' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c') : mo a b c = mo a' b' c' := by rw [h1, h2, h3]

lemma Ak_mo (k : ℕ) : Ak k = mo 0 0 k - mo 1 (-1) k - mo 0 (k+1) (-1) + mo 1 (k+1) (-2)
    + mo (k+2) (-1) (-1) - mo (k+2) 0 (-2) := by
  have h0 : x2*x3^(k+2) * y2 * y3^2 = mo 0 0 k := by
    simp only [x1, x2, x3, y2, y3, mo_pow, mo_mul]
    exact mo_congr (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have h1 : x1*x3^(k+2) * y2 * y3^2 = mo 1 (-1) k := by
    simp only [x1, x2, x3, y2, y3, mo_pow, mo_mul]
    exact mo_congr (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have h2 : x3*x2^(k+2) * y2 * y3^2 = mo 0 (k+1) (-1) := by
    simp only [x1, x2, x3, y2, y3, mo_pow, mo_mul]
    exact mo_congr (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have h3 : x1*x2^(k+2) * y2 * y3^2 = mo 1 (k+1) (-2) := by
    simp only [x1, x2, x3, y2, y3, mo_pow, mo_mul]
    exact mo_congr (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have h4 : x3*x1^(k+2) * y2 * y3^2 = mo (k+2) (-1) (-1) := by
    simp only [x1, x2, x3, y2, y3, mo_pow, mo_mul]
    exact mo_congr (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have h5 : x2*x1^(k+2) * y2 * y3^2 = mo (k+2) 0 (-2) := by
    simp only [x1, x2, x3, y2, y3, mo_pow, mo_mul]
    exact mo_congr (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, Ak, ak]
  ring

lemma mv_ext (f g : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ)
    (h : ∀ s, f (MvPolynomial.monomial s 1) = g (MvPolynomial.monomial s 1)) : f = g := by
  apply LinearMap.ext
  intro p
  rw [p.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have : MvPolynomial.monomial s (p.coeff s) = (p.coeff s) • MvPolynomial.monomial s (1:ℝ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, map_smul, h]

lemma CT_kap (k : ℕ) (q : MvPolynomial (Fin 3) ℝ) : CT (kap q * Ak k) = q.coeff (Finsupp.single 2 k) := by
  have : (CT ∘ₗ LinearMap.mulRight ℝ (Ak k)) ∘ₗ kap.toLinearMap = MvPolynomial.lcoeff ℝ (Finsupp.single 2 k) := by
    apply mv_ext
    intro s
    show CT (kap (MvPolynomial.monomial s 1) * Ak k) = (MvPolynomial.monomial s (1:ℝ)).coeff (Finsupp.single 2 k)
    rw [MvPolynomial.coeff_monomial]
    have : kap (MvPolynomial.monomial s 1) = mo (-(s 0)) (-(s 1)) (-(s 2)) := by
      rw [kap, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      simp [y1, y2, y3, mo_pow, mo_mul]
      exact one_mul _
    rw [this, Ak_mo]
    simp only [mul_add, mul_sub, mo_mul, map_add, map_sub, CT_mo]
    rw [if_neg (show ¬ (-(s 0:ℤ) + 0 = 0 ∧ -(s 1:ℤ) + (k+1) = 0 ∧ -(s 2:ℤ) + (-1) = 0) by omega),
      if_neg (show ¬ (-(s 0:ℤ) + 1 = 0 ∧ -(s 1:ℤ) + (-1) = 0 ∧ -(s 2:ℤ) + k = 0) by omega),
      if_neg (show ¬ (-(s 0:ℤ) + 1 = 0 ∧ -(s 1:ℤ) + (k+1) = 0 ∧ -(s 2:ℤ) + (-2) = 0) by omega),
      if_neg (show ¬ (-(s 0:ℤ) + (k+2) = 0 ∧ -(s 1:ℤ) + (-1) = 0 ∧ -(s 2:ℤ) + (-1) = 0) by omega),
      if_neg (show ¬ (-(s 0:ℤ) + (k+2) = 0 ∧ -(s 1:ℤ) + 0 = 0 ∧ -(s 2:ℤ) + (-2) = 0) by omega)]
    simp only [sub_zero, add_zero]
    congr 1
    apply propext
    constructor
    · rintro ⟨a, b, c⟩
      ext i
      fin_cases i <;> simp <;> omega
    · rintro rfl
      simp
  exact LinearMap.congr_fun this q

lemma rho_coeff (k : ℕ) (q : MvPolynomial (Fin 3) ℝ) : (rho q).coeff k = q.coeff (Finsupp.single 2 k) := by
  have : (Polynomial.lcoeff ℝ k) ∘ₗ rho.toLinearMap = MvPolynomial.lcoeff ℝ (Finsupp.single 2 k) := by
    apply mv_ext
    intro s
    show (rho (MvPolynomial.monomial s 1)).coeff k = (MvPolynomial.monomial s (1:ℝ)).coeff (Finsupp.single 2 k)
    rw [MvPolynomial.coeff_monomial]
    have : rho (MvPolynomial.monomial s 1) = 0^(s 0) * 0^(s 1) * Polynomial.X^(s 2) := by
      rw [rho, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      simp
    rw [this]
    by_cases h0 : s 0 = 0
    · by_cases h1 : s 1 = 0
      · rw [h0, h1]
        simp only [pow_zero, one_mul, Polynomial.coeff_X_pow]
        congr 1
        apply propext
        constructor
        · intro h
          ext i
          fin_cases i <;> simp [h0, h1, h]
        · rintro rfl; simp
      · rw [if_neg (by rintro rfl; simp at h1), zero_pow h1]; simp
    · rw [if_neg (by rintro rfl; simp at h0), zero_pow h0]; simp
  exact LinearMap.congr_fun this q

lemma source (k a b c : ℕ) : CT ((Ph y1 y2 y3 a b c).coeff k * Ak k) = ((a+b+c).choose k : ℝ) := by
  have h : Ph y1 y2 y3 a b c = (Ph (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) a b c).map kap.toRingHom := by
    rw [Ph_map]
    show _ = Ph (kap (MvPolynomial.X 0)) (kap (MvPolynomial.X 1)) (kap (MvPolynomial.X 2)) a b c
    simp [kap]
  rw [h, Polynomial.coeff_map]
  show CT (kap _ * Ak k) = _
  rw [CT_kap, ← rho_coeff]
  have h2 := Polynomial.coeff_map rho.toRingHom (p := Ph (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) a b c) k
  rw [Ph_map] at h2
  have h3 : Ph (rho.toRingHom (MvPolynomial.X 0)) (rho.toRingHom (MvPolynomial.X 1)) (rho.toRingHom (MvPolynomial.X 2)) a b c
     = (1 + Polynomial.X * Polynomial.C Polynomial.X)^(a+b+c) := by
    show Ph (rho (MvPolynomial.X 0)) (rho (MvPolynomial.X 1)) (rho (MvPolynomial.X 2)) a b c = _
    simp [rho, Ph, pow_add]
  rw [h3] at h2
  have h4 : ((1 + Polynomial.X * Polynomial.C Polynomial.X : Polynomial (Polynomial ℝ))^(a+b+c)).coeff k
      = ((a+b+c).choose k : Polynomial ℝ) * Polynomial.X^k := by
    have : (1 + Polynomial.X * Polynomial.C Polynomial.X : Polynomial (Polynomial ℝ))^(a+b+c) =
        ((1 + Polynomial.X)^(a+b+c) : Polynomial (Polynomial ℝ)).comp (Polynomial.C Polynomial.X * Polynomial.X) := by
      rw [show (Polynomial.X * Polynomial.C Polynomial.X : Polynomial (Polynomial ℝ)) = Polynomial.C Polynomial.X * Polynomial.X from mul_comm _ _]
      simp
    rw [this, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_one_add_X_pow]
  have h5 : rho ((Ph (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) a b c).coeff k) = ((a+b+c).choose k : Polynomial ℝ) * Polynomial.X^k := by
    rw [← h4, h2]; rfl
  rw [h5]
  rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul]
  simp

lemma Vk_rec (k a b c : ℕ) : Vk k a b c = (∑ i ∈ Finset.range a, Vk k i (a-1-i+b) c)
    + (∑ i ∈ Finset.range b, Vk k a i (b-1-i+c)) + (∑ i ∈ Finset.range c, Vk k a b i) + ((a+b+c).choose k : ℝ) := by
  have h1 : ∑ i ∈ Finset.range a, Vk k i (a-1-i+b) c = CT (x1 * dE e1 (k+1) (Ph y1 y2 y3 a b c) * Ak k) := by
    simp only [Vk]
    rw [← map_sum, ← Finset.sum_mul, ← map_sum, ← dE_X_mul, T1, map_smul, map_sub, smul_eq_mul, mul_sub, sub_mul, map_sub, kill1, sub_zero]
  have h2 : ∑ i ∈ Finset.range b, Vk k a i (b-1-i+c) = CT (x2 * dE e1 (k+1) (Ph y1 y2 y3 a b c) * Ak k) := by
    simp only [Vk]
    rw [← map_sum, ← Finset.sum_mul, ← map_sum, ← dE_X_mul, T2, map_smul, map_sub, smul_eq_mul, mul_sub, sub_mul, map_sub, kill2, sub_zero]
  have h3 : ∑ i ∈ Finset.range c, Vk k a b i = CT (x3 * dE e1 (k+1) (Ph y1 y2 y3 a b c) * Ak k) := by
    simp only [Vk]
    rw [← map_sum, ← Finset.sum_mul, ← map_sum, ← dE_X_mul, T3, map_smul, map_sub, smul_eq_mul, mul_sub, sub_mul, map_sub, kill3, sub_zero]
  rw [h1, h2, h3, ← source, Vk]
  have hs := dE_step e1 k (Ph y1 y2 y3 a b c)
  generalize dE e1 (k+1) (Ph y1 y2 y3 a b c) = D at *
  generalize dE e1 k (Ph y1 y2 y3 a b c) = E at *
  have he : E = x1 * D + x2 * D + x3 * D + (Ph y1 y2 y3 a b c).coeff k := by
    rw [e1] at hs
    linear_combination - hs
  rw [he]
  simp only [add_mul, map_add]

lemma cmp_up (X : ℕ → ℕ → ℕ → ℝ) (r : ℕ → ℝ) (h0 : r 0 = 1) (hr : ∀ s, 0 ≤ r (s+1))
    (hX : ∀ a b c, X a b c = (∑ i ∈ Finset.range a, X i (a-1-i+b) c)
    + (∑ i ∈ Finset.range b, X a i (b-1-i+c)) + (∑ i ∈ Finset.range c, X a b i) + r (a+b+c)) :
    ∀ m a b c, a + b + c ≤ m → (W m a b c : ℝ) ≤ X a b c := by
  intro m
  induction m with
  | zero =>
    intro a b c h
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    rw [hX]; simp [W, h0]
  | succ m ih =>
    intro a b c h
    rw [hX]
    by_cases hs : a + b + c = 0
    · obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
      simp [W, h0]
    · obtain ⟨s, hs'⟩ := Nat.exists_eq_succ_of_ne_zero hs
      have := hr s
      simp only [W, hs, if_false]
      push_cast
      rw [hs']
      have g1 : ∑ i ∈ Finset.range a, (W m i (a-1-i+b) c : ℝ) ≤ ∑ i ∈ Finset.range a, X i (a-1-i+b) c :=
        Finset.sum_le_sum (fun i hi => ih _ _ _ (by rw [Finset.mem_range] at hi; omega))
      have g2 : ∑ i ∈ Finset.range b, (W m a i (b-1-i+c) : ℝ) ≤ ∑ i ∈ Finset.range b, X a i (b-1-i+c) :=
        Finset.sum_le_sum (fun i hi => ih _ _ _ (by rw [Finset.mem_range] at hi; omega))
      have g3 : ∑ i ∈ Finset.range c, (W m a b i : ℝ) ≤ ∑ i ∈ Finset.range c, X a b i :=
        Finset.sum_le_sum (fun i hi => ih _ _ _ (by rw [Finset.mem_range] at hi; omega))
      simp only [Nat.succ_eq_add_one] at *
      linarith

lemma cmp_dn (X : ℕ → ℕ → ℕ → ℝ) (r : ℕ → ℝ) (h0 : r 0 = 1) (hr : ∀ s, r (s+1) ≤ 0)
    (hX : ∀ a b c, X a b c = (∑ i ∈ Finset.range a, X i (a-1-i+b) c)
    + (∑ i ∈ Finset.range b, X a i (b-1-i+c)) + (∑ i ∈ Finset.range c, X a b i) + r (a+b+c)) :
    ∀ m a b c, a + b + c ≤ m → X a b c ≤ (W m a b c : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro a b c h
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    rw [hX]; simp [W, h0]
  | succ m ih =>
    intro a b c h
    rw [hX]
    by_cases hs : a + b + c = 0
    · obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
      simp [W, h0]
    · obtain ⟨s, hs'⟩ := Nat.exists_eq_succ_of_ne_zero hs
      have := hr s
      simp only [W, hs, if_false]
      push_cast
      rw [hs']
      have g1 : ∑ i ∈ Finset.range a, X i (a-1-i+b) c ≤ ∑ i ∈ Finset.range a, (W m i (a-1-i+b) c : ℝ) :=
        Finset.sum_le_sum (fun i hi => ih _ _ _ (by rw [Finset.mem_range] at hi; omega))
      have g2 : ∑ i ∈ Finset.range b, X a i (b-1-i+c) ≤ ∑ i ∈ Finset.range b, (W m a i (b-1-i+c) : ℝ) :=
        Finset.sum_le_sum (fun i hi => ih _ _ _ (by rw [Finset.mem_range] at hi; omega))
      have g3 : ∑ i ∈ Finset.range c, X a b i ≤ ∑ i ∈ Finset.range c, (W m a b i : ℝ) :=
        Finset.sum_le_sum (fun i hi => ih _ _ _ (by rw [Finset.mem_range] at hi; omega))
      simp only [Nat.succ_eq_add_one] at *
      linarith

lemma XK_rec (K a b c : ℕ) : (∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * Vk k a b c) =
    (∑ i ∈ Finset.range a, ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * Vk k i (a-1-i+b) c)
    + (∑ i ∈ Finset.range b, ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * Vk k a i (b-1-i+c))
    + (∑ i ∈ Finset.range c, ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * Vk k a b i)
    + ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * ((a+b+c).choose k : ℝ) := by
  rw [Finset.sum_comm (s := Finset.range a), Finset.sum_comm (s := Finset.range b), Finset.sum_comm (s := Finset.range c),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Vk_rec k a b c, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma alt0 (K : ℕ) : ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * ((0:ℕ).choose k : ℝ) = 1 := by
  rw [Finset.sum_range_succ']
  simp

lemma altS (K s : ℕ) : ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * ((s+1:ℕ).choose k : ℝ) = (-1)^K * (s.choose K : ℝ) := by
  have := @Int.alternating_sum_range_choose_eq_choose s K
  exact_mod_cast this

lemma W_le (K n : ℕ) (hK : Even K) : (W n n 0 0 : ℝ) ≤ ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * Vk k n 0 0 := by
  apply cmp_up (fun a b c => ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * Vk k a b c)
    (fun s => ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * (s.choose k : ℝ)) (alt0 K) _ (fun a b c => XK_rec K a b c) n n 0 0 (by omega)
  intro s
  show 0 ≤ ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * ((s+1:ℕ).choose k : ℝ)
  rw [altS, hK.neg_one_pow]; positivity

lemma le_W (K n : ℕ) (hK : Odd K) : ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * Vk k n 0 0 ≤ (W n n 0 0 : ℝ) := by
  apply cmp_dn (fun a b c => ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * Vk k a b c)
    (fun s => ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * (s.choose k : ℝ)) (alt0 K) _ (fun a b c => XK_rec K a b c) n n 0 0 (by omega)
  intro s
  show ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * ((s+1:ℕ).choose k : ℝ) ≤ 0
  rw [altS, hK.neg_one_pow]
  have : (0:ℝ) ≤ (s.choose K : ℝ) := by positivity
  linarith

lemma gint (β : ℝ) (hβ : 0 < β) (m : ℕ) : MeasureTheory.Integrable (fun x : ℝ => x^m * Real.exp (-β * x^2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hβ (s := (m:ℝ)) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m))
  simpa only [Real.rpow_natCast] using this

lemma gmom (β : ℝ) (hβ : 0 < β) (m : ℕ) : ∫ x : ℝ, x^(m+2) * Real.exp (-β * x^2) = (m+1)/(2*β) * ∫ x : ℝ, x^m * Real.exp (-β * x^2) := by
  have h := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x : ℝ => x^(m+1) * Real.exp (-β * x^2))
    (f' := fun x : ℝ => (m+1) * (x^m * Real.exp (-β * x^2)) - (2*β) * (x^(m+2) * Real.exp (-β * x^2))) (by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => x^(m+1)) ((m+1) * x^m) x := by
        simpa using hasDerivAt_pow (m+1) x
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-β * x^2)) (Real.exp (-β*x^2) * (-β * (2*x))) x := by
        have : HasDerivAt (fun x : ℝ => -β * x^2) (-β * (2*x)) x := by
          simpa using (hasDerivAt_pow 2 x).const_mul (-β)
        exact this.exp
      refine HasDerivAt.congr_deriv (h1.mul h2) ?_
      ring) (((gint β hβ m).const_mul _).sub ((gint β hβ (m+2)).const_mul _)) (gint β hβ (m+1))
  rw [MeasureTheory.integral_sub ((gint β hβ m).const_mul _) ((gint β hβ (m+2)).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

lemma gm0 (β : ℝ) : ∫ x : ℝ, x^0 * Real.exp (-β * x^2) = Real.sqrt (Real.pi/β) := by
  simpa using integral_gaussian β

lemma Jint : MeasureTheory.Integrable (fun p : ℝ × ℝ => (p.1^4 * Real.exp (-(1/5)*p.1^2)) * (p.2^2 * Real.exp (-(3/20)*p.2^2))
    - (1/2) * ((p.1^2 * Real.exp (-(1/5)*p.1^2)) * (p.2^4 * Real.exp (-(3/20)*p.2^2)))
    + (1/16) * ((p.1^0 * Real.exp (-(1/5)*p.1^2)) * (p.2^6 * Real.exp (-(3/20)*p.2^2)))) := by
  have a := gint (1/5) (by norm_num)
  have b := gint (3/20) (by norm_num)
  exact (((a 4).mul_prod (b 2)).sub (((a 2).mul_prod (b 4)).const_mul _)).add (((a 0).mul_prod (b 6)).const_mul _)

noncomputable def Jf (p : ℝ × ℝ) : ℝ := (p.1^2 * p.2^2 * (p.1-p.2)^2) * Real.exp (-(p.1^2+p.2^2+(p.1-p.2)^2)/10)

lemma int_aux (A B C : ℝ × ℝ → ℝ) (hA : MeasureTheory.Integrable A) (hB : MeasureTheory.Integrable B) (hC : MeasureTheory.Integrable C) :
    ∫ p, (A p - B p + C p) = (∫ p, A p) - (∫ p, B p) + ∫ p, C p := by
  rw [← MeasureTheory.integral_sub hA hB]
  exact MeasureTheory.integral_add (hA.sub hB) hC

lemma Jval : ∫ p : ℝ × ℝ, Jf p = 10 * Real.pi / Real.sqrt 3 * (500/9) := by
  have hmp : MeasureTheory.MeasurePreserving (fun z : ℝ × ℝ => (z.1 + z.2/2, z.2)) := by
    have hs : MeasureTheory.MeasurePreserving (fun z : ℝ × ℝ => (z.2, z.1)) := MeasureTheory.Measure.measurePreserving_swap
    have h1 : MeasureTheory.MeasurePreserving (fun z : ℝ × ℝ => (z.1, z.2 + z.1/2)) :=
      MeasureTheory.MeasurePreserving.skew_product (g := fun x y => y + x/2) (MeasureTheory.MeasurePreserving.id _) (by fun_prop)
        (Filter.Eventually.of_forall (fun x => (MeasureTheory.measurePreserving_add_right MeasureTheory.volume (x/2)).map_eq))
    exact hs.comp (h1.comp hs)
  have hcJ : Continuous Jf := by unfold Jf; fun_prop
  have hmap := MeasureTheory.integral_map (f := Jf) hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hcJ.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  rw [hmap]
  have e : (fun z : ℝ × ℝ => Jf (z.1 + z.2/2, z.2)) = (fun p : ℝ × ℝ => (p.1^4 * Real.exp (-(1/5)*p.1^2)) * (p.2^2 * Real.exp (-(3/20)*p.2^2))
    - (1/2) * ((p.1^2 * Real.exp (-(1/5)*p.1^2)) * (p.2^4 * Real.exp (-(3/20)*p.2^2)))
    + (1/16) * ((p.1^0 * Real.exp (-(1/5)*p.1^2)) * (p.2^6 * Real.exp (-(3/20)*p.2^2)))) := by
    ext p
    have : Real.exp (-((p.1+p.2/2)^2+p.2^2+(p.1+p.2/2-p.2)^2)/10) = Real.exp (-(1/5)*p.1^2) * Real.exp (-(3/20)*p.2^2) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [Jf]
    rw [this]; ring
  have a := gint (1/5) (by norm_num)
  have b := gint (3/20) (by norm_num)
  rw [e]
  refine (int_aux _ _ _ ((a 4).mul_prod (b 2)) (((a 2).mul_prod (b 4)).const_mul _) (((a 0).mul_prod (b 6)).const_mul _)).trans ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have p1 := fun i j : ℕ => MeasureTheory.integral_prod_mul (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (ν := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (fun x : ℝ => x^i * Real.exp (-(1/5)*x^2)) (fun x : ℝ => x^j * Real.exp (-(3/20)*x^2))
  have q1 := p1 4 2
  have q2 := p1 2 4
  have q3 := p1 0 6
  rw [← MeasureTheory.Measure.volume_eq_prod] at q1 q2 q3
  rw [q1, q2, q3]
  have m2 := gmom (1/5) (by norm_num) 0
  have m4 := gmom (1/5) (by norm_num) 2
  have n2 := gmom (3/20) (by norm_num) 0
  have n4 := gmom (3/20) (by norm_num) 2
  have n6 := gmom (3/20) (by norm_num) 4
  rw [gm0] at m2 n2
  norm_num only [zero_add] at m2 m4 n2 n4 n6
  have m0 := gm0 (1/5)
  have hsq : Real.sqrt (Real.pi/(1/5)) * Real.sqrt (Real.pi/(3/20)) = 10 * Real.pi / Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by positivity), show Real.pi/(1/5) * (Real.pi/(3/20)) = (10*Real.pi)^2/3 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  norm_num only at m0 hsq ⊢
  rw [n6, n4, m4, m2, n2, m0, ← hsq]
  ring

lemma wlim (a : ℝ) : Filter.Tendsto (fun n : ℕ => (n:ℝ) * (2 - 2*Real.cos (a / Real.sqrt n))) Filter.atTop (nhds (a^2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Filter.Tendsto (fun n : ℕ => (a^4) / (n:ℝ)) Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat _
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ h0
  obtain ⟨N, hN⟩ := exists_nat_ge (a^2)
  filter_upwards [Filter.eventually_ge_atTop (N+1)] with n hn
  have hn' : (N:ℝ)+1 ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by have : (0:ℝ) ≤ N := by positivity
                             linarith
  have hs : (a / Real.sqrt n)^2 = a^2/n := by rw [div_pow, Real.sq_sqrt hnp.le]
  have hle : |a / Real.sqrt n| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, hs, div_le_one hnp]; linarith
  have hc := Real.cos_bound hle
  have h4 : |a / Real.sqrt n|^4 = a^4/n^2 := by
    rw [show |a / Real.sqrt n|^4 = (|a / Real.sqrt n|^2)^2 by ring, sq_abs, hs]; ring
  rw [h4, hs] at hc
  rw [Real.norm_eq_abs]
  have : (n:ℝ) * (2 - 2*Real.cos (a / Real.sqrt n)) - a^2 = -(2*n) * (Real.cos (a / Real.sqrt n) - (1 - a^2/n/2)) := by
    field_simp; ring
  rw [this, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2*n)]
  calc 2*n * |Real.cos (a / Real.sqrt n) - (1 - a^2/n/2)| ≤ 2*n * (a^4/n^2 * (5/96)) := by gcongr
    _ = (a^4/n) * (5/48) := by field_simp; ring
    _ ≤ a^4/n := by have : 0 ≤ a^4/n := by positivity
                    linarith

noncomputable def Gn (k n : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range (n+1), (n.choose (j+k) : ℝ) * t^j

lemma Gn_mul (k n : ℕ) (t : ℝ) : t^k * Gn k n t = (1+t)^n - ∑ j ∈ Finset.range k, (n.choose j : ℝ) * t^j := by
  have h1 : (1+t)^n = ∑ j ∈ Finset.range (k+(n+1)), (n.choose j : ℝ) * t^j := by
    rw [add_comm 1 t, add_pow]
    simp only [one_pow, mul_one]
    rw [← Finset.sum_subset (s₁ := Finset.range (n+1)) (s₂ := Finset.range (k+(n+1)))]
    · apply Finset.sum_congr rfl; intro i _; ring
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i _ hi
      rw [Finset.mem_range] at hi
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [h1, Finset.sum_range_add, Gn, Finset.mul_sum, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro j _
  rw [add_comm k j, pow_add]; ring

lemma Gn_nonneg (k n : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Gn k n t := Finset.sum_nonneg (fun j _ => by positivity)

lemma Gn_le (k n : ℕ) (t : ℝ) (ht : 0 ≤ t) : Gn k n t ≤ (1 + max t 1)^n := by
  have h1 : Gn k n t ≤ Gn k n (max t 1) := by
    apply Finset.sum_le_sum; intro j _
    have := le_max_left t 1
    gcongr
  have hm : (1:ℝ) ≤ max t 1 := le_max_right _ _
  have h2 := Gn_mul k n (max t 1)
  have h3 : 0 ≤ ∑ j ∈ Finset.range k, (n.choose j : ℝ) * (max t 1)^j := Finset.sum_nonneg (fun j _ => by positivity)
  have h4 : Gn k n (max t 1) ≤ (max t 1)^k * Gn k n (max t 1) :=
    le_mul_of_one_le_left (Gn_nonneg _ _ _ (by linarith)) (one_le_pow₀ hm)
  linarith

lemma Gn_lim (k : ℕ) (t : ℕ → ℝ) (Q : ℝ) (h0 : ∀ n, 0 ≤ t n) (h9 : ∀ n, t n ≤ 9)
    (hQ : Filter.Tendsto (fun n : ℕ => (n:ℝ) * (9 - t n)) Filter.atTop (nhds Q)) :
    Filter.Tendsto (fun n : ℕ => Gn k n (t n) / 10^n) Filter.atTop (nhds (Real.exp (-Q/10) / 9^k)) := by
  have ht : Filter.Tendsto t Filter.atTop (nhds 9) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n:ℝ) * (9 - t n) * (1/(n:ℝ))) Filter.atTop (nhds (Q*0)) :=
      hQ.mul tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun n : ℕ => 9 - (n:ℝ) * (9 - t n) * (1/(n:ℝ))) Filter.atTop (nhds (9 - Q*0)) := h1.const_sub 9
    rw [mul_zero, sub_zero] at h2
    apply h2.congr'
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have h1 : Filter.Tendsto (fun n : ℕ => ((1 + t n)^n) / 10^n) Filter.atTop (nhds (Real.exp (-Q/10))) := by
    have := Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n => -(9 - t n)/10) (t := -Q/10) (by
      have := (hQ.neg).div_const 10
      apply this.congr; intro n; ring)
    apply this.congr
    intro n
    rw [← div_pow]; congr 1; ring
  have h2 : Filter.Tendsto (fun n : ℕ => (∑ j ∈ Finset.range k, (n.choose j : ℝ) * (t n)^j) / 10^n) Filter.atTop (nhds 0) := by
    simp only [Finset.sum_div]
    rw [show (0:ℝ) = ∑ j ∈ Finset.range k, 0 by simp]
    apply tendsto_finsetSum
    intro j _
    have h3 : Filter.Tendsto (fun n : ℕ => (9:ℝ)^j * ((n:ℝ)^j / 10^n)) Filter.atTop (nhds (9^j * 0)) :=
      (tendsto_pow_const_div_const_pow_of_one_lt j (by norm_num)).const_mul _
    rw [mul_zero] at h3
    apply squeeze_zero _ _ h3
    · intro n; have := h0 n; positivity
    · intro n
      have a1 : (n.choose j : ℝ) ≤ (n:ℝ)^j := by exact_mod_cast Nat.choose_le_pow n j
      have a2 : (t n)^j ≤ 9^j := pow_le_pow_left₀ (h0 n) (h9 n) j
      have a3 : 0 ≤ (t n)^j := pow_nonneg (h0 n) j
      rw [← mul_div_assoc, mul_comm ((9:ℝ)^j)]
      gcongr
  have h3 := (h1.sub h2).div (ht.pow k) (by positivity)
  rw [sub_zero] at h3
  apply h3.congr'
  have : ∀ᶠ n in Filter.atTop, 0 < t n := ht.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [this] with n hn
  have := Gn_mul k n (t n)
  show ((1 + t n)^n/10^n - (∑ j ∈ Finset.range k, (n.choose j : ℝ) * (t n)^j)/10^n) / (t n)^k = _
  rw [← sub_div, ← this]
  field_simp

noncomputable def nu : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)

instance nuFin : MeasureTheory.IsFiniteMeasure nu := by unfold nu; infer_instance

lemma nu_mass : (nu Set.univ).toReal = 2 * Real.pi := by
  have := Real.pi_pos
  rw [nu, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  ring

lemma nu_ii (f : ℝ → ℂ) : ∫ x, f x ∂nu = ∫ x in (-Real.pi)..Real.pi, f x := by
  have := Real.pi_pos
  rw [nu, intervalIntegral.integral_of_le (by linarith)]

lemma e1d (p : ℤ) : ∫ x, Complex.exp (((p * x : ℝ) : ℂ) * Complex.I) ∂nu = if p = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, MeasureTheory.integral_const, MeasureTheory.measureReal_def, nu_mass]
    simp
  · rw [nu_ii]
    have hc : (p : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    have e : ∀ x : ℝ, Complex.exp (((p * x : ℝ) : ℂ) * Complex.I) = Complex.exp ((p : ℂ) * Complex.I * x) := by
      intro x; congr 1; push_cast; ring
    simp only [e]
    rw [this, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨p, by push_cast; ring⟩

noncomputable def ev (t : ℝ × ℝ × ℝ) : LR →ₐ[ℝ] ℂ := AddMonoidAlgebra.lift ℝ ℂ (ℤ×ℤ×ℤ)
  { toFun := fun p => Complex.exp (((p.toAdd.1 * t.1 : ℝ) : ℂ) * Complex.I) * (Complex.exp (((p.toAdd.2.1 * t.2.1 : ℝ) : ℂ) * Complex.I) * Complex.exp (((p.toAdd.2.2 * t.2.2 : ℝ) : ℂ) * Complex.I))
    map_one' := by simp
    map_mul' := fun p q => by
      simp only [← Complex.exp_add]
      congr 1
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
      push_cast
      ring }

lemma ev_single (t : ℝ × ℝ × ℝ) (a b c : ℤ) (r : ℝ) : ev t (AddMonoidAlgebra.single (a,b,c) r) =
    r • (Complex.exp (((a * t.1 : ℝ) : ℂ) * Complex.I) * (Complex.exp (((b * t.2.1 : ℝ) : ℂ) * Complex.I) * Complex.exp (((c * t.2.2 : ℝ) : ℂ) * Complex.I))) := by
  rw [ev, AddMonoidAlgebra.lift_single]; rfl

lemma ev_cont (f : LR) : Continuous (fun t => ev t f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; exact continuous_const
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | single m r =>
    obtain ⟨a, b, c⟩ := m
    simp only [ev_single]
    fun_prop

lemma ev_per1 (f : LR) (a b c : ℝ) : ev (a + 2*Real.pi, b, c) f = ev (a, b, c) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m r =>
    obtain ⟨p, q, s⟩ := m
    simp only [ev_single]
    congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨p, by push_cast; ring⟩

lemma ev_per2 (f : LR) (a b c : ℝ) : ev (a, b + 2*Real.pi, c) f = ev (a, b, c) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m r =>
    obtain ⟨p, q, s⟩ := m
    simp only [ev_single]
    congr 3
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨q, by push_cast; ring⟩

lemma cint2 {f : ℝ × ℝ → ℂ} (hf : Continuous f) : MeasureTheory.Integrable f (nu.prod nu) := by
  rw [nu, MeasureTheory.Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

lemma cint3 {f : ℝ × ℝ × ℝ → ℂ} (hf : Continuous f) : MeasureTheory.Integrable f (nu.prod (nu.prod nu)) := by
  rw [nu, MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))

lemma ev_int (f : LR) : ∫ t, ev t f ∂(nu.prod (nu.prod nu)) = (((2*Real.pi)^3 * CT f : ℝ) : ℂ) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; simp
  | add x y hx hy =>
    simp only [map_add]
    rw [MeasureTheory.integral_add (cint3 (ev_cont x)) (cint3 (ev_cont y)), hx, hy]
    push_cast; ring
  | single m r =>
    obtain ⟨a, b, c⟩ := m
    simp only [ev_single]
    rw [MeasureTheory.integral_smul]
    have h1 := MeasureTheory.integral_prod_mul (μ := nu) (ν := nu.prod nu) (fun x : ℝ => Complex.exp (((a * x : ℝ) : ℂ) * Complex.I))
      (fun q : ℝ × ℝ => Complex.exp (((b * q.1 : ℝ) : ℂ) * Complex.I) * Complex.exp (((c * q.2 : ℝ) : ℂ) * Complex.I))
    have h2 := MeasureTheory.integral_prod_mul (μ := nu) (ν := nu) (fun x : ℝ => Complex.exp (((b * x : ℝ) : ℂ) * Complex.I))
      (fun x : ℝ => Complex.exp (((c * x : ℝ) : ℂ) * Complex.I))
    rw [h2, e1d, e1d, e1d] at h1
    rw [h1]
    have : (AddMonoidAlgebra.single (a,b,c) r : LR) = r • mo a b c := by simp [mo]
    rw [this, map_smul, CT_mo]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]
    ring

lemma per_shift (f : ℝ → ℂ) (hf : ∀ x, f (x + 2*Real.pi) = f x) (c : ℝ) : ∫ x, f (x - c) ∂nu = ∫ x, f x ∂nu := by
  rw [nu_ii, nu_ii, intervalIntegral.integral_comp_sub_right]
  have h : Function.Periodic f (2*Real.pi) := hf
  have := h.intervalIntegral_add_eq (-Real.pi - c) (-Real.pi)
  rw [show -Real.pi - c + 2*Real.pi = Real.pi - c by ring, show -Real.pi + 2*Real.pi = Real.pi by ring] at this
  exact this

lemma red (H : ℝ → ℝ → ℂ) (hc : Continuous (fun p : ℝ × ℝ => H p.1 p.2)) (h1 : ∀ a b, H (a + 2*Real.pi) b = H a b)
    (h2 : ∀ a b, H a (b + 2*Real.pi) = H a b) :
    ∫ t : ℝ × ℝ × ℝ, H (t.1 - t.2.2) (t.2.1 - t.2.2) ∂(nu.prod (nu.prod nu)) = (2*Real.pi) * ∫ p : ℝ × ℝ, H p.1 p.2 ∂(nu.prod nu) := by
  have hI : MeasureTheory.Integrable (fun t : ℝ × ℝ × ℝ => H (t.1 - t.2.2) (t.2.1 - t.2.2)) (nu.prod (nu.prod nu)) := by
    apply cint3
    exact hc.comp (f := fun t : ℝ × ℝ × ℝ => (t.1 - t.2.2, t.2.1 - t.2.2)) (by fun_prop)
  rw [MeasureTheory.integral_prod_symm _ hI]
  have hI2 := hI.integral_prod_right
  have e : ∀ q : ℝ × ℝ, ∫ a, H (a - q.2) (q.1 - q.2) ∂nu = ∫ a, H a (q.1 - q.2) ∂nu := fun q =>
    per_shift (fun a => H a (q.1 - q.2)) (fun x => h1 _ _) q.2
  simp only [e] at hI2 ⊢
  rw [MeasureTheory.integral_prod_symm _ hI2]
  have e2 : ∀ c : ℝ, ∫ b, (∫ a, H a (b - c) ∂nu) ∂nu = ∫ b, (∫ a, H a b ∂nu) ∂nu := fun c =>
    per_shift (fun b => ∫ a, H a b ∂nu) (fun x => by simp only [h2]) c
  simp only [e2]
  rw [MeasureTheory.integral_prod_symm _ (cint2 hc), MeasureTheory.integral_const, MeasureTheory.measureReal_def, nu_mass]
  rw [Complex.real_smul]; push_cast; ring

noncomputable def ff (k n : ℕ) : LR := dE e1 k (Ph y1 y2 y3 n 0 0) * ak k x1 x2 x3 * ak 0 y1 y2 y3

lemma sixV (k n : ℕ) : 6 * Vk k n 0 0 = CT (ff k n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := s12_x
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := s23_x
  have hF := s12_dE k n 0
  have gF := s23_dE k n 0
  rw [ff, Vk, Ak]
  generalize dE e1 k (Ph y1 y2 y3 n 0 0) = F at *
  have hG : s12 (F * ak k x1 x2 x3) = -(F * ak k x1 x2 x3) := by
    simp only [ak, map_mul, map_add, map_sub, map_pow, h1, h2, h3, hF]; ring
  have gG : s23 (F * ak k x1 x2 x3) = -(F * ak k x1 x2 x3) := by
    simp only [ak, map_mul, map_add, map_sub, map_pow, g1, g2, g3, gF]; ring
  rw [show F * (ak k x1 x2 x3 * y2 * y3^2) = (F * ak k x1 x2 x3) * (y2 * y3^2) by ring]
  generalize F * ak k x1 x2 x3 = G at *
  have a1 := CT_s12 (G * (y2 * y3^2))
  have a2 := CT_s23 (G * (y1 * y3^2))
  have a3 := CT_s12 (G * (y1 * y2^2))
  have a4 := CT_s23 (G * (y2 * y1^2))
  have a5 := CT_s23 (G * (y2 * y3^2))
  simp only [map_mul, map_pow, h4, h5, h6, g4, g5, g6, hG, gG, neg_mul, map_neg] at a1 a2 a3 a4 a5
  have : G * ak 0 y1 y2 y3 = G * (y2 * y3^2) - G * (y1 * y3^2) - G * (y3 * y2^2) + G * (y1 * y2^2) + G * (y3 * y1^2) - G * (y2 * y1^2) := by
    simp only [ak]; ring
  rw [this]
  simp only [map_add, map_sub]
  linarith

noncomputable def ex (a : ℝ) : ℂ := Complex.exp ((a:ℂ) * Complex.I)
lemma ex_add (a b : ℝ) : ex (a+b) = ex a * ex b := by
  rw [ex, ex, ex, ← Complex.exp_add]; congr 1; push_cast; ring
lemma ex_neg (a : ℝ) : ex a * ex (-a) = 1 := by rw [← ex_add]; simp [ex]

noncomputable def EE (k n : ℕ) (X1 X2 X3 Y1 Y2 Y3 : ℂ) : ℂ :=
  (Y1+Y2+Y3)^k * (∑ j ∈ Finset.range (n+1), (n.choose (j+k) : ℂ) * ((X1+X2+X3)*(Y1+Y2+Y3))^j) * ak k X1 X2 X3 * ak 0 Y1 Y2 Y3

lemma EE_hom (k n : ℕ) (X1 X2 X3 Y1 Y2 Y3 c d : ℂ) (h : c * d = 1) :
    EE k n (X1*c) (X2*c) (X3*c) (Y1*d) (Y2*d) (Y3*d) = EE k n X1 X2 X3 Y1 Y2 Y3 := by
  have a1 : (X1*c + X2*c + X3*c)*(Y1*d + Y2*d + Y3*d) = (X1+X2+X3)*(Y1+Y2+Y3) := by
    linear_combination ((X1+X2+X3)*(Y1+Y2+Y3)) * h
  have a2 : ak k (X1*c) (X2*c) (X3*c) = c^(k+3) * ak k X1 X2 X3 := by
    simp only [ak, mul_pow]; ring
  have a3 : ak 0 (Y1*d) (Y2*d) (Y3*d) = d^3 * ak 0 Y1 Y2 Y3 := by
    simp only [ak, mul_pow]; ring
  have a4 : (Y1*d + Y2*d + Y3*d)^k = d^k * (Y1+Y2+Y3)^k := by rw [← mul_pow]; congr 1; ring
  have a5 : c^(k+3) * d^(k+3) = 1 := by rw [← mul_pow, h, one_pow]
  rw [EE, a1, a2, a3, a4, EE]
  generalize (∑ j ∈ Finset.range (n+1), (n.choose (j+k) : ℂ) * ((X1+X2+X3)*(Y1+Y2+Y3))^j) = S
  rw [pow_add d] at a5
  linear_combination ((Y1+Y2+Y3)^k * S * ak k X1 X2 X3 * ak 0 Y1 Y2 Y3) * a5

lemma dE_pow (k n : ℕ) (z a b c : ℂ) : dE z k (Ph a b c n 0 0) = (a+b+c)^k * ∑ j ∈ Finset.range (n+1), (n.choose (j+k) : ℂ) * (z*(a+b+c))^j := by
  have hP : Ph a b c n 0 0 = ((1 + Polynomial.X)^n : Polynomial ℂ).comp (Polynomial.C (a+b+c) * Polynomial.X) := by
    simp only [Ph, pow_zero, mul_one, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp, Polynomial.C_add]
    congr 1; ring
  have hco : ∀ j, (Ph a b c n 0 0).coeff j = (n.choose j : ℂ) * (a+b+c)^j := by
    intro j; rw [hP, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_one_add_X_pow]
  show (Polynomial.divX^[k] _).eval z = _
  rw [Polynomial.eval_eq_sum_range' (n := n+1), Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [coeff_divX_iter, hco, pow_add, mul_pow]; ring
  · rw [Nat.lt_succ_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_divX_iter, hco, Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma ev_x (t : ℝ × ℝ × ℝ) : ev t x1 = ex t.1 ∧ ev t x2 = ex t.2.1 ∧ ev t x3 = ex t.2.2 ∧ ev t y1 = ex (-t.1) ∧ ev t y2 = ex (-t.2.1) ∧ ev t y3 = ex (-t.2.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [x1, x2, x3, y1, y2, y3, mo, ev_single] <;> simp [ex]

lemma ev_ff (k n : ℕ) (t : ℝ × ℝ × ℝ) : ev t (ff k n) = EE k n (ex t.1) (ex t.2.1) (ex t.2.2) (ex (-t.1)) (ex (-t.2.1)) (ex (-t.2.2)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ev_x t
  have h := dE_map (ev t).toRingHom e1 k (Ph y1 y2 y3 n 0 0)
  rw [Ph_map] at h
  have h' : ev t (dE e1 k (Ph y1 y2 y3 n 0 0)) = dE (ev t e1) k (Ph (ev t y1) (ev t y2) (ev t y3) n 0 0) := h
  rw [ff, map_mul, map_mul, h', h4, h5, h6, dE_pow, e1, map_add, map_add, h1, h2, h3, EE]
  simp only [ak, map_mul, map_add, map_sub, map_pow, h1, h2, h3, h4, h5, h6]

lemma ev_ff_red (k n : ℕ) (t : ℝ × ℝ × ℝ) : ev t (ff k n) = ev (t.1 - t.2.2, t.2.1 - t.2.2, 0) (ff k n) := by
  rw [ev_ff, ev_ff, ← EE_hom k n _ _ _ _ _ _ (ex (-t.2.2)) (ex t.2.2) (by rw [mul_comm]; exact ex_neg _)]
  simp only [← ex_add]
  congr 1 <;> congr 1 <;> ring

lemma V_int (k n : ℕ) : (((2*Real.pi)^2 * (6 * Vk k n 0 0) : ℝ) : ℂ) = ∫ p : ℝ × ℝ, ev (p.1, p.2, 0) (ff k n) ∂(nu.prod nu) := by
  have h := ev_int (ff k n)
  rw [← sixV] at h
  have h2 : ∫ t, ev t (ff k n) ∂(nu.prod (nu.prod nu)) = ∫ t : ℝ × ℝ × ℝ, ev (t.1 - t.2.2, t.2.1 - t.2.2, 0) (ff k n) ∂(nu.prod (nu.prod nu)) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t => ev_ff_red k n t))
  have hr : ∫ t : ℝ × ℝ × ℝ, ev (t.1 - t.2.2, t.2.1 - t.2.2, 0) (ff k n) ∂(nu.prod (nu.prod nu)) = (2*Real.pi) * ∫ p : ℝ × ℝ, ev (p.1, p.2, 0) (ff k n) ∂(nu.prod nu) :=
    red (fun a b => ev (a, b, 0) (ff k n)) ((ev_cont _).comp (f := fun p : ℝ × ℝ => (p.1, p.2, (0:ℝ))) (by fun_prop)) (fun a b => ev_per1 _ _ _ _) (fun a b => ev_per2 _ _ _ _)
  rw [h2, hr] at h
  have hp : (2*Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this)
  apply mul_left_cancel₀ hp
  rw [h]; push_cast; ring

noncomputable def pk (b c : ℂ) : ℕ → ℂ
  | 0 => 1
  | (k+1) => b * pk b c k + c^(k+1)
noncomputable def hk (a b c : ℂ) : ℕ → ℂ
  | 0 => 1
  | (k+1) => a * hk a b c k + pk b c (k+1)

lemma pk_id (b c : ℂ) (k : ℕ) : pk b c k * (c - b) = c^(k+1) - b^(k+1) := by
  induction k with
  | zero => simp [pk]
  | succ k ih => rw [pk]; linear_combination b * ih

lemma hk_id (a b c : ℂ) (k : ℕ) : hk a b c k * ((b-a)*(c-a)*(c-b)) = ak k a b c := by
  induction k with
  | zero => simp only [hk, ak]; ring
  | succ k ih =>
    have h := pk_id b c (k+1)
    rw [hk]
    simp only [ak] at ih ⊢
    linear_combination a * ih + ((b-a)*(c-a)) * h

lemma pk_one (k : ℕ) : pk 1 1 k = k + 1 := by
  induction k with
  | zero => simp [pk]
  | succ k ih => rw [pk, ih]; push_cast; ring

lemma hk_one (k : ℕ) : hk 1 1 1 k = (k+1)*(k+2)/2 := by
  induction k with
  | zero => simp [hk]
  | succ k ih => rw [hk, ih, pk_one]; push_cast; ring

lemma pk_cont (k : ℕ) (f : ℝ × ℝ → ℂ) (hf : Continuous f) : Continuous (fun p => pk (f p) 1 k) := by
  induction k with
  | zero => simp only [pk]; exact continuous_const
  | succ k ih => simp only [pk]; fun_prop

lemma hk_cont (k : ℕ) (g f : ℝ × ℝ → ℂ) (hg : Continuous g) (hf : Continuous f) : Continuous (fun p => hk (g p) (f p) 1 k) := by
  induction k with
  | zero => simp only [hk]; exact continuous_const
  | succ k ih => simp only [hk]; exact (hg.mul ih).add (pk_cont (k+1) f hf)

noncomputable def wf (x : ℝ) : ℝ := 2 - 2*Real.cos x
noncomputable def Uf (k : ℕ) (p : ℝ × ℝ) : ℂ := (ex (-p.1) + ex (-p.2) + 1)^k * hk (ex p.1) (ex p.2) 1 k

lemma ex_wf (a b : ℝ) : (ex a - ex b) * (ex (-a) - ex (-b)) = (wf (a-b) : ℂ) := by
  have h1 := ex_neg a
  have h2 := ex_neg b
  have h3 : ex a * ex (-b) = ex (a-b) := by rw [← ex_add]; congr 1
  have h4 : ex b * ex (-a) = ex (-(a-b)) := by rw [← ex_add]; congr 1; ring
  have h5 : ex (a-b) + ex (-(a-b)) = 2 * Real.cos (a-b) := by
    rw [Complex.ofReal_cos, Complex.two_cos, ex, ex]
    push_cast; ring_nf
  rw [wf]; push_cast at h5 ⊢
  linear_combination h1 + h2 - h3 - h4 - h5

lemma ev_final (k n : ℕ) (p : ℝ × ℝ) : ev (p.1, p.2, 0) (ff k n) =
    Uf k p * ((wf p.1 * wf p.2 * wf (p.1-p.2) * Gn k n (9 - (wf p.1 + wf p.2 + wf (p.1-p.2))) : ℝ) : ℂ) := by
  have h0 : ex 0 = 1 := by simp [ex]
  have h0' : ex (-0) = 1 := by simp [ex]
  rw [ev_ff]
  simp only [h0, h0']
  have a1 := ex_wf p.1 0
  have a2 := ex_wf p.2 0
  have a3 := ex_wf p.1 p.2
  rw [h0, h0', sub_zero] at a1 a2
  have b1 := ex_neg p.1
  have b2 := ex_neg p.2
  rw [EE, ← hk_id, ← hk_id (k := 0), Uf, Gn]
  have hz : (ex p.1 + ex p.2 + 1) * (ex (-p.1) + ex (-p.2) + 1) = ((9 - (wf p.1 + wf p.2 + wf (p.1-p.2)) : ℝ) : ℂ) := by
    push_cast
    rw [← a1, ← a2, ← a3]
    linear_combination 3 * b1 + 3 * b2
  rw [hz]
  push_cast
  rw [← a1, ← a2, ← a3]
  simp only [hk]
  ring

lemma wf_nonneg (x : ℝ) : 0 ≤ wf x := by have := Real.cos_le_one x; unfold wf; linarith
lemma wf_le (x : ℝ) : wf x ≤ x^2 := by have := Real.one_sub_sq_div_two_le_cos (x := x); unfold wf; linarith
lemma wf_ge (x : ℝ) (h : |x| ≤ Real.pi) : 4 / Real.pi^2 * x^2 ≤ wf x := by
  have := Real.cos_le_one_sub_mul_cos_sq h
  have e : 4 / Real.pi^2 * x^2 = 2 * (2 / Real.pi^2 * x^2) := by ring
  unfold wf; rw [e]; linarith
lemma wt_nonneg (a b : ℝ) : 0 ≤ 9 - (wf a + wf b + wf (a-b)) := by
  have : 9 - (wf a + wf b + wf (a-b)) = (1 + Real.cos a + Real.cos b)^2 + (Real.sin a + Real.sin b)^2 := by
    unfold wf; rw [Real.cos_sub]
    have h1 := Real.sin_sq_add_cos_sq a
    have h2 := Real.sin_sq_add_cos_sq b
    linear_combination -h1 - h2
  rw [this]; positivity

lemma core_bound (k n : ℕ) (a b : ℝ) (ha : |a| ≤ Real.pi) (hb : |b| ≤ Real.pi) :
    Gn k n (9 - (wf a + wf b + wf (a-b))) / 10^n ≤ Real.exp (-(2/(5*Real.pi^2)) * (n * (a^2+b^2))) := by
  have hp := Real.pi_pos
  have h1 := wf_ge a ha
  have h2 := wf_ge b hb
  have h3 := wf_nonneg (a-b)
  have ha2 : a^2 ≤ Real.pi^2 := by rw [← sq_abs]; gcongr
  have hb2 : b^2 ≤ Real.pi^2 := by rw [← sq_abs]; gcongr
  have hm : 1 + max (9 - (wf a + wf b + wf (a-b))) 1 ≤ 10 - 4/Real.pi^2*(a^2+b^2) := by
    have h5 : 4/Real.pi^2*(a^2+b^2) ≤ 8 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    have := max_le (show 9 - (wf a + wf b + wf (a-b)) ≤ 9 - 4/Real.pi^2*(a^2+b^2) by linarith) (show (1:ℝ) ≤ 9 - 4/Real.pi^2*(a^2+b^2) by linarith)
    linarith
  have hle : (1 + max (9 - (wf a + wf b + wf (a-b))) 1)/10 ≤ Real.exp (-(2/(5*Real.pi^2)) * (a^2+b^2)) := by
    have := Real.add_one_le_exp (-(2/(5*Real.pi^2)) * (a^2+b^2))
    have e : (10 - 4/Real.pi^2*(a^2+b^2))/10 = -(2/(5*Real.pi^2)) * (a^2+b^2) + 1 := by field_simp; ring
    calc _ ≤ (10 - 4/Real.pi^2*(a^2+b^2))/10 := by gcongr
      _ ≤ _ := by rw [e]; exact this
  have h0 : 0 ≤ (1 + max (9 - (wf a + wf b + wf (a-b))) 1)/10 := by
    have := le_max_right (9 - (wf a + wf b + wf (a-b))) 1; linarith
  calc _ ≤ (1 + max (9 - (wf a + wf b + wf (a-b))) 1)^n / 10^n := by
        have := Gn_le k n _ (wt_nonneg a b); gcongr
    _ = ((1 + max (9 - (wf a + wf b + wf (a-b))) 1)/10)^n := by rw [div_pow]
    _ ≤ (Real.exp (-(2/(5*Real.pi^2)) * (a^2+b^2)))^n := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma ex_cont : Continuous ex := by unfold ex; fun_prop
lemma Uf_cont (k : ℕ) : Continuous (Uf k) := by
  unfold Uf
  have h := ex_cont
  exact (((h.comp (by fun_prop : Continuous fun p : ℝ × ℝ => -p.1)).add (h.comp (by fun_prop : Continuous fun p : ℝ × ℝ => -p.2))).add continuous_const |>.pow k).mul
    (hk_cont k _ _ (h.comp continuous_fst) (h.comp continuous_snd))

noncomputable def box : Set (ℝ × ℝ) := Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi
lemma box_meas : MeasurableSet box := measurableSet_Ioc.prod measurableSet_Ioc

noncomputable def Phi (k n : ℕ) (p : ℝ × ℝ) : ℂ :=
  (((n:ℝ)^3/10^n : ℝ) : ℂ) * box.indicator (fun q : ℝ × ℝ => ev (q.1, q.2, 0) (ff k n)) ((Real.sqrt n)⁻¹ • p)

lemma Phi_int (k n : ℕ) : ∫ p, Phi k n p = (((24*Real.pi^2) * (Vk k n 0 0 * n^4/10^n) : ℝ) : ℂ) := by
  unfold Phi
  rw [MeasureTheory.integral_const_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  rw [MeasureTheory.Measure.integral_comp_smul MeasureTheory.volume (box.indicator (fun q : ℝ × ℝ => ev (q.1, q.2, 0) (ff k n))),
    MeasureTheory.integral_indicator box_meas]
  have hv := V_int k n
  rw [nu, MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod] at hv
  change _ = ∫ p in box, _ at hv
  rw [← hv]
  have hf : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hR : |(((Real.sqrt n)⁻¹ ^ (Module.finrank ℝ (ℝ × ℝ)))⁻¹)| = (n:ℝ) := by
    rw [hf, inv_pow, inv_inv, Real.sq_sqrt hnp.le, abs_of_pos hnp]
  rw [hR, Complex.real_smul]
  push_cast; ring

lemma Phi_meas (k n : ℕ) : MeasureTheory.AEStronglyMeasurable (Phi k n) := by
  have hc : Continuous (fun q : ℝ × ℝ => ev (q.1, q.2, 0) (ff k n)) :=
    (ev_cont _).comp (f := fun p : ℝ × ℝ => (p.1, p.2, (0:ℝ))) (by fun_prop)
  have h1 := (hc.stronglyMeasurable.indicator box_meas).comp_measurable (measurable_const_smul ((Real.sqrt n)⁻¹) : Measurable (fun p : ℝ × ℝ => (Real.sqrt n)⁻¹ • p))
  exact (h1.const_mul _).aestronglyMeasurable

lemma scaled (n : ℕ) (hn : 0 < n) (a : ℝ) : (n:ℝ) * ((Real.sqrt n)⁻¹ * a)^2 = a^2 := by
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_pow, inv_pow, Real.sq_sqrt hnp.le]; field_simp

lemma Phi_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n p, ‖Phi k n p‖ ≤ C * (2 * ((p.1^4 * Real.exp (-(2/(5*Real.pi^2))*p.1^2)) * (p.2^2 * Real.exp (-(2/(5*Real.pi^2))*p.2^2)))
    + 2 * ((p.1^2 * Real.exp (-(2/(5*Real.pi^2))*p.1^2)) * (p.2^4 * Real.exp (-(2/(5*Real.pi^2))*p.2^2)))) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)).exists_bound_of_continuousOn (Uf_cont k).continuousOn
  have hC0 : 0 ≤ C := by
    have hp := Real.pi_pos
    exact (norm_nonneg _).trans (hC (0,0) ⟨⟨by simp [hp.le], hp.le⟩, ⟨by simp [hp.le], hp.le⟩⟩)
  refine ⟨C, hC0, ?_⟩
  intro n p
  have hnn : 0 ≤ C * (2 * ((p.1^4 * Real.exp (-(2/(5*Real.pi^2))*p.1^2)) * (p.2^2 * Real.exp (-(2/(5*Real.pi^2))*p.2^2)))
    + 2 * ((p.1^2 * Real.exp (-(2/(5*Real.pi^2))*p.1^2)) * (p.2^4 * Real.exp (-(2/(5*Real.pi^2))*p.2^2)))) := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [Phi] using hnn
  by_cases hb : (Real.sqrt n)⁻¹ • p ∈ box
  swap
  · rw [Phi, Set.indicator_of_notMem hb]; simpa using hnn
  rw [Phi, Set.indicator_of_mem hb, ev_final]
  have hU := hC _ (show (Real.sqrt n)⁻¹ • p ∈ _ from ⟨Set.Ioc_subset_Icc_self hb.1, Set.Ioc_subset_Icc_self hb.2⟩)
  have ha' := abs_le.2 (Set.Ioc_subset_Icc_self hb.1)
  have hb' := abs_le.2 (Set.Ioc_subset_Icc_self hb.2)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ha' hb' ⊢
  have s1 := scaled n hn p.1
  have s2 := scaled n hn p.2
  have s3 := scaled n hn (p.1-p.2)
  rw [mul_sub] at s3
  have hcb := core_bound k n _ _ ha' hb'
  rw [mul_add (n:ℝ), s1, s2] at hcb
  set x := (Real.sqrt n)⁻¹ * p.1 with hx
  set y := (Real.sqrt n)⁻¹ * p.2 with hy
  have hGn := Gn_nonneg k n _ (wt_nonneg x y)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have w1 := wf_nonneg x
  have w2 := wf_nonneg y
  have w3 := wf_nonneg (x-y)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have b1 : (n:ℝ) * wf x ≤ p.1^2 := by rw [← s1]; exact mul_le_mul_of_nonneg_left (wf_le x) (by positivity)
  have b2 : (n:ℝ) * wf y ≤ p.2^2 := by rw [← s2]; exact mul_le_mul_of_nonneg_left (wf_le y) (by positivity)
  have b3 : (n:ℝ) * wf (x-y) ≤ (p.1-p.2)^2 := by rw [← s3]; exact mul_le_mul_of_nonneg_left (wf_le _) (by positivity)
  have hE : Real.exp (-(2/(5*Real.pi^2)) * (p.1^2 + p.2^2)) = Real.exp (-(2/(5*Real.pi^2))*p.1^2) * Real.exp (-(2/(5*Real.pi^2))*p.2^2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hE] at hcb
  set E1 := Real.exp (-(2/(5*Real.pi^2))*p.1^2)
  set E2 := Real.exp (-(2/(5*Real.pi^2))*p.2^2)
  have hE1 : 0 < E1 := Real.exp_pos _
  have hE2 : 0 < E2 := Real.exp_pos _
  set G := Gn k n (9 - (wf x + wf y + wf (x-y)))
  calc (n:ℝ)^3/10^n * (‖Uf k ((Real.sqrt n)⁻¹ • p)‖ * (wf x * wf y * wf (x-y) * G))
      = ‖Uf k ((Real.sqrt n)⁻¹ • p)‖ * ((n * wf x) * (n * wf y) * (n * wf (x-y)) * (G / 10^n)) := by ring
    _ ≤ C * ((p.1^2) * (p.2^2) * ((p.1-p.2)^2) * (E1 * E2)) := by gcongr
    _ ≤ C * ((p.1^2) * (p.2^2) * (2*p.1^2 + 2*p.2^2) * (E1 * E2)) := by
        gcongr; nlinarith [sq_nonneg (p.1+p.2)]
    _ = _ := by ring

lemma Uf_zero (k : ℕ) : Uf k 0 = (((k+1)*(k+2)/2 * 3^k : ℝ) : ℂ) := by
  have h0 : ex 0 = 1 := by simp [ex]
  simp only [Uf, Prod.fst_zero, Prod.snd_zero, neg_zero, h0, hk_one]
  push_cast; norm_num; ring

lemma Phi_lim (k : ℕ) (p : ℝ × ℝ) : Filter.Tendsto (fun n => Phi k n p) Filter.atTop
    (nhds ((((k+1)*(k+2)/2/3^k * Jf p : ℝ)) : ℂ)) := by
  have hR : Filter.Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hRp : Filter.Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ • p) Filter.atTop (nhds 0) := by
    simpa using hR.smul_const p
  have hU : Filter.Tendsto (fun n : ℕ => Uf k ((Real.sqrt n)⁻¹ • p)) Filter.atTop (nhds (Uf k 0)) :=
    ((Uf_cont k).tendsto 0).comp hRp
  have hw : ∀ a : ℝ, Filter.Tendsto (fun n : ℕ => (n:ℝ) * wf ((Real.sqrt n)⁻¹ * a)) Filter.atTop (nhds (a^2)) := by
    intro a
    apply (wlim a).congr
    intro n; unfold wf; rw [div_eq_inv_mul]
  have w1 := hw p.1
  have w2 := hw p.2
  have w3 := hw (p.1-p.2)
  simp only [mul_sub] at w3
  have hG := Gn_lim k (fun n : ℕ => 9 - (wf ((Real.sqrt n)⁻¹ * p.1) + wf ((Real.sqrt n)⁻¹ * p.2) + wf ((Real.sqrt n)⁻¹ * p.1 - (Real.sqrt n)⁻¹ * p.2)))
    (p.1^2 + p.2^2 + (p.1-p.2)^2) (fun n => wt_nonneg _ _) (fun n => by
      have a1 := wf_nonneg ((Real.sqrt n)⁻¹ * p.1)
      have a2 := wf_nonneg ((Real.sqrt n)⁻¹ * p.2)
      have a3 := wf_nonneg ((Real.sqrt n)⁻¹ * p.1 - (Real.sqrt n)⁻¹ * p.2)
      linarith) (by
      apply ((w1.add w2).add w3).congr
      intro n; ring)
  have hre := ((w1.mul w2).mul w3).mul hG
  have hall := hU.mul ((Complex.continuous_ofReal.tendsto _).comp hre)
  have hval : Uf k 0 * ((p.1^2 * p.2^2 * (p.1-p.2)^2 * (Real.exp (-(p.1^2 + p.2^2 + (p.1-p.2)^2)/10) / 9^k) : ℝ) : ℂ) = (((k+1)*(k+2)/2/3^k * Jf p : ℝ) : ℂ) := by
    rw [Uf_zero, ← Complex.ofReal_mul]
    congr 1
    rw [Jf, show (9:ℝ)^k = 3^k * 3^k by rw [← mul_pow]; norm_num]
    field_simp
  rw [hval] at hall
  apply hall.congr'
  have hbox : box ∈ nhds (0 : ℝ × ℝ) := by
    have hp := Real.pi_pos
    exact prod_mem_nhds (Ioc_mem_nhds (by simpa using hp) hp) (Ioc_mem_nhds (by simpa using hp) hp)
  filter_upwards [hRp.eventually hbox] with n hn
  have hn' : (Real.sqrt n)⁻¹ • p ∈ box := hn
  rw [Phi, Set.indicator_of_mem hn', ev_final]
  simp only [Function.comp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast; ring

lemma Vlim (k : ℕ) : Filter.Tendsto (fun n : ℕ => (24*Real.pi^2) * (Vk k n 0 0 * n^4/10^n)) Filter.atTop
    (nhds ((k+1)*(k+2)/2/3^k * (10 * Real.pi / Real.sqrt 3 * (500/9)))) := by
  obtain ⟨C, hC0, hC⟩ := Phi_bound k
  have hp := Real.pi_pos
  have g := gint (2/(5*Real.pi^2)) (by positivity)
  have h := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun p : ℝ × ℝ => C * (2 * ((p.1^4 * Real.exp (-(2/(5*Real.pi^2))*p.1^2)) * (p.2^2 * Real.exp (-(2/(5*Real.pi^2))*p.2^2)))
    + 2 * ((p.1^2 * Real.exp (-(2/(5*Real.pi^2))*p.1^2)) * (p.2^4 * Real.exp (-(2/(5*Real.pi^2))*p.2^2)))))
    (fun n => Phi_meas k n)
    (((((g 4).mul_prod (g 2)).const_mul 2).add (((g 2).mul_prod (g 4)).const_mul 2)).const_mul C)
    (fun n => Filter.Eventually.of_forall (fun p => hC n p))
    (Filter.Eventually.of_forall (fun p => Phi_lim k p))
  simp only [Phi_int] at h
  have hr : ∫ p : ℝ × ℝ, (((k+1)*(k+2)/2/3^k * Jf p : ℝ) : ℂ) = (((k+1)*(k+2)/2/3^k * (10 * Real.pi / Real.sqrt 3 * (500/9)) : ℝ) : ℂ) := by
    refine (integral_ofReal (𝕜 := ℂ) (f := fun p : ℝ × ℝ => ((k:ℝ)+1)*(k+2)/2/3^k * Jf p)).trans ?_
    rw [MeasureTheory.integral_const_mul, Jval]; rfl
  rw [hr] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  simpa only [Function.comp_def, Complex.ofReal_re] using h2

lemma SK (K : ℕ) : ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * (((k:ℝ)+1)*(k+2)/2/3^k) = 27/64 + (1/8*((K:ℝ)^2 * (-1/3)^K) + 9/16 * ((K:ℝ)^1 * (-1/3)^K) + 37/64 * ((K:ℝ)^0 * (-1/3)^K)) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (-1:ℝ)^(K+1) * (((K+1:ℕ):ℝ)+1) * (((K+1:ℕ):ℝ)+2)/2/3^(K+1) = (-1/3)^(K+1) * ((K+2)*(K+3)/2) := by
      rw [div_pow]; push_cast; ring
    have h' : (-1:ℝ)^(K+1) * ((((K+1:ℕ):ℝ)+1) * (((K+1:ℕ):ℝ)+2)/2/3^(K+1)) = (-1/3)^(K+1) * ((K+2)*(K+3)/2) := by
      rw [← h]; ring
    rw [h', pow_succ (-1/3 : ℝ)]
    push_cast
    ring

lemma SK_lim : Filter.Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * (((k:ℝ)+1)*(k+2)/2/3^k)) Filter.atTop (nhds (27/64)) := by
  simp only [SK]
  have h := fun j : ℕ => tendsto_pow_const_mul_const_pow_of_abs_lt_one j (r := (-1/3 : ℝ)) (by rw [abs_lt]; constructor <;> norm_num)
  have := ((((h 2).const_mul (1/8)).add ((h 1).const_mul (9/16))).add ((h 0).const_mul (37/64))).const_add (27/64)
  simpa using this

lemma Xlim (K : ℕ) : Filter.Tendsto (fun n : ℕ => (24*Real.pi^2) * ((∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * Vk k n 0 0) * n^4/10^n)) Filter.atTop
    (nhds ((∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * (((k:ℝ)+1)*(k+2)/2/3^k)) * (10 * Real.pi / Real.sqrt 3 * (500/9)))) := by
  rw [Finset.sum_mul]
  have := tendsto_finsetSum (Finset.range (K+1)) (fun k _ => (Vlim k).const_mul ((-1:ℝ)^k))
  have h2 : ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * (((k:ℝ)+1)*(k+2)/2/3^k * (10 * Real.pi / Real.sqrt 3 * (500/9))) = ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * (((k:ℝ)+1)*(k+2)/2/3^k) * (10 * Real.pi / Real.sqrt 3 * (500/9)) :=
    Finset.sum_congr rfl (fun k _ => by ring)
  rw [h2] at this
  apply this.congr
  intro n
  rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

lemma Wlim : Filter.Tendsto (fun n : ℕ => (24*Real.pi^2) * ((W n n 0 0 : ℝ) * n^4/10^n)) Filter.atTop
    (nhds (27/64 * (10 * Real.pi / Real.sqrt 3 * (500/9)))) := by
  have hS := SK_lim.mul_const (10 * Real.pi / Real.sqrt 3 * (500/9))
  have he : Filter.Tendsto (fun m : ℕ => 2*m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun m => show m ≤ 2*m by omega) Filter.tendsto_id
  have ho : Filter.Tendsto (fun m : ℕ => 2*m+1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun m => show m ≤ 2*m+1 by omega) Filter.tendsto_id
  have hpi := Real.pi_pos
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨m, hm⟩ := ((hS.comp ho).eventually (lt_mem_nhds hb)).exists
    filter_upwards [(Xlim (2*m+1)).eventually (lt_mem_nhds hm)] with n hn
    refine lt_of_lt_of_le hn ?_
    have := le_W (2*m+1) n ⟨m, rfl⟩
    gcongr
  · intro b hb
    obtain ⟨m, hm⟩ := ((hS.comp he).eventually (gt_mem_nhds hb)).exists
    filter_upwards [(Xlim (2*m)).eventually (gt_mem_nhds hm)] with n hn
    refine lt_of_le_of_lt ?_ hn
    have := W_le (2*m) n ⟨m, by ring⟩
    gcongr

end Prove2MeLargestTerminalAvoidance.Proof_explicit_leading_term

open Prove2MeLargestTerminalAvoidance.Proof_explicit_leading_term

theorem Prove2MeLargestTerminalAvoidance.explicit_leading_term :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n 4 5 : ℝ) /
      scale (625*Real.sqrt 3/(192*Real.pi)) 10 4 n) Filter.atTop (nhds 1) := by
  have h := Wlim.div_const (24*Real.pi^2 * (625*Real.sqrt 3/(192*Real.pi)))
  have hp := Real.pi_pos
  have h3 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv : 27/64 * (10 * Real.pi / Real.sqrt 3 * (500/9)) / (24*Real.pi^2 * (625*Real.sqrt 3/(192*Real.pi))) = 1 := by
    field_simp
    rw [hs]
    norm_num
  rw [hv] at h
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  rw [avoid_eq_W, scale, Real.rpow_neg hnp.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp
