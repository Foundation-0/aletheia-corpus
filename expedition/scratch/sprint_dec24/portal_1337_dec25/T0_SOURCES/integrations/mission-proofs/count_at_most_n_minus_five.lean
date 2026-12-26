-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeStackSortingPassCount.Proof_count_at_most_n_minus_five.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeStackSortingPassCount

open Prove2MeStackSortingPassCount

open scoped BigOperators

namespace Prove2MeStackSortingPassCount.Proof_count_at_most_n_minus_five

def stp (p : List ℕ × List ℕ) (x : ℕ) : List ℕ × List ℕ :=
  ((accept x p.1).1, p.2 ++ (accept x p.1).2)

def TT (w : List ℕ) : List ℕ := (w.foldl stp ([], [])).2
def KK (w : List ℕ) : List ℕ := (w.foldl stp ([], [])).1

theorem west_eq (w : List ℕ) : west w = TT w ++ KK w := rfl

theorem stp_out (v : List ℕ) : ∀ (s o : List ℕ),
    v.foldl stp (s, o) = ((v.foldl stp (s, [])).1, o ++ (v.foldl stp (s, [])).2) := by
  induction v with
  | nil => intro s o; simp
  | cons x v ih =>
    intro s o
    simp only [List.foldl_cons, stp]
    rw [ih, ih (accept x s).1 ([] ++ (accept x s).2)]
    simp

theorem accept_spec (x : ℕ) (s : List ℕ) :
    ∃ r, (accept x s).1 = x :: r ∧ s = (accept x s).2 ++ r := by
  induction s with
  | nil => exact ⟨[], by simp [accept]⟩
  | cons y s ih =>
    obtain ⟨r, h1, h2⟩ := ih
    by_cases h : y < x
    · refine ⟨r, ?_, ?_⟩
      · simp [accept, h, h1]
      · simp only [accept, h, if_true, List.cons_append]
        rw [← h2]
    · exact ⟨y :: s, by simp [accept, h]⟩

theorem accept_small (a : ℕ) (s : List ℕ) (h : ∀ x ∈ s, a < x) :
    accept a s = (a :: s, []) := by
  cases s with
  | nil => rfl
  | cons y s =>
    have := h y (by simp)
    simp [accept, not_lt.mpr this.le]

theorem run_perm (w : List ℕ) : (TT w ++ KK w).Perm w := by
  induction w using List.reverseRecOn with
  | nil => simp [TT, KK]
  | append_singleton w x ih =>
    obtain ⟨r, h1, h2⟩ := accept_spec x (KK w)
    have e1 : TT (w ++ [x]) = TT w ++ (accept x (KK w)).2 := by
      simp [TT, KK, stp]
    have e2 : KK (w ++ [x]) = x :: r := by
      rw [← h1]; simp [KK, stp]
    rw [e1, e2]
    rw [h2] at ih
    refine (List.perm_middle.trans ?_).trans (List.perm_append_singleton x w).symm
    exact List.Perm.cons _ (by simpa using ih)

theorem TT_app (u v : List ℕ) :
    TT (u ++ v) = TT u ++ (v.foldl stp (KK u, [])).2 ∧
    KK (u ++ v) = (v.foldl stp (KK u, [])).1 := by
  have := stp_out v (KK u) (TT u)
  constructor
  · simp only [TT, List.foldl_append]
    exact congrArg Prod.snd this
  · show (List.foldl stp ([], []) (u ++ v)).1 = _
    rw [List.foldl_append]
    have h2 := congrArg Prod.fst this
    exact h2

theorem KK_mem {w : List ℕ} {x : ℕ} (h : x ∈ KK w) : x ∈ w :=
  (run_perm w).mem_iff.1 (by simp [h])
theorem TT_mem {w : List ℕ} {x : ℕ} (h : x ∈ TT w) : x ∈ w :=
  (run_perm w).mem_iff.1 (by simp [h])

theorem ins_end (u : List ℕ) (a : ℕ) (hu : ∀ x ∈ u, a < x) :
    TT (u ++ [a]) = TT u ∧ KK (u ++ [a]) = a :: KK u := by
  obtain ⟨h1, h2⟩ := TT_app u [a]
  rw [h1, h2]
  simp [stp, accept_small a (KK u) (fun x hx => hu x (KK_mem hx))]

theorem ins_mid (u v : List ℕ) (a x : ℕ) (hu : ∀ x ∈ u, a < x) (hx : a < x) :
    ∃ r, TT (u ++ x :: v) = TT u ++ r ∧ TT (u ++ a :: x :: v) = TT u ++ a :: r ∧
      KK (u ++ a :: x :: v) = KK (u ++ x :: v) := by
  refine ⟨((x :: v).foldl stp (KK u, [])).2, (TT_app _ _).1, ?_, ?_⟩
  · have h := (TT_app (u ++ [a]) (x :: v)).1
    rw [(ins_end u a hu).1, (ins_end u a hu).2] at h
    simp only [List.append_assoc, List.singleton_append] at h
    rw [h]
    simp only [List.foldl_cons, stp, accept, hx, if_true, List.nil_append]
    rw [stp_out v _ (a :: _), stp_out v _ (accept x (KK u)).2]
    simp
  · have h := (TT_app (u ++ [a]) (x :: v)).2
    rw [(ins_end u a hu).2] at h
    simp only [List.append_assoc, List.singleton_append] at h
    rw [h, (TT_app _ _).2]
    simp only [List.foldl_cons, stp, accept, hx, if_true, List.nil_append]
    rw [stp_out v _ (a :: _), stp_out v _ (accept x (KK u)).2]

def mf : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | f + 1, x :: w => 1 + mf f (TT (x :: w))

def mm (w : List ℕ) : ℕ := mf w.length w

theorem KK_ne {w : List ℕ} (h : w ≠ []) : KK w ≠ [] := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton w x ih =>
    obtain ⟨r, h1, h2⟩ := accept_spec x (KK w)
    have e2 : KK (w ++ [x]) = x :: r := by
      rw [← h1]; simp [KK, stp]
    simp [e2]

theorem TT_len (w : List ℕ) : (TT w).length + (KK w).length = w.length := by
  simpa using (run_perm w).length_eq

theorem TT_lt {w : List ℕ} (h : w ≠ []) : (TT w).length < w.length := by
  have := TT_len w
  have := List.length_pos_iff.2 (KK_ne h)
  omega

theorem mf_stable (f : ℕ) : ∀ (g : ℕ) (w : List ℕ), w.length ≤ f → w.length ≤ g → mf f w = mf g w := by
  induction f with
  | zero =>
    intro g w h _
    have : w = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    cases g <;> rfl
  | succ f ih =>
    intro g w h1 h2
    cases w with
    | nil => cases g <;> rfl
    | cons x w =>
      have := TT_lt (w := x :: w) (by simp)
      simp only [List.length_cons] at *
      cases g with
      | zero => omega
      | succ g =>
        simp only [mf]
        rw [ih g _ (by omega) (by omega)]

theorem mm_nil : mm [] = 0 := rfl

theorem mm_ne {w : List ℕ} (h : w ≠ []) : mm w = 1 + mm (TT w) := by
  cases w with
  | nil => exact absurd rfl h
  | cons x w =>
    have := TT_lt (w := x :: w) (by simp)
    simp only [List.length_cons] at this
    show 1 + mf w.length _ = 1 + mf _ _
    rw [mf_stable w.length _ _ (by omega) le_rfl]

theorem mm_le (n : ℕ) : ∀ w : List ℕ, w.length ≤ n → mm w ≤ w.length := by
  induction n with
  | zero =>
    intro w h
    have : w = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [mm_nil]
  | succ n ih =>
    intro w h
    by_cases hw : w = []
    · subst hw; simp [mm_nil]
    · have := TT_lt hw
      have := ih (TT w) (by omega)
      rw [mm_ne hw]; omega

theorem TT_pre (u v : List ℕ) : ∃ r, TT (u ++ v) = TT u ++ r := ⟨_, (TT_app u v).1⟩

theorem mm_mono (n : ℕ) : ∀ u v : List ℕ, (u ++ v).length ≤ n → mm u ≤ mm (u ++ v) := by
  induction n with
  | zero =>
    intro u v h
    have : u = [] := List.length_eq_zero_iff.1 (by simp at h; simp [h])
    subst this; simp [mm_nil]
  | succ n ih =>
    intro u v h
    by_cases hu : u = []
    · subst hu; simp [mm_nil]
    · have hw : u ++ v ≠ [] := by simp [hu]
      obtain ⟨r, hr⟩ := TT_pre u v
      have h1 := TT_lt hw
      rw [mm_ne hu, mm_ne hw]
      rw [hr] at h1 ⊢
      have := ih (TT u) r (by omega)
      omega

theorem mm_pos {w : List ℕ} (h : w ≠ []) : 0 < mm w := by rw [mm_ne h]; omega

theorem mm_ins_lt (n : ℕ) : ∀ (u v : List ℕ) (a : ℕ), (u ++ v).length ≤ n → (∀ x ∈ u ++ v, a < x) →
    mm u < mm (u ++ v) → mm (u ++ a :: v) = mm (u ++ v) + 1 := by
  induction n with
  | zero =>
    intro u v a h _ h2
    have : u ++ v = [] := List.length_eq_zero_iff.1 (by omega)
    rw [this, mm_nil] at h2; omega
  | succ n ih =>
    intro u v a h ha h2
    cases v with
    | nil => simp at h2
    | cons x v =>
      have hw : u ++ x :: v ≠ [] := by simp
      obtain ⟨r, h3, h4, -⟩ := ins_mid u v a x (fun y hy => ha y (by simp [hy])) (ha x (by simp))
      have h1 := TT_lt hw
      have hm : ∀ y ∈ TT u ++ r, a < y := fun y hy => ha y (TT_mem (h3 ▸ hy))
      rw [mm_ne (by simp : u ++ a :: x :: v ≠ []), mm_ne hw, h4, h3]
      rw [mm_ne hw, h3] at h2
      rw [h3] at h1
      by_cases hz : TT u ++ r = []
      · obtain ⟨z1, z2⟩ := List.append_eq_nil_iff.1 hz
        rw [z1, z2]; rfl
      · by_cases hu : u = []
        · subst hu
          have := mm_pos hz
          rw [ih (TT []) r a (by omega) hm (by simpa [TT, mm_nil] using this)]; omega
        · rw [mm_ne hu] at h2
          rw [ih (TT u) r a (by omega) hm (by omega)]; omega

theorem accept_ge (x : ℕ) (s : List ℕ) (h : ∀ y ∈ s, y < x) : accept x s = ([x], s) := by
  induction s with
  | nil => rfl
  | cons y s ih =>
    have h1 := h y (by simp)
    have h2 := ih (fun z hz => h z (by simp [hz]))
    simp [accept, h1, h2]

theorem accept_pop (x : ℕ) (s : List ℕ) : ∀ y ∈ (accept x s).2, y < x := by
  induction s with
  | nil => simp [accept]
  | cons y s ih =>
    by_cases h : y < x
    · simpa [accept, h] using ih
    · simp [accept, h]

/-- the bottom of the stack bounds everything -/
theorem KK_last (w : List ℕ) : ∀ l z, KK w = l ++ [z] → ∀ y ∈ w, y ≤ z := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    intro l z h y hy
    obtain ⟨r, h1, h2⟩ := accept_spec x (KK w)
    have e2 : KK (w ++ [x]) = x :: r := by
      rw [← h1]; simp [KK, stp]
    rw [e2] at h
    rcases List.eq_nil_or_concat r with hr | ⟨r', z', hr⟩
    · subst hr
      have hz : x = z := by
        cases l with
        | nil => simpa using h
        | cons b l => simp at h
      subst hz
      rcases List.mem_append.1 hy with hy | hy
      · have hp := accept_pop x (KK w)
        rw [List.append_nil] at h2
        rw [← h2] at hp
        rcases List.eq_nil_or_concat (KK w) with hk | ⟨k', zz, hk⟩
        · have : w ≠ [] := by rintro rfl; simp at hy
          exact absurd hk (KK_ne this)
        · rw [List.concat_eq_append] at hk
          have := ih _ _ hk y hy
          have := hp zz (by simp [hk])
          omega
      · simp at hy; omega
    · rw [List.concat_eq_append] at hr
      subst hr
      have hz : z' = z := by
        have h' : (x :: r') ++ [z'] = l ++ [z] := by simpa using h
        simpa using (List.append_inj' h' rfl).2
      subst hz
      have hk : KK w = ((accept x (KK w)).2 ++ r') ++ [z'] := by
        rw [List.append_assoc]; exact h2
      rcases List.mem_append.1 hy with hy | hy
      · exact ih _ _ hk y hy
      · simp at hy; subst hy
        by_contra hlt
        have hall : ∀ q ∈ KK w, q < y := fun q hq => by
          have := ih _ _ hk q (KK_mem hq); omega
        have h5 := accept_ge y (KK w) hall
        rw [h5] at h1
        simp at h1

theorem one_KK (n : ℕ) : ∀ w : List ℕ, w.length ≤ n → w.Nodup → (KK w).length = 1 → mm w = w.length := by
  induction n with
  | zero =>
    intro w h _ h2
    have := TT_len w; omega
  | succ n ih =>
    intro w h hn h2
    rcases List.eq_nil_or_concat w with hw | ⟨l, x, hw⟩
    · subst hw; rfl
    rw [List.concat_eq_append] at hw
    subst hw
    obtain ⟨r, h3, h4⟩ := accept_spec x (KK l)
    have e1 : TT (l ++ [x]) = TT l ++ (accept x (KK l)).2 := by
      simp [TT, KK, stp]
    have e2 : KK (l ++ [x]) = x :: r := by
      rw [← h3]; simp [KK, stp]
    rw [e2] at h2
    have hr : r = [] := by simpa using h2
    subst hr
    rw [List.append_nil] at h4
    rw [← h4] at e1
    rw [mm_ne (by simp), e1]
    have hlen := TT_len l
    have hperm := run_perm l
    have hnl : (TT l ++ KK l).Nodup := hperm.nodup_iff.2 (List.nodup_append.1 hn).1
    by_cases hl : l = []
    · subst hl; rfl
    rcases List.eq_nil_or_concat (KK l) with hk | ⟨k', z, hk⟩
    · exact absurd hk (KK_ne hl)
    rw [List.concat_eq_append] at hk
    have hz := KK_last l _ _ hk
    have h6 : KK ((TT l ++ k') ++ [z]) = [z] := by
      have : KK ((TT l ++ k') ++ [z]) = (accept z (KK (TT l ++ k'))).1 := by
        simp [KK, stp]
      rw [this, accept_ge]
      intro y hy
      have hy' := KK_mem hy
      have h7 : y ≤ z := hz y (hperm.mem_iff.1 (by rw [hk, ← List.append_assoc]; simp only [List.mem_append] at *; tauto))
      rw [hk, ← List.append_assoc] at hnl
      have h8 : y ≠ z := by
        rintro rfl
        exact (List.nodup_append.1 hnl).2.2 _ hy' _ (by simp) rfl
      omega
    have h9 := ih (TT l ++ KK l) (by simp at h ⊢; omega) hnl (by
      rw [hk, ← List.append_assoc, h6]; rfl)
    rw [h9]; simp; omega

theorem mm_ins_eq (n : ℕ) : ∀ (u v : List ℕ) (a : ℕ), (u ++ v).length ≤ n → (∀ x ∈ u ++ v, a < x) →
    (u ++ v).Nodup → mm u = mm (u ++ v) → (u ++ v).length < 2 * mm (u ++ v) →
    mm (u ++ a :: v) = mm (u ++ v) := by
  induction n with
  | zero =>
    intro u v a h _ _ h2 h3
    have : u ++ v = [] := List.length_eq_zero_iff.1 (by omega)
    rw [this, mm_nil] at h3; omega
  | succ n ih =>
    intro u v a h ha hd h2 h3
    have hw : u ++ v ≠ [] := by intro hh; rw [hh, mm_nil] at h3; omega
    have hu : u ≠ [] := by
      rintro rfl; have := mm_pos hw; rw [← h2, mm_nil] at this; omega
    cases v with
    | nil =>
      rw [mm_ne (by simp), (ins_end u a (fun y hy => ha y (by simp [hy]))).1, List.append_nil, mm_ne hu]
    | cons x v =>
      obtain ⟨r, h4, h5, -⟩ := ins_mid u v a x (fun y hy => ha y (by simp [hy])) (ha x (by simp))
      have h1 := TT_lt hw
      have hl := TT_len (u ++ x :: v)
      have hm : ∀ y ∈ TT u ++ r, a < y := fun y hy => ha y (TT_mem (h4 ▸ hy))
      have hk : (KK (u ++ x :: v)).length ≠ 1 := by
        intro hk
        have a1 := one_KK _ _ le_rfl hd hk
        have a2 := mm_le _ u le_rfl
        simp at a1; omega
      have hk0 := List.length_pos_iff.2 (KK_ne hw)
      have hd' : (TT u ++ r).Nodup := by
        rw [← h4]; exact (List.nodup_append.1 ((run_perm _).nodup_iff.2 hd)).1
      rw [mm_ne (by simp : u ++ a :: x :: v ≠ []), mm_ne hw, h5, h4]
      rw [mm_ne hw, h4] at h2 h3
      rw [mm_ne hu] at h2
      rw [h4] at h1 hl
      rw [ih (TT u) r a (by omega) hm hd' (by omega) (by omega)]

theorem mm_ins_le (n : ℕ) : ∀ (u v : List ℕ) (a : ℕ), (u ++ v).length ≤ n → (∀ x ∈ u ++ v, a < x) →
    mm (u ++ a :: v) ≤ mm (u ++ v) + 1 := by
  induction n with
  | zero =>
    intro u v a h _
    have : u ++ v = [] := List.length_eq_zero_iff.1 (by omega)
    obtain ⟨z1, z2⟩ := List.append_eq_nil_iff.1 this
    subst z1; subst z2; exact mm_le _ [a] le_rfl
  | succ n ih =>
    intro u v a h ha
    cases v with
    | nil =>
      rw [mm_ne (by simp), (ins_end u a (fun y hy => ha y (by simp [hy]))).1, List.append_nil]
      by_cases hu : u = []
      · subst hu; simp [TT, mm_nil]
      · rw [mm_ne hu]; omega
    | cons x v =>
      have hw : u ++ x :: v ≠ [] := by simp
      obtain ⟨r, h3, h4, -⟩ := ins_mid u v a x (fun y hy => ha y (by simp [hy])) (ha x (by simp))
      have h1 := TT_lt hw
      have hm : ∀ y ∈ TT u ++ r, a < y := fun y hy => ha y (TT_mem (h3 ▸ hy))
      rw [mm_ne (by simp : u ++ a :: x :: v ≠ []), mm_ne hw, h4, h3]
      rw [h3] at h1
      have := ih (TT u) r a (by omega) hm
      omega

def GG (w : List ℕ) : List ℕ := w.inits.map (fun p => w.length - mm p)

def tt : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | pre, x :: v => max (mm (pre.filter (fun y => decide (x < y)))) (tt (pre ++ [x]) v)

theorem tt_skip (v : List ℕ) (a : ℕ) : ∀ (p1 p2 : List ℕ), (∀ x ∈ v, a < x) →
    tt (p1 ++ a :: p2) v = tt (p1 ++ p2) v := by
  induction v with
  | nil => intros; rfl
  | cons x v ih =>
    intro p1 p2 h
    have hx : a < x := h x (by simp)
    have := ih p1 (p2 ++ [x]) (fun y hy => h y (by simp [hy]))
    simp only [tt, List.append_assoc, List.cons_append]
    rw [this]
    simp [List.filter_append, List.filter_cons, not_lt.mpr hx.le]

theorem tt_ins (u v : List ℕ) (a : ℕ) : ∀ (p : List ℕ), (∀ x ∈ p ++ (u ++ v), a < x) →
    tt p (u ++ a :: v) = max (tt p (u ++ v)) (mm (p ++ u)) := by
  induction u with
  | nil =>
    intro p h
    simp only [List.nil_append, tt, List.append_nil]
    have h1 := tt_skip v a p [] (fun x hx => h x (by simp [hx]))
    rw [List.append_nil] at h1
    rw [h1, max_comm]
    congr 2
    exact List.filter_eq_self.2 (fun x hx => by simpa using h x (by simp [hx]))
  | cons x u ih =>
    intro p h
    simp only [List.cons_append, tt]
    rw [ih (p ++ [x]) (fun y hy => h y (by simpa [or_assoc] using hy)), max_assoc]
    simp

theorem west_iter (k : ℕ) : ∀ (u v : List ℕ) (a : ℕ), (∀ x ∈ u ++ v, a < x) →
    ∃ r, west^[k] (u ++ v) = TT^[k] u ++ r ∧ west^[k] (u ++ a :: v) = TT^[k] u ++ a :: r := by
  induction k with
  | zero => intro u v a _; exact ⟨v, rfl, rfl⟩
  | succ k ih =>
    intro u v a h
    simp only [Function.iterate_succ, Function.comp]
    have key : ∃ r, west (u ++ v) = TT u ++ r ∧ west (u ++ a :: v) = TT u ++ a :: r := by
      cases v with
      | nil =>
        obtain ⟨h1, h2⟩ := ins_end u a (fun y hy => h y (by simp [hy]))
        exact ⟨KK u, by rw [List.append_nil, west_eq], by rw [west_eq, h1, h2]⟩
      | cons x v =>
        obtain ⟨r, h1, h2, h3⟩ := ins_mid u v a x (fun y hy => h y (by simp [hy])) (h x (by simp))
        exact ⟨r ++ KK (u ++ x :: v), by rw [west_eq, h1]; simp, by rw [west_eq, h2, h3]; simp⟩
    obtain ⟨r, h1, h2⟩ := key
    rw [h1, h2]
    refine ih (TT u) r a (fun y hy => h y ?_)
    rw [← h1, west_eq] at hy
    exact (run_perm _).mem_iff.1 hy

theorem TT_iter (k : ℕ) : ∀ u, TT^[k] u = [] ↔ mm u ≤ k := by
  induction k with
  | zero =>
    intro u
    constructor
    · intro h; simp at h; subst h; simp [mm_nil]
    · intro h; by_contra hu; have := mm_pos (w := u) (by simpa using hu); omega
  | succ k ih =>
    intro u
    simp only [Function.iterate_succ, Function.comp]
    rw [ih]
    by_cases hu : u = []
    · subst hu; simp [mm_nil, TT]
    · rw [mm_ne hu]; omega

theorem west_iter_perm (k : ℕ) : ∀ w, (west^[k] w).Perm w := by
  induction k with
  | zero => intro w; exact List.Perm.refl _
  | succ k ih =>
    intro w
    simp only [Function.iterate_succ, Function.comp]
    exact (ih _).trans (run_perm w)

theorem aux_mem (a : ℕ) (w : List ℕ) : ∀ x ∈ List.permutations'Aux a w, ∃ u v, u ++ v = w ∧ x = u ++ a :: v := by
  induction w with
  | nil => intro x hx; simp [List.permutations'Aux] at hx; exact ⟨[], [], rfl, hx⟩
  | cons y w ih =>
    intro x hx
    simp only [List.permutations'Aux, List.mem_cons, List.mem_map] at hx
    rcases hx with hx | ⟨z, hz, rfl⟩
    · exact ⟨[], y :: w, rfl, hx⟩
    · obtain ⟨u, v, h1, h2⟩ := ih z hz
      exact ⟨y :: u, v, by simp [h1], by simp [h2]⟩

theorem sorted_iff (k N : ℕ) : ∀ a, ∀ w ∈ (List.range' a N).permutations',
    ((west^[k] w).Pairwise (· < ·) ↔ tt [] w ≤ k) := by
  induction N with
  | zero =>
    intro a w hw
    simp [List.permutations'] at hw; subst hw
    have := west_iter_perm k []
    rw [List.perm_nil.1 this]; simp [tt]
  | succ N ih =>
    intro a w hw
    simp only [List.range'_succ, List.permutations', List.mem_flatMap] at hw
    obtain ⟨z, hz, hw⟩ := hw
    obtain ⟨u, v, rfl, rfl⟩ := aux_mem _ _ _ hw
    have hz2 := List.mem_permutations'.1 hz
    have ha : ∀ x ∈ u ++ v, a < x := fun x hx => by
      have := hz2.mem_iff.1 hx
      simp [List.mem_range'] at this; omega
    have h0 := ih _ _ hz
    obtain ⟨r, h1, h2⟩ := west_iter k u v a ha
    have hp := west_iter_perm k (u ++ v)
    rw [tt_ins u v a [] (by simpa using ha), max_le_iff, ← h0, List.nil_append, ← TT_iter, h1, h2]
    rw [h1] at hp
    have hall : ∀ x ∈ TT^[k] u ++ r, a < x := fun x hx => ha x (hp.mem_iff.1 hx)
    generalize TT^[k] u = q at *
    constructor
    · intro h
      have hq : q = [] := by
        by_contra hq
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil q hq
        have h5 := (List.pairwise_append.1 h).2.2 y hy a (by simp)
        have h6 := hall y (by simp [hy])
        omega
      subst hq
      simp at h ⊢; exact h.2
    · rintro ⟨h, rfl⟩
      simp at h hall ⊢; exact ⟨hall, h⟩

theorem cntB {α : Type} (L : List α) (g g' : α → ℕ) (v0 j : ℕ) (hj : j ≤ 3)
    (h : ∀ q ∈ L, g q ≤ v0 ∧ (g q < v0 → g q ≤ 3 → g' q = g q) ∧ (g q = v0 → g q ≤ 3 → g' q = v0 + 1) ∧
      (4 ≤ g q → 4 ≤ g' q)) :
    (L.map g').count j = (if j < v0 then (L.map g).count j else if j = v0 + 1 then (L.map g).count v0 else 0)
    ∧ (v0 < j → (L.map g).count j = 0) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    obtain ⟨i1, i2⟩ := ih (fun x hx => h x (by simp [hx]))
    obtain ⟨h1, h2, h3, h4⟩ := h q (by simp)
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    rw [i1]
    constructor
    · split_ifs <;> omega
    · intro hh; have := i2 hh; split_ifs <;> omega

theorem cntA {α : Type} (L : List α) (g g' : α → ℕ) (v0 j : ℕ)
    (h : ∀ q ∈ L, v0 ≤ g q ∧ g' q = g q + 1) :
    (L.map g').count j = (if j ≤ v0 then 0 else (L.map g).count (j - 1))
    ∧ (j < v0 → (L.map g).count j = 0) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    obtain ⟨i1, i2⟩ := ih (fun x hx => h x (by simp [hx]))
    obtain ⟨h1, h2⟩ := h q (by simp)
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    rw [i1]
    constructor
    · split_ifs <;> omega
    · intro hh; have := i2 hh; split_ifs <;> omega

theorem GG_ins (u v : List ℕ) (a j : ℕ) (hj : j ≤ 3) (h7 : 7 ≤ (u ++ v).length)
    (ha : ∀ x ∈ u ++ v, a < x) (hd : (u ++ v).Nodup) (v0 : ℕ) (hv : v0 = (u ++ v).length - mm u) :
    (GG (u ++ a :: v)).count j = if j < v0 then (GG (u ++ v)).count j else if j = v0 then 0
      else if j = v0 + 1 then (GG (u ++ v)).count v0 + 1 else (GG (u ++ v)).count (j - 1) := by
  have hlen : (u ++ a :: v).length = (u ++ v).length + 1 := by simp; omega
  set N := (u ++ v).length with hN
  have hA := cntA u.inits (fun p => N - mm p) (fun p => N + 1 - mm p) v0
  have hA' : ∀ q ∈ u.inits, v0 ≤ N - mm q ∧ N + 1 - mm q = N - mm q + 1 := by
    intro q hq
    obtain ⟨s, rfl⟩ := (List.mem_inits _ _).1 hq
    have h1 := mm_mono _ q s le_rfl
    have h2 := mm_le _ q le_rfl
    simp at hN
    omega
  have hB' : ∀ q ∈ v.inits, N - mm (u ++ q) ≤ v0 ∧ (N - mm (u ++ q) < v0 → N - mm (u ++ q) ≤ 3 →
      N + 1 - mm (u ++ a :: q) = N - mm (u ++ q)) ∧ (N - mm (u ++ q) = v0 → N - mm (u ++ q) ≤ 3 →
      N + 1 - mm (u ++ a :: q) = v0 + 1) ∧ (4 ≤ N - mm (u ++ q) → 4 ≤ N + 1 - mm (u ++ a :: q)) := by
    intro q hq
    obtain ⟨s, rfl⟩ := (List.mem_inits _ _).1 hq
    have h1 := mm_mono _ u q le_rfl
    have h2 := mm_le _ (u ++ q) le_rfl
    have hq' : ∀ x ∈ u ++ q, a < x := fun x hx => ha x (by simp at hx ⊢; tauto)
    have hd' : (u ++ q).Nodup := by
      rw [← List.append_assoc] at hd; exact (List.nodup_append.1 hd).1
    have h3 := mm_ins_le _ u q a le_rfl hq'
    have h4 := mm_ins_lt _ u q a le_rfl hq'
    have h5 := mm_ins_eq _ u q a le_rfl hq' hd'
    simp at hN h2 h5
    refine ⟨by omega, ?_, ?_, by omega⟩
    · intro h6 h7; rw [h4 (by omega)]; omega
    · intro h6 h7; rw [h5 (by omega) (by omega)]; omega
  have hB := cntB v.inits (fun p => N - mm (u ++ p)) (fun p => N + 1 - mm (u ++ a :: p)) v0
  have e1 : GG (u ++ a :: v) = u.inits.map (fun p => N + 1 - mm p) ++
      v.inits.map (fun p => N + 1 - mm (u ++ a :: p)) := by
    rw [GG, hlen, List.inits_append, List.inits_cons]
    simp [Function.comp_def]
  have e2 : ∀ i, (u.inits.map (fun p => N - mm p)).count i + (v.inits.map (fun p => N - mm (u ++ p))).count i
      = (GG (u ++ v)).count i + if v0 = i then 1 else 0 := by
    intro i
    rw [GG, ← hN, List.inits_append]
    cases v with
    | nil => simp [hv, List.count_cons, List.count_nil]
    | cons x v => simp [List.inits_cons, Function.comp_def, hv, List.count_cons]; omega
  rw [e1, List.count_append, (hA j hA').1, (hB j hj hB').1]
  have a2 := e2 j
  have a3 := e2 v0
  have a4 := e2 (j - 1)
  have b1 := (hA j hA').2
  have b4 : v0 < j - 1 → (v.inits.map (fun p => N - mm (u ++ p))).count (j - 1) = 0 :=
    (hB (j - 1) (by omega) hB').2
  simp only [if_true] at a3
  split_ifs at * <;> first | omega | (have : j - 1 = v0 := by omega) ; rw [this] at *; omega

def st (w : List ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((GG w).count 0, (GG w).count 1, (GG w).count 2, (GG w).count 3, min 4 (w.length - 1 - tt [] w))

def upd (s : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (0, s.1 + 1, s.2.1, s.2.2.1, 0)
  | 1 => (s.1, 0, s.2.1 + 1, s.2.2.1, min (s.2.2.2.2 + 1) 1)
  | 2 => (s.1, s.2.1, 0, s.2.2.1 + 1, min (s.2.2.2.2 + 1) 2)
  | 3 => (s.1, s.2.1, s.2.2.1, 0, min (s.2.2.2.2 + 1) 3)
  | _ => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, min (s.2.2.2.2 + 1) 4)

theorem tt_le (v : List ℕ) : ∀ p, tt p v ≤ p.length + v.length - 1 := by
  induction v with
  | nil => intro p; simp [tt]
  | cons x v ih =>
    intro p
    have h1 := ih (p ++ [x])
    have h2 := mm_le _ (p.filter (fun y => decide (x < y))) le_rfl
    have h3 := List.length_filter_le (fun y => decide (x < y)) p
    simp only [tt, List.length_append, List.length_cons, List.length_nil] at *
    omega

theorem st_ins (u v : List ℕ) (a : ℕ) (h7 : 7 ≤ (u ++ v).length)
    (ha : ∀ x ∈ u ++ v, a < x) (hd : (u ++ v).Nodup) :
    st (u ++ a :: v) = upd (st (u ++ v)) ((u ++ v).length - mm u) := by
  have hg := fun j hj => GG_ins u v a j hj h7 ha hd _ rfl
  have hlen : (u ++ a :: v).length = (u ++ v).length + 1 := by simp; omega
  have ht := tt_ins u v a [] (by simpa using ha)
  have hl := tt_le (u ++ v) []
  rw [List.nil_append] at ht
  simp only [List.length_nil] at hl
  rw [st, hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega), hlen, ht]
  have hk : min 4 ((u ++ v).length + 1 - 1 - max (tt [] (u ++ v)) (mm u)) =
      min (min 4 ((u ++ v).length - 1 - tt [] (u ++ v)) + 1) (min 4 ((u ++ v).length - mm u)) := by omega
  rw [hk]
  generalize (u ++ v).length - mm u = v0
  match v0 with
  | 0 => simp [upd, st]
  | 1 => simp [upd, st]
  | 2 => simp [upd, st]
  | 3 => simp [upd, st]
  | k + 4 =>
    have e : min 4 (k + 4) = 4 := by omega
    rw [e]
    simp [upd, st]

theorem aux_map {β : Type} (a : ℕ) (w : List ℕ) : ∀ (f g : List ℕ → β),
    (∀ u v, u ++ v = w → f (u ++ a :: v) = g u) →
    (List.permutations'Aux a w).map f = w.inits.map g := by
  induction w with
  | nil => intro f g h; simpa [List.permutations'Aux] using h [] [] rfl
  | cons y w ih =>
    intro f g h
    simp only [List.permutations'Aux, List.map_cons, List.map_map, List.inits_cons]
    rw [ih (f ∘ List.cons y) (fun t => g (y :: t)) (fun u v huv => by
      simpa using h (y :: u) v (by simp [huv]))]
    have := h [] (y :: w) rfl
    simp only [List.nil_append] at this
    rw [this]; rfl

theorem sum_four (L : List ℕ) (h : ℕ → ℤ) (c : ℤ) (hc : ∀ v, 4 ≤ v → h v = c) :
    (L.map h).sum = L.length * c + L.count 0 * (h 0 - c) + L.count 1 * (h 1 - c)
      + L.count 2 * (h 2 - c) + L.count 3 * (h 3 - c) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, List.count_cons]
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 4 ≤ x) with h1 | h1 | h1 | h1 | h1
    · subst h1; simp; ring
    · subst h1; simp; ring
    · subst h1; simp; ring
    · subst h1; simp; ring
    · rw [hc x h1]
      have e0 : (x == 0) = false := by simp; omega
      have e1 : (x == 1) = false := by simp; omega
      have e2 : (x == 2) = false := by simp; omega
      have e3 : (x == 3) = false := by simp; omega
      rw [e0, e1, e2, e3]; push_cast; simp; ring

def Hop (f : ℕ × ℕ × ℕ × ℕ × ℕ → ℤ) (s : ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ :=
  f (upd s 4) + s.1 * (f (upd s 0) - f (upd s 4)) + s.2.1 * (f (upd s 1) - f (upd s 4))
    + s.2.2.1 * (f (upd s 2) - f (upd s 4)) + s.2.2.2.1 * (f (upd s 3) - f (upd s 4))

def AA (N a : ℕ) (f : ℕ × ℕ × ℕ × ℕ × ℕ → ℤ) : ℤ :=
  ((List.range' a N).permutations'.map (fun w => f (st w))).sum

theorem mem_facts {N a : ℕ} {z : List ℕ} (hz : z ∈ (List.range' (a + 1) N).permutations') :
    z.length = N ∧ (∀ x ∈ z, a < x) ∧ z.Nodup := by
  have h := List.mem_permutations'.1 hz
  refine ⟨by simpa using h.length_eq, ?_, h.nodup_iff.2 List.nodup_range'⟩
  intro x hx
  have := h.mem_iff.1 hx
  simp [List.mem_range'] at this; omega

theorem sum_fm {α : Type} (L : List α) (f : α → List ℤ) : (L.flatMap f).sum = (L.map (fun x => (f x).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.flatMap_cons, ih]

theorem AA_step (N a : ℕ) (h7 : 7 ≤ N) (f : ℕ × ℕ × ℕ × ℕ × ℕ → ℤ) :
    AA (N + 1) a f = AA N (a + 1) (fun s => N * f (upd s 4) + Hop f s) := by
  unfold AA
  rw [List.range'_succ, List.permutations', List.map_flatMap, sum_fm]
  congr 1
  apply List.map_congr_left
  intro z hz
  obtain ⟨h1, h2, h3⟩ := mem_facts hz
  rw [aux_map a z (fun w => f (st w)) (fun u => f (upd (st z) (z.length - mm u))) (by
    rintro u v rfl
    show f (st (u ++ a :: v)) = f (upd (st (u ++ v)) ((u ++ v).length - mm u))
    rw [st_ins u v a (by omega) h2 h3])]
  have := sum_four (GG z) (fun v => f (upd (st z) v)) (f (upd (st z) 4)) (by
    intro v hv
    obtain ⟨k, rfl⟩ : ∃ k, v = k + 4 := ⟨v - 4, by omega⟩
    rfl)
  have e : z.inits.map (fun u => f (upd (st z) (z.length - mm u))) = (GG z).map (fun v => f (upd (st z) v)) := by
    simp [GG]
  rw [e, this]
  have hl : (GG z).length = N + 1 := by simp [GG, h1]
  rw [hl]
  show _ = (N : ℤ) * f (upd (st z) 4) + Hop f (st z)
  unfold Hop
  simp only [st]
  push_cast
  ring

theorem AA_congr (N a : ℕ) (P : ℕ × ℕ × ℕ × ℕ × ℕ → Prop) (hP : ∀ w ∈ (List.range' a N).permutations', P (st w))
    (f g : ℕ × ℕ × ℕ × ℕ × ℕ → ℤ) (h : ∀ s, P s → f s = g s) : AA N a f = AA N a g := by
  unfold AA
  congr 1
  exact List.map_congr_left (fun w hw => h _ (hP w hw))

theorem AA_add (N a : ℕ) (f g : ℕ × ℕ × ℕ × ℕ × ℕ → ℤ) : AA N a (fun s => f s + g s) = AA N a f + AA N a g := by
  unfold AA; exact List.sum_map_add
theorem AA_mul (N a : ℕ) (c : ℤ) (f : ℕ × ℕ × ℕ × ℕ × ℕ → ℤ) : AA N a (fun s => c * f s) = c * AA N a f := by
  unfold AA; exact List.sum_map_mul_left (l := (List.range' a N).permutations') (f := fun w => f (st w)) (r := c)
theorem AA_zero (N a : ℕ) : AA N a (fun _ => 0) = 0 := by
  unfold AA; simp

theorem accept_map (c x : ℕ) (s : List ℕ) : accept (c + x) (s.map (c + ·)) =
    ((accept x s).1.map (c + ·), (accept x s).2.map (c + ·)) := by
  induction s with
  | nil => simp [accept]
  | cons y s ih =>
    by_cases h : y < x
    · simp [accept, h, ih]
    · simp [accept, h]

theorem fold_map (c : ℕ) (w : List ℕ) : ∀ s o : List ℕ, (w.map (c + ·)).foldl stp (s.map (c + ·), o.map (c + ·)) =
    ((w.foldl stp (s, o)).1.map (c + ·), (w.foldl stp (s, o)).2.map (c + ·)) := by
  induction w with
  | nil => intro s o; rfl
  | cons x w ih =>
    intro s o
    simp only [List.map_cons, List.foldl_cons, stp, accept_map]
    rw [← List.map_append, ih]

theorem TT_map (c : ℕ) (w : List ℕ) : TT (w.map (c + ·)) = (TT w).map (c + ·) := by
  have := fold_map c w [] []
  exact congrArg Prod.snd this

theorem mm_map (c n : ℕ) : ∀ w : List ℕ, w.length ≤ n → mm (w.map (c + ·)) = mm w := by
  induction n with
  | zero =>
    intro w h
    have : w = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; rfl
  | succ n ih =>
    intro w h
    by_cases hw : w = []
    · subst hw; rfl
    · have := TT_lt hw
      rw [mm_ne hw, mm_ne (by simpa using hw), TT_map, ih _ (by omega)]

theorem tt_map (c : ℕ) (v : List ℕ) : ∀ p : List ℕ, tt (p.map (c + ·)) (v.map (c + ·)) = tt p v := by
  induction v with
  | nil => intro p; rfl
  | cons x v ih =>
    intro p
    simp only [List.map_cons, tt]
    have h1 := ih (p ++ [x])
    rw [List.map_append] at h1
    rw [List.filter_map]
    have : ((fun y => decide (c + x < y)) ∘ fun y => c + y) = fun y => decide (x < y) := by
      funext y; simp
    rw [this, mm_map c _ _ le_rfl]
    congr 1

theorem st_map (c : ℕ) (w : List ℕ) : st (w.map (c + ·)) = st w := by
  have h : GG (w.map (c + ·)) = GG w := by
    simp only [GG, List.map_inits, List.map_map, List.length_map]
    apply List.map_congr_left
    intro p _
    simp [mm_map c _ p le_rfl]
  have h2 := tt_map c w []
  simp only [List.map_nil] at h2
  simp only [st, h, h2, List.length_map]

theorem base_perm (a N : ℕ) : (List.range' a N).permutations'.map st = (List.range' 0 N).permutations'.map st := by
  have : List.range' a N = (List.range' 0 N).map (a + ·) := by
    simp [List.map_add_range']
  rw [this, ← List.map_permutations', List.map_map]
  exact List.map_congr_left (fun w _ => st_map a w)

set_option maxHeartbeats 2000000 in
def tab0 : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℤ) := [
  ((0,0,0,0,3), [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,0,0,4), [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,0,1,3), [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,0,1,4), [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,0,2,2), [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,0,2,3), [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,0,2,4), [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,0,3,2), [0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,0,3,3), [0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,0,3,4), [0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,0,4,2), [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxHeartbeats 2000000 in
def tab1 : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℤ) := [
  ((0,0,0,4,3), [0, 0, 4, -4, -12, 12, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,0,4,4), [0, 0, 4, -4, -12, 12, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,1,0,3), [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,1,0,4), [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,1,1,4), [-6, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,1,2,4), [-8, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,1,3,4), [-9, 0, 3, -3, -9, 9, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,2,0,1), [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,2,0,2), [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,2,0,3), [0, 0, -4, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,2,0,4), [0, 0, -4, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxHeartbeats 2000000 in
def tab2 : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℤ) := [
  ((0,0,2,1,1), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,2,1,2), [-4, 0, -4, 4, 6, -4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,2,1,3), [-4, 0, -4, 4, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,2,1,4), [-4, 0, -4, 4, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,2,2,1), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,2,2,2), [-6, 0, -6, 6, 6, -6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,2,2,3), [-6, 0, -2, 2, -6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,2,2,4), [-6, 0, -2, 2, -6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,3,0,1), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,3,0,2), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,3,0,3), [0, 0, 0, 0, -6, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxHeartbeats 2000000 in
def tab3 : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℤ) := [
  ((0,0,3,0,4), [0, 0, 0, 0, -6, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,3,1,1), [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,3,1,2), [-3, 0, -3, 3, 3, -3, 1, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,3,1,3), [-3, 0, 1, -1, -9, 9, 1, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,0,3,1,4), [-3, 0, 1, -1, -9, 9, 1, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,0,0,3), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,0,0,4), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,0,1,4), [-6, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,0,2,2), [-8, 0, 0, 0, 6, -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,0,2,3), [-8, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,0,2,4), [-8, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxHeartbeats 2000000 in
def tab4 : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℤ) := [
  ((0,1,0,3,2), [-9, 0, -1, 1, 3, -3, 3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,0,3,3), [-9, 0, 3, -3, -9, 9, 3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,0,3,4), [-9, 0, 3, -3, -9, 9, 3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,1,0,3), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,1,0,4), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,1,1,4), [-4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,1,2,4), [-6, 0, 2, -2, -6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,2,0,3), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,2,0,4), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,1,2,1,4), [-3, 0, 1, -1, -3, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,0,0,0), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxHeartbeats 2000000 in
def tab5 : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℤ) := [
  ((0,2,0,0,1), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,0,0,2), [0, 0, 0, 0, 0, 0, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,0,0,3), [0, 0, -4, 4, 0, 0, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,0,0,4), [0, 0, -4, 4, 0, 0, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,0,1,0), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  ((0,2,0,1,1), [0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,0,1,2), [-4, 0, -4, 4, 6, -4, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,0,1,3), [-4, 0, -4, 4, 0, 2, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,0,1,4), [-4, 0, -4, 4, 0, 2, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,0,2,0), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]),
  ((0,2,0,2,1), [0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])]

set_option maxHeartbeats 2000000 in
def tab6 : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℤ) := [
  ((0,2,0,2,2), [-6, 0, -6, 6, 6, -6, 2, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,0,2,3), [-6, 0, -2, 2, -6, 6, 2, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,0,2,4), [-6, 0, -2, 2, -6, 6, 2, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,1,0,0), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  ((0,2,1,0,1), [4, 0, -4, 4, 8, -8, 0, 0, -2, 1, 0, 0, 2, -8, -2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,1,0,2), [4, 0, -4, 4, 8, -8, 0, 0, -2, 1, 0, 0, 0, -2, -2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,1,0,3), [4, 0, -4, 4, 2, -2, 0, 0, -2, 1, 0, 0, 0, -2, -2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,1,0,4), [4, 0, -4, 4, 2, -2, 0, 0, -2, 1, 0, 0, 0, -2, -2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,1,1,0), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 0, 0, 0]),
  ((0,2,1,1,1), [4, 0, -4, 4, 8, -8, 0, 0, -3, 1, 0, 1, 2, -8, -2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,1,1,2), [1, 0, -7, 7, 11, -11, 1, 0, -2, 1, 0, 0, 0, -2, -2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0])]

set_option maxHeartbeats 2000000 in
def tab7 : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℤ) := [
  ((0,2,1,1,3), [1, 0, -3, 3, -1, 1, 1, 0, -2, 1, 0, 0, 0, -2, -2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((0,2,1,1,4), [1, 0, -3, 3, -1, 1, 1, 0, -2, 1, 0, 0, 0, -2, -2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ((1,0,0,0,3), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]),
  ((1,0,0,0,4), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]),
  ((1,0,0,1,4), [-6, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]),
  ((1,0,0,2,2), [-8, 0, 0, 0, 6, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]),
  ((1,0,0,2,3), [-8, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]),
  ((1,0,0,2,4), [-8, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]),
  ((1,0,0,3,2), [-9, 0, -1, 1, 3, -3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]),
  ((1,0,0,3,3), [-9, 0, 3, -3, -9, 9, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]),
  ((1,0,0,3,4), [-9, 0, 3, -3, -9, 9, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0])]

set_option maxHeartbeats 2000000 in
def tab8 : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℤ) := [
  ((1,0,1,0,3), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  ((1,0,1,0,4), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  ((1,0,1,1,4), [-4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  ((1,0,1,2,4), [-6, 0, 2, -2, -6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  ((1,0,2,0,1), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]),
  ((1,0,2,0,2), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]),
  ((1,0,2,0,3), [0, 0, 0, 0, -6, 6, 0, 0, 0, 0, 0, 0, -2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]),
  ((1,0,2,0,4), [0, 0, 0, 0, -6, 6, 0, 0, 0, 0, 0, 0, -2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]),
  ((1,0,2,1,1), [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]),
  ((1,0,2,1,2), [-3, 0, -3, 3, 3, -3, 1, 0, 0, 0, 0, 0, -2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]),
  ((1,0,2,1,3), [-3, 0, 1, -1, -9, 9, 1, 0, 0, 0, 0, 0, -2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0])]

set_option maxHeartbeats 2000000 in
def tab9 : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℤ) := [
  ((1,0,2,1,4), [-3, 0, 1, -1, -9, 9, 1, 0, 0, 0, 0, 0, -2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]),
  ((1,1,0,0,3), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  ((1,1,0,0,4), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  ((1,1,0,1,4), [-4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  ((1,1,0,2,2), [-6, 0, -2, 2, 6, -6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  ((1,1,0,2,3), [-6, 0, 2, -2, -6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  ((1,1,0,2,4), [-6, 0, 2, -2, -6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  ((1,1,1,0,3), [4, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 1]),
  ((1,1,1,0,4), [4, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 1]),
  ((1,1,1,1,4), [1, 0, 1, -1, -4, 4, 1, 0, 0, 0, 0, 0, -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 1])]

def tab : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℤ) := tab0 ++ (tab1 ++ (tab2 ++ (tab3 ++ (tab4 ++ (tab5 ++ (tab6 ++ (tab7 ++ (tab8 ++ (tab9)))))))))

def rowsG : List (List (ℤ × ℕ)) := [
  [(12,0), (-48,10), (-36,11), (48,21)],
  [(12,1)],
  [(12,6), (-48,9), (-48,10), (-36,11), (-48,21)],
  [(12,2), (12,3), (-12,6), (48,9), (48,10), (36,11), (48,21)],
  [(-36,6), (72,10), (36,11), (-12,13), (96,21)],
  [(12,4), (12,5), (36,6), (-48,10), (-36,11), (12,13), (-96,21)],
  [(12,6), (12,11)],
  [(12,7)],
  [(-24,18), (-24,19), (-12,20), (-24,21)],
  [(6,8), (12,9), (12,10), (6,11), (12,18), (12,21)],
  [(12,19)],
  [(12,20)],
  [(24,21), (-12,24)],
  [(36,12), (12,13), (-96,21), (36,24)],
  [(12,14), (-24,21)],
  [(12,15)],
  [(12,16), (24,21)],
  [],
  [(6,17), (12,18), (12,19), (6,20), (12,21)],
  [],
  [],
  [],
  [(12,22)],
  [(12,23)],
  [(12,24)],
  [(12,25)]]

def rowsH : List (List (ℤ × ℕ)) := [
  [(12,0), (144,1), (72,2), (72,3), (72,4), (72,5), (144,6), (96,10), (108,11), (-96,15), (-108,16), (-96,21), (-96,23), (-108,24)],
  [],
  [(-36,6), (48,7), (48,9), (96,10), (108,11), (-12,16), (96,21), (-12,24)],
  [(-12,2), (-12,3), (36,6), (-48,9), (-96,10), (-108,11), (12,16), (-96,21), (12,24)],
  [(108,6), (72,8), (144,9), (-36,11), (24,13), (72,15), (36,16), (-192,21), (72,23), (36,24)],
  [(-24,4), (-24,5), (-108,6), (96,10), (108,11), (-24,13), (-24,15), (-36,16), (192,21), (-24,23), (-36,24)],
  [(-36,6), (-36,11), (72,12), (24,13), (36,16), (36,24)],
  [],
  [(12,14), (24,18), (48,19), (36,20)],
  [(-6,8), (-12,9), (-12,10), (-6,11), (-12,18), (-24,21)],
  [(12,15), (-24,19)],
  [(12,16), (-36,20), (48,21)],
  [(24,17), (48,18), (48,19), (24,20), (24,24)],
  [(-72,12), (-24,13), (192,21), (-72,24)],
  [(24,15), (24,16), (48,21)],
  [(-12,15)],
  [(-24,16), (-48,21)],
  [(12,22)],
  [(-6,17), (-12,18), (-12,19), (-6,20), (-12,21)],
  [(12,23)],
  [(12,24)],
  [(12,25)],
  [(24,23), (24,24)],
  [(-12,23)],
  [(-24,24), (24,25)],
  [(-12,25)]]

def rowG0 : List (ℤ × ℕ) := [(1,0), (12,1), (3,3), (2,5), (12,7), (6,14), (12,15), (6,16), (6,22), (12,23), (12,25)]
def rowH0 : List (ℤ × ℕ) := [(1,0), (-3,3), (-4,5), (-12,15), (-12,16), (-12,23), (-12,25)]

def pol (i : ℕ) (x : ℤ) : ℤ :=
  match i with
  | 0 => (43416) * x ^ 0 + (-102516) * x ^ 1 + (70356) * x ^ 2 + (-17856) * x ^ 3 + (1440) * x ^ 4
  | 1 => (-168) * x ^ 0 + (308) * x ^ 1 + (-168) * x ^ 2 + (28) * x ^ 3
  | 2 => (23520) * x ^ 0 + (-15680) * x ^ 1 + (3040) * x ^ 2 + (-240) * x ^ 3
  | 3 => (-24840) * x ^ 0 + (17740) * x ^ 1 + (-4060) * x ^ 2 + (400) * x ^ 3
  | 4 => (17640) * x ^ 0 + (-39480) * x ^ 1 + (18240) * x ^ 2 + (-2160) * x ^ 3
  | 5 => (-18360) * x ^ 0 + (42960) * x ^ 1 + (-20400) * x ^ 2 + (2520) * x ^ 3
  | 6 => (960) * x ^ 0 + (1440) * x ^ 1 + (-2160) * x ^ 2 + (480) * x ^ 3
  | 7 => (-240) * x ^ 0 + (440) * x ^ 1 + (-240) * x ^ 2 + (40) * x ^ 3
  | 8 => (7200) * x ^ 0 + (-6600) * x ^ 1 + (2040) * x ^ 2 + (-240) * x ^ 3
  | 9 => (-3600) * x ^ 0 + (3900) * x ^ 1 + (-1440) * x ^ 2 + (180) * x ^ 3
  | 10 => (-360) * x ^ 0 + (120) * x ^ 1
  | 11 => (-720) * x ^ 0 + (480) * x ^ 1
  | 12 => (360) * x ^ 0 + (-840) * x ^ 1 + (240) * x ^ 2
  | 13 => (-3960) * x ^ 0 + (10680) * x ^ 1 + (-5280) * x ^ 2 + (720) * x ^ 3
  | 14 => (-1800) * x ^ 0 + (2760) * x ^ 1 + (-1080) * x ^ 2 + (120) * x ^ 3
  | 15 => (360) * x ^ 0 + (-300) * x ^ 1 + (60) * x ^ 2
  | 16 => (360) * x ^ 0 + (-840) * x ^ 1 + (240) * x ^ 2
  | 17 => (3120) * x ^ 0 + (-1800) * x ^ 1 + (240) * x ^ 2
  | 18 => (-1440) * x ^ 0 + (1920) * x ^ 1 + (-840) * x ^ 2 + (120) * x ^ 3
  | 19 => (-180) * x ^ 0 + (60) * x ^ 1
  | 20 => (-600) * x ^ 0 + (240) * x ^ 1
  | 21 => (-360) * x ^ 0 + (120) * x ^ 1
  | 22 => (-4680) * x ^ 0 + (5520) * x ^ 1 + (-2040) * x ^ 2 + (240) * x ^ 3
  | 23 => (360) * x ^ 0 + (-300) * x ^ 1 + (60) * x ^ 2
  | 24 => (1080) * x ^ 0 + (-1080) * x ^ 1 + (240) * x ^ 2
  | 25 => (720) * x ^ 0 + (-600) * x ^ 1 + (120) * x ^ 2
  | _ => 0


def gg (i : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ := ((tab.lookup s).getD []).getD i 0
def RR : List (ℕ × ℕ × ℕ × ℕ × ℕ) := tab.map Prod.fst
def dot : List (ℤ × ℕ) → (ℕ × ℕ × ℕ × ℕ × ℕ) → ℤ
  | [], _ => 0
  | (c, j) :: r, s => c * gg j s + dot r s
def dotP : List (ℤ × ℕ) → ℤ → ℤ
  | [], _ => 0
  | (c, j) :: r, x => c * pol j x + dotP r x
def f0 (s : ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ := if s.2.2.2.2 = 4 then 1 else 0

theorem RR_closed : ∀ s ∈ RR, upd s 4 ∈ RR ∧ (s.1 ≠ 0 → upd s 0 ∈ RR) ∧ (s.2.1 ≠ 0 → upd s 1 ∈ RR)
    ∧ (s.2.2.1 ≠ 0 → upd s 2 ∈ RR) ∧ (s.2.2.2.1 ≠ 0 → upd s 3 ∈ RR) := by
  have h4 : ∀ s ∈ RR, upd s 4 ∈ RR := by decide +kernel
  have h0 : ∀ s ∈ RR, s.1 = 0 ∨ upd s 0 ∈ RR := by decide +kernel
  have h1 : ∀ s ∈ RR, s.2.1 = 0 ∨ upd s 1 ∈ RR := by decide +kernel
  have h2 : ∀ s ∈ RR, s.2.2.1 = 0 ∨ upd s 2 ∈ RR := by decide +kernel
  have h3 : ∀ s ∈ RR, s.2.2.2.1 = 0 ∨ upd s 3 ∈ RR := by decide +kernel
  intro s hs
  exact ⟨h4 s hs, (h0 s hs).resolve_left, (h1 s hs).resolve_left, (h2 s hs).resolve_left,
    (h3 s hs).resolve_left⟩

theorem rows_ok : ∀ i < 26, ∀ s ∈ RR, 12 * gg i (upd s 4) = dot (rowsG.getD i []) s ∧
    12 * Hop (gg i) s = dot (rowsH.getD i []) s := by decide +kernel

theorem row0_ok : ∀ s ∈ RR, 12 * f0 (upd s 4) = dot rowG0 s ∧ 12 * Hop f0 s = dot rowH0 s := by decide +kernel

theorem idx_ok : (∀ i < 26, (∀ p ∈ rowsG.getD i [], p.2 < 26) ∧ (∀ p ∈ rowsH.getD i [], p.2 < 26)) ∧
    (∀ p ∈ rowG0, p.2 < 26) ∧ (∀ p ∈ rowH0, p.2 < 26) := by decide +kernel

def T7 : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) := [
  ((0,0,0,0,3),469), ((0,0,0,0,4),357), ((0,0,0,1,3),60), ((0,0,0,1,4),108), ((0,0,0,2,2),40), ((0,0,0,2,3),40), ((0,0,0,2,4),90),
  ((0,0,0,3,2),96), ((0,0,0,3,3),72), ((0,0,0,3,4),60), ((0,0,0,4,2),342), ((0,0,0,4,3),198), ((0,0,0,4,4),72), ((0,0,1,0,3),44),
  ((0,0,1,0,4),114), ((0,0,1,1,4),40), ((0,0,1,2,4),12), ((0,0,1,3,4),30), ((0,0,2,0,1),42), ((0,0,2,0,2),42), ((0,0,2,0,3),56),
  ((0,0,2,0,4),70), ((0,0,2,1,1),12), ((0,0,2,1,2),12), ((0,0,2,1,3),12), ((0,0,2,1,4),24), ((0,0,2,2,1),6), ((0,0,2,2,2),6),
  ((0,0,2,2,3),6), ((0,0,2,2,4),12), ((0,0,3,0,1),180), ((0,0,3,0,2),144), ((0,0,3,0,3),118), ((0,0,3,0,4),80), ((0,0,3,1,1),60),
  ((0,0,3,1,2),48), ((0,0,3,1,3),36), ((0,0,3,1,4),30), ((0,1,0,0,3),54), ((0,1,0,0,4),102), ((0,1,0,1,4),30), ((0,1,0,2,2),12),
  ((0,1,0,2,3),12), ((0,1,0,2,4),24), ((0,1,0,3,2),12), ((0,1,0,3,3),12), ((0,1,0,3,4),18), ((0,1,1,0,3),7), ((0,1,1,0,4),35),
  ((0,1,1,1,4),12), ((0,1,1,2,4),6), ((0,1,2,0,3),2), ((0,1,2,0,4),16), ((0,1,2,1,4),6), ((0,2,0,0,0),60), ((0,2,0,0,1),60),
  ((0,2,0,0,2),60), ((0,2,0,0,3),90), ((0,2,0,0,4),90), ((0,2,0,1,0),12), ((0,2,0,1,1),12), ((0,2,0,1,2),12), ((0,2,0,1,3),12),
  ((0,2,0,1,4),24), ((0,2,0,2,0),24), ((0,2,0,2,1),24), ((0,2,0,2,2),42), ((0,2,0,2,3),30), ((0,2,0,2,4),24), ((0,2,1,0,0),18),
  ((0,2,1,0,1),18), ((0,2,1,0,2),18), ((0,2,1,0,3),22), ((0,2,1,0,4),32), ((0,2,1,1,0),6), ((0,2,1,1,1),6), ((0,2,1,1,2),6),
  ((0,2,1,1,3),6), ((0,2,1,1,4),12), ((1,0,0,0,3),92), ((1,0,0,0,4),126), ((1,0,0,1,4),40), ((1,0,0,2,2),12), ((1,0,0,2,3),12),
  ((1,0,0,2,4),24), ((1,0,0,3,2),48), ((1,0,0,3,3),36), ((1,0,0,3,4),30), ((1,0,1,0,3),7), ((1,0,1,0,4),35), ((1,0,1,1,4),12),
  ((1,0,1,2,4),6), ((1,0,2,0,1),18), ((1,0,2,0,2),18), ((1,0,2,0,3),22), ((1,0,2,0,4),32), ((1,0,2,1,1),6), ((1,0,2,1,2),6),
  ((1,0,2,1,3),6), ((1,0,2,1,4),12), ((1,1,0,0,3),15), ((1,1,0,0,4),45), ((1,1,0,1,4),12), ((1,1,0,2,2),6), ((1,1,0,2,3),6),
  ((1,1,0,2,4),12), ((1,1,1,0,3),2), ((1,1,1,0,4),16), ((1,1,1,1,4),6)]

def cd (s : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (((s.1 * 9 + s.2.1) * 9 + s.2.2.1) * 9 + s.2.2.2.1) * 9 + s.2.2.2.2

def dc (c : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (c / 6561, c / 729 % 9, c / 81 % 9, c / 9 % 9, c % 9)

def okB (s : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  s.1 ≤ 8 ∧ s.2.1 ≤ 8 ∧ s.2.2.1 ≤ 8 ∧ s.2.2.2.1 ≤ 8 ∧ s.2.2.2.2 ≤ 8

theorem dc_cd (s : ℕ × ℕ × ℕ × ℕ × ℕ) (h : okB s) : dc (cd s) = s := by
  obtain ⟨a, b, c, d, e⟩ := s
  simp only [okB] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [dc, cd, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem st_okB (w : List ℕ) (hw : w.length = 7) : okB (st w) := by
  have hl : (GG w).length = 8 := by simp [GG, hw]
  have h : ∀ a, (GG w).count a ≤ 8 := fun a => hl ▸ List.count_le_length
  refine ⟨h 0, h 1, h 2, h 3, ?_⟩
  simp only [st]; omega

def pk (l : List ℕ) : ℕ := (l.map (fun c => Nat.pow 8192 c)).sum

theorem pk_dig (c : ℕ) (l : List ℕ) : ∃ A M, pk l = A + 8192 ^ c * (l.count c + 8192 * M) ∧
    A * 8192 ≤ l.length * 8192 ^ c := by
  induction l with
  | nil => exact ⟨0, 0, by simp [pk], by simp⟩
  | cons x l ih =>
    obtain ⟨A, M, h1, h2⟩ := ih
    have e : pk (x :: l) = 8192 ^ x + pk l := by simp [pk]
    rw [e, h1, List.length_cons]
    rcases lt_trichotomy x c with h | h | h
    · refine ⟨A + 8192 ^ x, M, ?_, ?_⟩
      · rw [List.count_cons_of_ne (by omega)]; ring
      · have h3 : 8192 ^ (x + 1) ≤ 8192 ^ c := Nat.pow_le_pow_right (by norm_num) h
        rw [pow_succ] at h3
        nlinarith
    · subst h
      refine ⟨A, M, ?_, ?_⟩
      · rw [List.count_cons_self]; ring
      · nlinarith [Nat.zero_le (8192 ^ x)]
    · obtain ⟨d, rfl⟩ : ∃ d, x = c + 1 + d := ⟨x - (c + 1), by omega⟩
      refine ⟨A, M + 8192 ^ d, ?_, ?_⟩
      · rw [List.count_cons_of_ne (by omega)]; ring
      · nlinarith [Nat.zero_le (8192 ^ c)]

theorem pk_count (c : ℕ) (l : List ℕ) (hl : l.length < 8192) : pk l / 8192 ^ c % 8192 = l.count c := by
  obtain ⟨A, M, h1, h2⟩ := pk_dig c l
  have hp : 0 < 8192 ^ c := by positivity
  have hA : A < 8192 ^ c := by
    by_contra h
    push Not at h
    nlinarith
  rw [h1, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hA, Nat.zero_add, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt List.count_le_length hl)

theorem pk_perm (l l' : List ℕ) (hl : l.length < 8192) (hl' : l'.length < 8192) (h : pk l = pk l') :
    l.Perm l' := by
  rw [List.perm_iff_count]
  intro c
  rw [← pk_count c l hl, ← pk_count c l' hl', h]

def E7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := T7.flatMap (fun p => List.replicate p.2 p.1)

def T1 (x : ℕ) (s : List ℕ) (k : List ℕ → List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) (k [x])
    (fun y r ih => cond (Nat.blt y x) (y :: ih) (k (x :: y :: r))) s

def TF (w : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => []) (fun x _ ih s => T1 x s ih) w

def MF (fl : List ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0)
    (fun _ _ ih w => List.rec (motive := fun _ => ℕ) 0 (fun x t _ => Nat.succ (ih (TF (x :: t) []))) w) fl

def fl1 (x : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun y _ ih => cond (Nat.blt x y) (y :: ih) ih) l

def ap1 (x : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [x] (fun y _ ih => y :: ih) l

def mx1 (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

def wt1 (m : ℕ) : ℕ := cond (Nat.ble m 3) 0 (Nat.pow 9 (Nat.sub m 3))

def go1 (v : List ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ)
    (fun p t => Nat.add (wt1 (MF p p)) (Nat.sub 6 (mx1 2 t)))
    (fun x _ ih p t => Nat.add (wt1 (MF p p)) (ih (ap1 x p) (mx1 (MF (fl1 x p) (fl1 x p)) t))) v

theorem T1_eq (x : ℕ) (k : List ℕ → List ℕ) (s : List ℕ) :
    T1 x s k = (accept x s).2 ++ k (accept x s).1 := by
  induction s with
  | nil => rfl
  | cons y s ih =>
    have e : T1 x (y :: s) k = cond (Nat.blt y x) (y :: T1 x s k) (k (x :: y :: s)) := rfl
    rw [e, ih]
    by_cases h : y < x
    · have hb : Nat.blt y x = true := by rw [Nat.blt_eq]; exact h
      simp [accept, h, hb]
    · have hb : Nat.blt y x = false := by
        rw [Bool.eq_false_iff]; intro h2; rw [Nat.blt_eq] at h2; exact h h2
      simp [accept, h, hb]

theorem TF_eq (w : List ℕ) : ∀ s, TF w s = (w.foldl stp (s, [])).2 := by
  induction w with
  | nil => intro s; rfl
  | cons x w ih =>
    intro s
    have e : TF (x :: w) s = T1 x s (TF w) := rfl
    rw [e, T1_eq, ih, List.foldl_cons]
    simp only [stp]
    rw [stp_out w _ ([] ++ _)]
    simp

theorem MF_eq (l : List ℕ) : ∀ w, MF l w = mf l.length w := by
  induction l with
  | nil => intro w; rfl
  | cons y l ih =>
    intro w
    cases w with
    | nil => rfl
    | cons x w =>
      have e : MF (y :: l) (x :: w) = Nat.succ (MF l (TF (x :: w) [])) := rfl
      rw [e, ih, TF_eq]
      show _ = 1 + mf l.length (TT (x :: w))
      rw [Nat.succ_eq_add_one, Nat.add_comm]; rfl

theorem fl1_eq (x : ℕ) (l : List ℕ) : fl1 x l = l.filter (fun y => decide (x < y)) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have e : fl1 x (y :: l) = cond (Nat.blt x y) (y :: fl1 x l) (fl1 x l) := rfl
    rw [e, ih]
    by_cases h : x < y
    · have hb : Nat.blt x y = true := by rw [Nat.blt_eq]; exact h
      simp [h, hb]
    · have hb : Nat.blt x y = false := by
        rw [Bool.eq_false_iff]; intro h2; rw [Nat.blt_eq] at h2; exact h h2
      simp [h, hb]

theorem ap1_eq (x : ℕ) (l : List ℕ) : ap1 x l = l ++ [x] := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have e : ap1 x (y :: l) = y :: ap1 x l := rfl
    rw [e, ih]; rfl

theorem mx1_eq (a b : ℕ) : mx1 a b = max a b := by
  unfold mx1
  cases h : Nat.ble a b with
  | true => rw [max_eq_right (Nat.le_of_ble_eq_true h)]; rfl
  | false =>
    have : ¬ a ≤ b := fun h2 => by rw [Nat.ble_eq_true_of_le h2] at h; exact absurd h (by simp)
    rw [max_eq_left (by omega)]; rfl

theorem go1_eq (v : List ℕ) : ∀ p t, go1 v p t =
    (v.inits.map (fun q => wt1 (mm (p ++ q)))).sum + (6 - max 2 (max t (tt p v))) := by
  induction v with
  | nil =>
    intro p t
    have e : go1 [] p t = wt1 (MF p p) + (6 - mx1 2 t) := rfl
    rw [e, MF_eq, mx1_eq]
    simp [tt, mm]
  | cons x v ih =>
    intro p t
    have e : go1 (x :: v) p t = wt1 (MF p p) + go1 v (ap1 x p) (mx1 (MF (fl1 x p) (fl1 x p)) t) := rfl
    rw [e, ih, MF_eq, MF_eq, fl1_eq, ap1_eq, mx1_eq]
    have e2 : max 2 (max (max (mm (p.filter (fun y => decide (x < y)))) t) (tt (p ++ [x]) v))
        = max 2 (max t (tt p (x :: v))) := by
      simp only [tt]; omega
    change wt1 (mm p) + (_ + (6 - max 2 (max (max (mm (p.filter (fun y => decide (x < y)))) t) (tt (p ++ [x]) v)))) = _
    rw [e2, List.inits_cons, List.map_cons, List.sum_cons, List.map_map, ← Nat.add_assoc]
    simp [Function.comp_def]

theorem wt_sum (L : List ℕ) (h : ∀ x ∈ L, x ≤ 7) :
    (L.map wt1).sum = (((L.map (fun m => 7 - m)).count 0 * 9 + (L.map (fun m => 7 - m)).count 1) * 9
      + (L.map (fun m => 7 - m)).count 2) * 81 + (L.map (fun m => 7 - m)).count 3 * 9 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hx := h x (by simp)
    rw [List.map_cons, List.sum_cons, ih (fun y hy => h y (by simp [hy]))]
    simp only [List.map_cons, List.count_cons]
    have h0 : wt1 0 = 0 := rfl
    have h1 : wt1 1 = 0 := rfl
    have h2 : wt1 2 = 0 := rfl
    have h3 : wt1 3 = 0 := rfl
    have h4 : wt1 4 = 9 := rfl
    have h5 : wt1 5 = 81 := rfl
    have h6 : wt1 6 = 729 := rfl
    have h7 : wt1 7 = 6561 := rfl
    interval_cases x <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7] <;> norm_num <;> ring

theorem go1_cd (w : List ℕ) (hw : w.length = 7) : go1 w [] 0 = cd (st w) := by
  have h := wt_sum (w.inits.map mm) (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have h1 := mm_le _ p le_rfl
    have h2 := ((List.mem_inits _ _).1 hp).length_le
    omega)
  rw [go1_eq]
  simp only [List.nil_append]
  simp only [List.map_map] at h
  have e : (w.inits.map (fun q => wt1 (mm q))).sum = (w.inits.map (wt1 ∘ mm)).sum := rfl
  have e2 : GG w = w.inits.map ((fun m => 7 - m) ∘ mm) := by simp only [GG, hw]; rfl
  rw [e, h]
  simp only [cd, st, e2, hw]
  omega

theorem pk_base0 : Nat.beq (pk ((List.permutations' [0, 1, 2, 3, 4, 5, 6]).map (fun w => go1 w [] 0)))
    (pk (E7.map cd)) = true := by
  decide +kernel

theorem pk_base : pk ((List.range' 0 7).permutations'.map (fun w => cd (st w))) = pk (E7.map cd) := by
  have hr : List.range' 0 7 = [0, 1, 2, 3, 4, 5, 6] := by simp [List.range'_succ]
  have hm : (List.permutations' [0, 1, 2, 3, 4, 5, 6]).map (fun w => cd (st w)) =
      (List.permutations' [0, 1, 2, 3, 4, 5, 6]).map (fun w => go1 w [] 0) := by
    apply List.map_congr_left
    intro w hw
    exact (go1_cd w (by rw [(List.mem_permutations'.1 hw).length_eq]; simp)).symm
  rw [hr, hm]
  exact Nat.eq_of_beq_eq_true pk_base0

theorem T7_ok : ∀ p ∈ T7, p.1 ∈ RR ∧ (p.1.1 ≤ 8 ∧ p.1.2.1 ≤ 8 ∧ p.1.2.2.1 ≤ 8 ∧ p.1.2.2.2.1 ≤ 8 ∧ p.1.2.2.2.2 ≤ 8) := by
  decide +kernel

theorem E7_len : E7.length < 8192 := by decide +kernel

theorem E7_mem {s : ℕ × ℕ × ℕ × ℕ × ℕ} (h : s ∈ E7) : ∃ p ∈ T7, s = p.1 := by
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 h
  exact ⟨p, hp, List.eq_of_mem_replicate h⟩

theorem dc_map (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (h : ∀ s ∈ l, okB s) : (l.map cd).map dc = l := by
  rw [List.map_map]
  exact (List.map_congr_left (g := fun s => s) (fun s hs => dc_cd s (h s hs))).trans (List.map_id' l)

theorem base_E7 : ((List.range' 0 7).permutations'.map st).Perm E7 := by
  have hlen : ((List.range' 0 7).permutations'.map (fun w => cd (st w))).length < 8192 := by
    rw [List.length_map, ← (List.permutations_perm_permutations' _).length_eq, List.length_permutations]
    simp [Nat.factorial]
  have h := pk_perm _ _ hlen (by rw [List.length_map]; exact E7_len) pk_base
  have h2 := h.map dc
  have e : (List.range' 0 7).permutations'.map (fun w => cd (st w)) =
      ((List.range' 0 7).permutations'.map st).map cd := by rw [List.map_map]; rfl
  rw [e, dc_map, dc_map] at h2
  · exact h2
  · intro s hs
    obtain ⟨p, hp, rfl⟩ := E7_mem hs
    exact (T7_ok p hp).2
  · intro s hs
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hs
    exact st_okB w (by rw [(List.mem_permutations'.1 hw).length_eq]; simp)

theorem base_mem : ∀ s ∈ (List.range' 0 7).permutations'.map st, s ∈ RR := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := E7_mem (base_E7.mem_iff.1 hs)
  exact (T7_ok p hp).1

theorem E7_sum (T : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ)) (g : ℕ × ℕ × ℕ × ℕ × ℕ → ℤ) :
    ((T.flatMap (fun p => List.replicate p.2 p.1)).map g).sum = (T.map (fun p => (p.2 : ℤ) * g p.1)).sum := by
  induction T with
  | nil => rfl
  | cons p T ih => simp [List.flatMap_cons, ih]

theorem base_sum1 : ∀ i < 26, 120 * (T7.map (fun p => (p.2 : ℤ) * gg i p.1)).sum = 6 * pol i 7 := by
  decide +kernel

theorem base_sum : ∀ i < 26, 120 * (((List.range' 0 7).permutations'.map st).map (gg i)).sum = 6 * pol i 7 := by
  intro i hi
  rw [← base_sum1 i hi, (base_E7.map (gg i)).sum_eq]
  congr 1
  exact E7_sum T7 (gg i)

theorem pol_step : ∀ i < 26, ∀ x : ℤ, x * dotP (rowsG.getD i []) x + dotP (rowsH.getD i []) x
    = 12 * (x - 3) * pol i (x + 1) := by
  intro i hi x
  interval_cases i <;> simp only [rowsG, rowsH, List.getD_cons_zero, List.getD_cons_succ, dotP, pol] <;> ring

theorem pol_final (x : ℤ) : x * dotP rowG0 x + dotP rowH0 x = 24 * countPolynomial (x + 1) := by
  simp only [rowG0, rowH0, dotP, pol, countPolynomial]; ring

theorem st_mem (N : ℕ) (h7 : 7 ≤ N) : ∀ a, ∀ w ∈ (List.range' a N).permutations', st w ∈ RR := by
  induction N, h7 using Nat.le_induction with
  | base =>
    intro a w hw
    apply base_mem
    rw [← base_perm a 7]
    exact List.mem_map_of_mem hw
  | succ N h7 ih =>
    intro a w hw
    simp only [List.range'_succ, List.permutations', List.mem_flatMap] at hw
    obtain ⟨z, hz, hw⟩ := hw
    obtain ⟨u, v, rfl, rfl⟩ := aux_mem _ _ _ hw
    obtain ⟨h1, h2, h3⟩ := mem_facts hz
    rw [st_ins u v a (by omega) h2 h3]
    obtain ⟨c4, c0, c1, c2, c3⟩ := RR_closed _ (ih _ _ hz)
    have hm : (u ++ v).length - mm u ∈ GG (u ++ v) :=
      List.mem_map.2 ⟨u, (List.mem_inits _ _).2 ⟨v, rfl⟩, rfl⟩
    generalize (u ++ v).length - mm u = v0 at hm ⊢
    have hc := (List.count_pos_iff (a := v0) (l := GG (u ++ v))).2 hm
    match v0, hc with
    | 0, hc => exact c0 (by simp only [st]; omega)
    | 1, hc => exact c1 (by simp only [st]; omega)
    | 2, hc => exact c2 (by simp only [st]; omega)
    | 3, hc => exact c3 (by simp only [st]; omega)
    | _ + 4, hc => exact c4

theorem dot_sum (N a : ℕ) (F : ℤ) (ih : ∀ i < 26, 120 * AA N a (gg i) = F * pol i N) :
    ∀ r : List (ℤ × ℕ), (∀ p ∈ r, p.2 < 26) → 120 * AA N a (dot r) = F * dotP r N := by
  intro r
  induction r with
  | nil =>
    intro _
    have : dot [] = fun _ => 0 := by funext s; rfl
    rw [this, AA_zero]; simp [dotP]
  | cons p r ihr =>
    intro h
    obtain ⟨c, j⟩ := p
    have e : dot ((c, j) :: r) = fun s => c * gg j s + dot r s := by funext s; rfl
    rw [e, AA_add, AA_mul]
    have h1 := ihr (fun p hp => h p (by simp [hp]))
    have h2 := ih j (h (c, j) (by simp))
    simp only [dotP]
    linear_combination c * h2 + h1

theorem lin_step (N a : ℕ) (h7 : 7 ≤ N) (F : ℤ) (ih : ∀ i < 26, 120 * AA N (a + 1) (gg i) = F * pol i N)
    (f : ℕ × ℕ × ℕ × ℕ × ℕ → ℤ) (r1 r2 : List (ℤ × ℕ)) (b1 : ∀ p ∈ r1, p.2 < 26) (b2 : ∀ p ∈ r2, p.2 < 26)
    (h : ∀ s ∈ RR, 12 * f (upd s 4) = dot r1 s ∧ 12 * Hop f s = dot r2 s) :
    12 * (120 * AA (N + 1) a f) = F * (N * dotP r1 N + dotP r2 N) := by
  have e : 12 * AA (N + 1) a f = N * AA N (a + 1) (dot r1) + AA N (a + 1) (dot r2) := by
    rw [AA_step N a h7, ← AA_mul, ← AA_mul, ← AA_add]
    refine AA_congr N (a + 1) (· ∈ RR) (st_mem N h7 (a + 1)) _ _ ?_
    intro s hs
    obtain ⟨h1, h2⟩ := h s hs
    linear_combination (N : ℤ) * h1 + h2
  have h1 := dot_sum N (a + 1) F ih r1 b1
  have h2 := dot_sum N (a + 1) F ih r2 b2
  linear_combination 120 * e + (N : ℤ) * h1 + h2

theorem closed (N : ℕ) (h7 : 7 ≤ N) : ∀ a, ∀ i < 26, 120 * AA N a (gg i) = ((N - 4).factorial : ℤ) * pol i N := by
  induction N, h7 using Nat.le_induction with
  | base =>
    intro a i hi
    have h := base_sum i hi
    rw [← base_perm a 7, List.map_map] at h
    have e : ((7 - 4).factorial : ℤ) = 6 := by norm_num [Nat.factorial]
    rw [e]; exact_mod_cast h
  | succ N h7 ih =>
    intro a i hi
    have h := lin_step N a h7 _ (ih (a + 1)) (gg i) _ _ (idx_ok.1 i hi).1 (idx_ok.1 i hi).2 (rows_ok i hi)
    rw [pol_step i hi] at h
    have e : N + 1 - 4 = (N - 4) + 1 := by omega
    have e2 : (((N - 4 : ℕ) : ℤ)) = N - 4 := by omega
    rw [e, Nat.factorial_succ]
    push_cast
    rw [e2]
    apply mul_left_cancel₀ (by norm_num : (12 : ℤ) ≠ 0)
    linear_combination h

theorem count_link (n : ℕ) (hn : 8 ≤ n) : (sortedCount n (n - 5) : ℤ) = AA n 1 f0 := by
  classical
  have hinj : Function.Injective (fun σ : Equiv.Perm (Fin n) => List.ofFn (fun i => (σ i).val + 1)) := by
    intro σ τ h
    have h' := List.ofFn_injective h
    ext i
    have : (σ i).val + 1 = (τ i).val + 1 := congrFun h' i
    omega
  have hpp := List.permutations_perm_permutations' (List.range' 1 n)
  have hnd : (List.range' 1 n).permutations'.Nodup :=
    hpp.nodup_iff.1 (List.nodup_permutations _ List.nodup_range')
  have hr : List.ofFn (fun i : Fin n => i.val + 1) = List.range' 1 n := by
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp; omega
  have hr2 : (List.range n).map (· + 1) = List.range' 1 n := by
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp; omega
  have hmem : ∀ σ : Equiv.Perm (Fin n), List.ofFn (fun i => (σ i).val + 1) ∈ (List.range' 1 n).permutations' := by
    intro σ
    rw [List.mem_permutations', ← hr]
    exact Equiv.Perm.ofFn_comp_perm σ (fun i : Fin n => i.val + 1)
  have hS : (Finset.univ.image (fun σ : Equiv.Perm (Fin n) => List.ofFn (fun i => (σ i).val + 1)))
      = (List.range' 1 n).permutations'.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hw
      exact List.mem_toFinset.2 (hmem σ)
    · rw [Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup hnd, ← hpp.length_eq,
        List.length_permutations]
      simp [Fintype.card_perm]
  unfold AA
  rw [← List.sum_toFinset _ hnd, ← hS, Finset.sum_image (fun x _ y _ h => hinj h)]
  unfold sortedCount
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro σ _
  have hm := hmem σ
  have hs := sorted_iff (n - 5) n 1 _ hm
  have hlen := (List.mem_permutations'.1 hm).length_eq
  have hp := (west_iter_perm (n - 5) (List.ofFn (fun i => (σ i).val + 1))).trans (List.mem_permutations'.1 hm)
  generalize List.ofFn (fun i => (σ i).val + 1) = w at *
  have key : west^[n - 5] w = (List.range n).map (· + 1) ↔ (st w).2.2.2.2 = 4 := by
    rw [hr2]
    have h1 : west^[n - 5] w = List.range' 1 n ↔ (west^[n - 5] w).Pairwise (· < ·) := by
      constructor
      · intro h; rw [h]; exact List.pairwise_lt_range'
      · intro h
        exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1 (by omega)) h List.pairwise_lt_range' hp
    rw [h1, hs]
    simp only [st, hlen, List.length_range']
    omega
  simp only [f0, key]

end Prove2MeStackSortingPassCount.Proof_count_at_most_n_minus_five

open Prove2MeStackSortingPassCount.Proof_count_at_most_n_minus_five

theorem Prove2MeStackSortingPassCount.count_at_most_n_minus_five (n : ℕ) (hn : 8 ≤ n) :
    (60 : ℤ) * sortedCount n (n - 5) =
      ((n - 5).factorial : ℤ) * countPolynomial n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h7 : 7 ≤ N := by omega
  rw [count_link _ hn]
  have h := lin_step N 1 h7 _ (closed N h7 2) f0 _ _ idx_ok.2.1 idx_ok.2.2 row0_ok
  rw [pol_final] at h
  have e : N + 1 - 5 = N - 4 := by omega
  rw [e]; push_cast
  linarith
