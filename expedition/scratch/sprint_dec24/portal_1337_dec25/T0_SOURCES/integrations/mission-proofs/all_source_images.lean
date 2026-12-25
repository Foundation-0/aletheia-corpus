-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeCurrieMorphicWords.Proof_all_source_images.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeCurrieMorphicWords

open Prove2MeCurrieMorphicWords

open scoped BigOperators

namespace Prove2MeCurrieMorphicWords.Proof_all_source_images

abbrev St := Word × (Letter × Letter) × (Letter × Letter)

def gB : Bool → Morphism
  | false => gamma
  | true => gammaReverse

def sB : Bool → Letter
  | false => 0
  | true => 2

def L2 : Bool → List (Letter × Letter)
  | false => [(0,1),(0,2),(1,0),(1,2),(2,0)]
  | true => [(1,0),(2,0),(0,1),(2,1),(0,2)]

def nxt : Bool → Letter → Letter
  | false => ![1,0,0]
  | true => ![1,0,0]

def mm : Word → Word → Option (Word × Letter × Letter)
  | a :: x, b :: y => if a = b then (mm x y).map (fun t => (a :: t.1, t.2)) else some ([], a, b)
  | [], _ => none
  | _ :: _, [] => none

def rv (h : Morphism) : Morphism := fun c => (h c).reverse

def Rt (B : Bool) (h : Morphism) (a b : Letter) : Word × Letter × Letter :=
  (mm (h a ++ h (nxt B a)) (h b ++ h (nxt B b))).getD ([], 0, 0)

def im (B : Bool) (h : Morphism) (s : St) : St :=
  ((Rt (!B) (rv h) s.2.1.1 s.2.2.1).1.reverse ++ applyMorphism h s.1 ++ (Rt B h s.2.1.2 s.2.2.2).1,
   ((Rt (!B) (rv h) s.2.1.1 s.2.2.1).2.1, (Rt B h s.2.1.2 s.2.2.2).2.1),
   ((Rt (!B) (rv h) s.2.1.1 s.2.2.1).2.2, (Rt B h s.2.1.2 s.2.2.2).2.2))

def W (B : Bool) : ℕ → St
  | 0 => ([0], (2,1), (1,2))
  | 1 => match B with
    | false => ([2,0], (1,2), (0,1))
    | true => ([0,2], (1,0), (2,1))
  | k + 2 => im B (gB B) (W B k)

def sw (s : St) : St := (s.1, s.2.2, s.2.1)

abbrev V3 := ℕ × ℕ × ℕ

def Mv (v : V3) : V3 := (v.1 + v.2.2, v.1, v.2.1 + v.2.2)

def cc : ℕ → V3
  | 0 => (0,0,1)
  | 1 => (0,0,0)
  | 2 => (1,0,0)
  | _ => (1,0,1)

def nv : ℕ → V3
  | 0 => (1,0,0)
  | 1 => (1,0,1)
  | k + 2 => ((Mv (nv k)).1 + (cc (k % 4)).1, (Mv (nv k)).2.1 + (cc (k % 4)).2.1, (Mv (nv k)).2.2 + (cc (k % 4)).2.2)

def Qv : ℕ → V3
  | 0 => (1,1,0)
  | 1 => (1,0,1)
  | 2 => (1,1,1)
  | k + 3 => Mv (Qv (k + 1))

def dt (h : Morphism) (v : V3) : ℕ := (h 0).length * v.1 + (h 1).length * v.2.1 + (h 2).length * v.2.2

def cv (w : Word) : V3 := (w.count 0, w.count 1, w.count 2)

def kap (B : Bool) (h : Morphism) (k : ℕ) : ℕ :=
  (Rt (!B) (rv h) (W B k).2.1.1 (W B k).2.2.1).1.length + (Rt B h (W B k).2.1.2 (W B k).2.2.2).1.length

def scond (Sh : List St) (y1 y2 : Word) : Word → Word → Bool
  | e1 :: s1, e2 :: s2 => decide (e1 = e2) ||
      (match mm (s1 ++ y1) (s2 ++ y2) with
        | some (w, d1, d2) => decide (w = []) || decide ((w, (e1, d1), (e2, d2)) ∈ Sh) || decide ((w, (e2, d2), (e1, d1)) ∈ Sh)
        | none => false) ||
      decide (s1 = s2) || decide (s1 ++ y1 = s2) || decide (s1 = s2 ++ y2) || decide (s1 ++ y1 = s2 ++ y2)
  | _, _ => true

def rcheck (B : Bool) (h : Morphism) : Prop :=
  ∀ p ∈ L2 B, ∀ q ∈ L2 B, p.1 ≠ q.1 → mm (h p.1 ++ h p.2) (h q.1 ++ h q.2) = some (Rt B h p.1 q.1)

def scheck (B : Bool) (h : Morphism) (Sh : List St) : Prop :=
  ∀ p ∈ L2 B, ∀ q ∈ L2 B, ∀ t1 ∈ (h p.1).tails, ∀ t2 ∈ (h q.1).tails, scond Sh (h p.2) (h q.2) t1 t2 = true

def lcheck (h : Morphism) : Prop := ∀ c, 1 ≤ (h c).length ∧ (h c).length ≤ 30

def echeck (B : Bool) (h : Morphism) (Sh : List St) : Prop :=
  ∀ p ∈ L2 B, ∀ q ∈ L2 B, (decide (p.1 = q.1) || decide (p.2 = q.2) || decide ((im B h ([], p, q)).1 = []) || decide (im B h ([], p, q) ∈ Sh) || decide (sw (im B h ([], p, q)) ∈ Sh)) = true

def Bch (B : Bool) (h : Morphism) (Sh : List St) : Prop :=
  lcheck h ∧ rcheck B h ∧ rcheck (!B) (rv h) ∧ scheck B h Sh ∧ echeck B h Sh

def itg (B : Bool) (n : ℕ) : Word := (applyMorphism (gB B))^[n] [sB B]

def dc1 (Sh : List St) (T : Word) : Prop := ∀ u ∈ Sh, u.1.length ≤ T.length ∧
  (u.1 <+: T → ∀ q' < 31, 1 ≤ q' → 148086271 * q' ≤ u.1.length * 10^8 →
        (q' + u.1.length ≤ T.length ∧ ¬ u.1 <+: T.drop q'))

instance dc1_dec (Sh : List St) (T : Word) : Decidable (dc1 Sh T) := by
  unfold dc1; infer_instance

def dcheck (B : Bool) (h : Morphism) (Sh : List St) : Prop :=
  (∀ p ∈ L2 B, ∀ q ∈ L2 B, p.2 = q.1 → ∀ r ∈ L2 B, q.2 = r.1 → ∀ s ∈ L2 B, r.2 = s.1 →
    ∀ t ∈ (h p.1).tails, t ≠ [] → dc1 Sh (t ++ (h p.2 ++ (h q.2 ++ (h r.2 ++ h s.2))))) ∧ ∀ u ∈ Sh, u.1.length ≤ 45

instance rcheck_dec (B : Bool) (h : Morphism) : Decidable (rcheck B h) := by
  unfold rcheck; infer_instance

instance scheck_dec (B : Bool) (h : Morphism) (Sh : List St) : Decidable (scheck B h Sh) := by
  unfold scheck; infer_instance

instance lcheck_dec (h : Morphism) : Decidable (lcheck h) := by
  unfold lcheck; infer_instance

instance echeck_dec (B : Bool) (h : Morphism) (Sh : List St) : Decidable (echeck B h Sh) := by
  unfold echeck; infer_instance

instance Bch_dec (B : Bool) (h : Morphism) (Sh : List St) : Decidable (Bch B h Sh) := by
  unfold Bch; infer_instance

instance dcheck_dec (B : Bool) (h : Morphism) (Sh : List St) : Decidable (dcheck B h Sh) := by
  unfold dcheck; infer_instance

def pairs2 (B : Bool) (h : Morphism) : List Word :=
  ((L2 B).flatMap (fun p => (h p.1).tails.flatMap (fun t => if t = [] then [] else [(t ++ h p.2).take 2]))).dedup

def H1 (B : Bool) (h : Morphism) (Sh : List St) : Prop :=
  (∀ s ∈ Sh, ∀ t ∈ Sh, s.1 = t.1 → s = t) ∧
  (∀ s ∈ Sh, s.1 ≠ [] ∧ s.2.1.1 ≠ s.2.2.1 ∧ s.2.1.2 ≠ s.2.2.2 ∧ s.1.length < kap B h 0 + dt h (nv 0) ∧
    s.2.1.1 :: s.1 ++ [s.2.2.2] <:+: applyMorphism h (itg B 9))

def H2 (B : Bool) (h : Morphism) : Prop :=
  (∀ k < 40, kap B h (k % 8) + dt h (nv k) < kap B h ((k+1) % 8) + dt h (nv (k+1))) ∧
  (∀ k < 8, kap B h k < 80)

def H3 (B : Bool) (h : Morphism) : Prop :=
  (∀ k < 40, (kap B h (k % 8) + dt h (nv k)) * 10^8 < 148086271 * dt h (Qv k)) ∧
  (kap B h 0 + dt h (nv 0)) * 10^8 < 148086271 * dt h (1,0,1)

def H4 (B : Bool) (h : Morphism) : Prop :=
  ∀ k < 8, 5 * kap B h k + 3 ≤ dt h (match k % 4 with | 0 => (1,4,3) | 1 => (2,3,1) | 2 => (4,1,2) | _ => (3,2,4))

def H5 (B : Bool) (h : Morphism) : Prop :=
  (pairs2 B h).length = 5 ∧ (∀ w ∈ pairs2 B h, w.length = 2 → w <:+: applyMorphism h (itg B 9)) ∧
  (∀ w ∈ pairs2 B h, w.length = 2) ∧ (∀ c : Letter, [c] <:+: applyMorphism h (itg B 9))

instance H1_dec (B : Bool) (h : Morphism) (Sh : List St) : Decidable (H1 B h Sh) := by
  unfold H1; infer_instance

instance H2_dec (B : Bool) (h : Morphism) : Decidable (H2 B h) := by
  unfold H2; infer_instance

instance H3_dec (B : Bool) (h : Morphism) : Decidable (H3 B h) := by
  unfold H3; infer_instance

instance H4_dec (B : Bool) (h : Morphism) : Decidable (H4 B h) := by
  unfold H4; infer_instance

instance H5_dec (B : Bool) (h : Morphism) : Decidable (H5 B h) := by
  unfold H5; infer_instance

def Hch (B : Bool) (h : Morphism) (Sh : List St) : Prop :=
  Bch B h Sh ∧ H1 B h Sh ∧ H2 B h ∧ H3 B h ∧ H4 B h ∧ H5 B h ∧ dcheck B h Sh

instance Hch_dec (B : Bool) (h : Morphism) (Sh : List St) : Decidable (Hch B h Sh) := by
  unfold Hch; infer_instance

theorem bc0 (B : Bool) : Bch B (gB B) [W B 0, W B 1] := by
  revert B; decide +kernel

theorem am_append (h : Morphism) (u v : Word) :
    applyMorphism h (u ++ v) = applyMorphism h u ++ applyMorphism h v := by simp [applyMorphism]

theorem am_cons (h : Morphism) (c : Letter) (v : Word) :
    applyMorphism h (c :: v) = h c ++ applyMorphism h v := by simp [applyMorphism]

theorem am_nil (h : Morphism) : applyMorphism h [] = [] := by simp [applyMorphism]

theorem am_rv (h : Morphism) (z : Word) :
    applyMorphism (rv h) z.reverse = (applyMorphism h z).reverse := by
  induction z with
  | nil => simp [am_nil]
  | cons c z ih => rw [List.reverse_cons, am_append, ih, am_cons, am_cons, am_nil]; simp [rv]

theorem mm_some : ∀ (x y p : Word) (a b : Letter), mm x y = some (p, a, b) →
    a ≠ b ∧ (∃ x', x = p ++ a :: x') ∧ ∃ y', y = p ++ b :: y'
  | [], _, _, _, _, h => by simp [mm] at h
  | _ :: _, [], _, _, _, h => by simp [mm] at h
  | c :: x, d :: y, p, a, b, h => by
    by_cases hcd : c = d
    · subst hcd
      simp only [mm, if_true, Option.map_eq_some_iff] at h
      obtain ⟨⟨p', a', b'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      obtain ⟨h3, ⟨x', rfl⟩, y', rfl⟩ := mm_some x y p' a' b' h1
      exact ⟨h3, ⟨x', rfl⟩, y', rfl⟩
    · simp only [mm, if_neg hcd, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hcd, ⟨x, rfl⟩, y, rfl⟩

theorem mm_app (p x y : Word) (a b : Letter) (h : a ≠ b) :
    mm (p ++ a :: x) (p ++ b :: y) = some (p, a, b) := by
  induction p with
  | nil => simp [mm, h]
  | cons c p ih => simp [mm, ih]

theorem mis_unique {p p' x x' y y' : Word} {a b a' b' : Letter}
    (h1 : p ++ a :: x = p' ++ a' :: x') (h2 : p ++ b :: y = p' ++ b' :: y')
    (hab : a ≠ b) (hab' : a' ≠ b') : p = p' ∧ a = a' ∧ b = b' := by
  have e := mm_app p x y a b hab
  rw [h1, h2, mm_app p' x' y' a' b' hab'] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  exact ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩

theorem com_prefix : ∀ (p v x y r1 r2 : Word) (d1 d2 : Letter), p ++ x = v ++ d1 :: r1 →
    p ++ y = v ++ d2 :: r2 → d1 ≠ d2 → ∃ v', v = p ++ v'
  | [], v, _, _, _, _, _, _, _, _, _ => ⟨v, rfl⟩
  | c :: p, [], _, _, _, _, _, _, h1, h2, hd => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1 h2
    exact absurd (h1.1.symm.trans h2.1) hd
  | c :: p, e :: v, x, y, r1, r2, d1, d2, h1, h2, hd => by
    simp only [List.cons_append, List.cons.injEq] at h1 h2
    obtain ⟨v', hv⟩ := com_prefix p v x y r1 r2 d1 d2 h1.2 h2.2 hd
    exact ⟨v', by rw [hv, h1.1]; rfl⟩

def Ch (B : Bool) (z : Word) : Prop := ∀ x a b y, z = x ++ a :: b :: y → (a, b) ∈ L2 B

theorem Ch.sub {B : Bool} {z : Word} (h : Ch B z) {x u y : Word} (e : z = x ++ u ++ y) : Ch B u := by
  intro x' a b y' e'
  exact h (x ++ x') a b (y' ++ y) (by rw [e, e']; simp)

theorem Ch.rev {B : Bool} {z : Word} (h : Ch B z) : Ch (!B) z.reverse := by
  intro x a b y e
  have h1 : z = y.reverse ++ b :: a :: x.reverse := by
    have := congrArg List.reverse e
    simpa using this
  have h2 := h _ _ _ _ h1
  clear h1 e h
  cases B <;> revert a b <;> decide

theorem right_desub (B : Bool) (h : Morphism) (hl : lcheck h) (hr : rcheck B h) :
    ∀ (n1 n2 v r1 r2 : Word) (d1 d2 : Letter), Ch B n1 → Ch B n2 →
      applyMorphism h n1 = v ++ d1 :: r1 → applyMorphism h n2 = v ++ d2 :: r2 → d1 ≠ d2 →
      60 ≤ r1.length → 60 ≤ r2.length →
      ∃ u b1 b2 t1 t2, n1 = u ++ b1 :: t1 ∧ n2 = u ++ b2 :: t2 ∧ b1 ≠ b2 ∧
        v = applyMorphism h u ++ (Rt B h b1 b2).1 ∧ d1 = (Rt B h b1 b2).2.1 ∧ d2 = (Rt B h b1 b2).2.2
  | [], _, _, _, _, _, _, _, _, h1, _, _, _, _ => by simp [am_nil] at h1
  | _ :: _, [], _, _, _, _, _, _, _, _, h2, _, _, _ => by simp [am_nil] at h2
  | a :: n1, b :: n2, v, r1, r2, d1, d2, c1, c2, h1, h2, hd, l1, l2 => by
    rw [am_cons] at h1 h2
    by_cases hab : a = b
    · subst hab
      obtain ⟨v', rfl⟩ := com_prefix _ _ _ _ _ _ _ _ h1 h2 hd
      simp only [List.append_assoc, List.append_cancel_left_eq] at h1 h2
      obtain ⟨u, b1, b2, t1, t2, e1, e2, e3, e4, e5, e6⟩ := right_desub B h hl hr n1 n2 v' r1 r2 d1 d2
        (c1.sub (x := [a]) (y := []) (by simp)) (c2.sub (x := [a]) (y := []) (by simp)) h1 h2 hd l1 l2
      exact ⟨a :: u, b1, b2, t1, t2, by simp [e1], by simp [e2], e3, by rw [am_cons, e4]; simp, e5, e6⟩
    · have la := (hl a).2
      have lb := (hl b).2
      have k1 := congrArg List.length h1
      have k2 := congrArg List.length h2
      simp only [List.length_append, List.length_cons] at k1 k2
      cases n1 with
      | nil => simp [am_nil] at k1; omega
      | cons c n1 =>
      cases n2 with
      | nil => simp [am_nil] at k2; omega
      | cons d n2 =>
      have m := hr (a, c) (c1 [] a c n1 rfl) (b, d) (c2 [] b d n2 rfl) hab
      obtain ⟨q0, ⟨x', q1⟩, y', q2⟩ := mm_some _ _ (Rt B h a b).1 (Rt B h a b).2.1 (Rt B h a b).2.2 m
      simp only at q1 q2
      rw [am_cons, ← List.append_assoc, q1, List.append_assoc] at h1
      rw [am_cons, ← List.append_assoc, q2, List.append_assoc] at h2
      obtain ⟨w1, w2, w3⟩ := mis_unique h1 h2 q0 hd
      exact ⟨[], a, b, c :: n1, d :: n2, rfl, rfl, hab, by simp [am_nil, w1], w2.symm, w3.symm⟩

theorem left_desub (B : Bool) (h : Morphism) (hl : lcheck h) (hr : rcheck (!B) (rv h))
    (n1 n2 v r1 r2 : Word) (d1 d2 : Letter) (c1 : Ch B n1) (c2 : Ch B n2)
    (h1 : applyMorphism h n1 = r1 ++ d1 :: v) (h2 : applyMorphism h n2 = r2 ++ d2 :: v) (hd : d1 ≠ d2)
    (l1 : 60 ≤ r1.length) (l2 : 60 ≤ r2.length) :
      ∃ u b1 b2 t1 t2, n1 = t1 ++ b1 :: u ∧ n2 = t2 ++ b2 :: u ∧ b1 ≠ b2 ∧
        v = (Rt (!B) (rv h) b1 b2).1.reverse ++ applyMorphism h u ∧ d1 = (Rt (!B) (rv h) b1 b2).2.1 ∧
        d2 = (Rt (!B) (rv h) b1 b2).2.2 := by
  obtain ⟨u, b1, b2, t1, t2, e1, e2, e3, e4, e5, e6⟩ := right_desub (!B) (rv h)
    (fun c => by simpa [rv] using hl c) hr n1.reverse n2.reverse v.reverse r1.reverse r2.reverse d1 d2
    c1.rev c2.rev (by rw [am_rv, h1]; simp) (by rw [am_rv, h2]; simp) hd (by simpa) (by simpa)
  refine ⟨u.reverse, b1, b2, t1.reverse, t2.reverse, ?_, ?_, e3, ?_, e5, e6⟩
  · have := congrArg List.reverse e1; simpa using this
  · have := congrArg List.reverse e2; simpa using this
  · have := congrArg List.reverse e4
    rw [List.reverse_append] at this
    rw [← List.reverse_reverse u, am_rv] at this
    simpa using this

theorem locate (h : Morphism) : ∀ (z l r : Word) (e : Letter), applyMorphism h z = l ++ e :: r →
    ∃ x c y p s, z = x ++ c :: y ∧ h c = p ++ e :: s ∧ l = applyMorphism h x ++ p ∧ r = s ++ applyMorphism h y
  | [], _, _, _, h1 => by simp [am_nil] at h1
  | c :: z, l, r, e, h1 => by
    rw [am_cons, List.append_eq_append_iff] at h1
    rcases h1 with ⟨a, h2, h3⟩ | ⟨a, h2, h3⟩
    · obtain ⟨x, c', y, p, s, e1, e2, e3, e4⟩ := locate h z a r e h3
      exact ⟨c :: x, c', y, p, s, by simp [e1], e2, by rw [h2, e3, am_cons]; simp, e4⟩
    · cases a with
      | nil =>
        obtain ⟨x, c', y, p, s, e1, e2, e3, e4⟩ := locate h z [] r e (by simpa using h3.symm)
        exact ⟨c :: x, c', y, p, s, by simp [e1], e2, by rw [am_cons, List.append_assoc, ← e3]; simpa using h2.symm, e4⟩
      | cons f a =>
        simp only [List.cons_append, List.cons.injEq] at h3
        obtain ⟨rfl, h3⟩ := h3
        exact ⟨[], c, z, l, a, rfl, h2, by simp [am_nil], h3⟩

theorem itg_succ (B : Bool) (n : ℕ) : itg B (n+1) = applyMorphism (gB B) (itg B n) := by
  unfold itg; rw [Function.iterate_succ_apply']

theorem iter_append (g : Morphism) (n : ℕ) (u v : Word) :
    (applyMorphism g)^[n] (u ++ v) = (applyMorphism g)^[n] u ++ (applyMorphism g)^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, am_append, ih]

theorem len_am (h : Morphism) (hl : lcheck h) (w : Word) : w.length ≤ (applyMorphism h w).length := by
  induction w with
  | nil => simp
  | cons c w ih => rw [am_cons]; have := (hl c).1; simp only [List.length_append, List.length_cons]; omega

theorem itg_pos (B : Bool) (n : ℕ) : 1 ≤ (itg B n).length := by
  induction n with
  | zero => simp [itg]
  | succ n ih => rw [itg_succ]; exact ih.trans (len_am _ (bc0 B).1 _)

theorem itg5 (B : Bool) : ∃ x y z u, itg B 5 = x ++ [sB B] ++ y ++ [sB B] ++ z ++ [sB B] ++ u := by
  cases B
  · exact ⟨[], [1,2], [2], [1,0,2,0,1,2,0,1,0,2], by decide +kernel⟩
  · exact ⟨[], [0,1,0], [1,0], [0,2,1,0,2,0,1,0,2,0,2,1,0], by decide +kernel⟩

theorem itg_three (B : Bool) (n : ℕ) : ∃ x y z u, itg B (n+5) = x ++ itg B n ++ y ++ itg B n ++ z ++ itg B n ++ u := by
  obtain ⟨x, y, z, u, e⟩ := itg5 B
  refine ⟨(applyMorphism (gB B))^[n] x, (applyMorphism (gB B))^[n] y, (applyMorphism (gB B))^[n] z,
    (applyMorphism (gB B))^[n] u, ?_⟩
  have : itg B (n+5) = (applyMorphism (gB B))^[n] (itg B 5) := by
    unfold itg; rw [Function.iterate_add_apply]
  rw [this, e]; simp only [iter_append]; rfl

theorem itg_ext (B : Bool) (j n : ℕ) : ∃ X Y, itg B (j+5*n) = X ++ itg B j ++ Y ∧ n ≤ X.length ∧ n ≤ Y.length := by
  induction n with
  | zero => exact ⟨[], [], by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨X, Y, e, h1, h2⟩ := ih
    obtain ⟨x, y, z, u, e'⟩ := itg_three B (j+5*n)
    have p := itg_pos B (j+5*n)
    refine ⟨x ++ itg B (j+5*n) ++ y ++ X, Y ++ z ++ itg B (j+5*n) ++ u, ?_, ?_, ?_⟩
    · rw [show j + 5*(n+1) = j+5*n+5 by ring, e']
      conv_lhs => rw [e]
      conv_rhs => rw [e]
      simp only [List.append_assoc]
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega

theorem len2 : ∀ (B : Bool) (c : Letter), (gB B c).length ≤ 2 := by decide

theorem ch_itg (B : Bool) (n : ℕ) : Ch B (itg B n) := by
  induction n with
  | zero =>
    intro x a b y e
    have := congrArg List.length e
    simp [itg] at this; omega
  | succ n ih =>
    intro x a b y e
    rw [itg_succ] at e
    obtain ⟨x', c, y', p, s, e1, e2, -, e4⟩ := locate _ _ _ _ _ e
    have K1 : ∀ B c, ∀ i : Fin 3, ∀ a b, ((gB B c)[i.val]? ≠ some a ∨ (gB B c)[i.val+1]? ≠ some b ∨ (a,b) ∈ L2 B) := by decide +kernel
    have K2 : ∀ B, ∀ p ∈ L2 B, ∀ a b, (gB B p.1).getLast? = some a → (gB B p.2).head? = some b → (a,b) ∈ L2 B := by decide +kernel
    have hl := (bc0 B).1
    cases s with
    | cons b' s =>
      simp only [List.cons_append, List.cons.injEq] at e4
      obtain ⟨rfl, -⟩ := e4
      have l2 : (gB B c).length ≤ 2 := len2 B c
      have : p.length < 3 := by rw [e2] at l2; simp at l2; omega
      rcases K1 B c ⟨p.length, this⟩ a b with h | h | h
      · exact absurd (by simp [e2]) h
      · exact absurd (by simp [e2]) h
      · exact h
    | nil =>
      cases y' with
      | nil => simp [am_nil] at e4
      | cons d y' =>
        rw [am_cons] at e4
        have h1 := (hl d).1
        apply K2 B (c, d) (ih x' c d y' e1)
        · simp [e2]
        · cases hd : gB B d with
          | nil => simp [hd] at h1
          | cons f t => simp [hd] at e4; simp [e4.1]

theorem desub (B : Bool) (h : Morphism) (Sh : List St) (hc : Bch B h Sh) (z : Word) (cz : Ch B z)
    (w l1 r1 l2 r2 : Word) (e1 d1 e2 d2 : Letter)
    (h1 : applyMorphism h z = l1 ++ e1 :: (w ++ d1 :: r1)) (h2 : applyMorphism h z = l2 ++ e2 :: (w ++ d2 :: r2))
    (he : e1 ≠ e2) (hd : d1 ≠ d2) (hw : w ≠ [])
    (k1 : 100 ≤ l1.length) (k2 : 100 ≤ l2.length) (k3 : 100 ≤ r1.length) (k4 : 100 ≤ r2.length) :
    ((w,(e1,d1),(e2,d2)) ∈ Sh ∨ (w,(e2,d2),(e1,d1)) ∈ Sh) ∨
    ∃ t1 t2 u a1 b1 a2 b2 y1 y2, z = t1 ++ a1 :: (u ++ b1 :: y1) ∧ z = t2 ++ a2 :: (u ++ b2 :: y2) ∧
      a1 ≠ a2 ∧ b1 ≠ b2 ∧ (w,(e1,d1),(e2,d2)) = im B h (u,(a1,b1),(a2,b2)) ∧
      ∃ S, applyMorphism h (t1 ++ [a1]) = l1 ++ e1 :: S ∧ applyMorphism h (t2 ++ [a2]) = l2 ++ e2 :: S := by
  obtain ⟨hl, hr, hr', hs, -⟩ := hc
  obtain ⟨x1, c1, y1, p1, s1, a1, a2, a3, a4⟩ := locate _ _ _ _ _ h1
  obtain ⟨x2, c2, y2, p2, s2, b1, b2, b3, b4⟩ := locate _ _ _ _ _ h2
  have cut : (∃ m1 n1 m2 n2, y1 = m1 ++ n1 ∧ y2 = m2 ++ n2 ∧
      s1 ++ applyMorphism h m1 = s2 ++ applyMorphism h m2) ∨
      ((w,(e1,d1),(e2,d2)) ∈ Sh ∨ (w,(e2,d2),(e1,d1)) ∈ Sh) := by
    have q1 := (hl c1).2
    have q2 := (hl c2).2
    rw [a2] at q1; rw [b2] at q2
    have q3 := congrArg List.length a4
    have q4 := congrArg List.length b4
    simp only [List.length_append, List.length_cons] at q1 q2 q3 q4
    cases y1 with
    | nil => simp [am_nil] at q3; omega
    | cons f1 y1 =>
    cases y2 with
    | nil => simp [am_nil] at q4; omega
    | cons f2 y2 =>
    have sc := hs (c1,f1) (cz x1 c1 f1 y1 a1) (c2,f2) (cz x2 c2 f2 y2 b1) (e1 :: s1)
      (by rw [List.mem_tails, a2]; exact List.suffix_append _ _) (e2 :: s2)
      (by rw [List.mem_tails, b2]; exact List.suffix_append _ _)
    simp only [scond, Bool.or_eq_true, decide_eq_true_eq] at sc
    rw [am_cons, ← List.append_assoc] at a4 b4
    rcases sc with ((((sc | sc) | sc) | sc) | sc) | sc
    · exact absurd sc he
    · right
      split at sc
      · rename_i w' d1' d2' hm
        obtain ⟨m0, ⟨x', m1⟩, y', m2⟩ := mm_some _ _ _ _ _ hm
        rw [m1, List.append_assoc] at a4
        rw [m2, List.append_assoc] at b4
        obtain ⟨rfl, rfl, rfl⟩ := mis_unique a4 b4 hd m0
        simp only [Bool.or_eq_true, decide_eq_true_eq] at sc
        rcases sc with (sc | sc) | sc
        · exact absurd sc hw
        · exact Or.inl sc
        · exact Or.inr sc
      · simp at sc
    · left; exact ⟨[], _, [], _, rfl, rfl, by simp [am_nil, sc]⟩
    · left; exact ⟨[f1], y1, [], _, rfl, rfl, by simp [am_nil, am_cons, sc]⟩
    · left; exact ⟨[], _, [f2], y2, rfl, rfl, by simp [am_nil, am_cons, sc]⟩
    · left; exact ⟨[f1], y1, [f2], y2, rfl, rfl, by simp [am_nil, am_cons, sc]⟩
  rcases cut with ⟨m1, n1, m2, n2, rfl, rfl, hm⟩ | cut
  swap
  · exact Or.inl cut
  right
  rw [am_append, ← List.append_assoc] at a4 b4
  rw [← hm] at b4
  obtain ⟨v, rfl⟩ := com_prefix _ _ _ _ _ _ _ _ a4.symm b4.symm hd
  rw [List.append_assoc (s1 ++ applyMorphism h m1), List.append_cancel_left_eq] at a4 b4
  obtain ⟨u2, g1, g2, t1, t2, f1, f2, f3, f4, f5, f6⟩ := right_desub B h hl hr n1 n2 v r1 r2 d1 d2
    (cz.sub (x := x1 ++ c1 :: m1) (y := []) (by simp [a1])) (cz.sub (x := x2 ++ c2 :: m2) (y := []) (by simp [b1]))
    a4.symm b4.symm hd (by omega) (by omega)
  have L1 : applyMorphism h (x1 ++ c1 :: m1) = l1 ++ e1 :: (s1 ++ applyMorphism h m1) := by
    rw [am_append, am_cons, a2, a3]; simp
  have L2' : applyMorphism h (x2 ++ c2 :: m2) = l2 ++ e2 :: (s1 ++ applyMorphism h m1) := by
    rw [am_append, am_cons, b2, b3, hm]; simp
  obtain ⟨u1, i1, i2, o1, o2, j1, j2, j3, j4, j5, j6⟩ := left_desub B h hl hr' _ _ _ _ _ _ _
    (cz.sub (x := []) (y := n1) (by simp [a1])) (cz.sub (x := []) (y := n2) (by simp [b1])) L1 L2' he (by omega) (by omega)
  refine ⟨o1, o2, u1 ++ u2, i1, g1, i2, g2, t1, t2, ?_, ?_, j3, f3, ?_, (Rt (!B) (rv h) i1 i2).1.reverse, ?_, ?_⟩
  · have : z = (x1 ++ c1 :: m1) ++ n1 := by simp [a1]
    rw [this, j1, f1]; simp
  · have : z = (x2 ++ c2 :: m2) ++ n2 := by simp [b1]
    rw [this, j2, f2]; simp
  · simp only [im, Prod.mk.injEq]
    exact ⟨by rw [j4, f4, am_append]; simp, ⟨j5, f5⟩, j6, f6⟩
  · rw [j1, j4, show o1 ++ i1 :: u1 = (o1 ++ [i1]) ++ u1 by simp, am_append] at L1
    have : applyMorphism h (o1 ++ [i1]) ++ applyMorphism h u1 =
      (l1 ++ e1 :: (Rt (!B) (rv h) i1 i2).1.reverse) ++ applyMorphism h u1 := by rw [L1]; simp
    exact List.append_cancel_right this
  · rw [j2, j4, show o2 ++ i2 :: u1 = (o2 ++ [i2]) ++ u1 by simp, am_append] at L2'
    have : applyMorphism h (o2 ++ [i2]) ++ applyMorphism h u1 =
      (l2 ++ e2 :: (Rt (!B) (rv h) i1 i2).1.reverse) ++ applyMorphism h u1 := by rw [L2']; simp
    exact List.append_cancel_right this

theorem cv_append (u v : Word) : cv (u ++ v) = cv u + cv v := by simp [cv]

theorem cv_len (w : Word) : w.length = (cv w).1 + (cv w).2.1 + (cv w).2.2 := by
  induction w with
  | nil => simp [cv]
  | cons c w ih =>
    rw [show c :: w = [c] ++ w by rfl, cv_append, List.length_append, ih]
    fin_cases c <;> simp [cv] <;> ring

theorem Mv_add (u v : V3) : Mv (u + v) = Mv u + Mv v := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨a', b', c'⟩ := v
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Mv] <;> omega

theorem Mv_mono {u v : V3} (h : u ≤ v) : Mv u ≤ Mv v := by
  simp only [Mv, Prod.le_def] at *; omega

theorem cv_am (B : Bool) (w : Word) : cv (applyMorphism (gB B) w) = Mv (cv w) := by
  induction w with
  | nil => simp [am_nil, cv, Mv]
  | cons c w ih =>
    rw [am_cons, cv_append, ih, show c :: w = [c] ++ w by rfl, cv_append, Mv_add]
    congr 1
    clear ih
    revert B c; decide

theorem dt_add (h : Morphism) (u v : V3) : dt h (u + v) = dt h u + dt h v := by
  simp only [dt, Prod.fst_add, Prod.snd_add]; ring

theorem dt_mono (h : Morphism) {u v : V3} (e : u ≤ v) : dt h u ≤ dt h v := by
  simp only [Prod.le_def] at e
  unfold dt; gcongr <;> omega

theorem len_dt (h : Morphism) (w : Word) : (applyMorphism h w).length = dt h (cv w) := by
  induction w with
  | nil => simp [am_nil, cv, dt]
  | cons c w ih =>
    rw [am_cons, List.length_append, ih, show c :: w = [c] ++ w by rfl, cv_append, dt_add]
    congr 1
    fin_cases c <;> simp [cv, dt]

def Lo (k : ℕ) : List V3 := if k = 0 then [(1,1,0),(1,0,1)] else [Qv k]

theorem Lo_step (k : ℕ) (v : V3) (h : v ∈ Lo k) : ∃ v' ∈ Lo (k+2), v' ≤ Mv v := by
  match k with
  | 0 =>
    simp only [Lo, if_true, List.mem_cons, List.not_mem_nil, or_false] at h
    refine ⟨(1,1,1), by simp [Lo, Qv], ?_⟩
    rcases h with rfl | rfl <;> decide
  | k + 1 =>
    simp only [Lo, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, List.mem_singleton] at h
    subst h
    exact ⟨Qv (k+3), by simp [Lo], le_refl _⟩

theorem mm_symm : ∀ x y : Word, mm y x = (mm x y).map (fun t => (t.1, t.2.2, t.2.1))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: x, b :: y => by
    by_cases h : a = b
    · subst h; simp [mm, mm_symm x y, Function.comp_def]
    · simp [mm, h, Ne.symm h]

theorem Rt_symm (B : Bool) (h : Morphism) (a b : Letter) :
    Rt B h b a = ((Rt B h a b).1, (Rt B h a b).2.2, (Rt B h a b).2.1) := by
  unfold Rt
  rw [mm_symm]
  cases mm (h a ++ h (nxt B a)) (h b ++ h (nxt B b)) <;> rfl

theorem im_sw (B : Bool) (h : Morphism) (s : St) : im B h (sw s) = sw (im B h s) := by
  simp only [im, sw, Rt_symm (!B) (rv h) s.2.1.1, Rt_symm B h s.2.1.2]

theorem pre_split {l1 l2 r1 r2 : Word} {e1 e2 : Letter} (h : l1 ++ e1 :: r1 = l2 ++ e2 :: r2)
    (hl : l1.length < l2.length) : ∃ r, r ≠ [] ∧ l2 ++ [e2] = (l1 ++ [e1]) ++ r ∧ r1 = r ++ r2 := by
  have h' : (l1 ++ [e1]) ++ r1 = (l2 ++ [e2]) ++ r2 := by simpa using h
  rw [List.append_eq_append_iff] at h'
  rcases h' with ⟨a, h2, h3⟩ | ⟨a, h2, h3⟩
  · refine ⟨a, ?_, h2, h3⟩
    rintro rfl
    have := congrArg List.length h2
    simp at this; omega
  · have := congrArg List.length h2
    simp at this; omega

theorem seed_low (B : Bool) (k : ℕ) (hk : k < 2) (z l1 r1 l2 r2 : Word) (e1 e2 : Letter) (cz : Ch B z)
    (h1 : z = l1 ++ e1 :: ((W B k).1 ++ r1)) (h2 : z = l2 ++ e2 :: ((W B k).1 ++ r2))
    (hl : l1.length < l2.length) : ∃ v ∈ Lo k, cv (l1 ++ [e1]) + v ≤ cv (l2 ++ [e2]) := by
  obtain ⟨r, hr, e3, e4⟩ := pre_split (h1.symm.trans h2) hl
  have key : ∃ v ∈ Lo k, v ≤ cv r := by
    have c3 : Ch B (r ++ ((W B k).1 ++ r2)) := cz.sub (x := l1 ++ [e1]) (y := []) (by rw [← e4, h1]; simp)
    have gen : ∀ c c' : Letter, ∀ r'' : Word, cv [c, c'] ≤ cv (c :: c' :: r'') := by
      intro c c' r''
      rw [show c :: c' :: r'' = [c, c'] ++ r'' by rfl, cv_append]
      simp [Prod.le_def]
    match r, hr with
    | [c], _ =>
      exfalso
      interval_cases k <;> cases B <;> simp only [W, List.cons_append, List.nil_append, List.cons.injEq] at e4 c3
      all_goals
        obtain ⟨rfl, -⟩ := e4
        exact absurd (c3 [] _ _ _ rfl) (by decide)
    | c :: c' :: r'', _ =>
      have m := c3 [] c c' _ rfl
      interval_cases k
      · have hc : c = 0 := by
          cases B <;> simp only [W, List.cons_append, List.nil_append, List.cons.injEq] at e4 <;> exact e4.1.symm
        subst hc
        have hc' : c' = 1 ∨ c' = 2 := by
          clear * - m
          revert B c'; decide
        rcases hc' with rfl | rfl
        · exact ⟨(1,1,0), by decide, gen 0 1 r''⟩
        · exact ⟨(1,0,1), by decide, gen 0 2 r''⟩
      · cases B
        · simp only [W, List.cons_append, List.nil_append, List.cons.injEq] at e4
          obtain ⟨rfl, rfl, -⟩ := e4
          exact ⟨(1,0,1), by decide, gen 2 0 r''⟩
        · simp only [W, List.cons_append, List.nil_append, List.cons.injEq] at e4
          obtain ⟨rfl, rfl, -⟩ := e4
          exact ⟨(1,0,1), by decide, gen 0 2 r''⟩
  obtain ⟨v, hv, hv'⟩ := key
  exact ⟨v, hv, by rw [e3, cv_append (l1 ++ [e1]) r]; exact add_le_add_right hv' _⟩

theorem pre_lt (h : Morphism) {t1 t2 r1 r2 S l1 l2 : Word} {a1 a2 e1 e2 : Letter}
    (e : t1 ++ a1 :: r1 = t2 ++ a2 :: r2)
    (h1 : applyMorphism h (t1 ++ [a1]) = l1 ++ e1 :: S) (h2 : applyMorphism h (t2 ++ [a2]) = l2 ++ e2 :: S)
    (hl : l1.length < l2.length) : t1.length < t2.length := by
  by_contra hn
  have e' : (t2 ++ [a2]) ++ r2 = (t1 ++ [a1]) ++ r1 := by simpa using e.symm
  rw [List.append_eq_append_iff] at e'
  have k1 := congrArg List.length h1
  have k2 := congrArg List.length h2
  simp only [List.length_append, List.length_cons] at k1 k2
  rcases e' with ⟨a, h3, -⟩ | ⟨a, h3, -⟩
  · rw [h3, am_append, List.length_append] at k1; omega
  · have := congrArg List.length h3
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    have ha : a = [] := by rw [← List.length_eq_zero_iff]; omega
    subst ha
    rw [h3, List.append_nil] at k2; omega

theorem mp_base (B : Bool) : ∀ (n : ℕ) (w : Word), w.length ≤ n → ∀ (j : ℕ) (l1 r1 l2 r2 : Word) (e1 d1 e2 d2 : Letter),
    itg B j = l1 ++ e1 :: (w ++ d1 :: r1) → itg B j = l2 ++ e2 :: (w ++ d2 :: r2) → e1 ≠ e2 → d1 ≠ d2 → w ≠ [] →
    ∃ k, ((w,(e1,d1),(e2,d2)) = W B k ∨ (w,(e2,d2),(e1,d1)) = W B k) ∧
      (l1.length < l2.length → ∃ v ∈ Lo k, cv (l1 ++ [e1]) + v ≤ cv (l2 ++ [e2])) := by
  intro n
  induction n with
  | zero => intro w hw _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact absurd (List.length_eq_zero_iff.mp (by omega)) h
  | succ n ih =>
    intro w hw j l1 r1 l2 r2 e1 d1 e2 d2 h1 h2 he hd hne
    have seed : ∀ k < 2, ((w,(e1,d1),(e2,d2)) = W B k ∨ (w,(e2,d2),(e1,d1)) = W B k) →
        ∃ k, ((w,(e1,d1),(e2,d2)) = W B k ∨ (w,(e2,d2),(e1,d1)) = W B k) ∧
      (l1.length < l2.length → ∃ v ∈ Lo k, cv (l1 ++ [e1]) + v ≤ cv (l2 ++ [e2])) := by
      intro k hk hw
      have hw' : w = (W B k).1 := by rcases hw with hw | hw <;> rw [← hw]
      exact ⟨k, hw, fun hl => seed_low B k hk _ l1 (d1 :: r1) l2 (d2 :: r2) e1 e2 (ch_itg B j)
        (by rw [← hw']; exact h1) (by rw [← hw']; exact h2) hl⟩
    have seed' : ((w,(e1,d1),(e2,d2)) ∈ [W B 0, W B 1] ∨ (w,(e2,d2),(e1,d1)) ∈ [W B 0, W B 1]) →
        ∃ k, ((w,(e1,d1),(e2,d2)) = W B k ∨ (w,(e2,d2),(e1,d1)) = W B k) ∧
      (l1.length < l2.length → ∃ v ∈ Lo k, cv (l1 ++ [e1]) + v ≤ cv (l2 ++ [e2])) := by
      intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (h | h) | (h | h)
      · exact seed 0 (by omega) (Or.inl h)
      · exact seed 1 (by omega) (Or.inl h)
      · exact seed 0 (by omega) (Or.inr h)
      · exact seed 1 (by omega) (Or.inr h)
    obtain ⟨X, Y, eX, hX, hY⟩ := itg_ext B j 100
    rw [show j + 5*100 = (j+499)+1 by omega, itg_succ] at eX
    have g1 : applyMorphism (gB B) (itg B (j+499)) = (X ++ l1) ++ e1 :: (w ++ d1 :: (r1 ++ Y)) := by
      rw [eX, h1]; simp
    have g2 : applyMorphism (gB B) (itg B (j+499)) = (X ++ l2) ++ e2 :: (w ++ d2 :: (r2 ++ Y)) := by
      rw [eX, h2]; simp
    rcases desub B (gB B) _ (bc0 B) _ (ch_itg B _) w _ _ _ _ e1 d1 e2 d2 g1 g2 he hd hne
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) with h | h
    · exact seed' h
    obtain ⟨t1, t2, u, a1, b1, a2, b2, y1, y2, z1, z2, ha, hb, him, S, s1, s2⟩ := h
    have hwu : w = (im B (gB B) (u,(a1,b1),(a2,b2))).1 := by rw [← him]
    cases u with
    | nil =>
      have m1 := (ch_itg B (j+499)) t1 a1 b1 y1 z1
      have m2 := (ch_itg B (j+499)) t2 a2 b2 y2 z2
      have ec := (bc0 B).2.2.2.2 _ m1 _ m2
      rw [← him] at ec
      simp only [Bool.or_eq_true, decide_eq_true_eq, sw] at ec
      rcases ec with (((ec | ec) | ec) | ec) | ec
      · exact absurd ec ha
      · exact absurd ec hb
      · exact absurd ec hne
      · exact seed' (Or.inl (by simpa using ec))
      · exact seed' (Or.inr (of_decide_eq_true ec))
    | cons c u =>
      have m1 := (ch_itg B (j+499)) t1 a1 c (u ++ b1 :: y1) (by rw [z1]; rfl)
      have m2 := (ch_itg B (j+499)) t2 a2 c (u ++ b2 :: y2) (by rw [z2]; rfl)
      have big : (c :: u).length < (applyMorphism (gB B) (c :: u)).length := by
        have lu := len_am (gB B) (bc0 B).1 u
        rw [am_cons, List.length_append, List.length_cons]
        by_cases two : 2 ≤ (gB B c).length
        · omega
        have one := ((bc0 B).1 c).1
        have hBc : B = true ∧ c = 1 := by
          clear * - m1 m2 ha two
          revert B a1 a2 c; decide
        obtain ⟨rfl, rfl⟩ := hBc
        cases u with
        | nil =>
          exfalso
          have n1 := (ch_itg true (j+499)) (t1 ++ [a1]) 1 b1 y1 (by rw [z1]; simp)
          have n2 := (ch_itg true (j+499)) (t2 ++ [a2]) 1 b2 y2 (by rw [z2]; simp)
          clear * - n1 n2 hb
          revert b1 b2; decide
        | cons c' u =>
          have n1 := (ch_itg true (j+499)) (t1 ++ [a1]) 1 c' (u ++ b1 :: y1) (by rw [z1]; simp)
          have h2 : 2 ≤ (gB true c').length := by
            clear * - n1
            revert c'; decide
          have lu' := len_am (gB true) (bc0 true).1 u
          rw [am_cons, List.length_append, List.length_cons]; omega
      have hlen : (c :: u).length < w.length := by
        rw [hwu]
        simp only [im, List.length_append] at big ⊢
        omega
      obtain ⟨k, hk, hlow⟩ := ih (c :: u) (by omega) (j+499) t1 y1 t2 y2 a1 b1 a2 b2 z1 z2 ha hb (by simp)
      refine ⟨k+2, ?_, ?_⟩
      · rcases hk with hk | hk
        · left; rw [him, hk]; rfl
        · right
          have := congrArg sw him
          rw [← im_sw] at this
          simp only [sw] at this
          rw [this, hk]; rfl
      · intro hl
        obtain ⟨v, hv, hv'⟩ := hlow (pre_lt (gB B) (z1.symm.trans z2) s1 s2 (by simp only [List.length_append]; omega))
        obtain ⟨v', hv1, hv2⟩ := Lo_step k v hv
        refine ⟨v', hv1, ?_⟩
        have q := Mv_mono hv'
        rw [Mv_add, ← cv_am, ← cv_am, s1, s2,
          show X ++ l1 ++ e1 :: S = X ++ (l1 ++ [e1]) ++ S by simp,
          show X ++ l2 ++ e2 :: S = X ++ (l2 ++ [e2]) ++ S by simp] at q
        rw [cv_append _ S, cv_append _ S, cv_append X, cv_append X] at q
        generalize cv (l1 ++ [e1]) = p1 at *
        generalize cv (l2 ++ [e2]) = p2 at *
        simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at *
        omega

theorem mp_h (B : Bool) (h : Morphism) (Sh : List St) (hc : Bch B h Sh) (j : ℕ) (w l1 r1 l2 r2 : Word)
    (e1 d1 e2 d2 : Letter)
    (h1 : applyMorphism h (itg B j) = l1 ++ e1 :: (w ++ d1 :: r1))
    (h2 : applyMorphism h (itg B j) = l2 ++ e2 :: (w ++ d2 :: r2)) (he : e1 ≠ e2) (hd : d1 ≠ d2) (hne : w ≠ []) :
    ((w,(e1,d1),(e2,d2)) ∈ Sh ∨ (w,(e2,d2),(e1,d1)) ∈ Sh) ∨
    ∃ k, ((w,(e1,d1),(e2,d2)) = im B h (W B k) ∨ (w,(e2,d2),(e1,d1)) = im B h (W B k)) ∧
      (l1.length < l2.length → ∃ v ∈ Lo k, l1.length + dt h v ≤ l2.length) := by
  obtain ⟨X, Y, eX, hX, hY⟩ := itg_ext B j 100
  have pX := len_am h hc.1 X
  have pY := len_am h hc.1 Y
  have g1 : applyMorphism h (itg B (j+5*100)) = (applyMorphism h X ++ l1) ++ e1 :: (w ++ d1 :: (r1 ++ applyMorphism h Y)) := by
    rw [eX, am_append, am_append, h1]; simp
  have g2 : applyMorphism h (itg B (j+5*100)) = (applyMorphism h X ++ l2) ++ e2 :: (w ++ d2 :: (r2 ++ applyMorphism h Y)) := by
    rw [eX, am_append, am_append, h2]; simp
  rcases desub B h _ hc _ (ch_itg B _) w _ _ _ _ e1 d1 e2 d2 g1 g2 he hd hne
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) with h | h
  · exact Or.inl h
  obtain ⟨t1, t2, u, a1, b1, a2, b2, y1, y2, z1, z2, ha, hb, him, S, s1, s2⟩ := h
  by_cases hu : u = []
  · subst hu
    have m1 := (ch_itg B _) t1 a1 b1 y1 z1
    have m2 := (ch_itg B _) t2 a2 b2 y2 z2
    have ec := hc.2.2.2.2 _ m1 _ m2
    rw [← him] at ec
    simp only [Bool.or_eq_true, decide_eq_true_eq, sw] at ec
    rcases ec with (((ec | ec) | ec) | ec) | ec
    · exact absurd ec ha
    · exact absurd ec hb
    · exact absurd ec hne
    · exact Or.inl (Or.inl (by simpa using ec))
    · exact Or.inl (Or.inr (of_decide_eq_true ec))
  right
  obtain ⟨k, hk, hlow⟩ := mp_base B _ u (le_refl _) _ t1 y1 t2 y2 a1 b1 a2 b2 z1 z2 ha hb hu
  refine ⟨k, ?_, ?_⟩
  · rcases hk with hk | hk
    · left; rw [him, hk]
    · right
      have := congrArg sw him
      rw [← im_sw] at this
      simp only [sw] at this
      rw [this, hk]
  · intro hl
    obtain ⟨v, hv, hv'⟩ := hlow (pre_lt h (z1.symm.trans z2) s1 s2 (by simp only [List.length_append]; omega))
    refine ⟨v, hv, ?_⟩
    have q := dt_mono h hv'
    rw [dt_add, ← len_dt, ← len_dt, s1, s2] at q
    simp only [List.length_append, List.length_cons] at q
    omega

theorem im_snd (B : Bool) (h : Morphism) {s t : St} (e : s.2 = t.2) : (im B h s).2 = (im B h t).2 := by
  simp only [im, e]

theorem W_per (B : Bool) : ∀ k, (W B (k+8)).2 = (W B k).2
  | 0 => by revert B; decide +kernel
  | 1 => by revert B; decide +kernel
  | k + 2 => im_snd B (gB B) (W_per B k)

theorem W_mod (B : Bool) (k : ℕ) : (W B k).2 = (W B (k % 8)).2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 8
    · rw [Nat.mod_eq_of_lt hk]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 8 := ⟨k - 8, by omega⟩
      rw [W_per, ih m (by omega), Nat.add_mod_right]

theorem kap_mod (B : Bool) (h : Morphism) (k : ℕ) : kap B h k = kap B h (k % 8) := by
  unfold kap; rw [W_mod B k]

theorem W_cv (B : Bool) : ∀ k, cv (W B k).1 = nv k
  | 0 => by revert B; decide
  | 1 => by revert B; decide
  | k + 2 => by
    have key : ∀ B : Bool, ∀ i < 8, cv (Rt (!B) (rv (gB B)) (W B i).2.1.1 (W B i).2.2.1).1.reverse +
        cv (Rt B (gB B) (W B i).2.1.2 (W B i).2.2.2).1 = cc (i % 4) := by decide +kernel
    have kk := key B (k % 8) (Nat.mod_lt _ (by omega))
    rw [← W_mod B k, Nat.mod_mod_of_dvd k (by norm_num : 4 ∣ 8)] at kk
    have e : nv (k+2) = Mv (nv k) + cc (k % 4) := rfl
    rw [e, ← kk, ← W_cv B k]
    change cv (_ ++ applyMorphism (gB B) (W B k).1 ++ _) = _
    rw [cv_append, cv_append, cv_am]
    abel

theorem im_len (B : Bool) (h : Morphism) (k : ℕ) :
    (im B h (W B k)).1.length = kap B h (k % 8) + dt h (nv k) := by
  rw [← kap_mod, ← W_cv B k, ← len_dt]
  simp only [im, kap, List.length_append, List.length_reverse]; omega

theorem dl_big : ∀ k, 20 ≤ k → nv k + (60,50,60) ≤ nv (k+1) := by
  have key : ∀ i < 4, ∀ v w : V3, v + (60,50,60) ≤ w →
      Mv v + cc i + (60,50,60) ≤ Mv w + cc ((i+1) % 4) := by
    intro i hi v w h
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Mv] at *
    interval_cases i <;> simp only [cc, Nat.reduceAdd, Nat.reduceMod] <;> omega
  have two : ∀ k, nv (20+k) + (60,50,60) ≤ nv (20+k+1) ∧ nv (20+k+1) + (60,50,60) ≤ nv (20+k+2) := by
    intro k
    induction k with
    | zero => constructor <;> decide +kernel
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have := key ((20+k) % 4) (Nat.mod_lt _ (by omega)) _ _ ih.1
      rw [show ((20+k) % 4 + 1) % 4 = (20+k+1) % 4 by omega] at this
      exact this
  intro k hk
  have := (two (k-20)).1
  rwa [show 20 + (k-20) = k by omega] at this

theorem im_len_lt (B : Bool) (h : Morphism) (hl : lcheck h) (hc : H2 B h) (k : ℕ) :
    (im B h (W B k)).1.length < (im B h (W B (k+1))).1.length := by
  rw [im_len, im_len]
  by_cases hk : k < 40
  · exact hc.1 k hk
  · have q := dt_mono h (dl_big k (by omega))
    rw [dt_add] at q
    have a0 := (hl 0).1
    have a2 := (hl 2).1
    have a1 := (hl 1).1
    have : 170 ≤ dt h (60,50,60) := by simp only [dt]; omega
    have := hc.2 (k % 8) (Nat.mod_lt _ (by omega))
    omega

theorem im_mono (B : Bool) (h : Morphism) (hl : lcheck h) (hc : H2 B h) :
    StrictMono (fun k => (im B h (W B k)).1.length) := strictMono_nat_of_lt_succ (im_len_lt B h hl hc)

def Lh (B : Bool) (h : Morphism) (u : Word) : Prop := ∃ j l r, applyMorphism h (itg B j) = l ++ u ++ r

theorem fwdR (B : Bool) (h : Morphism) (hr : rcheck B h) (b1 b2 c : Letter) (hb : b1 ≠ b2) (hc : (b2,c) ∈ L2 B) :
    ∃ r, h b2 ++ h c = (Rt B h b1 b2).1 ++ (Rt B h b1 b2).2.2 :: r := by
  have n1 : (b1, nxt B b1) ∈ L2 B := by clear * -; revert B b1; decide
  obtain ⟨-, -, r, e⟩ := mm_some _ _ (Rt B h b1 b2).1 (Rt B h b1 b2).2.1 (Rt B h b1 b2).2.2 (hr _ n1 _ hc hb)
  exact ⟨r, e⟩

theorem fwdL (B : Bool) (h : Morphism) (hr : rcheck (!B) (rv h)) (a1 a2 d : Letter) (ha : a1 ≠ a2) (hd : (d,a2) ∈ L2 B) :
    ∃ r, h d ++ h a2 = r ++ (Rt (!B) (rv h) a1 a2).2.2 :: (Rt (!B) (rv h) a1 a2).1.reverse := by
  have hd' : (a2, d) ∈ L2 (!B) := by clear * - hd; revert B a2 d; decide
  obtain ⟨r, e⟩ := fwdR (!B) (rv h) hr a1 a2 d ha hd'
  refine ⟨r.reverse, ?_⟩
  have := congrArg List.reverse e
  simpa [rv] using this

/-- forward image of an occurrence, using the left letter `a2` and the right letter `b2` -/
theorem fwd (B : Bool) (h : Morphism) (Sh : List St) (hc : Bch B h Sh) (u : Word) (a1 a2 b1 b2 : Letter)
    (ha : a1 ≠ a2) (hb : b1 ≠ b2) (z x y : Word) (cz : Ch B z) (e : z = x ++ a2 :: (u ++ b2 :: y)) (hx : x ≠ []) (hy : y ≠ []) :
    ∃ l r, applyMorphism h z = l ++ (Rt (!B) (rv h) a1 a2).2.2 ::
      (((Rt (!B) (rv h) a1 a2).1.reverse ++ applyMorphism h u ++ (Rt B h b1 b2).1) ++ (Rt B h b1 b2).2.2 :: r) ∧
      applyMorphism h (x ++ [a2]) = l ++ (Rt (!B) (rv h) a1 a2).2.2 :: (Rt (!B) (rv h) a1 a2).1.reverse := by
  obtain ⟨-, hr, hr', -, -⟩ := hc
  obtain ⟨x', d, rfl⟩ : ∃ x' d, x = x' ++ [d] := ⟨x.dropLast, x.getLast hx, (List.dropLast_append_getLast hx).symm⟩
  obtain ⟨c, y', rfl⟩ := List.exists_cons_of_ne_nil hy
  obtain ⟨r, er⟩ := fwdR B h hr b1 b2 c hb (cz (x' ++ [d] ++ a2 :: u) b2 c y' (by rw [e]; simp))
  obtain ⟨l, el⟩ := fwdL B h hr' a1 a2 d ha (cz x' d a2 (u ++ b2 :: c :: y') (by rw [e]; simp))
  have e2 : applyMorphism h (x' ++ [d] ++ [a2]) = (applyMorphism h x' ++ l) ++ (Rt (!B) (rv h) a1 a2).2.2 :: (Rt (!B) (rv h) a1 a2).1.reverse := by
    rw [show x' ++ [d] ++ [a2] = x' ++ [d, a2] by simp, am_append, am_cons, am_cons, am_nil, List.append_nil, el]; simp
  refine ⟨applyMorphism h x' ++ l, r ++ applyMorphism h y', ?_, e2⟩
  rw [e, show x' ++ [d] ++ a2 :: (u ++ b2 :: c :: y') = (x' ++ [d] ++ [a2]) ++ (u ++ b2 :: c :: y') by simp,
    am_append, e2, am_append, am_cons, am_cons, ← List.append_assoc (h b2), er]
  simp

theorem W_ne (B : Bool) (k : ℕ) : (W B k).2.1.1 ≠ (W B k).2.2.1 ∧ (W B k).2.1.2 ≠ (W B k).2.2.2 := by
  rw [W_mod]
  have : ∀ B, ∀ i < 8, (W B i).2.1.1 ≠ (W B i).2.2.1 ∧ (W B i).2.1.2 ≠ (W B i).2.2.2 := by decide +kernel
  exact this B _ (Nat.mod_lt _ (by omega))

theorem third_step (B : Bool) (h : Morphism) (Sh : List St) (hc : Bch B h Sh) (s : St)
    (h1 : s.2.1.1 ≠ s.2.2.1) (h2 : s.2.1.2 ≠ s.2.2.2)
    (hs : ∃ j l r, itg B j = l ++ (s.2.1.1 :: s.1 ++ [s.2.2.2]) ++ r) :
    Lh B h ((im B h s).2.1.1 :: (im B h s).1 ++ [(im B h s).2.2.2]) := by
  obtain ⟨j, l, r, e⟩ := hs
  obtain ⟨X, Y, eX, hX, hY⟩ := itg_ext B j 1
  obtain ⟨l', r', e1, -⟩ := fwd B h Sh hc s.1 s.2.2.1 s.2.1.1 s.2.1.2 s.2.2.2 h1.symm h2 _ (X ++ l) (r ++ Y)
    (ch_itg B (j+5*1)) (by rw [eX, e]; simp) (by intro hh; simp at hh; simp [hh.1] at hX)
    (by intro hh; simp at hh; simp [hh.2] at hY)
  refine ⟨j+5*1, l', r', ?_⟩
  rw [e1]
  simp only [im, Rt_symm (!B) (rv h) s.2.1.1 s.2.2.1]
  simp

theorem W_third (B : Bool) : ∀ k, ∃ j l r, itg B j = l ++ ((W B k).2.1.1 :: (W B k).1 ++ [(W B k).2.2.2]) ++ r
  | 0 => by
    have : ∀ B, ((W B 0).2.1.1 :: (W B 0).1 ++ [(W B 0).2.2.2]) <:+: itg B 6 := by decide +kernel
    obtain ⟨l, r, e⟩ := this B
    exact ⟨6, l, r, e.symm⟩
  | 1 => by
    have : ∀ B, ((W B 1).2.1.1 :: (W B 1).1 ++ [(W B 1).2.2.2]) <:+: itg B 6 := by decide +kernel
    obtain ⟨l, r, e⟩ := this B
    exact ⟨6, l, r, e.symm⟩
  | k + 2 => by
    obtain ⟨j, l, r, e⟩ := third_step B (gB B) _ (bc0 B) (W B k) (W_ne B k).1 (W_ne B k).2 (W_third B k)
    exact ⟨j+1, l, r, by rw [itg_succ]; exact e⟩

def Can (B : Bool) (h : Morphism) (Sh : List St) (s : St) : Prop := s ∈ Sh ∨ ∃ k, s = im B h (W B k)

theorem can_uniq (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) (s t : St)
    (hs : Can B h Sh s) (ht : Can B h Sh t) (e : s.1 = t.1) : s = t := by
  have mono := im_mono B h hc.1.1 hc.2.2.1
  have big : ∀ k, kap B h 0 + dt h (nv 0) ≤ (im B h (W B k)).1.length := by
    intro k
    have := mono.monotone (Nat.zero_le k)
    change (im B h (W B 0)).1.length ≤ _ at this
    rwa [im_len B h 0] at this
  rcases hs with hs | ⟨k, rfl⟩ <;> rcases ht with ht | ⟨m, rfl⟩
  · exact hc.2.1.1 s hs t ht e
  · have := (hc.2.1.2 s hs).2.2.2.1
    rw [e] at this; have := big m; omega
  · have := (hc.2.1.2 t ht).2.2.2.1
    rw [← e] at this; have := big k; omega
  · have : k = m := mono.injective (by simp only [e])
    rw [this]

theorem can_third (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) (s : St) (hs : Can B h Sh s) :
    Lh B h (s.2.1.1 :: s.1 ++ [s.2.2.2]) := by
  rcases hs with hs | ⟨k, rfl⟩
  · obtain ⟨l, r, e⟩ := (hc.2.1.2 s hs).2.2.2.2
    exact ⟨9, l, r, e.symm⟩
  · exact third_step B h Sh hc.1 (W B k) (W_ne B k).1 (W_ne B k).2 (W_third B k)

theorem lh_common (B : Bool) (h : Morphism) (u v : Word) (hu : Lh B h u) (hv : Lh B h v) :
    ∃ j l r l' r', applyMorphism h (itg B j) = l ++ u ++ r ∧ applyMorphism h (itg B j) = l' ++ v ++ r' := by
  have up : ∀ j n, ∃ X Y, itg B (j+n) = X ++ itg B j ++ Y := by
    intro j n
    induction n with
    | zero => exact ⟨[], [], by simp⟩
    | succ n ih =>
      have g0 : ∀ m, ∃ X Y, itg B (m+1) = X ++ itg B m ++ Y := by
        intro m
        have e0 : ∃ X Y, itg B 1 = X ++ [sB B] ++ Y := by
          cases B
          · exact ⟨[], [1], by decide⟩
          · exact ⟨[], [0], by decide⟩
        obtain ⟨X, Y, e⟩ := e0
        refine ⟨(applyMorphism (gB B))^[m] X, (applyMorphism (gB B))^[m] Y, ?_⟩
        have : itg B (m+1) = (applyMorphism (gB B))^[m] (itg B 1) := by
          unfold itg; rw [Function.iterate_add_apply]
        rw [this, e]; simp only [iter_append]; rfl
      obtain ⟨X, Y, e⟩ := ih
      obtain ⟨X', Y', e'⟩ := g0 (j+n)
      exact ⟨X' ++ X, Y ++ Y', by rw [← Nat.add_assoc, e', e]; simp⟩
  obtain ⟨j, l, r, e⟩ := hu
  obtain ⟨j', l', r', e'⟩ := hv
  obtain ⟨X, Y, eX⟩ := up j j'
  obtain ⟨X', Y', eX'⟩ := up j' j
  rw [Nat.add_comm] at eX'
  exact ⟨j+j', applyMorphism h X ++ l, r ++ applyMorphism h Y, applyMorphism h X' ++ l', r' ++ applyMorphism h Y',
    by rw [eX, am_append, am_append, e]; simp, by rw [eX', am_append, am_append, e']; simp⟩

theorem mp_can (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) (w : Word) (hw : w ≠ []) (e1 d1 e2 d2 : Letter)
    (he : e1 ≠ e2) (hd : d1 ≠ d2) (h1 : Lh B h (e1 :: w ++ [d1])) (h2 : Lh B h (e2 :: w ++ [d2])) :
    Can B h Sh (w,(e1,d1),(e2,d2)) ∨ Can B h Sh (w,(e2,d2),(e1,d1)) := by
  obtain ⟨j, l, r, l', r', a, b⟩ := lh_common B h _ _ h1 h2
  rcases mp_h B h Sh hc.1 j w l r l' r' e1 d1 e2 d2 (by rw [a]; simp) (by rw [b]; simp) he hd hw with (h | h) | ⟨k, h | h, -⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr ⟨k, h⟩)
  · exact Or.inr (Or.inr ⟨k, h⟩)

theorem lh_sub (B : Bool) (h : Morphism) {u x v y : Word} (hu : Lh B h u) (e : u = x ++ v ++ y) : Lh B h v := by
  obtain ⟨j, l, r, e'⟩ := hu
  exact ⟨j, l ++ x, y ++ r, by rw [e', e]; simp⟩

theorem lh_ext (B : Bool) (h : Morphism) (hl : lcheck h) {w : Word} (hw : Lh B h w) : ∃ e d, Lh B h (e :: w ++ [d]) := by
  obtain ⟨j, l, r, e⟩ := hw
  obtain ⟨X, Y, eX, hX, hY⟩ := itg_ext B j 1
  have pX := hX.trans (len_am h hl X)
  have pY := hY.trans (len_am h hl Y)
  have e2 : applyMorphism h (itg B (j+5*1)) = (applyMorphism h X ++ l) ++ w ++ (r ++ applyMorphism h Y) := by
    rw [eX, am_append, am_append, e]; simp
  have n1 : applyMorphism h X ++ l ≠ [] := by
    intro hh; have := congrArg List.length hh; simp only [List.length_append, List.length_nil] at this; omega
  have n2 : r ++ applyMorphism h Y ≠ [] := by
    intro hh; have := congrArg List.length hh; simp only [List.length_append, List.length_nil] at this; omega
  obtain ⟨d, y, hy⟩ := List.exists_cons_of_ne_nil n2
  rw [hy, ← List.dropLast_append_getLast n1] at e2
  exact ⟨(applyMorphism h X ++ l).getLast n1, d, j+5*1, (applyMorphism h X ++ l).dropLast, y, by rw [e2]; simp⟩

theorem fin_neutral : ∀ E : Finset (Fin 3 × Fin 3), E.Nonempty →
    (∀ p ∈ E, ∀ q ∈ E, p.1 ≠ q.1 → p.2 ≠ q.2 → ((p.1,q.2) ∈ E ∨ (q.1,p.2) ∈ E) ∧ ¬ ((p.1,q.2) ∈ E ∧ (q.1,p.2) ∈ E) ∧
      ∀ q' ∈ E, p.1 ≠ q'.1 → p.2 ≠ q'.2 → q' = q) →
    E.card + 1 = (E.image Prod.fst).card + (E.image Prod.snd).card := by
  decide +kernel

open Classical in
noncomputable def Ew (B : Bool) (h : Morphism) (w : Word) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter (fun p => Lh B h (p.1 :: w ++ [p.2]))

open Classical in
noncomputable def An (B : Bool) (h : Morphism) (n : ℕ) : Finset Word :=
  (List.finite_length_eq (Fin 3) n).toFinset.filter (fun u => Lh B h u)

theorem mem_An (B : Bool) (h : Morphism) (n : ℕ) (u : Word) : u ∈ An B h n ↔ u.length = n ∧ Lh B h u := by
  simp [An]

theorem neutral (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) (w : Word) (hw : w ≠ []) (hL : Lh B h w) :
    (Ew B h w).card + 1 = ((Ew B h w).image Prod.fst).card + ((Ew B h w).image Prod.snd).card := by
  have mE : ∀ p, p ∈ Ew B h w ↔ Lh B h (p.1 :: w ++ [p.2]) := by intro p; simp [Ew]
  apply fin_neutral
  · obtain ⟨e, d, hh⟩ := lh_ext B h hc.1.1 hL
    exact ⟨(e,d), (mE _).2 hh⟩
  have U : ∀ p ∈ Ew B h w, ∀ q ∈ Ew B h w, p.1 ≠ q.1 → p.2 ≠ q.2 → ∀ p' ∈ Ew B h w, ∀ q' ∈ Ew B h w, p'.1 ≠ q'.1 → p'.2 ≠ q'.2 →
      (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p) := by
    intro p hp q hq h1 h2 p' hp' q' hq' h1' h2'
    have c1 := mp_can B h Sh hc w hw p.1 p.2 q.1 q.2 h1 h2 ((mE p).1 hp) ((mE q).1 hq)
    have c2 := mp_can B h Sh hc w hw p'.1 p'.2 q'.1 q'.2 h1' h2' ((mE p').1 hp') ((mE q').1 hq')
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;>
      have := can_uniq B h Sh hc _ _ c1 c2 rfl <;>
      simp only [Prod.mk.injEq, true_and, Prod.mk.eta] at this
    · exact Or.inl ⟨this.1.symm, this.2.symm⟩
    · exact Or.inr ⟨this.2.symm, this.1.symm⟩
    · exact Or.inr ⟨this.1.symm, this.2.symm⟩
    · exact Or.inl ⟨this.2.symm, this.1.symm⟩
  intro p hp q hq h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rcases mp_can B h Sh hc w hw p.1 p.2 q.1 q.2 h1 h2 ((mE p).1 hp) ((mE q).1 hq) with c | c
    · exact Or.inl ((mE _).2 (can_third B h Sh hc _ c))
    · exact Or.inr ((mE _).2 (can_third B h Sh hc _ c))
  · rintro ⟨a, b⟩
    rcases U p hp q hq h1 h2 _ a _ b h1 h2.symm with ⟨c, -⟩ | ⟨c, -⟩
    · exact h2 (congrArg Prod.snd c).symm
    · have c' := congrArg Prod.fst c
      exact h1 c'
  · intro q' hq' h3 h4
    rcases U p hp q hq h1 h2 p hp q' hq' h3 h4 with ⟨-, c⟩ | ⟨c, -⟩
    · exact c
    · exact absurd (congrArg Prod.fst c) h1

theorem An_step (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) (n : ℕ) (hn : 1 ≤ n) :
    (An B h (n+2)).card + (An B h n).card = 2 * (An B h (n+1)).card := by
  have mE : ∀ w p, p ∈ Ew B h w ↔ Lh B h (p.1 :: w ++ [p.2]) := by intro w p; simp [Ew]
  have c2 : (An B h (n+2)).card = ∑ w ∈ An B h n, (Ew B h w).card := by
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun s _ => s.2.1 :: s.1 ++ [s.2.2]) ?_ ?_ ?_
    · rintro ⟨w, p⟩ hs
      simp only [Finset.mem_sigma, mem_An, mE] at hs ⊢
      exact ⟨by simp [hs.1.1], hs.2⟩
    · rintro ⟨w, p, q⟩ _ ⟨w', p', q'⟩ _ e
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have := List.append_inj' e rfl
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl
    · intro u hu
      rw [mem_An] at hu
      match u, hu with
      | e :: u', hu =>
        have ne : u' ≠ [] := by rintro rfl; simp at hu
        have eq := List.dropLast_append_getLast ne
        refine ⟨⟨u'.dropLast, e, u'.getLast ne⟩, ?_, by simp only [List.cons_append, eq]⟩
        simp only [Finset.mem_sigma, mem_An, mE, List.cons_append, eq]
        refine ⟨⟨by have := hu.1; simp at this ⊢; omega, ?_⟩, hu.2⟩
        exact lh_sub B h hu.2 (x := [e]) (y := [u'.getLast ne]) (by simp [eq])
  have cs : (An B h (n+1)).card = ∑ w ∈ An B h n, ((Ew B h w).image Prod.snd).card := by
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun s _ => s.1 ++ [s.2]) ?_ ?_ ?_
    · rintro ⟨w, d⟩ hs
      simp only [Finset.mem_sigma, mem_An, Finset.mem_image, mE] at hs ⊢
      obtain ⟨⟨h1, h2⟩, p, h3, rfl⟩ := hs
      exact ⟨by simp [h1], lh_sub B h h3 (x := [p.1]) (y := []) (by simp)⟩
    · rintro ⟨w, d⟩ _ ⟨w', d'⟩ _ e
      have := List.append_inj' e rfl
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl
    · intro u hu
      rw [mem_An] at hu
      have ne : u ≠ [] := by rintro rfl; simp at hu
      have eq := List.dropLast_append_getLast ne
      refine ⟨⟨u.dropLast, u.getLast ne⟩, ?_, eq⟩
      simp only [Finset.mem_sigma, mem_An, Finset.mem_image, mE]
      refine ⟨⟨by simp; omega, lh_sub B h hu.2 (x := []) (y := [u.getLast ne]) (by simp [eq])⟩, ?_⟩
      obtain ⟨e, d, hh⟩ := lh_ext B h hc.1.1 hu.2
      exact ⟨(e, u.getLast ne), lh_sub B h hh (x := []) (y := [d]) (by simp [eq]), rfl⟩
  have cf : (An B h (n+1)).card = ∑ w ∈ An B h n, ((Ew B h w).image Prod.fst).card := by
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun s _ => s.2 :: s.1) ?_ ?_ ?_
    · rintro ⟨w, d⟩ hs
      simp only [Finset.mem_sigma, mem_An, Finset.mem_image, mE] at hs ⊢
      obtain ⟨⟨h1, h2⟩, p, h3, rfl⟩ := hs
      exact ⟨by simp [h1], lh_sub B h h3 (x := []) (y := [p.2]) (by simp)⟩
    · rintro ⟨w, d⟩ _ ⟨w', d'⟩ _ e
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
    · intro u hu
      rw [mem_An] at hu
      match u, hu with
      | e :: u', hu =>
        refine ⟨⟨u', e⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, mem_An, Finset.mem_image, mE]
        refine ⟨⟨by have := hu.1; simp at this; omega, lh_sub B h hu.2 (x := [e]) (y := []) (by simp)⟩, ?_⟩
        obtain ⟨e', d, hh⟩ := lh_ext B h hc.1.1 hu.2
        exact ⟨(e, d), lh_sub B h hh (x := [e']) (y := []) (by simp), rfl⟩
  have key : ∑ w ∈ An B h n, ((Ew B h w).card + 1) =
      ∑ w ∈ An B h n, (((Ew B h w).image Prod.fst).card + ((Ew B h w).image Prod.snd).card) := by
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [mem_An] at hw
    exact neutral B h Sh hc w (by rintro rfl; simp at hw; omega) hw.2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← c2, ← cs, ← cf, Finset.sum_const, smul_eq_mul, mul_one] at key
  omega

theorem contr (lam : ℝ) (h1 : 1 < lam) (h2 : lam < 2) (h3 : lam^3-2*lam^2+lam-1=0) : 1.75487 < lam ∧ lam < 1.75488 := by
  constructor
  · by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (lam-1)), mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1.le), sq_nonneg (lam-1)]
  · by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (lam-1)), mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1.le), sq_nonneg (lam-1)]

theorem mu_eq (lam : ℝ) (h1 : 1 < lam) (h3 : lam^3-2*lam^2+lam-1=0) : 2+1/(lam^2-1) = 1 + (3-lam+2*lam^2)/5 := by
  have : lam^2-1 ≠ 0 := by nlinarith
  field_simp
  linear_combination (-(2*lam+3)) * h3

theorem F_step (lam x y z : ℝ) (h3 : lam^3-2*lam^2+lam-1=0) (h1 : 1 < lam)
   (hI : x + (lam-1)*y + lam*(lam-1)*z = 0) :
   (x+z) + (lam-1)*x + lam*(lam-1)*(y+z) = 0 ∧
   (x+z)^2 - (2-lam)*(x+z)*x + (lam-1)^2*x^2 = (lam-1)^2 * (x^2 - (2-lam)*x*y + (lam-1)^2*y^2) := by
  have hz : x + z = (2-lam)*x - (lam-1)^2*y := by
    have : lam*(lam-1)^2 = 1 := by linear_combination h3
    have e : (lam-1) * (x + z - ((2-lam)*x - (lam-1)^2*y)) * lam = 0 := by
      linear_combination hI + (x + (lam-1)*y)*h3
    have hn : (lam-1) ≠ 0 := by linarith
    have hn' : lam ≠ 0 := by linarith
    have := (mul_eq_zero.1 e).resolve_right hn'
    have := (mul_eq_zero.1 this).resolve_left hn
    linarith
  constructor
  · linear_combination lam * hI - z * h3
  · rw [hz]; ring

def XX : ℕ → V3
  | 0 => (1,4,3)
  | 1 => (2,3,1)
  | 2 => (4,1,2)
  | _ => (3,2,4)

noncomputable def px (a : ℝ) (k : ℕ) : ℝ := (nv k).1 - a * (Qv k).1 + (XX (k%4)).1/5
noncomputable def py (a : ℝ) (k : ℕ) : ℝ := (nv k).2.1 - a * (Qv k).2.1 + (XX (k%4)).2.1/5
noncomputable def pz (a : ℝ) (k : ℕ) : ℝ := (nv k).2.2 - a * (Qv k).2.2 + (XX (k%4)).2.2/5

theorem p_step (a : ℝ) (k : ℕ) (hk : 1 ≤ k) : px a (k+2) = px a k + pz a k ∧ py a (k+2) = px a k ∧
    pz a (k+2) = py a k + pz a k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
  have e1 : nv (m+1+2) = ((Mv (nv (m+1))).1 + (cc ((m+1) % 4)).1, (Mv (nv (m+1))).2.1 + (cc ((m+1) % 4)).2.1, (Mv (nv (m+1))).2.2 + (cc ((m+1) % 4)).2.2) := rfl
  have e2 : Qv (m+1+2) = Mv (Qv (m+1)) := rfl
  have e3 : (m+1+2)%4 = ((m+1)%4+2)%4 := by omega
  unfold px py pz
  rw [e1, e2, e3]
  have hi : (m+1)%4 < 4 := Nat.mod_lt _ (by omega)
  generalize (m+1)%4 = i at *
  interval_cases i <;> simp only [Mv, cc, XX, Nat.reduceAdd, Nat.reduceMod] <;> push_cast <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem p_inv (lam : ℝ) (h1 : 1 < lam) (h2 : lam < 2) (h3 : lam^3-2*lam^2+lam-1=0) (i : ℕ) (hi : i = 1 ∨ i = 2) (j : ℕ) :
    px ((3-lam+2*lam^2)/5) (i+2*j) + (lam-1)*py ((3-lam+2*lam^2)/5) (i+2*j) + lam*(lam-1)*pz ((3-lam+2*lam^2)/5) (i+2*j) = 0 ∧
    px ((3-lam+2*lam^2)/5) (i+2*j)^2 - (2-lam)*px ((3-lam+2*lam^2)/5) (i+2*j)*py ((3-lam+2*lam^2)/5) (i+2*j)
      + (lam-1)^2*py ((3-lam+2*lam^2)/5) (i+2*j)^2 ≤ 1/4 * 0.57^j := by
  obtain ⟨b1, b2⟩ := contr lam h1 h2 h3
  have hs : (lam-1)^2 ≤ 0.57 := by nlinarith
  have hq : 0 ≤ (lam-1)^2 := sq_nonneg _
  induction j with
  | zero =>
    have q1 : 1.4808 < (3-lam+2*lam^2)/5 := by nlinarith
    have q2 : (3-lam+2*lam^2)/5 < 1.4809 := by nlinarith
    have cub : lam^3 = 2*lam^2-lam+1 := by linarith
    rcases hi with rfl | rfl
    · have x1 : px ((3-lam+2*lam^2)/5) (1+2*0) = 7/5 - (3-lam+2*lam^2)/5 := by simp [px, nv, Qv, XX]; ring
      have y1 : py ((3-lam+2*lam^2)/5) (1+2*0) = 3/5 := by simp [py, nv, Qv, XX]
      have z1 : pz ((3-lam+2*lam^2)/5) (1+2*0) = 6/5 - (3-lam+2*lam^2)/5 := by simp [pz, nv, Qv, XX]; ring
      rw [x1, y1, z1]
      constructor
      · linear_combination (-1/5 - 2/5*lam) * h3
      · generalize (3-lam+2*lam^2)/5 = a at *
        nlinarith
    · have x1 : px ((3-lam+2*lam^2)/5) (2+2*0) = 9/5 - (3-lam+2*lam^2)/5 := by simp [px, nv, Qv, XX, Mv, cc]; ring
      have y1 : py ((3-lam+2*lam^2)/5) (2+2*0) = 6/5 - (3-lam+2*lam^2)/5 := by simp [py, nv, Qv, XX, Mv, cc]; ring
      have z1 : pz ((3-lam+2*lam^2)/5) (2+2*0) = 7/5 - (3-lam+2*lam^2)/5 := by simp [pz, nv, Qv, XX, Mv, cc]; ring
      rw [x1, y1, z1]
      constructor
      · linear_combination (-3/5 - 2/5*lam) * h3
      · generalize (3-lam+2*lam^2)/5 = a at *
        nlinarith
  | succ j ih =>
    obtain ⟨s1, s2, s3⟩ := p_step ((3-lam+2*lam^2)/5) (i+2*j) (by omega)
    rw [show i + 2*(j+1) = i+2*j+2 by ring, s1, s2, s3]
    obtain ⟨f1, f2⟩ := F_step lam _ _ _ h3 h1 ih.1
    refine ⟨f1, ?_⟩
    rw [f2, pow_succ]
    have : (0:ℝ) ≤ 1/4 * 0.57^j := by positivity
    calc _ ≤ (lam-1)^2 * (1/4*0.57^j) := mul_le_mul_of_nonneg_left ih.2 hq
      _ ≤ 0.57 * (1/4*0.57^j) := mul_le_mul_of_nonneg_right hs this
      _ = _ := by ring

theorem An_one (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) : (An B h 1).card = 3 := by
  have : An B h 1 = (Finset.univ : Finset (Fin 3)).image (fun c => [c]) := by
    ext u
    rw [mem_An, Finset.mem_image]
    constructor
    · rintro ⟨h1, -⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp h1
      exact ⟨c, Finset.mem_univ _, rfl⟩
    · rintro ⟨c, -, rfl⟩
      obtain ⟨l, r, e⟩ := hc.2.2.2.2.2.1.2.2.2 c
      exact ⟨rfl, 9, l, r, e.symm⟩
  rw [this]; decide

theorem An_two (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) : (An B h 2).card = 5 := by
  have h5 := hc.2.2.2.2.2.1
  have : An B h 2 = (pairs2 B h).toFinset := by
    ext u
    rw [mem_An, List.mem_toFinset]
    constructor
    · rintro ⟨h1, j, l, r, e⟩
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h1
      obtain ⟨X, Y, eX, hX, hY⟩ := itg_ext B j 40
      have pY := hY.trans (len_am h hc.1.1 Y)
      have e2 : applyMorphism h (itg B (j+5*40)) = (applyMorphism h X ++ l) ++ a :: (b :: (r ++ applyMorphism h Y)) := by
        rw [eX, am_append, am_append, e]; simp
      obtain ⟨x, c, y, p, s, e3, e4, -, e6⟩ := locate _ _ _ _ _ e2
      have lc := (hc.1.1 c).2
      rw [e4] at lc
      have e7 := congrArg List.length e6
      simp only [List.length_append, List.length_cons] at lc e7
      cases y with
      | nil => simp [am_nil] at e7; omega
      | cons d y =>
        have m := ch_itg B _ x c d y e3
        have ld := (hc.1.1 d).1
        unfold pairs2
        rw [List.mem_dedup, List.mem_flatMap]
        refine ⟨(c,d), m, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨a :: s, by rw [List.mem_tails, e4]; exact List.suffix_append _ _, ?_⟩
        simp only [reduceCtorEq, if_false, List.mem_singleton]
        rw [am_cons] at e6
        cases s with
        | cons f s =>
          simp only [List.cons_append, List.cons.injEq] at e6
          simp [e6.1]
        | nil =>
          cases hd : h d with
          | nil => simp [hd] at ld
          | cons f t =>
            rw [hd] at e6
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at e6
            simp [e6.1]
    · intro hu
      have h2 := h5.2.2.1 u hu
      obtain ⟨l, r, e⟩ := h5.2.1 u hu h2
      exact ⟨h2, 9, l, r, e.symm⟩
  rw [this, List.toFinset_card_of_nodup (by unfold pairs2; exact List.nodup_dedup _)]
  exact h5.1

theorem cplx (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) (n : ℕ) :
    {u : Word | u.length = n ∧ IsFactor h (gB B) (sB B) u}.ncard = 2*n+1 := by
  have e : {u : Word | u.length = n ∧ IsFactor h (gB B) (sB B) u} = ↑(An B h n) := by
    ext u; rw [Finset.mem_coe, mem_An]; rfl
  rw [e, Set.ncard_coe_finset]
  have key : ∀ n, (An B h (n+1)).card = 2*(n+1)+1 ∧ (An B h (n+2)).card = 2*(n+2)+1 := by
    intro n
    induction n with
    | zero => exact ⟨An_one B h Sh hc, An_two B h Sh hc⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have := An_step B h Sh hc (n+1) (by omega)
      have h1 := ih.1
      have h2 := ih.2
      rw [show n + 1 + 2 = n + 3 by rfl, show n+1+1 = n+2 by rfl] at this
      change (An B h (n+3)).card = _
      omega
  cases n with
  | zero =>
    have : An B h 0 = {[]} := by
      ext u
      rw [mem_An, Finset.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun h => h.1, fun h' => ⟨h', 0, [], applyMorphism h (itg B 0), by simp [h']⟩⟩
    simp [this]
  | succ n => exact (key n).1

theorem al_low (lam : ℝ) (h1 : 1 < lam) (h2 : lam < 2) (h3 : lam^3-2*lam^2+lam-1=0) : 1.48086271 < (3-lam+2*lam^2)/5 := by
  have : 1.754877665 < lam := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (lam-1)), mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1.le), sq_nonneg (lam-1)]
  nlinarith

theorem tailb (lam : ℝ) (h1 : 1 < lam) (h2 : lam < 2) (h3 : lam^3-2*lam^2+lam-1=0) (k : ℕ) (hk : 40 ≤ k) :
    |px ((3-lam+2*lam^2)/5) k| ≤ 1/200 ∧ |py ((3-lam+2*lam^2)/5) k| ≤ 1/200 ∧ |pz ((3-lam+2*lam^2)/5) k| ≤ 1/200 := by
  obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, (i = 1 ∨ i = 2) ∧ 19 ≤ j ∧ k = i + 2*j := by
    rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
    · exact ⟨2, m-1, Or.inr rfl, by omega, by omega⟩
    · exact ⟨1, m, Or.inl rfl, by omega, by omega⟩
  obtain ⟨p1, p2⟩ := p_inv lam h1 h2 h3 i hi j
  obtain ⟨b1, b2⟩ := contr lam h1 h2 h3
  have hp : (0.57:ℝ)^j ≤ 0.57^19 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have hp' : (0.57:ℝ)^19 ≤ 0.00003 := by norm_num
  generalize px ((3-lam+2*lam^2)/5) (i+2*j) = x at *
  generalize py ((3-lam+2*lam^2)/5) (i+2*j) = y at *
  generalize pz ((3-lam+2*lam^2)/5) (i+2*j) = z at *
  have hF : x^2 - (2-lam)*x*y + (lam-1)^2*y^2 ≤ 0.0000075 := by linarith
  have c1 : 0.5698 ≤ (lam-1)^2 := by nlinarith
  have c2 : 0.5698 * y^2 ≤ (lam-1)^2*y^2 := mul_le_mul_of_nonneg_right c1 (sq_nonneg _)
  have c3 : (2-lam)^2 ≤ 0.0601 := by nlinarith
  have c4 : (2-lam)^2*y^2 ≤ 0.0601*y^2 := mul_le_mul_of_nonneg_right c3 (sq_nonneg _)
  have c5 : (2-lam)^2*x^2 ≤ 0.0601*x^2 := mul_le_mul_of_nonneg_right c3 (sq_nonneg _)
  have hy : y^2 ≤ 0.000016 := by nlinarith [sq_nonneg (x - (2-lam)*y/2)]
  have hx : x^2 ≤ 0.000009 := by nlinarith [sq_nonneg (0.5*(2-lam)*x - 0.5*y), sq_nonneg (y - (2-lam)*x)]
  have ay : |y| ≤ 0.004 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have ax : |x| ≤ 0.003 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_le] at ax ay ⊢
  have d1 : 1.32 ≤ lam*(lam-1) := by nlinarith
  have d2 : (lam-1)*y ≤ 0.0031 := by nlinarith
  have d3 : -0.0031 ≤ (lam-1)*y := by nlinarith
  constructor
  · by_contra hz; push Not at hz
    nlinarith
  · by_contra hz; push Not at hz
    nlinarith

theorem im_tail (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) (lam : ℝ) (h1 : 1 < lam) (h2 : lam < 2) (h3 : lam^3-2*lam^2+lam-1=0)
    (k : ℕ) (hk : 40 ≤ k) : ((im B h (W B k)).1.length : ℝ) < (3-lam+2*lam^2)/5 * dt h (Qv k) ∧
      (3-lam+2*lam^2)/5 * dt h (Qv k) - 55 ≤ ((im B h (W B k)).1.length : ℝ) := by
  obtain ⟨p1, p2, p3⟩ := tailb lam h1 h2 h3 k hk
  have hl := hc.1.1
  have h4 := hc.2.2.2.2.1 (k%8) (Nat.mod_lt _ (by omega))
  rw [show k % 8 % 4 = k % 4 by omega] at h4
  have h4' : 5 * kap B h (k%8) + 3 ≤ dt h (XX (k%4)) := h4
  have hX : (XX (k%4)).1 + (XX (k%4)).2.1 + (XX (k%4)).2.2 ≤ 9 := by
    have : k % 4 < 4 := Nat.mod_lt _ (by omega)
    generalize k % 4 = i at *
    interval_cases i <;> decide
  rw [im_len]
  unfold px at p1
  unfold py at p2
  unfold pz at p3
  generalize (3-lam+2*lam^2)/5 = a at *
  generalize XX (k%4) = X at *
  obtain ⟨x0, x1, x2⟩ := X
  unfold dt at h4' ⊢
  have l0 := hl 0
  have l1 := hl 1
  have l2 := hl 2
  generalize (h 0).length = L0 at *
  generalize (h 1).length = L1 at *
  generalize (h 2).length = L2 at *
  generalize kap B h (k%8) = K at *
  generalize nv k = n at *
  generalize Qv k = Q at *
  obtain ⟨n0, n1, n2⟩ := n
  obtain ⟨q0, q1, q2⟩ := Q
  simp only at *
  have m0 : L0 * x0 ≤ 30 * x0 := Nat.mul_le_mul_right _ l0.2
  have m1 : L1 * x1 ≤ 30 * x1 := Nat.mul_le_mul_right _ l1.2
  have m2 : L2 * x2 ≤ 30 * x2 := Nat.mul_le_mul_right _ l2.2
  have mm : L0 * x0 + L1 * x1 + L2 * x2 ≤ 270 := by omega
  have r0 : (0:ℝ) ≤ L0 ∧ (L0:ℝ) ≤ 30 := ⟨by positivity, by exact_mod_cast l0.2⟩
  have r1 : (0:ℝ) ≤ L1 ∧ (L1:ℝ) ≤ 30 := ⟨by positivity, by exact_mod_cast l1.2⟩
  have r2 : (0:ℝ) ≤ L2 ∧ (L2:ℝ) ≤ 30 := ⟨by positivity, by exact_mod_cast l2.2⟩
  have h4r : 5 * (K:ℝ) + 3 ≤ L0 * x0 + L1 * x1 + L2 * x2 := by exact_mod_cast h4'
  have mmr : (L0:ℝ) * x0 + L1 * x1 + L2 * x2 ≤ 270 := by exact_mod_cast mm
  have K0 : (0:ℝ) ≤ K := by positivity
  have key : ∀ L p : ℝ, 0 ≤ L ∧ L ≤ 30 → |p| ≤ 1/200 → L * p ≤ 3/20 ∧ -(3/20) ≤ L * p := by
    intro L p hL hp
    rw [abs_le] at hp
    constructor <;> nlinarith
  have k0 := key _ _ r0 p1
  have k1 := key _ _ r1 p2
  have k2 := key _ _ r2 p3
  push_cast
  constructor <;> linarith

theorem im_ub (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) (lam : ℝ) (h1 : 1 < lam) (h2 : lam < 2) (h3 : lam^3-2*lam^2+lam-1=0)
    (k : ℕ) (v : V3) (hv : v ∈ Lo k) : ((im B h (W B k)).1.length : ℝ) < (3-lam+2*lam^2)/5 * dt h v := by
  have al := al_low lam h1 h2 h3
  have fin : ∀ n d : ℕ, n * 10^8 < 148086271 * d → (n:ℝ) < (3-lam+2*lam^2)/5 * d := by
    intro n d e
    have e' : (n:ℝ) * 10^8 < 148086271 * d := by exact_mod_cast e
    have d0 : (0:ℝ) ≤ d := by positivity
    nlinarith
  by_cases hk : k < 40
  · rw [im_len]
    apply fin
    have h3' := hc.2.2.2.1
    by_cases h0 : k = 0
    · subst h0
      simp only [Lo, if_true, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact h3'.1 0 (by omega)
      · exact h3'.2
    · simp only [Lo, h0, if_false, List.mem_singleton] at hv
      subst hv
      exact h3'.1 k hk
  · have h0 : k ≠ 0 := by omega
    simp only [Lo, h0, if_false, List.mem_singleton] at hv
    subst hv
    exact (im_tail B h Sh hc lam h1 h2 h3 k (by omega)).1


def Pk (B : Bool) (s : St) (q : V3) : Prop := ∃ j x y x' y',
  itg B j = x ++ s.2.1.1 :: (s.1 ++ s.2.1.2 :: y) ∧ itg B j = x' ++ s.2.2.1 :: (s.1 ++ s.2.2.2 :: y') ∧
  cv (x ++ [s.2.1.1]) + q = cv (x' ++ [s.2.2.1])

theorem occ_step (B : Bool) (h : Morphism) (Sh : List St) (hc : Bch B h Sh) (s : St) (q : V3)
    (n1 : s.2.1.1 ≠ s.2.2.1) (n2 : s.2.1.2 ≠ s.2.2.2) (hp : Pk B s q) :
    ∃ j l r l' r' T x x', applyMorphism h (itg B j) = l ++ (im B h s).2.1.1 :: ((im B h s).1 ++ (im B h s).2.1.2 :: r) ∧
    applyMorphism h (itg B j) = l' ++ (im B h s).2.2.1 :: ((im B h s).1 ++ (im B h s).2.2.2 :: r') ∧
    applyMorphism h (x ++ [s.2.1.1]) = l ++ (im B h s).2.1.1 :: T ∧
    applyMorphism h (x' ++ [s.2.2.1]) = l' ++ (im B h s).2.2.1 :: T ∧
    cv (x ++ [s.2.1.1]) + q = cv (x' ++ [s.2.2.1]) := by
  obtain ⟨j, x, y, x', y', e1, e2, e3⟩ := hp
  obtain ⟨X, Y, eX, hX, hY⟩ := itg_ext B j 1
  have nX : ∀ v : Word, X ++ v ≠ [] := by
    intro v hv
    have := congrArg List.length hv
    simp at this; simp [this.1] at hX
  have nY : ∀ v : Word, v ++ Y ≠ [] := by
    intro v hv
    have := congrArg List.length hv
    simp at this; simp [this.2] at hY
  obtain ⟨l, r, f1, f2⟩ := fwd B h Sh hc s.1 s.2.2.1 s.2.1.1 s.2.2.2 s.2.1.2 n1.symm n2.symm (itg B (j+5*1)) (X ++ x) (y ++ Y)
    (ch_itg _ _) (by rw [eX, e1]; simp) (nX _) (nY _)
  obtain ⟨l', r', g1, g2⟩ := fwd B h Sh hc s.1 s.2.1.1 s.2.2.1 s.2.1.2 s.2.2.2 n1 n2 (itg B (j+5*1)) (X ++ x') (y' ++ Y)
    (ch_itg _ _) (by rw [eX, e2]; simp) (nX _) (nY _)
  rw [Rt_symm (!B) (rv h) s.2.1.1 s.2.2.1, Rt_symm B h s.2.1.2 s.2.2.2] at f1
  rw [Rt_symm (!B) (rv h) s.2.1.1 s.2.2.1] at f2
  exact ⟨j+5*1, l, r, l', r', _, X ++ x, X ++ x', f1, g1, f2, g2, by
    rw [List.append_assoc, List.append_assoc, cv_append X, cv_append X, ← e3, add_assoc]⟩

theorem Pk_all (B : Bool) : ∀ m, Pk B (W B (2*m+1)) (Qv (2*m+1))
  | 0 => by
    cases B
    · have : [1,2,0,2,0,1] <:+: itg false 9 := by decide +kernel
      obtain ⟨x, y, e⟩ := this
      refine ⟨9, x, 0::1::y, x++[1,2], y, ?_, ?_, ?_⟩
      · rw [← e]; simp [W]
      · rw [← e]; simp [W]
      · simp [W, Qv, cv]
    · have : [1,0,2,0,2,1] <:+: itg true 9 := by decide +kernel
      obtain ⟨x, y, e⟩ := this
      refine ⟨9, x, 2::1::y, x++[1,0], y, ?_, ?_, ?_⟩
      · rw [← e]; simp [W]
      · rw [← e]; simp [W]
      · simp [W, Qv, cv]
  | m+1 => by
    obtain ⟨j, l, r, l', r', T, x, x', f1, f2, f3, f4, f5⟩ := occ_step B (gB B) _ (bc0 B) _ _ (W_ne B (2*m+1)).1 (W_ne B (2*m+1)).2 (Pk_all B m)
    refine ⟨j+1, l, r, l', r', by rw [itg_succ]; exact f1, by rw [itg_succ]; exact f2, ?_⟩
    have g3 := congrArg cv f3
    have g4 := congrArg cv f4
    rw [cv_am, ← f5, Mv_add] at g4
    rw [cv_am] at g3
    have sp : ∀ (l T : Word) (e : Letter), l ++ e :: T = (l ++ [e]) ++ T := by intro l T e; simp
    rw [sp l T, cv_append _ T] at g3
    rw [g3, sp l' T, cv_append _ T] at g4
    have eq : Qv (2*(m+1)+1) = Mv (Qv (2*m+1)) := rfl
    rw [eq]
    change cv (l ++ [(im B (gB B) (W B (2*m+1))).2.1.1]) + _ = cv (l' ++ [(im B (gB B) (W B (2*m+1))).2.2.1])
    refine add_right_cancel (b := cv T) ?_
    rw [← g4]; abel

theorem at_pos {H l v r : Word} (e : H = l ++ v ++ r) (i : ℕ) (hi : i < v.length) : H[l.length+i]? = v[i]? := by
  rw [e, List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by simpa using hi)]
  congr 1; omega

theorem per_factor (H w l r l' r' : Word) (e1 e2 : Letter) (q : ℕ) (hq : 0 < q)
    (h1 : H = l ++ e1 :: (w ++ r)) (h2 : H = l' ++ e2 :: (w ++ r')) (hl : l'.length = l.length + q) :
    ∃ u a b, H = a ++ u ++ b ∧ HasPeriod u q ∧ u.length = q + w.length := by
  have hH : l.length + q + 1 + w.length ≤ H.length := by
    rw [h2]; simp; omega
  have lu : ((H.drop (l.length+1)).take (q+w.length)).length = q + w.length := by
    simp; omega
  refine ⟨(H.drop (l.length+1)).take (q+w.length), H.take (l.length+1), (H.drop (l.length+1)).drop (q+w.length), ?_, ⟨hq, by omega, ?_⟩, lu⟩
  · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · intro i hi
    rw [lu] at hi
    have p1 := at_pos (H := H) (l := l ++ [e1]) (v := w) (r := r) (by rw [h1]; simp) i (by omega)
    have p2 := at_pos (H := H) (l := l' ++ [e2]) (v := w) (r := r') (by rw [h2]; simp) i (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil] at p1 p2
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, List.getElem?_drop]
    rw [show l.length + 1 + (i+q) = l'.length + (0+1) + i by omega, p2, show l.length + 1 + i = l.length + (0+1) + i by omega, p1]

theorem expo_sup (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) (lam : ℝ)
    (hlam : 1<lam ∧ lam<2 ∧ lam^3-2*lam^2+lam-1=0) :
    ∀ w < 2+1/(lam^2-1), ∃ t ∈ Exponents h (gB B) (sB B), w < t := by
  obtain ⟨h1, h2, h3⟩ := hlam
  intro w hw
  rw [mu_eq lam h1 h3] at hw
  obtain ⟨n, hn⟩ := exists_nat_gt (100 / (1 + (3-lam+2*lam^2)/5 - w))
  have hd : 0 < 1 + (3-lam+2*lam^2)/5 - w := by linarith
  rw [div_lt_iff₀ hd] at hn
  obtain ⟨k, hk⟩ : ∃ k, k = 2*(n+20)+1 := ⟨_, rfl⟩
  have pk := Pk_all B (n+20)
  rw [← hk] at pk
  obtain ⟨j, l, r, l', r', T, x, x', f1, f2, f3, f4, f5⟩ := occ_step B h Sh hc.1 _ _ (W_ne B k).1 (W_ne B k).2 pk
  obtain ⟨t1, t2⟩ := im_tail B h Sh hc lam h1 h2 h3 k (by omega)
  have mono : k ≤ (im B h (W B k)).1.length := (im_mono B h hc.1.1 hc.2.2.1).le_apply (x := k)
  have b := contr lam h1 h2 h3
  have a2 : (3-lam+2*lam^2)/5 < 1.5 := by nlinarith [b.1, b.2]
  have g3 := congrArg List.length f3
  have g4 := congrArg List.length f4
  rw [len_dt, ← f5, dt_add] at g4
  rw [len_dt] at g3
  simp only [List.length_append, List.length_cons] at g3 g4
  have hl : l'.length = l.length + dt h (Qv k) := by omega
  have kr : (n:ℝ) * 1.5 < k := by rw [hk]; push_cast; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have mr : (k:ℝ) ≤ ((im B h (W B k)).1.length : ℝ) := by exact_mod_cast mono
  have d0 : (0:ℝ) ≤ dt h (Qv k) := by positivity
  have nq : (n:ℝ) < dt h (Qv k) := by
    by_contra hh; push Not at hh
    nlinarith
  have q0 : (0:ℝ) < dt h (Qv k) := lt_of_le_of_lt (Nat.cast_nonneg n) nq
  obtain ⟨u, a, b, eu, pu, lu⟩ := per_factor _ _ _ _ _ _ _ _ (dt h (Qv k)) (by exact_mod_cast q0) f1 f2 hl
  refine ⟨_, ⟨u, dt h (Qv k), ⟨j, a, b, eu⟩, pu, rfl⟩, ?_⟩
  rw [lu, lt_div_iff₀ q0]
  push_cast
  nlinarith [mul_lt_mul_of_pos_right nq hd]


theorem split_at (H : Word) (p m : ℕ) (hp : p + 1 + m < H.length) :
    H = H.take p ++ H[p]'(by omega) :: ((H.drop (p+1)).take m ++ H[p+1+m]'hp :: H.drop (p+1+m+1)) := by
  have e1 : H.drop p = H[p]'(by omega) :: H.drop (p+1) := List.drop_eq_getElem_cons (by omega)
  have e2 : H.drop (p+1+m) = H[p+1+m]'hp :: H.drop (p+1+m+1) := List.drop_eq_getElem_cons hp
  have e3 := List.take_append_drop m (H.drop (p+1))
  rw [List.drop_drop] at e3
  rw [← e2, e3, ← e1, List.take_append_drop]

theorem hull (H : Word) (q a n : ℕ) (hq : 0 < q) (hn : q < n)
    (hz : ∀ i, a ≤ i → i + q < a+n → H[i]? = H[i+q]?)
    (i1 : ℕ) (h1 : i1 < a) (h1' : H[i1]? ≠ H[i1+q]?) (i2 : ℕ) (h2a : a ≤ i2) (h2'' : i2+q < H.length) (h2' : H[i2]? ≠ H[i2+q]?) :
    ∃ w l1 r1 l2 r2 e1 d1 e2 d2, H = l1 ++ e1 :: (w ++ d1 :: r1) ∧ H = l2 ++ e2 :: (w ++ d2 :: r2) ∧ e1 ≠ e2 ∧ d1 ≠ d2 ∧
      l2.length = l1.length + q ∧ n ≤ w.length + q := by
  classical
  have ex : ∃ i, a ≤ i ∧ H[i]? ≠ H[i+q]? := ⟨i2, h2a, h2'⟩
  obtain ⟨r, hr1, hr2, hr3⟩ : ∃ r, (a ≤ r ∧ H[r]? ≠ H[r+q]?) ∧ r ≤ i2 ∧ ∀ i, a ≤ i → i < r → H[i]? = H[i+q]? := by
    refine ⟨Nat.find ex, Nat.find_spec ex, Nat.find_min' ex ⟨h2a, h2'⟩, ?_⟩
    intro i hi hi'
    have := Nat.find_min ex hi'
    by_contra hh
    exact this ⟨hi, hh⟩
  obtain ⟨l, hl1, hl2, hl3⟩ : ∃ l, l < a ∧ H[l]? ≠ H[l+q]? ∧ ∀ i, l < i → i < a → H[i]? = H[i+q]? := by
    refine ⟨Nat.findGreatest (fun i => H[i]? ≠ H[i+q]?) (a-1), ?_, ?_, ?_⟩
    · have := Nat.findGreatest_le (P := fun i => H[i]? ≠ H[i+q]?) (a-1); omega
    · exact Nat.findGreatest_spec (P := fun i => H[i]? ≠ H[i+q]?) (m := i1) (by omega) h1'
    · intro i hi hi'
      have := Nat.findGreatest_is_greatest hi (by omega)
      by_contra hh
      exact this hh
  have hrn : a + n ≤ r + q := by
    by_contra hh
    exact hr1.2 (hz r hr1.1 (by omega))
  obtain ⟨m, hm⟩ : ∃ m, r = l + 1 + m := ⟨r - (l+1), by omega⟩
  subst hm
  have s1 := split_at H l m (by omega)
  have s2 := split_at H (l+q) m (by omega)
  have ew : (H.drop (l+q+1)).take m = (H.drop (l+1)).take m := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < m
    · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_drop]
      have : H[l+1+i]? = H[l+1+i+q]? := by
        by_cases hia : l+1+i < a
        · exact hl3 _ (by omega) hia
        · exact hr3 _ (by omega) (by omega)
      rw [this]; congr 1; omega
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rw [ew] at s2
  refine ⟨_, _, _, _, _, _, _, _, _, s1, s2, ?_, ?_, ?_, ?_⟩
  · intro e
    apply hl2
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), e]
  · intro e
    apply hr1.2
    have : l + 1 + m + q = l + q + 1 + m := by omega
    rw [this, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), e]
  · simp; omega
  · simp; omega

theorem nonper (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) (q : ℕ) (hq : 0 < q) :
    ∃ v, Lh B h v ∧ v.length = q + 1 ∧ v[0]? ≠ v[q]? := by
  by_contra hh
  push Not at hh
  have cA : ∀ n, (An B h n).card = 2*n+1 := by
    intro n
    have e : {u : Word | u.length = n ∧ IsFactor h (gB B) (sB B) u} = ↑(An B h n) := by
      ext u; rw [Finset.mem_coe, mem_An]; rfl
    rw [← cplx B h Sh hc n, e, Set.ncard_coe_finset]
  have : (An B h (q+1)).card ≤ (An B h q).card := by
    refine Finset.card_le_card_of_injOn List.tail ?_ ?_
    · intro u hu
      rw [Finset.mem_coe, mem_An] at hu ⊢
      cases u with
      | nil => simp at hu
      | cons c u => exact ⟨by simpa using hu.1, lh_sub B h hu.2 (x := [c]) (y := []) (by simp)⟩
    · intro u hu v hv e
      rw [Finset.mem_coe, mem_An] at hu hv
      have pu := hh u hu.2 hu.1
      have pv := hh v hv.2 hv.1
      obtain ⟨q', rfl⟩ : ∃ q', q = q'+1 := ⟨q-1, by omega⟩
      cases u with
      | nil => simp at hu
      | cons c u =>
      cases v with
      | nil => simp at hv
      | cons d v =>
        simp only [List.tail_cons] at e
        subst e
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at pu pv
        rw [← pu] at pv
        simp only [Option.some.injEq] at pv
        rw [pv]
  rw [cA, cA] at this
  omega

theorem len_am_ub (h : Morphism) (hl : lcheck h) (w : Word) : (applyMorphism h w).length ≤ 30 * w.length := by
  induction w with
  | nil => simp [am_nil]
  | cons c w ih => rw [am_cons]; have := (hl c).2; simp only [List.length_append, List.length_cons]; omega

theorem sh_case (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) (u : St) (hu : u ∈ Sh) (j q : ℕ) (hq : 0 < q)
    (l1 r1 l2 r2 : Word) (hne : u.1 ≠ []) (h1 : applyMorphism h (itg B j) = l1 ++ (u.1 ++ r1))
    (h2 : applyMorphism h (itg B j) = l2 ++ (u.1 ++ r2)) (hl : l2.length = l1.length + q) :
    u.1.length * 10^8 < 148086271 * q := by
  by_contra hh
  push Not at hh
  have dc := hc.2.2.2.2.2.2
  have lu := dc.2 u hu
  have q31 : q < 31 := by omega
  obtain ⟨X, Y, eX, hX, hY⟩ := itg_ext B j 200
  have pY := hY.trans (len_am h hc.1.1 Y)
  generalize hw : u.1 = w at *
  have e1 : applyMorphism h (itg B (j+5*200)) = (applyMorphism h X ++ l1) ++ (w ++ (r1 ++ applyMorphism h Y)) := by
    rw [eX, am_append, am_append, h1]; simp
  have e2 : applyMorphism h (itg B (j+5*200)) = (applyMorphism h X ++ l2) ++ (w ++ (r2 ++ applyMorphism h Y)) := by
    rw [eX, am_append, am_append, h2]; simp
  have hR : 200 ≤ (r1 ++ applyMorphism h Y).length := by rw [List.length_append]; omega
  generalize r1 ++ applyMorphism h Y = R at *
  generalize r2 ++ applyMorphism h Y = R2 at *
  have hL : (applyMorphism h X ++ l2).length = (applyMorphism h X ++ l1).length + q := by simp; omega
  generalize applyMorphism h X ++ l1 = L at *
  generalize applyMorphism h X ++ l2 = L2 at *
  have key : (w ++ R).drop q = w ++ R2 := by
    have := congrArg (List.drop (L.length + q)) (e1.symm.trans e2)
    rw [← List.drop_drop, List.drop_left, ← hL, List.drop_left] at this
    exact this
  obtain ⟨c0, w', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨x, c, y, p, s, g1, g2, g3, g4⟩ := locate h _ L (w' ++ R) c0 (by rw [e1]; rfl)
  have lc := (hc.1.1 c).2
  have ly := len_am_ub h hc.1.1 y
  have g5 := congrArg List.length g4
  rw [g2] at lc
  simp only [List.length_append, List.length_cons] at lc g5
  rcases y with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, y'⟩⟩⟩⟩
  · simp only [am_nil, List.length_nil] at g5; omega
  · simp at ly; omega
  · simp at ly; omega
  · simp at ly; omega
  have ch := ch_itg B (j+5*200)
  have m1 := ch x c c1 _ g1
  have m2 := ch (x ++ [c]) c1 c2 (c3 :: c4 :: y') (by rw [g1]; simp)
  have m3 := ch (x ++ [c, c1]) c2 c3 (c4 :: y') (by rw [g1]; simp)
  have m4 := ch (x ++ [c, c1, c2]) c3 c4 y' (by rw [g1]; simp)
  have d := dc.1 _ m1 _ m2 rfl _ m3 rfl _ m4 rfl (c0 :: s) (by rw [List.mem_tails]; exact ⟨p, g2.symm⟩) (by simp) u hu
  rw [hw] at d
  simp only at d
  have eT : (c0 :: w') ++ R = ((c0 :: s) ++ (h c1 ++ (h c2 ++ (h c3 ++ h c4)))) ++ applyMorphism h y' := by
    rw [List.cons_append, g4]; simp [am_cons]
  generalize (c0 :: s) ++ (h c1 ++ (h c2 ++ (h c3 ++ h c4))) = T at *
  have p1 : c0 :: w' <+: T := List.prefix_of_prefix_length_le (List.prefix_append _ R) (by rw [eT]; exact List.prefix_append _ _) d.1
  obtain ⟨d1, d2⟩ := d.2 p1 q q31 hq hh
  apply d2
  rw [eT, List.drop_append_of_le_length (by omega)] at key
  exact List.prefix_of_prefix_length_le (List.prefix_append _ R2) (by rw [← key]; exact List.prefix_append _ _) (by rw [List.length_drop]; omega)

theorem expo_lt (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) (lam : ℝ)
    (hlam : 1<lam ∧ lam<2 ∧ lam^3-2*lam^2+lam-1=0) :
    ∀ t ∈ Exponents h (gB B) (sB B), t < 2+1/(lam^2-1) := by
  obtain ⟨h1, h2, h3⟩ := hlam
  rw [mu_eq lam h1 h3]
  have al := al_low lam h1 h2 h3
  rintro t ⟨z, q, hz, ⟨hq, hq', hper⟩, rfl⟩
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  rw [div_lt_iff₀ q0]
  by_cases hzq : z.length ≤ q
  · have : (z.length : ℝ) ≤ q := by exact_mod_cast hzq
    nlinarith
  push Not at hzq
  suffices hs : ∃ m : ℕ, z.length ≤ m + q ∧ (m:ℝ) < (3-lam+2*lam^2)/5 * q by
    obtain ⟨m, m1, m2⟩ := hs
    have : (z.length : ℝ) ≤ m + q := by exact_mod_cast m1
    nlinarith
  obtain ⟨v, hv, lv, nv⟩ := nonper B h Sh hc q hq
  obtain ⟨j, l, r, l', r', e1, e2⟩ := lh_common B h z v hz hv
  obtain ⟨x, y, z', u, e3⟩ := itg_three B j
  have e4 : applyMorphism h (itg B (j+5)) = applyMorphism h x ++ applyMorphism h (itg B j) ++ applyMorphism h y ++
      applyMorphism h (itg B j) ++ applyMorphism h z' ++ applyMorphism h (itg B j) ++ applyMorphism h u := by
    rw [e3]; simp only [am_append]
  generalize hH : applyMorphism h (itg B (j+5)) = H at *
  generalize applyMorphism h (itg B j) = G at *
  generalize applyMorphism h x = A at *
  generalize applyMorphism h y = C at *
  generalize applyMorphism h z' = D at *
  generalize applyMorphism h u = E at *
  have gl := congrArg List.length e1
  have gl' := congrArg List.length e2
  have glH := congrArg List.length e4
  simp only [List.length_append] at gl gl' glH
  have P1 : H = (A ++ l') ++ v ++ (r' ++ C ++ G ++ D ++ G ++ E) := by
    rw [e4]; nth_rewrite 1 [e2]; simp only [List.append_assoc]
  have P2 : H = (A ++ G ++ C ++ l) ++ z ++ (r ++ D ++ G ++ E) := by
    rw [e4]; nth_rewrite 2 [e1]; simp only [List.append_assoc]
  have P3 : H = (A ++ G ++ C ++ G ++ D ++ l') ++ v ++ (r' ++ E) := by
    rw [e4]; nth_rewrite 3 [e2]; simp only [List.append_assoc]
  have hz' : ∀ i, (A ++ G ++ C ++ l).length ≤ i → i + q < (A ++ G ++ C ++ l).length + z.length → H[i]? = H[i+q]? := by
    intro i hi hi'
    obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_assoc, at_pos P2 _ (by omega), at_pos P2 _ (by omega)]
    have := hper i' (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), this]
  have m1 : H[(A ++ l').length]? ≠ H[(A ++ l').length + q]? := by
    have a0 := at_pos P1 0 (by omega)
    rw [at_pos P1 q (by omega)]
    rw [add_zero] at a0
    rw [a0]; exact nv
  have m2 : H[(A ++ G ++ C ++ G ++ D ++ l').length]? ≠ H[(A ++ G ++ C ++ G ++ D ++ l').length + q]? := by
    have a0 := at_pos P3 0 (by omega)
    rw [at_pos P3 q (by omega)]
    rw [add_zero] at a0
    rw [a0]; exact nv
  obtain ⟨w, l1, r1, l2, r2, e1', d1, e2', d2, k1, k2, k3, k4, k5, k6⟩ := hull H q _ z.length hq hzq hz' _
    (by simp only [List.length_append]; omega) m1 _ (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega) m2
  have hne : w ≠ [] := by rintro rfl; simp at k6; omega
  refine ⟨w.length, k6, ?_⟩
  rw [← hH] at k1 k2
  have shc : ∀ s ∈ Sh, w = s.1 → (w.length : ℝ) < (3-lam+2*lam^2)/5 * q := by
    rintro s hs rfl
    have := sh_case B h Sh hc s hs (j+5) q hq (l1 ++ [e1']) (d1 :: r1) (l2 ++ [e2']) (d2 :: r2) hne
      (by rw [k1]; simp) (by rw [k2]; simp) (by simp; omega)
    have e' : (s.1.length:ℝ) * 10^8 < 148086271 * q := by exact_mod_cast this
    nlinarith
  rcases mp_h B h Sh hc.1 (j+5) w l1 r1 l2 r2 e1' d1 e2' d2 k1 k2 k3 k4 hne with (hs | hs) | ⟨k, hk, hk'⟩
  · exact shc _ hs rfl
  · exact shc _ hs rfl
  · obtain ⟨v', hv', hd⟩ := hk' (by omega)
    have hw : w = (im B h (W B k)).1 := by rcases hk with hk | hk <;> rw [← hk]
    have ub := im_ub B h Sh hc lam h1 h2 h3 k v' hv'
    rw [← hw] at ub
    have : (dt h v' : ℝ) ≤ q := by exact_mod_cast (by omega : dt h v' ≤ q)
    nlinarith


theorem main (B : Bool) (h : Morphism) (Sh : List St) (hc : Hch B h Sh) (lam : ℝ)
    (hlam : 1<lam ∧ lam<2 ∧ lam^3-2*lam^2+lam-1=0) :
    HasProperties h (gB B) (sB B) (2+1/(lam^2-1)) := by
  refine ⟨cplx B h Sh hc, ?_, expo_lt B h Sh hc lam hlam⟩
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ (fun t ht => (expo_lt B h Sh hc lam hlam t ht).le)
    (expo_sup B h Sh hc lam hlam)
  obtain ⟨t, ht, -⟩ := expo_sup B h Sh hc lam hlam _ (sub_one_lt _)
  exact ⟨t, ht⟩

theorem hc0 : Hch false ![[2,1,0],[2,0],[2,1]] [([2],(0,0),(1,1)), ([0,2],(1,0),(2,1)), ([2,1],(0,2),(1,0)), ([0,2,1],(2,0),(1,2))] := by
  decide +kernel

theorem hc1 : Hch false ![[0,2],[0,2,1],[0,2,1,2,1]] [([2],(0,0),(1,1)), ([0,2],(1,0),(2,1)), ([2,1],(0,2),(1,0)), ([0,2,1],(2,0),(1,2)), ([2,1,0,2],(0,1),(1,0))] := by
  decide +kernel

theorem hc2 : Hch false ![[2],[0],[1]] [] := by
  decide +kernel

theorem hc3 : Hch false ![[1,0,2],[2],[1]] [([1],(2,1),(1,0)), ([2],(0,2),(2,1)), ([2,1],(2,0),(0,1))] := by
  decide +kernel

theorem hc4 : Hch false ![[1,2,1,0,2,0,2],[1,2,1,0,2],[1,2,1,0,2,0,2,1,0,2]] [([2],(0,0),(1,1)), ([0,2],(1,0),(2,1)), ([2,1],(0,2),(1,0)), ([0,2,1],(2,0),(1,2)), ([2,1,0,2],(1,0),(0,1)), ([0,2,1,2,1,0,2],(2,1),(1,0)), ([0,2,1,2,1,0,2,0,2,1],(1,2),(2,0)), ([2,1,0,2,1,2,1,0,2,0,2,1],(1,0),(0,2))] := by
  decide +kernel

theorem hc5 : Hch false ![[1,2,1,0,2,0,2,1,0,2],[1,2,1,0,2,0,2],[1,2,1,0,2,0,2,1,0,2,0,2]] [([2],(0,0),(1,1)), ([0,2],(1,0),(2,1)), ([2,1],(0,2),(1,0)), ([0,2,1],(2,0),(1,2)), ([2,1,0,2],(0,1),(1,0)), ([2,1,0,2,0,2,1],(1,0),(0,2)), ([0,2,1,2,1,0,2,0,2,1],(1,2),(2,0)), ([0,2,1,2,1,0,2,0,2,1,0,2],(2,1),(1,0)), ([2,1,0,2,0,2,1,2,1,0,2,0,2,1,0,2],(1,0),(0,1))] := by
  decide +kernel

theorem hc6 : Hch false ![[0,2,1,2,0,1,2,1,2],[0,2,1,2,0,1,2],[0,2,1,2,0,1,2,1,2,0,1,2]] [([2],(1,0),(0,1)), ([1,2],(0,1),(2,0)), ([1,2,0],(2,1),(0,2)), ([2,1,2,0],(1,2),(0,1)), ([2,1,2,0,1,2],(0,1),(1,0)), ([1,2,0,2,1,2,0,1,2],(2,0),(0,1)), ([1,2,0,2,1,2,0,1,2,1,2,0],(0,2),(2,1)), ([2,1,2,0,1,2,0,2,1,2,0,1,2,1,2,0],(0,1),(1,2))] := by
  decide +kernel

theorem hc7 : Hch false ![[2,1,0,2,1,1,0,2,2,1,1,0,2,1,1,0,2],[2,1,0,2,1,1,0,2,2,1,1,0,2],[2,1,0,2,1,1,0,2,2,1,1,0,2,1,1,0,2,2,1,1,0,2]] [([1],(2,1),(1,0)), ([2],(0,2),(2,1)), ([2,1],(2,0),(0,1)), ([1,0,2],(1,2),(2,1)), ([2,1,1,0,2],(2,1),(0,2)), ([2,1,1,0,2,2,1],(0,1),(2,0)), ([1,0,2,1,1,0,2,2,1],(1,0),(2,1)), ([1,0,2,1,1,0,2,2,1,1,0,2],(2,1),(1,2)), ([2,1,1,0,2,2,1,0,2,1,1,0,2,2,1,1,0,2],(0,2),(2,1)), ([2,1,1,0,2,2,1,0,2,1,1,0,2,2,1,1,0,2,1,1,0,2,2,1],(2,0),(0,1)), ([1,0,2,1,1,0,2,2,1,1,0,2,2,1,0,2,1,1,0,2,2,1,1,0,2,1,1,0,2,2,1],(2,1),(1,0))] := by
  decide +kernel

theorem hc8 : Hch true ![[2],[0],[1]] [] := by
  decide +kernel

theorem hc9 : Hch true ![[0],[2],[2,1]] [([2],(0,1),(1,0))] := by
  decide +kernel

theorem hc10 : Hch true ![[1],[0],[2]] [] := by
  decide +kernel

theorem hc11 : Hch true ![[1,2],[0,1,2],[0,1,0,1,2]] [([1],(0,0),(2,2)), ([0,1],(2,0),(1,2)), ([1,2],(0,1),(2,0)), ([0,1,2],(1,0),(2,1)), ([1,2,0,1],(2,0),(0,2))] := by
  decide +kernel

theorem hc12 : Hch true ![[2,0,1],[2,1],[0,1]] [([1],(0,0),(2,2)), ([0,1],(2,0),(1,2)), ([1,2],(0,1),(2,0)), ([0,1,2],(1,0),(2,1))] := by
  decide +kernel

theorem hc13 : Hch true ![[1,0,2],[1],[2]] [([1],(2,1),(1,0)), ([2],(0,2),(2,1)), ([2,1],(2,0),(0,1))] := by
  decide +kernel

theorem hc14 : Hch true ![[1,0,2,1,2],[0,2,1,2],[0,2,1,0,2,1,2]] [([2],(1,0),(0,1)), ([2,1],(0,2),(1,0)), ([0,2,1],(2,0),(1,2)), ([0,2,1,2],(1,0),(2,1)), ([2,1,0,2,1,2],(0,1),(1,0)), ([2,1,0,2,1,2,0,2,1],(1,0),(0,2))] := by
  decide +kernel

theorem hc15 : Hch true ![[2,1,2,0,2,1,0],[2,0,2,1,0],[2,0,2,1,2,0,2,1,0]] [([2],(0,1),(1,0)), ([0,2],(1,0),(2,1)), ([0,2,1],(2,0),(1,2)), ([2,0,2,1],(0,2),(1,0)), ([2,0,2,1,0,2],(1,0),(0,1)), ([0,2,1,2,0,2,1,0,2],(2,1),(1,0)), ([0,2,1,2,0,2,1,0,2,0,2,1],(1,2),(2,0))] := by
  decide +kernel

theorem hc16 : Hch true ![[1,2,1,2,0,1,2,1,0],[1,2,0,1,2,1,0],[1,2,0,1,2,1,2,0,1,2,1,0]] [([1],(2,0),(0,2)), ([1,2],(0,1),(2,0)), ([0,1,2],(1,0),(2,1)), ([0,1,2,1],(2,0),(1,2)), ([1,2,0,1,2,1],(0,2),(2,0)), ([1,2,0,1,2,1,0,1,2],(2,0),(0,1)), ([0,1,2,1,2,0,1,2,1,0,1,2],(2,1),(1,0)), ([0,1,2,1,2,0,1,2,1,0,1,2,0,1,2,1],(1,2),(2,0))] := by
  decide +kernel

theorem hc17 : Hch true ![[1,2,0,1,2,1,2,0,1,0],[1,2,1,2,0,1,0],[1,2,1,2,0,1,2,1,2,0,1,0]] [([1],(0,0),(2,2)), ([0,1],(2,0),(1,2)), ([1,2],(0,1),(2,0)), ([0,1,2],(1,0),(2,1)), ([1,2,0,1],(2,0),(0,2)), ([0,1,2,1,2,0,1],(1,2),(2,0)), ([0,1,2,1,2,0,1,0,1,2],(2,1),(1,0)), ([1,2,0,1,2,1,2,0,1,0,1,2],(2,0),(0,1)), ([1,2,0,1,2,1,2,0,1,0,1,2,1,2,0,1],(0,2),(2,0))] := by
  decide +kernel

theorem hc18 : Hch true ![[1,2,1,2,0,1,0],[1,2,0,1,0],[1,2,0,1,2,1,2,0,1,0]] [([1],(0,0),(2,2)), ([0,1],(2,0),(1,2)), ([1,2],(0,1),(2,0)), ([0,1,2],(1,0),(2,1)), ([1,2,0,1],(0,2),(2,0)), ([1,2,0,1,0,1,2],(2,0),(0,1)), ([0,1,2,1,2,0,1,0,1,2],(2,1),(1,0)), ([0,1,2,1,2,0,1,0,1,2,0,1],(1,2),(2,0))] := by
  decide +kernel

theorem hc19 : Hch true ![[2,2,1,1,0,2,2,1,0],[2,1,1,0,2,2,1,0],[2,1,1,0,2,2,1,1,0,2,2,1,0]] [([1],(2,1),(1,0)), ([2],(0,2),(2,1)), ([2,1],(2,0),(0,1)), ([1,0,2],(2,1),(1,2)), ([1,0,2,2,1],(1,0),(2,1)), ([2,1,1,0,2,2,1],(0,1),(2,0)), ([2,1,1,0,2,2,1,0,2],(2,1),(0,2)), ([1,0,2,2,1,1,0,2,2,1,0,2],(1,2),(2,1)), ([1,0,2,2,1,1,0,2,2,1,0,2,1,1,0,2,2,1],(2,1),(1,0))] := by
  decide +kernel

end Prove2MeCurrieMorphicWords.Proof_all_source_images

open Prove2MeCurrieMorphicWords.Proof_all_source_images

theorem Prove2MeCurrieMorphicWords.all_source_images (lam : ℝ) (_hlam : 1<lam ∧ lam<2 ∧ lam^3-2*lam^2+lam-1=0) :
    (∀ h ∈ forwardImages, HasProperties h gamma 0 (2+1/(lam^2-1))) ∧
    (∀ h ∈ reverseImages, HasProperties h gammaReverse 2 (2+1/(lam^2-1))) := by
  constructor
  · intro h hh
    simp only [forwardImages, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact main false _ _ hc0 lam _hlam
    · exact main false _ _ hc1 lam _hlam
    · exact main false _ _ hc2 lam _hlam
    · exact main false _ _ hc3 lam _hlam
    · exact main false _ _ hc4 lam _hlam
    · exact main false _ _ hc5 lam _hlam
    · exact main false _ _ hc6 lam _hlam
    · exact main false _ _ hc7 lam _hlam
  · intro h hh
    simp only [reverseImages, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact main true _ _ hc8 lam _hlam
    · exact main true _ _ hc9 lam _hlam
    · exact main true _ _ hc10 lam _hlam
    · exact main true _ _ hc11 lam _hlam
    · exact main true _ _ hc12 lam _hlam
    · exact main true _ _ hc13 lam _hlam
    · exact main true _ _ hc14 lam _hlam
    · exact main true _ _ hc15 lam _hlam
    · exact main true _ _ hc16 lam _hlam
    · exact main true _ _ hc17 lam _hlam
    · exact main true _ _ hc18 lam _hlam
    · exact main true _ _ hc19 lam _hlam
