-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeLambieHansonUhrikStrongGuessing.Proof_stationary_fibers.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeLambieHansonUhrikStrongGuessing

open Prove2MeLambieHansonUhrikStrongGuessing

open scoped BigOperators

namespace Prove2MeLambieHansonUhrikStrongGuessing.Proof_stationary_fibers

theorem hBdd {ι : Type*} [Countable ι] (f : ι → O) : ∃ b : O, ∀ i, f i < b := by
  have hs : ∀ i, Order.succ (f i).1 < Ordinal.omega 1 := fun i =>
    (Cardinal.isSuccLimit_omega 1).succ_lt (f i).2
  refine ⟨⟨⨆ i, Order.succ (f i).1, Ordinal.iSup_lt_omega_one hs⟩, fun i => ?_⟩
  show (f i).1 < _
  exact lt_of_lt_of_le (Order.lt_succ _) (Ordinal.le_iSup (fun i => Order.succ (f i).1) i)

theorem hCount (a : O) : Countable {b : O // b < a} := by
  have h1 : a.1.card < Cardinal.aleph 1 := by
    rw [← Cardinal.lt_ord, Cardinal.ord_aleph]; exact a.2
  have h2 : Countable (Set.Iio a.1) := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal]
    have : a.1.card ≤ Cardinal.aleph0 := by
      rw [← Cardinal.aleph_zero, ← Order.lt_succ_iff, ← Cardinal.aleph_succ]
      simpa using h1
    exact Cardinal.lift_le_aleph0.2 this
  exact Function.Injective.countable (f := fun b : {b : O // b < a} => (⟨b.1.1, b.2⟩ : Set.Iio a.1))
    (fun x y h => by
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun z : Set.Iio a.1 => z.1) h)

theorem hCard : Cardinal.mk (List O) ≤ Cardinal.aleph 1 := by
  have h1 : Cardinal.mk O = Cardinal.aleph 1 := by
    have := Cardinal.mk_Iio_ordinal (Ordinal.omega.{0} 1)
    have h2 : (Ordinal.omega.{0} 1).card = Cardinal.aleph 1 := by
      rw [← Cardinal.ord_aleph, Cardinal.card_ord]
    rw [h2, Cardinal.lift_aleph] at this
    exact this.trans (by simp)
  refine (Cardinal.mk_list_le_max O).trans ?_
  rw [h1]
  exact max_le (Cardinal.aleph0_le_aleph 1) le_rfl

def CP (h : O → O) : Set O := {a | Limit a ∧ ∀ c, c < a → h c < a}

theorem hSup (x : ℕ → O) (hx : ∀ n, x n < x (n+1)) :
    ∃ a, (∀ n, x n < a) ∧ ∀ b, b < a → ∃ n, b < x n := by
  obtain ⟨b, hb⟩ := hBdd x
  have hne : {b : O | ∀ n, x n < b}.Nonempty := ⟨b, hb⟩
  refine ⟨WellFounded.min (wellFounded_lt (α := O)) _ hne, WellFounded.min_mem (wellFounded_lt (α := O)) _ hne, ?_⟩
  intro c hc
  by_contra hcon
  push Not at hcon
  exact WellFounded.not_lt_min (wellFounded_lt (α := O)) {b : O | ∀ n, x n < b} (x := c)
    (fun n => lt_of_lt_of_le (hx n) (hcon (n+1))) hc

theorem hCP (h : O → O) : Club (CP h) := by
  constructor
  · intro a
    have step : ∀ x : O, ∃ y : O, x < y ∧ ∀ c, c < x → h c < y := by
      intro x
      haveI := hCount x
      obtain ⟨b, hb⟩ := hBdd (fun i : Option {b : O // b < x} => i.elim x (fun c => h c.1))
      exact ⟨b, hb none, fun c hc => hb (some ⟨c, hc⟩)⟩
    choose g hg1 hg2 using step
    let x : ℕ → O := fun n => Nat.rec a (fun _ y => g y) n
    have hx : ∀ n, x n < x (n+1) := fun n => hg1 _
    obtain ⟨s, hs1, hs2⟩ := hSup x hx
    refine ⟨s, ⟨⟨⟨a, hs1 0⟩, fun b hb => ?_⟩, fun c hc => ?_⟩, hs1 0⟩
    · obtain ⟨n, hn⟩ := hs2 b hb
      exact ⟨x n, hn, hs1 n⟩
    · obtain ⟨n, hn⟩ := hs2 c hc
      exact (hg2 (x n) c hn).trans (hs1 (n+1))
  · intro a ha hc
    refine ⟨ha, fun c hca => ?_⟩
    obtain ⟨d, hd, hcd, hda⟩ := hc c hca
    exact (hd.2 c hcd).trans hda

theorem hDiag (E : O → Set O) (hE : ∀ c, Club (E c)) :
    ∃ h : O → O, ∀ a ∈ CP h, ∀ c, c < a → a ∈ E c := by
  have h1 : ∀ c x, ∃ y ∈ E c, x < y := fun c => (hE c).1
  choose n hn1 hn2 using h1
  have h2 : ∀ x : O, ∃ y : O, ∀ c, c ≤ x → n c x < y := by
    intro x
    haveI := hCount x
    obtain ⟨b, hb⟩ := hBdd (fun i : Option {b : O // b < x} => i.elim (n x x) (fun c => n c.1 x))
    refine ⟨b, fun c hc => ?_⟩
    rcases hc.eq_or_lt with rfl | hc
    · exact hb none
    · exact hb (some ⟨c, hc⟩)
  choose h hh using h2
  refine ⟨h, fun a ha c hc => (hE c).2 a ha.1 fun b hb => ?_⟩
  have hm : max b c < a := max_lt hb hc
  exact ⟨n c (max b c), hn1 _ _, (le_max_left b c).trans_lt (hn2 _ _),
    (hh _ c (le_max_right b c)).trans (ha.2 _ hm)⟩

theorem hFodor (S : Set O) (hS : Stationary S) (g : O → O)
    (hg : ∀ a ∈ S, Limit a → g a < a) : ∃ c, Stationary {a | a ∈ S ∧ Limit a ∧ g a = c} := by
  by_contra hcon
  push Not at hcon
  unfold Stationary at hcon
  push Not at hcon
  choose E hE1 hE2 using hcon
  obtain ⟨h, hh⟩ := hDiag E hE1
  obtain ⟨a, haS, haC⟩ := hS _ (hCP h)
  have h1 := hh a haC (g a) (hg a haS haC.1)
  have h2 : a ∈ {b | b ∈ S ∧ Limit b ∧ g b = g a} ∩ E (g a) := ⟨⟨haS, haC.1, rfl⟩, h1⟩
  rw [hE2] at h2
  exact h2

theorem hMono {S T : Set O} (hS : Stationary S) (h : S ⊆ T) : Stationary T := by
  intro E hE
  obtain ⟨a, h1, h2⟩ := hS E hE
  exact ⟨a, h h1, h2⟩

theorem hNat (n : ℕ) : (n : Ordinal.{0}) < Ordinal.omega 1 :=
  (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one

theorem hNatLt (a : O) (ha : Limit a) (n : ℕ) : (⟨n, hNat n⟩ : O) < a := by
  induction n with
  | zero =>
    obtain ⟨b, hb⟩ := ha.1
    refine lt_of_le_of_lt ?_ hb
    show ((0:ℕ) : Ordinal) ≤ b.1
    simp
  | succ n ih =>
    obtain ⟨c, h1, h2⟩ := ha.2 _ ih
    refine lt_of_le_of_lt ?_ h2
    show ((n+1:ℕ) : Ordinal) ≤ c.1
    have h1' : (n : Ordinal) < c.1 := h1
    push_cast
    exact Order.add_one_le_of_lt h1'

theorem hPig (S : Set O) (hS : Stationary S) (c : O → ℕ) :
    ∃ k, Stationary {a | a ∈ S ∧ Limit a ∧ c a = k} := by
  obtain ⟨d, hd⟩ := hFodor S hS (fun a => ⟨c a, hNat _⟩) (fun a _ hl => hNatLt a hl _)
  obtain ⟨a, ha, -⟩ := hd _ (hCP id)
  refine ⟨c a, hMono hd fun b hb => ⟨hb.1, hb.2.1, ?_⟩⟩
  have h1 := hb.2.2.trans ha.2.2.symm
  have h2 : ((c b : ℕ) : Ordinal.{0}) = (c a : ℕ) := congrArg (fun z : O => z.1) h1
  exact_mod_cast h2

theorem hTail (S : Set O) (hS : Stationary S) (d : O) : Stationary {a | a ∈ S ∧ Limit a ∧ d < a} := by
  intro E hE
  obtain ⟨h, hh⟩ := hDiag (fun _ => E) (fun _ => hE)
  have hC : Club (CP h ∩ {a | d < a}) := by
    constructor
    · intro a
      obtain ⟨b, hb, hab⟩ := (hCP h).1 (max a d)
      exact ⟨b, ⟨hb, (le_max_right _ _).trans_lt hab⟩, (le_max_left _ _).trans_lt hab⟩
    · intro a ha hc
      refine ⟨(hCP h).2 a ha fun b hb => ?_, ?_⟩
      · obtain ⟨c, h1, h2⟩ := hc b hb
        exact ⟨c, h1.1, h2⟩
      · obtain ⟨b, hb⟩ := ha.1
        obtain ⟨c, h1, h2⟩ := hc b hb
        exact lt_trans h1.2 h2.2
  obtain ⟨a, h1, h2, h3⟩ := hS _ hC
  exact ⟨a, ⟨h1, h2.1, h3⟩, hh a h2 d h3⟩

theorem hUniv : Stationary (Set.univ : Set O) := by
  intro E hE
  obtain ⟨b, hb, -⟩ := hE.1 ⟨0, by simpa using hNat 0⟩
  exact ⟨b, trivial, hb⟩

/-- unbounded pigeonhole -/
theorem hUnb (X : Set O) (hX : ∀ d, ∃ c ∈ X, d < c) (n : O → ℕ) :
    ∃ k, ∀ d, ∃ c ∈ X, d < c ∧ n c = k := by
  by_contra hcon
  push Not at hcon
  choose d hd using hcon
  obtain ⟨b, hb⟩ := hBdd d
  obtain ⟨c, hc, hbc⟩ := hX b
  exact hd (n c) c hc ((hb _).trans hbc) rfl

def LExt (f : ℕ → O) (s : List O) : Prop := ∀ i x, s[i]? = some x → f i = x

def Lad (a : O) (f : ℕ → O) : Prop :=
  StrictMono f ∧ (∀ n, f n < a) ∧ ∀ b : O, b < a → ∃ n, b ≤ f n

theorem hLadder0 (a : O) (ha : Limit a) (x : O) (hx : x < a) : ∃ f, Lad a f ∧ x < f 0 := by
  haveI := hCount a
  haveI : Nonempty {b : O // b < a} := ⟨⟨x, hx⟩⟩
  obtain ⟨d, hd⟩ := exists_surjective_nat {b : O // b < a}
  have step : ∀ (n : ℕ) (y : {b : O // b < a}), ∃ z : {b : O // b < a}, y.1 < z.1 ∧ (d n).1 ≤ z.1 := by
    intro n y
    obtain ⟨c, h1, h2⟩ := ha.2 (max y.1 (d n).1) (max_lt y.2 (d n).2)
    exact ⟨⟨c, h2⟩, (le_max_left _ _).trans_lt h1, (le_max_right _ _).trans h1.le⟩
  choose g hg1 hg2 using step
  let f : ℕ → {b : O // b < a} := fun n => Nat.rec (g 0 ⟨x, hx⟩) (fun n y => g (n+1) y) n
  refine ⟨fun n => (f n).1, ⟨strictMono_nat_of_lt_succ fun n => hg1 (n+1) (f n), fun n => (f n).2, ?_⟩, hg1 0 ⟨x, hx⟩⟩
  intro b hb
  obtain ⟨n, hn⟩ := hd ⟨b, hb⟩
  refine ⟨n, ?_⟩
  have h3 : (d n).1 ≤ (f n).1 := by
    cases n with
    | zero => exact hg2 0 _
    | succ n => exact hg2 (n+1) _
  rw [hn] at h3
  exact h3

theorem hPre (a y : O) (f : ℕ → O) (s : List O) (hy : y < a) (hf : Lad a f) (h0 : y < f 0)
    (he : LExt f s) : ∃ f', Lad a f' ∧ f' 0 = y ∧ LExt f' (y :: s) := by
  refine ⟨fun n => Nat.casesOn n y f, ⟨strictMono_nat_of_lt_succ fun n => ?_, fun n => ?_, fun b hb => ?_⟩, rfl, ?_⟩
  · cases n with
    | zero => exact h0
    | succ n => exact hf.1 (Nat.lt_succ_self n)
  · cases n with
    | zero => exact hy
    | succ n => exact hf.2.1 n
  · obtain ⟨n, hn⟩ := hf.2.2 b hb
    exact ⟨n+1, hn⟩
  · intro i x hi
    cases i with
    | zero => simpa using hi
    | succ i => exact he i x (by simpa using hi)

theorem hLadder1 (a : O) (ha : Limit a) (s : List O) : ∀ x, (x :: s).Pairwise (· < ·) →
    (∀ y ∈ x :: s, y < a) → ∃ f, Lad a f ∧ x < f 0 ∧ LExt f s := by
  induction s with
  | nil =>
    intro x _ hx
    obtain ⟨f, h1, h2⟩ := hLadder0 a ha x (hx x (by simp))
    exact ⟨f, h1, h2, fun i x h => by simp at h⟩
  | cons y s ih =>
    intro x h1 h2
    obtain ⟨f, h3, h4, h5⟩ := ih y (List.pairwise_cons.1 h1).2 (fun z hz => h2 z (List.mem_cons_of_mem _ hz))
    obtain ⟨f', h6, h7, h8⟩ := hPre a y f s (h2 y (by simp)) h3 h4 h5
    exact ⟨f', h6, by rw [h7]; exact (List.pairwise_cons.1 h1).1 y (by simp), h8⟩

theorem hLadder (a : O) (ha : Limit a) (s : List O) (h1 : s.Pairwise (· < ·))
    (h2 : ∀ y ∈ s, y < a) : ∃ f, Lad a f ∧ LExt f s := by
  cases s with
  | nil =>
    obtain ⟨x, hx⟩ := ha.1
    obtain ⟨f, h1, h2⟩ := hLadder0 a ha x hx
    exact ⟨f, h1, fun i x h => by simp at h⟩
  | cons y s =>
    obtain ⟨f, h3, h4, h5⟩ := hLadder1 a ha s y h1 h2
    obtain ⟨f', h6, h7, h8⟩ := hPre a y f s (h2 y (by simp)) h3 h4 h5
    exact ⟨f', h6, h8⟩

theorem hListBdd (s : List O) (d : O) : ∃ b, d < b ∧ ∀ y ∈ s, y < b := by
  obtain ⟨b, hb⟩ := hBdd (fun j : Option (Fin s.length) => j.elim d (fun j => s.get j))
  refine ⟨b, hb none, fun y hy => ?_⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hy
  rw [← hj]
  exact hb (some j)

theorem hEnum (b : O) : ∃ e : O → ℕ, ∀ x y, x < b → y < b → e x = e y → x = y := by
  classical
  haveI := hCount b
  obtain ⟨g, hg⟩ := exists_injective_nat {c : O // c < b}
  refine ⟨fun x => if h : x < b then g ⟨x, h⟩ else 0, fun x y hx hy h => ?_⟩
  simp only [hx, hy, dif_pos] at h
  exact congrArg Subtype.val (hg h)

theorem hMain : ∃ C : O → ℕ → O, LadderSystem C ∧ ∀ s : List O, s.Pairwise (· < ·) →
    Stationary {a | Limit a ∧ LExt (C a) s} := by
  classical
  choose e he using hEnum
  have h1 : ∀ c : O, ∃ k, Stationary {a | (a ∈ (Set.univ : Set O) ∧ Limit a ∧ c < a) ∧ Limit a ∧ e a c = k} :=
    fun c => hPig _ (hTail _ hUniv c) (fun a => e a c)
  choose n hn using h1
  obtain ⟨k, hk⟩ := hUnb Set.univ (fun d => by
    obtain ⟨b, hb⟩ := hBdd (fun _ : Unit => d)
    exact ⟨b, trivial, hb ()⟩) n
  have hX : Cardinal.aleph 1 ≤ Cardinal.mk {c : O // n c = k} := by
    by_contra hcon
    push Not at hcon
    rw [Cardinal.lt_aleph_one_iff, Cardinal.mk_le_aleph0_iff] at hcon
    obtain ⟨b, hb⟩ := hBdd (fun c : {c : O // n c = k} => c.1)
    obtain ⟨c, -, h1, h2⟩ := hk b
    exact lt_asymm h1 (hb ⟨c, h2⟩)
  obtain ⟨i⟩ := hCard.trans hX
  have hf : ∀ a, ∃ f, Limit a → Lad a f ∧ ∀ s : List O, s.Pairwise (· < ·) → (∀ y ∈ s, y < a) →
      (i s).1 < a → e a (i s).1 = k → LExt f s := by
    intro a
    by_cases ha : Limit a
    · by_cases hs : ∃ s : List O, s.Pairwise (· < ·) ∧ (∀ y ∈ s, y < a) ∧ (i s).1 < a ∧ e a (i s).1 = k
      · obtain ⟨s, h1, h2, h3, h4⟩ := hs
        obtain ⟨f, h5, h6⟩ := hLadder a ha s h1 h2
        refine ⟨f, fun _ => ⟨h5, fun t _ _ h7 h8 => ?_⟩⟩
        have : i t = i s := Subtype.ext (he a _ _ h7 h3 (h8.trans h4.symm))
        rw [i.injective this]
        exact h6
      · obtain ⟨f, h5, -⟩ := hLadder a ha [] List.Pairwise.nil (by simp)
        exact ⟨f, fun _ => ⟨h5, fun t h1 h2 h3 h4 => absurd ⟨t, h1, h2, h3, h4⟩ hs⟩⟩
    · exact ⟨fun _ => a, fun h => absurd h ha⟩
  choose C hC using hf
  refine ⟨C, fun a ha => (hC a ha).1, fun s hs => ?_⟩
  obtain ⟨d, -, hd⟩ := hListBdd s (i s).1
  refine hMono (hTail _ (hn (i s).1) d) ?_
  rintro a ⟨⟨⟨-, -, h1⟩, -, h2⟩, h3, h4⟩
  exact ⟨h3, (hC a h3).2 s hs (fun y hy => (hd y hy).trans h4) h1 (h2.trans (i s).2)⟩

def GG (C : O → ℕ → O) (S : Set O) : ℕ → List O → Prop
  | 0, s => Stationary {a | a ∈ S ∧ Limit a ∧ LExt (C a) s}
  | j+1, s => ∀ d, ∃ c, d < c ∧ GG C S j (s ++ [c])

theorem hGuniv (C : O → ℕ → O) (hC : ∀ s : List O, s.Pairwise (· < ·) →
    Stationary {a | Limit a ∧ LExt (C a) s}) (j : ℕ) : ∀ s : List O, s.Pairwise (· < ·) →
    GG C Set.univ j s := by
  induction j with
  | zero => intro s hs; exact hMono (hC s hs) fun a h => ⟨trivial, h⟩
  | succ j ih =>
    intro s hs d
    obtain ⟨c, h1, h2⟩ := hListBdd s d
    refine ⟨c, h1, ih _ ?_⟩
    rw [List.pairwise_append]
    refine ⟨hs, by simp, fun y hy z hz => ?_⟩
    rw [List.mem_singleton] at hz
    rw [hz]; exact h2 y hy

theorem hGpart (C : O → ℕ → O) (col : O → ℕ) (j : ℕ) : ∀ s : List O,
    GG C Set.univ j s → ∃ k, GG C {a | col a = k} j s := by
  induction j with
  | zero =>
    intro s hs
    obtain ⟨k, hk⟩ := hPig _ hs col
    exact ⟨k, hMono hk fun a h => ⟨h.2.2, h.1.2⟩⟩
  | succ j ih =>
    intro s hs
    have h1 : ∀ c, ∃ k, GG C Set.univ j (s ++ [c]) → GG C {a | col a = k} j (s ++ [c]) := by
      intro c
      by_cases h : GG C Set.univ j (s ++ [c])
      · obtain ⟨k, hk⟩ := ih _ h
        exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose n hn using h1
    obtain ⟨k, hk⟩ := hUnb {c | GG C Set.univ j (s ++ [c])}
      (fun d => by obtain ⟨c, h1, h2⟩ := hs d; exact ⟨c, h2, h1⟩) n
    refine ⟨k, fun d => ?_⟩
    obtain ⟨c, h1, h2, h3⟩ := hk d
    refine ⟨c, h2, ?_⟩
    have := hn c h1
    rw [h3] at this
    exact this

theorem hExtInit {f : ℕ → O} {s t : List O} (h : LExt f (s ++ t)) : LExt f s := by
  intro i x hi
  refine h i x ?_
  have : i < s.length := (List.getElem?_eq_some_iff.1 hi).1
  rw [List.getElem?_append_left this]; exact hi

theorem hGdown (C : O → ℕ → O) (S : Set O) (j : ℕ) : ∀ s : List O, GG C S (j+1) s → GG C S j s := by
  induction j with
  | zero =>
    intro s hs
    obtain ⟨c, -, hc⟩ := hs ⟨0, by simpa using hNat 0⟩
    exact hMono hc fun a h => ⟨h.1, h.2.1, hExtInit h.2.2⟩
  | succ j ih =>
    intro s hs d
    obtain ⟨c, h1, h2⟩ := hs d
    exact ⟨c, h1, ih _ h2⟩

theorem hGle (C : O → ℕ → O) (S : Set O) (i j : ℕ) (h : i ≤ j) (s : List O) (hs : GG C S j s) :
    GG C S i s := by
  induction j, h using Nat.le_induction with
  | base => exact hs
  | succ j _ ih => exact ih (hGdown C S j s hs)

theorem hFext (C : O → ℕ → O) (hL : LadderSystem C) (S : Set O) (s : List O) (hs : GG C S 0 s) :
    ∃ c, GG C S 0 (s ++ [c]) := by
  obtain ⟨c, hc⟩ := hFodor _ hs (fun a => C a s.length) (fun a _ ha => (hL a ha).2.1 _)
  refine ⟨c, hMono hc ?_⟩
  rintro a ⟨⟨h1, h2, h3⟩, -, h4⟩
  refine ⟨h1, h2, fun i x hi => ?_⟩
  by_cases h : i < s.length
  · rw [List.getElem?_append_left h] at hi
    exact h3 i x hi
  · have h5 : i < (s ++ [c]).length := (List.getElem?_eq_some_iff.1 hi).1
    have h6 : i = s.length := by simp at h5; omega
    subst h6
    simp at hi
    rw [← hi]; exact h4

def Srt (L : List (O × Bool)) : Prop := L.Pairwise (fun p q => p.1 < q.1)

def pr (b : Bool) (L : List (O × Bool)) : List O := (L.filter (fun p => p.2 == b)).map Prod.fst

theorem hprA (b : Bool) (L M : List (O × Bool)) : pr b (L ++ M) = pr b L ++ pr b M := by
  simp [pr]

theorem hprS (b : Bool) (c : O) : pr b [(c, b)] = [c] := by simp [pr]

theorem hprN (b : Bool) (c : O) : pr (!b) [(c, b)] = [] := by cases b <;> simp [pr]

theorem hSrtA (L : List (O × Bool)) (c : O) (b : Bool) (hL : Srt L) (h : ∀ p ∈ L, p.1 < c) :
    Srt (L ++ [(c, b)]) := by
  unfold Srt
  rw [List.pairwise_append]
  refine ⟨hL, by simp, fun y hy z hz => ?_⟩
  rw [List.mem_singleton] at hz
  rw [hz]; exact h y hy

theorem hPairBdd (L : List (O × Bool)) : ∃ d : O, ∀ p ∈ L, p.1 < d := by
  obtain ⟨d, -, h⟩ := hListBdd (L.map Prod.fst) ⟨0, by simpa using hNat 0⟩
  exact ⟨d, fun p hp => h _ (List.mem_map_of_mem hp)⟩

theorem hU (C : O → ℕ → O) (S : Set O) (i j : ℕ) (u : List Bool) : ∀ L, Srt L →
    GG C S (i + u.count false) (pr false L) → GG C S (j + u.count true) (pr true L) →
    ∃ M, Srt (L ++ M) ∧ M.map Prod.snd = u ∧ GG C S i (pr false (L ++ M)) ∧
      GG C S j (pr true (L ++ M)) := by
  induction u with
  | nil => intro L h1 h2 h3; exact ⟨[], by simpa using h1, rfl, by simpa using h2, by simpa using h3⟩
  | cons b u ih =>
    intro L h1 h2 h3
    obtain ⟨d, hd⟩ := hPairBdd L
    have key : ∃ c, d < c ∧ GG C S (i + u.count false) (pr false (L ++ [(c, b)])) ∧
        GG C S (j + u.count true) (pr true (L ++ [(c, b)])) := by
      cases b with
      | false =>
        have e1 : i + (false :: u).count false = (i + u.count false) + 1 := by simp; omega
        have e2 : (false :: u).count true = u.count true := by simp
        rw [e1] at h2; rw [e2] at h3
        obtain ⟨c, h4, h5⟩ := h2 d
        refine ⟨c, h4, ?_, ?_⟩
        · rw [hprA, hprS]; exact h5
        · rw [hprA, show pr true [(c, false)] = [] from hprN false c, List.append_nil]; exact h3
      | true =>
        have e1 : j + (true :: u).count true = (j + u.count true) + 1 := by simp; omega
        have e2 : (true :: u).count false = u.count false := by simp
        rw [e1] at h3; rw [e2] at h2
        obtain ⟨c, h4, h5⟩ := h3 d
        refine ⟨c, h4, ?_, ?_⟩
        · rw [hprA, show pr false [(c, true)] = [] from hprN true c, List.append_nil]; exact h2
        · rw [hprA, hprS]; exact h5
    obtain ⟨c, h4, h5, h6⟩ := key
    obtain ⟨M, h7, h8, h9, h10⟩ := ih _ (hSrtA L c b h1 fun p hp => (hd p hp).trans h4) h5 h6
    refine ⟨(c, b) :: M, ?_, by simp [h8], ?_, ?_⟩
    · simpa using h7
    · simpa using h9
    · simpa using h10

theorem hRun (C : O → ℕ → O) (hC : LadderSystem C) (S : Set O) (b : Bool) (m : ℕ) : ∀ L p,
    Srt (L ++ [(p, b)]) → GG C S 0 (pr b (L ++ [(p, b)])) →
    ∃ M, Srt (L ++ [(p, b)] ++ M) ∧ M.map Prod.snd = List.replicate m b ∧
      GG C S 0 (pr b (L ++ [(p, b)] ++ M)) ∧ pr (!b) (L ++ [(p, b)] ++ M) = pr (!b) L := by
  induction m with
  | zero =>
    intro L p h1 h2
    refine ⟨[], by simpa using h1, rfl, by simpa using h2, ?_⟩
    rw [List.append_nil, hprA, hprN, List.append_nil]
  | succ m ih =>
    intro L p h1 h2
    obtain ⟨c, hc⟩ := hFext C hC S _ h2
    have hpc : p < c := by
      obtain ⟨a, ⟨-, h3, h4⟩, -⟩ := hc _ (hCP id)
      rw [hprA, hprS] at h4
      have h5 := h4 (pr b L).length p (by simp)
      have h6 := h4 ((pr b L).length + 1) c (by simp)
      rw [← h5, ← h6]
      exact (hC a h3).1 (Nat.lt_succ_self _)
    have h7 : Srt ((L ++ [(p, b)]) ++ [(c, b)]) := by
      refine hSrtA _ c b h1 fun q hq => ?_
      rcases List.mem_append.1 hq with hq | hq
      · exact ((List.pairwise_append.1 h1).2.2 q hq (p, b) (by simp)).trans hpc
      · rw [List.mem_singleton] at hq
        rw [hq]; exact hpc
    obtain ⟨M, h8, h9, h10, h11⟩ := ih (L ++ [(p, b)]) c h7 (by
      rw [hprA b (L ++ [(p, b)]), hprS]; exact hc)
    have e : L ++ [(p, b)] ++ ((c, b) :: M) = L ++ [(p, b)] ++ [(c, b)] ++ M := by simp
    refine ⟨(c, b) :: M, by rw [e]; exact h8, by simp [h9, List.replicate_succ], by rw [e]; exact h10, ?_⟩
    rw [e, h11, hprA, hprN, List.append_nil]

theorem hBlock (C : O → ℕ → O) (hC : LadderSystem C) (S : Set O) (b : Bool) (m : ℕ)
    (L : List (O × Bool)) (h1 : Srt L) (h2 : GG C S 1 (pr b L)) :
    ∃ M, Srt (L ++ M) ∧ M.map Prod.snd = List.replicate (m+1) b ∧
      GG C S 0 (pr b (L ++ M)) ∧ pr (!b) (L ++ M) = pr (!b) L := by
  obtain ⟨d, hd⟩ := hPairBdd L
  obtain ⟨c, h3, h4⟩ := h2 d
  obtain ⟨M, h5, h6, h7, h8⟩ := hRun C hC S b m L c (hSrtA L c b h1 fun p hp => (hd p hp).trans h3)
    (by rw [hprA, hprS]; exact h4)
  have e : L ++ ((c, b) :: M) = L ++ [(c, b)] ++ M := by simp
  exact ⟨(c, b) :: M, by rw [e]; exact h5, by simp [h6, List.replicate_succ], by rw [e]; exact h7,
    by rw [e]; exact h8⟩

theorem hW1 (R : List Bool) (h : false ∈ R) :
    ∃ q v, R = List.replicate q true ++ false :: v ∧ R.dropWhile id = false :: v := by
  induction R with
  | nil => simp at h
  | cons b R ih =>
    cases b with
    | false => exact ⟨0, R, by simp, by simp⟩
    | true =>
      obtain ⟨q, v, h1, h2⟩ := ih (by simpa using h)
      exact ⟨q+1, v, by rw [List.replicate_succ, List.cons_append, ← h1], by simpa using h2⟩

theorem hW2 (v : List Bool) :
    ∃ m v', v = List.replicate m false ++ v' ∧ v.dropWhile (fun b => !b) = v' ∧
      (v' = [] ∨ ∃ t, v' = true :: t) := by
  induction v with
  | nil => exact ⟨0, [], by simp, by simp, Or.inl rfl⟩
  | cons b v ih =>
    cases b with
    | true => exact ⟨0, true :: v, by simp, by simp, Or.inr ⟨v, rfl⟩⟩
    | false =>
      obtain ⟨m, v', h1, h2, h3⟩ := ih
      exact ⟨m+1, v', by rw [List.replicate_succ, List.cons_append, ← h1], by simpa using h2, h3⟩

theorem hDecomp (w : List Bool) (h0 : 1 ≤ w.count false) (h1 : w.getLast? = some true) :
    ∃ u m q, w = u ++ List.replicate (m+1) false ++ List.replicate (q+1) true ∧
      u.count true ≤ depth w ∧ u.count false ≤ lowerReach w := by
  have hm : false ∈ w.reverse := by
    rw [List.mem_reverse]; exact List.count_pos_iff.1 h0
  obtain ⟨q, v, h2, h3⟩ := hW1 _ hm
  obtain ⟨m, v', h4, h5, h6⟩ := hW2 v
  have hb : beforeLastZero w = v := by unfold beforeLastZero; rw [h3]; rfl
  have hw : w = v'.reverse ++ List.replicate (m+1) false ++ List.replicate q true := by
    rw [← List.reverse_reverse w, h2, h4]
    simp [List.replicate_succ']
  cases q with
  | zero =>
    rw [← List.head?_reverse, h2] at h1
    simp at h1
  | succ q =>
    refine ⟨v'.reverse, m, q, hw, ?_, ?_⟩
    · unfold depth
      rw [hb, h4]; simp
    · unfold lowerReach
      rw [hb, h5]
      rcases h6 with h6 | ⟨t, h6⟩ <;> simp [h6]

theorem hUniq (L : List (O × Bool)) (hL : Srt L) (x : O) (b b' : Bool) (h : (x, b) ∈ L)
    (h' : (x, b') ∈ L) : b = b' := by
  obtain ⟨i, hi, h1⟩ := List.mem_iff_getElem.1 h
  obtain ⟨j, hj, h2⟩ := List.mem_iff_getElem.1 h'
  have hp := List.pairwise_iff_getElem.1 hL
  rcases lt_trichotomy i j with hij | hij | hij
  · have := hp i j hi hj hij
    rw [h1, h2] at this; exact absurd this (lt_irrefl _)
  · subst hij
    rw [h1] at h2; exact (Prod.mk.inj h2).2
  · have := hp j i hj hi hij
    rw [h1, h2] at this; exact absurd this (lt_irrefl _)

theorem hprMem (b : Bool) (L : List (O × Bool)) (x : O) : x ∈ pr b L ↔ (x, b) ∈ L := by
  simp [pr]

theorem hprLen (b : Bool) (L : List (O × Bool)) : (pr b L).length = (L.map Prod.snd).count b := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have : pr b (p :: L) = pr b [p] ++ pr b L := hprA b [p] L
    rw [this, List.length_append, ih, List.map_cons, List.count_cons]
    by_cases h : p.2 = b <;> simp [pr, h, add_comm]

theorem hprSrt (b : Bool) (L : List (O × Bool)) (hL : Srt L) : (pr b L).Pairwise (· < ·) := by
  unfold pr
  rw [List.pairwise_map]
  exact List.Pairwise.filter _ hL

theorem hInter (n : ℕ) (w : List Bool) (L : List (O × Bool)) (hL : Srt L) (hw : L.map Prod.snd = w)
    (h0 : (pr false L).length = n) (h1 : (pr true L).length = n) :
    Interleaves (fun i : Fin n => (pr false L)[i.val]'(by rw [h0]; exact i.2))
      (fun i : Fin n => (pr true L)[i.val]'(by rw [h1]; exact i.2)) w := by
  have hr : ∀ (b : Bool) (h : (pr b L).length = n) (x : O),
      x ∈ Set.range (fun i : Fin n => (pr b L)[i.val]'(by rw [h]; exact i.2)) ↔ (x, b) ∈ L := by
    intro b h x
    rw [← hprMem, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i.1, by rw [h]; exact i.2, hi⟩
    · rintro ⟨i, hi, hx⟩; exact ⟨⟨i, by rw [← h]; exact hi⟩, hx⟩
  have hs : ∀ (b : Bool) (h : (pr b L).length = n),
      StrictMono (fun i : Fin n => (pr b L)[i.val]'(by rw [h]; exact i.2)) := by
    intro b h i j hij
    exact List.pairwise_iff_getElem.1 (hprSrt b L hL) i.1 j.1 _ _ hij
  have hlen : L.length = 2 * n := by
    have h2 := List.count_false_add_count_true w
    rw [← hw, ← hprLen, ← hprLen, h0, h1, List.length_map] at h2
    omega
  refine ⟨hs false h0, hs true h1, ?_, fun i => (L[i.val]'(by rw [hlen]; exact i.2)).1, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x h2 h3
    replace h2 := (hr false h0 x).1 h2
    replace h3 := (hr true h1 x).1 h3
    exact absurd (hUniq L hL x _ _ h2 h3) (by simp)
  · intro i j hij
    exact List.pairwise_iff_getElem.1 hL i.1 j.1 _ _ hij
  · ext x
    rw [Set.mem_union, hr false h0, hr true h1]
    constructor
    · rintro ⟨i, rfl⟩
      have h2 : L[i.val]'(by rw [hlen]; exact i.2) ∈ L := List.getElem_mem _
      rcases h3 : L[i.val]'(by rw [hlen]; exact i.2) with ⟨y, b⟩
      rw [h3] at h2
      cases b
      · left; simpa [h3] using h2
      · right; simpa [h3] using h2
    · rintro (h2 | h2) <;>
      · obtain ⟨i, hi, h3⟩ := List.mem_iff_getElem.1 h2
        exact ⟨⟨i, by rw [← hlen]; exact hi⟩, by simp [h3]⟩
  · intro i
    have hi : i.val < L.length := by rw [hlen]; exact i.2
    have h2 : L[i.val] ∈ L := List.getElem_mem _
    have h4 : w[i.val]? = some (L[i.val]).2 := by
      rw [← hw]; simp [hi]
    have h5 : ∀ b, ((L[i.val]).1, b) ∈ L ↔ w[i.val]? = some b := by
      intro b
      rw [h4]
      constructor
      · intro h; exact congrArg some (hUniq L hL _ _ _ h2 h)
      · intro h
        rw [← Option.some.inj h]; exact h2
    exact ⟨(hr false h0 _).trans (h5 false), (hr true h1 _).trans (h5 true)⟩

end Prove2MeLambieHansonUhrikStrongGuessing.Proof_stationary_fibers

open Prove2MeLambieHansonUhrikStrongGuessing.Proof_stationary_fibers

theorem Prove2MeLambieHansonUhrikStrongGuessing.stationary_fibers :
    ∃ C : O → ℕ → O, LadderSystem C ∧
    ∀ width : ℕ → ℕ, ∀ words : ℕ → List Bool, ValidTypes width words → BoundedTypes words →
      ∀ color : O → ℕ, ∃ k : ℕ, ∃ A B : Set O, Stationary A ∧ Stationary B ∧ Disjoint A B ∧
        ∃ a b : Fin (width k) → O,
          (∀ α ∈ A, Limit α ∧ color α=k ∧ ∀ i : Fin (width k), C α i.val=a i) ∧
          (∀ β ∈ B, Limit β ∧ color β=k ∧ ∀ i : Fin (width k), C β i.val=b i) ∧
          (Interleaves a b (words k) ∨ Interleaves b a (words k)) := by
  obtain ⟨C, hC, hS⟩ := hMain
  refine ⟨C, hC, fun width words hV hB color => ?_⟩
  obtain ⟨d, r, hdr⟩ := hB
  obtain ⟨k, hk⟩ := hGpart C color (d + r + 1) [] (hGuniv C hS _ [] List.Pairwise.nil)
  obtain ⟨hw1, hw2, hw3, hw4⟩ := hV k
  obtain ⟨u, m, q, hw, hu1, hu2⟩ := hDecomp (words k) (by omega) hw4
  obtain ⟨hd, hr⟩ := hdr k
  obtain ⟨M1, a1, a2, a3, a4⟩ := hU C {a | color a = k} 1 1 u [] List.Pairwise.nil
    (hGle C _ _ _ (by omega) _ hk) (hGle C _ _ _ (by omega) _ hk)
  obtain ⟨M2, b1, b2, b3, b4⟩ := hBlock C hC _ false m _ a1 a3
  rw [← show pr true _ = pr true _ from b4] at a4
  obtain ⟨M3, c1, c2, c3, c4⟩ := hBlock C hC _ true q _ b1 a4
  rw [← show pr false _ = pr false _ from c4] at b3
  generalize hLL : [] ++ M1 ++ M2 ++ M3 = L at c1 c3 b3
  have hLw : L.map Prod.snd = words k := by
    rw [← hLL, hw]; simp [a2, b2, c2]
  have h0 : (pr false L).length = width k := by rw [hprLen, hLw, hw2]
  have h1 : (pr true L).length = width k := by rw [hprLen, hLw, hw3]
  have hI := hInter (width k) (words k) L c1 hLw h0 h1
  refine ⟨k, _, _, b3, c3, ?_, _, _, ?_, ?_, Or.inl hI⟩
  · rw [Set.disjoint_left]
    rintro a ⟨-, -, h2⟩ ⟨-, -, h3⟩
    have p0 : 0 < (pr false L).length := by omega
    have p1 : 0 < (pr true L).length := by omega
    have h4 := h2 0 _ (List.getElem?_eq_getElem p0)
    have h5 := h3 0 _ (List.getElem?_eq_getElem p1)
    exact Set.disjoint_left.1 hI.2.2.1 ⟨⟨0, by omega⟩, rfl⟩ ⟨⟨0, by omega⟩, h5.symm.trans h4⟩
  · rintro a ⟨h2, h3, h4⟩
    exact ⟨h3, h2, fun i => h4 _ _ (List.getElem?_eq_getElem _)⟩
  · rintro a ⟨h2, h3, h4⟩
    exact ⟨h3, h2, fun i => h4 _ _ (List.getElem?_eq_getElem _)⟩
