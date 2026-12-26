-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeLargestTerminalAvoidance.Proof_all_pattern_lengths.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeLargestTerminalAvoidance

open Prove2MeLargestTerminalAvoidance

open scoped BigOperators

namespace Prove2MeLargestTerminalAvoidance.Proof_all_pattern_lengths

def Ends {n : ℕ} (p : Perm n) (L : ℕ) (a : Fin n) : Prop :=
  ∃ g : Fin (L+1) → Fin n, StrictMono g ∧ StrictMono (fun i => p (g i)) ∧ g (Fin.last L) = a

open Classical in
noncomputable def hCount (e m x : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Perm m => (∀ a, ¬ Ends σ (e+1) a) ∧
    ¬ ∃ a, Ends σ e a ∧ (σ a).val < x)).card

open Classical in
theorem interval_count (P : ℕ → Prop)
    (hconv : ∀ m k m', m ≤ k → k ≤ m' → P m → P m' → P k) (N : ℕ) :
    ((if ∃ m ≤ N, P m then 1 else 0 : ℤ)) =
      (∑ m ∈ Finset.range (N+1), if P m then (1:ℤ) else 0) -
      ∑ m ∈ Finset.range N, if P m ∧ P (m+1) then (1:ℤ) else 0 := by
  induction N with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_range_zero]
    by_cases h : P 0
    · have : ∃ m ≤ 0, P m := ⟨0, le_rfl, h⟩
      rw [if_pos this, if_pos h]; ring
    · have : ¬ ∃ m ≤ 0, P m := by rintro ⟨m, hm, hP⟩; exact h (by simpa [show m = 0 by omega] using hP)
      rw [if_neg this, if_neg h]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ (fun m => if P m then (1:ℤ) else 0) (N+1),
      Finset.sum_range_succ (fun m => if P m ∧ P (m+1) then (1:ℤ) else 0) N]
    by_cases hN1 : P (N+1)
    · by_cases hN : P N
      · have h1 : ∃ m ≤ N, P m := ⟨N, le_rfl, hN⟩
        have h2 : ∃ m ≤ N+1, P m := ⟨N, by omega, hN⟩
        rw [if_pos h1] at ih
        rw [if_pos h2, if_pos hN1, if_pos (show P N ∧ P (N+1) from ⟨hN, hN1⟩)]
        linarith
      · have h1 : ¬ ∃ m ≤ N, P m := by
          rintro ⟨m, hm, hPm⟩
          exact hN (hconv m N (N+1) hm (by omega) hPm hN1)
        have h2 : ∃ m ≤ N+1, P m := ⟨N+1, le_rfl, hN1⟩
        rw [if_neg h1] at ih
        rw [if_pos h2, if_pos hN1, if_neg (show ¬ (P N ∧ P (N+1)) from fun h => hN h.1)]
        linarith
    · have h3 : (∃ m ≤ N+1, P m) ↔ ∃ m ≤ N, P m := by
        constructor
        · rintro ⟨m, hm, hPm⟩
          rcases Nat.lt_or_ge m (N+1) with h | h
          · exact ⟨m, by omega, hPm⟩
          · exact absurd (show m = N+1 by omega) (fun e => hN1 (e ▸ hPm))
        · rintro ⟨m, hm, hPm⟩; exact ⟨m, by omega, hPm⟩
      have e : (if ∃ m ≤ N+1, P m then (1:ℤ) else 0) = if ∃ m ≤ N, P m then 1 else 0 :=
        if_congr h3 rfl rfl
      rw [e, if_neg hN1, if_neg (show ¬ (P N ∧ P (N+1)) from fun h => hN1 h.2)]
      linarith

open Classical in
theorem card_union_interval {α : Type*} (s : Finset α) (P : ℕ → α → Prop)
    (hconv : ∀ x m k m', m ≤ k → k ≤ m' → P m x → P m' x → P k x) (N : ℕ) :
    ((s.filter (fun x => ∃ m ≤ N, P m x)).card : ℤ) =
      (∑ m ∈ Finset.range (N+1), ((s.filter (P m)).card : ℤ)) -
      ∑ m ∈ Finset.range N, ((s.filter (fun x => P m x ∧ P (m+1) x)).card : ℤ) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm (s := Finset.range (N+1)), Finset.sum_comm (s := Finset.range N),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact interval_count (fun m => P m x) (hconv x) N

def InA {n : ℕ} (d : ℕ) (m : ℕ) (p : Perm n) : Prop :=
  (∀ a : Fin n, a.val < m → ¬ Ends p d a) ∧ (∀ i j : Fin n, m ≤ i.val → i < j → p i < p j)

theorem inA_conv {n d : ℕ} (p : Perm n) (m k m' : ℕ) (h1 : m ≤ k) (h2 : k ≤ m')
    (hm : InA d m p) (hm' : InA d m' p) : InA d k p :=
  ⟨fun a ha => hm'.1 a (by omega), fun i j hi hij => hm.2 i j (by omega) hij⟩

theorem ends_snoc {n L : ℕ} (p : Perm n) (a j : Fin n) (ha : Ends p L a) (hj : a < j)
    (hpj : p a < p j) : Ends p (L+1) j := by
  obtain ⟨g, hg, hpg, rfl⟩ := ha
  refine ⟨Fin.snoc (α := fun _ => Fin n) g j, ?_, ?_, by simp⟩
  · intro x y hxy
    induction y using Fin.lastCases with
    | last =>
      induction x using Fin.lastCases with
      | last => exact absurd hxy (lt_irrefl _)
      | cast x =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact lt_of_le_of_lt (hg.monotone (Fin.le_last x)) hj
    | cast y =>
      induction x using Fin.lastCases with
      | last => exact absurd hxy (not_lt.mpr (Fin.le_last _))
      | cast x =>
        simp only [Fin.snoc_castSucc]
        exact hg (by simpa using hxy)
  · intro x y hxy
    induction y using Fin.lastCases with
    | last =>
      induction x using Fin.lastCases with
      | last => exact absurd hxy (lt_irrefl _)
      | cast x =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact lt_of_le_of_lt (hpg.monotone (Fin.le_last x)) hpj
    | cast y =>
      induction x using Fin.lastCases with
      | last => exact absurd hxy (not_lt.mpr (Fin.le_last _))
      | cast x =>
        simp only [Fin.snoc_castSucc]
        exact hpg (by simpa using hxy)

theorem ends_mono {n L : ℕ} (p : Perm n) (a : Fin n) (ha : Ends p (L+1) a) : Ends p L a := by
  obtain ⟨g, hg, hpg, rfl⟩ := ha
  refine ⟨fun i => g i.succ, hg.comp (Fin.strictMono_succ), hpg.comp Fin.strictMono_succ, by simp⟩

theorem allowed_iff {n k : ℕ} (p : Perm n) : Allowed p k (k+1) ↔
    ∀ pos : Fin (k+1) ↪o Fin n, StrictMono (fun i : Fin k => p (pos i.castSucc)) →
      ∀ i : Fin k, p (pos i.castSucc) < p (pos (Fin.last k)) := by
  unfold Allowed
  apply forall_congr'; intro pos
  apply imp_congr_right; intro _
  have key : ∀ (P : Fin (k+1) → Prop) [DecidablePred P], ¬ P (Fin.last k) →
      ((Finset.univ.filter P).card + 1 = k + 1 ↔ ∀ i : Fin k, P i.castSucc) := by
    intro P _ hP
    rw [Fin.univ_castSuccEmb, Finset.filter_cons, if_neg hP, Finset.filter_map]
    simp only [Finset.card_map]
    constructor
    · intro h i
      have h2 : (Finset.univ.filter (P ∘ Fin.castSuccEmb)).card = (Finset.univ : Finset (Fin k)).card := by
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      rw [Finset.card_filter_eq_iff] at h2
      exact h2 i (Finset.mem_univ i)
    · intro h
      rw [Finset.filter_true_of_mem (fun i _ => by simpa using h i)]
      simp
  exact key _ (lt_irrefl _)

theorem allowed_iff' {n k : ℕ} (p : Perm n) : Allowed p k (k+1) ↔
    ∀ f : Fin (k+1) → Fin n, StrictMono f → StrictMono (fun i : Fin k => p (f i.castSucc)) →
      ∀ i : Fin k, p (f i.castSucc) < p (f (Fin.last k)) := by
  rw [allowed_iff]
  constructor
  · intro h f hf
    exact h (OrderEmbedding.ofStrictMono f hf)
  · intro h pos
    exact h pos pos.strictMono

theorem allowed_of_snoc {n d : ℕ} (p : Perm n)
    (h : ∀ (g : Fin (d+1) → Fin n), StrictMono g → StrictMono (fun i => p (g i)) →
      ∀ j : Fin n, g (Fin.last d) < j → p (g (Fin.last d)) < p j) :
    Allowed p (d+1) (d+2) := by
  rw [allowed_iff']
  intro f hf hpf i
  have h1 := h (fun i => f i.castSucc) (hf.comp Fin.strictMono_castSucc) hpf (f (Fin.last _))
    (hf (Fin.castSucc_lt_last _))
  exact lt_of_le_of_lt (hpf.monotone (Fin.le_last i)) h1

theorem allowed_snoc {n d : ℕ} (p : Perm n) (hp : Allowed p (d+1) (d+2))
    (g : Fin (d+1) → Fin n) (hg : StrictMono g) (hpg : StrictMono (fun i => p (g i)))
    (j : Fin n) (hj : g (Fin.last d) < j) : p (g (Fin.last d)) < p j := by
  rw [allowed_iff'] at hp
  have hf : StrictMono (Fin.snoc (α := fun _ => Fin n) g j) := by
    intro a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast a =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact lt_of_le_of_lt (hg.monotone (Fin.le_last a)) hj
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_lt.mpr (Fin.le_last _))
      | cast a =>
        simp only [Fin.snoc_castSucc]
        exact hg (by simpa using hab)
  have := hp _ hf (by simpa using hpg) (Fin.last d)
  simpa using this

theorem allowed_ends {n d : ℕ} (p : Perm n) (hp : Allowed p (d+1) (d+2)) (a j : Fin n)
    (ha : Ends p d a) (hj : a < j) : p a < p j := by
  obtain ⟨g, hg, hpg, rfl⟩ := ha
  exact allowed_snoc p hp g hg hpg j hj

theorem allowed_iff_ends {n d : ℕ} (p : Perm n) : Allowed p (d+1) (d+2) ↔
    ∀ a j : Fin n, Ends p d a → a < j → p a < p j := by
  constructor
  · intro hp a j ha hj
    exact allowed_ends p hp a j ha hj
  · intro h
    apply allowed_of_snoc
    intro g hg hpg j hj
    exact h _ j ⟨g, hg, hpg, rfl⟩ hj

theorem allowed_iff_split {n d : ℕ} (p : Perm n) : Allowed p (d+1) (d+2) ↔
    ∃ m : ℕ, (∀ a : Fin n, a.val < m → ¬ Ends p d a) ∧
      (∀ i j : Fin n, m ≤ i.val → i < j → p i < p j) := by
  classical
  rw [allowed_iff_ends]
  constructor
  · intro h
    by_cases hex : ∃ a : Fin n, Ends p d a
    · have hE : ∃ k, ∃ a : Fin n, a.val = k ∧ Ends p d a := by
        obtain ⟨b, hb⟩ := hex; exact ⟨b.val, b, rfl, hb⟩
      obtain ⟨a0, ha0, hends⟩ := Nat.find_spec hE
      refine ⟨a0.val, ?_, ?_⟩
      · intro b hb hbe
        exact Nat.find_min hE (m := b.val) (by omega) ⟨b, rfl, hbe⟩
      · intro i j hi hij
        rcases eq_or_lt_of_le (show a0 ≤ i from hi) with rfl | hai
        · exact h _ _ hends hij
        · have h1 := h a0 i hends hai
          have h2 : Ends p (d+1) i := ends_snoc p a0 i hends hai h1
          exact h i j (ends_mono p i h2) hij
    · refine ⟨n, fun a _ ha => hex ⟨a, ha⟩, fun i j hi _ => absurd i.isLt (by omega)⟩
  · rintro ⟨m, h1, h2⟩ a j ha hj
    have : m ≤ a.val := by
      by_contra hc
      exact h1 a (by omega) ha
    exact h2 a j this hj

theorem allowed_iff_exists_le {n d : ℕ} (p : Perm n) : Allowed p (d+1) (d+2) ↔
    ∃ m ≤ n, InA d m p := by
  rw [allowed_iff_split]
  constructor
  · rintro ⟨m, h1, h2⟩
    rcases Nat.lt_or_ge n m with h | h
    · exact ⟨n, le_rfl, fun a ha => h1 a (by omega), fun i j hi _ => absurd i.isLt (by omega)⟩
    · exact ⟨m, h, h1, h2⟩
  · rintro ⟨m, -, h⟩
    exact ⟨m, h⟩

open Classical in
theorem avoidanceCount_formula (n d : ℕ) : (avoidanceCount n (d+1) (d+2) : ℤ) =
    (∑ m ∈ Finset.range (n+1), ((Finset.univ.filter (InA (n := n) d m)).card : ℤ)) -
    ∑ m ∈ Finset.range n,
      ((Finset.univ.filter (fun p : Perm n => InA d m p ∧ InA d (m+1) p)).card : ℤ) := by
  rw [← card_union_interval Finset.univ (fun m p => InA (n := n) d m p)
    (fun p m k m' h1 h2 hm hm' => inA_conv p m k m' h1 h2 hm hm') n]
  unfold avoidanceCount
  congr 2
  apply Finset.filter_congr
  intro p _
  exact allowed_iff_exists_le p

theorem avoids_iff_no_ends {n d : ℕ} (p : Perm n) :
    (¬ ∃ pos : Fin (d+1) ↪o Fin n, StrictMono (fun i => p (pos i))) ↔ ∀ a : Fin n, ¬ Ends p d a := by
  constructor
  · rintro h a ⟨g, hg, hpg, -⟩
    exact h ⟨OrderEmbedding.ofStrictMono g hg, hpg⟩
  · rintro h ⟨pos, hpos⟩
    exact h _ ⟨pos, pos.strictMono, hpos, rfl⟩

open Classical in
theorem increasingAvoidance_eq (n d : ℕ) : increasingAvoidance n d =
    (Finset.univ.filter (fun p : Perm n => ∀ a : Fin n, ¬ Ends p d a)).card := by
  unfold increasingAvoidance
  congr 1
  apply Finset.filter_congr
  intro p _
  exact avoids_iff_no_ends p

theorem card_compl_eq {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) : Sᶜ.card = n - m := by
  rw [Finset.card_compl, hS, Fintype.card_fin]

def buildFun {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m) : Fin n → Fin n :=
  fun i => if h : i.val < m then S.orderEmbOfFin hS (σ ⟨i.val, h⟩) else
    Sᶜ.orderEmbOfFin (card_compl_eq S hS) ⟨i.val - m, by
      have := i.isLt; omega⟩

theorem buildFun_inj {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m) :
    Function.Injective (buildFun S hS σ) := by
  intro i j hij
  unfold buildFun at hij
  split_ifs at hij with hi hj hj
  · have := σ.injective ((S.orderEmbOfFin hS).injective hij)
    ext; simpa using this
  · exfalso
    have h1 := S.orderEmbOfFin_mem hS (σ ⟨i.val, hi⟩)
    have h2 := Finset.orderEmbOfFin_mem Sᶜ (card_compl_eq S hS) ⟨j.val - m, by have := j.isLt; omega⟩
    rw [hij] at h1
    exact (Finset.mem_compl.mp h2) h1
  · exfalso
    have h1 := S.orderEmbOfFin_mem hS (σ ⟨j.val, hj⟩)
    have h2 := Finset.orderEmbOfFin_mem Sᶜ (card_compl_eq S hS) ⟨i.val - m, by have := i.isLt; omega⟩
    rw [← hij] at h1
    exact (Finset.mem_compl.mp h2) h1
  · have := (Finset.orderEmbOfFin Sᶜ (card_compl_eq S hS)).injective hij
    ext; simp at this; omega

noncomputable def buildPerm {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m) : Perm n :=
  Equiv.ofBijective (buildFun S hS σ) (Finite.injective_iff_bijective.mp (buildFun_inj S hS σ))

theorem ends_lt {n L : ℕ} (p : Perm n) (a : Fin n) (h : Ends p L a) :
    ∃ g : Fin (L+1) → Fin n, StrictMono g ∧ StrictMono (fun i => p (g i)) ∧ g (Fin.last L) = a ∧
      ∀ i, g i ≤ a := by
  obtain ⟨g, hg, hpg, rfl⟩ := h
  exact ⟨g, hg, hpg, rfl, fun i => hg.monotone (Fin.le_last i)⟩

theorem ends_transfer {n n' L : ℕ} (p : Perm n) (q : Perm n') (e : Fin n → Fin n') (he : StrictMono e)
    (a : Fin n) (hord : ∀ i j : Fin n, i ≤ a → j ≤ a → (p i < p j ↔ q (e i) < q (e j)))
    (h : Ends p L a) : Ends q L (e a) := by
  obtain ⟨g, hg, hpg, rfl, hle⟩ := ends_lt p a h
  refine ⟨fun i => e (g i), he.comp hg, ?_, rfl⟩
  intro x y hxy
  exact (hord (g x) (g y) (hle x) (hle y)).1 (hpg hxy)

theorem ends_castLE {m n L : ℕ} (hmn : m ≤ n) (σ : Perm m) (p : Perm n)
    (hord : ∀ i j : Fin m, σ i < σ j ↔ p (Fin.castLE hmn i) < p (Fin.castLE hmn j))
    (a : Fin m) : Ends σ L a ↔ Ends p L (Fin.castLE hmn a) := by
  constructor
  · intro h
    exact ends_transfer σ p (Fin.castLE hmn) (Fin.strictMono_castLE hmn) a
      (fun i j _ _ => hord i j) h
  · intro h
    obtain ⟨g, hg, hpg, hga, hle⟩ := ends_lt p _ h
    have hlt : ∀ i, (g i).val < m := fun i => by
      have := hle i
      rw [Fin.le_def] at this
      simp at this
      omega
    refine ⟨fun i => ⟨(g i).val, hlt i⟩, ?_, ?_, ?_⟩
    · intro x y hxy
      exact hg hxy
    · intro x y hxy
      rw [hord]
      exact hpg hxy
    · ext; simp [hga]

theorem buildPerm_ge {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m) (i : Fin n)
    (hi : m ≤ i.val) : buildPerm S hS σ i = Sᶜ.orderEmbOfFin (card_compl_eq S hS)
      ⟨i.val - m, by have := i.isLt; omega⟩ := by
  simp [buildPerm, buildFun, show ¬ i.val < m by omega]

theorem buildPerm_tail {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m) (i j : Fin n)
    (hi : m ≤ i.val) (hij : i < j) : buildPerm S hS σ i < buildPerm S hS σ j := by
  rw [buildPerm_ge S hS σ i hi, buildPerm_ge S hS σ j (by rw [Fin.lt_def] at hij; omega)]
  apply (Finset.orderEmbOfFin Sᶜ _).strictMono
  rw [Fin.lt_def] at hij ⊢
  simp; omega

theorem buildPerm_lt {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m) (i : Fin n)
    (hi : i.val < m) : buildPerm S hS σ i = S.orderEmbOfFin hS (σ ⟨i.val, hi⟩) := by
  simp [buildPerm, buildFun, hi]

theorem buildPerm_ord {n m : ℕ} (hmn : m ≤ n) (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m)
    (i j : Fin m) : σ i < σ j ↔
      buildPerm S hS σ (Fin.castLE hmn i) < buildPerm S hS σ (Fin.castLE hmn j) := by
  rw [buildPerm_lt S hS σ _ (by simp), buildPerm_lt S hS σ _ (by simp)]
  simp

theorem buildPerm_inA_iff {n m d : ℕ} (hmn : m ≤ n) (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m) :
    InA d m (buildPerm S hS σ) ↔ ∀ a : Fin m, ¬ Ends σ d a := by
  constructor
  · intro h a ha
    have := (ends_castLE hmn σ (buildPerm S hS σ) (buildPerm_ord hmn S hS σ) a).1 ha
    exact h.1 _ (by simp) this
  · intro h
    refine ⟨fun a ha hE => ?_, fun i j hi hij => buildPerm_tail S hS σ i j hi hij⟩
    have e : a = Fin.castLE hmn ⟨a.val, ha⟩ := by ext; simp
    rw [e] at hE
    exact h _ ((ends_castLE hmn σ (buildPerm S hS σ) (buildPerm_ord hmn S hS σ) _).2 hE)

theorem buildPerm_image {n m : ℕ} (hmn : m ≤ n) (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m) :
    (Finset.univ.filter (fun i : Fin n => i.val < m)).image (buildPerm S hS σ) = S := by
  have hsub : (Finset.univ.filter (fun i : Fin n => i.val < m)).image (buildPerm S hS σ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [buildPerm_lt S hS σ i hi]
    exact S.orderEmbOfFin_mem hS _
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injective _ (buildPerm S hS σ).injective, hS]
  have : (Finset.univ.filter (fun i : Fin n => i.val < m)) = (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hmn) := by
    ext i; simp
    constructor
    · intro h; exact ⟨⟨i.val, h⟩, by ext; simp⟩
    · rintro ⟨a, rfl⟩; simp
  rw [this]; simp

theorem buildPerm_injective {n m : ℕ} (hmn : m ≤ n) (S S' : Finset (Fin n)) (hS : S.card = m)
    (hS' : S'.card = m) (σ σ' : Perm m) (h : buildPerm S hS σ = buildPerm S' hS' σ') :
    S = S' ∧ σ = σ' := by
  have hSS : S = S' := by
    rw [← buildPerm_image hmn S hS σ, ← buildPerm_image hmn S' hS' σ', h]
  subst hSS
  refine ⟨rfl, ?_⟩
  ext i
  have h2 : buildPerm S hS σ (Fin.castLE hmn i) = buildPerm S hS' σ' (Fin.castLE hmn i) := by rw [h]
  rw [buildPerm_lt S hS σ _ (by simp), buildPerm_lt S hS' σ' _ (by simp)] at h2
  have := (S.orderEmbOfFin hS).injective h2
  simp at this
  rw [this]

theorem buildPerm_surj {n m : ℕ} (hmn : m ≤ n) (p : Perm n)
    (htail : ∀ i j : Fin n, m ≤ i.val → i < j → p i < p j) :
    ∃ (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m), buildPerm S hS σ = p := by
  classical
  set S := (Finset.univ.filter (fun i : Fin n => i.val < m)).image p with hSdef
  have hS : S.card = m := by
    rw [hSdef, Finset.card_image_of_injective _ p.injective]
    have : (Finset.univ.filter (fun i : Fin n => i.val < m)) = (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hmn) := by
      ext i; simp
      constructor
      · intro h; exact ⟨⟨i.val, h⟩, by ext; simp⟩
      · rintro ⟨a, rfl⟩; simp
    rw [this]; simp
  have hmem : ∀ i : Fin m, p (Fin.castLE hmn i) ∈ S := fun i => by
    rw [hSdef]; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Fin.castLE hmn i, by simp, rfl⟩
  let f : Fin m → Fin m := fun i => (S.orderIsoOfFin hS).symm ⟨p (Fin.castLE hmn i), hmem i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have := (S.orderIsoOfFin hS).symm.injective hij
    simp only [Subtype.mk.injEq] at this
    exact Fin.castLE_injective hmn (p.injective this)
  let σ : Perm m := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨S, hS, σ, ?_⟩
  apply Equiv.ext
  intro i
  rcases Nat.lt_or_ge i.val m with hi | hi
  · rw [buildPerm_lt S hS σ i hi]
    have : σ ⟨i.val, hi⟩ = f ⟨i.val, hi⟩ := rfl
    rw [this, ← Finset.coe_orderIsoOfFin_apply]
    simp only [f, OrderIso.apply_symm_apply]
    rfl
  · have hcomp : (fun k : Fin (n - m) => p ⟨k.val + m, by omega⟩) = Sᶜ.orderEmbOfFin (card_compl_eq S hS) := by
      apply Finset.orderEmbOfFin_unique
      · intro k
        rw [Finset.mem_compl, hSdef]
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro j hj hpj
        have := p.injective hpj
        rw [Fin.ext_iff] at this
        simp at this; omega
      · intro x y hxy
        apply htail
        · simp
        · rw [Fin.lt_def] at hxy ⊢; simp; omega
    rw [buildPerm_ge S hS σ i hi, ← hcomp]
    simp only
    congr 1; ext; simp; omega

open Classical in
theorem card_A {n m d : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter (InA (n := n) d m)).card = n.choose m * increasingAvoidance m d := by
  rw [increasingAvoidance_eq]
  let T := (Finset.powersetCard m (Finset.univ : Finset (Fin n))).sigma
    (fun _ => Finset.univ.filter (fun σ : Perm m => ∀ a, ¬ Ends σ d a))
  have hT : T.card = n.choose m * (Finset.univ.filter (fun σ : Perm m => ∀ a, ¬ Ends σ d a)).card := by
    simp [T, Finset.card_sigma, Finset.sum_const, Finset.card_powersetCard]
  rw [← hT]
  symm
  apply Finset.card_bij (fun x hx => buildPerm x.1
    (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hx).1).2 x.2)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [buildPerm_inA_iff hmn]
    have := (Finset.mem_sigma.1 hx).2
    simpa using this
  · intro x hx y hy hxy
    obtain ⟨h1, h2⟩ := buildPerm_injective hmn _ _ _ _ _ _ hxy
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨S, hS, σ, rfl⟩ := buildPerm_surj hmn p hp.2
    refine ⟨⟨S, σ⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter, Finset.mem_univ]
    exact ⟨hS, (buildPerm_inA_iff hmn S hS σ).1 hp⟩

open Classical in
noncomputable def firstGap {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ((Finset.range (n+1)).filter (fun k => ∀ i : Fin n, i.val < k → i ∈ S)).max'
    ⟨0, by simp⟩

theorem inA_succ_iff {n m d : ℕ} (hm : m < n) (p : Perm n) :
    (InA d m p ∧ InA d (m+1) p) ↔ (InA d m p ∧ ¬ Ends p d ⟨m, hm⟩) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.1 _ (by simp)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha hE => ?_, fun i j hi hij => h1.2 i j (by omega) hij⟩
    rcases Nat.lt_or_ge a.val m with h | h
    · exact h1.1 a h hE
    · have : a = ⟨m, hm⟩ := by ext; simp; omega
      exact h2 (this ▸ hE)

theorem ends_succ_iff {n e : ℕ} (p : Perm n) (j : Fin n) :
    Ends p (e+1) j ↔ ∃ a : Fin n, a < j ∧ Ends p e a ∧ p a < p j := by
  constructor
  · rintro ⟨g, hg, hpg, rfl⟩
    refine ⟨g (Fin.last e).castSucc, hg (Fin.castSucc_lt_last _), ⟨fun i => g i.castSucc,
      hg.comp Fin.strictMono_castSucc, hpg.comp Fin.strictMono_castSucc, rfl⟩,
      hpg (Fin.castSucc_lt_last _)⟩
  · rintro ⟨a, haj, ha, hpa⟩
    exact ends_snoc p a j ha haj hpa

theorem buildPerm_ends_m {n m e : ℕ} (hm : m < n) (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m) :
    Ends (buildPerm S hS σ) (e+1) ⟨m, hm⟩ ↔
      ∃ a : Fin m, Ends σ e a ∧ buildPerm S hS σ (Fin.castLE hm.le a) < buildPerm S hS σ ⟨m, hm⟩ := by
  rw [ends_succ_iff]
  constructor
  · rintro ⟨a, ha, hE, hlt⟩
    have hav : a.val < m := ha
    have e1 : a = Fin.castLE hm.le ⟨a.val, hav⟩ := by ext; simp
    rw [e1] at hE hlt
    exact ⟨_, (ends_castLE hm.le σ _ (buildPerm_ord hm.le S hS σ) _).2 hE, hlt⟩
  · rintro ⟨a, hE, hlt⟩
    exact ⟨Fin.castLE hm.le a, by rw [Fin.lt_def]; simp,
      (ends_castLE hm.le σ _ (buildPerm_ord hm.le S hS σ) _).1 hE, hlt⟩

theorem orderEmb_small {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) (x : ℕ)
    (hx : ∀ i : Fin n, i.val < x → i ∈ S) :
    ∀ t : ℕ, ∀ k : Fin m, k.val = t → t < x → (S.orderEmbOfFin hS k).val = k.val := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro k hkt hk
    set f := S.orderEmbOfFin hS with hfdef
    have hge : k.val ≤ (f k).val := by
      rcases Nat.eq_zero_or_pos k.val with h0 | hpos
      · omega
      · have hk1 : k.val - 1 < m := by omega
        have h1 := ih (k.val - 1) (by omega) ⟨k.val - 1, hk1⟩ rfl (by omega)
        have h2 : f ⟨k.val - 1, hk1⟩ < f k := f.strictMono (by rw [Fin.lt_def]; simp; omega)
        rw [Fin.lt_def] at h2
        simp only at h1
        omega
    have hkn : k.val < n := by have := (f k).isLt; omega
    have hmem : (⟨k.val, hkn⟩ : Fin n) ∈ (S : Set (Fin n)) := hx _ (by simp; omega)
    rw [← Finset.range_orderEmbOfFin S hS] at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [← hfdef] at hj
    rcases lt_trichotomy j.val k.val with hjk | hjk | hjk
    · have := ih j.val (by omega) j rfl (by omega)
      rw [hj] at this; simp at this; omega
    · have : j = k := Fin.ext hjk
      subst this; rw [hj]
    · have h2 : f k < f j := f.strictMono (by rw [Fin.lt_def]; omega)
      rw [hj, Fin.lt_def] at h2
      simp at h2; omega

theorem fin_strictMono_le {m n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f) :
    ∀ t : ℕ, ∀ k : Fin m, k.val = t → k.val ≤ (f k).val := by
  intro t
  induction t with
  | zero => intro k hk; omega
  | succ t ih =>
    intro k hk
    have h1 := ih ⟨t, by omega⟩ rfl
    have h2 : f ⟨t, by omega⟩ < f k := hf (by rw [Fin.lt_def]; simp; omega)
    rw [Fin.lt_def] at h2
    simp only at h1
    omega

theorem orderEmb_lt_iff {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) (x : Fin n)
    (hx : ∀ i : Fin n, i.val < x.val → i ∈ S) (k : Fin m) :
    S.orderEmbOfFin hS k < x ↔ k.val < x.val := by
  constructor
  · intro h
    have := fin_strictMono_le _ (S.orderEmbOfFin hS).strictMono _ k rfl
    rw [Fin.lt_def] at h
    omega
  · intro h
    rw [Fin.lt_def, orderEmb_small S hS x.val hx k.val k rfl h]
    exact h

theorem buildPerm_m_below {n m : ℕ} (hm : m < n) (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m)
    (i : Fin n) (hi : i.val < (buildPerm S hS σ ⟨m, hm⟩).val) : i ∈ S := by
  by_contra hiS
  have hmem : i ∈ ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by simpa using hiS
  rw [← Finset.range_orderEmbOfFin Sᶜ (card_compl_eq S hS)] at hmem
  obtain ⟨j, hj⟩ := hmem
  rw [buildPerm_ge S hS σ _ (by simp)] at hi
  have : (Sᶜ.orderEmbOfFin (card_compl_eq S hS)) ⟨m - m, by omega⟩ ≤
      (Sᶜ.orderEmbOfFin (card_compl_eq S hS)) j :=
    (Sᶜ.orderEmbOfFin (card_compl_eq S hS)).monotone (by rw [Fin.le_def]; simp)
  rw [hj, Fin.le_def] at this
  simp only at hi this
  omega

theorem buildPerm_ends_m' {n m e : ℕ} (hm : m < n) (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m) :
    Ends (buildPerm S hS σ) (e+1) ⟨m, hm⟩ ↔
      ∃ a : Fin m, Ends σ e a ∧ (σ a).val < (buildPerm S hS σ ⟨m, hm⟩).val := by
  rw [buildPerm_ends_m hm]
  apply exists_congr; intro a
  apply and_congr_right; intro _
  rw [buildPerm_lt S hS σ _ (by simp)]
  have : (⟨(Fin.castLE hm.le a).val, by simp⟩ : Fin m) = a := by ext; simp
  rw [this]
  exact orderEmb_lt_iff S hS _ (buildPerm_m_below hm S hS σ) (σ a)

theorem firstGap_eq {n m : ℕ} (hm : m < n) (S : Finset (Fin n)) (hS : S.card = m) (σ : Perm m) :
    firstGap S = (buildPerm S hS σ ⟨m, hm⟩).val := by
  classical
  have hxS : buildPerm S hS σ ⟨m, hm⟩ ∉ S := by
    rw [buildPerm_ge S hS σ _ (by simp)]
    exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ (card_compl_eq S hS) _)
  unfold firstGap
  apply le_antisymm
  · apply Finset.max'_le
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    by_contra hlt
    exact hxS (hk.2 _ (by omega))
  · apply Finset.le_max'
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by have := (buildPerm S hS σ ⟨m, hm⟩).isLt; omega, ?_⟩
    intro i hi
    exact buildPerm_m_below hm S hS σ i hi

open Classical in
theorem card_AA {n m e : ℕ} (hm : m < n) :
    (Finset.univ.filter (fun p : Perm n => InA (e+1) m p ∧ InA (e+1) (m+1) p)).card =
      ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter (fun σ : Perm m => (∀ a, ¬ Ends σ (e+1) a) ∧
          ¬ ∃ a, Ends σ e a ∧ (σ a).val < firstGap S)).card := by
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun x hx => buildPerm x.1
    (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hx).1).2 x.2)
  · intro x hx
    have hS := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hx).1).2
    have h2 := (Finset.mem_sigma.1 hx).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
    rw [inA_succ_iff hm, buildPerm_inA_iff hm.le, buildPerm_ends_m' hm, ← firstGap_eq hm]
    exact h2
  · intro x hx y hy hxy
    obtain ⟨h1, h2⟩ := buildPerm_injective hm.le _ _ _ _ _ _ hxy
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨S, hS, σ, rfl⟩ := buildPerm_surj hm.le p hp.1.2
    refine ⟨⟨S, σ⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter, Finset.mem_univ]
    rw [inA_succ_iff hm, buildPerm_inA_iff hm.le, buildPerm_ends_m' hm, ← firstGap_eq hm] at hp
    exact ⟨hS, hp⟩

open Classical in
theorem avoidanceCount_exact (n e : ℕ) : (avoidanceCount n (e+2) (e+3) : ℤ) =
    (∑ m ∈ Finset.range (n+1), ((n.choose m * increasingAvoidance m (e+1) : ℕ) : ℤ)) -
    ∑ m ∈ Finset.range n, ((∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter (fun σ : Perm m => (∀ a, ¬ Ends σ (e+1) a) ∧
          ¬ ∃ a, Ends σ e a ∧ (σ a).val < firstGap S)).card : ℕ) : ℤ) := by
  rw [avoidanceCount_formula n (e+1)]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    rw [card_A (by simp at hm; omega)]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [card_AA (by simpa using hm)]

theorem firstGap_spec {n : ℕ} (S : Finset (Fin n)) :
    firstGap S ≤ n ∧ (∀ i : Fin n, i.val < firstGap S → i ∈ S) ∧
      (∀ h : firstGap S < n, (⟨firstGap S, h⟩ : Fin n) ∉ S) := by
  classical
  have hmem := Finset.max'_mem ((Finset.range (n+1)).filter (fun k => ∀ i : Fin n, i.val < k → i ∈ S)) ⟨0, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hmem
  refine ⟨by unfold firstGap; convert Nat.lt_succ_iff.mp hmem.1, ?_, ?_⟩
  · intro i hi
    unfold firstGap at hi
    convert hmem.2 i (by convert hi)
  · intro h hS
    have : firstGap S + 1 ∈ ((Finset.range (n+1)).filter (fun k => ∀ i : Fin n, i.val < k → i ∈ S)) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i.val (firstGap S) with h1 | h1
      · unfold firstGap at h1; convert hmem.2 i (by convert h1)
      · have : i = ⟨firstGap S, h⟩ := by ext; simp; omega
        rw [this]; exact hS
    have h2 := Finset.le_max' _ _ this
    have h3 : firstGap S = ((Finset.range (n+1)).filter (fun k => ∀ i : Fin n, i.val < k → i ∈ S)).max' ⟨0, by simp⟩ := by
      unfold firstGap; congr
    omega

theorem firstGap_eq_iff {n : ℕ} (S : Finset (Fin n)) (x : ℕ) (hx : x ≤ n) :
    firstGap S = x ↔ (∀ i : Fin n, i.val < x → i ∈ S) ∧ (∀ h : x < n, (⟨x, h⟩ : Fin n) ∉ S) := by
  obtain ⟨h1, h2, h3⟩ := firstGap_spec S
  constructor
  · rintro rfl
    exact ⟨h2, h3⟩
  · rintro ⟨hb, hn⟩
    rcases lt_trichotomy (firstGap S) x with h | h | h
    · exact absurd (hb ⟨firstGap S, by omega⟩ h) (h3 (by omega))
    · exact h
    · exact absurd (h2 ⟨x, by omega⟩ h) (hn (by omega))

open Classical in
theorem card_firstGap {n m x : ℕ} (hxm : x ≤ m) (hm : m < n) :
    ((Finset.powersetCard m (Finset.univ : Finset (Fin n))).filter (fun S => firstGap S = x)).card =
      (n - 1 - x).choose (m - x) := by
  set a : Fin n := ⟨x, by omega⟩ with ha
  have hU : (Finset.Ioi a).card = n - 1 - x := by simp [Fin.card_Ioi, ha]
  have hL : (Finset.Iio a).card = x := by simp [Fin.card_Iio, ha]
  rw [← hU, ← Finset.card_powersetCard]
  have hdec : ∀ S : Finset (Fin n), firstGap S = x → S.filter (fun i => a < i) ∪ Finset.Iio a = S := by
    intro S hS
    obtain ⟨-, h2, h3⟩ := firstGap_spec S
    rw [hS] at h2 h3
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Iio]
    rcases lt_trichotomy i a with h | h | h
    · simp only [h, and_true, or_true, true_iff]
      exact h2 i (by rw [Fin.lt_def] at h; simpa [ha] using h)
    · subst h
      simp only [lt_irrefl, and_false, or_false, false_iff]
      exact h3 (by omega)
    · simp [h, not_lt.mpr h.le]
  have hdisj : ∀ T : Finset (Fin n), T ⊆ Finset.Ioi a → Disjoint T (Finset.Iio a) := by
    intro T hT
    rw [Finset.disjoint_left]
    intro i hi hi'
    have := Finset.mem_Ioi.mp (hT hi)
    have := Finset.mem_Iio.mp hi'
    exact lt_asymm ‹a < i› this
  apply Finset.card_nbij' (fun S => S.filter (fun i => a < i)) (fun T => T ∪ Finset.Iio a)
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Set.mem_setOf_eq, Finset.mem_coe] at hS ⊢
    refine ⟨fun i hi => Finset.mem_Ioi.mpr (Finset.mem_filter.mp hi).2, ?_⟩
    have h1 := hdec S hS.2
    have h2 := Finset.card_union_of_disjoint (hdisj (S.filter (fun i => a < i))
      (fun i hi => Finset.mem_Ioi.mpr (Finset.mem_filter.mp hi).2))
    rw [h1, hL, hS.1] at h2
    omega
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Set.mem_setOf_eq, Finset.mem_coe] at hT ⊢
    refine ⟨?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (hdisj T hT.1), hT.2, hL]; omega
    · rw [firstGap_eq_iff _ _ (by omega)]
      refine ⟨fun i hi => Finset.mem_union_right _ (Finset.mem_Iio.mpr (by rw [Fin.lt_def]; simpa [ha] using hi)), ?_⟩
      intro h hmem
      rcases Finset.mem_union.mp hmem with h' | h'
      · have := Finset.mem_Ioi.mp (hT.1 h'); simp [ha] at this
      · have := Finset.mem_Iio.mp h'; simp [ha] at this
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Set.mem_setOf_eq, Finset.mem_coe] at hS
    exact hdec S hS.2
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Iio]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h (lt_asymm h')
    · intro h
      exact ⟨Or.inl h, Finset.mem_Ioi.mp (hT.1 h)⟩

theorem firstGap_le_card {n : ℕ} (S : Finset (Fin n)) : firstGap S ≤ S.card := by
  classical
  obtain ⟨h1, h2, -⟩ := firstGap_spec S
  have hsub : (Finset.univ.filter (fun i : Fin n => i.val < firstGap S)) ⊆ S := by
    intro i hi
    exact h2 i (Finset.mem_filter.mp hi).2
  have := Finset.card_le_card hsub
  rw [Fin.card_filter_val_lt] at this
  omega

theorem sum_firstGap {n m : ℕ} (hm : m < n) (f : ℕ → ℕ) :
    ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), f (firstGap S) =
      ∑ x ∈ Finset.range (m+1), (n - 1 - x).choose (m - x) * f x := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := firstGap) (t := Finset.range (m+1))]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2]),
      Finset.sum_const, card_firstGap (by simp at hx; omega) hm, smul_eq_mul]
  · intro S hS
    have := firstGap_le_card S
    rw [(Finset.mem_powersetCard.mp hS).2] at this
    simp; omega

theorem avoidanceCount_grouped (n e : ℕ) : (avoidanceCount n (e+2) (e+3) : ℤ) =
    (∑ m ∈ Finset.range (n+1), ((n.choose m * increasingAvoidance m (e+1) : ℕ) : ℤ)) -
    ∑ m ∈ Finset.range n, ((∑ x ∈ Finset.range (m+1), (n - 1 - x).choose (m - x) * hCount e m x : ℕ) : ℤ) := by
  rw [avoidanceCount_exact n e]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [← sum_firstGap (by simpa using hm) (hCount e m)]
  rfl

theorem increasingAvoidance_pos (n d : ℕ) (hd : 1 ≤ d) : 0 < increasingAvoidance n d := by
  unfold increasingAvoidance
  apply Finset.card_pos.mpr
  refine ⟨Fin.revPerm, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨pos, hpos⟩
  have h01 : (⟨0, by omega⟩ : Fin (d+1)) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  have h1 := hpos h01
  have h2 := pos.strictMono h01
  simp [Fin.revPerm_apply, Fin.rev_lt_rev] at h1

noncomputable def mainBase (e n : ℕ) : ℝ :=
  (increasingAvoidance n (e+1) : ℝ) * ((((e+1:ℕ):ℝ)^2 + 1) / ((e+1:ℕ):ℝ)^2)^n

noncomputable def polyConst (e : ℕ) : ℝ :=
  ((((e+1:ℕ):ℝ)^2) / (((e+1:ℕ):ℝ)^2 + 1)) ^ ((1 - ((e+1:ℕ):ℝ)^2) / 2)

theorem increasingAvoidance_one (m : ℕ) : increasingAvoidance m 1 = 1 := by
  classical
  rw [increasingAvoidance_eq, Finset.card_eq_one]
  refine ⟨Fin.revPerm, ?_⟩
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    have hanti : StrictAnti σ := fun i j hij => by
      by_contra hle
      have hle' : σ i ≤ σ j := not_lt.mp hle
      have hlt : σ i < σ j := lt_of_le_of_ne hle' (σ.injective.ne hij.ne)
      refine h j ⟨![i, j], ?_, ?_, rfl⟩
      · rw [Fin.strictMono_iff_lt_succ]; intro k; fin_cases k; simpa using hij
      · rw [Fin.strictMono_iff_lt_succ]; intro k; fin_cases k; simpa using hlt
    have hmono : StrictMono (fun k => Fin.rev (σ k)) := fun i j hij => Fin.rev_lt_rev.mpr (hanti hij)
    have := hmono.eq_id
    ext k
    have hk := congrFun this k
    simp only [id] at hk
    have : σ k = Fin.rev k := by
      calc σ k = (σ k).rev.rev := (Fin.rev_rev _).symm
        _ = k.rev := by rw [hk]
    simp [this]
  · rintro rfl a ⟨g, hg, hpg, _⟩
    have h1 := hg (show (0 : Fin 2) < 1 from by decide)
    have h2 := hpg (show (0 : Fin 2) < 1 from by decide)
    simp only [Fin.revPerm_apply] at h2
    rw [Fin.rev_lt_rev] at h2
    exact absurd h1 (not_lt.mpr h2.le)

theorem regev_zero : ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun m : ℕ =>
    (increasingAvoidance m (0+1) : ℝ) / (((0+1:ℕ):ℝ)^2)^m * (m:ℝ)^((((0+1:ℕ):ℝ)^2 - 1)/2))
    Filter.atTop (nhds c) := by
  refine ⟨1, one_pos, tendsto_const_nhds.congr (fun m => ?_)⟩
  rw [increasingAvoidance_one]
  norm_num

noncomputable def th {n : ℕ} (y : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons 0 y

noncomputable def QQ {n : ℕ} (t : Fin n → ℝ) : ℝ := (∑ i : Fin (n+1), ∑ j : Fin (n+1), (th t i - th t j)^2/2) / ((n:ℝ)+1)^2

noncomputable def WW {n : ℕ} (t : Fin n → ℝ) : ℝ := ∏ i : Fin (n+1), ∏ j ∈ Finset.Ioi i, (th t i - th t j)^2

noncomputable def Cn (n : ℕ) : ℝ := ∫ t : Fin n → ℝ, WW t * Real.exp (-QQ t)

noncomputable def Dt {n : ℕ} (z : Fin (n+1) → ℂ) (ν : Fin (n+1) → ℕ) (g : Fin (n+1) → ℂ) : ℂ :=
  (Matrix.of fun i a => z i ^ ν a * (if a = Fin.last n then g i else 1)).det

def delt (n : ℕ) : Fin (n+1) → ℕ := fun a => n - a.val

noncomputable def zz {n : ℕ} (y : Fin n → ℝ) : Fin (n+1) → ℂ :=
  Fin.cons 1 (fun j => Complex.exp ((y j : ℂ) * Complex.I))

theorem zz_th {n : ℕ} (y : Fin n → ℝ) (i : Fin (n+1)) : zz y i = Complex.exp ((th y i : ℂ) * Complex.I) := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [zz, th]

theorem th_smul {n : ℕ} (s : ℝ) (y : Fin n → ℝ) (i : Fin (n+1)) : th (s • y) i = s * th y i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [th]

theorem sk_tendsto : Filter.Tendsto (fun k : ℕ => (Real.sqrt ((k+1:ℕ):ℝ))⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · apply Filter.Tendsto.inv_tendsto_atTop
    exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  · apply Filter.Eventually.of_forall
    intro k
    have : 0 < Real.sqrt ((k+1:ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    positivity

theorem sk_sq (k : ℕ) : ((k+1:ℕ):ℝ) = ((Real.sqrt ((k+1:ℕ):ℝ))⁻¹)⁻¹^2 := by
  rw [inv_inv, Real.sq_sqrt (by positivity)]

theorem chord_lim (a b : ℝ) : Filter.Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ) *
    ‖Complex.exp (((Real.sqrt ((k+1:ℕ):ℝ))⁻¹ * a : ℝ) * Complex.I) -
      Complex.exp (((Real.sqrt ((k+1:ℕ):ℝ))⁻¹ * b : ℝ) * Complex.I)‖^2) Filter.atTop (nhds ((a-b)^2)) := by
  have hd : HasDerivAt (fun s : ℝ => Complex.exp (((s * a : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((s * b : ℝ):ℂ) * Complex.I)) (((a - b : ℝ) : ℂ) * Complex.I) 0 := by
    have h1 : ∀ c : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (((s * c : ℝ) : ℂ) * Complex.I)) ((c:ℂ) * Complex.I) 0 := by
      intro c
      have h2 : HasDerivAt (fun s : ℝ => ((s * c : ℝ) : ℂ) * Complex.I) ((c:ℂ) * Complex.I) 0 := by
        have h3 : HasDerivAt (fun s : ℝ => s * c) c 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const c
        exact h3.ofReal_comp.mul_const _
      simpa using h2.cexp
    have e0 : (((a - b : ℝ) : ℂ) * Complex.I) = (a:ℂ) * Complex.I - (b:ℂ) * Complex.I := by push_cast; ring
    rw [e0]
    exact (h1 a).sub (h1 b)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have h := ((hd.comp sk_tendsto).norm).pow 2
  have e : ‖((a - b : ℝ) : ℂ) * Complex.I‖^2 = (a-b)^2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e] at h
  refine h.congr (fun k => ?_)
  conv_rhs => rw [show ((k+1:ℕ):ℝ) * _ = _ from congrArg (· * _) (sk_sq k)]
  simp [mul_pow]

noncomputable def PP {n : ℕ} (y : Fin n → ℝ) : ℝ := ‖∑ i, zz y i‖^2

theorem cos_lim (a : ℝ) : Filter.Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ) *
    (1 - Real.cos ((Real.sqrt ((k+1:ℕ):ℝ))⁻¹ * a))) Filter.atTop (nhds (a^2/2)) := by
  have h := (chord_lim a 0).div_const 2
  rw [sub_zero] at h
  refine h.congr (fun k => ?_)
  rw [mul_div_assoc]
  congr 1
  generalize (Real.sqrt ((k+1:ℕ):ℝ))⁻¹ * a = u
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq u]

theorem PP_eq {n : ℕ} (y : Fin n → ℝ) : PP y = ∑ i, ∑ j, Real.cos (th y i - th y j) := by
  rw [PP, Complex.sq_norm, Complex.normSq_apply]
  simp only [zz_th, Complex.re_sum, Complex.im_sum, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [Real.cos_sub]

theorem PP_lim {n : ℕ} (t : Fin n → ℝ) : Filter.Tendsto (fun k : ℕ =>
    (PP ((Real.sqrt ((k+1:ℕ):ℝ))⁻¹ • t) / ((n:ℝ)+1)^2)^(k+1)) Filter.atTop (nhds (Real.exp (-QQ t))) := by
  have h1 : Filter.Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ) * (PP ((Real.sqrt ((k+1:ℕ):ℝ))⁻¹ • t) / ((n:ℝ)+1)^2 - 1))
      Filter.atTop (nhds (-QQ t)) := by
    have h2 := (tendsto_finsetSum (Finset.univ : Finset (Fin (n+1))) (fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin (n+1))) (fun j _ => cos_lim (th t i - th t j)))).div_const (((n:ℝ)+1)^2)
    have h3 := h2.neg
    refine h3.congr (fun k => ?_)
    rw [PP_eq]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, th_smul, ← mul_sub]
    have : ((n:ℝ)+1) ≠ 0 := by positivity
    simp
    field_simp
    ring
  have h4 := Real.tendsto_one_add_pow_exp_of_tendsto (g := fun k : ℕ => PP ((Real.sqrt (k:ℝ))⁻¹ • t) / ((n:ℝ)+1)^2 - 1)
    (t := -QQ t) ((Filter.tendsto_add_atTop_iff_nat 1).1 h1)
  have h5 := (Filter.tendsto_add_atTop_iff_nat 1).2 h4
  refine h5.congr (fun k => ?_)
  congr 1; ring

def Nn (n : ℕ) : ℕ := ∑ i : Fin (n+1), (Finset.Ioi i).card

def bset (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi

theorem Dt_prod {n : ℕ} (z : Fin (n+1) → ℂ) : Dt z (delt n) 1 = ∏ i, ∏ j ∈ Finset.Ioi i, (z i - z j) := by
  have h := Matrix.det_projVandermonde (fun _ : Fin (n+1) => (1:ℂ)) z
  simp only [one_mul] at h
  rw [← h, Dt]
  congr 1
  ext i a
  simp only [Matrix.of_apply, Matrix.projVandermonde_apply, delt, Pi.one_apply, ite_self, mul_one, one_pow, one_mul]
  congr 1
  simp [Fin.rev]

theorem V_scaled {n : ℕ} (K : ℝ) (y : Fin n → ℝ) : K^(Nn n) * ‖Dt (zz y) (delt n) 1‖^2 =
    ∏ i : Fin (n+1), ∏ j ∈ Finset.Ioi i, (K * ‖zz y i - zz y j‖^2) := by
  rw [Dt_prod, Nn, ← Finset.prod_pow_eq_pow_sum, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]

noncomputable def fk {n : ℕ} (G : (Fin n → ℝ) → ℂ) (k : ℕ) (y : Fin n → ℝ) : ℂ :=
  (bset n).indicator (fun y => G y * (((((k+1:ℕ):ℝ)^(Nn n) * ‖Dt (zz y) (delt n) 1‖^2) * (PP y / ((n:ℝ)+1)^2)^(k+1) : ℝ) : ℂ)) y

theorem fk_lim {n : ℕ} (G : (Fin n → ℝ) → ℂ) (hG : Continuous G) (t : Fin n → ℝ) :
    Filter.Tendsto (fun k : ℕ => fk G k ((Real.sqrt ((k+1:ℕ):ℝ))⁻¹ • t)) Filter.atTop
      (nhds (G 0 * ((WW t * Real.exp (-QQ t) : ℝ) : ℂ))) := by
  have hs : Filter.Tendsto (fun k : ℕ => (Real.sqrt ((k+1:ℕ):ℝ))⁻¹ • t) Filter.atTop (nhds 0) := by
    have := (sk_tendsto.mono_right nhdsWithin_le_nhds).smul_const t
    simpa using this
  have hb : bset n ∈ nhds (0 : Fin n → ℝ) := by
    apply set_pi_mem_nhds Set.finite_univ
    intro i _
    exact Ioc_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos])
  have h1 : Filter.Tendsto (fun k : ℕ => G ((Real.sqrt ((k+1:ℕ):ℝ))⁻¹ • t) *
      (((((k+1:ℕ):ℝ)^(Nn n) * ‖Dt (zz ((Real.sqrt ((k+1:ℕ):ℝ))⁻¹ • t)) (delt n) 1‖^2) *
        (PP ((Real.sqrt ((k+1:ℕ):ℝ))⁻¹ • t) / ((n:ℝ)+1)^2)^(k+1) : ℝ) : ℂ)) Filter.atTop
      (nhds (G 0 * ((WW t * Real.exp (-QQ t) : ℝ) : ℂ))) := by
    apply Filter.Tendsto.mul
    · exact (hG.tendsto 0).comp hs
    · apply (Complex.continuous_ofReal.tendsto _).comp
      apply Filter.Tendsto.mul _ (PP_lim t)
      simp only [V_scaled]
      apply tendsto_finsetProd; intro i _
      apply tendsto_finsetProd; intro j _
      simp only [zz_th, th_smul]
      exact chord_lim _ _
  refine h1.congr' ?_
  filter_upwards [hs hb] with k hk
  have hk' : (Real.sqrt ((k+1:ℕ):ℝ))⁻¹ • t ∈ bset n := hk
  rw [fk, Set.indicator_of_mem hk']

theorem gauss_int {n : ℕ} (b : ℝ) (hb : 0 < b) : MeasureTheory.Integrable (fun t : Fin n → ℝ => Real.exp (-(b * ∑ j, (t j)^2))) := by
  have h := MeasureTheory.Integrable.fintype_prod (ι := Fin n) (f := fun _ (x:ℝ) => Real.exp (-b * x^2))
    (μ := fun _ => MeasureTheory.volume) (fun _ => integrable_exp_neg_mul_sq hb)
  rw [← MeasureTheory.volume_pi] at h
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem chord (a b : ℝ) : ‖Complex.exp ((a:ℂ) * Complex.I) - Complex.exp ((b:ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  have e : Complex.exp ((a:ℂ) * Complex.I) - Complex.exp ((b:ℂ) * Complex.I) =
      Complex.exp ((b:ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa using h

theorem cos_bd (y : ℝ) (h : |y| ≤ Real.pi) : 2/Real.pi^2 * y^2 ≤ 1 - Real.cos y := by
  have h1 := Real.mul_le_sin (x := |y|/2) (by positivity) (by linarith)
  have h2 : Real.cos y = 1 - 2 * Real.sin (|y|/2)^2 := by
    rw [← Real.cos_abs y]
    have := Real.cos_two_mul' (|y|/2)
    have h3 := Real.sin_sq_add_cos_sq (|y|/2)
    rw [show 2 * (|y|/2) = |y| by ring] at this
    linarith
  have hp := Real.pi_pos
  have h3 : (2/Real.pi * (|y|/2))^2 ≤ Real.sin (|y|/2)^2 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 : (2/Real.pi * (|y|/2))^2 = y^2/Real.pi^2 := by
    rw [mul_pow, div_pow, div_pow, sq_abs]; ring
  rw [h4] at h3
  rw [h2]
  have : 2/Real.pi^2 * y^2 = 2 * (y^2/Real.pi^2) := by ring
  linarith

theorem PP_bd {n : ℕ} (y : Fin n → ℝ) (h : ∀ j, |y j| ≤ Real.pi) :
    PP y ≤ ((n:ℝ)+1)^2 - 2/Real.pi^2 * ∑ j, (y j)^2 := by
  have h1 : ((n:ℝ)+1)^2 - PP y = ∑ i : Fin (n+1), ∑ j : Fin (n+1), (1 - Real.cos (th y i - th y j)) := by
    rw [PP_eq]; simp only [Finset.sum_sub_distrib]; simp; ring
  have h2 : ∑ j : Fin (n+1), (1 - Real.cos (th y 0 - th y j)) ≤ ((n:ℝ)+1)^2 - PP y := by
    rw [h1]
    exact Finset.single_le_sum (f := fun i => ∑ j : Fin (n+1), (1 - Real.cos (th y i - th y j)))
      (fun i _ => Finset.sum_nonneg (fun j _ => by linarith [Real.cos_le_one (th y i - th y j)])) (Finset.mem_univ 0)
  rw [Fin.sum_univ_succ] at h2
  simp only [th, Fin.cons_zero, Fin.cons_succ, sub_self, Real.cos_zero, zero_sub, Real.cos_neg, zero_add] at h2
  have h3 : 2/Real.pi^2 * ∑ j, (y j)^2 ≤ ∑ j, (1 - Real.cos (y j)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ => cos_bd _ (h j))
  linarith

theorem th_sq_le {n : ℕ} (y : Fin n → ℝ) (i : Fin (n+1)) : (th y i)^2 ≤ ∑ j, (y j)^2 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [th, Fin.cons_zero]; simpa using Finset.sum_nonneg (fun j _ => sq_nonneg (y j))
  · simp only [th, Fin.cons_succ]
    exact Finset.single_le_sum (f := fun j => (y j)^2) (fun j _ => sq_nonneg (y j)) (Finset.mem_univ j)

theorem WW_le {n : ℕ} (t : Fin n → ℝ) : WW t ≤ (4 * ∑ j, (t j)^2)^(Nn n) := by
  rw [WW, Nn, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod (fun i _ => Finset.prod_nonneg (fun j _ => sq_nonneg _))
  intro i _
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod (fun j _ => sq_nonneg _)
  intro j _
  have h1 := th_sq_le t i; have h2 := th_sq_le t j
  nlinarith [sq_nonneg (th t i + th t j)]

theorem poly_exp (b : ℝ) (hb : 0 < b) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℝ, 0 ≤ S →
    (4 * S)^N * Real.exp (-(b * S)) ≤ C * Real.exp (-(b/2 * S)) := by
  refine ⟨(8/b)^N * N.factorial, by positivity, fun S hS => ?_⟩
  have h := Real.pow_div_factorial_le_exp (b/2*S) (by positivity) N
  rw [div_le_iff₀ (by positivity)] at h
  have e1 : (4*S)^N = (8/b)^N * (b/2*S)^N := by
    rw [← mul_pow]; congr 1; field_simp; ring
  have e2 : Real.exp (-(b * S)) = Real.exp (-(b/2*S)) * Real.exp (-(b/2*S)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (b/2*S) * Real.exp (-(b/2*S)) = 1 := by rw [← Real.exp_add]; simp
  rw [e1, e2]
  calc (8/b)^N * (b/2*S)^N * (Real.exp (-(b/2*S)) * Real.exp (-(b/2*S)))
      ≤ (8/b)^N * (Real.exp (b/2*S) * N.factorial) * (Real.exp (-(b/2*S)) * Real.exp (-(b/2*S))) := by gcongr
    _ = (8/b)^N * N.factorial * Real.exp (-(b/2*S)) * (Real.exp (b/2*S) * Real.exp (-(b/2*S))) := by ring
    _ = _ := by rw [e3, mul_one]

theorem fk_bound {n : ℕ} (G : (Fin n → ℝ) → ℂ) (hG : Continuous G) : ∃ C b : ℝ, 0 < b ∧
    ∀ (k : ℕ) (t : Fin n → ℝ), ‖fk G k ((Real.sqrt ((k+1:ℕ):ℝ))⁻¹ • t)‖ ≤ C * Real.exp (-(b * ∑ j, (t j)^2)) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  set c : ℝ := 2/Real.pi^2/((n:ℝ)+1)^2 with hc
  have hc0 : 0 < c := by have := Real.pi_pos; positivity
  obtain ⟨C, hC, hCC⟩ := poly_exp c hc0 (Nn n)
  refine ⟨max B 0 * C, c/2, by positivity, fun k t => ?_⟩
  set s : ℝ := (Real.sqrt ((k+1:ℕ):ℝ))⁻¹ with hs
  have hs2 : ((k+1:ℕ):ℝ) * s^2 = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt (by positivity)]; apply mul_inv_cancel₀; positivity
  have hS : 0 ≤ ∑ j, (t j)^2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  by_cases hy : s • t ∈ bset n
  · rw [fk, Set.indicator_of_mem hy, norm_mul, Complex.norm_real]
    have hyy : ∀ j, (s • t) j ∈ Set.Ioc (-Real.pi) Real.pi := fun j => hy j (Set.mem_univ j)
    have h1 : ‖G (s • t)‖ ≤ max B 0 := (hB _ (fun j _ => Set.Ioc_subset_Icc_self (hyy j))).trans (le_max_left _ _)
    have h2 : ((k+1:ℕ):ℝ)^(Nn n) * ‖Dt (zz (s • t)) (delt n) 1‖^2 ≤ (4 * ∑ j, (t j)^2)^(Nn n) := by
      refine le_trans ?_ (WW_le t)
      rw [V_scaled, WW]
      refine Finset.prod_le_prod (fun i _ => Finset.prod_nonneg (fun j _ => by positivity)) (fun i _ => ?_)
      refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
      have h3 : ‖zz (s•t) i - zz (s•t) j‖ ≤ |s * th t i - s * th t j| := by
        rw [zz_th, zz_th, th_smul, th_smul]; exact chord _ _
      calc ((k+1:ℕ):ℝ) * ‖zz (s•t) i - zz (s•t) j‖^2 ≤ ((k+1:ℕ):ℝ) * |s * th t i - s * th t j|^2 := by gcongr
        _ = (((k+1:ℕ):ℝ) * s^2) * (th t i - th t j)^2 := by rw [sq_abs]; ring
        _ = _ := by rw [hs2, one_mul]
    have h4 : (PP (s•t) / ((n:ℝ)+1)^2)^(k+1) ≤ Real.exp (-(c * ∑ j, (t j)^2)) := by
      have h5 := PP_bd (s•t) (fun j => abs_le.2 ⟨(hyy j).1.le, (hyy j).2⟩)
      have h6 : PP (s•t) / ((n:ℝ)+1)^2 ≤ Real.exp (-(c * s^2 * ∑ j, (t j)^2)) := by
        have h7 : ∑ j, ((s•t) j)^2 = s^2 * ∑ j, (t j)^2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by simp [mul_pow])
        rw [h7] at h5
        have h8 := Real.add_one_le_exp (-(c * s^2 * ∑ j, (t j)^2))
        refine le_trans ?_ h8
        rw [div_le_iff₀ (by positivity)]
        refine h5.trans (le_of_eq ?_)
        rw [hc]
        have : ((n:ℝ)+1) ≠ 0 := by positivity
        have := Real.pi_pos.ne'
        field_simp; ring
      refine (pow_le_pow_left₀ (by unfold PP; positivity) h6 (k+1)).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      congr 1
      linear_combination (-(c * ∑ j, (t j)^2)) * hs2
    have h9 : 0 ≤ (PP (s•t) / ((n:ℝ)+1)^2)^(k+1) := by unfold PP; positivity
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ max B 0 * ((4 * ∑ j, (t j)^2)^(Nn n) * Real.exp (-(c * ∑ j, (t j)^2))) := by gcongr
      _ ≤ max B 0 * (C * Real.exp (-(c/2 * ∑ j, (t j)^2))) :=
          mul_le_mul_of_nonneg_left (hCC _ hS) (le_max_right _ _)
      _ = _ := by ring
  · rw [fk, Set.indicator_of_notMem hy, norm_zero]; positivity

theorem th_cont {n : ℕ} (i : Fin (n+1)) : Continuous (fun y : Fin n → ℝ => th y i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [th, Fin.cons_zero]; exact continuous_const
  · simp only [th, Fin.cons_succ]; fun_prop

theorem WW_cont {n : ℕ} : Continuous (fun t : Fin n → ℝ => WW t * Real.exp (-QQ t)) := by
  apply Continuous.mul
  · unfold WW
    exact continuous_finsetProd _ (fun i _ => continuous_finsetProd _ (fun j _ => ((th_cont i).sub (th_cont j)).pow 2))
  · apply Real.continuous_exp.comp
    apply Continuous.neg
    unfold QQ
    apply Continuous.div_const
    exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => (((th_cont i).sub (th_cont j)).pow 2).div_const _))

open MeasureTheory in
theorem Cn_pos (n : ℕ) : 0 < Cn n := by
  obtain ⟨C, b, hb, hbd⟩ := fk_bound (n := n) (fun _ => 1) continuous_const
  have hW : ∀ t : Fin n → ℝ, 0 ≤ WW t := fun t => Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => sq_nonneg _))
  have hi : Integrable (fun t : Fin n → ℝ => WW t * Real.exp (-QQ t)) := by
    refine Integrable.mono' ((gauss_int b hb).const_mul C) WW_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have h := le_of_tendsto (fk_lim (fun _ => 1) continuous_const t).norm (Filter.Eventually.of_forall (fun k => hbd k t))
    rw [one_mul, Complex.norm_real] at h
    exact h
  refine integral_pos_of_integrable_nonneg_nonzero (x := fun j : Fin n => (j.val:ℝ)+1) WW_cont hi
    (fun t => mul_nonneg (hW t) (Real.exp_pos _).le) ?_
  have ht : ∀ i : Fin (n+1), th (fun j : Fin n => (j.val:ℝ)+1) i = i.val := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [th]
  apply mul_ne_zero _ (Real.exp_pos _).ne'
  rw [WW]
  refine Finset.prod_ne_zero_iff.2 (fun i _ => Finset.prod_ne_zero_iff.2 (fun j hj => ?_))
  rw [ht, ht]
  apply pow_ne_zero
  rw [sub_ne_zero]
  have := Finset.mem_Ioi.1 hj
  rw [Fin.lt_def] at this
  exact_mod_cast this.ne

noncomputable def KK (n : ℕ) : ℝ := ((n+1).factorial : ℝ) * (2 * Real.pi)^n

theorem KK_pos (n : ℕ) : 0 < KK n := by have := Real.pi_pos; unfold KK; positivity

theorem hCount_zero (e m : ℕ) : hCount e m 0 = increasingAvoidance m (e+1) := by
  classical
  rw [increasingAvoidance_eq]
  unfold hCount
  congr 1
  apply Finset.filter_congr
  intro σ _
  simp

noncomputable def AA (n k : ℕ) : ℝ := Real.sqrt ((k+1:ℕ):ℝ)^n * ((k+1:ℕ):ℝ)^(Nn n) / (((n:ℝ)+1)^2)^(k+1)

/-- Conjectured (numerically verified) limit: L(x) = P(Bin(x, 1/D) ≤ D-1), D = e+1. -/
noncomputable def limL (e x : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (e+1), (x.choose j : ℝ) * (1/((e+1:ℕ):ℝ))^j * (1 - 1/((e+1:ℕ):ℝ))^(x-j)

open MeasureTheory in
noncomputable def bx (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi))

theorem bset_meas (n : ℕ) : MeasurableSet (bset n) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

theorem zz_cont {n : ℕ} (i : Fin (n+1)) : Continuous (fun y : Fin n → ℝ => zz y i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [zz, Fin.cons_zero]; exact continuous_const
  · simp only [zz, Fin.cons_succ]; fun_prop

theorem PP_cont {n : ℕ} : Continuous (fun y : Fin n → ℝ => PP y) := by
  unfold PP
  exact ((continuous_finsetSum _ (fun i _ => zz_cont i)).norm).pow 2

theorem V_cont {n : ℕ} : Continuous (fun y : Fin n → ℝ => Dt (zz y) (delt n) 1) := by
  simp only [Dt_prod]
  exact continuous_finsetProd _ (fun i _ => continuous_finsetProd _ (fun j _ => (zz_cont i).sub (zz_cont j)))

theorem fk_meas {n : ℕ} (G : (Fin n → ℝ) → ℂ) (hG : Continuous G) (k : ℕ) : Measurable (fk G k) := by
  apply Measurable.indicator _ (bset_meas n)
  apply Continuous.measurable
  apply hG.mul
  apply Complex.continuous_ofReal.comp
  exact (continuous_const.mul (V_cont.norm.pow 2)).mul ((PP_cont.div_const _).pow _)

open MeasureTheory in
theorem lap0 {n : ℕ} (G : (Fin n → ℝ) → ℂ) (hG : Continuous G) :
    Filter.Tendsto (fun k : ℕ => ∫ t, fk G k ((Real.sqrt ((k+1:ℕ):ℝ))⁻¹ • t)) Filter.atTop
      (nhds (G 0 * (Cn n : ℂ))) := by
  obtain ⟨C, b, hb, hbd⟩ := fk_bound G hG
  have h := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun (k : ℕ) t => fk G k ((Real.sqrt ((k+1:ℕ):ℝ))⁻¹ • t))
    (f := fun t => G 0 * ((WW t * Real.exp (-QQ t) : ℝ) : ℂ))
    (fun t => C * Real.exp (-(b * ∑ j, (t j)^2)))
    (fun k => ((fk_meas G hG k).comp (measurable_const_smul _)).aestronglyMeasurable)
    ((gauss_int b hb).const_mul C)
    (fun k => Filter.Eventually.of_forall (hbd k))
    (Filter.Eventually.of_forall (fk_lim G hG))
  have e : ((Cn n : ℝ) : ℂ) = ∫ t : Fin n → ℝ, ((WW t * Real.exp (-QQ t) : ℝ) : ℂ) := by
    rw [Cn]; exact integral_ofReal.symm
  rw [integral_const_mul, ← e] at h
  exact h

open MeasureTheory in
theorem lap {n : ℕ} (G : (Fin n → ℝ) → ℂ) (hG : Continuous G) :
    Filter.Tendsto (fun k : ℕ => ((Real.sqrt ((k+1:ℕ):ℝ)^n * ((k+1:ℕ):ℝ)^(Nn n) / (((n:ℝ)+1)^2)^(k+1) : ℝ) : ℂ) *
      ∫ y, G y * ((‖Dt (zz y) (delt n) 1‖^2 * PP y^(k+1) : ℝ) : ℂ) ∂(bx n)) Filter.atTop
      (nhds (G 0 * (Cn n : ℂ))) := by
  refine (lap0 G hG).congr (fun k => ?_)
  have h1 := Measure.integral_comp_smul (volume : Measure (Fin n → ℝ)) (fk G k) (Real.sqrt ((k+1:ℕ):ℝ))⁻¹
  rw [h1]
  have hbx : bx n = (volume : Measure (Fin n → ℝ)).restrict (bset n) := by
    rw [bx, bset, volume_pi, Measure.restrict_pi_pi]
  have h2 : ∫ y, fk G k y = ((((k+1:ℕ):ℝ)^(Nn n) / (((n:ℝ)+1)^2)^(k+1) : ℝ) : ℂ) *
      ∫ y, G y * ((‖Dt (zz y) (delt n) 1‖^2 * PP y^(k+1) : ℝ) : ℂ) ∂(bx n) := by
    unfold fk
    rw [integral_indicator (bset_meas n), ← hbx, ← integral_const_mul]
    congr 1; funext y
    push_cast
    rw [div_pow]; ring
  rw [h2, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  simp only [Module.finrank_fin_fun, inv_pow, inv_inv]
  rw [abs_of_nonneg (by positivity)]; ring

/-- Newton-basis coefficients -/
noncomputable def cN (z : ℕ → ℂ) (p : ℂ) : ℕ → ℕ → ℂ
  | 0, a => if a = 0 then 1 else 0
  | x+1, 0 => (p - z 0) * cN z p x 0
  | x+1, a+1 => (p - z (a+1)) * cN z p x (a+1) - cN z p x a

noncomputable def tauN (n x : ℕ) (z : ℕ → ℂ) (p : ℂ) : ℂ :=
  ∑ a ∈ Finset.range (n+1), cN z p x a * ∏ i ∈ Finset.range a, (- z i)

noncomputable def zn {n : ℕ} (y : Fin n → ℝ) : ℕ → ℂ := fun i => if h : i < n+1 then zz y ⟨i, h⟩ else 1

noncomputable def GG (n x : ℕ) (y : Fin n → ℝ) : ℂ :=
  tauN n x (zn y) (∑ i, zz y i) * ((starRingEnd ℂ) (∑ i, zz y i))^x

theorem cN_cont {Y : Type*} [TopologicalSpace Y] (z : Y → ℕ → ℂ) (p : Y → ℂ) (hz : ∀ i, Continuous (fun y => z y i))
    (hp : Continuous p) (x : ℕ) : ∀ a, Continuous (fun y => cN (z y) (p y) x a) := by
  induction x with
  | zero => intro a; simp only [cN]; exact continuous_const
  | succ x ih =>
    intro a
    cases a with
    | zero => simp only [cN]; exact (hp.sub (hz 0)).mul (ih 0)
    | succ a => simp only [cN]; exact ((hp.sub (hz _)).mul (ih _)).sub (ih a)

theorem pp_cont {n : ℕ} : Continuous (fun y : Fin n → ℝ => ∑ i, zz y i) :=
  continuous_finsetSum _ (fun i _ => zz_cont i)

theorem GG_cont (n x : ℕ) : Continuous (GG n x) := by
  have hz : ∀ i, Continuous (fun y : Fin n → ℝ => zn y i) := by
    intro i
    unfold zn
    by_cases h : i < n+1
    · simp only [h, dif_pos]; exact zz_cont _
    · simp only [h, dif_neg, not_false_eq_true]; exact continuous_const
  unfold GG tauN
  apply Continuous.mul
  · exact continuous_finsetSum _ (fun a _ => (cN_cont zn _ hz pp_cont x a).mul
      (continuous_finsetProd _ (fun i _ => (hz i).neg)))
  · exact (Complex.continuous_conj.comp pp_cont).pow x

def nuW (n : ℕ) (u : List ℕ) : Fin (n+1) → ℕ := fun a => u.count a.val + (n - a.val)

theorem tau_poly {n : ℕ} (z : Fin (n+1) → ℂ) (q : Polynomial ℂ) (hq : q.natDegree < n+1) :
    Dt z (delt n) (fun i => q.eval (z i)) = q.eval 0 * Dt z (delt n) 1 := by
  have h := Matrix.det_updateCol_sum (Matrix.of fun i a => z i ^ delt n a * (if a = Fin.last n then (1 : Fin (n+1) → ℂ) i else 1))
    (Fin.last n) (fun a => q.coeff (n - a.val))
  rw [smul_eq_mul] at h
  have h0 : q.coeff (n - (Fin.last n).val) = q.eval 0 := by simp [Polynomial.coeff_zero_eq_eval_zero]
  rw [h0] at h
  rw [Dt, Dt, ← h]
  congr 1
  ext i a
  by_cases ha : a = Fin.last n
  · subst ha
    simp only [Matrix.updateCol_self, Matrix.of_apply, delt, if_true]
    rw [Polynomial.eval_eq_sum_range' hq, Finset.sum_range, ← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul]
    apply Finset.sum_congr rfl
    intro j _
    have : (Fin.revPerm j).val = n - j.val := by simp [Fin.rev]
    rw [this]; simp
  · simp [Matrix.updateCol_ne ha, ha]

theorem cN_sum (z : ℕ → ℂ) (p w : ℂ) (x n : ℕ) (hw : ∏ i ∈ Finset.range (n+1), (w - z i) = 0) :
    ∑ a ∈ Finset.range (n+1), cN z p x a * ∏ i ∈ Finset.range a, (w - z i) = (p - w)^x := by
  induction x with
  | zero => rw [Finset.sum_range_succ']; simp [cN]
  | succ x ih =>
    have h1 : ∀ N, ∑ a ∈ Finset.range (N+1), cN z p (x+1) a * ∏ i ∈ Finset.range a, (w - z i) =
        (p - w) * (∑ a ∈ Finset.range (N+1), cN z p x a * ∏ i ∈ Finset.range a, (w - z i)) +
         cN z p x N * ∏ i ∈ Finset.range (N+1), (w - z i) := by
      intro N
      induction N with
      | zero => simp [cN]; ring
      | succ N ihN =>
        rw [Finset.sum_range_succ, ihN, Finset.sum_range_succ _ (N+1)]
        rw [Finset.prod_range_succ _ (N+1), Finset.prod_range_succ _ N]
        simp only [cN]; ring
    rw [h1, ih, hw]; ring

theorem tau_spec {n : ℕ} (x : ℕ) (z : ℕ → ℂ) (p : ℂ) :
    Dt (fun i : Fin (n+1) => z i.val) (delt n) (fun i => (p - z i.val)^x) =
      tauN n x z p * Dt (fun i : Fin (n+1) => z i.val) (delt n) 1 := by
  have h := tau_poly (fun i : Fin (n+1) => z i.val) (∑ a ∈ Finset.range (n+1),
    Polynomial.C (cN z p x a) * ∏ i ∈ Finset.range a, (Polynomial.X - Polynomial.C (z i))) (by
      apply Nat.lt_succ_of_le
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro a ha
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simp at ha ⊢; omega)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, zero_sub] at h
  rw [tauN, ← h]
  congr 1
  funext i
  rw [cN_sum]
  exact Finset.prod_eq_zero (Finset.mem_range.2 i.isLt) (sub_self _)

def LatW : List ℕ → Prop
  | [] => True
  | a::r => LatW r ∧ (a = 0 ∨ r.count a < r.count (a-1))

open Classical in
noncomputable def ext1 (A : Finset (List ℕ)) (D : ℕ) : Finset (List ℕ) :=
  ((A ×ˢ Finset.range D).image (fun p => p.2::p.1)).filter LatW

noncomputable def UX (n x : ℕ) : ℕ → Finset (List ℕ)
  | 0 => Nat.rec {[]} (fun _ A => ext1 A n) x
  | k+1 => ext1 (UX n x k) (n+1)

theorem mem_ext1 (A : Finset (List ℕ)) (D : ℕ) (w : List ℕ) : w ∈ ext1 A D ↔
    LatW w ∧ ∃ b u, w = b::u ∧ u ∈ A ∧ b < D := by
  simp only [ext1, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨⟨u, b, ⟨h1, h2⟩, rfl⟩, h⟩; exact ⟨h, b, u, rfl, h1, h2⟩
  · rintro ⟨h, b, u, rfl, h1, h2⟩; exact ⟨⟨u, b, ⟨h1, h2⟩, rfl⟩, h⟩

theorem mem_UX0 (n : ℕ) : ∀ (x : ℕ) (w : List ℕ), w ∈ UX n x 0 ↔ LatW w ∧ w.length = x ∧ ∀ b ∈ w, b < n := by
  intro x
  induction x with
  | zero =>
    intro w
    have h0 : UX n 0 0 = {[]} := rfl
    rw [h0, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp [LatW]
    · exact fun h => h.2.1
  | succ x ih =>
    intro w
    have : UX n (x+1) 0 = ext1 (UX n x 0) n := rfl
    rw [this, mem_ext1]
    constructor
    · rintro ⟨h, b, u, rfl, h1, h2⟩
      have := (ih u).1 h1
      refine ⟨h, by simp [this.2.1], ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h2
      · exact this.2.2 c hc
    · rintro ⟨h, h1, h2⟩
      cases w with
      | nil => simp at h1
      | cons b u => exact ⟨h, b, u, rfl, (ih u).2 ⟨h.1, by simpa using h1, fun c hc => h2 c (by simp [hc])⟩, h2 b (by simp)⟩

theorem mem_UX (n x : ℕ) : ∀ (k : ℕ) (w : List ℕ), w ∈ UX n x k ↔ LatW w ∧ w.length = k + x ∧
    (∀ b ∈ w, b < n+1) ∧ ∀ b ∈ w.drop k, b < n := by
  intro k
  induction k with
  | zero =>
    intro w; rw [mem_UX0]
    simp only [Nat.zero_add, List.drop_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun b hb => (h3 b hb).trans (Nat.lt_succ_self n), h3⟩
    · rintro ⟨h1, h2, _, h3⟩; exact ⟨h1, h2, h3⟩
  | succ k ih =>
    intro w
    rw [UX, mem_ext1]
    constructor
    · rintro ⟨h, b, u, rfl, h1, h2⟩
      have := (ih u).1 h1
      refine ⟨h, by simp [this.2.1]; omega, ?_, by simpa using this.2.2.2⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h2
      · exact this.2.2.1 c hc
    · rintro ⟨h, h1, h2, h3⟩
      cases w with
      | nil => simp at h1; omega
      | cons b u =>
        exact ⟨h, b, u, rfl, (ih u).2 ⟨h.1, by simp at h1; omega, fun c hc => h2 c (by simp [hc]), by simpa using h3⟩, h2 b (by simp)⟩

theorem Dt_expand {n : ℕ} (z : Fin (n+1) → ℂ) (ν : Fin (n+1) → ℕ) (g : Fin (n+1) → ℂ) :
    Dt z ν g = ∑ σ : Equiv.Perm (Fin (n+1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((∏ a, z (σ a) ^ ν a) * g (σ (Fin.last n))) := by
  rw [Dt, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  simp only [Matrix.of_apply, Finset.prod_mul_distrib]
  congr 1
  simp

theorem Dt_single {n : ℕ} (z : Fin (n+1) → ℂ) (ν : Fin (n+1) → ℕ) (g : Fin (n+1) → ℂ) (a : Fin (n+1)) :
    Dt z (ν + Pi.single a 1) g = ∑ σ : Equiv.Perm (Fin (n+1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((∏ a, z (σ a) ^ ν a) * g (σ (Fin.last n)) * z (σ a)) := by
  rw [Dt_expand]
  apply Finset.sum_congr rfl
  intro σ _
  have : (∏ b, z (σ b) ^ ((ν + Pi.single a 1 : Fin (n+1) → ℕ) b)) = (∏ b, z (σ b) ^ ν b) * z (σ a) := by
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [this]; ring

theorem pieri {n : ℕ} (z : Fin (n+1) → ℂ) (ν : Fin (n+1) → ℕ) (g : Fin (n+1) → ℂ) :
    ∑ a, Dt z (ν + Pi.single a 1) g = Dt z ν g * ∑ i, z i := by
  simp only [Dt_single]
  rw [Finset.sum_comm, Dt_expand, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum, ← Finset.mul_sum, Equiv.sum_comp σ z]; ring

theorem Dt_zero {n : ℕ} (z : Fin (n+1) → ℂ) (ν : Fin (n+1) → ℕ) (g : Fin (n+1) → ℂ) (a b : Fin (n+1))
    (hab : a ≠ b) (h : ν a = ν b) (hg : (a ≠ Fin.last n ∧ b ≠ Fin.last n) ∨ g = 1) : Dt z ν g = 0 := by
  rw [Dt]
  apply Matrix.det_zero_of_column_eq hab
  intro i
  rcases hg with hg | hg
  · simp [hg.1, hg.2, h]
  · simp [hg, h]

theorem nuW_cons (n : ℕ) (u : List ℕ) (b : Fin (n+1)) : nuW n (b.val::u) = nuW n u + Pi.single b 1 := by
  funext a
  simp only [nuW, Pi.add_apply, List.count_cons, beq_iff_eq, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> omega

theorem sum_ext1 (A : Finset (List ℕ)) (D : ℕ) (F : List ℕ → ℂ)
    (h0 : ∀ u ∈ A, ∀ b < D, ¬ LatW (b::u) → F (b::u) = 0) :
    ∑ w ∈ ext1 A D, F w = ∑ u ∈ A, ∑ b : Fin D, F (b.val::u) := by
  classical
  rw [ext1, Finset.sum_filter_of_ne, Finset.sum_image, Finset.sum_product]
  · apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_range]
  · rintro ⟨u, b⟩ _ ⟨u', b'⟩ _ h
    simp at h; simp [h]
  · intro w hw hF
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists] at hw
    obtain ⟨u, b, ⟨h1, h2⟩, rfl⟩ := hw
    by_contra h
    exact hF (h0 u h1 b h2 h)

theorem count_cons' (a i : ℕ) (r : List ℕ) : (a::r).count i = r.count i + if i = a then 1 else 0 := by
  rw [List.count_cons]
  by_cases h : a = i
  · simp [h]
  · simp [h, Ne.symm h]

theorem latW_anti : ∀ (r : List ℕ), LatW r → ∀ i, r.count (i+1) ≤ r.count i := by
  intro r
  induction r with
  | nil => intro _ i; simp
  | cons a r ih =>
    rintro ⟨h1, h2⟩ i
    have h3 := ih h1 i
    rw [count_cons', count_cons']
    rcases h2 with h2 | h2
    · rw [if_neg (by omega : ¬ i+1 = a)]; omega
    · by_cases h : a = i+1
      · subst h; simp at h2 ⊢; omega
      · rw [if_neg (by omega : ¬ i+1 = a)]; omega

theorem nu_bad (n : ℕ) (u : List ℕ) (hu : LatW u) (b : ℕ) (hb : b < n+1) (h : ¬ LatW (b::u)) :
    0 < b ∧ nuW n (b::u) ⟨b-1, by omega⟩ = nuW n (b::u) ⟨b, hb⟩ := by
  simp only [LatW, hu, true_and, not_or, not_lt] at h
  refine ⟨by omega, ?_⟩
  have h1 := latW_anti u hu (b-1)
  rw [show b - 1 + 1 = b by omega] at h1
  simp only [nuW]
  rw [count_cons', count_cons', if_neg (by omega), if_pos rfl]; omega

theorem pieri' {n : ℕ} (z : Fin (n+1) → ℂ) (ν : Fin (n+1) → ℕ) (g : Fin (n+1) → ℂ) :
    ∑ a : Fin n, Dt z (ν + Pi.single a.castSucc 1) g = Dt z ν (fun i => g i * (∑ j, z j - z i)) := by
  simp only [Dt_single]
  rw [Finset.sum_comm, Dt_expand]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have := Equiv.sum_comp σ z
  rw [Fin.sum_univ_castSucc] at this
  rw [← this]; ring

theorem UX0_sum {n : ℕ} (z : Fin (n+1) → ℂ) : ∀ (x : ℕ) (g : Fin (n+1) → ℂ),
    ∑ u ∈ UX n x 0, Dt z (nuW n u) g = Dt z (delt n) (fun i => g i * (∑ j, z j - z i)^x) := by
  intro x
  induction x with
  | zero =>
    intro g
    have : nuW n [] = delt n := by funext a; simp [nuW, delt]
    have h0 : UX n 0 0 = {[]} := rfl
    rw [h0]
    simp [this]
  | succ x ih =>
    intro g
    have : UX n (x+1) 0 = ext1 (UX n x 0) n := rfl
    rw [this, sum_ext1]
    · have h1 : ∀ u, ∑ b : Fin n, Dt z (nuW n (b.val::u)) g = Dt z (nuW n u) (fun i => g i * (∑ j, z j - z i)) := by
        intro u
        rw [← pieri']
        apply Finset.sum_congr rfl
        intro b _
        rw [← nuW_cons]; rfl
      simp only [h1]
      rw [ih]
      congr 1; funext i; ring
    · intro u hu b hb h
      obtain ⟨h0, h1⟩ := nu_bad n u ((mem_UX0 n x u).1 hu).1 b (by omega) h
      refine Dt_zero z _ g _ _ ?_ h1 (Or.inl ⟨?_, ?_⟩)
      · simp [Fin.ext_iff]; omega
      · simp [Fin.ext_iff]; omega
      · simp [Fin.ext_iff]; omega

theorem UX_sum {n : ℕ} (z : Fin (n+1) → ℂ) (x : ℕ) : ∀ k : ℕ,
    ∑ u ∈ UX n x k, Dt z (nuW n u) 1 = Dt z (delt n) (fun i => (∑ j, z j - z i)^x) * (∑ j, z j)^k := by
  intro k
  induction k with
  | zero => rw [UX0_sum]; simp
  | succ k ih =>
    rw [UX, sum_ext1]
    · have h1 : ∀ u, ∑ b : Fin (n+1), Dt z (nuW n (b.val::u)) 1 = Dt z (nuW n u) 1 * (∑ j, z j) := by
        intro u
        rw [← pieri]
        apply Finset.sum_congr rfl
        intro b _
        rw [← nuW_cons]
      simp only [h1]
      rw [← Finset.sum_mul, ih]; ring
    · intro u hu b hb h
      obtain ⟨h0, h1⟩ := nu_bad n u ((mem_UX n x k u).1 hu).1 b (by omega) h
      refine Dt_zero z _ _ _ _ ?_ h1 (Or.inr rfl)
      simp [Fin.ext_iff]; omega

theorem nuW_anti (n : ℕ) (u : List ℕ) (hu : LatW u) : StrictAnti (nuW n u) := by
  rw [Fin.strictAnti_iff_succ_lt]
  intro i
  have := latW_anti u hu i.val
  simp [nuW]; omega

theorem count_total (n : ℕ) : ∀ u : List ℕ, (∀ b ∈ u, b < n+1) → ∑ a : Fin (n+1), u.count a.val = u.length := by
  intro u
  induction u with
  | nil => simp
  | cons b u ih =>
    intro h
    have hb := h b (by simp)
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, List.length_cons]
    rw [ih (fun c hc => h c (by simp [hc]))]
    congr 1
    rw [Finset.sum_eq_single ⟨b, hb⟩]
    · simp
    · intro c _ hc; rw [if_neg]; rintro rfl; exact hc rfl
    · simp

theorem nuW_sum (n : ℕ) (u : List ℕ) (h : ∀ b ∈ u, b < n+1) : ∑ a, nuW n u a = u.length + ∑ a, delt n a := by
  simp only [nuW, Finset.sum_add_distrib, count_total n u h, delt]

open MeasureTheory in
theorem bx_integrable {n : ℕ} (f : (Fin n → ℝ) → ℂ) (hf : Continuous f) : Integrable f (bx n) := by
  have h1 : bx n = (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi) := by
    rw [bx, volume_pi, Measure.restrict_pi_pi]
  rw [h1]
  have hK : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have : IntegrableOn f (Set.univ.pi fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) volume :=
    hf.continuousOn.integrableOn_compact hK
  exact this.mono_set (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)

open MeasureTheory in
theorem one_int (k : ℤ) : ∫ t in Set.Ioc (-Real.pi) Real.pi, Complex.exp ((k:ℂ) * ((t:ℂ) * Complex.I)) =
    if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst h; simp; ring
  · have hc : (k:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have h1 : ∀ t : ℝ, Complex.exp ((k:ℂ) * ((t:ℂ) * Complex.I)) = Complex.exp ((k:ℂ) * Complex.I * (t:ℂ)) := by
      intro t; congr 1; ring
    simp only [h1]
    rw [integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩

open MeasureTheory in
theorem mono_int {n : ℕ} (k : Fin n → ℤ) : ∫ y, ∏ j, Complex.exp ((k j:ℂ) * ((y j:ℂ) * Complex.I)) ∂(bx n) =
    if k = 0 then (2 * Real.pi : ℂ)^n else 0 := by
  rw [bx, integral_fintype_prod_eq_prod (fun j (t:ℝ) => Complex.exp ((k j:ℂ) * ((t:ℂ) * Complex.I)))]
  simp only [one_int]
  split_ifs with h
  · simp [h]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg (by simpa using hj)])

theorem zz_prod {n : ℕ} (μ μ' : Fin (n+1) → ℕ) (y : Fin n → ℝ) :
    (∏ i, zz y i ^ μ i) * (starRingEnd ℂ) (∏ i, zz y i ^ μ' i) =
      ∏ j : Fin n, Complex.exp ((((μ j.succ : ℤ) - (μ' j.succ : ℤ) : ℤ) : ℂ) * ((y j:ℂ) * Complex.I)) := by
  rw [map_prod, ← Finset.prod_mul_distrib, Fin.prod_univ_succ]
  simp only [zz, Fin.cons_zero, one_pow, map_one, Fin.cons_succ, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_pow, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp; ring

theorem perm_rigid {n : ℕ} (ν ν' : Fin (n+1) → ℕ) (h : StrictAnti ν) (h' : StrictAnti ν')
    (σ τ : Equiv.Perm (Fin (n+1))) (hs : ∑ a, ν a = ∑ a, ν' a)
    (he : ∀ j : Fin n, ν (σ.symm j.succ) = ν' (τ.symm j.succ)) : ν = ν' ∧ σ = τ := by
  have h0 : ν (σ.symm 0) = ν' (τ.symm 0) := by
    have e1 := Equiv.sum_comp σ.symm ν
    have e2 := Equiv.sum_comp τ.symm ν'
    rw [Fin.sum_univ_succ] at e1 e2
    rw [Finset.sum_congr rfl (fun j _ => he j)] at e1
    omega
  have hall : ∀ i, ν (σ.symm i) = ν' (τ.symm i) := fun i => Fin.cases h0 he i
  have h1 : ∀ a, ν a = ν' (τ.symm (σ a)) := fun a => by simpa using hall (σ a)
  have hm : StrictMono (fun a => τ.symm (σ a)) := by
    intro a b hab
    have := h hab
    rw [h1, h1] at this
    exact h'.lt_iff_gt.1 this
  have h2 : (fun a => τ.symm (σ a)) = id := by
    apply (StrictMono.range_inj hm strictMono_id).1
    rw [Set.range_id, Set.range_eq_univ]
    exact (τ.symm.surjective.comp σ.surjective)
  constructor
  · funext a; rw [h1]; exact congrArg ν' (congrFun h2 a)
  · apply Equiv.ext
    intro a
    have := congrFun h2 a
    simp only [id] at this
    exact (Equiv.symm_apply_eq τ).1 this

open MeasureTheory in
theorem orth {n : ℕ} (ν ν' : Fin (n+1) → ℕ) (h : StrictAnti ν) (h' : StrictAnti ν')
    (hs : ∑ a, ν a = ∑ a, ν' a) :
    ∫ y, Dt (zz y) ν 1 * (starRingEnd ℂ) (Dt (zz y) ν' 1) ∂(bx n) =
      if ν = ν' then ((n+1).factorial : ℂ) * (2 * Real.pi : ℂ)^n else 0 := by
  have e1 : ∀ y : Fin n → ℝ, Dt (zz y) ν 1 * (starRingEnd ℂ) (Dt (zz y) ν' 1) =
      ∑ σ : Equiv.Perm (Fin (n+1)), ∑ τ : Equiv.Perm (Fin (n+1)),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
        ((∏ i, zz y i ^ ν (σ.symm i)) * (starRingEnd ℂ) (∏ i, zz y i ^ ν' (τ.symm i))) := by
    intro y
    have hp : ∀ (σ : Equiv.Perm (Fin (n+1))) (κ : Fin (n+1) → ℕ), ∏ a, zz y (σ a) ^ κ a = ∏ i, zz y i ^ κ (σ.symm i) := by
      intro σ κ
      rw [← Equiv.prod_comp σ (fun i => zz y i ^ κ (σ.symm i))]
      simp
    rw [Dt_expand, Dt_expand, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro τ _
    rw [hp, hp]
    simp only [Pi.one_apply, mul_one, map_mul, map_intCast]; ring
  have hc : ∀ (σ τ : Equiv.Perm (Fin (n+1))), Continuous (fun y : Fin n → ℝ => (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
        ((∏ i, zz y i ^ ν (σ.symm i)) * (starRingEnd ℂ) (∏ i, zz y i ^ ν' (τ.symm i)))) := by
    intro σ τ
    apply continuous_const.mul
    apply Continuous.mul
    · exact continuous_finsetProd _ (fun i _ => (zz_cont i).pow _)
    · exact Complex.continuous_conj.comp (continuous_finsetProd _ (fun i _ => (zz_cont i).pow _))
  simp only [e1]
  rw [integral_finsetSum _ (fun σ _ => bx_integrable _ (continuous_finsetSum _ (fun τ _ => hc σ τ)))]
  have e2 : ∀ σ : Equiv.Perm (Fin (n+1)), ∫ y, ∑ τ : Equiv.Perm (Fin (n+1)),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
        ((∏ i, zz y i ^ ν (σ.symm i)) * (starRingEnd ℂ) (∏ i, zz y i ^ ν' (τ.symm i))) ∂(bx n) =
        if ν = ν' then (2 * Real.pi : ℂ)^n else 0 := by
    intro σ
    rw [integral_finsetSum _ (fun τ _ => bx_integrable _ (hc σ τ))]
    have e3 : ∀ τ : Equiv.Perm (Fin (n+1)), ∫ y, (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
        ((∏ i, zz y i ^ ν (σ.symm i)) * (starRingEnd ℂ) (∏ i, zz y i ^ ν' (τ.symm i))) ∂(bx n) =
        if τ = σ then (if ν = ν' then (2 * Real.pi : ℂ)^n else 0) else 0 := by
      intro τ
      rw [integral_const_mul]
      simp only [zz_prod]
      rw [mono_int (fun j : Fin n => ((ν (σ.symm j.succ) : ℤ) - (ν' (τ.symm j.succ) : ℤ)))]
      by_cases hk : (fun j : Fin n => ((ν (σ.symm j.succ) : ℤ) - (ν' (τ.symm j.succ) : ℤ))) = 0
      · obtain ⟨r1, r2⟩ := perm_rigid ν ν' h h' σ τ hs (fun j => by have := congrFun hk j; simp at this; omega)
        subst r2
        rw [if_pos hk, if_pos rfl, if_pos r1]
        have : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
          rw [← Int.cast_mul]; simp
        rw [this, one_mul]
      · rw [if_neg hk, mul_zero]
        by_cases r2 : τ = σ
        · subst r2
          by_cases r1 : ν = ν'
          · subst r1; exact absurd (by funext j; simp) hk
          · simp [r1]
        · simp [r2]
    simp only [e3]
    simp
  simp only [e2]
  simp [Finset.card_univ, Fintype.card_perm]

theorem Dt_cont {n : ℕ} (ν : Fin (n+1) → ℕ) : Continuous (fun y : Fin n → ℝ => Dt (zz y) ν 1) := by
  unfold Dt
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i a
  simp only [Matrix.of_apply, Pi.one_apply, ite_self, mul_one]
  exact (zz_cont i).pow _

theorem latW_lt : ∀ r : List ℕ, LatW r → ∀ b ∈ r, b < r.length := by
  intro r; induction r with
  | nil => simp
  | cons a r ih =>
    rintro ⟨h1, h2⟩ b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · rcases h2 with h2 | h2
      · simp [h2]
      · have : b - 1 ∈ r := List.count_pos_iff.1 (by omega)
        have := ih h1 _ this
        simp; omega
    · have := ih h1 b hb; simp; omega

open Classical in
noncomputable def LWs : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m+1 => ((LWs m ×ˢ Finset.range (m+1)).image (fun p => p.2::p.1)).filter LatW

theorem mem_LWs : ∀ (m : ℕ) (w : List ℕ), w ∈ LWs m ↔ LatW w ∧ w.length = m := by
  classical
  intro m
  induction m with
  | zero =>
    intro w; simp only [LWs, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp [LatW]
    · exact fun h => h.2
  | succ m ih =>
    intro w
    simp only [LWs, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨⟨r, a, ⟨h1, h2⟩, rfl⟩, h3⟩
      exact ⟨h3, by simp [((ih r).1 h1).2]⟩
    · rintro ⟨h1, h2⟩
      cases w with
      | nil => simp at h2
      | cons a r =>
        simp at h2
        have := latW_lt _ h1 a (by simp)
        exact ⟨⟨r, a, ⟨(ih r).2 ⟨h1.1, h2⟩, by simpa [h2] using this⟩, rfl⟩, h1⟩

open Classical in
noncomputable def pairsW (m : ℕ) : Finset (List ℕ × List ℕ) :=
  (LWs m ×ˢ LWs m).filter (fun p => ∀ i, p.1.count i = p.2.count i)

theorem mem_pairsW (m : ℕ) (p : List ℕ × List ℕ) : p ∈ pairsW m ↔
    (LatW p.1 ∧ p.1.length = m) ∧ (LatW p.2 ∧ p.2.length = m) ∧ ∀ i, p.1.count i = p.2.count i := by
  simp [pairsW, mem_LWs, and_assoc]

open Classical in
/-- λ₁ of the growth diagram: LIS of σ in the rectangle (positions < i, values < j). -/
noncomputable def lisRect {n : ℕ} (σ : Perm n) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | i+1, j+1 => if ∃ hi : i < n, (σ ⟨i, hi⟩).val = j then lisRect σ i j + 1
      else max (lisRect σ i (j+1)) (lisRect σ (i+1) j)

/-- Increasing subsequence of length L inside the rectangle positions < i, values < j
(growth-diagram infrastructure for the future RSK route). -/
def RectInc {n : ℕ} (σ : Perm n) (i j L : ℕ) : Prop :=
  ∃ g : Fin L → Fin n, StrictMono g ∧ StrictMono (fun k => σ (g k)) ∧
    ∀ k, (g k).val < i ∧ (σ (g k)).val < j

theorem rectInc_mono {n : ℕ} (σ : Perm n) {i j i' j' L : ℕ} (hi : i ≤ i') (hj : j ≤ j')
    (h : RectInc σ i j L) : RectInc σ i' j' L := by
  obtain ⟨g, hg, hσg, hb⟩ := h
  exact ⟨g, hg, hσg, fun k => ⟨by have := (hb k).1; omega, by have := (hb k).2; omega⟩⟩

theorem rectInc_noX {n : ℕ} (σ : Perm n) (i j L : ℕ) (hX : ∀ hi : i < n, (σ ⟨i, hi⟩).val ≠ j) :
    RectInc σ (i+1) (j+1) L ↔ RectInc σ i (j+1) L ∨ RectInc σ (i+1) j L := by
  constructor
  · rintro ⟨g, hg, hσg, hb⟩
    by_cases hall : ∀ k, (g k).val < i
    · exact Or.inl ⟨g, hg, hσg, fun k => ⟨hall k, (hb k).2⟩⟩
    · push Not at hall
      obtain ⟨k0, hk0⟩ := hall
      have hk0i : (g k0).val = i := by have := (hb k0).1; omega
      have hv : (σ (g k0)).val < j := by
        have h1 := (hb k0).2
        have h2 := hX (by rw [← hk0i]; exact (g k0).isLt)
        have : g k0 = ⟨i, by rw [← hk0i]; exact (g k0).isLt⟩ := Fin.ext hk0i
        rw [this] at h1 ⊢
        omega
      refine Or.inr ⟨g, hg, hσg, fun k => ⟨(hb k).1, ?_⟩⟩
      rcases le_or_gt k k0 with hkk | hkk
      · have := hσg.monotone hkk
        rw [Fin.le_def] at this; omega
      · have := hg hkk
        rw [Fin.lt_def] at this; have := (hb k).1; omega
  · rintro (h | h)
    · exact rectInc_mono σ (by omega) le_rfl h
    · exact rectInc_mono σ le_rfl (by omega) h

theorem rectInc_X {n : ℕ} (σ : Perm n) (i j L : ℕ) (hi : i < n) (hX : (σ ⟨i, hi⟩).val = j) :
    RectInc σ (i+1) (j+1) (L+1) ↔ RectInc σ i j L := by
  constructor
  · rintro ⟨g, hg, hσg, hb⟩
    refine ⟨fun k => g k.castSucc, hg.comp Fin.strictMono_castSucc, hσg.comp Fin.strictMono_castSucc,
      fun k => ⟨?_, ?_⟩⟩
    · show (g k.castSucc).val < i
      have h1 := hg (Fin.castSucc_lt_last k); have h2 := (hb (Fin.last L)).1
      rw [Fin.lt_def] at h1; omega
    · show (σ (g k.castSucc)).val < j
      have h1 := hσg (Fin.castSucc_lt_last k); have h2 := (hb (Fin.last L)).2
      rw [Fin.lt_def] at h1; simp only at h1; omega
  · rintro ⟨g, hg, hσg, hb⟩
    refine ⟨Fin.snoc (α := fun _ => Fin n) g ⟨i, hi⟩, ?_, ?_, ?_⟩
    · intro x y hxy
      induction y using Fin.lastCases with
      | last =>
        induction x using Fin.lastCases with
        | last => exact absurd hxy (lt_irrefl _)
        | cast x =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [Fin.lt_def]; exact (hb x).1
      | cast y =>
        induction x using Fin.lastCases with
        | last => exact absurd hxy (not_lt.mpr (Fin.le_last _))
        | cast x =>
          simp only [Fin.snoc_castSucc]
          exact hg (by simpa using hxy)
    · intro x y hxy
      induction y using Fin.lastCases with
      | last =>
        induction x using Fin.lastCases with
        | last => exact absurd hxy (lt_irrefl _)
        | cast x =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [Fin.lt_def, hX]; exact (hb x).2
      | cast y =>
        induction x using Fin.lastCases with
        | last => exact absurd hxy (not_lt.mpr (Fin.le_last _))
        | cast x =>
          simp only [Fin.snoc_castSucc]
          exact hσg (by simpa using hxy)
    · intro k
      induction k using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact ⟨by simp, by rw [hX]; omega⟩
      | cast k =>
        simp only [Fin.snoc_castSucc]
        exact ⟨by have := (hb k).1; omega, by have := (hb k).2; omega⟩

theorem rectInc_zero_left {n : ℕ} (σ : Perm n) (j L : ℕ) : RectInc σ 0 j L ↔ L ≤ 0 := by
  constructor
  · rintro ⟨g, -, -, hb⟩
    by_contra h
    have := (hb ⟨0, by omega⟩).1
    omega
  · intro h
    obtain rfl : L = 0 := by omega
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩

theorem rectInc_zero_right {n : ℕ} (σ : Perm n) (i L : ℕ) : RectInc σ i 0 L ↔ L ≤ 0 := by
  constructor
  · rintro ⟨g, -, -, hb⟩
    by_contra h
    have := (hb ⟨0, by omega⟩).2
    omega
  · intro h
    obtain rfl : L = 0 := by omega
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩

theorem rectInc_iff_lis {n : ℕ} (σ : Perm n) (i j L : ℕ) : RectInc σ i j L ↔ L ≤ lisRect σ i j := by
  induction i generalizing j L with
  | zero => rw [rectInc_zero_left]; simp [lisRect]
  | succ i ih =>
    induction j generalizing L with
    | zero => rw [rectInc_zero_right]; simp [lisRect]
    | succ j ihj =>
      by_cases hX : ∃ hi : i < n, (σ ⟨i, hi⟩).val = j
      · obtain ⟨hi, hX'⟩ := hX
        have hl : lisRect σ (i+1) (j+1) = lisRect σ i j + 1 := by
          rw [lisRect, if_pos ⟨hi, hX'⟩]
        rw [hl]
        rcases L with _ | L
        · simp only [zero_le, iff_true]
          exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
        · rw [rectInc_X σ i j L hi hX', ih]
          omega
      · have hl : lisRect σ (i+1) (j+1) = max (lisRect σ i (j+1)) (lisRect σ (i+1) j) := by
          rw [lisRect, if_neg hX]
        rw [hl, rectInc_noX σ i j L (fun hi h => hX ⟨hi, h⟩), ih, ihj, le_max_iff]

theorem avoid_iff_lis {n d : ℕ} (σ : Perm n) :
    (¬ ∃ pos : Fin (d+1) ↪o Fin n, StrictMono (fun i => σ (pos i))) ↔ lisRect σ n n ≤ d := by
  have : RectInc σ n n (d+1) ↔ ∃ pos : Fin (d+1) ↪o Fin n, StrictMono (fun i => σ (pos i)) := by
    constructor
    · rintro ⟨g, hg, hσg, -⟩
      exact ⟨OrderEmbedding.ofStrictMono g hg, hσg⟩
    · rintro ⟨pos, hpos⟩
      exact ⟨pos, pos.strictMono, hpos, fun k => ⟨(pos k).isLt, (σ (pos k)).isLt⟩⟩
  rw [← this, rectInc_iff_lis]
  omega

theorem hcond_iff_lis {m e x : ℕ} (σ : Perm m) :
    (¬ ∃ a, Ends σ e a ∧ (σ a).val < x) ↔ lisRect σ m x ≤ e := by
  have : RectInc σ m x (e+1) ↔ ∃ a, Ends σ e a ∧ (σ a).val < x := by
    constructor
    · rintro ⟨g, hg, hσg, hb⟩
      exact ⟨g (Fin.last e), ⟨g, hg, hσg, rfl⟩, (hb _).2⟩
    · rintro ⟨a, ⟨g, hg, hσg, rfl⟩, hx⟩
      refine ⟨g, hg, hσg, fun k => ⟨(g k).isLt, ?_⟩⟩
      have := hσg.monotone (Fin.le_last k)
      rw [Fin.le_def] at this
      omega
  rw [← this, rectInc_iff_lis]
  omega

open Classical in
theorem hCount_lis (e m x : ℕ) : hCount e m x =
    (Finset.univ.filter (fun σ : Perm m => lisRect σ m m ≤ e+1 ∧ lisRect σ m x ≤ e)).card := by
  unfold hCount
  congr 1
  apply Finset.filter_congr
  intro σ _
  rw [← avoids_iff_no_ends, avoid_iff_lis, hcond_iff_lis]

def conjW : List ℕ → List ℕ
  | [] => []
  | a::r => r.count a :: conjW r

theorem conjW_spec : ∀ (r : List ℕ), LatW r → LatW (conjW r) ∧
    (∀ i a, i < r.count a ↔ a < (conjW r).count i) ∧ conjW (conjW r) = r := by
  intro r
  induction r with
  | nil => intro _; simp [conjW, LatW]
  | cons a r ih =>
    rintro ⟨h1, h2⟩
    obtain ⟨g1, g2, g3⟩ := ih h1
    have key : (conjW r).count (r.count a) = a := by
      apply le_antisymm
      · by_contra h
        exact absurd ((g2 (r.count a) a).2 (by omega)) (lt_irrefl _)
      · rcases h2 with h2 | h2
        · omega
        · have := (g2 (r.count a) (a-1)).1 h2
          omega
    refine ⟨⟨g1, ?_⟩, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (r.count a) with h | h
      · exact Or.inl h
      · right; rw [key]; exact (g2 _ _).1 (by omega)
    · intro i b
      simp only [conjW, List.count_cons, beq_iff_eq]
      have := g2 i b
      by_cases hb : a = b
      · subst hb
        by_cases hi : r.count a = i
        · subst hi; simp [key]
        · simp [hi, ← this]; omega
      · by_cases hi : r.count a = i
        · subst hi; simp [hb, this, key]; omega
        · simp [hi, hb, this]
    · simp [conjW, key, g3]

theorem conjW_length : ∀ r : List ℕ, (conjW r).length = r.length := by
  intro r; induction r with
  | nil => rfl
  | cons a r ih => simp [conjW, ih]

theorem conjW_drop : ∀ (r : List ℕ) (n : ℕ), (conjW r).drop n = conjW (r.drop n) := by
  intro r; induction r with
  | nil => intro n; simp [conjW]
  | cons a r ih => intro n; cases n with
    | zero => simp
    | succ n => simp [conjW, ih]

theorem latW_drop : ∀ (r : List ℕ) (n : ℕ), LatW r → LatW (r.drop n) := by
  intro r; induction r with
  | nil => intro n _; simp [LatW]
  | cons a r ih => intro n h; cases n with
    | zero => simpa using h
    | succ n => simpa using ih n h.1

/-- letters of the conjugate are < D iff the number of zeros is ≤ D -/
theorem conjW_lt (r : List ℕ) (h : LatW r) (D : ℕ) :
    (∀ b ∈ conjW r, b < D) ↔ r.count 0 ≤ D := by
  obtain ⟨g1, g2, g3⟩ := conjW_spec r h
  constructor
  · intro H
    by_contra hc
    have := (g2 D 0).1 (by omega)
    exact absurd (H D (List.count_pos_iff.1 this)) (lt_irrefl _)
  · intro H b hb
    have := (g2 b 0).2 (List.count_pos_iff.2 hb)
    omega

def zp : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a::r, j => if r.length+1 ≤ j then (a::r).count 0 else zp r j

theorem zp_ge (r : List ℕ) (j : ℕ) (h : r.length ≤ j) : zp r j = r.count 0 := by
  cases r with
  | nil => simp [zp]
  | cons a r => simp only [List.length_cons] at h; simp [zp, h]

theorem zp_drop : ∀ (r : List ℕ) (j : ℕ), zp r j = (r.drop (r.length - j)).count 0 := by
  intro r; induction r with
  | nil => intro j; simp [zp]
  | cons a r ih =>
    intro j; unfold zp; split_ifs with h
    · rw [show (a::r).length - j = 0 by simp; omega]; simp
    · rw [ih, show (a::r).length - j = (r.length - j) + 1 by simp; omega]; simp

def insR : ℕ → List ℕ → List ℕ × ℕ
  | _, [] => ([0],0)
  | x, a::r => if x = r.length+1 then (0::a::r, 0) else
      if a = (insR x r).2 then (((insR x r).2+1)::(insR x r).1, (insR x r).2+1)
      else (a::(insR x r).1, (insR x r).2)

def uncR : ℕ → List ℕ → List ℕ × ℕ
  | _, [] => ([],0)
  | 0, a::r => if a = 0 then (r, r.length) else (a::(uncR 0 r).1, (uncR 0 r).2)
  | (j+1), a::r => if a = j+1 then (j::(uncR j r).1, (uncR j r).2)
      else (a::(uncR (j+1) r).1, (uncR (j+1) r).2)

theorem insR_spec (x : ℕ) : ∀ (r : List ℕ), LatW r → x ≤ r.length →
    LatW (insR x r).1 ∧ (insR x r).1.length = r.length + 1 ∧
    (∀ i, (insR x r).1.count i = r.count i + if i = (insR x r).2 then 1 else 0) ∧
    uncR (insR x r).2 (insR x r).1 = (r, x) := by
  intro r
  induction r with
  | nil =>
    intro _ hx
    simp at hx; subst hx
    refine ⟨by simp [insR, LatW], by simp [insR], ?_, by simp [insR, uncR]⟩
    intro i; exact count_cons' 0 i []
  | cons a r ih =>
    rintro ⟨h1, h2⟩ hx
    simp only [List.length_cons] at hx
    by_cases hxr : x = r.length + 1
    · simp only [insR, hxr, if_true]
      refine ⟨⟨⟨h1, h2⟩, Or.inl rfl⟩, by simp, ?_, by simp [uncR]⟩
      intro i; rw [count_cons']
    · obtain ⟨g1, g2, g3, g4⟩ := ih h1 (by omega)
      simp only [insR, hxr, if_false]
      generalize insR x r = p at *
      obtain ⟨s, k⟩ := p
      simp only at *
      have hanti := latW_anti r h1
      by_cases hak : a = k
      · subst hak
        simp only [if_true]
        refine ⟨⟨g1, Or.inr ?_⟩, by simp [g2], ?_, ?_⟩
        · rw [g3, g3]; have := hanti a; simp; omega
        · intro i; have := g3 i
          simp only [List.count_cons, beq_iff_eq, this]
          split_ifs <;> omega
        · simp [uncR, g4]
      · simp only [hak, if_false]
        refine ⟨⟨g1, ?_⟩, by simp [g2], ?_, ?_⟩
        · rcases h2 with h2 | h2
          · exact Or.inl h2
          · right; rw [g3, g3]; simp [hak]; split_ifs <;> omega
        · intro i; have := g3 i
          simp only [List.count_cons, beq_iff_eq, this]
          split_ifs <;> omega
        · cases k with
          | zero => simp [uncR, hak, g4]
          | succ j => simp [uncR, hak, g4]

theorem zp_le : ∀ (r : List ℕ) (j : ℕ), zp r j ≤ r.count 0 := by
  intro r; induction r with
  | nil => intro j; simp [zp]
  | cons a r ih =>
    intro j; unfold zp; split_ifs
    · exact le_rfl
    · have := ih j; rw [count_cons']; omega

theorem insR_zp (x : ℕ) : ∀ (r : List ℕ), LatW r → x ≤ r.length →
    (insR x r).1.count 0 = max (r.count 0) (zp r x + 1) ∧
    ((insR x r).2 = 0 ↔ r.count 0 ≤ zp r x) ∧
    ∀ j, zp (insR x r).1 j = if j ≤ x then zp r j else max (zp r (j-1)) (zp r x + 1) := by
  intro r
  induction r with
  | nil =>
    intro _ hx
    simp at hx; subst hx
    refine ⟨by simp [insR, zp], by simp [insR, zp], ?_⟩
    intro j
    rcases j with _ | j <;> simp [insR, zp]
  | cons a r ih =>
    rintro ⟨h1, h2⟩ hx
    simp only [List.length_cons] at hx
    by_cases hxr : x = r.length + 1
    · have hz : zp (a::r) x = (a::r).count 0 := zp_ge _ _ (by simp; omega)
      simp only [hz]
      simp only [insR, hxr, if_true]
      refine ⟨by simp, by simp, ?_⟩
      intro j
      by_cases hj : j ≤ r.length + 1
      · rw [if_pos hj, zp, if_neg (by simp; omega)]
      · rw [if_neg hj, zp, if_pos (by simp; omega), zp_ge (a::r) (j-1) (by simp; omega)]
        simp
    · have g2 := (insR_spec x r h1 (by omega)).2.1
      obtain ⟨f1, f2, f3⟩ := ih h1 (by omega)
      have hz : zp (a::r) x = zp r x := by rw [zp, if_neg (by omega)]
      have hle := zp_le r x
      rw [hz]
      simp only [insR, hxr, if_false]
      generalize insR x r = p at *
      obtain ⟨s, k⟩ := p
      simp only at *
      have main : ∀ b : ℕ, (b::s).count 0 = max ((a::r).count 0) (zp r x + 1) →
          ∀ j, zp (b::s) j = if j ≤ x then zp (a::r) j else max (zp (a::r) (j-1)) (zp r x + 1) := by
        intro b hb j
        by_cases hj : s.length + 1 ≤ j
        · rw [zp, if_pos hj, if_neg (by omega), zp_ge (a::r) (j-1) (by simp; omega), hb]
        · rw [zp, if_neg hj, f3 j]
          by_cases hjx : j ≤ x
          · rw [if_pos hjx, if_pos hjx, zp, if_neg (by omega)]
          · rw [if_neg hjx, if_neg hjx]
            rw [zp.eq_2 (j-1), if_neg (by omega)]
      by_cases hak : a = k
      · subst hak
        simp only [if_true]
        have hb : (List.count 0 ((a+1)::s)) = max (List.count 0 (a::r)) (zp r x + 1) := by
          rw [count_cons', count_cons', f1, if_neg (by omega)]
          by_cases ha : a = 0
          · have := f2.1 ha; rw [if_pos ha.symm]; omega
          · rw [if_neg (Ne.symm ha)]; omega
        refine ⟨hb, ?_, main _ hb⟩
        rw [count_cons']
        by_cases ha : a = 0
        · have := f2.1 ha; rw [if_pos ha.symm]; omega
        · have : ¬ _ := fun h => ha (f2.2 h); rw [if_neg (Ne.symm ha)]; omega
      · simp only [hak, if_false]
        have hb : (List.count 0 (a::s)) = max (List.count 0 (a::r)) (zp r x + 1) := by
          rw [count_cons', count_cons', f1]
          by_cases ha : a = 0
          · have : ¬ _ := fun h => (by omega : ¬ k = 0) (f2.2 h); rw [if_pos ha.symm]; omega
          · rw [if_neg (Ne.symm ha)]; omega
        refine ⟨hb, ?_, main _ hb⟩
        rw [count_cons']
        by_cases ha : a = 0
        · have : ¬ _ := fun h => (by omega : ¬ k = 0) (f2.2 h); rw [if_pos ha.symm]; omega
        · rw [if_neg (Ne.symm ha)]; exact f2

theorem uncR_spec : ∀ (s : List ℕ) (k : ℕ), LatW s → s.count (k+1) < s.count k →
    LatW (uncR k s).1 ∧ (uncR k s).2 ≤ (uncR k s).1.length ∧ (uncR k s).1.length + 1 = s.length ∧
    (∀ i, s.count i = (uncR k s).1.count i + if i = k then 1 else 0) ∧
    insR (uncR k s).2 (uncR k s).1 = (s, k) := by
  intro s
  induction s with
  | nil => intro k _ h; simp at h
  | cons a s ih =>
    rintro k ⟨h1, h2⟩ hc
    have hanti := latW_anti s h1
    by_cases hak : a = k
    · subst hak
      cases a with
      | zero =>
        simp only [uncR, if_true]
        refine ⟨h1, le_rfl, by simp, ?_, ?_⟩
        · intro i; rw [count_cons']
        · cases s <;> simp [insR]
      | succ j =>
        simp only [uncR, if_true]
        have hj : s.count (j+1) < s.count j := by simpa using h2
        obtain ⟨g1, g2, g3, g4, g5⟩ := ih j h1 hj
        generalize uncR j s = p at *
        obtain ⟨r, x⟩ := p
        simp only at *
        refine ⟨⟨g1, ?_⟩, by simp; omega, by simp [g3], ?_, ?_⟩
        · rcases Nat.eq_zero_or_pos j with h0 | h0
          · exact Or.inl h0
          · right
            obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
            have e1 := g4 (i+1); have e2 := g4 i; have e3 := hanti i
            simp at e1 e2 ⊢; omega
        · intro i; have := g4 i
          simp only [List.count_cons, beq_iff_eq, this]
          split_ifs <;> omega
        · have : x ≠ r.length + 1 := by omega
          simp [insR, this, g5]
    · have hc' : s.count (k+1) < s.count k := by
        simp only [List.count_cons, beq_iff_eq, hak, if_false] at hc; omega
      obtain ⟨g1, g2, g3, g4, g5⟩ := ih k h1 hc'
      have hu : uncR k (a::s) = (a::(uncR k s).1, (uncR k s).2) := by
        cases k with
        | zero => simp [uncR, hak]
        | succ j => simp [uncR, hak]
      rw [hu]
      generalize uncR k s = p at *
      obtain ⟨r, x⟩ := p
      simp only at *
      refine ⟨⟨g1, ?_⟩, by simp; omega, by simp [g3], ?_, ?_⟩
      · rcases h2 with h2 | h2
        · exact Or.inl h2
        · right
          have e1 := g4 a; have e2 := g4 (a-1)
          rw [if_neg hak] at e1
          by_cases hk : a - 1 = k
          · have ha : a = k + 1 := by
              rcases Nat.eq_zero_or_pos a with h0 | h0
              · subst h0; simp at h2
              · omega
            rw [if_pos hk] at e2
            simp only [List.count_cons, beq_iff_eq, ha] at hc
            rw [hk] at e2 ⊢
            rw [ha] at e1 ⊢
            simp at hc; omega
          · rw [if_neg hk] at e2; omega
      · intro i; have := g4 i
        simp only [List.count_cons, beq_iff_eq, this]
        split_ifs <;> omega
      · have : x ≠ r.length + 1 := by omega
        simp [insR, this, g5, hak]

theorem rsk_step (m : ℕ) (Φ : List ℕ → ℕ) : ∑ p ∈ pairsW (m+1), Φ p.1 =
    ∑ x ∈ Finset.range (m+1), ∑ p ∈ pairsW m, Φ (insR x p.1).1 := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun q _ => ((insR q.1 q.2.1).1, (insR q.1 q.2.1).2 :: q.2.2))
    (fun p _ => ((uncR p.2.head! p.1).2, ((uncR p.2.head! p.1).1, p.2.tail))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, w, w'⟩ h
    simp only [Finset.mem_product, Finset.mem_range, mem_pairsW] at h ⊢
    obtain ⟨hx, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
    obtain ⟨g1, g2, g3, g4⟩ := insR_spec x w h1 (by omega)
    refine ⟨⟨g1, by omega⟩, ⟨⟨h3, ?_⟩, by simp [h4]⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos (insR x w).2 with h0 | h0
      · exact Or.inl h0
      · right
        obtain ⟨k, hk⟩ : ∃ k, (insR x w).2 = k+1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
        have := latW_anti _ g1 k
        rw [g3, g3, hk] at this
        rw [hk, ← h5, ← h5]
        simp at this ⊢; omega
    · intro i; rw [g3, count_cons', h5]
  · rintro ⟨s, s'⟩ h
    simp only [Finset.mem_product, Finset.mem_range, mem_pairsW] at h ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
    cases s' with
    | nil => simp at h4
    | cons k w' =>
      have hc : s.count (k+1) < s.count k := by
        rw [h5, h5, count_cons', count_cons']
        have := latW_anti _ h3.1 k
        simp; omega
      obtain ⟨g1, g2, g3, g4, g5⟩ := uncR_spec s k h1 hc
      simp only [List.head!_cons, List.tail_cons]
      simp at h4
      refine ⟨by omega, ⟨g1, by omega⟩, ⟨h3.1, h4⟩, ?_⟩
      intro i
      have e1 := g4 i; have e2 := h5 i
      rw [count_cons'] at e2; omega
  · rintro ⟨x, w, w'⟩ h
    simp only [Finset.mem_product, Finset.mem_range, mem_pairsW] at h ⊢
    obtain ⟨hx, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
    obtain ⟨g1, g2, g3, g4⟩ := insR_spec x w h1 (by omega)
    simp [g4]
  · rintro ⟨s, s'⟩ h
    simp only [mem_pairsW] at h ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
    cases s' with
    | nil => simp at h4
    | cons k w' =>
      have hc : s.count (k+1) < s.count k := by
        rw [h5, h5, count_cons', count_cons']
        have := latW_anti _ h3.1 k
        simp; omega
      obtain ⟨g1, g2, g3, g4, g5⟩ := uncR_spec s k h1 hc
      simp [g5]
  · rintro ⟨x, w, w'⟩ h; rfl

theorem erase_card {m : ℕ} (y : Fin (m+1)) : (Finset.univ.erase y).card = m := by
  simp

theorem buildPerm_last {m : ℕ} (y : Fin (m+1)) (σ : Perm m) :
    buildPerm (Finset.univ.erase y) (erase_card y) σ (Fin.last m) = y := by
  rw [buildPerm_ge _ _ σ _ (by simp)]
  have := Finset.orderEmbOfFin_mem (Finset.univ.erase y)ᶜ (card_compl_eq _ (erase_card y))
    ⟨(Fin.last m).val - m, by simp⟩
  by_contra hne
  exact (Finset.mem_compl.mp this) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)

theorem orderEmb_erase {m : ℕ} (y : Fin (m+1)) (hS : (Finset.univ.erase y).card = m) :
    (Finset.univ.erase y).orderEmbOfFin hS = fun k => y.succAbove k := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro k; simp [Fin.succAbove_ne]
  · exact Fin.strictMono_succAbove y

theorem buildPerm_cast {m : ℕ} (y : Fin (m+1)) (σ : Perm m) (a : Fin m) :
    buildPerm (Finset.univ.erase y) (erase_card y) σ (Fin.castLE (Nat.le_succ m) a) = y.succAbove (σ a) := by
  rw [buildPerm_lt _ _ σ _ (by simp), orderEmb_erase]
  rfl

noncomputable def bp {m : ℕ} (y : Fin (m+1)) (σ : Perm m) : Perm (m+1) :=
  buildPerm (Finset.univ.erase y) (erase_card y) σ

theorem lisRect_mono {n : ℕ} (σ : Perm n) {i j i' j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    lisRect σ i j ≤ lisRect σ i' j' := by
  rw [← rectInc_iff_lis]
  exact rectInc_mono σ hi hj ((rectInc_iff_lis σ i j _).2 le_rfl)

theorem lis_bp_low {m : ℕ} (y : Fin (m+1)) (σ : Perm m) (j : ℕ) :
    lisRect (bp y σ) m j = lisRect σ m (if j ≤ y.val then j else j-1) := by
  have key : ∀ a : Fin m, ((bp y σ (Fin.castLE (Nat.le_succ m) a)).val < j ↔
      (σ a).val < (if j ≤ y.val then j else j-1)) := by
    intro a
    rw [bp, buildPerm_cast, Fin.succAbove]
    split_ifs with h1 h2 h2 <;> simp [Fin.lt_def] at h1 ⊢ <;> omega
  have ho : ∀ a b : Fin m, σ a < σ b ↔ bp y σ (Fin.castLE (Nat.le_succ m) a) < bp y σ (Fin.castLE (Nat.le_succ m) b) :=
    fun a b => buildPerm_ord (Nat.le_succ m) _ _ σ a b
  apply eq_of_forall_le_iff
  intro L
  rw [← rectInc_iff_lis, ← rectInc_iff_lis]
  constructor
  · rintro ⟨g, hg, hpg, hb⟩
    have hgg : ∀ k, g k = Fin.castLE (Nat.le_succ m) ⟨(g k).val, (hb k).1⟩ := fun k => by ext; rfl
    refine ⟨fun k => ⟨(g k).val, (hb k).1⟩, fun a b hab => hg hab, fun a b hab => ?_, fun k => ⟨(hb k).1, ?_⟩⟩
    · rw [ho, ← hgg, ← hgg]; exact hpg hab
    · rw [← key, ← hgg]; exact (hb k).2
  · rintro ⟨g, hg, hpg, hb⟩
    refine ⟨fun k => Fin.castLE (Nat.le_succ m) (g k), fun a b hab => hg hab, fun a b hab => ?_, fun k => ⟨by simp, ?_⟩⟩
    · exact (ho _ _).1 (hpg hab)
    · rw [key]; exact (hb k).2

theorem lis_bp {m : ℕ} (y : Fin (m+1)) (σ : Perm m) (j : ℕ) :
    lisRect (bp y σ) (m+1) j = if j ≤ y.val then lisRect σ m j else
      max (lisRect σ m (j-1)) (lisRect σ m y.val + 1) := by
  have hlast : ∀ h : m < m+1, (bp y σ ⟨m, h⟩).val = y.val := fun h => by
    have := buildPerm_last y σ
    exact congrArg Fin.val this
  induction j with
  | zero => cases m <;> simp [lisRect]
  | succ j ih =>
    have hu : lisRect (bp y σ) (m+1) (j+1) = if (∃ h : m < m+1, (bp y σ ⟨m, h⟩).val = j) then
        lisRect (bp y σ) m j + 1 else max (lisRect (bp y σ) m (j+1)) (lisRect (bp y σ) (m+1) j) := by
      rw [lisRect]
    rw [hu, ih, lis_bp_low, lis_bp_low]
    by_cases h1 : j = y.val
    · rw [if_pos ⟨Nat.lt_succ_self m, by rw [hlast, h1]⟩]
      simp [h1]
    · rw [if_neg (by rintro ⟨h, h'⟩; rw [hlast] at h'; exact h1 h'.symm)]
      by_cases h2 : j + 1 ≤ y.val
      · rw [if_pos h2, if_pos h2, if_pos (by omega)]
        have := lisRect_mono σ (le_refl m) (Nat.le_succ j)
        exact max_eq_left this
      · rw [if_neg h2, if_neg h2, if_neg (by omega)]
        have := lisRect_mono σ (le_refl m) (show j - 1 ≤ j + 1 - 1 by omega)
        omega

theorem perm_prof (m : ℕ) (Φ : (ℕ → ℕ) → ℕ) : ∑ π : Perm (m+1), Φ (lisRect π (m+1)) =
    ∑ x ∈ Finset.range (m+1), ∑ σ : Perm m, Φ (fun j => if j ≤ x then lisRect σ m j else
      max (lisRect σ m (j-1)) (lisRect σ m x + 1)) := by
  rw [Finset.sum_range, ← Fintype.sum_prod_type']
  have hb : Function.Bijective (fun q : Fin (m+1) × Perm m => bp q.1 q.2) := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨y, σ⟩ ⟨y', σ'⟩ h
      simp only at h
      have h1 : y = y' := by
        have := buildPerm_last y σ
        rw [← bp, h, bp, buildPerm_last] at this
        exact this.symm
      subst h1
      congr 1
      ext a
      have h2 := buildPerm_cast y σ a
      rw [← bp, h, bp, buildPerm_cast] at h2
      rw [Fin.succAbove_right_injective h2]
    · simp [Fintype.card_perm, Nat.factorial_succ]
  rw [← hb.sum_comp]
  apply Finset.sum_congr rfl
  rintro ⟨y, σ⟩ _
  congr 1
  funext j
  exact lis_bp y σ j

theorem lis_pairs (m : ℕ) : ∀ Φ : (ℕ → ℕ) → ℕ, ∑ σ : Perm m, Φ (lisRect σ m) =
    ∑ p ∈ pairsW m, Φ (zp p.1) := by
  induction m with
  | zero =>
    intro Φ
    have h0 : pairsW 0 = {([],[])} := by
      ext ⟨a, b⟩
      rw [mem_pairsW]
      simp only [List.length_eq_zero_iff, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, h⟩, ⟨_, h'⟩, _⟩; exact ⟨h, h'⟩
      · rintro ⟨rfl, rfl⟩; simp [LatW]
    have h1 : ∀ σ : Perm 0, lisRect σ 0 = zp [] := by
      intro σ; funext j; simp [lisRect, zp]
    rw [h0]; simp [h1]
  | succ m ih =>
    intro Φ
    rw [perm_prof, rsk_step m (fun w => Φ (zp w))]
    apply Finset.sum_congr rfl
    intro x hx
    rw [ih (fun f => Φ (fun j => if j ≤ x then f j else max (f (j-1)) (f x + 1)))]
    apply Finset.sum_congr rfl
    intro p hp
    rw [mem_pairsW] at hp
    congr 1
    funext j
    exact ((insR_zp x p.1 hp.1.1 (by rw [hp.1.2]; simp at hx; omega)).2.2 j).symm

theorem conj_pairs (m : ℕ) (p : List ℕ × List ℕ) (h : p ∈ pairsW m) :
    (conjW p.1, conjW p.2) ∈ pairsW m := by
  rw [mem_pairsW] at h ⊢
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  obtain ⟨a1, a2, a3⟩ := conjW_spec _ h1
  obtain ⟨b1, b2, b3⟩ := conjW_spec _ h3
  refine ⟨⟨a1, by simp [conjW_length, h2]⟩, ⟨b1, by simp [conjW_length, h4]⟩, ?_⟩
  intro i
  apply eq_of_forall_lt_iff
  intro c
  rw [← a2, ← b2, h5]

open Classical in
theorem hCount_words (e m x : ℕ) : hCount e m x =
    ((pairsW m).filter (fun p => (∀ b ∈ p.1, b < e+1) ∧ ∀ b ∈ p.1.drop (m-x), b < e)).card := by
  have h1 : hCount e m x = ∑ p ∈ pairsW m, if zp p.1 m ≤ e+1 ∧ zp p.1 x ≤ e then 1 else 0 := by
    rw [hCount_lis, Finset.card_filter]
    exact lis_pairs m (fun f => if f m ≤ e+1 ∧ f x ≤ e then 1 else 0)
  rw [h1, ← Finset.card_filter]
  refine Finset.card_bij' (fun p _ => (conjW p.1, conjW p.2)) (fun p _ => (conjW p.1, conjW p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨conj_pairs m p hp.1, ?_⟩
    have h2 := (mem_pairsW m p).1 hp.1
    have h3 := hp.2
    rw [zp_ge _ _ h2.1.2.le, zp_drop, h2.1.2] at h3
    simp only
    rw [conjW_drop, conjW_lt _ h2.1.1, conjW_lt _ (latW_drop _ _ h2.1.1)]
    exact h3
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨conj_pairs m p hp.1, ?_⟩
    have h2 := (mem_pairsW m p).1 hp.1
    have h3 := hp.2
    have h4 := conjW_spec _ h2.1.1
    have hl : (conjW p.1).length = m := by rw [conjW_length, h2.1.2]
    simp only
    rw [zp_ge _ _ hl.le, zp_drop, hl, ← conjW_lt _ h4.1, conjW_drop, ← conjW_lt _ (by rw [← conjW_drop]; exact latW_drop _ _ h4.1),
      ← conjW_drop, ← conjW_drop, h4.2.2]
    exact h3
  · intro p hp
    have h2 := (mem_pairsW m p).1 (Finset.mem_filter.1 hp).1
    simp [(conjW_spec _ h2.1.1).2.2, (conjW_spec _ h2.2.1.1).2.2]
  · intro p hp
    have h2 := (mem_pairsW m p).1 (Finset.mem_filter.1 hp).1
    simp [(conjW_spec _ h2.1.1).2.2, (conjW_spec _ h2.2.1.1).2.2]

theorem nuW_inj (n : ℕ) (u v : List ℕ) (hu : ∀ b ∈ u, b < n+1) (hv : ∀ b ∈ v, b < n+1) :
    (∀ i, u.count i = v.count i) ↔ nuW n u = nuW n v := by
  constructor
  · intro h; funext a; simp [nuW, h]
  · intro h i
    by_cases hi : i < n+1
    · have := congrFun h ⟨i, hi⟩; simpa [nuW] using this
    · rw [List.count_eq_zero_of_not_mem (fun h => hi (hu i h)), List.count_eq_zero_of_not_mem (fun h => hi (hv i h))]

theorem hCount_sumW (n k x : ℕ) : hCount n (k+x) x =
    ∑ u ∈ UX n x k, ∑ v ∈ UX n 0 (k+x), if nuW n u = nuW n v then 1 else 0 := by
  classical
  rw [hCount_words, ← Finset.sum_product', ← Finset.card_filter]
  congr 1
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_product, mem_pairsW, mem_UX, Nat.add_sub_cancel]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6, h7⟩
    have hv : ∀ b ∈ v, b < n+1 := fun b hb => h6 b (List.count_pos_iff.1 (by rw [h5]; exact List.count_pos_iff.2 hb))
    refine ⟨⟨⟨h1, h2, h6, h7⟩, h3, by omega, hv, ?_⟩, (nuW_inj n u v h6 hv).1 h5⟩
    rw [List.drop_of_length_le (by omega)]; simp
  · rintro ⟨⟨⟨h1, h2, h6, h7⟩, h3, h4, hv, _⟩, h5⟩
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, by omega⟩, (nuW_inj n u v h6 hv).2 h5⟩, h6, h7⟩

theorem zn_val {n : ℕ} (y : Fin n → ℝ) : (fun i : Fin (n+1) => zn y i.val) = zz y := by
  funext i
  simp only [zn]
  rw [dif_pos i.isLt]

theorem hC_int (n k x : ℕ) : (hCount n (k+x) x : ℂ) * (((n+1).factorial : ℂ) * (2 * Real.pi : ℂ)^n) =
    ∫ y, GG n x y * ((‖Dt (zz y) (delt n) 1‖^2 * PP y^k : ℝ) : ℂ) ∂(bx n) := by
  have h1 : ∀ y : Fin n → ℝ, GG n x y * ((‖Dt (zz y) (delt n) 1‖^2 * PP y^k : ℝ) : ℂ) =
      ∑ u ∈ UX n x k, ∑ v ∈ UX n 0 (k+x), Dt (zz y) (nuW n u) 1 * (starRingEnd ℂ) (Dt (zz y) (nuW n v) 1) := by
    intro y
    rw [← Finset.sum_mul_sum, ← map_sum, UX_sum, UX_sum]
    have h2 := tau_spec (n := n) x (zn y) (∑ i, zz y i)
    have h3 : ∀ i : Fin (n+1), zn y i.val = zz y i := fun i => congrFun (zn_val y) i
    simp only [h3] at h2
    have h4 : Dt (zz y) (delt n) (fun i => (∑ j, zz y j - zz y i)^0) = Dt (zz y) (delt n) 1 := by
      congr 1
    rw [h4]
    have h2' : Dt (zz y) (delt n) (fun i => (∑ j, zz y j - zz y i)^x) =
      tauN n x (zn y) (∑ i, zz y i) * Dt (zz y) (delt n) 1 := h2
    rw [h2', GG, PP]
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj', map_mul, map_pow, mul_pow, pow_add]
    ring
  simp only [h1]
  have hc : ∀ u v, Continuous (fun y : Fin n → ℝ => Dt (zz y) (nuW n u) 1 * (starRingEnd ℂ) (Dt (zz y) (nuW n v) 1)) :=
    fun u v => (Dt_cont _).mul (Complex.continuous_conj.comp (Dt_cont _))
  rw [MeasureTheory.integral_finsetSum _ (fun u _ => bx_integrable _ (continuous_finsetSum _ (fun v _ => hc u v)))]
  rw [hCount_sumW]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro u hu
  rw [MeasureTheory.integral_finsetSum _ (fun v _ => bx_integrable _ (hc u v)), Finset.sum_mul]
  apply Finset.sum_congr rfl; intro v hv
  rw [mem_UX] at hu hv
  rw [orth _ _ (nuW_anti n u hu.1) (nuW_anti n v hv.1) (by rw [nuW_sum n u hu.2.2.1, nuW_sum n v hv.2.2.1, hu.2.1, hv.2.1]; ring)]
  split_ifs <;> simp

theorem cN_one (p : ℂ) (x : ℕ) : ∀ a, cN (fun _ => 1) p x a = (x.choose a : ℂ) * (p-1)^(x-a) * (-1)^a := by
  induction x with
  | zero => intro a; cases a <;> simp [cN]
  | succ x ih =>
    intro a
    cases a with
    | zero => simp [cN, ih]; ring
    | succ a =>
      simp only [cN, ih, Nat.choose_succ_succ]
      by_cases h : a + 1 ≤ x
      · rw [show x + 1 - (a+1) = x - a by omega, show x - a = (x-(a+1)) + 1 by omega]
        push_cast; ring
      · have h2 : x.choose (a+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [show x + 1 - (a+1) = x - a by omega, h2]
        push_cast; ring

theorem tau_one (n x : ℕ) : tauN n x (fun _ => 1) ((n:ℂ)+1) =
    ((∑ a ∈ Finset.range (n+1), (x.choose a : ℝ) * (n:ℝ)^(x-a) : ℝ) : ℂ) := by
  rw [tauN]; push_cast
  apply Finset.sum_congr rfl
  intro a _
  rw [cN_one]
  simp only [Finset.prod_const, Finset.card_range]
  have : ((-1:ℂ))^a * (-1)^a = 1 := by rw [← mul_pow]; simp
  linear_combination (x.choose a : ℂ) * (n:ℂ)^(x-a) * this

theorem GG_zero (n x : ℕ) : GG n x 0 = (((((n:ℝ)+1)^2)^x * limL n x : ℝ) : ℂ) := by
  have h1 : ∀ i : Fin (n+1), zz (0 : Fin n → ℝ) i = 1 := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [zz]
  have h2 : zn (0 : Fin n → ℝ) = fun _ => 1 := by funext i; simp [zn, h1]
  have h3 : ∑ i, zz (0 : Fin n → ℝ) i = (n:ℂ)+1 := by simp [h1]
  have h4 : ((starRingEnd ℂ) ((n:ℂ)+1))^x = (((((n:ℝ)+1)^x : ℝ)) : ℂ) := by simp
  rw [GG, h2, h3, tau_one, h4, ← Complex.ofReal_mul]
  congr 1
  rw [limL, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  by_cases hj : j ≤ x
  · have hD : ((n:ℝ)+1) ≠ 0 := by positivity
    have e1 : (1 - 1/((n+1:ℕ):ℝ)) = (n:ℝ) / ((n:ℝ)+1) := by push_cast; field_simp; ring
    have e2 : ((n:ℝ)+1)^x = ((n:ℝ)+1)^j * ((n:ℝ)+1)^(x-j) := by rw [← pow_add]; congr 1; omega
    rw [e1, div_pow, div_pow, one_pow, ← pow_mul, mul_comm 2 x, pow_mul, sq, e2]
    push_cast
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem key_lim (n x : ℕ) : Filter.Tendsto (fun k : ℕ => AA n k * (hCount n (k+1+x) x : ℝ) * KK n) Filter.atTop
    (nhds ((((n:ℝ)+1)^2)^x * limL n x * Cn n)) := by
  have h := lap (GG n x) (GG_cont n x)
  have h2 := (Complex.continuous_re.tendsto _).comp h
  rw [GG_zero, ← Complex.ofReal_mul, Complex.ofReal_re] at h2
  refine h2.congr (fun k => ?_)
  simp only [Function.comp]
  rw [← hC_int n (k+1) x]
  have : ((hCount n (k+1+x) x : ℂ) * (((n+1).factorial : ℂ) * (2 * Real.pi : ℂ)^n)) =
      (((hCount n (k+1+x) x : ℝ) * KK n : ℝ) : ℂ) := by rw [KK]; push_cast; ring
  rw [this, ← Complex.ofReal_mul, Complex.ofReal_re, AA]; ring

theorem limL_zero (n : ℕ) : limL n 0 = 1 := by
  rw [limL, Finset.sum_range_succ']; simp

theorem key_lim0 (n : ℕ) : Filter.Tendsto (fun k : ℕ => AA n k * (increasingAvoidance (k+1) (n+1) : ℝ) * KK n) Filter.atTop
    (nhds (Cn n)) := by
  have h := key_lim n 0
  simp only [limL_zero, pow_zero, one_mul, hCount_zero, Nat.add_zero] at h
  exact h

theorem Nn_eq (n : ℕ) : 2 * Nn n = n * (n+1) := by
  have : Nn n = ∑ i ∈ Finset.range (n+1), i := by
    rw [Nn, ← Finset.sum_range_reflect, Finset.sum_range]
    apply Finset.sum_congr rfl; intro i _
    rw [Fin.card_Ioi]
  rw [this, mul_comm, Finset.sum_range_id_mul_two]; simp; ring

theorem AA_eq (n k : ℕ) : AA n k = ((k+1:ℕ):ℝ)^((((n+1:ℕ):ℝ)^2 - 1)/2) / (((n+1:ℕ):ℝ)^2)^(k+1) := by
  have hk : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
  have h : (2:ℝ) * (Nn n : ℝ) = n * (n+1) := by exact_mod_cast Nn_eq n
  rw [AA, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast _ (Nn n), ← Real.rpow_mul hk.le, ← Real.rpow_add hk]
  congr 1
  · congr 1; push_cast; linarith
  · push_cast; rfl

theorem regev_gen (n : ℕ) : ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun m : ℕ =>
    (increasingAvoidance m (n+1) : ℝ) / (((n+1:ℕ):ℝ)^2)^m * (m:ℝ)^((((n+1:ℕ):ℝ)^2 - 1)/2))
    Filter.atTop (nhds c) := by
  refine ⟨Cn n / KK n, div_pos (Cn_pos n) (KK_pos n), ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine ((key_lim0 n).div_const (KK n)).congr (fun k => ?_)
  have := (KK_pos n).ne'
  rw [mul_div_assoc, div_self this, mul_one, AA_eq]; ring

/-- Regev's asymptotic (up to the constant), case D = e+2 ≥ 2. Deep input (RSK + hook formula +
Riemann-sum asymptotics). -/
theorem regev_succ (e : ℕ) : ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun m : ℕ =>
    (increasingAvoidance m (e+1+1) : ℝ) / (((e+1+1:ℕ):ℝ)^2)^m * (m:ℝ)^((((e+1+1:ℕ):ℝ)^2 - 1)/2))
    Filter.atTop (nhds c) := by
  exact regev_gen (e+1)

/-- Regev's asymptotic (up to the constant). -/
theorem regev (e : ℕ) : ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun m : ℕ =>
    (increasingAvoidance m (e+1) : ℝ) / (((e+1:ℕ):ℝ)^2)^m * (m:ℝ)^((((e+1:ℕ):ℝ)^2 - 1)/2))
    Filter.atTop (nhds c) := by
  cases e with
  | zero => exact regev_zero
  | succ e => exact regev_succ e

theorem binom_sum_one (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n+1), (n.choose m : ℝ) * p^m * (1-p)^(n-m) = 1 := by
  have := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ n)
  simpa [Polynomial.eval_finsetSum, bernsteinPolynomial] using this

theorem binom_var (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n+1), ((n:ℝ) * p - m)^2 * ((n.choose m : ℝ) * p^m * (1-p)^(n-m)) =
      n * p * (1 - p) := by
  have := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ n)
  simpa [Polynomial.eval_finsetSum, bernsteinPolynomial, mul_assoc] using this

theorem binom_geom (n : ℕ) (p t : ℝ) :
    ∑ m ∈ Finset.range (n+1), t^m * ((n.choose m : ℝ) * p^m * (1-p)^(n-m)) = (p*t + (1-p))^n := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_pow]; ring

theorem u_upper (u : ℕ → ℝ) (hu : ∀ m, 0 < u m) (a : ℝ) (ha : 0 ≤ a) (c : ℝ)
    (h : Filter.Tendsto (fun m : ℕ => u m * (m:ℝ)^a) Filter.atTop (nhds c)) :
    ∃ U, 0 ≤ U ∧ ∀ m, u m ≤ U := by
  obtain ⟨B, hB⟩ := h.bddAbove_range
  refine ⟨max (max (u 0) B) 0, le_max_right _ _, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · have h1 : u m * (m:ℝ)^a ≤ B := hB ⟨m, rfl⟩
    have h2 : (1:ℝ) ≤ (m:ℝ)^a := Real.one_le_rpow (by exact_mod_cast hm) ha
    have h3 : u m ≤ u m * (m:ℝ)^a := by
      have := hu m; nlinarith
    exact le_trans (le_trans h3 h1) (le_trans (le_max_right _ _) (le_max_left _ _))

theorem u_lower_inv (u : ℕ → ℝ) (hu : ∀ m, 0 < u m) (a : ℝ) (c : ℝ) (hc : 0 < c)
    (h : Filter.Tendsto (fun m : ℕ => u m * (m:ℝ)^a) Filter.atTop (nhds c)) :
    ∀ᶠ n : ℕ in Filter.atTop, 1 / u n ≤ (2/c) * (n:ℝ)^a := by
  filter_upwards [h.eventually (lt_mem_nhds (a := c/2) (by linarith))] with n hn
  have hun := hu n
  rw [div_le_iff₀ hun]
  have : c / 2 * (2 / c) = 1 := by field_simp
  nlinarith [show (0:ℝ) < 2 / c by positivity]

theorem ratio_bound (u : ℕ → ℝ) (hu : ∀ m, 0 < u m) (a : ℝ) (ha : 0 ≤ a) (c : ℝ) (hc : 0 < c)
    (h : Filter.Tendsto (fun m : ℕ => u m * (m:ℝ)^a) Filter.atTop (nhds c))
    (p : ℝ) (hp0 : 0 < p) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ, p/4 * n ≤ m →
      |u m / u n - p^(-a)| ≤ K := by
  obtain ⟨B, hB⟩ := h.bddAbove_range
  have hpa : 0 < p^(-a) := Real.rpow_pos_of_pos hp0 _
  refine ⟨max B 0 * (2/c) * (4/p)^a + p^(-a), by positivity, ?_⟩
  filter_upwards [h.eventually (lt_mem_nhds (a := c/2) (by linarith)),
    Filter.eventually_gt_atTop 0] with n hn hn0
  intro m hm
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hmr : (0:ℝ) < m := by nlinarith
  have hum := hu m
  have hun := hu n
  have hma : 0 < (m:ℝ)^a := Real.rpow_pos_of_pos hmr a
  have hna : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hnr a
  have key : u m / u n = (u m * (m:ℝ)^a) / (u n * (n:ℝ)^a) * ((n:ℝ)/m)^a := by
    rw [Real.div_rpow hnr.le hmr.le]
    field_simp
  have h1 : (u m * (m:ℝ)^a) / (u n * (n:ℝ)^a) ≤ max B 0 * (2/c) := by
    rw [div_le_iff₀ (by positivity)]
    have hb : u m * (m:ℝ)^a ≤ max B 0 := le_trans (hB ⟨m, rfl⟩) (le_max_left _ _)
    have : max B 0 * (2/c) * (c/2) = max B 0 := by field_simp
    nlinarith [le_max_right B 0, show (0:ℝ) ≤ max B 0 * (2/c) by positivity]
  have h2 : ((n:ℝ)/m)^a ≤ (4/p)^a := by
    apply Real.rpow_le_rpow (by positivity) _ ha
    rw [div_le_div_iff₀ hmr hp0]; linarith
  have h3 : u m / u n ≤ max B 0 * (2/c) * (4/p)^a := by
    rw [key]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : 0 ≤ u m / u n := by positivity
  rw [abs_le]; constructor <;> linarith

theorem ratio_close (u : ℕ → ℝ) (hu : ∀ m, 0 < u m) (a : ℝ) (ha : 0 ≤ a) (c : ℝ) (hc : 0 < c)
    (h : Filter.Tendsto (fun m : ℕ => u m * (m:ℝ)^a) Filter.atTop (nhds c))
    (p : ℝ) (hp0 : 0 < p) (η : ℝ) (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ, |(m:ℝ)/n - p| < δ →
      |u m / u n - p^(-a)| < η := by
  set P := p^(-a) with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hp0 _
  have hcont : ContinuousAt (fun x : ℝ => x^(-a)) p :=
    Real.continuousAt_rpow_const _ _ (Or.inl hp0.ne')
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.continuousAt_iff.mp hcont (η/2) (by linarith)
  set η2 := η / (2 * (P + η/2) + 1) with hη2
  have hη2pos : 0 < η2 := by positivity
  have hη2b : η2 * (P + η/2) ≤ η/2 := by
    rw [hη2, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set ζ := min (c/2) (η2 * c / 4) with hζ
  have hζpos : 0 < ζ := by positivity
  obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.mp h ζ hζpos
  refine ⟨min δ1 (p/2), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (M0 + ⌈2 * M0 / p⌉₊ + 1)] with n hn
  intro m hmc
  have hc1 : |(m:ℝ)/n - p| < δ1 := lt_of_lt_of_le hmc (min_le_left _ _)
  have hc2 : |(m:ℝ)/n - p| < p/2 := lt_of_lt_of_le hmc (min_le_right _ _)
  have hnr : (0:ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hmn : p/2 * n < m := by
    have := (abs_lt.mp hc2).1
    have h' : p/2 < (m:ℝ)/n := by linarith
    rwa [lt_div_iff₀ hnr] at h'
  have hmr : (0:ℝ) < m := by nlinarith
  have hnM : M0 ≤ n := by omega
  have hmM : M0 ≤ m := by
    have h1 : (2 * M0 / p : ℝ) ≤ n := by
      have := Nat.le_ceil (2 * (M0:ℝ) / p)
      have h2 : (⌈2 * (M0:ℝ) / p⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈2 * (M0:ℝ) / p⌉₊ ≤ n)
      linarith
    rw [div_le_iff₀ hp0] at h1
    have : (M0:ℝ) < m := by nlinarith
    exact_mod_cast this.le
  have Gm := hM0 m hmM
  have Gn := hM0 n hnM
  rw [Real.dist_eq] at Gm Gn
  have hum := hu m
  have hun := hu n
  have hma : 0 < (m:ℝ)^a := Real.rpow_pos_of_pos hmr a
  have hna : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hnr a
  set X := ((m:ℝ)/n)^(-a) with hX
  have hX0 : 0 ≤ X := by positivity
  have hXP : |X - P| < η/2 := by
    have := hδ1' (x := (m:ℝ)/n) (by rw [Real.dist_eq]; exact hc1)
    rwa [Real.dist_eq] at this
  have key : u m / u n = (u m * (m:ℝ)^a) / (u n * (n:ℝ)^a) * X := by
    rw [hX, Real.rpow_neg (by positivity), Real.div_rpow hmr.le hnr.le]
    field_simp
  set R := (u m * (m:ℝ)^a) / (u n * (n:ℝ)^a) with hR
  have hζ1 : ζ ≤ c/2 := min_le_left _ _
  have hζ2 : ζ ≤ η2 * c / 4 := min_le_right _ _
  have hGn : c/2 ≤ u n * (n:ℝ)^a := by
    have := (abs_lt.mp Gn).1; linarith
  have hR1 : |R - 1| ≤ η2 := by
    rw [hR, div_sub_one (by positivity), abs_div, abs_of_pos (by positivity : 0 < u n * (n:ℝ)^a),
      div_le_iff₀ (by positivity)]
    have : |u m * (m:ℝ)^a - u n * (n:ℝ)^a| ≤ 2 * ζ := by
      rw [abs_le]; constructor <;> linarith [(abs_lt.mp Gm).1, (abs_lt.mp Gm).2, (abs_lt.mp Gn).1, (abs_lt.mp Gn).2]
    nlinarith
  rw [key]
  have e : R * X - P = (R - 1) * X + (X - P) := by ring
  rw [e]
  calc |(R - 1) * X + (X - P)| ≤ |(R - 1) * X| + |X - P| := abs_add_le _ _
    _ = |R - 1| * X + |X - P| := by rw [abs_mul, abs_of_nonneg hX0]
    _ < η2 * (P + η/2) + η/2 := by
        have hXb : X ≤ P + η/2 := by linarith [(abs_lt.mp hXP).2]
        have : |R - 1| * X ≤ η2 * (P + η/2) :=
          mul_le_mul hR1 hXb hX0 hη2pos.le
        linarith
    _ ≤ η := by linarith

theorem rpow_geom_tendsto (a r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun n : ℕ => (n:ℝ)^a * r^n) Filter.atTop (nhds 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one (⌈a⌉₊) (r := r)
    (by rw [abs_of_nonneg hr0]; exact hr1)
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) _ h
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (Nat.le_ceil a)

/-- Generic binomial concentration lemma. -/
theorem binom_ratio_lim (u : ℕ → ℝ) (hu : ∀ m, 0 < u m) (a : ℝ) (ha : 0 ≤ a) (c : ℝ) (hc : 0 < c)
    (h : Filter.Tendsto (fun m : ℕ => u m * (m:ℝ)^a) Filter.atTop (nhds c))
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun n : ℕ => ∑ m ∈ Finset.range (n+1),
      (n.choose m : ℝ) * p^m * (1-p)^(n-m) * u m / u n) Filter.atTop (nhds (p^(-a))) := by
  obtain ⟨U, hU0, hU⟩ := u_upper u hu a ha c h
  have hB := u_lower_inv u hu a c hc h
  obtain ⟨K, hK0, hK⟩ := ratio_bound u hu a ha c hc h p hp0
  set θ : ℝ := p/4 with hθ
  set r : ℝ := (2:ℝ)^θ * (p/2 + (1-p)) with hr
  have hr0 : 0 ≤ r := by rw [hr]; apply mul_nonneg (by positivity); linarith
  have h2θ : (2:ℝ)^θ ≤ 1 + θ := by
    have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) (p := θ) (by rw [hθ]; positivity)
      (by rw [hθ]; linarith)
    norm_num at this; linarith
  have hr1 : r < 1 := by
    rw [hr]
    calc (2:ℝ)^θ * (p/2 + (1-p)) ≤ (1 + θ) * (p/2 + (1-p)) :=
          mul_le_mul_of_nonneg_right h2θ (by linarith)
      _ < 1 := by rw [hθ]; nlinarith
  have hpa : 0 < p^(-a) := Real.rpow_pos_of_pos hp0 _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hD⟩ := ratio_close u hu a ha c hc h p hp0 (ε/2) (by linarith)
  have T1 : Filter.Tendsto (fun n : ℕ => K * (p*(1-p)) / δ^2 * (1 / (n:ℝ))) Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K * (p*(1-p)) / δ^2)
    simpa using this
  have T2 : Filter.Tendsto (fun n : ℕ => U*(2/c) * ((n:ℝ)^a * r^n) + p^(-a) * r^n)
      Filter.atTop (nhds 0) := by
    have h1 := (rpow_geom_tendsto a r hr0 hr1).const_mul (U*(2/c))
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (p^(-a))
    simpa using h1.add h2
  have ev := hB.and (hK.and (hD.and ((T1.eventually (gt_mem_nhds (a := ε/4) (by linarith))).and
    ((T2.eventually (gt_mem_nhds (a := ε/4) (by linarith))).and (Filter.eventually_gt_atTop 0)))))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hN n hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast h6
  rw [Real.dist_eq]
  set b : ℕ → ℝ := fun m => (n.choose m : ℝ) * p^m * (1-p)^(n-m) with hb
  have hb0 : ∀ m ∈ Finset.range (n+1), 0 ≤ b m := fun m hm => by
    simp only [hb]; apply mul_nonneg (mul_nonneg (by positivity) (by positivity))
    apply pow_nonneg; linarith
  have hsum : (∑ m ∈ Finset.range (n+1), (n.choose m : ℝ) * p^m * (1-p)^(n-m) * u m / u n) - p^(-a)
      = ∑ m ∈ Finset.range (n+1), b m * (u m / u n - p^(-a)) := by
    have hs1 := binom_sum_one n p
    have : ∑ m ∈ Finset.range (n+1), b m * (u m / u n - p^(-a)) =
        ∑ m ∈ Finset.range (n+1), b m * u m / u n - ∑ m ∈ Finset.range (n+1), b m * p^(-a) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro m _; ring
    rw [this, ← Finset.sum_mul, hs1, one_mul]
  set C : ℝ := U*(2/c)*(n:ℝ)^a + p^(-a) with hC
  have hpt : ∀ m ∈ Finset.range (n+1), |u m / u n - p^(-a)| ≤
      ε/2 + K / (δ * n)^2 * ((n:ℝ)*p - m)^2 + C * ((2:ℝ)^θ)^n * (1/2)^m := by
    intro m hm
    have hT2 : 0 ≤ K / (δ * n)^2 * ((n:ℝ)*p - m)^2 := by positivity
    have hT3 : 0 ≤ C * ((2:ℝ)^θ)^n * (1/2)^m := by rw [hC]; positivity
    by_cases hlow : (m:ℝ) < θ * n
    · have hind : 1 ≤ ((2:ℝ)^θ)^n * (1/2)^m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div, inv_pow,
          ← Real.rpow_natCast 2 m, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
        apply Real.one_le_rpow (by norm_num); linarith
      have hum : u m / u n ≤ U*(2/c)*(n:ℝ)^a := by
        rw [div_eq_mul_one_div, mul_assoc]
        exact mul_le_mul (hU m) h1 (by have := hu n; positivity) hU0
      have : |u m / u n - p^(-a)| ≤ C := by
        rw [hC, abs_le]
        have := (hu m); have := (hu n)
        constructor
        · have : 0 ≤ u m / u n := by positivity
          nlinarith [show 0 ≤ U*(2/c)*(n:ℝ)^a by positivity]
        · linarith
      have hC0 : 0 ≤ C := by rw [hC]; positivity
      calc |u m / u n - p^(-a)| ≤ C := this
        _ = C * 1 := by ring
        _ ≤ C * (((2:ℝ)^θ)^n * (1/2)^m) := mul_le_mul_of_nonneg_left hind hC0
        _ ≤ _ := by rw [← mul_assoc]; linarith
    · push_neg at hlow
      by_cases hclose : |(m:ℝ)/n - p| < δ
      · have := h3 m hclose; linarith
      · push_neg at hclose
        have hk := h2 m hlow
        have hge : 1 ≤ ((n:ℝ)*p - m)^2 / (δ * n)^2 := by
          rw [le_div_iff₀ (by positivity), one_mul]
          have : δ * n ≤ |(n:ℝ)*p - m| := by
            have e1 : (m:ℝ)/n - p = -(((n:ℝ)*p - m) / n) := by field_simp; ring
            rw [e1, abs_neg, abs_div, abs_of_pos hnpos, le_div_iff₀ hnpos] at hclose
            linarith
          calc (δ * n)^2 ≤ |(n:ℝ)*p - m|^2 := pow_le_pow_left₀ (by positivity) this 2
            _ = ((n:ℝ)*p - m)^2 := sq_abs _
        have : K ≤ K / (δ * n)^2 * ((n:ℝ)*p - m)^2 := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          nlinarith
        linarith
  have hfinal : ∑ m ∈ Finset.range (n+1), b m *
      (ε/2 + K / (δ * n)^2 * ((n:ℝ)*p - m)^2 + C * ((2:ℝ)^θ)^n * (1/2)^m) =
      ε/2 + K * (p*(1-p)) / δ^2 * (1 / (n:ℝ)) + C * r^n := by
    have e1 := binom_sum_one n p
    have e2 := binom_var n p
    have e3 := binom_geom n p (1/2)
    simp only [mul_add, Finset.sum_add_distrib]
    have s1 : ∑ m ∈ Finset.range (n+1), b m * (ε/2) = ε/2 := by
      rw [← Finset.sum_mul, e1, one_mul]
    have s2 : ∑ m ∈ Finset.range (n+1), b m * (K / (δ * n)^2 * ((n:ℝ)*p - m)^2) =
        K / (δ * n)^2 * (n * p * (1-p)) := by
      rw [← e2, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    have s3 : ∑ m ∈ Finset.range (n+1), b m * (C * ((2:ℝ)^θ)^n * (1/2)^m) =
        C * ((2:ℝ)^θ)^n * (p * (1/2) + (1-p))^n := by
      rw [← e3, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [s1, s2, s3, hr, mul_pow, show p * (1/2) + (1-p) = p/2 + (1-p) by ring]
    have hn0 : (n:ℝ) ≠ 0 := hnpos.ne'
    have hδ0 : δ ≠ 0 := hδ.ne'
    have hk : K / (δ^2 * n^2) * (n * p * (1-p)) = K * (p*(1-p)) / δ^2 * (1 / (n:ℝ)) := by
      field_simp
    rw [hk, mul_pow]
    ring
  rw [hsum]
  calc |∑ m ∈ Finset.range (n+1), b m * (u m / u n - p^(-a))|
      ≤ ∑ m ∈ Finset.range (n+1), |b m * (u m / u n - p^(-a))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m ∈ Finset.range (n+1), b m * |u m / u n - p^(-a)| := by
        apply Finset.sum_congr rfl; intro m hm; rw [abs_mul, abs_of_nonneg (hb0 m hm)]
    _ ≤ ∑ m ∈ Finset.range (n+1), b m *
        (ε/2 + K / (δ * n)^2 * ((n:ℝ)*p - m)^2 + C * ((2:ℝ)^θ)^n * (1/2)^m) := by
        apply Finset.sum_le_sum; intro m hm
        exact mul_le_mul_of_nonneg_left (hpt m hm) (hb0 m hm)
    _ = ε/2 + K * (p*(1-p)) / δ^2 * (1 / (n:ℝ)) + C * r^n := hfinal
    _ < ε := by
        have : C * r^n = U*(2/c) * ((n:ℝ)^a * r^n) + p^(-a) * r^n := by rw [hC]; ring
        rw [this]; linarith

theorem S1_lim (e : ℕ) :
    Filter.Tendsto (fun n : ℕ => (∑ m ∈ Finset.range (n+1),
      ((n.choose m * increasingAvoidance m (e+1) : ℕ) : ℝ)) / mainBase e n)
      Filter.atTop (nhds (polyConst e)) := by
  obtain ⟨c, hc, hreg⟩ := regev e
  set D : ℝ := ((e+1:ℕ):ℝ) with hD
  have hDpos : (0:ℝ) < D := by rw [hD]; positivity
  have hD1 : (1:ℝ) ≤ D := by rw [hD]; exact_mod_cast (by omega : 1 ≤ e+1)
  set u : ℕ → ℝ := fun m => (increasingAvoidance m (e+1) : ℝ) / (D^2)^m with hu
  have hupos : ∀ m, 0 < u m := fun m => by
    have := increasingAvoidance_pos m (e+1) (by omega)
    simp only [hu]; positivity
  have ha : (0:ℝ) ≤ (D^2 - 1)/2 := by nlinarith
  have hp0 : (0:ℝ) < D^2/(D^2+1) := by positivity
  have hp1 : D^2/(D^2+1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have key := binom_ratio_lim u hupos _ ha c hc hreg _ hp0 hp1
  have hpc : polyConst e = (D^2/(D^2+1))^(-((D^2-1)/2)) := by
    unfold polyConst; rw [← hD]; congr 1; ring
  rw [hpc]
  refine key.congr' (Filter.Eventually.of_forall fun n => ?_)
  simp only [hu, mainBase]
  rw [← hD, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ n := by simp at hm; omega
  have hIn := increasingAvoidance_pos n (e+1) (by omega)
  have hq : 1 - D^2/(D^2+1) = 1/(D^2+1) := by field_simp; ring
  rw [hq]
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  simp only [Nat.add_sub_cancel_left]
  have hD0 : D ≠ 0 := hDpos.ne'
  have hq0 : D^2 + 1 ≠ 0 := by positivity
  have hI0 : (increasingAvoidance (m+k) (e+1) : ℝ) ≠ 0 := by exact_mod_cast hIn.ne'
  push_cast
  simp only [div_pow, one_pow, pow_add]
  field_simp

theorem hCount_le (e m x : ℕ) : hCount e m x ≤ increasingAvoidance m (e+1) := by
  classical
  rw [increasingAvoidance_eq]
  unfold hCount
  apply Finset.card_le_card
  intro σ hσ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
  convert hσ.1

theorem v_upper (v : ℕ → ℝ) (hv : ∀ m, 0 ≤ v m) (a : ℝ) (ha : 0 ≤ a) (c : ℝ)
    (h : Filter.Tendsto (fun m : ℕ => v m * (m:ℝ)^a) Filter.atTop (nhds c)) :
    ∃ U, 0 ≤ U ∧ ∀ m, v m ≤ U := by
  obtain ⟨B, hB⟩ := h.bddAbove_range
  refine ⟨max (max (v 0) B) 0, le_max_right _ _, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · have h1 : v m * (m:ℝ)^a ≤ B := hB ⟨m, rfl⟩
    have h2 : (1:ℝ) ≤ (m:ℝ)^a := Real.one_le_rpow (by exact_mod_cast hm) ha
    have h3 : v m ≤ v m * (m:ℝ)^a := by
      have := hv m; nlinarith
    exact le_trans (le_trans h3 h1) (le_trans (le_max_right _ _) (le_max_left _ _))

theorem ratio_bound2 (u v : ℕ → ℝ) (hu : ∀ m, 0 < u m) (hv : ∀ m, 0 ≤ v m) (a : ℝ) (ha : 0 ≤ a)
    (c c' : ℝ) (hc : 0 < c) (hc' : 0 ≤ c')
    (h : Filter.Tendsto (fun m : ℕ => u m * (m:ℝ)^a) Filter.atTop (nhds c))
    (h' : Filter.Tendsto (fun m : ℕ => v m * (m:ℝ)^a) Filter.atTop (nhds c'))
    (p : ℝ) (hp0 : 0 < p) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ, p/4 * n ≤ m →
      |v m / u n - p^(-a) * (c'/c)| ≤ K := by
  obtain ⟨B, hB⟩ := h'.bddAbove_range
  have hpa : 0 < p^(-a) := Real.rpow_pos_of_pos hp0 _
  refine ⟨max B 0 * (2/c) * (4/p)^a + p^(-a) * (c'/c), by positivity, ?_⟩
  filter_upwards [h.eventually (lt_mem_nhds (a := c/2) (by linarith)),
    Filter.eventually_gt_atTop 0] with n hn hn0
  intro m hm
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hmr : (0:ℝ) < m := by nlinarith
  have hum := hv m
  have hun := hu n
  have hma : 0 < (m:ℝ)^a := Real.rpow_pos_of_pos hmr a
  have hna : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hnr a
  have key : v m / u n = (v m * (m:ℝ)^a) / (u n * (n:ℝ)^a) * ((n:ℝ)/m)^a := by
    rw [Real.div_rpow hnr.le hmr.le]
    field_simp
  have h1 : (v m * (m:ℝ)^a) / (u n * (n:ℝ)^a) ≤ max B 0 * (2/c) := by
    rw [div_le_iff₀ (by positivity)]
    have hb : v m * (m:ℝ)^a ≤ max B 0 := le_trans (hB ⟨m, rfl⟩) (le_max_left _ _)
    have : max B 0 * (2/c) * (c/2) = max B 0 := by field_simp
    nlinarith [le_max_right B 0, show (0:ℝ) ≤ max B 0 * (2/c) by positivity]
  have h2 : ((n:ℝ)/m)^a ≤ (4/p)^a := by
    apply Real.rpow_le_rpow (by positivity) _ ha
    rw [div_le_div_iff₀ hmr hp0]; linarith
  have h3 : v m / u n ≤ max B 0 * (2/c) * (4/p)^a := by
    rw [key]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : 0 ≤ v m / u n := by positivity
  have h5 : 0 ≤ p^(-a) * (c'/c) := by positivity
  rw [abs_le]; constructor <;> linarith

theorem ratio_close2 (u v : ℕ → ℝ) (hu : ∀ m, 0 < u m) (hv : ∀ m, 0 ≤ v m) (a : ℝ) (ha : 0 ≤ a)
    (c c' : ℝ) (hc : 0 < c) (hc' : 0 ≤ c')
    (h : Filter.Tendsto (fun m : ℕ => u m * (m:ℝ)^a) Filter.atTop (nhds c))
    (h' : Filter.Tendsto (fun m : ℕ => v m * (m:ℝ)^a) Filter.atTop (nhds c'))
    (p : ℝ) (hp0 : 0 < p) (η : ℝ) (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ, |(m:ℝ)/n - p| < δ →
      |v m / u n - p^(-a) * (c'/c)| < η := by
  set P := p^(-a) with hPdef
  set t := c'/c with ht
  have ht0 : 0 ≤ t := by positivity
  have hP : 0 < P := Real.rpow_pos_of_pos hp0 _
  have hcont : ContinuousAt (fun x : ℝ => x^(-a)) p :=
    Real.continuousAt_rpow_const _ _ (Or.inl hp0.ne')
  set η1 := η / (2 * (t + 1)) with hη1
  have hη1pos : 0 < η1 := by positivity
  have hη1b : t * η1 ≤ η/2 := by
    rw [hη1, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hη1c : η1 ≤ η/2 := by
    rw [hη1, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.continuousAt_iff.mp hcont η1 hη1pos
  set η2 := η / (2 * (P + η/2) + 1) with hη2
  have hη2pos : 0 < η2 := by positivity
  have hη2b : η2 * (P + η/2) ≤ η/2 := by
    rw [hη2, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set ζ := min (c/2) (η2 * c^2 / (2 * (c + c') + 1)) with hζ
  have hζpos : 0 < ζ := by positivity
  obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.mp h ζ hζpos
  obtain ⟨M1, hM1⟩ := Metric.tendsto_atTop.mp h' ζ hζpos
  refine ⟨min δ1 (p/2), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (M0 + M1 + ⌈2 * (M0 + M1) / p⌉₊ + 1)] with n hn
  intro m hmc
  have hc1 : |(m:ℝ)/n - p| < δ1 := lt_of_lt_of_le hmc (min_le_left _ _)
  have hc2 : |(m:ℝ)/n - p| < p/2 := lt_of_lt_of_le hmc (min_le_right _ _)
  have hnr : (0:ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hmn : p/2 * n < m := by
    have := (abs_lt.mp hc2).1
    have h' : p/2 < (m:ℝ)/n := by linarith
    rwa [lt_div_iff₀ hnr] at h'
  have hmr : (0:ℝ) < m := by nlinarith
  have hnM : M0 ≤ n := by omega
  have hmM : M1 ≤ m := by
    have h1 : (2 * (M0 + M1) / p : ℝ) ≤ n := by
      have := Nat.le_ceil (2 * ((M0:ℝ) + M1) / p)
      have h2 : (⌈2 * ((M0:ℝ) + M1) / p⌉₊ : ℝ) ≤ n := by
        exact_mod_cast (by omega : ⌈2 * ((M0:ℝ) + M1) / p⌉₊ ≤ n)
      push_cast at this ⊢
      linarith
    rw [div_le_iff₀ hp0] at h1
    have : (M1:ℝ) < m := by
      have : (0:ℝ) ≤ M0 := by positivity
      nlinarith
    exact_mod_cast this.le
  have Gm := hM1 m hmM
  have Gn := hM0 n hnM
  rw [Real.dist_eq] at Gm Gn
  have hum := hv m
  have hun := hu n
  have hma : 0 < (m:ℝ)^a := Real.rpow_pos_of_pos hmr a
  have hna : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hnr a
  set X := ((m:ℝ)/n)^(-a) with hX
  have hX0 : 0 ≤ X := by positivity
  have hXP : |X - P| < η1 := by
    have := hδ1' (x := (m:ℝ)/n) (by rw [Real.dist_eq]; exact hc1)
    rwa [Real.dist_eq] at this
  have key : v m / u n = (v m * (m:ℝ)^a) / (u n * (n:ℝ)^a) * X := by
    rw [hX, Real.rpow_neg (by positivity), Real.div_rpow hmr.le hnr.le]
    field_simp
  set A := v m * (m:ℝ)^a with hA
  set B := u n * (n:ℝ)^a with hB
  have hζ1 : ζ ≤ c/2 := min_le_left _ _
  have hζ2 : ζ ≤ η2 * c^2 / (2 * (c + c') + 1) := min_le_right _ _
  have hGn : c/2 ≤ B := by
    have := (abs_lt.mp Gn).1; linarith
  have hBpos : 0 < B := by linarith
  have hR1 : |A / B - t| ≤ η2 := by
    have e1 : A / B - t = (c * (A - c') - c' * (B - c)) / (B * c) := by
      rw [ht]; field_simp; ring
    rw [e1, abs_div, abs_of_pos (by positivity : 0 < B * c), div_le_iff₀ (by positivity)]
    have hAc : |A - c'| < ζ := Gm
    have hBc : |B - c| < ζ := Gn
    have : |c * (A - c') - c' * (B - c)| ≤ c * ζ + c' * ζ := by
      calc |c * (A - c') - c' * (B - c)| ≤ |c * (A - c')| + |c' * (B - c)| := abs_sub _ _
        _ = c * |A - c'| + c' * |B - c| := by
            rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hc']
        _ ≤ c * ζ + c' * ζ := by
            have := mul_le_mul_of_nonneg_left hBc.le hc'
            have := mul_le_mul_of_nonneg_left hAc.le hc.le
            linarith
    have h3 : ζ * (2 * (c + c') + 1) ≤ η2 * c^2 :=
      (le_div_iff₀ (by positivity : (0:ℝ) < 2 * (c + c') + 1)).mp hζ2
    have h4 : η2 * (c^2/2) ≤ η2 * (B * c) := by
      apply mul_le_mul_of_nonneg_left _ hη2pos.le
      have := mul_le_mul_of_nonneg_right hGn hc.le
      calc c^2/2 = c/2 * c := by ring
        _ ≤ B * c := this
    have h5 : (c + c') * ζ ≤ η2 * (c^2/2) := by
      linarith
    linarith
  rw [key]
  have e : A / B * X - P * t = (A / B - t) * X + t * (X - P) := by ring
  rw [e]
  calc |(A / B - t) * X + t * (X - P)| ≤ |(A / B - t) * X| + |t * (X - P)| := abs_add_le _ _
    _ = |A / B - t| * X + t * |X - P| := by rw [abs_mul, abs_mul, abs_of_nonneg hX0, abs_of_nonneg ht0]
    _ ≤ η2 * (P + η/2) + t * η1 := by
        have hXb : X ≤ P + η/2 := by linarith [(abs_lt.mp hXP).2]
        have : |A / B - t| * X ≤ η2 * (P + η/2) :=
          mul_le_mul hR1 hXb hX0 hη2pos.le
        have : t * |X - P| ≤ t * η1 := mul_le_mul_of_nonneg_left hXP.le ht0
        linarith
    _ < η := by
        have : t * η1 < η/2 := by
          rw [hη1, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith

theorem binom_ratio_lim2 (u v : ℕ → ℝ) (hu : ∀ m, 0 < u m) (hv : ∀ m, 0 ≤ v m) (a : ℝ) (ha : 0 ≤ a)
    (c c' : ℝ) (hc : 0 < c) (hc' : 0 ≤ c')
    (h : Filter.Tendsto (fun m : ℕ => u m * (m:ℝ)^a) Filter.atTop (nhds c))
    (h' : Filter.Tendsto (fun m : ℕ => v m * (m:ℝ)^a) Filter.atTop (nhds c'))
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun n : ℕ => ∑ m ∈ Finset.range (n+1),
      (n.choose m : ℝ) * p^m * (1-p)^(n-m) * v m / u n) Filter.atTop (nhds ((p^(-a) * (c'/c)))) := by
  obtain ⟨U, hU0, hU⟩ := v_upper v hv a ha c' h'
  have hB := u_lower_inv u hu a c hc h
  obtain ⟨K, hK0, hK⟩ := ratio_bound2 u v hu hv a ha c c' hc hc' h h' p hp0
  set θ : ℝ := p/4 with hθ
  set r : ℝ := (2:ℝ)^θ * (p/2 + (1-p)) with hr
  have hr0 : 0 ≤ r := by rw [hr]; apply mul_nonneg (by positivity); linarith
  have h2θ : (2:ℝ)^θ ≤ 1 + θ := by
    have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) (p := θ) (by rw [hθ]; positivity)
      (by rw [hθ]; linarith)
    norm_num at this; linarith
  have hr1 : r < 1 := by
    rw [hr]
    calc (2:ℝ)^θ * (p/2 + (1-p)) ≤ (1 + θ) * (p/2 + (1-p)) :=
          mul_le_mul_of_nonneg_right h2θ (by linarith)
      _ < 1 := by rw [hθ]; nlinarith
  have hpa : 0 ≤ (p^(-a) * (c'/c)) := mul_nonneg (Real.rpow_pos_of_pos hp0 (-a)).le (div_nonneg hc' hc.le)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hD⟩ := ratio_close2 u v hu hv a ha c c' hc hc' h h' p hp0 (ε/2) (by linarith)
  have T1 : Filter.Tendsto (fun n : ℕ => K * (p*(1-p)) / δ^2 * (1 / (n:ℝ))) Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K * (p*(1-p)) / δ^2)
    simpa using this
  have T2 : Filter.Tendsto (fun n : ℕ => U*(2/c) * ((n:ℝ)^a * r^n) + (p^(-a) * (c'/c)) * r^n)
      Filter.atTop (nhds 0) := by
    have h1 := (rpow_geom_tendsto a r hr0 hr1).const_mul (U*(2/c))
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul ((p^(-a) * (c'/c)))
    simpa using h1.add h2
  have ev := hB.and (hK.and (hD.and ((T1.eventually (gt_mem_nhds (a := ε/4) (by linarith))).and
    ((T2.eventually (gt_mem_nhds (a := ε/4) (by linarith))).and (Filter.eventually_gt_atTop 0)))))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hN n hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast h6
  rw [Real.dist_eq]
  set b : ℕ → ℝ := fun m => (n.choose m : ℝ) * p^m * (1-p)^(n-m) with hb
  have hb0 : ∀ m ∈ Finset.range (n+1), 0 ≤ b m := fun m hm => by
    simp only [hb]; apply mul_nonneg (mul_nonneg (by positivity) (by positivity))
    apply pow_nonneg; linarith
  have hsum : (∑ m ∈ Finset.range (n+1), (n.choose m : ℝ) * p^m * (1-p)^(n-m) * v m / u n) - (p^(-a) * (c'/c))
      = ∑ m ∈ Finset.range (n+1), b m * (v m / u n - (p^(-a) * (c'/c))) := by
    have hs1 := binom_sum_one n p
    have : ∑ m ∈ Finset.range (n+1), b m * (v m / u n - (p^(-a) * (c'/c))) =
        ∑ m ∈ Finset.range (n+1), b m * v m / u n - ∑ m ∈ Finset.range (n+1), b m * (p^(-a) * (c'/c)) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro m _; ring
    rw [this, ← Finset.sum_mul, hs1, one_mul]
  set C : ℝ := U*(2/c)*(n:ℝ)^a + (p^(-a) * (c'/c)) with hC
  have hpt : ∀ m ∈ Finset.range (n+1), |v m / u n - (p^(-a) * (c'/c))| ≤
      ε/2 + K / (δ * n)^2 * ((n:ℝ)*p - m)^2 + C * ((2:ℝ)^θ)^n * (1/2)^m := by
    intro m hm
    have hT2 : 0 ≤ K / (δ * n)^2 * ((n:ℝ)*p - m)^2 := by positivity
    have hC0 : 0 ≤ C := by rw [hC]; exact add_nonneg (by positivity) hpa
    have hT3 : 0 ≤ C * ((2:ℝ)^θ)^n * (1/2)^m :=
      mul_nonneg (mul_nonneg hC0 (by positivity)) (by positivity)
    by_cases hlow : (m:ℝ) < θ * n
    · have hind : 1 ≤ ((2:ℝ)^θ)^n * (1/2)^m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div, inv_pow,
          ← Real.rpow_natCast 2 m, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
        apply Real.one_le_rpow (by norm_num); linarith
      have hum : v m / u n ≤ U*(2/c)*(n:ℝ)^a := by
        rw [div_eq_mul_one_div, mul_assoc]
        exact mul_le_mul (hU m) h1 (by have := hu n; positivity) hU0
      have : |v m / u n - (p^(-a) * (c'/c))| ≤ C := by
        rw [hC, abs_le]
        have := (hv m); have := (hu n)
        constructor
        · have : 0 ≤ v m / u n := by positivity
          nlinarith [show 0 ≤ U*(2/c)*(n:ℝ)^a by positivity]
        · linarith
      calc |v m / u n - (p^(-a) * (c'/c))| ≤ C := this
        _ = C * 1 := by ring
        _ ≤ C * (((2:ℝ)^θ)^n * (1/2)^m) := mul_le_mul_of_nonneg_left hind hC0
        _ ≤ _ := by rw [← mul_assoc]; linarith
    · push_neg at hlow
      by_cases hclose : |(m:ℝ)/n - p| < δ
      · have := h3 m hclose; linarith
      · push_neg at hclose
        have hk := h2 m hlow
        have hge : 1 ≤ ((n:ℝ)*p - m)^2 / (δ * n)^2 := by
          rw [le_div_iff₀ (by positivity), one_mul]
          have : δ * n ≤ |(n:ℝ)*p - m| := by
            have e1 : (m:ℝ)/n - p = -(((n:ℝ)*p - m) / n) := by field_simp; ring
            rw [e1, abs_neg, abs_div, abs_of_pos hnpos, le_div_iff₀ hnpos] at hclose
            linarith
          calc (δ * n)^2 ≤ |(n:ℝ)*p - m|^2 := pow_le_pow_left₀ (by positivity) this 2
            _ = ((n:ℝ)*p - m)^2 := sq_abs _
        have : K ≤ K / (δ * n)^2 * ((n:ℝ)*p - m)^2 := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          nlinarith
        linarith
  have hfinal : ∑ m ∈ Finset.range (n+1), b m *
      (ε/2 + K / (δ * n)^2 * ((n:ℝ)*p - m)^2 + C * ((2:ℝ)^θ)^n * (1/2)^m) =
      ε/2 + K * (p*(1-p)) / δ^2 * (1 / (n:ℝ)) + C * r^n := by
    have e1 := binom_sum_one n p
    have e2 := binom_var n p
    have e3 := binom_geom n p (1/2)
    simp only [mul_add, Finset.sum_add_distrib]
    have s1 : ∑ m ∈ Finset.range (n+1), b m * (ε/2) = ε/2 := by
      rw [← Finset.sum_mul, e1, one_mul]
    have s2 : ∑ m ∈ Finset.range (n+1), b m * (K / (δ * n)^2 * ((n:ℝ)*p - m)^2) =
        K / (δ * n)^2 * (n * p * (1-p)) := by
      rw [← e2, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    have s3 : ∑ m ∈ Finset.range (n+1), b m * (C * ((2:ℝ)^θ)^n * (1/2)^m) =
        C * ((2:ℝ)^θ)^n * (p * (1/2) + (1-p))^n := by
      rw [← e3, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [s1, s2, s3, hr, mul_pow, show p * (1/2) + (1-p) = p/2 + (1-p) by ring]
    have hn0 : (n:ℝ) ≠ 0 := hnpos.ne'
    have hδ0 : δ ≠ 0 := hδ.ne'
    have hk : K / (δ^2 * n^2) * (n * p * (1-p)) = K * (p*(1-p)) / δ^2 * (1 / (n:ℝ)) := by
      field_simp
    rw [hk, mul_pow]
    ring
  rw [hsum]
  calc |∑ m ∈ Finset.range (n+1), b m * (v m / u n - (p^(-a) * (c'/c)))|
      ≤ ∑ m ∈ Finset.range (n+1), |b m * (v m / u n - (p^(-a) * (c'/c)))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m ∈ Finset.range (n+1), b m * |v m / u n - (p^(-a) * (c'/c))| := by
        apply Finset.sum_congr rfl; intro m hm; rw [abs_mul, abs_of_nonneg (hb0 m hm)]
    _ ≤ ∑ m ∈ Finset.range (n+1), b m *
        (ε/2 + K / (δ * n)^2 * ((n:ℝ)*p - m)^2 + C * ((2:ℝ)^θ)^n * (1/2)^m) := by
        apply Finset.sum_le_sum; intro m hm
        exact mul_le_mul_of_nonneg_left (hpt m hm) (hb0 m hm)
    _ = ε/2 + K * (p*(1-p)) / δ^2 * (1 / (n:ℝ)) + C * r^n := hfinal
    _ < ε := by
        have : C * r^n = U*(2/c) * ((n:ℝ)^a * r^n) + (p^(-a) * (c'/c)) * r^n := by rw [hC]; ring
        rw [this]; linarith

theorem rpow_ratio_lim (s : ℕ) (a : ℝ) :
    Filter.Tendsto (fun k : ℕ => ((k:ℝ) / (k + s))^a) Filter.atTop (nhds 1) := by
  have h1 := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (s:ℝ)
  have h2 := ((Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto).comp h1
  rw [Real.one_rpow] at h2
  exact h2

theorem shift_ratio (u : ℕ → ℝ) (hu : ∀ m, 0 < u m) (a : ℝ) (c : ℝ) (hc : 0 < c)
    (h : Filter.Tendsto (fun m : ℕ => u m * (m:ℝ)^a) Filter.atTop (nhds c)) (s : ℕ) :
    Filter.Tendsto (fun k : ℕ => u k / u (k + s)) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun k : ℕ => u (k+s) * ((k+s : ℕ):ℝ)^a) Filter.atTop (nhds c) :=
    h.comp (Filter.tendsto_add_atTop_nat s)
  have h2 := (h.div h1 hc.ne').div (rpow_ratio_lim s a) one_ne_zero
  rw [div_self hc.ne', div_one] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have := hu k
  have := hu (k+s)
  have hks : (0:ℝ) < k + s := by positivity
  simp only [Pi.div_apply]
  push_cast
  rw [Real.div_rpow hk'.le hks.le]
  have : 0 < (k:ℝ)^a := Real.rpow_pos_of_pos hk' a
  have : 0 < ((k:ℝ)+s)^a := Real.rpow_pos_of_pos hks a
  field_simp

theorem shifted_lim (u : ℕ → ℝ) (hu : ∀ m, 0 < u m) (a : ℝ) (ha : 0 ≤ a) (c : ℝ) (hc : 0 < c)
    (h : Filter.Tendsto (fun m : ℕ => u m * (m:ℝ)^a) Filter.atTop (nhds c))
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (x : ℕ) (φ : ℕ → ℝ) (hφ0 : ∀ m, 0 ≤ φ m) (L : ℝ)
    (hφ : Filter.Tendsto φ Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n : ℕ => ∑ m ∈ Finset.range (n - x),
      ((n-1-x).choose m : ℝ) * p^m * (1-p)^(n-1-x-m) * (u (m+x) * φ (m+x)) / u n)
      Filter.atTop (nhds (p^(-a) * L)) := by
  have hL : 0 ≤ L := ge_of_tendsto' hφ hφ0
  set v : ℕ → ℝ := fun k => u (k+x) * φ (k+x) with hvdef
  have hv0 : ∀ k, 0 ≤ v k := fun k => mul_nonneg (hu _).le (hφ0 _)
  have hv : Filter.Tendsto (fun k : ℕ => v k * (k:ℝ)^a) Filter.atTop (nhds (c * L)) := by
    have h1 : Filter.Tendsto (fun k : ℕ => u (k+x) * ((k+x : ℕ):ℝ)^a) Filter.atTop (nhds c) :=
      h.comp (Filter.tendsto_add_atTop_nat x)
    have h3 : Filter.Tendsto (fun k : ℕ => φ (k+x)) Filter.atTop (nhds L) :=
      hφ.comp (Filter.tendsto_add_atTop_nat x)
    have h4 := (h1.mul (rpow_ratio_lim x a)).mul h3
    rw [mul_one] at h4
    refine h4.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with k hk
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hks : (0:ℝ) < k + x := by positivity
    simp only [hvdef]
    push_cast
    rw [Real.div_rpow hk'.le hks.le]
    have : 0 < ((k:ℝ)+x)^a := Real.rpow_pos_of_pos hks a
    field_simp
  have key := binom_ratio_lim2 u v hu hv0 a ha c (c*L) hc (by positivity) h hv p hp0 hp1
  have hk := (key.comp (Filter.tendsto_sub_atTop_nat (x+1))).mul
    ((shift_ratio u hu a c hc h (x+1)).comp (Filter.tendsto_sub_atTop_nat (x+1)))
  rw [mul_one, mul_div_cancel_left₀ _ hc.ne'] at hk
  refine hk.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (x+1)] with n hn
  simp only [Function.comp]
  have e1 : n - (x+1) + (x+1) = n := by omega
  have e2 : n - (x+1) + 1 = n - x := by omega
  have e3 : n - (x+1) = n - 1 - x := by omega
  rw [e1, e2, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [e3]
  have := hu n
  have := hu (n-1-x)
  simp only [hvdef]
  field_simp

noncomputable def Wsum (u : ℕ → ℝ) (p : ℝ) (φ : ℕ → ℝ) (n x : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n - x),
    ((n-1-x).choose m : ℝ) * p^m * (1-p)^(n-1-x-m) * (u (m+x) * φ (m+x)) / u n

/-- Uniform domination of Wsum (polynomial in x). -/
theorem Wsum_bound (u : ℕ → ℝ) (hu : ∀ m, 0 < u m) (a : ℝ) (ha : 0 ≤ a) (c : ℝ) (hc : 0 < c)
    (h : Filter.Tendsto (fun m : ℕ => u m * (m:ℝ)^a) Filter.atTop (nhds c))
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ (φ : ℕ → ℝ), (∀ m, 0 ≤ φ m) → (∀ m, φ m ≤ 1) →
      ∀ x : ℕ, x < n → Wsum u p φ n x ≤ C * ((x:ℝ) + 2)^a := by
  set w : ℕ → ℝ := fun k => ((k:ℝ) + 1)^(-a) with hw
  have hwpos : ∀ k, 0 < w k := fun k => Real.rpow_pos_of_pos (by positivity) _
  have hwlim : Filter.Tendsto (fun k : ℕ => w k * (k:ℝ)^a) Filter.atTop (nhds 1) := by
    refine (rpow_ratio_lim 1 a).congr' (Filter.Eventually.of_forall fun k => ?_)
    simp only [hw]
    push_cast
    rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]
    ring
  -- bounded binomial average for w
  obtain ⟨Bw, hBw⟩ := (binom_ratio_lim w hwpos a ha 1 one_pos hwlim p hp0 hp1).bddAbove_range
  -- u ≤ C1 w everywhere
  have hr : Filter.Tendsto (fun k : ℕ => u k / w k) Filter.atTop (nhds c) := by
    have h2 := h.div hwlim one_ne_zero
    rw [div_one] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with k hk
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have := hwpos k
    have : 0 < (k:ℝ)^a := Real.rpow_pos_of_pos hk' a
    simp only [Pi.div_apply]
    field_simp
  obtain ⟨C1, hC1⟩ := hr.bddAbove_range
  have hC1' : ∀ k, u k ≤ max C1 0 * w k := fun k => by
    have := hC1 ⟨k, rfl⟩
    have hwk := hwpos k
    rw [div_le_iff₀ hwk] at this
    nlinarith [le_max_left C1 0, le_max_right C1 0]
  set C1' := max C1 0 with hC1'def
  have hC1'0 : 0 ≤ C1' := le_max_right _ _
  have hBw0 : 0 ≤ Bw := by
    have := hBw ⟨0, rfl⟩
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, pow_zero,
      Nat.sub_self] at this
    have h0 := hwpos 0
    have : (1:ℝ) * 1 * 1 * w 0 / w 0 = 1 := by field_simp
    push_cast at *
    linarith
  refine ⟨C1' * (2/c) * Bw, by positivity, ?_⟩
  filter_upwards [hr.eventually (lt_mem_nhds (a := c/2) (by linarith)), Filter.eventually_gt_atTop 0]
    with n hn hn0
  intro φ hφ0 hφ1 x hx
  have hun := hu n
  have hwn := hwpos n
  have hun' : c/2 * w n ≤ u n := by rw [lt_div_iff₀ hwn] at hn; linarith
  set N := n - 1 - x with hN
  have hBN := hBw ⟨N, rfl⟩
  simp only at hBN
  have hNn : N + 1 = n - x := by omega
  rw [hNn] at hBN
  unfold Wsum
  have step : ∀ m ∈ Finset.range (n - x),
      (N.choose m : ℝ) * p^m * (1-p)^(N-m) * (u (m+x) * φ (m+x)) / u n ≤
      (C1' * (2/c) * (w N / w n)) * ((N.choose m : ℝ) * p^m * (1-p)^(N-m) * w m / w N) := by
    intro m hm
    have hb : 0 ≤ (N.choose m : ℝ) * p^m * (1-p)^(N-m) := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    have hwm : w (m+x) ≤ w m := by
      simp only [hw]
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) a)
      apply Real.rpow_le_rpow (by positivity) _ ha
      push_cast; linarith [show (0:ℝ) ≤ x by positivity]
    have h1 : u (m+x) * φ (m+x) ≤ C1' * w m := by
      have := hφ0 (m+x); have := hφ1 (m+x); have := hu (m+x)
      calc u (m+x) * φ (m+x) ≤ u (m+x) * 1 := mul_le_mul_of_nonneg_left (hφ1 _) (hu _).le
        _ ≤ C1' * w (m+x) := by rw [mul_one]; exact hC1' _
        _ ≤ C1' * w m := mul_le_mul_of_nonneg_left hwm hC1'0
    have hwN := hwpos N
    have hwm0 := hwpos m
    have h2 : 1 / u n ≤ (2/c) / w n := by
      rw [div_le_div_iff₀ hun hwn]
      have : 1 * w n = (2/c) * (c/2 * w n) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hun' (by positivity)
    calc (N.choose m : ℝ) * p^m * (1-p)^(N-m) * (u (m+x) * φ (m+x)) / u n
        = (N.choose m : ℝ) * p^m * (1-p)^(N-m) * (u (m+x) * φ (m+x)) * (1 / u n) := by ring
      _ ≤ (N.choose m : ℝ) * p^m * (1-p)^(N-m) * (C1' * w m) * ((2/c) / w n) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hb) h2 (by positivity)
          exact mul_nonneg hb (by positivity)
      _ = _ := by field_simp
  calc ∑ m ∈ Finset.range (n - x),
        (N.choose m : ℝ) * p^m * (1-p)^(N-m) * (u (m+x) * φ (m+x)) / u n
      ≤ ∑ m ∈ Finset.range (n - x),
        (C1' * (2/c) * (w N / w n)) * ((N.choose m : ℝ) * p^m * (1-p)^(N-m) * w m / w N) :=
        Finset.sum_le_sum step
    _ = (C1' * (2/c) * (w N / w n)) * ∑ m ∈ Finset.range (n - x),
        ((N.choose m : ℝ) * p^m * (1-p)^(N-m) * w m / w N) := by rw [Finset.mul_sum]
    _ ≤ (C1' * (2/c) * ((x:ℝ) + 2)^a) * Bw := by
        apply mul_le_mul _ hBN (by
          apply Finset.sum_nonneg; intro m _
          have : 0 ≤ 1 - p := by linarith
          have := hwpos m; have := hwpos N
          positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [hw]
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), inv_div_inv,
          ← Real.div_rpow (by positivity) (by positivity)]
        apply Real.rpow_le_rpow (by positivity) _ ha
        rw [div_le_iff₀ (by positivity)]
        have : ((N:ℝ) + 1) = (n:ℝ) - x := by
          have := hNn; rw [← Nat.cast_one, ← Nat.cast_add, this, Nat.cast_sub hx.le]
        rw [this]
        have hx' : (x:ℝ) + 1 ≤ n := by exact_mod_cast hx
        nlinarith
    _ = C1' * (2/c) * Bw * ((x:ℝ) + 2)^a := by ring

theorem Wsum_nonneg (u : ℕ → ℝ) (hu : ∀ m, 0 < u m) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (φ : ℕ → ℝ) (hφ0 : ∀ m, 0 ≤ φ m) (n x : ℕ) : 0 ≤ Wsum u p φ n x := by
  unfold Wsum
  apply Finset.sum_nonneg
  intro m _
  have := hu n; have := hu (m+x); have := hφ0 (m+x)
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem summable_geom_rpow (p a : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (C : ℝ) :
    Summable (fun x : ℕ => p^x * (C * ((x:ℝ) + 2)^a)) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) ⌈a⌉₊ (r := p)
    (by rw [Real.norm_eq_abs, abs_of_nonneg hp0]; exact hp1)).mul_left (|C| * 3^⌈a⌉₊)
  apply Summable.of_norm_bounded_eventually_nat hs
  filter_upwards [Filter.eventually_ge_atTop 1] with x hx
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hp0 x),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) a)]
  have h1 : ((x:ℝ) + 2)^a ≤ ((x:ℝ) + 2)^(⌈a⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil a)
  rw [Real.rpow_natCast] at h1
  have h2 : ((x:ℝ) + 2)^⌈a⌉₊ ≤ (3 * x)^⌈a⌉₊ := pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow] at h2
  have h3 : |C| * ((x:ℝ) + 2)^a ≤ |C| * (3^⌈a⌉₊ * (x:ℝ)^⌈a⌉₊) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hp0 x)
  calc p^x * (|C| * ((x:ℝ) + 2)^a) ≤ p^x * (|C| * (3^⌈a⌉₊ * (x:ℝ)^⌈a⌉₊)) := h4
    _ = |C| * 3^⌈a⌉₊ * ((x:ℝ)^⌈a⌉₊ * p^x) := by ring

theorem series_lim (u : ℕ → ℝ) (hu : ∀ m, 0 < u m) (a : ℝ) (ha : 0 ≤ a) (c : ℝ) (hc : 0 < c)
    (h : Filter.Tendsto (fun m : ℕ => u m * (m:ℝ)^a) Filter.atTop (nhds c))
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (φ : ℕ → ℕ → ℝ) (hφ0 : ∀ x m, 0 ≤ φ x m)
    (hφ1 : ∀ x m, φ x m ≤ 1) (L : ℕ → ℝ) (hφ : ∀ x, Filter.Tendsto (φ x) Filter.atTop (nhds (L x))) :
    Filter.Tendsto (fun n : ℕ => ∑ x ∈ Finset.range n, p^x * Wsum u p (φ x) n x)
      Filter.atTop (nhds (∑' x : ℕ, p^x * (p^(-a) * L x))) := by
  obtain ⟨C, hC0, hC⟩ := Wsum_bound u hu a ha c hc h p hp0 hp1
  have hT := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop)
    (f := fun n x => if x < n then p^x * Wsum u p (φ x) n x else 0)
    (g := fun x => p^x * (p^(-a) * L x))
    (bound := fun x => p^x * (C * ((x:ℝ) + 2)^a))
    (summable_geom_rpow p a hp0.le hp1 C) ?_ ?_
  · refine hT.congr' (Filter.Eventually.of_forall fun n => ?_)
    simp only
    rw [tsum_eq_sum (s := Finset.range n)]
    · apply Finset.sum_congr rfl
      intro x hx
      rw [if_pos (Finset.mem_range.mp hx)]
    · intro x hx
      rw [if_neg (by simpa using hx)]
  · intro x
    have hs := (shifted_lim u hu a ha c hc h p hp0 hp1 x (φ x) (hφ0 x) (L x) (hφ x)).const_mul (p^x)
    refine hs.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop x] with n hn
    rw [if_pos hn]
    rfl
  · filter_upwards [hC] with n hn
    intro x
    split_ifs with hx
    · have h1 := Wsum_nonneg u hu p hp0 hp1 (φ x) (hφ0 x) n x
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hn (φ x) (hφ0 x) (hφ1 x) x hx) (by positivity)
    · simp only [norm_zero]
      have : 0 ≤ C * ((x:ℝ) + 2)^a := by positivity
      positivity

theorem hasSum_binom_term (ρ p q : ℝ) (h0 : 0 ≤ ρ*q) (h1 : ρ*q < 1) (j : ℕ) :
    HasSum (fun x : ℕ => ρ^x * ((x.choose j : ℝ) * p^j * q^(x-j))) ((ρ*p)^j / (1-ρ*q)^(j+1)) := by
  rw [← hasSum_nat_add_iff' j]
  have hz : ∑ i ∈ Finset.range j, ρ^i * ((i.choose j : ℝ) * p^j * q^(i-j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    simp
  rw [hz, sub_zero, show (ρ*p)^j/(1-ρ*q)^(j+1) = (ρ*p)^j * (1/(1-ρ*q)^(j+1)) by ring]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one j (r := ρ*q)
    (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)).mul_left ((ρ*p)^j)
  have hf : (fun n : ℕ => ρ^(n+j) * (((n+j).choose j : ℝ) * p^j * q^(n+j-j))) =
      fun n : ℕ => (ρ*p)^j * (((n+j).choose j : ℝ) * (ρ*q)^n) := by
    funext n
    rw [Nat.add_sub_cancel]
    ring
  show HasSum (fun n : ℕ => ρ^(n+j) * (((n+j).choose j : ℝ) * p^j * q^(n+j-j))) _
  rw [hf]
  exact h

theorem limL_sum (e : ℕ) :
    (1 - ((e+1:ℕ):ℝ)^2/(((e+1:ℕ):ℝ)^2+1)) *
      ∑' x : ℕ, (((e+1:ℕ):ℝ)^2/(((e+1:ℕ):ℝ)^2+1))^x * limL e x =
      1 - (((e+1:ℕ):ℝ)/(((e+1:ℕ):ℝ)+1))^(e+1) := by
  set D : ℝ := ((e+1:ℕ):ℝ) with hD
  have hD1 : 1 ≤ D := by rw [hD]; norm_num
  set ρ : ℝ := D^2/(D^2+1) with hρ
  set p : ℝ := 1/D with hp
  set q : ℝ := 1 - 1/D with hq
  set t : ℝ := D/(D+1) with ht
  set A : ℝ := 1 - ρ*q with hA
  have hD0 : 0 < D := by linarith
  have hρq : ρ*q = D*(D-1)/(D^2+1) := by
    rw [hρ, hq]; field_simp
  have h0 : 0 ≤ ρ*q := by rw [hρq]; apply div_nonneg; nlinarith; positivity
  have h1 : ρ*q < 1 := by rw [hρq, div_lt_one (by positivity)]; nlinarith
  have hApos : 0 < A := by rw [hA]; linarith
  have hpA : ρ*p = t*A := by
    rw [hA, hρq, hρ, hp, ht]; field_simp; ring
  have h1A : 1 - ρ = (1-t)*A := by
    rw [hA, hρq, hρ, ht]; field_simp; ring
  have hs : HasSum (fun x : ℕ => ρ^x * limL e x)
      (∑ j ∈ Finset.range (e+1), (ρ*p)^j / (1-ρ*q)^(j+1)) := by
    have := hasSum_sum (s := Finset.range (e+1)) (fun j _ => hasSum_binom_term ρ p q h0 h1 j)
    convert this using 2 with x
    rw [limL, Finset.mul_sum]
  rw [hs.tsum_eq, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (e+1), (1-ρ) * ((ρ*p)^j / (1-ρ*q)^(j+1)) = (1-t) * t^j := by
    intro j _
    rw [← hA, hpA, h1A, mul_pow, pow_succ]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have := geom_sum_mul t (e+1)
  linarith

theorem hCount_zero_e (m x : ℕ) (hm : 1 ≤ m) (hx : 1 ≤ x) : hCount 0 m x = 0 := by
  classical
  unfold hCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ ⟨_, h2⟩
  apply h2
  refine ⟨σ⁻¹ ⟨0, by omega⟩, ⟨fun _ => σ⁻¹ ⟨0, by omega⟩, fun i j hij => ?_, fun i j hij => ?_, rfl⟩, ?_⟩
  · exact absurd hij (by have := i.isLt; have := j.isLt; rw [Fin.lt_def]; omega)
  · exact absurd hij (by have := i.isLt; have := j.isLt; rw [Fin.lt_def]; omega)
  · simp; omega

theorem hCount_tendsto_zero (x : ℕ) :
    Filter.Tendsto (fun m : ℕ => (hCount 0 m x : ℝ) / increasingAvoidance m (0+1))
      Filter.atTop (nhds (limL 0 x)) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have : limL 0 0 = 1 := by simp [limL]
    rw [this]
    apply tendsto_const_nhds.congr
    intro m
    rw [hCount_zero]
    have : (0:ℝ) < increasingAvoidance m (0+1) := by exact_mod_cast increasingAvoidance_pos _ _ (by omega)
    field_simp
  · have : limL 0 x = 0 := by simp [limL]; omega
    rw [this]
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [hCount_zero_e m x hm hx]
    simp

theorem AA_ratio (n x : ℕ) : Filter.Tendsto (fun k : ℕ => AA n (k+x) / AA n k) Filter.atTop
    (nhds (1/(((n:ℝ)+1)^2)^x)) := by
  have hq : Filter.Tendsto (fun k : ℕ => ((k+x+1:ℕ):ℝ)/((k+1:ℕ):ℝ)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (x:ℝ) / ((k+1:ℕ):ℝ)) Filter.atTop (nhds 0) :=
      Filter.Tendsto.div_atTop tendsto_const_nhds (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have h2 := h1.const_add 1
    rw [add_zero] at h2
    refine h2.congr (fun k => ?_)
    have : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have h3 := (((((Real.continuous_sqrt.tendsto _).comp hq).pow n).mul (hq.pow (Nn n))).div_const ((((n:ℝ)+1)^2)^x))
  simp only [Real.sqrt_one, one_pow, one_mul] at h3
  refine h3.congr (fun k => ?_)
  simp only [Function.comp, AA]
  have h4 : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
  have h5 : Real.sqrt ((k+1:ℕ):ℝ) ≠ 0 := (Real.sqrt_pos.2 h4).ne'
  rw [Real.sqrt_div (by positivity), div_pow, div_pow, show k + x + 1 = (k+1) + x by ring, pow_add (((n:ℝ)+1)^2)]
  have h6 : ((n:ℝ)+1) ≠ 0 := by positivity
  field_simp

theorem hCount_tendsto_gen (n x : ℕ) :
    Filter.Tendsto (fun m : ℕ => (hCount n m x : ℝ) / increasingAvoidance m (n+1))
      Filter.atTop (nhds (limL n x)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat (1+x)]
  have hC := Cn_pos n
  have hK := KK_pos n
  have hb := (Filter.tendsto_add_atTop_iff_nat x).2 (key_lim0 n)
  have h := ((key_lim n x).div hb hC.ne').mul (AA_ratio n x)
  have hD : (((n:ℝ)+1)^2)^x ≠ 0 := by positivity
  have e : (((n:ℝ)+1)^2)^x * limL n x * Cn n / Cn n * (1/(((n:ℝ)+1)^2)^x) = limL n x := by
    field_simp
  rw [e] at h
  refine h.congr (fun k => ?_)
  simp only [Pi.div_apply]
  have hA : ∀ k, AA n k ≠ 0 := by
    intro k; unfold AA
    have h4 : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
    have := Real.sqrt_pos.2 h4
    positivity
  have h1 := hA k; have h2 := hA (k+x)
  rw [show k + (1 + x) = k + 1 + x by ring, show k + x + 1 = k + 1 + x by ring]
  have h3 := hK.ne'
  by_cases hI : (increasingAvoidance (k+1+x) (n+1) : ℝ) = 0
  · rw [hI]; simp
  · field_simp

/-- Deep combinatorial input (case D = e+2 ≥ 2): for a uniform 12…(e+3)-avoider σ of length m,
the probability that its x smallest values form a 12…(e+2)-avoiding pattern tends to
P(Bin(x,1/D) ≤ D-1). -/
theorem hCount_tendsto_succ (e x : ℕ) :
    Filter.Tendsto (fun m : ℕ => (hCount (e+1) m x : ℝ) / increasingAvoidance m (e+1+1))
      Filter.atTop (nhds (limL (e+1) x)) := by
  exact hCount_tendsto_gen (e+1) x

theorem hCount_tendsto (e x : ℕ) :
    Filter.Tendsto (fun m : ℕ => (hCount e m x : ℝ) / increasingAvoidance m (e+1))
      Filter.atTop (nhds (limL e x)) := by
  cases e with
  | zero => exact hCount_tendsto_zero x
  | succ e => exact hCount_tendsto_succ e x

theorem hCount_lim (e : ℕ) : ∃ L : ℕ → ℝ,
    (∀ x, Filter.Tendsto (fun m : ℕ => (hCount e m x : ℝ) / increasingAvoidance m (e+1))
      Filter.atTop (nhds (L x))) ∧
    (1 - ((e+1:ℕ):ℝ)^2/(((e+1:ℕ):ℝ)^2+1)) *
      ∑' x : ℕ, (((e+1:ℕ):ℝ)^2/(((e+1:ℕ):ℝ)^2+1))^x * L x =
      1 - (((e+1:ℕ):ℝ)/(((e+1:ℕ):ℝ)+1))^(e+1) :=
  ⟨limL e, hCount_tendsto e, limL_sum e⟩

theorem sum_swap (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ m ∈ Finset.range n, ∑ x ∈ Finset.range (m+1), f m x =
      ∑ x ∈ Finset.range n, ∑ k ∈ Finset.range (n - x), f (k + x) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun x => ∑ k ∈ Finset.range (n + 1 - x), f (k + x) x)]
    have h1 : ∀ x ∈ Finset.range n, ∑ k ∈ Finset.range (n + 1 - x), f (k + x) x =
        ∑ k ∈ Finset.range (n - x), f (k + x) x + f n x := by
      intro x hx
      have hx' : x < n := Finset.mem_range.mp hx
      rw [show n + 1 - x = (n - x) + 1 by omega, Finset.sum_range_succ, show n - x + x = n by omega]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, show n + 1 - n = 1 by omega,
      Finset.sum_range_one, zero_add, Finset.sum_range_succ (fun x => f n x) n]
    ring

/-- Algebraic rewriting of the correction sum. -/
theorem S2_rewrite (e n : ℕ) :
    (∑ m ∈ Finset.range n, ((∑ x ∈ Finset.range (m+1),
        (n - 1 - x).choose (m - x) * hCount e m x : ℕ) : ℝ)) / mainBase e n =
      (1 - ((e+1:ℕ):ℝ)^2/(((e+1:ℕ):ℝ)^2+1)) * ∑ x ∈ Finset.range n,
        (((e+1:ℕ):ℝ)^2/(((e+1:ℕ):ℝ)^2+1))^x *
        Wsum (fun k => (increasingAvoidance k (e+1) : ℝ) / ((((e+1:ℕ):ℝ))^2)^k)
          (((e+1:ℕ):ℝ)^2/(((e+1:ℕ):ℝ)^2+1))
          (fun k => (hCount e k x : ℝ) / increasingAvoidance k (e+1)) n x := by
  push_cast
  rw [sum_swap n (fun m x => ((n - 1 - x).choose (m - x) : ℝ) * (hCount e m x : ℝ)),
    Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  unfold Wsum mainBase
  rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k + x < n := by simp at hk; omega
  obtain ⟨N, rfl⟩ : ∃ N, n = k + x + N + 1 := ⟨n - (k + x) - 1, by omega⟩
  have e1 : k + x + N + 1 - 1 - x = k + N := by omega
  have e2 : k + N - k = N := by omega
  have e3 : k + x - x = k := by omega
  rw [e1, e2, e3]
  beta_reduce
  push_cast
  set D : ℝ := (e:ℝ) + 1 with hD
  have hDpos : (0:ℝ) < D := by rw [hD]; positivity
  have hI1 := increasingAvoidance_pos (k+x) (e+1) (by omega)
  have hI2 := increasingAvoidance_pos (k+x+N+1) (e+1) (by omega)
  have hD0 : D ≠ 0 := hDpos.ne'
  have hq0 : D^2 + 1 ≠ 0 := by positivity
  have hI1' : (increasingAvoidance (k+x) (e+1) : ℝ) ≠ 0 := by exact_mod_cast hI1.ne'
  have hI2' : (increasingAvoidance (k+x+N+1) (e+1) : ℝ) ≠ 0 := by exact_mod_cast hI2.ne'
  have hq : 1 - D^2/(D^2+1) = 1/(D^2+1) := by field_simp; ring
  rw [hq]
  simp only [div_pow, one_pow, pow_add, pow_one]
  field_simp

/-- The correction sum. -/
theorem S2_lim (e : ℕ) :
    Filter.Tendsto (fun n : ℕ => (∑ m ∈ Finset.range n, ((∑ x ∈ Finset.range (m+1),
        (n - 1 - x).choose (m - x) * hCount e m x : ℕ) : ℝ)) / mainBase e n)
      Filter.atTop (nhds (polyConst e * (1 - (((e+1:ℕ):ℝ)/(((e+1:ℕ):ℝ)+1))^(e+1)))) := by
  obtain ⟨c, hc, hreg⟩ := regev e
  obtain ⟨L, hL, hLsum⟩ := hCount_lim e
  simp_rw [S2_rewrite e]
  set D : ℝ := ((e+1:ℕ):ℝ) with hD
  have hDpos : (0:ℝ) < D := by rw [hD]; positivity
  have hD1 : (1:ℝ) ≤ D := by rw [hD]; exact_mod_cast (by omega : 1 ≤ e+1)
  set u : ℕ → ℝ := fun m => (increasingAvoidance m (e+1) : ℝ) / (D^2)^m with hu
  have hupos : ∀ m, 0 < u m := fun m => by
    have := increasingAvoidance_pos m (e+1) (by omega)
    simp only [hu]; positivity
  have ha : (0:ℝ) ≤ (D^2 - 1)/2 := by nlinarith
  have hp0 : (0:ℝ) < D^2/(D^2+1) := by positivity
  have hp1 : D^2/(D^2+1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  set φ : ℕ → ℕ → ℝ := fun x k => (hCount e k x : ℝ) / increasingAvoidance k (e+1) with hφ
  have hφ0 : ∀ x k, 0 ≤ φ x k := fun x k => by simp only [hφ]; positivity
  have hφ1 : ∀ x k, φ x k ≤ 1 := fun x k => by
    simp only [hφ]
    have := increasingAvoidance_pos k (e+1) (by omega)
    rw [div_le_one (by exact_mod_cast this)]
    exact_mod_cast hCount_le e k x
  have key := (series_lim u hupos _ ha c hc hreg _ hp0 hp1 φ hφ0 hφ1 L hL).const_mul
    (1 - D^2/(D^2+1))
  have hpc : polyConst e = (D^2/(D^2+1))^(-((D^2-1)/2)) := by
    unfold polyConst; rw [← hD]; congr 1; ring
  have hval : (1 - D^2/(D^2+1)) * ∑' x : ℕ, (D^2/(D^2+1))^x * ((D^2/(D^2+1))^(-((D^2-1)/2)) * L x)
      = polyConst e * (1 - (D/(D+1))^(e+1)) := by
    rw [hpc, ← hLsum]
    have : ∀ x : ℕ, (D^2/(D^2+1))^x * ((D^2/(D^2+1))^(-((D^2-1)/2)) * L x) =
        (D^2/(D^2+1))^(-((D^2-1)/2)) * ((D^2/(D^2+1))^x * L x) := fun x => by ring
    simp_rw [this]
    rw [tsum_mul_left]
    ring
  rw [hval] at key
  exact key

end Prove2MeLargestTerminalAvoidance.Proof_all_pattern_lengths

open Prove2MeLargestTerminalAvoidance.Proof_all_pattern_lengths

theorem Prove2MeLargestTerminalAvoidance.all_pattern_lengths (d : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n (d+1) (d+2) : ℝ) / extendedScale d n)
      Filter.atTop (nhds 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hform : ∀ n, (avoidanceCount n (e+1+1) (e+1+2) : ℝ) =
      ((∑ m ∈ Finset.range (n+1), ((n.choose m * increasingAvoidance m (e+1) : ℕ) : ℤ)) -
      ∑ m ∈ Finset.range n, ((∑ x ∈ Finset.range (m+1),
        (n - 1 - x).choose (m - x) * hCount e m x : ℕ) : ℤ) : ℤ) := by
    intro n
    rw [← avoidanceCount_grouped n e]
    rfl
  simp_rw [hform]
  set D : ℝ := ((e+1:ℕ):ℝ) with hD
  have hDpos : (0:ℝ) < D := by rw [hD]; positivity
  set K : ℝ := (D/(D+1))^(e+1) with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  have hPpos : 0 < polyConst e := by
    unfold polyConst; apply Real.rpow_pos_of_pos; rw [← hD]; positivity
  have hBpos : ∀ n, 0 < mainBase e n := by
    intro n; unfold mainBase
    have := increasingAvoidance_pos n (e+1) (by omega)
    rw [← hD]; positivity
  have hES : ∀ n, extendedScale (e+1) n = mainBase e n * (polyConst e * K) := by
    intro n
    unfold extendedScale mainBase polyConst
    rw [hK, ← hD]
    simp only
    ring
  have hlim := ((S1_lim e).sub (S2_lim e)).div_const (polyConst e * K)
  have hval : (polyConst e - polyConst e * (1 - (((e+1:ℕ):ℝ)/(((e+1:ℕ):ℝ)+1))^(e+1))) /
      (polyConst e * K) = 1 := by
    rw [← hD, ← hK]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' (Filter.Eventually.of_forall fun n => ?_)
  simp only
  rw [hES n]
  have hB := (hBpos n).ne'
  have hPK : polyConst e * K ≠ 0 := by positivity
  push_cast
  field_simp
