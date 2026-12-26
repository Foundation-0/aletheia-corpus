-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosHammerConvexDensities.Proof_extremal_density.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosHammerConvexDensities

open Prove2MeErdosHammerConvexDensities

open scoped BigOperators

namespace Prove2MeErdosHammerConvexDensities.Proof_extremal_density

def gpS (S : Finset Plane) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.1 ≠ b.1) ∧
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → cross a b c ≠ 0

def isCup (S : Finset Plane) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a.1 < b.1 → b.1 < c.1 → 0 < cross a b c

def isCap (S : Finset Plane) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a.1 < b.1 → b.1 < c.1 → cross a b c < 0

def isCv (S : Finset Plane) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ x ∈ S,
    ¬ (0 < cross p q x ∧ 0 < cross q r x ∧ 0 < cross r p x)

noncomputable def fl (P : Finset Plane → Prop) (S : Finset Plane) (m : ℕ) : Finset (Finset Plane) :=
  @Finset.filter _ P (fun _ => Classical.propDecidable _) (S.powersetCard m)

noncomputable def cnt (P : Finset Plane → Prop) (S : Finset Plane) (m : ℕ) : ℕ := (fl P S m).card

lemma mem_fl (P : Finset Plane → Prop) (S : Finset Plane) (m : ℕ) (T : Finset Plane) :
    T ∈ fl P S m ↔ (T ⊆ S ∧ T.card = m) ∧ P T := by
  simp only [fl, Finset.mem_filter, Finset.mem_powersetCard]

def Sepp (A B : Finset Plane) : Prop :=
  (∀ a ∈ A, ∀ b ∈ B, a.1 < b.1) ∧
  (∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, a.1 < a'.1 → 0 < cross a a' b) ∧
  (∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B, b.1 < b'.1 → cross a b b' < 0)

def trE (t : ℝ) : Plane ↪ Plane :=
  ⟨fun b => (b.1 + t, b.2 + t^2), fun a b h => by
    simp only [Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2⟩

lemma trE1 (t : ℝ) (b : Plane) : (trE t b).1 = b.1 + t := rfl
lemma trE2 (t : ℝ) (b : Plane) : (trE t b).2 = b.2 + t^2 := rfl

lemma cross_tr (t : ℝ) (a b c : Plane) : cross (trE t a) (trE t b) (trE t c) = cross a b c := by
  simp only [cross, trE1, trE2]; ring

lemma tr_fst (t : ℝ) (a b : Plane) : (trE t a).1 < (trE t b).1 ↔ a.1 < b.1 := by
  simp only [trE1, add_lt_add_iff_right]

lemma cnt_map (P : Finset Plane → Prop) (t : ℝ) (hP : ∀ S, P (S.map (trE t)) ↔ P S)
    (S : Finset Plane) (m : ℕ) : cnt P (S.map (trE t)) m = cnt P S m := by
  classical
  unfold cnt fl
  rw [Finset.powersetCard_map, Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  exact hP x

lemma cup_map (t : ℝ) (S : Finset Plane) : isCup (S.map (trE t)) ↔ isCup S := by
  simp only [isCup, Finset.forall_mem_map, cross_tr, tr_fst]
lemma cap_map (t : ℝ) (S : Finset Plane) : isCap (S.map (trE t)) ↔ isCap S := by
  simp only [isCap, Finset.forall_mem_map, cross_tr, tr_fst]
lemma cv_map (t : ℝ) (S : Finset Plane) : isCv (S.map (trE t)) ↔ isCv S := by
  simp only [isCv, Finset.forall_mem_map, cross_tr]
lemma gp_map (t : ℝ) (S : Finset Plane) (h : gpS S) : gpS (S.map (trE t)) := by
  constructor
  · simp only [Finset.forall_mem_map]
    intro a ha b hb hab h2
    have : a ≠ b := fun h => hab (by rw [h])
    apply h.1 a ha b hb this
    simpa only [trE1, add_left_inj] using h2
  · simp only [Finset.forall_mem_map, cross_tr]
    intro a ha b hb c hc h1 h2 h3
    exact h.2 a ha b hb c hc (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h])) (fun h => h3 (by rw [h]))

lemma ev_quad (d P Q : ℝ) (hd : 0 < d) : ∀ᶠ t : ℝ in Filter.atTop, 0 < d * t^2 + P * t + Q := by
  filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_ge_atTop ((|P|+|Q|+1)/d)] with t h1 h2
  rw [div_le_iff₀ hd] at h2
  have h3 := neg_abs_le P
  have h4 := neg_abs_le Q
  have h5 := abs_nonneg P
  have h6 := abs_nonneg Q
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h6, mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ t)]

lemma sep_ex (A B : Finset Plane) : ∃ t : ℝ, Sepp A (B.map (trE t)) := by
  have h1 : ∀ᶠ t : ℝ in Filter.atTop, ∀ a ∈ A, ∀ b ∈ B, a.1 < (trE t b).1 := by
    refine (Filter.eventually_all_finset A).2 fun a _ => (Filter.eventually_all_finset B).2 fun b _ => ?_
    filter_upwards [Filter.eventually_gt_atTop (a.1 - b.1)] with t ht
    simp only [trE1]; linarith
  have h2 : ∀ᶠ t : ℝ in Filter.atTop, ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, a.1 < a'.1 → 0 < cross a a' (trE t b) := by
    refine (Filter.eventually_all_finset A).2 fun a _ => (Filter.eventually_all_finset A).2 fun a' _ =>
      (Filter.eventually_all_finset B).2 fun b _ => ?_
    by_cases h : a.1 < a'.1
    · filter_upwards [ev_quad (a'.1-a.1) (-(a'.2-a.2)) ((a'.1-a.1)*(b.2-a.2)-(a'.2-a.2)*(b.1-a.1)) (by linarith)] with t ht _
      simp only [trE1, trE2, cross]; linarith
    · exact Filter.Eventually.of_forall fun t h' => absurd h' h
  have h3 : ∀ᶠ t : ℝ in Filter.atTop, ∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B, b.1 < b'.1 → cross a (trE t b) (trE t b') < 0 := by
    refine (Filter.eventually_all_finset A).2 fun a _ => (Filter.eventually_all_finset B).2 fun b _ =>
      (Filter.eventually_all_finset B).2 fun b' _ => ?_
    by_cases h : b.1 < b'.1
    · filter_upwards [ev_quad (b'.1-b.1) (-(b'.2-b.2)) ((b'.1-b.1)*(b.2-a.2)-(b'.2-b.2)*(b.1-a.1)) (by linarith)] with t ht _
      simp only [trE1, trE2, cross]; linarith
    · exact Filter.Eventually.of_forall fun t h' => absurd h' h
  obtain ⟨t, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa only [Finset.forall_mem_map] using h1
  · simpa only [Finset.forall_mem_map] using h2
  · simp only [Finset.forall_mem_map, tr_fst]; exact h3

lemma gp_sorted (S : Finset Plane) (h1 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.1 ≠ b.1)
    (h2 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a.1 < b.1 → b.1 < c.1 → cross a b c ≠ 0) : gpS S := by
  refine ⟨h1, fun a ha b hb c hc hab hac hbc h0 => ?_⟩
  rcases lt_or_gt_of_ne (h1 a ha b hb hab) with h | h <;>
  rcases lt_or_gt_of_ne (h1 a ha c hc hac) with h' | h' <;>
  rcases lt_or_gt_of_ne (h1 b hb c hc hbc) with h'' | h''
  · exact h2 a ha b hb c hc h h'' h0
  · exact h2 a ha c hc b hb h' h'' (by unfold cross at *; linarith)
  · linarith
  · exact h2 c hc a ha b hb h' h (by unfold cross at *; linarith)
  · exact h2 b hb a ha c hc h h' (by unfold cross at *; linarith)
  · linarith
  · exact h2 b hb c hc a ha h'' h' (by unfold cross at *; linarith)
  · exact h2 c hc b hb a ha h'' h (by unfold cross at *; linarith)

lemma sep_gp (A B : Finset Plane) (hA : gpS A) (hB : gpS B) (h : Sepp A B) : gpS (A ∪ B) := by
  obtain ⟨H1, H2, H3⟩ := h
  apply gp_sorted
  · intro a ha b hb hab
    rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
    · exact hA.1 a ha b hb hab
    · exact (H1 a ha b hb).ne
    · exact (H1 b hb a ha).ne'
    · exact hB.1 a ha b hb hab
  · intro a ha b hb c hc hab hbc
    have e1 : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
    have e2 : b ≠ c := fun h => by rw [h] at hbc; exact lt_irrefl _ hbc
    have e3 : a ≠ c := fun h => by rw [h] at hab; exact lt_asymm hbc hab
    rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb <;>
      rcases Finset.mem_union.1 hc with hc | hc
    · exact hA.2 a ha b hb c hc e1 e3 e2
    · exact (H2 a ha b hb c hc hab).ne'
    · exact absurd (H1 c hc b hb) (not_lt.2 hbc.le)
    · exact (H3 a ha b hb c hc hbc).ne
    · exact absurd (H1 b hb a ha) (not_lt.2 hab.le)
    · exact absurd (H1 b hb a ha) (not_lt.2 hab.le)
    · exact absurd (H1 c hc b hb) (not_lt.2 hbc.le)
    · exact hB.2 a ha b hb c hc e1 e3 e2

lemma sep_cup (A B : Finset Plane) (hB : gpS B) (h : Sepp A B) (m : ℕ) :
    cnt isCup (A ∪ B) (m+1) ≤ cnt isCup A (m+1) + cnt isCup B (m+1) + B.card * cnt isCup A m := by
  classical
  obtain ⟨H1, H2, H3⟩ := h
  have hs : fl isCup (A ∪ B) (m+1) ⊆ (fl isCup A (m+1) ∪ fl isCup B (m+1)) ∪
      (B ×ˢ fl isCup A m).image (fun x => insert x.1 x.2) := by
    intro T hT
    rw [mem_fl] at hT
    obtain ⟨⟨hT1, hT2⟩, hT3⟩ := hT
    simp only [Finset.mem_union, mem_fl, Finset.mem_image, Finset.mem_product]
    by_cases hTA : T ⊆ A
    · exact Or.inl (Or.inl ⟨⟨hTA, hT2⟩, hT3⟩)
    by_cases hTB : T ⊆ B
    · exact Or.inl (Or.inr ⟨⟨hTB, hT2⟩, hT3⟩)
    right
    obtain ⟨b, hbT, hbA⟩ := Finset.not_subset.1 hTA
    obtain ⟨a, haT, haB⟩ := Finset.not_subset.1 hTB
    have hb : b ∈ B := (Finset.mem_union.1 (hT1 hbT)).resolve_left hbA
    have ha : a ∈ A := (Finset.mem_union.1 (hT1 haT)).resolve_right haB
    refine ⟨(b, T.erase b), ⟨hb, ⟨?_, by rw [Finset.card_erase_of_mem hbT, hT2]; rfl⟩, ?_⟩, Finset.insert_erase hbT⟩
    · intro x hx
      obtain ⟨hxb, hxT⟩ := Finset.mem_erase.1 hx
      by_contra hxA
      have hxB : x ∈ B := (Finset.mem_union.1 (hT1 hxT)).resolve_left hxA
      rcases lt_or_gt_of_ne (hB.1 x hxB b hb hxb) with h | h
      · exact lt_asymm (H3 a ha x hxB b hb h) (hT3 a haT x hxT b hbT (H1 a ha x hxB) h)
      · exact lt_asymm (H3 a ha b hb x hxB h) (hT3 a haT b hbT x hxT (H1 a ha b hb) h)
    · intro x hx y hy z hz
      exact hT3 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz)
  unfold cnt
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)
  exact add_le_add (Finset.card_union_le _ _) (Finset.card_image_le.trans (Finset.card_product _ _).le)

lemma sep_cap (A B : Finset Plane) (hA : gpS A) (h : Sepp A B) (m : ℕ) :
    cnt isCap (A ∪ B) (m+1) ≤ cnt isCap A (m+1) + cnt isCap B (m+1) + A.card * cnt isCap B m := by
  classical
  obtain ⟨H1, H2, H3⟩ := h
  have hs : fl isCap (A ∪ B) (m+1) ⊆ (fl isCap A (m+1) ∪ fl isCap B (m+1)) ∪
      (A ×ˢ fl isCap B m).image (fun x => insert x.1 x.2) := by
    intro T hT
    rw [mem_fl] at hT
    obtain ⟨⟨hT1, hT2⟩, hT3⟩ := hT
    simp only [Finset.mem_union, mem_fl, Finset.mem_image, Finset.mem_product]
    by_cases hTA : T ⊆ A
    · exact Or.inl (Or.inl ⟨⟨hTA, hT2⟩, hT3⟩)
    by_cases hTB : T ⊆ B
    · exact Or.inl (Or.inr ⟨⟨hTB, hT2⟩, hT3⟩)
    right
    obtain ⟨b, hbT, hbA⟩ := Finset.not_subset.1 hTA
    obtain ⟨a, haT, haB⟩ := Finset.not_subset.1 hTB
    have hb : b ∈ B := (Finset.mem_union.1 (hT1 hbT)).resolve_left hbA
    have ha : a ∈ A := (Finset.mem_union.1 (hT1 haT)).resolve_right haB
    refine ⟨(a, T.erase a), ⟨ha, ⟨?_, by rw [Finset.card_erase_of_mem haT, hT2]; rfl⟩, ?_⟩, Finset.insert_erase haT⟩
    · intro x hx
      obtain ⟨hxa, hxT⟩ := Finset.mem_erase.1 hx
      by_contra hxB
      have hxA : x ∈ A := (Finset.mem_union.1 (hT1 hxT)).resolve_right hxB
      rcases lt_or_gt_of_ne (hA.1 x hxA a ha hxa) with h | h
      · exact lt_asymm (H2 x hxA a ha b hb h) (hT3 x hxT a haT b hbT h (H1 a ha b hb))
      · exact lt_asymm (H2 a ha x hxA b hb h) (hT3 a haT x hxT b hbT h (H1 x hxA b hb))
    · intro x hx y hy z hz
      exact hT3 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz)
  unfold cnt
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)
  exact add_le_add (Finset.card_union_le _ _) (Finset.card_image_le.trans (Finset.card_product _ _).le)

lemma sep_cv (A B : Finset Plane) (hA : gpS A) (hB : gpS B) (h : Sepp A B) (m : ℕ) :
    cnt isCv (A ∪ B) m ≤ cnt isCv A m + cnt isCv B m +
      ∑ i ∈ Finset.Ico 1 m, cnt isCup A i * cnt isCap B (m-i) := by
  classical
  obtain ⟨H1, H2, H3⟩ := h
  have hs : fl isCv (A ∪ B) m ⊆ (fl isCv A m ∪ fl isCv B m) ∪
      (Finset.Ico 1 m).biUnion (fun i => (fl isCup A i ×ˢ fl isCap B (m-i)).image (fun x => x.1 ∪ x.2)) := by
    intro T hT
    rw [mem_fl] at hT
    obtain ⟨⟨hT1, hT2⟩, hT3⟩ := hT
    simp only [Finset.mem_union, mem_fl, Finset.mem_image, Finset.mem_product, Prod.exists, Finset.mem_biUnion]
    by_cases hTA : T ⊆ A
    · exact Or.inl (Or.inl ⟨⟨hTA, hT2⟩, hT3⟩)
    by_cases hTB : T ⊆ B
    · exact Or.inl (Or.inr ⟨⟨hTB, hT2⟩, hT3⟩)
    right
    obtain ⟨b, hbT, hbA⟩ := Finset.not_subset.1 hTA
    obtain ⟨a, haT, haB⟩ := Finset.not_subset.1 hTB
    have hb : b ∈ B := (Finset.mem_union.1 (hT1 hbT)).resolve_left hbA
    have ha : a ∈ A := (Finset.mem_union.1 (hT1 haT)).resolve_right haB
    have hdis : Disjoint (T ∩ A) (T ∩ B) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact lt_irrefl _ (H1 x (Finset.mem_inter.1 hx).2 x (Finset.mem_inter.1 hx').2)
    have hun : T ∩ A ∪ T ∩ B = T := by
      rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.2 hT1
    have hcard : (T ∩ A).card + (T ∩ B).card = m := by
      rw [← Finset.card_union_of_disjoint hdis, hun, hT2]
    have p1 : 0 < (T ∩ A).card := Finset.card_pos.2 ⟨a, Finset.mem_inter.2 ⟨haT, ha⟩⟩
    have p2 : 0 < (T ∩ B).card := Finset.card_pos.2 ⟨b, Finset.mem_inter.2 ⟨hbT, hb⟩⟩
    refine ⟨(T ∩ A).card, Finset.mem_Ico.2 ⟨by omega, by omega⟩, T ∩ A, T ∩ B,
      ⟨⟨⟨Finset.inter_subset_right, rfl⟩, ?_⟩, ⟨Finset.inter_subset_right, by omega⟩, ?_⟩, hun⟩
    · intro x hx y hy z hz hxy hyz
      obtain ⟨hx, hx'⟩ := Finset.mem_inter.1 hx
      obtain ⟨hy, hy'⟩ := Finset.mem_inter.1 hy
      obtain ⟨hz, hz'⟩ := Finset.mem_inter.1 hz
      by_contra hc
      have hne : cross x y z ≠ 0 := hA.2 x hx' y hy' z hz' (fun h => by rw [h] at hxy; exact lt_irrefl _ hxy)
        (fun h => by rw [h] at hxy; exact lt_asymm hxy hyz) (fun h => by rw [h] at hyz; exact lt_irrefl _ hyz)
      have hlt := lt_of_le_of_ne (not_lt.1 hc) hne
      have q1 := H2 x hx' y hy' b hb hxy
      have q2 := H2 y hy' z hz' b hb hyz
      apply hT3 x hx z hz b hbT y hy
      unfold cross at *
      refine ⟨by linarith, by linarith, by linarith⟩
    · intro x hx y hy z hz hxy hyz
      obtain ⟨hx, hx'⟩ := Finset.mem_inter.1 hx
      obtain ⟨hy, hy'⟩ := Finset.mem_inter.1 hy
      obtain ⟨hz, hz'⟩ := Finset.mem_inter.1 hz
      by_contra hc
      have hne : cross x y z ≠ 0 := hB.2 x hx' y hy' z hz' (fun h => by rw [h] at hxy; exact lt_irrefl _ hxy)
        (fun h => by rw [h] at hxy; exact lt_asymm hxy hyz) (fun h => by rw [h] at hyz; exact lt_irrefl _ hyz)
      have hlt := lt_of_le_of_ne (not_lt.1 hc) hne.symm
      have q1 := H3 a ha x hx' y hy' hxy
      have q2 := H3 a ha y hy' z hz' hyz
      apply hT3 a haT z hz x hx y hy
      unfold cross at *
      refine ⟨by linarith, by linarith, by linarith⟩
  unfold cnt
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)
  refine add_le_add (Finset.card_union_le _ _) (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_))
  exact Finset.card_image_le.trans (Finset.card_product _ _).le

lemma join (A B : Finset Plane) (hA : gpS A) (hB : gpS B) : ∃ S : Finset Plane, gpS S ∧
    S.card = A.card + B.card ∧
    (∀ m, cnt isCup S (m+1) ≤ cnt isCup A (m+1) + cnt isCup B (m+1) + B.card * cnt isCup A m) ∧
    (∀ m, cnt isCap S (m+1) ≤ cnt isCap A (m+1) + cnt isCap B (m+1) + A.card * cnt isCap B m) ∧
    (∀ m, cnt isCv S m ≤ cnt isCv A m + cnt isCv B m +
      ∑ i ∈ Finset.Ico 1 m, cnt isCup A i * cnt isCap B (m-i)) := by
  classical
  obtain ⟨t, ht⟩ := sep_ex A B
  have hB' := gp_map t B hB
  refine ⟨A ∪ B.map (trE t), sep_gp _ _ hA hB' ht, ?_, fun m => ?_, fun m => ?_, fun m => ?_⟩
  · rw [Finset.card_union_of_disjoint, Finset.card_map]
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact lt_irrefl _ (ht.1 x hx x hx')
  · have := sep_cup _ _ hB' ht m
    rwa [cnt_map _ _ (cup_map t), Finset.card_map] at this
  · have := sep_cap _ _ hA ht m
    rwa [cnt_map _ _ (cap_map t), cnt_map _ _ (cap_map t)] at this
  · have := sep_cv _ _ hA hB' ht m
    simpa only [cnt_map _ _ (cv_map t), cnt_map _ _ (cap_map t)] using this

noncomputable def Fq (K a : ℝ) (q r m : ℕ) : ℝ := K^m / a^(m^2 + 2*(q-r)*(m-1))

lemma F_base (K a N : ℝ) (q r j : ℕ) (ha : 1 ≤ a) (hK : 0 ≤ K) (hN : a^(2*q) ≤ N) :
    N * (K^(j+1) / a^((j+1)^2)) ≤ N^(j+1) * Fq K a q r (j+1) := by
  have a0 : 0 < a := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h1 : a^(2*(q-r)*j) ≤ N^j := by
    calc a^(2*(q-r)*j) ≤ a^(2*q*j) := pow_le_pow_right₀ ha (by gcongr; omega)
      _ = (a^(2*q))^j := by rw [pow_mul]
      _ ≤ N^j := by gcongr
  unfold Fq
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), pow_add a]
  simp only [Nat.add_sub_cancel]
  calc N * K^(j+1) * (a^((j+1)^2) * a^(2*(q-r)*j)) ≤ N * K^(j+1) * (a^((j+1)^2) * N^j) := by gcongr
    _ = _ := by ring

lemma F_s1 (K a : ℝ) (q r j : ℕ) (ha : 1 ≤ a) (ha2 : 2 ≤ a^2) (hK : 0 ≤ K) (hr : r + 1 ≤ q) :
    Fq K a q r (j+2) ≤ Fq K a q (r+1) (j+2) / 2 := by
  have a0 : 0 < a := by linarith
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hr
  unfold Fq
  have e1 : r + 1 + p - r = p + 1 := by omega
  have e2 : r + 1 + p - (r+1) = p := by omega
  have e3 : j + 2 - 1 = j + 1 := rfl
  rw [e1, e2, e3, div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have : 2 ≤ (a^2)^(j+1) := le_trans ha2 (le_self_pow₀ (by linarith) (by omega))
  calc a^((j+2)^2+2*p*(j+1)) * 2 ≤ a^((j+2)^2+2*p*(j+1)) * (a^2)^(j+1) := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

lemma F_s2 (K a : ℝ) (q r j : ℕ) (ha : 1 ≤ a) (hK : 2 * a^(2*q+1) ≤ K) (hr : r + 1 ≤ q) :
    Fq K a q r (j+1) ≤ Fq K a q (r+1) (j+2) / 2 := by
  have a0 : 0 < a := by linarith
  have K0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hr
  unfold Fq
  have e1 : r + 1 + p - r = p + 1 := by omega
  have e2 : r + 1 + p - (r+1) = p := by omega
  have e3 : j + 2 - 1 = j + 1 := rfl
  have e4 : j + 1 - 1 = j := rfl
  have h1 : 2 * a^(2*p+3) ≤ K :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) (by norm_num)) hK
  rw [e1, e2, e3, e4, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc K^(j+1) * (a^((j+2)^2+2*p*(j+1)) * 2)
      = K^(j+1) * a^((j+1)^2+2*(p+1)*j) * (2 * a^(2*p+3)) := by
        have : (j+2)^2+2*p*(j+1) = ((j+1)^2+2*(p+1)*j) + (2*p+3) := by ring
        rw [this, pow_add]; ring
    _ ≤ K^(j+1) * a^((j+1)^2+2*(p+1)*j) * K := by gcongr
    _ = _ := by ring

lemma F_le (K a : ℝ) (q r m : ℕ) (ha : 1 ≤ a) (hK : 0 ≤ K) :
    Fq K a q r m ≤ K^m / a^(m^2) := by
  have a0 : 0 < a := by linarith
  unfold Fq
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_right₀ ha (by omega)

lemma F_top (K a : ℝ) (q m : ℕ) : Fq K a q q m = K^m / a^(m^2) := by
  unfold Fq; simp

lemma F_one (K a : ℝ) (q r : ℕ) (ha : 1 ≤ a) (hK : 2 * a^(2*q+1) ≤ K) : 1 ≤ Fq K a q r 1 := by
  have a0 : 0 < a := by linarith
  unfold Fq
  simp only [pow_one, Nat.sub_self, mul_zero, add_zero, one_pow]
  rw [one_le_div a0]
  have : a ≤ a^(2*q+1) := le_self_pow₀ ha (by omega)
  linarith

lemma prod_le (K b : ℝ) (m i : ℕ) (hb : 1 ≤ b) (hK : 0 ≤ K) (hi : i ≤ m) :
    (K^i / (b^2)^(i^2)) * (K^(m-i) / (b^2)^((m-i)^2)) ≤ K^m / b^(m^2) := by
  have b0 : 0 < b := by linarith
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_mul]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply pow_le_pow_right₀ hb
  nlinarith [sq_nonneg ((i:ℤ)-l), (by zify; nlinarith [sq_nonneg ((i:ℤ)-l)] : 2*i*l ≤ i^2+l^2)]

lemma stepU (N M K a : ℝ) (q r j : ℕ) (uA uB uA' uT cA cB nB : ℝ)
    (ha : 1 ≤ a) (ha2 : 2 ≤ a^2) (hK : 2 * a^(2*q+1) ≤ K) (hr : r + 1 ≤ q)
    (hN : 0 < N) (hM : 0 ≤ M) (hcA : 0 ≤ cA) (huA' : 0 ≤ uA')
    (hT : uT ≤ uA + uB + nB * uA') (hnB : nB ≤ M)
    (hA : N * uA ≤ cA * (M^(j+2) * Fq K a q r (j+2)))
    (hA' : N * uA' ≤ cA * (M^(j+1) * Fq K a q r (j+1)))
    (hB : N * uB ≤ cB * (M^(j+2) * Fq K a q (r+1) (j+2))) :
    N * uT ≤ (cA + cB) * (M^(j+2) * Fq K a q (r+1) (j+2)) := by
  have a0 : 0 < a := by linarith
  have K0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have f1 := F_s1 K a q r j ha ha2 K0.le hr
  have f2 := F_s2 K a q r j ha hK hr
  have g1 : cA * (M^(j+2) * Fq K a q r (j+2)) ≤ cA * (M^(j+2) * (Fq K a q (r+1) (j+2) / 2)) := by gcongr
  have g2 : cA * (M^(j+1) * Fq K a q r (j+1)) ≤ cA * (M^(j+1) * (Fq K a q (r+1) (j+2) / 2)) := by gcongr
  have g3 : N * (nB * uA') ≤ M * (N * uA') := by nlinarith [mul_nonneg hN.le huA']
  have g4 := mul_le_mul_of_nonneg_left (hA'.trans g2) hM
  have g5 := mul_le_mul_of_nonneg_left hT hN.le
  have g6 : M * (cA * (M^(j+1) * (Fq K a q (r+1) (j+2) / 2))) = cA * (M^(j+2) * (Fq K a q (r+1) (j+2) / 2)) := by ring
  nlinarith

lemma final_num (C K ε : ℝ) (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      C * k * (2 * K * k)^k * (2:ℝ)^(-((1/2-ε/2)*(k:ℝ)^2)) ≤ (2:ℝ)^(-((1/2-ε)*(k:ℝ)^2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using (Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero
  have h1 : Filter.Tendsto (fun k : ℕ => Real.log (k:ℝ) / k) Filter.atTop (nhds 0) := h0.comp tendsto_natCast_atTop_atTop
  have h2 : ∀ c : ℝ, Filter.Tendsto (fun k : ℕ => c / (k:ℝ)) Filter.atTop (nhds 0) := fun c =>
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hδ : 0 < ε/2 * Real.log 2 / 4 := by positivity
  have e1 := h1.eventually (gt_mem_nhds hδ)
  have e2 := (h2 (|Real.log C|)).eventually (gt_mem_nhds hδ)
  have e3 := (h2 (|Real.log (2*K)|)).eventually (gt_mem_nhds hδ)
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.1 (e1.and (e2.and (e3.and (Filter.eventually_ge_atTop 1))))
  refine ⟨k0, fun k hk => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hk0 k hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast g4
  have kp : (0:ℝ) < k := by linarith
  rw [div_lt_iff₀ kp] at g1 g2 g3
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
  have l1 := le_abs_self (Real.log C)
  have l2 := le_abs_self (Real.log (2*K))
  set δ := ε/2 * Real.log 2 / 4 with hd
  have e : ε/2 * Real.log 2 = 4*δ := by rw [hd]; ring
  have m1 : δ * k ≤ δ * k^2 := mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
  have m2 : (k:ℝ) * (Real.log (2*K) + Real.log k) ≤ k * (2*(δ*k)) := by
    apply mul_le_mul_of_nonneg_left _ kp.le; linarith
  have m3 : (-((1/2-ε)*(k:ℝ)^2)) * Real.log 2 - (-((1/2-ε/2)*(k:ℝ)^2)) * Real.log 2 = 4*δ*k^2 := by
    rw [← e]; ring
  nlinarith

lemma pick_q (δ : ℝ) (h0 : 0 < δ) : ∃ q : ℕ, 1 ≤ q ∧ ((2:ℝ)^(1-δ))^(2*q) ≤ ((q+q).choose q : ℝ) := by
  have h2 : (1:ℝ) < (2:ℝ)^(2*δ) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h3 := tendsto_pow_const_div_const_pow_of_one_lt 1 h2
  obtain ⟨q, hq, hq1⟩ := ((h3.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨q, hq1, ?_⟩
  have h4 := Nat.four_pow_le_two_mul_self_mul_centralBinom q (by omega)
  rw [Nat.centralBinom, two_mul q] at h4
  have h5 : (4:ℝ)^q ≤ (q+q) * ((q+q).choose q : ℝ) := by exact_mod_cast h4
  have qp : (0:ℝ) < q := by exact_mod_cast hq1
  have pp : (0:ℝ) < ((2:ℝ)^(2*δ))^q := by positivity
  rw [div_lt_iff₀ pp, pow_one] at hq
  have h6 : ((2:ℝ)^(1-δ))^(2*q) * ((2:ℝ)^(2*δ))^q = 4^q := by
    rw [pow_mul, ← mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
    ring_nf
    norm_num
  have h7 : 0 ≤ ((2:ℝ)^(1-δ))^(2*q) := by positivity
  have h8 : ((2:ℝ)^(1-δ))^(2*q) * (2*q) ≤ 4^q := by rw [← h6]; gcongr; linarith
  have h9 : ((2:ℝ)^(1-δ))^(2*q) * (2*q) ≤ ((q+q).choose q : ℝ) * (2*q) := by linarith
  exact le_of_mul_le_mul_right h9 (by positivity)

lemma avg_count (n k : ℕ) (P : Finset (Fin (n+1)) → Prop) [DecidablePred P] :
    ∑ i : Fin (n+1), (((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ P (S.map (Fin.succAboveEmb i))))).card
      = (n+1-k) * ((Finset.univ : Finset (Finset (Fin (n+1)))).filter (fun S => S.card = k ∧ P S)).card := by
  classical
  have h1 : ∀ i : Fin (n+1), (((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ P (S.map (Fin.succAboveEmb i))))).card
     = (((Finset.univ : Finset (Finset (Fin (n+1)))).filter (fun S => S.card = k ∧ P S)).filter (fun S => i ∉ S)).card := by
    intro i
    rw [← Finset.card_map (Finset.mapEmbedding (Fin.succAboveEmb i)).toEmbedding]
    congr 1
    ext S
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨T, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨by simpa using h1, h2⟩, ?_⟩
      simp [Finset.mapEmbedding_apply, Fin.succAbove_ne]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have : (S.preimage (Fin.succAboveEmb i) (Fin.succAboveEmb i).injective.injOn).map (Fin.succAboveEmb i) = S := by
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx
          obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (show x ≠ i from fun h => h3 (h ▸ hx))
          exact ⟨y, by simpa [hy] using hx, by simpa using hy⟩
      refine ⟨_, ⟨?_, ?_⟩, this⟩
      · rw [← Finset.card_map (Fin.succAboveEmb i), this, h1]
      · rw [this]; exact h2
  simp_rw [h1, Finset.card_filter _ (Finset.filter _ _)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (g := fun _ => n+1-k)]
  · simp [mul_comm]
  · intro S hS
    rw [← Finset.card_filter]
    have : Finset.univ.filter (fun i => i ∉ S) = Sᶜ := by ext; simp
    rw [this, Finset.card_compl, (Finset.mem_filter.1 hS).2.1, Fintype.card_fin]

lemma gp_par (n : ℕ) : ∃ p : Fin n → Plane, GeneralPosition p := by
  refine ⟨fun i => (((i:ℕ):ℝ), (((i:ℕ):ℝ)^2)) , ?_, ?_⟩
  · intro a b h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact Fin.ext h.1
  · intro a b c hab hac hbc
    have e : ∀ x y : Fin n, x ≠ y → ((x:ℕ):ℝ) - ((y:ℕ):ℝ) ≠ 0 := by
      intro x y h h'
      exact h (Fin.ext (by exact_mod_cast sub_eq_zero.1 h'))
    have : cross (((a:ℕ):ℝ), (((a:ℕ):ℝ)^2)) (((b:ℕ):ℝ), (((b:ℕ):ℝ)^2)) (((c:ℕ):ℝ), (((c:ℕ):ℝ)^2))
      = (((b:ℕ):ℝ)-((a:ℕ):ℝ))*(((c:ℕ):ℝ)-((a:ℕ):ℝ))*(((c:ℕ):ℝ)-((b:ℕ):ℝ)) := by
      simp only [cross]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (e _ _ hab.symm) (e _ _ hac.symm)) (e _ _ hbc.symm)

lemma cv_comp {n m : ℕ} (p : Fin m → Plane) (f : Fin n ↪ Fin m) (S : Finset (Fin n)) :
    ConvexVertices (p ∘ f) S ↔ ConvexVertices p (S.map f) := by
  unfold ConvexVertices
  simp only [Finset.forall_mem_map, Function.comp_apply]
  refine forall₂_congr fun a _ => ?_
  have : (p ∘ f) '' {b | b ∈ S ∧ b ≠ a} = p '' {b | b ∈ S.map f ∧ b ≠ f a} := by
    rw [Set.image_comp]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_map]
    constructor
    · rintro ⟨b, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨b, h1, rfl⟩, fun h => h2 (f.injective h)⟩
    · rintro ⟨⟨b, h1, rfl⟩, h2⟩; exact ⟨b, ⟨h1, fun h => h2 (by rw [h])⟩, rfl⟩
  rw [← this]; rfl

noncomputable def cvc (k : ℕ) {n : ℕ} (p : Fin n → Plane) : ℕ :=
  Set.ncard {S : Finset (Fin n) | S.card=k ∧ ConvexVertices p S}

lemma ext_bdd (k n : ℕ) : BddBelow {v : ℝ | ∃ p : Fin n → Plane, GeneralPosition p ∧
    v=(Set.ncard {S : Finset (Fin n) | S.card=k ∧ ConvexVertices p S} : ℝ)/(n.choose k : ℝ)} :=
  ⟨0, by rintro v ⟨p, _, rfl⟩; positivity⟩

lemma ext_le (k n : ℕ) (p : Fin n → Plane) (hp : GeneralPosition p) :
    extremal k n ≤ (cvc k p : ℝ)/(n.choose k : ℝ) :=
  csInf_le (ext_bdd k n) ⟨p, hp, rfl⟩

lemma le_ext (k n : ℕ) (c : ℝ) (h : ∀ p : Fin n → Plane, GeneralPosition p → c ≤ (cvc k p : ℝ)/(n.choose k : ℝ)) :
    c ≤ extremal k n := by
  obtain ⟨p, hp⟩ := gp_par n
  refine le_csInf ⟨_, p, hp, rfl⟩ ?_
  rintro v ⟨p, hp, rfl⟩
  exact h p hp

lemma ext_le_one (k n : ℕ) : extremal k n ≤ 1 := by
  classical
  obtain ⟨p, hp⟩ := gp_par n
  refine (ext_le k n p hp).trans ?_
  apply div_le_one_of_le₀ _ (by positivity)
  have : cvc k p ≤ n.choose k := by
    unfold cvc
    rw [Set.ncard_eq_toFinset_card']
    calc _ ≤ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
          apply Finset.card_le_card
          intro S hS
          simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hS
          exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS.1⟩
      _ = _ := by simp
  exact_mod_cast this

lemma cvc_eq (k : ℕ) {n : ℕ} (p : Fin n → Plane) [DecidablePred (ConvexVertices p)] :
    cvc k p = ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ ConvexVertices p S)).card := by
  unfold cvc
  rw [← Set.ncard_coe_finset]
  congr 1
  ext S; simp

lemma ext_succ (k n : ℕ) (hk : k ≤ n) : extremal k n ≤ extremal k (n+1) := by
  classical
  apply le_ext
  intro p hp
  have h1 : ∀ i : Fin (n+1), extremal k n * (n.choose k : ℝ) ≤ cvc k (p ∘ Fin.succAboveEmb i) := by
    intro i
    have hpos : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
    rw [← le_div_iff₀ hpos]
    apply ext_le
    refine ⟨hp.1.comp (Fin.succAboveEmb i).injective, fun a b c h1 h2 h3 => hp.2 _ _ _ ?_ ?_ ?_⟩
    · exact fun h => h1 ((Fin.succAboveEmb i).injective h)
    · exact fun h => h2 ((Fin.succAboveEmb i).injective h)
    · exact fun h => h3 ((Fin.succAboveEmb i).injective h)
  have h2 := avg_count n k (ConvexVertices p)
  have h3 : ∑ i : Fin (n+1), cvc k (p ∘ Fin.succAboveEmb i) = (n+1-k) * cvc k p := by
    rw [cvc_eq k p, ← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cvc_eq]
    congr 1
    apply Finset.filter_congr
    intro S _
    rw [cv_comp]
  have h4 : ((n:ℝ)+1) * (extremal k n * (n.choose k : ℝ)) ≤ ((n+1-k : ℕ):ℝ) * cvc k p := by
    rw [← Nat.cast_mul, ← h3, Nat.cast_sum]
    calc _ = ∑ i : Fin (n+1), extremal k n * (n.choose k : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i
  have h5 : (n.choose k : ℝ) * ((n:ℝ)+1) = ((n+1).choose k : ℝ) * ((n+1-k : ℕ):ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n k
  have hpos : (0:ℝ) < (n+1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hpos2 : (0:ℝ) < ((n+1-k : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n+1-k)
  rw [le_div_iff₀ hpos]
  apply le_of_mul_le_mul_left _ hpos2
  linarith [mul_comm (extremal k n) 1, congrArg (fun x => extremal k n * x) h5, (by ring : ((n+1-k : ℕ):ℝ) * (extremal k n * ((n+1).choose k : ℝ)) = extremal k n * (((n+1).choose k : ℝ) * ((n+1-k : ℕ):ℝ))), (by ring : ((n:ℝ)+1) * (extremal k n * (n.choose k : ℝ)) = extremal k n * ((n.choose k : ℝ) * ((n:ℝ)+1)))]

lemma ext_mono (k n m : ℕ) (hk : k ≤ n) (hm : n ≤ m) : extremal k n ≤ extremal k m := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (ext_succ k m (hk.trans hm))

lemma part1 (k : ℕ) : Filter.Tendsto (extremal k) Filter.atTop (nhds (limitingDensity k)) := by
  have hb : BddAbove {v | ∃ n : ℕ, k ≤ n ∧ v=extremal k n} :=
    ⟨1, by rintro v ⟨n, _, rfl⟩; exact ext_le_one k n⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, ⟨n, hn, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (⟨_, k, le_rfl, rfl⟩ : Set.Nonempty {v | ∃ n : ℕ, k ≤ n ∧ v=extremal k n}) (show limitingDensity k - ε < sSup {v | ∃ n : ℕ, k ≤ n ∧ v=extremal k n} by unfold limitingDensity; linarith)
  refine ⟨n, fun m hm => ?_⟩
  have h1 := ext_mono k n m hn hm
  have h2 : extremal k m ≤ limitingDensity k := le_csSup hb ⟨m, hn.trans hm, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma cnt_one (P : Finset Plane → Prop) (T : Finset Plane) : cnt P T 1 ≤ T.card := by
  classical
  unfold cnt fl
  refine (Finset.card_filter_le _ _).trans ?_
  simp

lemma base_u (P : Finset Plane → Prop) (X : Finset Plane) (q r : ℕ) (K a N : ℝ) (ha : 1 ≤ a)
    (hN : a^(2*q) ≤ N) (hK : 0 ≤ K)
    (hu : ∀ m, 1 ≤ m → (cnt P X m : ℝ) ≤ (X.card:ℝ)^m * (K^m/a^(m^2))) (m : ℕ) (hm : 1 ≤ m) :
    N * cnt P X m ≤ (N*X.card)^m * Fq K a q r m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have a0 : 0 < a := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc N * cnt P X (j+1) ≤ N * ((X.card:ℝ)^(j+1) * (K^(j+1)/a^((j+1)^2))) := by gcongr; exact hu _ hm
    _ = (X.card:ℝ)^(j+1) * (N * (K^(j+1)/a^((j+1)^2))) := by ring
    _ ≤ (X.card:ℝ)^(j+1) * (N^(j+1) * Fq K a q r (j+1)) :=
        mul_le_mul_of_nonneg_left (F_base K a N q r j ha hK hN) (by positivity)
    _ = _ := by rw [mul_pow]; ring

lemma one_u (P : Finset Plane → Prop) (T : Finset Plane) (q r : ℕ) (K a N C x : ℝ) (ha : 1 ≤ a)
    (hN : 0 < N) (hK : 2 * a^(2*q+1) ≤ K) (hC : 0 ≤ C) (hx : 0 ≤ x) (hT : (T.card : ℝ) = C * x) :
    N * cnt P T 1 ≤ C * ((N*x)^1 * Fq K a q r 1) := by
  have h1 : (cnt P T 1 : ℝ) ≤ C * x := by rw [← hT]; exact_mod_cast cnt_one P T
  have h2 := F_one K a q r ha hK
  calc N * cnt P T 1 ≤ N * (C * x) := by gcongr
    _ = C * ((N*x)^1 * 1) := by ring
    _ ≤ _ := by gcongr

lemma drop_u (N u c M F G : ℝ) (hN : 0 < N) (h : N * u ≤ c * (M * F)) (hc : c ≤ N) (hM : 0 ≤ M)
    (hF : 0 ≤ F) (hG : F ≤ G) : u ≤ M * G := by
  apply le_of_mul_le_mul_left _ hN
  calc N * u ≤ c * (M * F) := h
    _ ≤ N * (M * G) := by gcongr

lemma tree (X : Finset Plane) (hX : gpS X) (q : ℕ) (K a b N : ℝ) (hb : 1 ≤ b) (hab : a = b^2)
    (ha2 : 2 ≤ a^2) (hN : a^(2*q) ≤ N)
    (hNc : ∀ r s, r ≤ q → s ≤ q → (((r+s).choose r : ℕ):ℝ) ≤ N) (hK : 2*a^(2*q+1) ≤ K)
    (hu : ∀ m, 1 ≤ m → (cnt isCup X m : ℝ) ≤ (X.card:ℝ)^m * (K^m/a^(m^2)))
    (hd : ∀ m, 1 ≤ m → (cnt isCap X m : ℝ) ≤ (X.card:ℝ)^m * (K^m/a^(m^2))) :
    ∀ L r s : ℕ, r+s = L → r ≤ q → s ≤ q → ∃ T : Finset Plane, gpS T ∧ T.card = (r+s).choose r * X.card ∧
      (∀ m : ℕ, 1 ≤ m → N * (cnt isCup T m : ℝ) ≤ (((r+s).choose r : ℕ) : ℝ) * ((N*X.card)^m * Fq K a q r m)) ∧
      (∀ m : ℕ, 1 ≤ m → N * (cnt isCap T m : ℝ) ≤ (((r+s).choose r : ℕ) : ℝ) * ((N*X.card)^m * Fq K a q s m)) ∧
      (∀ m : ℕ, (cnt isCv T m : ℝ) + m*((N*X.card)^m * (K^m/b^(m^2))) ≤
        (((r+s).choose r : ℕ) : ℝ) * (cnt isCv X m + m*((N*X.card)^m*(K^m/b^(m^2))))) := by
  have ha : 1 ≤ a := by rw [hab]; exact one_le_pow₀ hb
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have K0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  intro L
  induction L with
  | zero =>
    intro r s h _ _
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
    refine ⟨X, hX, by simp, fun m hm => ?_, fun m hm => ?_, fun m => ?_⟩
    · simpa using base_u isCup X q 0 K a N ha hN K0.le hu m hm
    · simpa using base_u isCap X q 0 K a N ha hN K0.le hd m hm
    · simp
  | succ L ih =>
    intro r s h hr hs
    by_cases h0 : r = 0 ∨ s = 0
    · have hc : (r+s).choose r = 1 := by rcases h0 with rfl | rfl <;> simp
      rw [hc]
      refine ⟨X, hX, by simp, fun m hm => ?_, fun m hm => ?_, fun m => ?_⟩
      · simpa using base_u isCup X q r K a N ha hN K0.le hu m hm
      · simpa using base_u isCap X q s K a N ha hN K0.le hd m hm
      · simp
    push Not at h0
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.1
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.2
    simp only [Nat.succ_eq_add_one] at *
    obtain ⟨A, gA, cA, uA, dA, vA⟩ := ih r (s+1) (by omega) (by omega) hs
    obtain ⟨B, gB, cB, uB, dB, vB⟩ := ih (r+1) s (by omega) hr (by omega)
    obtain ⟨T, gT, cT, uT, dT, vT⟩ := join A B gA gB
    have nA := hNc r (s+1) (by omega) hs
    have nB := hNc (r+1) s hr (by omega)
    have pas : (r+1+(s+1)).choose (r+1) = (r+(s+1)).choose r + (r+1+s).choose (r+1) := by
      rw [show r+1+(s+1) = (r+(s+1))+1 by ring, Nat.choose_succ_succ, show r+1+s = r+(s+1) by ring]
    rw [pas]
    generalize (r+(s+1)).choose r = α at *
    generalize (r+1+s).choose (r+1) = β at *
    have M0 : 0 ≤ N * X.card := by positivity
    have hTc : (T.card:ℝ) = ((α+β:ℕ):ℝ) * X.card := by rw [cT, cA, cB]; push_cast; ring
    have cA' : (A.card:ℝ) ≤ N * X.card := by rw [cA]; push_cast; gcongr
    have cB' : (B.card:ℝ) ≤ N * X.card := by rw [cB]; push_cast; gcongr
    refine ⟨T, gT, by rw [cT, cA, cB]; ring, fun m hm => ?_, fun m hm => ?_, fun m => ?_⟩
    · rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · obtain rfl : m = 1 := by omega
        exact one_u isCup T q (r+1) K a N _ _ ha hN0 hK (by positivity) (by positivity) hTc
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm2
        rw [Nat.cast_add]
        exact stepU N (N*X.card) K a q r j _ _ (cnt isCup A (j+1)) _ α β B.card ha ha2 hK hr hN0 M0 (by positivity) (by positivity)
          (by exact_mod_cast uT (j+1)) cB' (uA _ (by omega)) (uA _ (by omega)) (uB _ (by omega))
    · rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · obtain rfl : m = 1 := by omega
        exact one_u isCap T q (s+1) K a N _ _ ha hN0 hK (by positivity) (by positivity) hTc
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm2
        rw [Nat.cast_add, add_comm (α:ℝ)]
        exact stepU N (N*X.card) K a q s j _ _ (cnt isCap B (j+1)) _ β α A.card ha ha2 hK hs hN0 M0 (by positivity) (by positivity)
          (by have := dT (j+1); rw [add_comm (cnt isCap A _)] at this; exact_mod_cast this) cA' (dB _ (by omega)) (dB _ (by omega)) (dA _ (by omega))
    · have hF : ∀ r m, 0 ≤ Fq K a q r m := fun r m => by unfold Fq; positivity
      have hsum : ((∑ i ∈ Finset.Ico 1 m, cnt isCup A i * cnt isCap B (m-i) : ℕ):ℝ) ≤ m*((N*X.card)^m * (K^m/b^(m^2))) := by
        rw [Nat.cast_sum]
        have : ∀ i ∈ Finset.Ico 1 m, ((cnt isCup A i * cnt isCap B (m-i) : ℕ):ℝ) ≤ (N*X.card)^m * (K^m/b^(m^2)) := by
          intro i hi
          obtain ⟨i1, i2⟩ := Finset.mem_Ico.1 hi
          have l1 := drop_u _ _ _ _ _ _ hN0 (uA i i1) nA (by positivity) (hF _ _) (F_le K a q r i ha K0.le)
          have l2 := drop_u _ _ _ _ _ _ hN0 (dB (m-i) (by omega)) nB (by positivity) (hF _ _) (F_le K a q s (m-i) ha K0.le)
          rw [Nat.cast_mul]
          calc _ ≤ ((N*X.card)^i * (K^i/a^(i^2))) * ((N*X.card)^(m-i) * (K^(m-i)/a^((m-i)^2))) := by gcongr
            _ = ((N*X.card)^i * (N*X.card)^(m-i)) * ((K^i/a^(i^2)) * (K^(m-i)/a^((m-i)^2))) := by ring
            _ = (N*X.card)^m * ((K^i/a^(i^2)) * (K^(m-i)/a^((m-i)^2))) := by rw [← pow_add, Nat.add_sub_cancel' i2.le]
            _ ≤ _ := by
              rw [hab]
              exact mul_le_mul_of_nonneg_left (prod_le K b m i hb K0.le i2.le) (by positivity)
        refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
        rw [Nat.card_Ico, nsmul_eq_mul]
        gcongr
        omega
      have h1 : (cnt isCv T m : ℝ) ≤ cnt isCv A m + cnt isCv B m + ((∑ i ∈ Finset.Ico 1 m, cnt isCup A i * cnt isCap B (m-i) : ℕ):ℝ) := by
        exact_mod_cast vT m
      have h2 := vA m
      have h3 := vB m
      rw [Nat.cast_add, add_mul]
      linarith

lemma levels (q : ℕ) (hq : 1 ≤ q) (K a b : ℝ) (N : ℕ) (hNdef : N = (q+q).choose q) (hb : 1 ≤ b) (hab : a = b^2)
    (ha2 : 2 ≤ a^2) (hN : a^(2*q) ≤ N) (hK : 2*a^(2*q+1) ≤ K) :
    2 ≤ N ∧ ∀ l : ℕ, ∃ X : Finset Plane, gpS X ∧ X.card = N^l ∧
      (∀ m, 1 ≤ m → (cnt isCup X m : ℝ) ≤ (X.card:ℝ)^m * (K^m/a^(m^2))) ∧
      (∀ m, 1 ≤ m → (cnt isCap X m : ℝ) ≤ (X.card:ℝ)^m * (K^m/a^(m^2))) ∧
      (∀ m, 2 ≤ m → (cnt isCv X m : ℝ) ≤ (X.card:ℝ)^m * (2*N*m*(K^m/b^(m^2)))) := by
  have ha : 1 ≤ a := by rw [hab]; exact one_le_pow₀ hb
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have K0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hN2 : 2 ≤ N := by
    have : (2:ℝ) ≤ N := by
      refine le_trans ?_ hN
      rw [pow_mul]
      exact le_trans ha2 (le_self_pow₀ (by linarith) (by omega))
    exact_mod_cast this
  have hN2' : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0:ℝ) < N := by linarith
  refine ⟨hN2, fun l => ?_⟩
  induction l with
  | zero =>
    have hz : ∀ (P : Finset Plane → Prop) m, 2 ≤ m → cnt P {((0:ℝ),(0:ℝ))} m = 0 := by
      intro P m hm
      unfold cnt fl
      rw [Finset.powersetCard_eq_empty.2 (by simp; omega)]
      simp
    have hu : ∀ (P : Finset Plane → Prop) m, 1 ≤ m → (cnt P {((0:ℝ),(0:ℝ))} m : ℝ) ≤ ((Finset.card {((0:ℝ),(0:ℝ))} : ℕ):ℝ)^m * (K^m/a^(m^2)) := by
      intro P m hm
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · obtain rfl : m = 1 := by omega
        have h1 : (cnt P {((0:ℝ),(0:ℝ))} 1 : ℝ) ≤ 1 := by exact_mod_cast cnt_one P {((0:ℝ),(0:ℝ))}
        have h2 := (F_one K a q 0 ha hK).trans (F_le K a q 0 1 ha K0.le)
        simpa using h1.trans h2
      · rw [hz P m hm2]; push_cast; positivity
    refine ⟨{((0:ℝ),(0:ℝ))}, ?_, by simp, hu _, hu _, ?_⟩
    · constructor
      · intro a ha b hb hab
        rw [Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab
      · intro a ha b hb c _ hab
        rw [Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab
    · intro m hm
      rw [hz _ m hm]; push_cast; positivity
  | succ l ih =>
    obtain ⟨X, gX, cX, uX, dX, vX⟩ := ih
    have hNc : ∀ r s, r ≤ q → s ≤ q → (((r+s).choose r : ℕ):ℝ) ≤ N := by
      intro r s hr hs
      have h1 : (r+s).choose r ≤ (r+q).choose r := Nat.choose_le_choose _ (by omega)
      have h2 : (r+q).choose q ≤ (q+q).choose q := Nat.choose_le_choose _ (by omega)
      rw [← Nat.choose_symm_add] at h2
      rw [hNdef]; exact_mod_cast h1.trans h2
    obtain ⟨T, gT, cT, uT, dT, vT⟩ := tree X gX q K a b N hb hab ha2 hN hNc hK uX dX _ q q rfl le_rfl le_rfl
    rw [← hNdef] at cT uT dT vT
    have hTc : (T.card:ℝ) = N * X.card := by rw [cT]; push_cast; ring
    refine ⟨T, gT, by rw [cT, cX]; ring, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
    · rw [hTc, ← F_top K a q m]
      exact le_of_mul_le_mul_left (uT m hm) hN0
    · rw [hTc, ← F_top K a q m]
      exact le_of_mul_le_mul_left (dT m hm) hN0
    · have h1 := vT m
      have h2 := vX m hm
      rw [hTc]
      set H := K^m/b^(m^2) with hH
      have H0 : 0 ≤ H := by positivity
      have h3 : (2:ℝ)*N ≤ (N:ℝ)^m := by
        calc (2:ℝ)*N ≤ N^2 := by nlinarith
          _ ≤ (N:ℝ)^m := pow_le_pow_right₀ (by linarith) hm
      have h4 : 0 ≤ (m:ℝ)*(((N:ℝ)*X.card)^m * H) := by positivity
      have h5 : (N:ℝ) * cnt isCv X m ≤ N * ((X.card:ℝ)^m * (2*N*m*H)) := by gcongr
      have h6 : (N:ℝ) * ((X.card:ℝ)^m * (2*N*m*H)) ≤ N * ((X.card:ℝ)^m * (N^m*m*H)) := by gcongr
      have h7 : (N:ℝ) * ((X.card:ℝ)^m * (N^m*m*H)) = N * (m * ((N*X.card)^m*H)) := by rw [mul_pow]; ring
      have h8 : ((N:ℝ)*X.card)^m * (2*N*m*H) = 2 * (N * (m * ((N*X.card)^m*H))) := by ring
      rw [h8]
      linarith [mul_add (N:ℝ) (cnt isCv X m) (m * ((N*X.card)^m*H))]

lemma hull3 (p q r x : Plane) (h1 : 0 < cross p q x) (h2 : 0 < cross q r x) (h3 : 0 < cross r p x)
    (s : Set Plane) (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) : x ∈ convexHull ℝ s := by
  have hc : Convex ℝ (convexHull ℝ s) := convex_convexHull ℝ s
  have hp' := subset_convexHull ℝ s hp
  have hq' := subset_convexHull ℝ s hq
  have hr' := subset_convexHull ℝ s hr
  set D := cross q r x + cross r p x + cross p q x with hD
  have D0 : 0 < D := by linarith
  have hx : x = (cross q r x / D) • p + (cross r p x / D) • q + (cross p q x / D) • r := by
    have e1 : D * x.1 = cross q r x * p.1 + cross r p x * q.1 + cross p q x * r.1 := by
      rw [hD]; unfold cross; ring
    have e2 : D * x.2 = cross q r x * p.2 + cross r p x * q.2 + cross p q x * r.2 := by
      rw [hD]; unfold cross; ring
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp; linarith
  have := hc.sum_mem (t := (Finset.univ : Finset (Fin 3))) (w := ![cross q r x / D, cross r p x / D, cross p q x / D])
    (z := ![p, q, r]) (by intro i _; fin_cases i <;> simp <;> positivity)
    (by simp [Fin.sum_univ_three]; field_simp; linarith) (by intro i _; fin_cases i <;> simpa)
  rw [hx]
  simpa [Fin.sum_univ_three] using this

lemma cv_imp {n : ℕ} (p : Fin n ↪ Plane) (S : Finset (Fin n)) (h : ConvexVertices p S) : isCv (S.map p) := by
  unfold isCv
  simp only [Finset.forall_mem_map]
  rintro a ha b hb c hc x hx ⟨h1, h2, h3⟩
  refine h x hx (hull3 _ _ _ _ h1 h2 h3 _ ⟨a, ⟨ha, ?_⟩, rfl⟩ ⟨b, ⟨hb, ?_⟩, rfl⟩ ⟨c, ⟨hc, ?_⟩, rfl⟩)
  · rintro rfl; unfold cross at h1; linarith
  · rintro rfl; unfold cross at h2; linarith
  · rintro rfl; unfold cross at h3; linarith

lemma ext_le_cnt (X : Finset Plane) (hX : gpS X) (k : ℕ) :
    extremal k X.card ≤ (cnt isCv X k : ℝ) / (X.card.choose k : ℝ) := by
  classical
  let p : Fin X.card ↪ Plane := X.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hp : ∀ i, p i ∈ X := fun i => (X.equivFin.symm i).2
  have hg : GeneralPosition p := by
    refine ⟨p.injective, fun a b c h1 h2 h3 => hX.2 _ (hp a) _ (hp b) _ (hp c) ?_ ?_ ?_⟩
    · exact fun h => h1 (p.injective h)
    · exact fun h => h2 (p.injective h)
    · exact fun h => h3 (p.injective h)
  refine (ext_le k _ p hg).trans ?_
  gcongr
  rw [cvc_eq]
  unfold cnt
  rw [← Finset.card_map (Finset.mapEmbedding p).toEmbedding]
  apply Finset.card_le_card
  intro T hT
  obtain ⟨S, hS, rfl⟩ := Finset.mem_map.1 hT
  obtain ⟨-, hS1, hS2⟩ := Finset.mem_filter.1 hS
  rw [mem_fl]
  refine ⟨⟨?_, by simpa using hS1⟩, cv_imp p S hS2⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hx
  exact hp i

lemma choose_lb (n k : ℕ) (hk : 1 ≤ k) (h : 2*k ≤ n) : (n:ℝ)^k ≤ (2*k)^k * (n.choose k : ℝ) := by
  have h1 := Nat.pow_le_choose (α := ℝ) k n
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : (n:ℝ) ≤ 2 * ((n+1-k : ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 2*(n+1-k))
  have h3 : (k.factorial : ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  calc (n:ℝ)^k ≤ (2 * ((n+1-k : ℕ):ℝ))^k := by gcongr
    _ = 2^k * ((n+1-k : ℕ):ℝ)^k := by rw [mul_pow]
    _ ≤ 2^k * ((n.choose k : ℝ) * k.factorial) := by gcongr
    _ ≤ 2^k * ((n.choose k : ℝ) * (k:ℝ)^k) := by gcongr
    _ = _ := by rw [mul_pow]; ring

lemma part2 (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      limitingDensity k ≤ (2 : ℝ)^(-((1/2-ε)*(k : ℝ)^2)) := by
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1/2 := ⟨min ε (1/2), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨q, hq, hqN⟩ := pick_q δ d0
  set a : ℝ := (2:ℝ)^(1-δ) with ha
  set b : ℝ := (2:ℝ)^((1-δ)/2) with hbd
  have hb : 1 ≤ b := Real.one_le_rpow (by norm_num) (by linarith)
  have b0 : 0 < b := by linarith
  have hab : a = b^2 := by
    rw [ha, hbd, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have ha2 : 2 ≤ a^2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    calc (2:ℝ) = 2^(1:ℝ) := by simp
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have a0 : 0 < a := by rw [hab]; positivity
  obtain ⟨N, hNd⟩ : ∃ N, N = (q+q).choose q := ⟨_, rfl⟩
  rw [← hNd] at hqN
  obtain ⟨K, hKd⟩ : ∃ K, K = 2*a^(2*q+1) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hKd]; positivity
  obtain ⟨hN2, hlev⟩ := levels q hq K a b N hNd hb hab ha2 hqN hKd.ge
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨k0, hk0⟩ := final_num (2*N) K ε (by positivity) K0 hε
  refine ⟨max k0 2, fun k hk => ?_⟩
  have hk1 : k0 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  refine le_trans ?_ (hk0 k hk1)
  refine csSup_le (⟨_, k, le_rfl, rfl⟩ : Set.Nonempty {v | ∃ n : ℕ, k ≤ n ∧ v=extremal k n}) ?_
  rintro v ⟨n, hn, rfl⟩
  obtain ⟨X, gX, cX, -, -, vX⟩ := hlev (n + 2*k)
  have hbig : n + 2*k ≤ X.card := by rw [cX]; exact (Nat.lt_pow_self (by omega)).le
  refine (ext_mono k n X.card hn (by omega)).trans ((ext_le_cnt X gX k).trans ?_)
  have hpos : (0:ℝ) < X.card.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_le_iff₀ hpos]
  have hH : K^k/b^(k^2) ≤ K^k * (2:ℝ)^(-((1/2-ε/2)*(k:ℝ)^2)) := by
    rw [div_eq_mul_inv]
    gcongr
    rw [hbd, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [sq_nonneg (k:ℝ), mul_le_mul_of_nonneg_right d1 (sq_nonneg (k:ℝ))]
  calc (cnt isCv X k : ℝ) ≤ (X.card:ℝ)^k * (2*N*k*(K^k/b^(k^2))) := vX k hk2
    _ ≤ ((2*k)^k * (X.card.choose k : ℝ)) * (2*N*k*(K^k * (2:ℝ)^(-((1/2-ε/2)*(k:ℝ)^2)))) := by
        gcongr
        exact choose_lb _ _ (by omega) (by omega)
    _ = _ := by rw [mul_pow (2*K), mul_pow 2 K, mul_pow 2 (k:ℝ)]; ring

end Prove2MeErdosHammerConvexDensities.Proof_extremal_density

open Prove2MeErdosHammerConvexDensities.Proof_extremal_density

theorem Prove2MeErdosHammerConvexDensities.extremal_density :
    (∀ k : ℕ, 3 ≤ k → Filter.Tendsto (extremal k) Filter.atTop (nhds (limitingDensity k))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      limitingDensity k ≤ (2 : ℝ)^(-((1/2-ε)*(k : ℝ)^2)) := by
  exact ⟨fun k _ => part1 k, part2⟩
