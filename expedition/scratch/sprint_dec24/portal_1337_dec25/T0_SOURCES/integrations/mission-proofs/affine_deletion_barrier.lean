-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdos85AffinePolarityBarrier.Proof_affine_deletion_barrier.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdos85AffinePolarityBarrier

open Prove2MeErdos85AffinePolarityBarrier

open scoped BigOperators

namespace Prove2MeErdos85AffinePolarityBarrier.Proof_affine_deletion_barrier

def A0 {F : Type*} [Field F] (p q : F × F) : Prop := p.2 + q.2 = p.1 * q.1

def On {F : Type*} [Field F] : F ⊕ (F × F) → F × F → Prop
  | .inl c, p => p.1 = c
  | .inr w, p => A0 p w

def W {F : Type*} [Field F] (u : F × F) (t : F) : F × F := (t, u.1 * t - u.2)

def Dl {F : Type*} [Field F] (G : SimpleGraph (F × F)) (x y : F × F) : Prop :=
  A0 x y ∧ x ≠ y ∧ ¬ G.Adj x y

open Classical in
noncomputable def DD {F : Type*} [Field F] [Fintype F] (G : SimpleGraph (F × F)) :
    Finset ((F × F) × (F × F)) := Finset.univ.filter (fun p => Dl G p.1 p.2)

open Classical in
noncomputable def dg {F : Type*} [Field F] [Fintype F] (G : SimpleGraph (F × F)) (v : F × F) : ℕ :=
  (Finset.univ.filter (fun y => Dl G y v)).card

open Classical in
noncomputable def Out {F : Type*} [Field F] [Fintype F] (G : SimpleGraph (F × F))
    (L : F ⊕ (F × F)) (h : F × F) : Finset (F × F) :=
  Finset.univ.filter (fun y => G.Adj h y ∧ ¬ On L y)

theorem A0_symm {F : Type*} [Field F] {p q : F × F} (h : A0 p q) : A0 q p := by
  unfold A0 at *; rw [add_comm, h, mul_comm]

theorem A0_W {F : Type*} [Field F] (u : F × F) (t : F) : A0 u (W u t) := by
  simp [A0, W]

theorem eq_W {F : Type*} [Field F] {u w : F × F} (h : A0 u w) : w = W u w.1 := by
  unfold A0 at h
  ext
  · rfl
  · simp only [W]; linear_combination h

theorem line_unique {F : Type*} [Field F] {L M : F ⊕ (F × F)} {p p' : F × F} (hne : p ≠ p')
    (h1 : On L p) (h2 : On L p') (h3 : On M p) (h4 : On M p') : L = M := by
  have key : p.1 = p'.1 → p.2 ≠ p'.2 := fun h h' => hne (Prod.ext h h')
  rcases L with c | w <;> rcases M with c' | w' <;> simp only [On, A0] at h1 h2 h3 h4
  · rw [← h1, ← h3]
  · exfalso
    have e : p.1 = p'.1 := by rw [h1, h2]
    refine key e ?_
    rw [e] at h3
    linear_combination h3 - h4
  · exfalso
    have e : p.1 = p'.1 := by rw [h3, h4]
    refine key e ?_
    rw [e] at h1
    linear_combination h1 - h2
  · have hx : p.1 ≠ p'.1 := by
      intro e
      refine key e ?_
      rw [e] at h1
      linear_combination h1 - h2
    have hw : w.1 = w'.1 := by
      have : (p.1 - p'.1) * (w.1 - w'.1) = 0 := by linear_combination h2 - h1 + h3 - h4
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hx
      · exact sub_eq_zero.1 h
    congr 1
    refine Prod.ext hw ?_
    rw [hw] at h1
    linear_combination h1 - h3

theorem noC4 {V : Type*} {G : SimpleGraph V} (hfree : FourCycleFree G) {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) (hac : a ≠ c)
    (hbd : b ≠ d) : False := by
  apply hfree
  have n1 := h1.ne
  have n2 := h2.ne
  have n3 := h3.ne
  have n4 := h4.ne
  refine ⟨⟨![a, b, c, d], ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · exact ⟨h1, h2, h3, h4⟩

theorem exists_ctr {F : Type*} [Field F] {x v : F × F} (h : x.1 ≠ v.1) :
    ∃ y, A0 x y ∧ A0 v y := by
  have h' : x.1 - v.1 ≠ 0 := sub_ne_zero.2 h
  refine ⟨W x ((x.2 - v.2) / (x.1 - v.1)), A0_W _ _, ?_⟩
  simp only [A0, W]
  field_simp
  ring

theorem loop_zero {F : Type*} [Field F] (h2 : (2 : F) = 0) {x : F × F} (h : A0 x x) : x.1 = 0 := by
  unfold A0 at h
  have : x.1 * x.1 = 0 := by linear_combination x.2 * h2 - h
  exact mul_self_eq_zero.1 this

open Classical in
theorem path_root {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) = 0) (G : SimpleGraph (F × F))
    (hfree : FourCycleFree G) (c : F) (u v : F × F) (huv : G.Adj u v) (hn : ¬ A0 u v) :
    Fintype.card F ≤ 5 + ((Finset.univ.filter (fun t => Dl G u (W u t))).card
      + (Finset.univ.filter (fun t => t ≠ c ∧ ∃ y, Dl G (W u t) y)).card
      + dg G v) := by
  have hB3 : (Finset.univ.filter (fun t => ∃ y, A0 (W u t) y ∧ Dl G y v)).card ≤ dg G v := by
    unfold dg
    refine Finset.card_le_card_of_forall_subsingleton (fun t y => A0 (W u t) y) ?_ ?_
    · intro t ht
      obtain ⟨y, hy, hd⟩ := (Finset.mem_filter.1 ht).2
      exact ⟨y, by simpa using hd, hy⟩
    · intro y hy t ht t' ht'
      have hy := (Finset.mem_filter.1 hy).2
      have huy : u ≠ y := by rintro rfl; exact hn hy.1
      have := line_unique (L := .inr (W u t)) (M := .inr (W u t')) huy (A0_W _ _)
        (A0_symm ht.2) (A0_W _ _) (A0_symm ht'.2)
      have := Sum.inr.inj this
      exact congrArg Prod.fst this
  have hsub : (Finset.univ : Finset F) ⊆ ({u.1, v.1, 0, c, (u.2 - v.2) / u.1} : Finset F) ∪
      ((Finset.univ.filter (fun t => Dl G u (W u t))) ∪
      (Finset.univ.filter (fun t => t ≠ c ∧ ∃ y, Dl G (W u t) y)) ∪
      (Finset.univ.filter (fun t => ∃ y, A0 (W u t) y ∧ Dl G y v))) := by
    intro t _
    by_contra hcon
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, not_or, not_exists, not_and] at hcon
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2⟩, b3⟩ := hcon
    obtain ⟨y, hxy, hvy⟩ := exists_ctr (x := W u t) (v := v) a2
    have hux : u ≠ W u t := fun h => a1 (congrArg Prod.fst h).symm
    have hxy' : W u t ≠ y := by
      rintro h
      rw [← h] at hxy
      exact a3 (loop_zero h2 hxy)
    have hyv : y ≠ v := by
      rintro rfl
      have hv0 := loop_zero h2 hvy
      have e : u.1 * t - u.2 + y.2 = 0 := by
        have := hxy
        simp only [A0, W, hv0, mul_zero] at this
        exact this
      have hu0 : u.1 ≠ 0 := by
        intro h0
        apply hn
        rw [h0] at e
        simp only [A0, h0]
        linear_combination e + u.2 * h2
      apply a5
      rw [eq_div_iff hu0]
      linear_combination e
    have huy : u ≠ y := by rintro rfl; exact hn (A0_symm hvy)
    have hxv : W u t ≠ v := fun h => a2 (congrArg Prod.fst h)
    have g1 : G.Adj u (W u t) := by
      by_contra h; exact b1 ⟨A0_W _ _, hux, h⟩
    have g2 : G.Adj (W u t) y := by
      by_contra h; exact b2 a4 y ⟨hxy, hxy', h⟩
    have g3 : G.Adj y v := by
      by_contra h; exact b3 y hxy ⟨A0_symm hvy, hyv, h⟩
    exact noC4 hfree g1 g2 g3 huv.symm huy hxv
  have h5 : ({u.1, v.1, 0, c, (u.2 - v.2) / u.1} : Finset F).card ≤ 5 := Finset.card_le_five
  have := Finset.card_le_card hsub
  rw [Finset.card_univ] at this
  refine this.trans ((Finset.card_union_le _ _).trans ?_)
  refine add_le_add h5 ((Finset.card_union_le _ _).trans ?_)
  exact add_le_add (Finset.card_union_le _ _) hB3

theorem center_coord {F : Type*} [Field F] (L : F ⊕ (F × F)) :
    ∃ c : F, ∀ u t, t ≠ c → L ≠ .inr (W u t) := by
  rcases L with c | w
  · exact ⟨0, fun _ _ _ h => by simp at h⟩
  · refine ⟨w.1, fun u t ht h => ht ?_⟩
    have := Sum.inr.inj h
    rw [this]; rfl

open Classical in
theorem pathCount {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) = 0) (G : SimpleGraph (F × F))
    (hfree : FourCycleFree G) (L : F ⊕ (F × F)) (R : Finset (F × F)) (hR : ∀ u ∈ R, On L u)
    (v : F × F → F × F) (hv : ∀ u ∈ R, G.Adj u (v u) ∧ ¬ A0 u (v u)) :
    R.card * Fintype.card F ≤ 5 * R.card + 2 * (DD G).card + ∑ u ∈ R, dg G (v u) := by
  obtain ⟨c, hc⟩ := center_coord L
  have h := Finset.sum_le_sum (fun u hu => path_root h2 G hfree c u (v u) (hv u hu).1 (hv u hu).2)
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h
  have e1 : ∑ u ∈ R, (Finset.univ.filter (fun t => Dl G u (W u t))).card ≤ (DD G).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_forall_subsingleton (fun a b => b = (a.1, W a.1 a.2)) ?_ ?_
    · rintro ⟨u, t⟩ ht
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ⟨_, by simpa [DD] using ht.2, rfl⟩
    · rintro b hb ⟨u, t⟩ ⟨_, h1⟩ ⟨u', t'⟩ ⟨_, h2⟩
      simp only at h1 h2
      rw [h1] at h2
      have h3 := congrArg Prod.fst h2
      have h4 := congrArg (fun z => z.2.1) h2
      simp only [W] at h3 h4
      subst h3; subst h4; rfl
  have e2 : ∑ u ∈ R, (Finset.univ.filter (fun t => t ≠ c ∧ ∃ y, Dl G (W u t) y)).card
      ≤ (DD G).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_forall_subsingleton (fun a b => b.1 = W a.1 a.2) ?_ ?_
    · rintro ⟨u, t⟩ ht
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨_, _, y, hy⟩ := ht
      exact ⟨(W u t, y), by simpa [DD] using hy, rfl⟩
    · rintro b hb ⟨u, t⟩ ⟨m1, h1⟩ ⟨u', t'⟩ ⟨m2, h2⟩
      have m1 := Finset.mem_sigma.1 m1
      have m2 := Finset.mem_sigma.1 m2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2
      simp only at h1 h2
      rw [h1] at h2
      have h4 : t = t' := congrArg Prod.fst h2
      subst h4
      have h5 : u = u' := by
        by_contra hne
        refine hc u t m1.2.1 (line_unique hne (hR u m1.1) (hR u' m2.1) (A0_W _ _) ?_)
        rw [h2]; exact A0_W _ _
      subst h5; rfl
  linarith

open Classical in
noncomputable def dir {F : Type*} [Field F] (u x : F × F) : Option F :=
  if x.1 = u.1 then none else some ((x.2 - u.2) / (x.1 - u.1))

theorem dir_A0 {F : Type*} [Field F] {u x : F × F} {t : F} (h : dir u x = some t) :
    A0 x (W u t) := by
  unfold dir at h
  split_ifs at h with h1
  have h' : x.1 - u.1 ≠ 0 := sub_ne_zero.2 h1
  have := Option.some.inj h
  rw [div_eq_iff h'] at this
  simp only [A0, W]
  linear_combination this

theorem dir_line {F : Type*} [Field F] {u x x' : F × F} (h : dir u x = dir u x') :
    ∃ M, On M u ∧ On M x ∧ On M x' := by
  rcases hd : dir u x with _ | t
  · have h' := h.symm.trans hd
    refine ⟨.inl u.1, rfl, ?_, ?_⟩
    · unfold dir at hd; split_ifs at hd with h1; exact h1
    · unfold dir at h'; split_ifs at h' with h1; exact h1
  · exact ⟨.inr (W u t), A0_W _ _, dir_A0 hd, dir_A0 (h.symm.trans hd)⟩

open Classical in
theorem dir_prod {F : Type*} [Field F] [Fintype F] (L : F ⊕ (F × F)) (X : Finset (F × F))
    (hX : ∀ x ∈ X, ¬ On L x) {u u' : F × F} (hne : u ≠ u') (hu : On L u) (hu' : On L u') :
    X.card ≤ (X.image (dir u)).card * (X.image (dir u')).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun x => (dir u x, dir u' x)) ?_ ?_
  · intro x hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    exact ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  · intro x hx x' hx' h
    by_contra hxx
    simp only [Prod.mk.injEq] at h
    obtain ⟨M, m1, m2, m3⟩ := dir_line h.1
    obtain ⟨M', m1', m2', m3'⟩ := dir_line h.2
    have e := line_unique hxx m2 m3 m2' m3'
    subst e
    have e' := line_unique hne hu hu' m1 m1'
    subst e'
    exact hX x hx m2

open Classical in
noncomputable def CC {F : Type*} [Field F] [Fintype F] (G : SimpleGraph (F × F))
    (L : F ⊕ (F × F)) (u h : F × F) : Finset F :=
  Finset.univ.filter (fun t => ∃ x, ¬ On L x ∧ A0 x (W u t) ∧ (Dl G u (W u t) ∨ Dl G x (W u t)))

open Classical in
theorem dir_card {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) = 0) (G : SimpleGraph (F × F))
    (hfree : FourCycleFree G) (L : F ⊕ (F × F)) (u h : F × F) (hu : On L u) (huh : G.Adj u h) :
    ((Out G L h).image (dir u)).card ≤ 4 + (CC G L u h).card := by
  have hsub : (Out G L h).image (dir u) ⊆
      ({none, some u.1, some h.1, some 0} : Finset (Option F)) ∪ (CC G L u h).image some := by
    intro d hd
    obtain ⟨x, hx, hxd⟩ := Finset.mem_image.1 hd
    have hx := (Finset.mem_filter.1 hx).2
    rcases d with _ | t
    · simp
    by_contra hcon
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      not_or, not_exists, not_and, Option.some.injEq] at hcon
    obtain ⟨⟨_, a1, a2, a3⟩, b⟩ := hcon
    have hxW := dir_A0 hxd
    have hb : t ∉ CC G L u h := fun hh => b t hh rfl
    simp only [CC, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, not_or] at hb
    have hb := hb x hx.2 hxW
    have hux : u ≠ x := by rintro rfl; exact hx.2 hu
    have hWh : W u t ≠ h := fun e => a2 (congrArg Prod.fst e)
    have hWu : u ≠ W u t := fun e => a1 (congrArg Prod.fst e).symm
    have hWx : x ≠ W u t := by
      intro e
      have hl : A0 x x := by rw [← e] at hxW; exact hxW
      have := loop_zero h2 hl
      apply a3
      rw [← this, e]; rfl
    have g1 : G.Adj u (W u t) := by
      by_contra hh; exact hb.1 ⟨A0_W _ _, hWu, hh⟩
    have g2 : G.Adj x (W u t) := by
      by_contra hh; exact hb.2 ⟨hxW, hWx, hh⟩
    exact noC4 hfree g1 g2.symm hx.1.symm huh.symm hux hWh
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  exact add_le_add Finset.card_le_four Finset.card_image_le

open Classical in
theorem CC_sum {F : Type*} [Field F] [Fintype F] (G : SimpleGraph (F × F))
    (L : F ⊕ (F × F)) (R : Finset (F × F)) (hR : ∀ u ∈ R, On L u)
    (v : F × F → F × F) : ∑ u ∈ R, (CC G L u (v u)).card ≤ (DD G).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_forall_subsingleton (fun a b => b.2 = W a.1 a.2) ?_ ?_
  · rintro ⟨u, t⟩ ht
    simp only [CC, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨_, x, _, _, hy | hy⟩ := ht
    · exact ⟨(u, W u t), by simpa [DD] using hy, rfl⟩
    · exact ⟨(x, W u t), by simpa [DD] using hy, rfl⟩
  · rintro b hb ⟨u, t⟩ ⟨m1, h1⟩ ⟨u', t'⟩ ⟨m2, h2⟩
    have m1 := Finset.mem_sigma.1 m1
    have m2 := Finset.mem_sigma.1 m2
    simp only [CC, Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2
    simp only at h1 h2
    rw [h1] at h2
    have h4 : t = t' := congrArg Prod.fst h2
    subst h4
    have h5 : u = u' := by
      by_contra hne
      obtain ⟨m, x, hx, hxW, _⟩ := m1
      have : L = .inr (W u t) := by
        refine line_unique hne (hR u m) (hR u' m2.1) (A0_W _ _) ?_
        rw [h2]; exact A0_W _ _
      rw [this] at hx
      exact hx hxW
    subst h5; rfl

open Classical in
theorem secCount {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) = 0) (G : SimpleGraph (F × F))
    (hfree : FourCycleFree G) (L : F ⊕ (F × F)) (R : Finset (F × F)) (hR : ∀ u ∈ R, On L u)
    (v : F × F → F × F) (hv : ∀ u ∈ R, G.Adj u (v u)) (r : ℝ) (hr : 32 ≤ r)
    (hz : ∀ u ∈ R, r ^ 2 ≤ 4 * ((Out G L (v u)).card : ℝ)) :
    ((R.card : ℝ) - (R.image v).card) * (r / 2 - 4) ≤ (DD G).card := by
  set B := R.filter (fun u => (((Out G L (v u)).image (dir u)).card : ℝ) < r / 2) with hB
  have hBc : B.card ≤ (R.image v).card := by
    refine Finset.card_le_card_of_injOn v ?_ ?_
    · intro u hu
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.1 hu).1)
    · intro u hu u' hu' e
      by_contra hne
      obtain ⟨m, l⟩ := Finset.mem_filter.1 hu
      obtain ⟨m', l'⟩ := Finset.mem_filter.1 hu'
      have hp := dir_prod L (Out G L (v u)) (fun x hx => (Finset.mem_filter.1 hx).2.2) hne
        (hR u m) (hR u' m')
      rw [← e] at l'
      have hp' : ((Out G L (v u)).card : ℝ) ≤ (((Out G L (v u)).image (dir u)).card : ℝ) *
        (((Out G L (v u)).image (dir u')).card : ℝ) := by exact_mod_cast hp
      have := hz u m
      have h3 := mul_lt_mul'' l l' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith
  have hsum : ((R \ B).card : ℝ) * (r / 2 - 4) ≤ ∑ u ∈ R \ B, ((CC G L u (v u)).card : ℝ) := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ ?_
    intro u hu
    obtain ⟨m, hn⟩ := Finset.mem_sdiff.1 hu
    have h1 : r / 2 ≤ (((Out G L (v u)).image (dir u)).card : ℝ) := by
      by_contra hh
      exact hn (Finset.mem_filter.2 ⟨m, not_le.1 hh⟩)
    have h3 : (((Out G L (v u)).image (dir u)).card : ℝ) ≤ 4 + ((CC G L u (v u)).card : ℝ) := by
      exact_mod_cast dir_card h2 G hfree L u (v u) (hR u m) (hv u m)
    linarith
  have hs2 : ∑ u ∈ R \ B, ((CC G L u (v u)).card : ℝ) ≤ (DD G).card := by
    exact_mod_cast CC_sum G L (R \ B) (fun u hu => hR u (Finset.mem_sdiff.1 hu).1) v
  have hc : (R.card : ℝ) ≤ (R \ B).card + B.card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : B ⊆ R)
    exact_mod_cast this.ge
  have hBc' : (B.card : ℝ) ≤ (R.image v).card := by exact_mod_cast hBc
  refine le_trans ?_ (hsum.trans hs2)
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

open Classical in
theorem heavyCount {F : Type*} [Field F] [Fintype F] (G : SimpleGraph (F × F))
    (H : Finset (F × F)) : ∑ h ∈ H, dg G h ≤ (DD G).card := by
  unfold dg
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun a => (a.2, a.1)) ?_ ?_
  · rintro ⟨u, t⟩ ht
    have ht := (Finset.mem_sigma.1 (Finset.mem_coe.1 ht)).2
    simpa [DD] using ht
  · rintro ⟨u, t⟩ _ ⟨u', t'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

open Classical in
noncomputable def El {F : Type*} [Field F] [Fintype F] (G : SimpleGraph (F × F))
    (L : F ⊕ (F × F)) : Finset (F × F) :=
  Finset.univ.filter (fun u => On L u ∧ ∃ v, G.Adj u v ∧ ¬ A0 u v)

open Classical in
theorem hub {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) = 0) (G : SimpleGraph (F × F))
    (hfree : FourCycleFree G) (L : F ⊕ (F × F)) (r : ℝ) (hr : 32 ≤ r)
    (hq : (Fintype.card F : ℝ) = r ^ 2) (hd : ((DD G).card : ℝ) ≤ r ^ 3 / 50)
    (hL : Fintype.card F ≤ 2 * (El G L).card) :
    ∃ u h, On L u ∧ G.Adj u h ∧ ¬ A0 u h ∧ 4 * (Out G L h).card < Fintype.card F := by
  by_contra hcon
  push Not at hcon
  have hex : ∀ u, ∃ v, u ∈ El G L → G.Adj u v ∧ ¬ A0 u v := by
    intro u
    by_cases hu : u ∈ El G L
    · obtain ⟨v, hv⟩ := (Finset.mem_filter.1 hu).2.2
      exact ⟨v, fun _ => hv⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose v hv using hex
  have hOn : ∀ u ∈ El G L, On L u := fun u hu => (Finset.mem_filter.1 hu).2.1
  set R1 := (El G L).filter (fun u => 2 * dg G (v u) ≤ Fintype.card F) with hR1
  set R2 := (El G L).filter (fun u => ¬ 2 * dg G (v u) ≤ Fintype.card F) with hR2
  have hsplit : R1.card + R2.card = (El G L).card :=
    Finset.card_filter_add_card_filter_not _
  have p1 := pathCount h2 G hfree L R1 (fun u hu => hOn u (Finset.mem_filter.1 hu).1) v
    (fun u hu => hv u (Finset.mem_filter.1 hu).1)
  have p2 : 2 * ∑ u ∈ R1, dg G (v u) ≤ R1.card * Fintype.card F := by
    rw [Finset.mul_sum, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun u hu => (Finset.mem_filter.1 hu).2)
  have p3 : (R2.image v).card * Fintype.card F ≤ 2 * (DD G).card := by
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (heavyCount G (R2.image v)))
    rw [Finset.mul_sum, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ ?_
    intro h hh
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hh
    exact (not_le.1 (Finset.mem_filter.1 hu).2).le
  have p4 := secCount h2 G hfree L R2 (fun u hu => hOn u (Finset.mem_filter.1 hu).1) v
    (fun u hu => (hv u (Finset.mem_filter.1 hu).1).1) r hr (by
      intro u hu
      have hu := (Finset.mem_filter.1 hu).1
      have := hcon u (v u) (hOn u hu) (hv u hu).1 (hv u hu).2
      rw [← hq]
      exact_mod_cast this)
  have q1 : (R1.card : ℝ) * r ^ 2 ≤ 5 * R1.card + 2 * (DD G).card +
      ((∑ u ∈ R1, dg G (v u) : ℕ) : ℝ) := by rw [← hq]; exact_mod_cast p1
  have q2 : 2 * ((∑ u ∈ R1, dg G (v u) : ℕ) : ℝ) ≤ R1.card * r ^ 2 := by
    rw [← hq]; exact_mod_cast p2
  have q3 : ((R2.image v).card : ℝ) * r ^ 2 ≤ 2 * (DD G).card := by rw [← hq]; exact_mod_cast p3
  have q4 : r ^ 2 ≤ 2 * ((R1.card : ℝ) + R2.card) := by
    rw [← hq]; exact_mod_cast hsplit ▸ hL
  generalize ((∑ u ∈ R1, dg G (v u) : ℕ) : ℝ) = s at *
  generalize ((DD G).card : ℝ) = d at *
  generalize ((R2.image v).card : ℝ) = m at *
  generalize (R1.card : ℝ) = a at *
  generalize (R2.card : ℝ) = b at *
  have hr2 : 0 < r ^ 2 := by positivity
  have hm : m ≤ r / 25 := by
    by_contra hh
    have := mul_lt_mul_of_pos_right (not_le.1 hh) hr2
    nlinarith
  have ha : a ≤ r / 10 := by
    by_contra hh
    have h5 : 0 < r ^ 2 / 2 - 5 := by nlinarith
    have := mul_lt_mul_of_pos_right (not_le.1 hh) h5
    nlinarith [mul_pos (by linarith : (0:ℝ) < r) hr2]
  have hbm : r ^ 2 / 4 ≤ b - m := by nlinarith
  have h38 : 3 * r / 8 ≤ r / 2 - 4 := by linarith
  have := mul_le_mul hbm h38 (by positivity) (by nlinarith)
  nlinarith [mul_pos (by linarith : (0:ℝ) < r) hr2]

open Classical in
theorem line_card {F : Type*} [Field F] [Fintype F] (w : F × F) :
    (Finset.univ.filter (fun p => A0 w p)).card = Fintype.card F := by
  rw [← Finset.card_univ]
  symm
  refine Finset.card_bij (fun t _ => W w t) ?_ ?_ ?_
  · intro t _; simpa using A0_W w t
  · intro t _ t' _ h; exact congrArg Prod.fst h
  · intro p hp
    exact ⟨p.1, Finset.mem_univ _, (eq_W (by simpa using hp)).symm⟩

open Classical in
theorem gains {F : Type*} [Field F] [Fintype F] (G : SimpleGraph (F × F))
    (hreg : ∀ x, (Finset.univ.filter (fun y => G.Adj x y)).card = Fintype.card F)
    {p h : F × F} (h1 : A0 p h) (h2 : ¬ G.Adj p h) : ∃ v, G.Adj p v ∧ ¬ A0 p v := by
  by_contra hcon
  push Not at hcon
  have : (Finset.univ.filter (fun y => G.Adj p y)) ⊂ (Finset.univ.filter (fun y => A0 p y)) := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
      exact hcon y hy
    · intro e
      have : h ∈ (Finset.univ.filter (fun y => A0 p y)) := by simpa using h1
      rw [← e] at this
      exact h2 (by simpa using this)
  have := Finset.card_lt_card this
  rw [hreg, line_card] at this
  exact lt_irrefl _ this

open Classical in
theorem inter_card {F : Type*} [Field F] [Fintype F] {L M : F ⊕ (F × F)} (h : L ≠ M) :
    (Finset.univ.filter (fun p => On L p ∧ On M p)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_contra hne
  exact h (line_unique hne ha.1 hb.1 ha.2 hb.2)

open Classical in
theorem hub_eligible {F : Type*} [Field F] [Fintype F] (hq : 1024 ≤ Fintype.card F)
    (G : SimpleGraph (F × F))
    (hreg : ∀ x, (Finset.univ.filter (fun y => G.Adj x y)).card = Fintype.card F)
    (L : F ⊕ (F × F)) (u h : F × F) (hu : On L u) (hn : ¬ A0 u h)
    (hz : 4 * (Out G L h).card < Fintype.card F) :
    Fintype.card F ≤ 2 * (El G (.inr h)).card := by
  have hne : L ≠ .inr h := by rintro rfl; exact hn hu
  have hi := inter_card hne
  have hsub : (Finset.univ.filter (fun p => A0 h p)) ⊆ El G (.inr h) ∪ (Out G L h ∪
      (Finset.univ.filter (fun p => On L p ∧ On (.inr h) p))) := by
    intro p hp
    have hp : A0 h p := by simpa using hp
    by_cases g : G.Adj h p
    · by_cases o : On L p
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        simpa using ⟨o, (A0_symm hp : On (.inr h) p)⟩
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        simpa [Out] using ⟨g, o⟩
    · refine Finset.mem_union_left _ ?_
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, A0_symm hp,
        gains G hreg (A0_symm hp) (fun g' => g g'.symm)⟩
  have h1 := Finset.card_le_card hsub
  rw [line_card] at h1
  have h3 := Finset.card_union_le (El G (.inr h)) (Out G L h ∪
      (Finset.univ.filter (fun p => On L p ∧ On (.inr h) p)))
  have h4 := Finset.card_union_le (Out G L h)
      (Finset.univ.filter (fun p => On L p ∧ On (.inr h) p))
  omega

open Classical in
theorem hub_inj {F : Type*} [Field F] [Fintype F] (hq : 1024 ≤ Fintype.card F)
    (G : SimpleGraph (F × F))
    (hreg : ∀ x, (Finset.univ.filter (fun y => G.Adj x y)).card = Fintype.card F)
    (L M : F ⊕ (F × F)) (h : F × F)
    (hz : 4 * (Out G L h).card < Fintype.card F) (hz' : 4 * (Out G M h).card < Fintype.card F) :
    L = M := by
  by_contra hne
  have hi := inter_card hne
  have hsub : (Finset.univ.filter (fun p => G.Adj h p)) ⊆ Out G L h ∪ (Out G M h ∪
      (Finset.univ.filter (fun p => On L p ∧ On M p))) := by
    intro p hp
    simp only [Out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at *
    tauto
  have h1 := Finset.card_le_card hsub
  rw [hreg] at h1
  have h3 := Finset.card_union_le (Out G L h) (Out G M h ∪
      (Finset.univ.filter (fun p => On L p ∧ On M p)))
  have h4 := Finset.card_union_le (Out G M h)
      (Finset.univ.filter (fun p => On L p ∧ On M p))
  omega

open Classical in
theorem L0_eligible {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) = 0)
    (G : SimpleGraph (F × F))
    (hreg : ∀ x, (Finset.univ.filter (fun y => G.Adj x y)).card = Fintype.card F) :
    Fintype.card F ≤ 2 * (El G (.inl 0)).card := by
  have : Fintype.card F ≤ (El G (.inl 0)).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun b => ((0 : F), b)) ?_ ?_
    · intro b _
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ?_⟩)
      refine gains G hreg (h := (0, b)) ?_ (G.loopless.irrefl _)
      simp only [A0]
      linear_combination b * h2
    · intro b _ b' _ h
      exact congrArg Prod.snd h
  omega

open Classical in
theorem DD_card {F : Type*} [Field F] [Fintype F] (G : SimpleGraph (F × F)) :
    (DD G).card = 2 * Set.ncard ((polarity F).edgeSet \ G.edgeSet) := by
  have key : Set.ncard (polarity F \ G).edgeSet = (polarity F \ G).edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  have hs := SimpleGraph.sum_degrees_eq_twice_card_edges (polarity F \ G)
  suffices key2 : (DD G).card = ∑ v, (polarity F \ G).degree v by
    rw [← SimpleGraph.edgeSet_sdiff, key, key2, hs]
    congr!
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun a _ => ⟨a.1, a.2⟩) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    have h : Dl G x y := by simpa [DD] using h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
      SimpleGraph.sdiff_adj]
    exact ⟨⟨h.2.1, h.1⟩, h.2.2⟩
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
      SimpleGraph.sdiff_adj] at h
    refine ⟨(x, y), ?_, rfl⟩
    have : Dl G x y := ⟨h.1.2, h.1.1, h.2⟩
    simpa [DD] using this

end Prove2MeErdos85AffinePolarityBarrier.Proof_affine_deletion_barrier

open Prove2MeErdos85AffinePolarityBarrier.Proof_affine_deletion_barrier

theorem Prove2MeErdos85AffinePolarityBarrier.affine_deletion_barrier {F : Type*} [Field F] [Fintype F] (k : ℕ) (hF : Fintype.card F=2^k)
    (hq : 1024 ≤ Fintype.card F) (G : SimpleGraph (F × F))
    (hreg : ∀ x, Set.ncard (G.neighborSet x)=Fintype.card F) (hfree : FourCycleFree G) :
    (Fintype.card F : ℝ)^((3 : ℝ)/2)/100 <
      (Set.ncard ((polarity F).edgeSet \ G.edgeSet) : ℝ) := by
  classical
  by_contra hcon
  have hcon := not_lt.1 hcon
  have h2 : (2 : F) = 0 := by
    have h : ((Fintype.card F : ℕ) : F) = 0 := Nat.cast_card_eq_zero F
    rw [hF] at h
    push_cast at h
    exact (pow_eq_zero_iff (n := k) (by rintro rfl; simp at h)).1 h
  have hreg' : ∀ x, (Finset.univ.filter (fun y => G.Adj x y)).card = Fintype.card F := by
    intro x
    rw [← hreg x, ← Set.ncard_coe_finset]
    congr 1
    ext y; simp
  have hq0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  obtain ⟨r, hrdef⟩ : ∃ r, r = Real.sqrt (Fintype.card F) := ⟨_, rfl⟩
  have hr2 : (Fintype.card F : ℝ) = r ^ 2 := by rw [hrdef, Real.sq_sqrt hq0]
  have hr0 : 0 ≤ r := by rw [hrdef]; exact Real.sqrt_nonneg _
  have hr : 32 ≤ r := by
    rw [hrdef]
    apply Real.le_sqrt_of_sq_le
    have : (1024 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
    linarith
  have hpow : (Fintype.card F : ℝ)^((3 : ℝ)/2) = r ^ 3 := by
    rw [hr2, ← Real.rpow_natCast, ← Real.rpow_mul hr0, ← Real.rpow_natCast]
    norm_num
  have hd : ((DD G).card : ℝ) ≤ r ^ 3 / 50 := by
    rw [DD_card]
    rw [hpow] at hcon
    push_cast
    linarith
  have hh := fun L => hub h2 G hfree L r hr hr2 hd
  let E : Finset (F ⊕ (F × F)) := Finset.univ.filter (fun L => Fintype.card F ≤ 2 * (El G L).card)
  have hex : ∀ L, ∃ h, L ∈ E → (4 * (Out G L h).card < Fintype.card F ∧
      Fintype.card F ≤ 2 * (El G (.inr h)).card) := by
    intro L
    by_cases hL : L ∈ E
    · obtain ⟨u, h, a, b, c, d⟩ := hh L (Finset.mem_filter.1 hL).2
      exact ⟨h, fun _ => ⟨d, hub_eligible hq G hreg' L u h a c d⟩⟩
    · exact ⟨0, fun h => absurd h hL⟩
  choose f hf using hex
  have h0 : (.inl 0 : F ⊕ (F × F)) ∈ E :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, L0_eligible h2 G hreg'⟩
  have hc : E.card ≤ (E.erase (.inl 0)).card := by
    refine Finset.card_le_card_of_injOn (fun L => .inr (f L)) ?_ ?_
    · intro L hL
      refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨by simp, ?_⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hf L hL).2⟩
    · intro L hL M hM e
      have e : f L = f M := Sum.inr.inj e
      have := (hf M hM).1
      rw [← e] at this
      exact hub_inj hq G hreg' L M (f L) (hf L hL).1 this
  exact absurd hc (not_le.2 (Finset.card_erase_lt_of_mem h0))
