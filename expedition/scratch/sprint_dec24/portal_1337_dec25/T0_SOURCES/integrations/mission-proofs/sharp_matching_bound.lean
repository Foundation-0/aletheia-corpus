-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeBraunBrueggeMatching.Proof_sharp_matching_bound.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeBraunBrueggeMatching

open Prove2MeBraunBrueggeMatching

open scoped BigOperators

namespace Prove2MeBraunBrueggeMatching.Proof_sharp_matching_bound

def Feas {V : Type*} (G : SimpleGraph V) (f : V → ℤ) : Prop := ∀ u v, G.Adj u v → f u - f v ≤ 1

def Tg {V : Type*} (G : SimpleGraph V) (f : V → ℤ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (f u - f v = 1 ∨ f v - f u = 1)
  symm := ⟨fun u v h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

def IsV {V : Type*} (G : SimpleGraph V) (f : V → ℤ) : Prop := Feas G f ∧ (Tg G f).Connected

def Exn {V : Type*} (G : SimpleGraph V) (f g : V → ℤ) : Prop :=
  ∀ u v, G.Adj u v → f u - f v = 1 → g u - g v = 1

theorem Exn.trans' {V : Type*} {G : SimpleGraph V} {f g h : V → ℤ} (a : Exn G f g) (b : Exn G g h) :
    Exn G f h := fun u v e t => b u v e (a u v e t)

open Classical in
noncomputable def sh {V : Type*} (f : V → ℤ) (C : Set V) (s : ℤ) : V → ℤ :=
  fun v => f v + if v ∈ C then s else 0

theorem shift_lem {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {f : V → ℤ}
    (hf : Feas G f) (hn : ¬ (Tg G f).Connected) :
    ∃ C : Set V, ∃ p q, G.Adj p q ∧ p ∈ C ∧ q ∉ C ∧ f p = f q ∧
      ∀ s : ℤ, (s = 1 ∨ s = -1) → Feas G (sh f C s) ∧ Exn G f (sh f C s) := by
  classical
  have hne := hG.nonempty
  have : ∃ x y, ¬ (Tg G f).Reachable x y := by
    by_contra h
    push Not at h
    exact hn ⟨h⟩
  obtain ⟨x, y, hxy⟩ := this
  let C : Set V := {z | (Tg G f).Reachable x z}
  have key : ∀ u v, G.Adj u v → u ∈ C → v ∉ C → f u = f v := by
    intro u v e hu hv
    have h1 := hf u v e
    have h2 := hf v u e.symm
    by_contra hne
    apply hv
    have : (Tg G f).Adj u v := ⟨e, by omega⟩
    exact SimpleGraph.Reachable.trans hu this.reachable
  obtain ⟨w⟩ := hG.preconnected x y
  obtain ⟨d, _, hd1, hd2⟩ := w.exists_boundary_dart C (SimpleGraph.Reachable.refl x) hxy
  refine ⟨C, d.fst, d.snd, d.adj, hd1, hd2, key _ _ d.adj hd1 hd2, ?_⟩
  intro s hs
  constructor
  · intro u v e
    have h1 := hf u v e
    have h2 := key u v e
    have h3 := key v u e.symm
    unfold sh
    by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;> simp only [hu, hv, if_true, if_false]
    · omega
    · have := h2 hu hv
      omega
    · have := h3 hv hu
      omega
    · omega
  · intro u v e t
    have h2 := key u v e
    have h3 := key v u e.symm
    unfold sh
    by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;> simp only [hu, hv, if_true, if_false]
    · omega
    · have := h2 hu hv
      omega
    · have := h3 hv hu
      omega
    · omega

theorem ext_vertex {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (a b : V) :
    ∀ (k : ℕ) (f : V → ℤ), Feas G f → Set.ncard {p : V × V | G.Adj p.1 p.2 ∧ f p.1 = f p.2} ≤ k →
      ∃ g, IsV G g ∧ Exn G f g ∧ f a - f b ≤ g a - g b := by
  classical
  intro k
  induction k with
  | zero =>
    intro f hf hk
    by_cases hc : (Tg G f).Connected
    · exact ⟨f, ⟨hf, hc⟩, fun _ _ _ h => h, le_rfl⟩
    · obtain ⟨C, p, q, e, _, _, hpq, _⟩ := shift_lem hG hf hc
      have h0 := (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 hk)
      have : (p, q) ∈ {p : V × V | G.Adj p.1 p.2 ∧ f p.1 = f p.2} := ⟨e, hpq⟩
      rw [h0] at this
      exact this.elim
  | succ k ih =>
    intro f hf hk
    by_cases hc : (Tg G f).Connected
    · exact ⟨f, ⟨hf, hc⟩, fun _ _ _ h => h, le_rfl⟩
    · obtain ⟨C, p, q, e, hp, hq, hpq, H⟩ := shift_lem hG hf hc
      have : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ f a - f b ≤ sh f C s a - sh f C s b := by
        by_cases ha : a ∈ C
        · refine ⟨1, Or.inl rfl, ?_⟩
          unfold sh
          simp only [ha, if_true]
          split_ifs <;> omega
        · refine ⟨-1, Or.inr rfl, ?_⟩
          unfold sh
          simp only [ha, if_false]
          split_ifs <;> omega
      obtain ⟨s, hs, hab⟩ := this
      obtain ⟨h1, h2⟩ := H s hs
      have hlt : Set.ncard {p : V × V | G.Adj p.1 p.2 ∧ sh f C s p.1 = sh f C s p.2} <
          Set.ncard {p : V × V | G.Adj p.1 p.2 ∧ f p.1 = f p.2} := by
        apply Set.ncard_lt_ncard _ (Set.toFinite _)
        refine ⟨?_, ?_⟩
        · rintro ⟨u, v⟩ ⟨huv, h3⟩
          refine ⟨huv, ?_⟩
          simp only at huv h3 ⊢
          have a1 := hf u v huv
          have a2 := hf v u huv.symm
          have a3 := h2 u v huv
          have a4 := h2 v u huv.symm
          by_contra hne
          rcases (by omega : f u - f v = 1 ∨ f v - f u = 1) with h | h
          · have := a3 h; omega
          · have := a4 h; omega
        · intro hsub
          have := (hsub (show (p, q) ∈ _ from ⟨e, hpq⟩)).2
          simp only [sh, hp, hq, if_true, if_false, hpq] at this
          omega
      obtain ⟨g, g1, g2, g3⟩ := ih _ h1 (by omega)
      exact ⟨g, g1, h2.trans' g2, by omega⟩

theorem ext1 {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (a b : V) {f : V → ℤ}
    (hf : Feas G f) : ∃ g, IsV G g ∧ Exn G f g ∧ f a - f b ≤ g a - g b :=
  ext_vertex hG a b _ f hf le_rfl

theorem ext2 {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) {f : V → ℤ}
    (hf : Feas G f) (hn : ¬ IsV G f) : ∃ g g' p q, IsV G g ∧ IsV G g' ∧ Exn G f g ∧ Exn G f g' ∧
      g p - g q = 1 ∧ g' p - g' q = -1 := by
  obtain ⟨C, p, q, e, hp, hq, hpq, H⟩ := shift_lem hG hf (fun h => hn ⟨hf, h⟩)
  obtain ⟨h1, h2⟩ := H 1 (Or.inl rfl)
  obtain ⟨h3, h4⟩ := H (-1) (Or.inr rfl)
  obtain ⟨g, g1, g2, _⟩ := ext1 hG p p h1
  obtain ⟨g', g1', g2', _⟩ := ext1 hG p p h3
  refine ⟨g, g', p, q, g1, g1', h2.trans' g2, h4.trans' g2', ?_, ?_⟩
  · apply g2 p q e
    simp only [sh, hp, hq, if_true, if_false, hpq]; omega
  · have := g2' q p e.symm (by simp only [sh, hp, hq, if_true, if_false, hpq]; omega)
    omega

/-- functions agreeing along tight edges differ by a constant -/
theorem const_of_tight {V : Type*} {G : SimpleGraph V} {f : V → ℤ} (hf : (Tg G f).Connected)
    {α : Type*} (φ : V → α) (h : ∀ u v, G.Adj u v → f u - f v = 1 → φ u = φ v) (x y : V) : φ x = φ y := by
  obtain ⟨w⟩ := hf.preconnected x y
  induction w with
  | nil => rfl
  | cons e _ ih =>
    rw [← ih]
    rcases e.2 with t | t
    · exact h _ _ e.1 t
    · exact (h _ _ e.1.symm t).symm

theorem sum_lin {V : Type*} [Fintype V] (c : V → ℝ) (x y : V → ℝ) (a b : ℝ) :
    ∑ v, c v * (a • x + b • y) v = a * ∑ v, c v * x v + b * ∑ v, c v * y v := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem ev_sum {V : Type*} [Fintype V] (c : V → ℝ) (u v : V) :
    ∑ w, c w * edgeVector u v w = c u - c v := by
  classical
  unfold edgeVector
  simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]

theorem ev_mem {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    edgeVector u v ∈ polytope G := subset_convexHull ℝ _ ⟨u, v, h, rfl⟩

theorem poly_le {V : Type*} [Fintype V] {G : SimpleGraph V} (c : V → ℝ) (M : ℝ)
    (h : ∀ u v, G.Adj u v → c u - c v ≤ M) {x : V → ℝ} (hx : x ∈ polytope G) :
    ∑ v, c v * x v ≤ M := by
  have : polytope G ⊆ {x | ∑ v, c v * x v ≤ M} := by
    apply convexHull_min
    · rintro _ ⟨u, v, e, rfl⟩
      simp only [Set.mem_setOf_eq, ev_sum]
      exact h u v e
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq] at *
      rw [sum_lin]
      have h1 := mul_le_mul_of_nonneg_left hx ha
      have h2 := mul_le_mul_of_nonneg_left hy hb
      have h3 : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
      linarith
  exact this hx

theorem poly_imp {V : Type*} [Fintype V] {G : SimpleGraph V} (c d : V → ℝ)
    (hc : ∀ u v, G.Adj u v → c u - c v ≤ 1)
    (h : ∀ u v, G.Adj u v → c u - c v = 1 → d u - d v = 1) {x : V → ℝ} (hx : x ∈ polytope G)
    (h1 : ∑ v, c v * x v = 1) : ∑ v, d v * x v = 1 := by
  have : polytope G ⊆ {x | ∑ v, c v * x v ≤ 1 ∧ (∑ v, c v * x v = 1 → ∑ v, d v * x v = 1)} := by
    apply convexHull_min
    · rintro _ ⟨u, v, e, rfl⟩
      simp only [Set.mem_setOf_eq, ev_sum]
      exact ⟨hc u v e, h u v e⟩
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
      simp only [Set.mem_setOf_eq] at *
      rw [sum_lin, sum_lin]
      have h1 := mul_le_mul_of_nonneg_left hx ha
      have h2 := mul_le_mul_of_nonneg_left hy hb
      refine ⟨by linarith, fun h => ?_⟩
      rcases ha.eq_or_lt with ha | ha
      · subst ha
        have : b = 1 := by linarith
        subst this
        have := hy' (by linarith)
        linarith
      rcases hb.eq_or_lt with hb | hb
      · subst hb
        have : a = 1 := by linarith
        subst this
        have := hx' (by linarith)
        linarith
      have e1 : a * ∑ v, c v * x v = a * 1 := by linarith
      have e2 : b * ∑ v, c v * y v = b * 1 := by linarith
      rw [hx' (mul_left_cancel₀ ha.ne' e1), hy' (mul_left_cancel₀ hb.ne' e2)]
      linarith
  exact (this hx).2 h1

theorem poly_zero {V : Type*} [Fintype V] {G : SimpleGraph V} {x : V → ℝ} (hx : x ∈ polytope G) :
    ∑ v, x v = 0 := by
  have h1 := poly_le (fun _ => 1) 0 (by simp) hx
  have h2 := poly_le (fun _ => -1) 0 (by simp) hx
  simp at h1 h2
  linarith

noncomputable def Fc {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℤ) : Set (V → ℝ) :=
  {x | x ∈ polytope G ∧ ∑ v, (f v : ℝ) * x v = 1}

theorem feasR {V : Type*} {G : SimpleGraph V} {f : V → ℤ} (h : Feas G f) :
    ∀ u v, G.Adj u v → (f u : ℝ) - f v ≤ 1 := fun u v e => by exact_mod_cast h u v e

theorem lin_repr {V : Type*} [Fintype V] (l : StrongDual ℝ (V → ℝ)) :
    ∃ c : V → ℝ, ∀ x, l x = ∑ v, c v * x v := by
  classical
  refine ⟨fun v => l (fun j => if v = j then 1 else 0), fun x => ?_⟩
  have := LinearMap.pi_apply_eq_sum_univ l.toLinearMap x
  simp only [smul_eq_mul] at this
  refine Eq.trans this ?_
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_comm]
  rfl

theorem exists_tight {V : Type*} [Nontrivial V] {G : SimpleGraph V} {f : V → ℤ} (hf : IsV G f) :
    ∃ u v, G.Adj u v ∧ f u - f v = 1 := by
  by_contra h
  push Not at h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  exact hxy (const_of_tight hf.2 id (fun u v e t => (h u v e t).elim) x y)

theorem Fc_exposed {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} {f : V → ℤ} (hf : IsV G f) :
    IsExposed ℝ (polytope G) (Fc G f) := by
  intro _
  obtain ⟨u, v, e, t⟩ := exists_tight hf
  let l : StrongDual ℝ (V → ℝ) := ∑ v, (f v : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v
  have hl : ∀ x, l x = ∑ v, (f v : ℝ) * x v := by
    intro x
    simp [l, ContinuousLinearMap.sum_apply]
  refine ⟨l, ?_⟩
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => ?_⟩
    rw [hl, hl, h2]
    exact poly_le _ 1 (feasR hf.1) hy
  · rintro ⟨h1, h2⟩
    refine ⟨h1, le_antisymm (poly_le _ 1 (feasR hf.1) h1) ?_⟩
    have := h2 _ (ev_mem e)
    rw [hl, hl, ev_sum] at this
    have t' : (f u : ℝ) - f v = 1 := by exact_mod_cast t
    linarith

theorem Fc_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {f : V → ℤ} {u v : V} (e : G.Adj u v) :
    edgeVector u v ∈ Fc G f ↔ f u - f v = 1 := by
  unfold Fc
  simp only [Set.mem_setOf_eq, ev_sum, ev_mem e, true_and]
  exact_mod_cast Iff.rfl

theorem Fc_ne {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} {f : V → ℤ} (hf : IsV G f) :
    Fc G f ≠ polytope G := by
  obtain ⟨u, v, e, t⟩ := exists_tight hf
  intro h
  have := ev_mem e.symm
  rw [← h, Fc_mem e.symm] at this
  omega

theorem Fc_facet {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} {f : V → ℤ} (hf : IsV G f) :
    IsFacet G (Fc G f) := by
  obtain ⟨u, v, e, t⟩ := exists_tight hf
  have hm := (Fc_mem (f := f) e).2 t
  refine ⟨Fc_exposed hf, ⟨_, hm⟩, Fc_ne hf, ?_⟩
  intro S hS hne hsub
  obtain ⟨l, hl⟩ := hS ⟨_, hsub hm⟩
  obtain ⟨c, hc⟩ := lin_repr l
  have hmax : ∀ p q, G.Adj p q → f p - f q = 1 → ∀ y ∈ polytope G, l y ≤ c p - c q := by
    intro p q e' t'
    have := hsub ((Fc_mem (f := f) e').2 t')
    rw [hl] at this
    have := this.2
    rw [hc (edgeVector p q), ev_sum] at this
    exact this
  have hM : ∀ p q, G.Adj p q → f p - f q = 1 → c p - c q = c u - c v := by
    intro p q e' t'
    have h1 := hmax p q e' t' _ (ev_mem e)
    have h2 := hmax u v e t _ (ev_mem e')
    rw [hc, ev_sum] at h1 h2
    linarith
  set M := c u - c v with hMdef
  have hconst := const_of_tight hf.2 (fun w => c w - M * f w) (by
    intro p q e' t'
    have h1 := hM p q e' t'
    have h2 : (f p : ℝ) - f q = 1 := by exact_mod_cast t'
    have h3 : (f p : ℝ) = f q + 1 := by linarith
    try simp only
    rw [h3]; linarith)
  have hlin : ∀ x ∈ polytope G, l x = M * ∑ w, (f w : ℝ) * x w := by
    intro x hx
    have h0 := poly_zero hx
    rw [hc, Finset.mul_sum]
    have : ∑ w, c w * x w - ∑ w, M * ((f w : ℝ) * x w) = (c u - M * f u) * ∑ w, x w := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w _
      have := hconst w u
      try simp only at this
      rw [← this]; ring
    rw [h0, mul_zero] at this
    linarith
  have hM0 : 0 ≤ M := by
    have h1 := hmax u v e t _ (ev_mem e.symm)
    rw [hc, ev_sum] at h1
    linarith
  have hM1 : M ≠ 0 := by
    intro h0
    apply hne
    rw [hl]
    ext x
    refine ⟨fun h => h.1, fun h => ⟨h, fun y hy => ?_⟩⟩
    rw [hlin x h, hlin y hy, h0]; simp
  have hM2 : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM1)
  apply Set.Subset.antisymm hsub
  intro x hx
  rw [hl] at hx
  refine ⟨hx.1, le_antisymm (poly_le _ 1 (feasR hf.1) hx.1) ?_⟩
  have h1 := hx.2 _ (ev_mem e)
  rw [hlin x hx.1, hc, ev_sum, ← hMdef] at h1
  by_contra h2
  push Not at h2
  nlinarith

theorem facet_surj {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {F : Set (V → ℝ)} (hF : IsFacet G F) (v0 : V) : ∃ f, IsV G f ∧ f v0 = 0 ∧ Fc G f = F := by
  obtain ⟨h1, ⟨x0, hx0⟩, h3, h4⟩ := hF
  obtain ⟨l, hl⟩ := h1 ⟨x0, hx0⟩
  obtain ⟨c, hc⟩ := lin_repr l
  have hx0' := hx0
  rw [hl] at hx0'
  have hM : ∀ u v, G.Adj u v → c u - c v ≤ l x0 := by
    intro u v e
    have := hx0'.2 _ (ev_mem e)
    rwa [hc (edgeVector u v), ev_sum] at this
  obtain ⟨u, v, e⟩ : ∃ u v, G.Adj u v := by
    obtain ⟨v, hv⟩ := hG.preconnected.exists_adj_of_nontrivial v0
    exact ⟨_, _, hv⟩
  have hM0 : 0 ≤ l x0 := by
    have := hM u v e
    have := hM v u e.symm
    linarith
  have hM1 : l x0 ≠ 0 := by
    intro h0
    apply h3
    have hz : ∀ x ∈ polytope G, l x ≤ 0 := by
      intro x hx
      rw [← h0]; exact hx0'.2 x hx
    have hz' : ∀ x ∈ polytope G, 0 ≤ l x := by
      intro x hx
      have := poly_le (fun v => - c v) 0 (by
        intro p q e
        have := hM q p e.symm
        try simp only
        linarith) hx
      rw [hc]
      simp only [neg_mul, Finset.sum_neg_distrib] at this
      linarith
    rw [hl]
    ext x
    refine ⟨fun h => h.1, fun h => ⟨h, fun y hy => (hz y hy).trans (hz' x h)⟩⟩
  have hM2 : 0 < l x0 := lt_of_le_of_ne hM0 (Ne.symm hM1)
  set M := l x0
  have hg : ∀ u v, G.Adj u v → c u / M - c v / M ≤ 1 := by
    intro u v e
    rw [← sub_div, div_le_one hM2]
    exact hM u v e
  have hfl : Feas G (fun v => ⌊c v / M⌋) := by
    intro u v e
    have h := hg u v e
    have h1 := Int.floor_le (c u / M)
    have h2 := Int.lt_floor_add_one (c v / M)
    have : ((⌊c u / M⌋ : ℤ) : ℝ) < ((⌊c v / M⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this
    try simp only
    omega
  obtain ⟨f, f1, f2, _⟩ := ext1 hG v0 v0 hfl
  have f1' : IsV G (fun v => f v - f v0) := by
    refine ⟨fun u v e => by have := f1.1 u v e; (try simp only); omega, ?_⟩
    have : Tg G (fun v => f v - f v0) = Tg G f := by
      ext u v
      simp [Tg]
    rw [this]; exact f1.2
  refine ⟨fun v => f v - f v0, f1', by simp, ?_⟩
  refine (h4 _ (Fc_exposed f1') (Fc_ne f1') ?_).symm
  intro x hx
  have hxM : l x = M := by
    rw [hl] at hx
    exact le_antisymm (hx0'.2 x hx.1) (hx.2 x0 hx0'.1)
  have hxP : x ∈ polytope G := by
    rw [hl] at hx; exact hx.1
  refine ⟨hxP, poly_imp (fun v => c v / M) _ hg ?_ hxP ?_⟩
  · intro p q e t
    have : ⌊c p / M⌋ - ⌊c q / M⌋ = 1 := by
      have : c p / M = c q / M + 1 := by linarith
      rw [this, Int.floor_add_one]; ring
    have := f2 p q e this
    have : (f p : ℝ) - f q = 1 := by exact_mod_cast this
    push_cast
    linarith
  · rw [hc] at hxM
    have : ∑ v, c v / M * x v = (∑ v, c v * x v) / M := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [this, hxM, div_self hM1]

def Vs {V : Type*} (G : SimpleGraph V) (v0 : V) : Set (V → ℤ) := {f | IsV G f ∧ f v0 = 0}

theorem Vs_inj {V : Type*} {G : SimpleGraph V} {v0 : V} {f g : V → ℤ} (hf : f ∈ Vs G v0)
    (hg : g ∈ Vs G v0) (h : ∀ u v, G.Adj u v → f u - f v = 1 → g u - g v = 1) : f = g := by
  funext x
  have := const_of_tight hf.1.2 (fun v => f v - g v) (fun u v e t => by
    have := h u v e t
    (try simp only); omega) x v0
  have h1 := hf.2
  have h2 := hg.2
  try simp only at this
  omega

theorem Vs_finite {V : Type*} [Finite V] {G : SimpleGraph V} {v0 : V} : (Vs G v0).Finite := by
  apply Set.Finite.of_injOn (f := fun f : V → ℤ => {p : V × V | f p.1 - f p.2 = 1}) (t := Set.univ)
    (fun _ _ => Set.mem_univ _) _ Set.finite_univ
  intro f hf g hg h
  apply Vs_inj hf hg
  intro u v _ t
  have : (u, v) ∈ {p : V × V | f p.1 - f p.2 = 1} := t
  try simp only at h
  rw [h] at this
  exact this

theorem facetCount_eq {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (v0 : V) :
    facetCount G = (Vs G v0).ncard := by
  unfold facetCount
  rw [← Nat.card_coe_set_eq]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun f => ⟨Fc G f.1, Fc_facet f.2.1⟩) ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    have h' : Fc G f = Fc G g := congrArg Subtype.val h
    apply Subtype.ext
    apply Vs_inj hf hg
    intro u v e t
    rw [← Fc_mem e, ← h', Fc_mem e]
    exact t
  · rintro ⟨F, hF⟩
    obtain ⟨f, f1, f2, f3⟩ := facet_surj hG hF v0
    exact ⟨⟨f, f1, f2⟩, Subtype.ext f3⟩

structure OM {V ι : Type*} (G : SimpleGraph V) (l h : ι → V) : Prop where
  li : Function.Injective l
  hi : Function.Injective h
  lh : ∀ i j, l i ≠ h j
  adj : ∀ i, G.Adj (l i) (h i)

def NoBig {V : Type*} (G : SimpleGraph V) (ι : Type*) : Prop := ∀ l h : Option ι → V, ¬ OM G l h

def Unc {V ι : Type*} (l h : ι → V) (u : V) : Prop := (∀ i, l i ≠ u) ∧ ∀ i, h i ≠ u

def Aug {V ι : Type*} (G : SimpleGraph V) (l h : ι → V) (v : V) : V → List ι → Prop
  | u, [] => G.Adj u v
  | u, i :: q => G.Adj u (l i) ∧ Aug G l h v (h i) q

theorem Aug_congr {V ι : Type*} {G : SimpleGraph V} {l h h' : ι → V} {v : V} (q : List ι) :
    ∀ u, (∀ i ∈ q, h i = h' i) → Aug G l h v u q → Aug G l h' v u q := by
  induction q with
  | nil => intro u _ H; exact H
  | cons i q ih =>
    intro u hh H
    refine ⟨H.1, ?_⟩
    rw [← hh i (by simp)]
    exact ih _ (fun j hj => hh j (by simp [hj])) H.2

theorem Aug_short {V ι : Type*} {G : SimpleGraph V} {l h : ι → V} {v : V} {i : ι} (q : List ι) :
    ∀ u, i ∈ q → Aug G l h v u q → ∃ q' : List ι, q'.length < q.length ∧ Aug G l h v (h i) q' := by
  induction q with
  | nil => intro u hi; simp at hi
  | cons j q ih =>
    intro u hi H
    by_cases hij : i = j
    · subst hij
      exact ⟨q, by simp, H.2⟩
    · obtain ⟨q', h1, h2⟩ := ih (h j) (by simpa [hij] using hi) H.2
      exact ⟨q', by simp; omega, h2⟩

theorem no_aug {V ι : Type*} {G : SimpleGraph V} (hN : NoBig G ι) : ∀ (n : ℕ) (p : List ι), p.length ≤ n →
    ∀ (l h : ι → V) (u v : V), OM G l h → Unc l h u → Unc l h v → u ≠ v → ¬ Aug G l h v u p := by
  classical
  intro n
  induction n with
  | zero =>
    intro p hp l h u v hO hu hv huv H
    have : p = [] := by simpa using hp
    subst this
    apply hN (fun o => o.elim u l) (fun o => o.elim v h)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (_ | i) (_ | j) hij
      · rfl
      · exact (hu.1 j hij.symm).elim
      · exact (hu.1 i hij).elim
      · exact congrArg some (hO.li hij)
    · rintro (_ | i) (_ | j) hij
      · rfl
      · exact (hv.2 j hij.symm).elim
      · exact (hv.2 i hij).elim
      · exact congrArg some (hO.hi hij)
    · rintro (_ | i) (_ | j) hij
      · exact huv hij
      · exact hu.2 j hij.symm
      · exact hv.1 i hij
      · exact hO.lh _ _ hij
    · rintro (_ | i)
      · exact H
      · exact hO.adj i
  | succ n ih =>
    intro p hp l h u v hO hu hv huv H
    cases p with
    | nil => exact ih [] (by simp) l h u v hO hu hv huv H
    | cons i q =>
      simp only [List.length_cons] at hp
      by_cases hi : i ∈ q
      · obtain ⟨q', h1, h2⟩ := Aug_short q _ hi H.2
        exact ih (i :: q') (by simp only [List.length_cons]; omega) l h u v hO hu hv huv ⟨H.1, h2⟩
      · refine ih q (by omega) l (Function.update h i u) (h i) v ?_ ?_ ?_ (hv.2 i) ?_
        · refine ⟨hO.li, ?_, ?_, ?_⟩
          · intro a b hab
            by_cases ha : a = i <;> by_cases hb : b = i
            · rw [ha, hb]
            · subst ha
              rw [Function.update_self, Function.update_of_ne hb] at hab
              exact (hu.2 b hab.symm).elim
            · subst hb
              rw [Function.update_self, Function.update_of_ne ha] at hab
              exact (hu.2 a hab).elim
            · rw [Function.update_of_ne hb, Function.update_of_ne ha] at hab
              exact hO.hi hab
          · intro a b
            by_cases hb : b = i
            · subst hb; rw [Function.update_self]; exact hu.1 a
            · rw [Function.update_of_ne hb]; exact hO.lh a b
          · intro b
            by_cases hb : b = i
            · subst hb; rw [Function.update_self]; exact H.1.symm
            · rw [Function.update_of_ne hb]; exact hO.adj b
        · refine ⟨fun j => hO.lh j i, fun b => ?_⟩
          by_cases hb : b = i
          · subst hb; rw [Function.update_self]; exact (hu.2 b).symm
          · rw [Function.update_of_ne hb]; exact fun e => hb (hO.hi e)
        · refine ⟨hv.1, fun b => ?_⟩
          by_cases hb : b = i
          · subst hb; rw [Function.update_self]; exact huv
          · rw [Function.update_of_ne hb]; exact hv.2 b
        · apply Aug_congr q _ _ H.2
          intro j hj
          rw [Function.update_of_ne]
          rintro rfl
          exact hi hj

def Dg {V ι : Type*} (G : SimpleGraph V) (l h : ι → V) (i j : ι) : Prop := G.Adj (h i) (l j)

theorem no_path {V ι : Type*} {G : SimpleGraph V} (hN : NoBig G ι) {l h : ι → V} (hO : OM G l h) {u v : V}
    (hu : Unc l h u) (hv : Unc l h v) (huv : u ≠ v) {i j : ι} (h1 : G.Adj u (l i))
    (h2 : Relation.ReflTransGen (Dg G l h) i j) (h3 : G.Adj v (h j)) : False := by
  have : ∃ p, Aug G l h v (h i) p := by
    clear h1
    induction h2 using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], h3.symm⟩
    | head e _ ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨_ :: p, e, hp⟩
  obtain ⟨p, hp⟩ := this
  exact no_aug hN _ (i :: p) le_rfl l h u v hO hu hv huv ⟨h1, hp⟩

theorem no_uu {V ι : Type*} {G : SimpleGraph V} (hN : NoBig G ι) {l h : ι → V} (hO : OM G l h) {u v : V}
    (hu : Unc l h u) (hv : Unc l h v) : ¬ G.Adj u v := fun e =>
  no_aug hN 0 [] le_rfl l h u v hO hu hv e.ne e

theorem cov {V ι : Type*} (l h : ι → V) (v : V) : (∃ i, l i = v) ∨ (∃ i, h i = v) ∨ Unc l h v := by
  by_cases h1 : ∃ i, l i = v
  · exact Or.inl h1
  by_cases h2 : ∃ i, h i = v
  · exact Or.inr (Or.inl h2)
  push Not at h1 h2
  exact Or.inr (Or.inr ⟨h1, h2⟩)

open Classical in
noncomputable def lab {V ι : Type*} (l h : ι → V) (t : ι → ℤ) (c : V → ℤ) (v : V) : ℤ :=
  if H : ∃ i, l i = v then t H.choose else if H : ∃ i, h i = v then t H.choose + 1 else c v

theorem lab_l {V ι : Type*} {G : SimpleGraph V} {l h : ι → V} (hO : OM G l h) (t : ι → ℤ) (c : V → ℤ) (i : ι) :
    lab l h t c (l i) = t i := by
  have H : ∃ j, l j = l i := ⟨i, rfl⟩
  unfold lab
  rw [dif_pos H, hO.li H.choose_spec]

theorem lab_h {V ι : Type*} {G : SimpleGraph V} {l h : ι → V} (hO : OM G l h) (t : ι → ℤ) (c : V → ℤ) (i : ι) :
    lab l h t c (h i) = t i + 1 := by
  have H : ∃ j, h j = h i := ⟨i, rfl⟩
  have H' : ¬ ∃ j, l j = h i := by rintro ⟨j, hj⟩; exact hO.lh _ _ hj
  unfold lab
  rw [dif_neg H', dif_pos H, hO.hi H.choose_spec]

theorem lab_u {V ι : Type*} {l h : ι → V} (t : ι → ℤ) (c : V → ℤ) {u : V} (hu : Unc l h u) :
    lab l h t c u = c u := by
  unfold lab
  rw [dif_neg (by rintro ⟨j, hj⟩; exact hu.1 _ hj), dif_neg (by rintro ⟨j, hj⟩; exact hu.2 _ hj)]

theorem lab_feas {V ι : Type*} {G : SimpleGraph V} (hN : NoBig G ι) {l h : ι → V} (hO : OM G l h)
    {t : ι → ℤ} {c : V → ℤ} (ht : ∀ i, t i = 0 ∨ t i = 1) (hD : ∀ i j, Dg G l h i j → t i ≤ t j)
    (hl : ∀ u, Unc l h u → ∀ i, G.Adj u (l i) → c u - t i ≤ 1 ∧ t i - c u ≤ 1)
    (hh : ∀ u, Unc l h u → ∀ i, G.Adj u (h i) → c u - (t i + 1) ≤ 1 ∧ (t i + 1) - c u ≤ 1) :
    Feas G (lab l h t c) := by
  intro a b e
  rcases cov l h a with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ha <;> rcases cov l h b with ⟨j, rfl⟩ | ⟨j, rfl⟩ | hb
  · rw [lab_l hO, lab_l hO]
    rcases ht i with h1 | h1 <;> rcases ht j with h2 | h2 <;> omega
  · rw [lab_l hO, lab_h hO]
    rcases ht i with h1 | h1 <;> rcases ht j with h2 | h2 <;> omega
  · rw [lab_l hO, lab_u _ _ hb]
    exact (hl b hb i e.symm).2
  · rw [lab_h hO, lab_l hO]
    have := hD i j e
    omega
  · rw [lab_h hO, lab_h hO]
    rcases ht i with h1 | h1 <;> rcases ht j with h2 | h2 <;> omega
  · rw [lab_h hO, lab_u _ _ hb]
    exact (hh b hb i e.symm).2
  · rw [lab_l hO, lab_u _ _ ha]
    exact (hl a ha j e).1
  · rw [lab_h hO, lab_u _ _ ha]
    exact (hh a ha j e).1
  · exact (no_uu hN hO ha hb e).elim

theorem nrm {V : Type*} {G : SimpleGraph V} (v0 : V) {f : V → ℤ} (hf : IsV G f) :
    (fun v => f v - f v0) ∈ Vs G v0 := by
  refine ⟨⟨fun u v e => by have := hf.1 u v e; try simp only
                           omega, ?_⟩, by simp⟩
  have : Tg G (fun v => f v - f v0) = Tg G f := by
    ext u v
    simp [Tg]
  rw [this]; exact hf.2

theorem ext1' {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (v0 a b : V) {f : V → ℤ}
    (hf : Feas G f) : ∃ g, g ∈ Vs G v0 ∧ Exn G f g ∧ f a - f b ≤ g a - g b := by
  obtain ⟨g, h1, h2, h3⟩ := ext1 hG a b hf
  refine ⟨_, nrm v0 h1, fun u v e t => ?_, ?_⟩
  · have := h2 u v e t
    try simp only
    omega
  · try simp only
    omega

theorem ext2' {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (v0 : V) {f : V → ℤ}
    (hf : Feas G f) (hn : ¬ IsV G f) (g0 : V → ℤ) : ∃ g, g ∈ Vs G v0 ∧ Exn G f g ∧ g ≠ g0 := by
  obtain ⟨g, g', p, q, h1, h1', h2, h2', h3, h3'⟩ := ext2 hG hf hn
  by_cases h : g0 p - g0 q = 1
  · refine ⟨_, nrm v0 h1', fun u v e t => ?_, ?_⟩
    · have := h2' u v e t
      try simp only
      omega
    · rintro rfl
      try simp only at h
      omega
  · refine ⟨_, nrm v0 h1, fun u v e t => ?_, ?_⟩
    · have := h2 u v e t
      try simp only
      omega
    · rintro rfl
      try simp only at h
      omega

def Anch {V ι : Type*} (G : SimpleGraph V) (l h : ι → V) (u : V) : Prop :=
  ∃ i j, G.Adj u (l i) ∧ Relation.ReflTransGen (Dg G l h) i j ∧ G.Adj u (h j)

def Rs {V ι : Type*} (G : SimpleGraph V) (l h : ι → V) (k : ι) : Prop :=
  ∃ u, Unc l h u ∧ ¬ Anch G l h u ∧ ∃ i, G.Adj u (l i) ∧ Relation.ReflTransGen (Dg G l h) i k

theorem Rs_h {V ι : Type*} {G : SimpleGraph V} (hN : NoBig G ι) {l h : ι → V} (hO : OM G l h) {u : V}
    (hu : Unc l h u) {i k : ι} (e : G.Adj u (h i)) (hk : Relation.ReflTransGen (Dg G l h) k i) :
    ¬ Rs G l h k := by
  rintro ⟨u', hu', hA, j, e', hj⟩
  by_cases huu : u' = u
  · subst huu
    exact hA ⟨j, i, e', hj.trans hk, e⟩
  · exact no_path hN hO hu' hu huu e' (hj.trans hk) e

open Classical in
noncomputable def tR {V ι : Type*} (G : SimpleGraph V) (l h : ι → V) (k : ι) : ℤ := if Rs G l h k then 1 else 0

open Classical in
noncomputable def cE {V ι : Type*} (G : SimpleGraph V) (l h : ι → V) (E : Finset V) (u : V) : ℤ :=
  if u ∈ E then (if Anch G l h u then 1 else 2) else 0

theorem pE_feas {V ι : Type*} {G : SimpleGraph V} (hN : NoBig G ι) {l h : ι → V} (hO : OM G l h) (E : Finset V) :
    Feas G (lab l h (tR G l h) (cE G l h E)) := by
  apply lab_feas hN hO
  · intro i; unfold tR; split_ifs <;> simp
  · intro i j e
    unfold tR
    by_cases hi : Rs G l h i
    · have hj : Rs G l h j := by
        obtain ⟨u, h1, h2, k, h3, h4⟩ := hi
        exact ⟨u, h1, h2, k, h3, h4.tail e⟩
      simp [hi, hj]
    · simp only [hi, if_false]; split_ifs <;> simp
  · intro u hu i e
    unfold tR cE
    by_cases hA : Anch G l h u
    · simp only [hA, if_true]; split_ifs <;> simp
    · have : Rs G l h i := ⟨u, hu, hA, i, e, .refl⟩
      simp only [hA, this, if_true, if_false]; split_ifs <;> simp
  · intro u hu i e
    have := Rs_h hN hO hu e .refl
    unfold tR cE
    simp only [this, if_false]; split_ifs <;> simp

theorem pE_sep {V ι : Type*} [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (hN : NoBig G ι) {l h : ι → V}
    (hO : OM G l h) {E E' : Finset V} {u : V} (hu : Unc l h u) (h1 : u ∈ E) (h2 : u ∉ E') {g : V → ℤ}
    (g1 : Exn G (lab l h (tR G l h) (cE G l h E)) g) (g2 : Exn G (lab l h (tR G l h) (cE G l h E')) g) : False := by
  by_cases hA : Anch G l h u
  · obtain ⟨i, j, e1, e2, e3⟩ := hA
    have hA : Anch G l h u := ⟨i, j, e1, e2, e3⟩
    have hz : ∀ k, Relation.ReflTransGen (Dg G l h) k j → tR G l h k = 0 := by
      intro k hk
      have := Rs_h hN hO hu e3 hk
      simp [tR, this]
    have a1 := g1 u (l i) e1 (by
      rw [lab_l hO, lab_u _ _ hu, hz i e2]; simp [cE, h1, hA])
    have a2 := g2 (h j) u e3.symm (by
      rw [lab_h hO, lab_u _ _ hu, hz j .refl]; simp [cE, h2])
    have hm : ∀ k, g (h k) - g (l k) = 1 := fun k => g1 _ _ (hO.adj k).symm (by
      rw [lab_h hO, lab_l hO]; omega)
    have a3 : g (l i) = g (l j) := by
      clear a1 e1
      induction e2 using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head e t ih =>
        rename_i a c
        rw [← ih]
        have := g1 (h a) (l c) e (by
          rw [lab_h hO, lab_l hO, hz a (.head e t), hz c t]; rfl)
        have := hm a
        omega
    have := hm j
    omega
  · obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial u
    have hw1 : lab l h (tR G l h) (cE G l h E) w = 1 ∧ lab l h (tR G l h) (cE G l h E') w = 1 := by
      rcases cov l h w with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hw'
      · have : Rs G l h i := ⟨u, hu, hA, i, hw, .refl⟩
        rw [lab_l hO, lab_l hO]; simp [tR, this]
      · have := Rs_h hN hO hu hw .refl
        rw [lab_h hO, lab_h hO]; simp [tR, this]
      · exact (no_uu hN hO hu hw' hw).elim
    have a1 := g1 u w hw (by rw [hw1.1, lab_u _ _ hu]; simp [cE, h1, hA])
    have a2 := g2 w u hw.symm (by rw [hw1.2, lab_u _ _ hu]; simp [cE, h2])
    omega

def Qs {V ι : Type*} (G : SimpleGraph V) (v0 : V) (l h : ι → V) : Set (V → ℤ) :=
  {f | f ∈ Vs G v0 ∧ ∀ i, f (h i) - f (l i) = 1}

theorem lab_Q {V ι : Type*} {G : SimpleGraph V} {l h : ι → V} (hO : OM G l h) {t : ι → ℤ} {c : V → ℤ}
    {g : V → ℤ} (g1 : Exn G (lab l h t c) g) : ∀ i, g (h i) - g (l i) = 1 :=
  fun k => g1 _ _ (hO.adj k).symm (by rw [lab_h hO, lab_l hO]; omega)

theorem lab_feas1 {V ι : Type*} {G : SimpleGraph V} (hN : NoBig G ι) {l h : ι → V} (hO : OM G l h)
    {t : ι → ℤ} (ht : ∀ i, t i = 0 ∨ t i = 1) (hD : ∀ i j, Dg G l h i j → t i ≤ t j) :
    Feas G (lab l h t (fun _ => 1)) := by
  apply lab_feas hN hO ht hD
  · intro u _ i _
    rcases ht i with h | h <;> rw [h] <;> simp
  · intro u _ i _
    rcases ht i with h | h <;> rw [h] <;> simp

open Classical in
theorem Q_count {V ι : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (hN : NoBig G ι)
    (v0 : V) {l h : ι → V} (hO : OM G l h) :
    2 ^ (Finset.univ.filter (Unc l h)).card ≤ (Qs G v0 l h).ncard ∧
    ((¬ ∀ i j, Relation.ReflTransGen (Dg G l h) i j) →
      2 ^ (Finset.univ.filter (Unc l h)).card + 1 ≤ (Qs G v0 l h).ncard) := by
  have hfin : (Qs G v0 l h).Finite := Vs_finite.subset (fun f hf => hf.1)
  choose γ γ1 γ2 _ using fun E : Finset V => ext1' hG v0 v0 v0 (pE_feas hN hO E)
  let I : Finset (Finset V) := (Finset.univ.filter (Unc l h)).powerset
  have hsep : ∀ E ∈ I, ∀ E' ∈ I, E ≠ E' → ∀ g, Exn G (lab l h (tR G l h) (cE G l h E)) g →
      Exn G (lab l h (tR G l h) (cE G l h E')) g → False := by
    intro E hE E' hE' hne g g1 g2
    have hE := Finset.mem_powerset.1 hE
    have hE' := Finset.mem_powerset.1 hE'
    have : ∃ u, ¬ (u ∈ E ↔ u ∈ E') := by
      by_contra hc
      push Not at hc
      exact hne (Finset.ext hc)
    obtain ⟨u, hu⟩ := this
    by_cases h1 : u ∈ E
    · have h2 : u ∉ E' := fun h2 => hu ⟨fun _ => h2, fun _ => h1⟩
      exact pE_sep hG hN hO (Finset.mem_filter.1 (hE h1)).2 h1 h2 g1 g2
    · have h2 : u ∈ E' := by
        by_contra h2
        exact hu ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
      exact pE_sep hG hN hO (Finset.mem_filter.1 (hE' h2)).2 h2 h1 g2 g1
  have hinj : Set.InjOn γ I := by
    intro E hE E' hE' hh
    by_contra hne
    exact hsep E hE E' hE' hne (γ E) (γ2 E) (hh ▸ γ2 E')
  have hcard : (γ '' (I : Set (Finset V))).ncard = 2 ^ (Finset.univ.filter (Unc l h)).card := by
    rw [Set.ncard_image_of_injOn hinj, Set.ncard_coe_finset, Finset.card_powerset]
  have hsub : γ '' (I : Set (Finset V)) ⊆ Qs G v0 l h := by
    rintro _ ⟨E, _, rfl⟩
    exact ⟨γ1 E, lab_Q hO (γ2 E)⟩
  refine ⟨hcard ▸ Set.ncard_le_ncard hsub hfin, fun hS => ?_⟩
  have hex : ∃ f ∈ Qs G v0 l h, f ∉ γ '' (I : Set (Finset V)) := by
    by_cases hall : ∀ E ∈ I, IsV G (lab l h (tR G l h) (cE G l h E))
    · have hd : ∀ E ∈ I, ∀ i j, γ E (l i) - γ E (l j) = tR G l h i - tR G l h j := by
        intro E hE i j
        have := const_of_tight (hall E hE).2 (fun v => γ E v - lab l h (tR G l h) (cE G l h E) v) (by
          intro u v e t
          have := γ2 E u v e t
          try simp only
          omega) (l i) (l j)
        simp only [lab_l hO] at this
        omega
      by_cases hc : ∃ i j, tR G l h i = 1 ∧ tR G l h j = 0
      · obtain ⟨i, j, hi, hj⟩ := hc
        obtain ⟨g, g1, g2, g3⟩ := ext1' hG v0 (l j) (l i)
          (lab_feas1 hN hO (t := fun _ => 0) (fun _ => Or.inl rfl) (fun _ _ _ => le_rfl))
        refine ⟨g, ⟨g1, lab_Q hO g2⟩, ?_⟩
        rintro ⟨E, hE, rfl⟩
        have := hd E hE i j
        rw [lab_l hO, lab_l hO] at g3
        omega
      · push Not at hS
        obtain ⟨i, j, hij⟩ := hS
        obtain ⟨g, g1, g2, g3⟩ := ext1' hG v0 (l i) (l j)
          (lab_feas1 hN hO (t := fun k => if Relation.ReflTransGen (Dg G l h) i k then 1 else 0)
            (fun k => by try simp only
                         split_ifs <;> simp) (fun a b e => by
              by_cases ha : Relation.ReflTransGen (Dg G l h) i a
              · have hb := ha.tail e
                simp [ha, hb]
              · simp only [ha, if_false]; split_ifs <;> simp))
        refine ⟨g, ⟨g1, lab_Q hO g2⟩, ?_⟩
        rintro ⟨E, hE, rfl⟩
        have := hd E hE i j
        rw [lab_l hO, lab_l hO] at g3
        simp only [hij, Relation.ReflTransGen.refl, if_true, if_false] at g3
        apply hc
        refine ⟨i, j, ?_⟩
        unfold tR at this ⊢
        split_ifs at this ⊢ <;> omega
    · push Not at hall
      obtain ⟨E, hE, hV⟩ := hall
      obtain ⟨g, g1, g2, g3⟩ := ext2' hG v0 (pE_feas hN hO E) hV (γ E)
      refine ⟨g, ⟨g1, lab_Q hO g2⟩, ?_⟩
      rintro ⟨E', hE', rfl⟩
      by_cases hEE : E = E'
      · subst hEE; exact g3 rfl
      · exact hsep E hE E' hE' hEE _ g2 (γ2 E')
  obtain ⟨f, hf, hf'⟩ := hex
  rw [← hcard, Nat.succ_le_iff]
  exact Set.ncard_lt_ncard ⟨hsub, fun h => hf' (h hf)⟩ hfin

theorem conn1 {V ι : Type*} {G T : SimpleGraph V} {l h : ι → V} {k : ι}
    (hT : ∀ i j, i ≠ k → G.Adj (h i) (l j) → T.Adj (h i) (l j)) (hO : OM G l h) (i : ι)
    (hst : Relation.ReflTransGen (Dg G l h) i k) : i = k ∨ T.Reachable (h i) (l k) := by
  induction hst using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | head e t ih =>
    rename_i a c
    by_cases ha : a = k
    · exact Or.inl ha
    right
    have h1 := (hT a c ha e).reachable
    rcases ih with rfl | ih
    · exact h1
    · by_cases hc : c = k
      · subst hc; exact h1
      · exact h1.trans ((hT c c hc (hO.adj c).symm).symm.reachable.trans ih)

theorem flip1 {V ι : Type*} [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (hN : NoBig G ι)
    {l h : ι → V} (hO : OM G l h) (hS : ∀ i j, Relation.ReflTransGen (Dg G l h) i j) (k : ι)
    (hx : (∃ j, j ≠ k ∧ G.Adj (h k) (h j)) ∨ ∃ u j, Unc l h u ∧ G.Adj u (h k) ∧ G.Adj u (l j)) :
    ∃ β : V → ℤ, IsV G β ∧ (∀ w, β w = 0 ∨ β w = 1) ∧ (∀ i, β (l i) = 0) ∧ β (h k) = 0 ∧
      ∀ i, i ≠ k → β (h i) = 1 := by
  classical
  let β : V → ℤ := fun w => if w = h k then 0 else if ∃ i, l i = w then 0 else if ∃ i, h i = w then 1 else
    if (∃ j, G.Adj w (l j)) ∨ G.Adj w (h k) then 1 else 0
  have b1 : ∀ w, β w = 0 ∨ β w = 1 := by
    intro w; simp only [β]; split_ifs <;> simp
  have b2 : ∀ i, β (l i) = 0 := by
    intro i
    have : ∃ j, l j = l i := ⟨i, rfl⟩
    simp only [β, this, if_true]; split_ifs <;> simp
  have b3 : β (h k) = 0 := by simp [β]
  have b4 : ∀ i, i ≠ k → β (h i) = 1 := by
    intro i hi
    have h1 : ¬ ∃ j, l j = h i := by rintro ⟨j, hj⟩; exact hO.lh _ _ hj
    have h2 : ∃ j, h j = h i := ⟨i, rfl⟩
    have h3 : h i ≠ h k := fun e => hi (hO.hi e)
    simp only [β, h1, h2, h3, if_true, if_false]
  have b5 : ∀ u, Unc l h u → β u = if (∃ j, G.Adj u (l j)) ∨ G.Adj u (h k) then 1 else 0 := by
    intro u hu
    have h1 : ¬ ∃ j, l j = u := by rintro ⟨j, hj⟩; exact hu.1 _ hj
    have h2 : ¬ ∃ j, h j = u := by rintro ⟨j, hj⟩; exact hu.2 _ hj
    have h3 : u ≠ h k := fun e => hu.2 k e.symm
    simp only [β, h1, h2, h3, if_false]
  have hF : Feas G β := by
    intro u v _
    rcases b1 u with h | h <;> rcases b1 v with h' | h' <;> rw [h, h'] <;> simp
  have hTT : ∀ u v, G.Adj u v → β u = 1 → β v = 0 → (Tg G β).Adj u v := by
    intro u v e h1 h2
    exact ⟨e, Or.inl (by omega)⟩
  have r1 : ∀ i, i ≠ k → (Tg G β).Reachable (h i) (l k) := by
    intro i hi
    exact (conn1 (fun i j hi e => hTT _ _ e (b4 i hi) (b2 j)) hO i (hS i k)).resolve_left hi
  have r2 : ∀ i, (Tg G β).Reachable (l i) (l k) := by
    intro i
    by_cases hi : i = k
    · rw [hi]
    · exact (hTT _ _ (hO.adj i).symm (b4 i hi) (b2 i)).symm.reachable.trans (r1 i hi)
  have r3 : (Tg G β).Reachable (h k) (l k) := by
    rcases hx with ⟨j, hj, e⟩ | ⟨u, j, hu, e1, e2⟩
    · exact (hTT _ _ e.symm (b4 j hj) b3).symm.reachable.trans (r1 j hj)
    · have hu1 : β u = 1 := by
        rw [b5 u hu, if_pos (Or.inr e1)]
      exact (hTT _ _ e1 hu1 b3).symm.reachable.trans ((hTT _ _ e2 hu1 (b2 j)).reachable.trans (r2 j))
  have r4 : ∀ w, (Tg G β).Reachable w (l k) := by
    intro w
    rcases cov l h w with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hw
    · exact r2 i
    · by_cases hi : i = k
      · rw [hi]; exact r3
      · exact r1 i hi
    · by_cases hc : (∃ j, G.Adj w (l j)) ∨ G.Adj w (h k)
      · have hw1 : β w = 1 := by rw [b5 w hw, if_pos hc]
        rcases hc with ⟨j, e⟩ | e
        · exact (hTT _ _ e hw1 (b2 j)).reachable.trans (r2 j)
        · exact (hTT _ _ e hw1 b3).reachable.trans r3
      · have hw1 : β w = 0 := by rw [b5 w hw, if_neg hc]
        push Not at hc
        obtain ⟨z, hz⟩ := hG.preconnected.exists_adj_of_nontrivial w
        rcases cov l h z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hz'
        · exact (hc.1 i hz).elim
        · have hi : i ≠ k := by rintro rfl; exact hc.2 hz
          exact (hTT _ _ hz.symm (b4 i hi) hw1).symm.reachable.trans (r1 i hi)
        · exact (no_uu hN hO hw hz' hz).elim
  haveI := hG.nonempty
  exact ⟨β, ⟨hF, ⟨fun a b => (r4 a).trans (r4 b).symm⟩⟩, b1, b2, b3, b4⟩

def PP {V ι : Type*} (l h : ι → V) (v : V) (g : V → ℤ) : Prop :=
  (∀ i, h i ≠ v → l i ≠ v → g (h i) - g (l i) = 1) ∧
  (∀ i, h i = v → g (l i) = g (h i) ∧ ∀ w, g v ≤ g w) ∧
  (∀ i, l i = v → g (l i) = g (h i) ∧ ∃ w, g w < g v)

theorem OM.swap {V ι : Type*} {G : SimpleGraph V} {l h : ι → V} (hO : OM G l h) : OM G h l :=
  ⟨hO.hi, hO.li, fun i j e => hO.lh j i e.symm, fun i => (hO.adj i).symm⟩

theorem strong_swap {V ι : Type*} {G : SimpleGraph V} {l h : ι → V}
    (hS : ∀ i j, Relation.ReflTransGen (Dg G l h) i j) : ∀ i j, Relation.ReflTransGen (Dg G h l) i j := by
  have key : ∀ i j, Relation.ReflTransGen (Dg G l h) i j → Relation.ReflTransGen (Dg G h l) j i := by
    intro i j t
    induction t with
    | refl => exact .refl
    | tail t e ih => exact Relation.ReflTransGen.head (SimpleGraph.Adj.symm e) ih
  exact fun i j => key j i (hS j i)

theorem flipA {V ι : Type*} [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (hN : NoBig G ι) (v0 : V)
    {l h : ι → V} (hO : OM G l h) (hS : ∀ i j, Relation.ReflTransGen (Dg G l h) i j) (k : ι)
    (hx : (∃ j, j ≠ k ∧ G.Adj (h k) (h j)) ∨ ∃ u j, Unc l h u ∧ G.Adj u (h k) ∧ G.Adj u (l j)) :
    ∃ g ∈ Vs G v0, PP l h (h k) g := by
  obtain ⟨β, h1, h2, h3, h4, h5⟩ := flip1 hG hN hO hS k hx
  refine ⟨_, nrm v0 h1, ?_, ?_, ?_⟩
  · intro i hi _
    have := h5 i (fun e => hi (by rw [e]))
    have := h3 i
    try simp only
    omega
  · intro i hi
    rw [hi]
    refine ⟨?_, fun w => ?_⟩
    · have := h3 i
      try simp only
      omega
    · have := h2 w
      try simp only
      omega
  · intro i hi
    exact (hO.lh _ _ hi).elim

theorem flipB {V ι : Type*} [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (hN : NoBig G ι) (v0 : V)
    {l h : ι → V} (hO : OM G l h) (hS : ∀ i j, Relation.ReflTransGen (Dg G l h) i j) (k : ι)
    (hx : (∃ j, j ≠ k ∧ G.Adj (l k) (l j)) ∨ ∃ u j, Unc l h u ∧ G.Adj u (l k) ∧ G.Adj u (h j)) :
    ∃ g ∈ Vs G v0, PP l h (l k) g := by
  obtain ⟨β, h1, h2, h3, h4, h5⟩ := flip1 hG hN hO.swap (strong_swap hS) k (by
    rcases hx with hx | ⟨u, j, hu, e⟩
    · exact Or.inl hx
    · exact Or.inr ⟨u, j, ⟨hu.2, hu.1⟩, e⟩)
  have h1' : IsV G (fun v => - β v) := by
    refine ⟨fun u v e => by have := h1.1 v u e.symm; try simp only
                            omega, ?_⟩
    have : Tg G (fun v => - β v) = Tg G β := by
      ext u v
      simp only [Tg]
      constructor
      · rintro ⟨e, t⟩; exact ⟨e, by omega⟩
      · rintro ⟨e, t⟩; exact ⟨e, by omega⟩
    rw [this]; exact h1.2
  refine ⟨_, nrm v0 h1', ?_, ?_, ?_⟩
  · intro i _ hi
    have := h5 i (fun e => hi (by rw [e]))
    have := h3 i
    try simp only
    omega
  · intro i hi
    exact (hO.lh _ _ hi.symm).elim
  · intro i hi
    rw [hi]
    refine ⟨?_, ?_⟩
    · have := h3 i
      try simp only
      omega
    · obtain ⟨u, v, e, t⟩ := exists_tight h1
      refine ⟨u, ?_⟩
      have := h2 u
      have := h2 v
      try simp only
      omega

theorem two_flips {V ι : Type*} [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (hN : NoBig G ι) (v0 : V)
    (hB : ¬ G.Colorable 2)
    {l h : ι → V} (hO : OM G l h) (hS : ∀ i j, Relation.ReflTransGen (Dg G l h) i j) :
    ∃ (v : Bool → V) (g : Bool → V → ℤ), v true ≠ v false ∧ (∀ b, g b ∈ Vs G v0) ∧ (∀ b, PP l h (v b) (g b)) ∧
      ∀ b, ¬ Unc l h (v b) := by
  classical
  have fin : ∀ x y, x ≠ y → (∃ g ∈ Vs G v0, PP l h x g) → (∃ g ∈ Vs G v0, PP l h y g) → ¬ Unc l h x → ¬ Unc l h y →
      ∃ (v : Bool → V) (g : Bool → V → ℤ), v true ≠ v false ∧ (∀ b, g b ∈ Vs G v0) ∧ (∀ b, PP l h (v b) (g b)) ∧
      ∀ b, ¬ Unc l h (v b) := by
    rintro x y hxy ⟨g, g1, g2⟩ ⟨g', g1', g2'⟩ hx hy
    refine ⟨fun b => if b then x else y, fun b => if b then g else g', by simpa using hxy, ?_, ?_, ?_⟩ <;>
      intro b <;> cases b <;> simp <;> assumption
  have uh : ∀ k, ¬ Unc l h (h k) := fun k H => H.2 k rfl
  have ul : ∀ k, ¬ Unc l h (l k) := fun k H => H.1 k rfl
  by_cases c1 : ∃ k j, G.Adj (h k) (h j)
  · obtain ⟨k, j, e⟩ := c1
    have hkj : j ≠ k := by rintro rfl; exact G.loopless.irrefl _ e
    exact fin _ _ e.ne (flipA hG hN v0 hO hS k (Or.inl ⟨j, hkj, e⟩))
      (flipA hG hN v0 hO hS j (Or.inl ⟨k, hkj.symm, e.symm⟩)) (uh _) (uh _)
  by_cases c2 : ∃ k j, G.Adj (l k) (l j)
  · obtain ⟨k, j, e⟩ := c2
    have hkj : j ≠ k := by rintro rfl; exact G.loopless.irrefl _ e
    exact fin _ _ e.ne (flipB hG hN v0 hO hS k (Or.inl ⟨j, hkj, e⟩))
      (flipB hG hN v0 hO hS j (Or.inl ⟨k, hkj.symm, e.symm⟩)) (ul _) (ul _)
  by_cases c3 : ∃ u k j, Unc l h u ∧ G.Adj u (h k) ∧ G.Adj u (l j)
  · obtain ⟨u, k, j, hu, e1, e2⟩ := c3
    exact fin _ _ (fun e => hO.lh j k e.symm) (flipA hG hN v0 hO hS k (Or.inr ⟨u, j, hu, e1, e2⟩))
      (flipB hG hN v0 hO hS j (Or.inr ⟨u, k, hu, e2, e1⟩)) (uh _) (ul _)
  exfalso
  apply hB
  push Not at c1 c2 c3
  let c : V → Prop := fun w => (∃ i, h i = w) ∨ (Unc l h w ∧ ∃ j, G.Adj w (l j))
  have cl : ∀ i, ¬ c (l i) := by
    rintro i (⟨j, hj⟩ | ⟨hu, _⟩)
    · exact hO.lh _ _ hj.symm
    · exact ul _ hu
  have ch : ∀ i, c (h i) := fun i => Or.inl ⟨i, rfl⟩
  have cu : ∀ w, Unc l h w → (c w ↔ ∃ j, G.Adj w (l j)) := by
    intro w hw
    constructor
    · rintro (⟨i, hi⟩ | h)
      · exact (hw.2 i hi).elim
      · exact h.2
    · exact fun h => Or.inr ⟨hw, h⟩
  have key : ∀ a b, G.Adj a b → ¬ (c a ↔ c b) := by
    intro a b e
    rcases cov l h a with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ha <;> rcases cov l h b with ⟨j, rfl⟩ | ⟨j, rfl⟩ | hb
    · exact (c2 _ _ e).elim
    · exact fun t => cl i (t.2 (ch j))
    · exact fun t => cl i (t.2 ((cu b hb).2 ⟨i, e.symm⟩))
    · exact fun t => cl j (t.1 (ch i))
    · exact (c1 _ _ e).elim
    · have h2 : ¬ c b := by
        rw [cu b hb]; rintro ⟨j, hj⟩; exact c3 b i j hb e.symm hj
      exact fun t => h2 (t.1 (ch i))
    · exact fun t => cl j (t.1 ((cu a ha).2 ⟨j, e⟩))
    · have h2 : ¬ c a := by
        rw [cu a ha]; rintro ⟨i, hi⟩; exact c3 a j i ha e hi
      exact fun t => h2 (t.2 (ch j))
    · exact (no_uu hN hO ha hb e).elim
  have col : G.Coloring Bool := SimpleGraph.Coloring.mk (fun w => decide (c w)) (by
    intro a b e h
    apply key a b e
    simpa using h)
  simpa using col.colorable

def oL {V ι : Type*} (l h : ι → V) (σ : ι → Bool) (i : ι) : V := if σ i then h i else l i
def oH {V ι : Type*} (l h : ι → V) (σ : ι → Bool) (i : ι) : V := if σ i then l i else h i

theorem o_OM {V ι : Type*} {G : SimpleGraph V} {l h : ι → V} (hO : OM G l h) (σ : ι → Bool) :
    OM G (oL l h σ) (oH l h σ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j e
    unfold oL at e
    split_ifs at e
    · exact hO.hi e
    · exact (hO.lh _ _ e.symm).elim
    · exact (hO.lh _ _ e).elim
    · exact hO.li e
  · intro i j e
    unfold oH at e
    split_ifs at e
    · exact hO.li e
    · exact (hO.lh _ _ e).elim
    · exact (hO.lh _ _ e.symm).elim
    · exact hO.hi e
  · intro i j e
    unfold oL oH at e
    split_ifs at e with h1 h2 h2
    · exact hO.lh _ _ e.symm
    · have := hO.hi e; subst this; exact h2 h1
    · have := hO.li e; subst this; exact h1 h2
    · exact hO.lh _ _ e
  · intro i
    unfold oL oH
    split_ifs
    · exact (hO.adj i).symm
    · exact hO.adj i

theorem o_Unc {V ι : Type*} {l h : ι → V} (σ : ι → Bool) (u : V) :
    Unc (oL l h σ) (oH l h σ) u ↔ Unc l h u := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := h1 i
      have h2 := h2 i
      unfold oL at h1
      unfold oH at h2
      split_ifs at h1 h2 <;> assumption
    · have h1 := h1 i
      have h2 := h2 i
      unfold oL at h1
      unfold oH at h2
      split_ifs at h1 h2 <;> assumption
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · unfold oL; split_ifs
      · exact h2 i
      · exact h1 i
    · unfold oH; split_ifs
      · exact h1 i
      · exact h2 i

def Strong {V ι : Type*} (G : SimpleGraph V) (l h : ι → V) (σ : ι → Bool) : Prop :=
  ∀ i j, Relation.ReflTransGen (Dg G (oL l h σ) (oH l h σ)) i j

def Outs {V ι : Type*} (G : SimpleGraph V) (v0 : V) (l h : ι → V) : Set (V → ℤ) :=
  {f | f ∈ Vs G v0 ∧ ∃ i, f (l i) = f (h i)}

theorem o_split {V ι : Type*} {l h : ι → V} {σ : ι → Bool} {f : V → ℤ} {i : ι}
    (e : f (oH l h σ i) - f (oL l h σ i) = 1) :
    (σ i = true ∧ f (l i) - f (h i) = 1) ∨ (σ i = false ∧ f (h i) - f (l i) = 1) := by
  unfold oH oL at e
  cases hs : σ i <;> simp [hs] at e ⊢ <;> exact e

open Classical in
theorem total {V ι : Type*} [Fintype V] [Fintype ι] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (hN : NoBig G ι) (v0 : V) {l h : ι → V} (hO : OM G l h) :
    2 ^ Fintype.card ι * (2 ^ (Finset.univ.filter (Unc l h)).card + 1) + (Outs G v0 l h).ncard ≤
      (Vs G v0).ncard + (Finset.univ.filter (Strong G l h)).card := by
  have hfin : (Vs G v0).Finite := Vs_finite
  let q : (ι → Bool) → Finset (V → ℤ) := fun σ =>
    hfin.toFinset.filter (fun f => ∀ i, f (oH l h σ i) - f (oL l h σ i) = 1)
  let o : Finset (V → ℤ) := hfin.toFinset.filter (fun f => ∃ i, f (l i) = f (h i))
  have hq : ∀ σ, (Qs G v0 (oL l h σ) (oH l h σ)).ncard = (q σ).card := by
    intro σ
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [q, Qs]
  have ho : (Outs G v0 l h).ncard = o.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [o, Outs]
  have hV : (Vs G v0).ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
  have hdis : ∀ σ ∈ (Finset.univ : Finset (ι → Bool)), ∀ σ' ∈ (Finset.univ : Finset (ι → Bool)), σ ≠ σ' →
      Disjoint (q σ) (q σ') := by
    intro σ _ σ' _ hne
    rw [Finset.disjoint_left]
    intro f h1 h2
    apply hne
    funext i
    rcases o_split ((Finset.mem_filter.1 h1).2 i) with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases o_split ((Finset.mem_filter.1 h2).2 i) with ⟨a', b'⟩ | ⟨a', b'⟩
    · rw [a, a']
    · omega
    · omega
    · rw [a, a']
  have hdo : Disjoint (Finset.univ.biUnion q) o := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    obtain ⟨σ, _, h1⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 h2).2
    rcases o_split ((Finset.mem_filter.1 h1).2 i) with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  have hle : (Finset.univ.biUnion q ∪ o).card ≤ hfin.toFinset.card := by
    apply Finset.card_le_card
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · obtain ⟨σ, _, h1⟩ := Finset.mem_biUnion.1 hf
      exact (Finset.mem_filter.1 h1).1
    · exact (Finset.mem_filter.1 hf).1
  rw [Finset.card_union_of_disjoint hdo, Finset.card_biUnion hdis] at hle
  have hσ : ∀ σ ∈ (Finset.univ : Finset (ι → Bool)), 2 ^ (Finset.univ.filter (Unc l h)).card + 1 ≤
      (q σ).card + if Strong G l h σ then 1 else 0 := by
    intro σ _
    have h1 := Q_count hG hN v0 (o_OM hO σ)
    have h2 : Finset.univ.filter (Unc (oL l h σ) (oH l h σ)) = Finset.univ.filter (Unc l h) := by
      ext u; simp [o_Unc]
    rw [h2, hq] at h1
    split_ifs with hs
    · have := h1.1; omega
    · exact h1.2 hs
  have hc : ∑ σ, (if Strong G l h σ then 1 else 0) = (Finset.univ.filter (Strong G l h)).card :=
    (Finset.card_filter _ _).symm
  have := Finset.sum_le_sum hσ
  rw [Finset.sum_const, Finset.sum_add_distrib, hc, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, smul_eq_mul] at this
  rw [hV, ho]
  omega

theorem PP_at {V ι : Type*} {G : SimpleGraph V} {l h : ι → V} (hO : OM G l h) {σ : ι → Bool} {v : V} {g : V → ℤ}
    (H : PP (oL l h σ) (oH l h σ) v g) :
    (∀ i, h i ≠ v → l i ≠ v → (σ i = true ∧ g (l i) - g (h i) = 1) ∨ (σ i = false ∧ g (h i) - g (l i) = 1)) ∧
    (∀ i, (h i = v ∨ l i = v) → g (l i) = g (h i) ∧
      ((l i = v ∧ σ i = true ∨ h i = v ∧ σ i = false) ↔ ∀ w, g v ≤ g w)) := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨fun i a b => o_split (h1 i ?_ ?_), fun i hi => ?_⟩
  · unfold oH; split_ifs <;> assumption
  · unfold oL; split_ifs <;> assumption
  · have h2 := h2 i
    have h3 := h3 i
    unfold oL oH at h2 h3
    have hne := hO.lh i i
    cases hs : σ i <;> simp only [hs, if_true, if_false, Bool.false_eq_true] at h2 h3 <;> rcases hi with hi | hi
    · obtain ⟨a, b⟩ := h2 hi
      exact ⟨a, by simp [hi, b]⟩
    · obtain ⟨a, w, b⟩ := h3 hi
      refine ⟨a, ?_⟩
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · simp at h
        · exact (hne (hi.trans h.symm)).elim
      · intro h; have := h w; omega
    · obtain ⟨a, w, b⟩ := h3 hi
      refine ⟨a.symm, ?_⟩
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact (hne (h.trans hi.symm)).elim
        · simp at h
      · intro h; have := h w; omega
    · obtain ⟨a, b⟩ := h2 hi
      exact ⟨a.symm, by simp [hi, b]⟩

open Classical in
theorem strong_le {V ι : Type*} [Fintype V] [Fintype ι] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (hN : NoBig G ι) (v0 : V) {l h : ι → V} (hO : OM G l h) (hB : ¬ G.Colorable 2) :
    (Finset.univ.filter (Strong G l h)).card ≤ (Outs G v0 l h).ncard := by
  have hofin : (Outs G v0 l h).Finite := Vs_finite.subset (fun f hf => hf.1)
  have H : ∀ σ : ι → Bool, ∃ (v : Bool → V) (g : Bool → V → ℤ), Strong G l h σ → v true ≠ v false ∧
      (∀ b, g b ∈ Vs G v0) ∧ (∀ b, PP (oL l h σ) (oH l h σ) (v b) (g b)) ∧ ∀ b, ¬ Unc (oL l h σ) (oH l h σ) (v b) := by
    intro σ
    by_cases hs : Strong G l h σ
    · obtain ⟨v, g, hh⟩ := two_flips hG hN v0 hB (o_OM hO σ) hs
      exact ⟨v, g, fun _ => hh⟩
    · exact ⟨fun _ => v0, fun _ _ => 0, fun h => (hs h).elim⟩
  choose v g hvg using H
  have hcov : ∀ σ, Strong G l h σ → ∀ b, ∃ i, h i = v σ b ∨ l i = v σ b := by
    intro σ hs b
    have := (hvg σ hs).2.2.2 b
    rw [o_Unc] at this
    rcases cov l h (v σ b) with ⟨i, hi⟩ | ⟨i, hi⟩ | hu
    · exact ⟨i, Or.inr hi⟩
    · exact ⟨i, Or.inl hi⟩
    · exact (this hu).elim
  have key : ((Finset.univ.filter (Strong G l h)) ×ˢ (Finset.univ : Finset Bool)).card ≤
      (hofin.toFinset ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (g p.1 p.2, decide (∃ i, l i = v p.1 p.2)))
    · rintro ⟨σ, b⟩ hp
      have hs : Strong G l h σ := by simpa using hp
      have hh := hvg σ hs
      obtain ⟨i, hi⟩ := hcov σ hs b
      have := ((PP_at hO (hh.2.2.1 b)).2 i hi).1
      have hm : g σ b ∈ Outs G v0 l h := ⟨hh.2.1 b, i, this⟩
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hofin.mem_toFinset.2 hm, Finset.mem_univ _⟩)
    · rintro ⟨σ, b⟩ hp ⟨σ', b'⟩ hp' heq
      have hs : Strong G l h σ := by simpa using hp
      have hs' : Strong G l h σ' := by simpa using hp'
      have hh := hvg σ hs
      have hh' := hvg σ' hs'
      simp only [Prod.mk.injEq, decide_eq_decide] at heq
      obtain ⟨hg, hl⟩ := heq
      obtain ⟨i, hi⟩ := hcov σ hs b
      obtain ⟨i', hi'⟩ := hcov σ' hs' b'
      obtain ⟨P1, P2⟩ := PP_at hO (hh.2.2.1 b)
      obtain ⟨P1', P2'⟩ := PP_at hO (hh'.2.2.1 b')
      rw [← hg] at P1' P2'
      have hii : h i = v σ' b' ∨ l i = v σ' b' := by
        by_contra hc
        push Not at hc
        have a1 := (P2 i hi).1
        rcases P1' i hc.1 hc.2 with ⟨_, a⟩ | ⟨_, a⟩ <;> omega
      have hvv : v σ b = v σ' b' := by
        rcases hi with a | a <;> rcases hii with a' | a'
        · exact a.symm.trans a'
        · obtain ⟨j, hj⟩ := hl.2 ⟨i, a'⟩
          exact (hO.lh j i (hj.trans a.symm)).elim
        · obtain ⟨j, hj⟩ := hl.1 ⟨i, a⟩
          exact (hO.lh j i (hj.trans a'.symm)).elim
        · exact a.symm.trans a'
      rw [← hvv] at P1' P2' hii
      have hσ : σ = σ' := by
        funext j
        by_cases hj : h j = v σ b ∨ l j = v σ b
        · have a := (P2 j hj).2
          have a' := (P2' j hj).2
          have aa := a.trans a'.symm
          have hne := hO.lh j j
          rcases hj with hj | hj
          · have hne' : l j ≠ v σ b := fun e => hne (e.trans hj.symm)
            simp only [hj, hne', false_and, true_and, false_or] at aa
            cases h1 : σ j <;> cases h2 : σ' j <;> simp [h1, h2] at aa ⊢
          · have hne' : h j ≠ v σ b := fun e => hne (hj.trans e.symm)
            simp only [hj, hne', false_and, true_and, or_false] at aa
            cases h1 : σ j <;> cases h2 : σ' j <;> simp [h1, h2] at aa ⊢
        · push Not at hj
          rcases P1 j hj.1 hj.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases P1' j hj.1 hj.2 with ⟨a', b'⟩ | ⟨a', b'⟩
          · rw [a, a']
          · omega
          · omega
          · rw [a, a']
      subst hσ
      have hne := hh.1
      cases b <;> cases b'
      · rfl
      · exact (hne hvv.symm).elim
      · exact (hne hvv).elim
      · rfl
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool] at key
  rw [Set.ncard_eq_toFinset_card _ hofin]
  omega

theorem no_strong {V ι : Type*} [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (hN : NoBig G ι) {l h : ι → V} (hO : OM G l h) {κ : V → Bool} (hκ : ∀ a b, G.Adj a b → κ a ≠ κ b)
    {u v : V} (hu : Unc l h u) (hv : Unc l h v) (huv : κ u ≠ κ v) :
    ¬ ∀ i j, Relation.ReflTransGen (Dg G l h) i j := by
  intro hS
  have hne : u ≠ v := by rintro rfl; exact huv rfl
  have key : ∀ i j, κ (l i) = κ (l j) := by
    intro i j
    have := hS i j
    induction this with
    | refl => rfl
    | tail t e ih =>
      rename_i a c
      rw [ih]
      have h1 := hκ _ _ e
      have h2 := hκ _ _ (hO.adj a)
      revert h1 h2
      cases κ (h a) <;> cases κ (l a) <;> cases κ (l c) <;> simp
  obtain ⟨x, hx⟩ := hG.preconnected.exists_adj_of_nontrivial u
  obtain ⟨y, hy⟩ := hG.preconnected.exists_adj_of_nontrivial v
  have a1 := hκ _ _ hx
  have a2 := hκ _ _ hy
  rcases cov l h x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hx' <;> rcases cov l h y with ⟨j, rfl⟩ | ⟨j, rfl⟩ | hy'
  · have := key i j
    revert huv a1 a2 this
    cases κ u <;> cases κ v <;> cases κ (l i) <;> cases κ (l j) <;> simp
  · exact no_path hN hO hu hv hne hx (hS i j) hy
  · exact no_uu hN hO hv hy' hy
  · exact no_path hN hO hv hu hne.symm hy (hS j i) hx
  · have := key i j
    have a3 := hκ _ _ (hO.adj i)
    have a4 := hκ _ _ (hO.adj j)
    revert huv a1 a2 a3 a4 this
    cases κ u <;> cases κ v <;> cases κ (l i) <;> cases κ (l j) <;> cases κ (h i) <;> cases κ (h j) <;> simp
  · exact no_uu hN hO hv hy' hy
  · exact no_uu hN hO hu hx' hx
  · exact no_uu hN hO hu hx' hx
  · exact no_uu hN hO hu hx' hx

open Classical in
noncomputable def fS {V : Type*} (κ : V → Bool) (S : Finset V) (w : V) : ℤ :=
  if w ∈ S then 0 else if ∃ s ∈ S, κ s = κ w then 2 else 1

open Classical in
noncomputable def JJ {V : Type*} [Fintype V] (κ : V → Bool) : Finset (Finset V) :=
  ((Finset.univ.filter (fun v => κ v = true)).powerset.erase ∅) ∪
    ((Finset.univ.filter (fun v => κ v = false)).powerset.erase ∅)

theorem mem_JJ {V : Type*} [Fintype V] {κ : V → Bool} {S : Finset V} :
    S ∈ JJ κ ↔ ∃ s ∈ S, ∀ w ∈ S, κ w = κ s := by
  classical
  unfold JJ
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_powerset]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 h1
      refine ⟨s, hs, fun w hw => ?_⟩
      rw [(Finset.mem_filter.1 (h2 hw)).2, (Finset.mem_filter.1 (h2 hs)).2]
    · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 h1
      refine ⟨s, hs, fun w hw => ?_⟩
      rw [(Finset.mem_filter.1 (h2 hw)).2, (Finset.mem_filter.1 (h2 hs)).2]
  · rintro ⟨s, hs, h⟩
    have hne : S ≠ ∅ := Finset.ne_empty_of_mem hs
    cases hk : κ s
    · exact Or.inr ⟨hne, fun w hw => by simp [h w hw, hk]⟩
    · exact Or.inl ⟨hne, fun w hw => by simp [h w hw, hk]⟩

open Classical in
theorem card_JJ {V : Type*} [Fintype V] (κ : V → Bool) :
    (JJ κ).card + 2 = 2 ^ (Finset.univ.filter (fun v => κ v = true)).card +
      2 ^ (Finset.univ.filter (fun v => κ v = false)).card := by
  unfold JJ
  rw [Finset.card_union_of_disjoint, Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (by simp),
    Finset.card_powerset, Finset.card_powerset]
  · have h1 := Nat.one_le_two_pow (n := (Finset.univ.filter (fun v => κ v = true)).card)
    have h2 := Nat.one_le_two_pow (n := (Finset.univ.filter (fun v => κ v = false)).card)
    omega
  · rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [Finset.mem_erase, Finset.mem_powerset] at h1 h2
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 h1.1
    have a := (Finset.mem_filter.1 (h1.2 hs)).2
    have b := (Finset.mem_filter.1 (h2.2 hs)).2
    rw [a] at b
    simp at b

theorem bool3 {a b c : Bool} (h1 : a ≠ b) (h2 : c ≠ b) : a = c := by
  revert h1 h2; cases a <;> cases b <;> cases c <;> simp

theorem isV_of_all {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {f : V → ℤ}
    (h : ∀ u v, G.Adj u v → f u - f v = 1 ∨ f v - f u = 1) : IsV G f := by
  refine ⟨fun u v e => by have := h u v e; omega, ?_⟩
  have : Tg G f = G := by
    ext u v
    exact ⟨fun t => t.1, fun e => ⟨e, h u v e⟩⟩
  rw [this]; exact hG

open Classical in
theorem fS_same {V : Type*} [Fintype V] {κ : V → Bool} {S : Finset V} (hS : S ∈ JJ κ) :
    ∃ s ∈ S, (∀ w, κ w = κ s → fS κ S w = if w ∈ S then 0 else 2) ∧ (∀ w, κ w ≠ κ s → fS κ S w = 1) := by
  classical
  obtain ⟨s, hs, h⟩ := mem_JJ.1 hS
  refine ⟨s, hs, fun w hw => ?_, fun w hw => ?_⟩
  · have : ∃ s ∈ S, κ s = κ w := ⟨s, hs, hw.symm⟩
    unfold fS
    simp only [this, if_true]
  · have h1 : w ∉ S := fun hh => hw (h w hh)
    have h2 : ¬ ∃ s ∈ S, κ s = κ w := by
      rintro ⟨z, hz, e⟩; exact hw (e.symm.trans (h z hz))
    unfold fS
    simp only [h1, h2, if_false]

theorem fS_isV {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) {κ : V → Bool}
    (hκ : ∀ a b, G.Adj a b → κ a ≠ κ b) {S : Finset V} (hS : S ∈ JJ κ) : IsV G (fS κ S) := by
  apply isV_of_all hG
  obtain ⟨s, hs, h1, h2⟩ := fS_same hS
  intro u v e
  by_cases hu : κ u = κ s
  · have hv : κ v ≠ κ s := fun hv => hκ _ _ e (hu.trans hv.symm)
    rw [h1 u hu, h2 v hv]
    split_ifs <;> simp
  · have hv : κ v = κ s := (bool3 (fun e' => hκ _ _ e e'.symm) (fun e' => hu e'.symm))
    rw [h1 v hv, h2 u hu]
    split_ifs <;> simp

theorem fS_range {V : Type*} (κ : V → Bool) (S : Finset V) (w : V) :
    (w ∈ S ∧ fS κ S w = 0) ∨ (w ∉ S ∧ 1 ≤ fS κ S w ∧ fS κ S w ≤ 2) := by
  unfold fS
  split_ifs with h1 h2 <;> simp [h1]

theorem fS_inj {V : Type*} [Fintype V] {κ : V → Bool} (v0 : V) :
    Set.InjOn (fun S => fun v => fS κ S v - fS κ S v0) (JJ κ : Set (Finset V)) := by
  intro S hS S' hS' he
  have he : ∀ w, fS κ S w - fS κ S v0 = fS κ S' w - fS κ S' v0 := fun w => congrFun he w
  obtain ⟨s, hs, _⟩ := mem_JJ.1 hS
  obtain ⟨s', hs', _⟩ := mem_JJ.1 hS'
  have a1 := he s
  have a2 := he s'
  have b1 := fS_range κ S s
  have b2 := fS_range κ S s'
  have b3 := fS_range κ S' s
  have b4 := fS_range κ S' s'
  simp only [hs, hs', true_and, not_true, false_and, or_false] at b1 b4
  ext w
  have a3 := he w
  have b5 := fS_range κ S w
  have b6 := fS_range κ S' w
  constructor
  · intro hw
    simp only [hw, true_and, not_true, false_and, or_false] at b5
    by_contra hw'
    simp only [hw', false_and, not_false_eq_true, true_and, false_or] at b6
    omega
  · intro hw
    simp only [hw, true_and, not_true, false_and, or_false] at b6
    by_contra hw'
    simp only [hw', false_and, not_false_eq_true, true_and, false_or] at b5
    omega

theorem bip_sub {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (v0 : V) {κ : V → Bool}
    (hκ : ∀ a b, G.Adj a b → κ a ≠ κ b) :
    (fun S => fun v => fS κ S v - fS κ S v0) '' (JJ κ : Set (Finset V)) ⊆ Vs G v0 := by
  rintro _ ⟨S, hS, rfl⟩
  exact nrm v0 (fS_isV hG hκ hS)

theorem bip_card {V : Type*} [Fintype V] {κ : V → Bool} (v0 : V) :
    ((fun S => fun v => fS κ S v - fS κ S v0) '' (JJ κ : Set (Finset V))).ncard = (JJ κ).card := by
  rw [Set.ncard_image_of_injOn (fS_inj v0), Set.ncard_coe_finset]

theorem bip_ge {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (v0 : V) {κ : V → Bool}
    (hκ : ∀ a b, G.Adj a b → κ a ≠ κ b) : (JJ κ).card ≤ (Vs G v0).ncard := by
  rw [← bip_card v0]
  exact Set.ncard_le_ncard (bip_sub hG v0 hκ) Vs_finite

theorem walk_par {V : Type*} {G : SimpleGraph V} {κ : V → Bool}
    (hκ : ∀ a b, G.Adj a b → κ a ≠ κ b) {x y : V} (w : G.Walk x y) :
    (w.length + (if κ x then 1 else 0) + (if κ y then 1 else 0)) % 2 = 0 := by
  induction w with
  | nil => simp only [SimpleGraph.Walk.length_nil]; split_ifs <;> simp
  | cons e p ih =>
    have := hκ _ _ e
    rw [SimpleGraph.Walk.length_cons]
    rename_i a b c
    revert this ih
    cases κ a <;> cases κ b <;> simp <;> omega

theorem bip_gt {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (v0 : V) {κ : V → Bool}
    (hκ : ∀ a b, G.Adj a b → κ a ≠ κ b) {u v : V} (huv : κ u ≠ κ v) (hn : ¬ G.Adj u v) :
    (JJ κ).card < (Vs G v0).ncard := by
  rw [← bip_card v0]
  apply Set.ncard_lt_ncard _ Vs_finite
  refine ⟨bip_sub hG v0 hκ, fun hsub => ?_⟩
  have par : ∀ w, (G.dist u w + (if κ u then 1 else 0) + (if κ w then 1 else 0)) % 2 = 0 := by
    intro w
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w
    rw [← hp]; exact walk_par hκ p
  have hd : IsV G (fun w => (G.dist u w : ℤ)) := by
    apply isV_of_all hG
    intro a b e
    have h1 : G.dist u b ≤ G.dist u a + 1 := by
      have := hG.dist_triangle (u := u) (v := a) (w := b)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 e] at this; exact this
    have h2 : G.dist u a ≤ G.dist u b + 1 := by
      have := hG.dist_triangle (u := u) (v := b) (w := a)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 e.symm] at this; exact this
    have p1 := par a
    have p2 := par b
    have := hκ _ _ e
    revert p1 p2 this
    cases κ a <;> cases κ b <;> cases κ u <;> simp <;> omega
  obtain ⟨S, hS, he⟩ := hsub (nrm v0 hd)
  have e1 := congrFun he u
  have e2 := congrFun he v
  simp only [SimpleGraph.dist_self] at e1 e2
  have r1 := fS_range κ S u
  have r2 := fS_range κ S v
  have h1 : G.dist u v ≠ 1 := fun h => hn (SimpleGraph.dist_eq_one_iff_adj.1 h)
  have p := par v
  have hodd : G.dist u v % 2 = 1 := by
    revert p huv
    cases κ u <;> cases κ v <;> simp <;> omega
  push_cast at e1
  omega

theorem bip_le {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (v0 : V) {κ : V → Bool}
    (hκ : ∀ a b, G.Adj a b ↔ κ a ≠ κ b) : (Vs G v0).ncard ≤ (JJ κ).card := by
  classical
  rw [← bip_card v0]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  intro f hf
  have par : ∀ x y, (f x + (if κ x then 1 else 0)) % 2 = (f y + (if κ y then 1 else 0)) % 2 := by
    apply const_of_tight hf.1.2 (fun x => (f x + (if κ x then 1 else 0)) % 2)
    intro u v e t
    have := (hκ _ _).1 e
    revert this
    cases κ u <;> cases κ v <;> simp <;> omega
  have tt : ∀ a b, κ a ≠ κ b → f a - f b = 1 ∨ f b - f a = 1 := by
    intro a b h
    have e := (hκ _ _).2 h
    have h1 := hf.1.1 a b e
    have h2 := hf.1.1 b a e.symm
    have h3 := par a b
    revert h h3
    cases κ a <;> cases κ b <;> simp <;> omega
  haveI := hG.nonempty
  obtain ⟨s, hs⟩ := Finite.exists_min f
  let S : Finset V := Finset.univ.filter (fun w => f w = f s)
  have hsS : s ∈ S := by simp [S]
  have other : ∀ w, κ w ≠ κ s → f w = f s + 1 := by
    intro w hw
    have := tt w s hw
    have := hs w
    omega
  have hSJ : S ∈ JJ κ := by
    rw [mem_JJ]
    refine ⟨s, hsS, fun w hw => ?_⟩
    have hw : f w = f s := by simpa [S] using hw
    by_contra h
    have := other w h
    omega
  obtain ⟨s', hs', c1, c2⟩ := fS_same hSJ
  have hss : κ s' = κ s := by
    have hw : f s' = f s := by simpa [S] using hs'
    by_contra h
    have := other s' h
    omega
  rw [hss] at c1 c2
  have hfw : ∀ w, f w = fS κ S w + f s := by
    intro w
    by_cases hw : κ w = κ s
    · rw [c1 w hw]
      by_cases hwS : w ∈ S
      · have : f w = f s := by simpa [S] using hwS
        simp only [hwS, if_true]; omega
      · have h1 : f w ≠ f s := by simpa [S] using hwS
        obtain ⟨z, hz⟩ := hG.preconnected.exists_adj_of_nontrivial s
        have hz := (hκ _ _).1 hz
        have h2 := other z hz.symm
        have h3 := tt w z (by rw [hw]; exact hz)
        have h4 := hs w
        simp only [hwS, if_false]; omega
    · rw [c2 w hw, other w hw]; omega
  refine ⟨S, hSJ, ?_⟩
  funext w
  have h1 := hfw w
  have h2 := hfw v0
  have h3 := hf.2
  try simp only
  omega

theorem match_bdd {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove {m : ℕ | ∃ E : Finset (Sym2 V), Matching G E ∧ E.card = m} := by
  classical
  refine ⟨Fintype.card (Sym2 V), ?_⟩
  rintro _ ⟨E, _, rfl⟩
  exact Finset.card_le_univ E

theorem match_ex {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ l h : Fin (matchingNumber G) → V, OM G l h := by
  classical
  have hm : matchingNumber G ∈ {m : ℕ | ∃ E : Finset (Sym2 V), Matching G E ∧ E.card = m} :=
    Nat.sSup_mem ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩ (match_bdd G)
  obtain ⟨E, ⟨h1, h2⟩, h3⟩ := hm
  let e := (E.equivFinOfCardEq h3).symm
  have hx : ∀ s : Sym2 V, ∃ a b, s = s(a, b) := by
    intro s
    induction s using Sym2.ind with
    | _ a b => exact ⟨a, b, rfl⟩
  choose x y hxy using hx
  have hd : ∀ i j, ∀ v, v ∈ (e i).1 → v ∈ (e j).1 → i = j := by
    intro i j v hi hj
    by_contra hne
    exact h2 _ (e i).2 _ (e j).2 (fun h => hne (e.injective (Subtype.ext h))) v hi hj
  have hxm : ∀ s : Sym2 V, x s ∈ s := by
    intro s
    have : x s ∈ s(x s, y s) := by simp
    rwa [← hxy s] at this
  have hym : ∀ s : Sym2 V, y s ∈ s := by
    intro s
    have : y s ∈ s(x s, y s) := by simp
    rwa [← hxy s] at this
  have ha : ∀ i, G.Adj (x (e i).1) (y (e i).1) := by
    intro i
    have := h1 _ (e i).2
    rw [hxy (e i).1, SimpleGraph.mem_edgeSet] at this
    exact this
  refine ⟨fun i => x (e i).1, fun i => y (e i).1, ?_, ?_, ?_, ha⟩
  · intro i j hij
    have hij : x (e i).1 = x (e j).1 := hij
    exact hd i j _ (hxm _) (hij ▸ hxm _)
  · intro i j hij
    have hij : y (e i).1 = y (e j).1 := hij
    exact hd i j _ (hym _) (hij ▸ hym _)
  · intro i j hij
    have hij : x (e i).1 = y (e j).1 := hij
    have := hd i j _ (hxm _) (hij ▸ hym _)
    subst this
    exact (ha i).ne hij

theorem match_noBig {V : Type*} [Fintype V] (G : SimpleGraph V) : NoBig G (Fin (matchingNumber G)) := by
  classical
  intro l h hO
  have hinj : Function.Injective (fun o => s(l o, h o)) := by
    intro a b hab
    rcases Sym2.eq_iff.1 hab with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hO.li h1
    · exact (hO.lh _ _ h1).elim
  have : (matchingNumber G + 1) ∈ {m : ℕ | ∃ E : Finset (Sym2 V), Matching G E ∧ E.card = m} := by
    refine ⟨Finset.univ.image (fun o => s(l o, h o)), ⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 he
      exact hO.adj o
    · intro e he f hf hne v hv hv'
      obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨o', _, rfl⟩ := Finset.mem_image.1 hf
      have hoo : o ≠ o' := by rintro rfl; exact hne rfl
      rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hv' with h' | h'
      · exact hoo (hO.li h')
      · exact hO.lh _ _ h'
      · exact hO.lh _ _ h'.symm
      · exact hoo (hO.hi h')
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  have := le_csSup (match_bdd G) this
  change matchingNumber G + 1 ≤ matchingNumber G at this
  omega

open Classical in
theorem sum_dec {V ι : Type*} [Fintype V] [Fintype ι] {G : SimpleGraph V} {l h : ι → V} (hO : OM G l h) (F : V → ℕ) :
    ∑ v, F v = ∑ i, F (l i) + ∑ i, F (h i) + ∑ v ∈ Finset.univ.filter (Unc l h), F v := by
  have hu : (Finset.univ : Finset V) = (Finset.univ.image l ∪ Finset.univ.image h) ∪ Finset.univ.filter (Unc l h) := by
    ext v
    rcases cov l h v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hv
    · simp
    · simp
    · simp [hv]
  rw [hu, Finset.sum_union, Finset.sum_union, Finset.sum_image (fun a _ b _ e => hO.li e),
    Finset.sum_image (fun a _ b _ e => hO.hi e), ← hu]
  · rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, _, h3⟩ := Finset.mem_image.1 h2
    exact hO.lh _ _ h3.symm
  · rw [Finset.disjoint_left]
    intro v h1 h2
    have h2 := (Finset.mem_filter.1 h2).2
    rcases Finset.mem_union.1 h1 with h1 | h1
    · obtain ⟨i, _, h3⟩ := Finset.mem_image.1 h1
      exact h2.1 i h3
    · obtain ⟨i, _, h3⟩ := Finset.mem_image.1 h1
      exact h2.2 i h3

theorem iso_of {V : Type*} [Fintype V] {G : SimpleGraph V} {κ : V → Bool} {a b : ℕ}
    (hκ : ∀ a b, G.Adj a b ↔ κ a ≠ κ b) (ha : (Finset.univ.filter (fun v => κ v = true)).card = a)
    (hb : (Finset.univ.filter (fun v => κ v = false)).card = b) :
    Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  classical
  have ea : Fin a ≃ {v // κ v = true} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact ha)).symm
  have eb : Fin b ≃ {v // ¬ κ v = true} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype, ← hb]; congr 1; ext v; simp)).symm
  let e : Fin a ⊕ Fin b ≃ V := (Equiv.sumCongr ea eb).trans (Equiv.sumCompl _)
  have e1 : ∀ i, κ (e (Sum.inl i)) = true := fun i => (ea i).2
  have e2 : ∀ i, κ (e (Sum.inr i)) = false := fun i => Bool.eq_false_of_not_eq_true (eb i).2
  refine ⟨SimpleGraph.Iso.symm ⟨e, ?_⟩⟩
  intro x y
  rw [hκ]
  rcases x with i | i <;> rcases y with j | j <;> simp [e1, e2]

theorem of_iso {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : ℕ}
    (φ : G ≃g completeBipartiteGraph (Fin a) (Fin b)) :
    ∃ κ : V → Bool, (∀ a b, G.Adj a b ↔ κ a ≠ κ b) ∧ (Finset.univ.filter (fun v => κ v = true)).card = a ∧
      (Finset.univ.filter (fun v => κ v = false)).card = b := by
  classical
  refine ⟨fun v => (φ v).isLeft, ?_, ?_, ?_⟩
  · intro x y
    rw [← φ.map_adj_iff]
    show _ ↔ (φ x).isLeft ≠ (φ y).isLeft
    generalize φ x = p
    generalize φ y = q
    rcases p with i | i <;> rcases q with j | j <;> simp
  · have : Finset.univ.filter (fun v => (φ v).isLeft = true) = Finset.univ.image (fun i : Fin a => φ.symm (Sum.inl i)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hv
        obtain ⟨i, hi⟩ := Sum.isLeft_iff.1 hv
        exact ⟨i, by rw [← hi]; simp⟩
      · rintro ⟨i, rfl⟩; simp
    rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j hij
    exact Sum.inl_injective (φ.symm.injective hij)
  · have : Finset.univ.filter (fun v => (φ v).isLeft = false) = Finset.univ.image (fun i : Fin b => φ.symm (Sum.inr i)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hv
        obtain ⟨i, hi⟩ := Sum.isRight_iff.1 (Sum.isLeft_eq_false.1 hv)
        exact ⟨i, by rw [← hi]; simp⟩
      · rintro ⟨i, rfl⟩; simp
    rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j hij
    exact Sum.inr_injective (φ.symm.injective hij)

open Classical in
theorem lower {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (v0 : V) :
    2 ^ (Fintype.card V - matchingNumber G) + 2 ^ matchingNumber G < (Vs G v0).ncard + 2 ∨
    ∃ κ : V → Bool, (∀ a b, G.Adj a b → κ a ≠ κ b) ∧
      (Finset.univ.filter (fun v => κ v = true)).card = matchingNumber G ∧
      (Finset.univ.filter (fun v => κ v = false)).card = Fintype.card V - matchingNumber G := by
  have hN := match_noBig G
  have hE := match_ex G
  generalize matchingNumber G = m at hN hE ⊢
  obtain ⟨l, h, hO⟩ := hE
  have hT := total hG hN v0 hO
  have hn := sum_dec hO (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hn hT
  set r := (Finset.univ.filter (Unc l h)).card
  have hnm : Fintype.card V - m = m + r := by omega
  have hp : 2 ^ m * (2 ^ r + 1) = 2 ^ (Fintype.card V - m) + 2 ^ m := by rw [hnm, pow_add]; ring
  rw [hp] at hT
  by_cases hB : G.Colorable 2
  · obtain ⟨C⟩ := hB
    let κ : V → Bool := fun v => decide (C v = 0)
    have hκ : ∀ a b, G.Adj a b → κ a ≠ κ b := by
      intro a b e h
      have h1 := C.valid e
      have h : (C a = 0 ↔ C b = 0) := by simpa [κ] using h
      apply h1
      have := (C a).2
      have := (C b).2
      rw [Fin.ext_iff, Fin.ext_iff] at h
      apply Fin.ext
      simp only [Fin.val_zero] at h
      omega
    by_cases hb : ∃ u v, Unc l h u ∧ Unc l h v ∧ κ u ≠ κ v
    · left
      obtain ⟨u, v, hu, hv, huv⟩ := hb
      have : ∀ σ, ¬ Strong G l h σ := by
        intro σ hs
        exact no_strong hG hN (o_OM hO σ) hκ ((o_Unc σ u).2 hu) ((o_Unc σ v).2 hv) huv hs
      have h0 := fun s : Finset (Fin m → Bool) => Finset.filter_eq_empty_iff.2 (fun σ (_ : σ ∈ s) => this σ)
      first
        | rw [h0, Finset.card_empty] at hT
        | simp only [this, Finset.filter_false, Finset.card_empty] at hT
        | simp [this] at hT
      omega
    · right
      push Not at hb
      have main : ∀ κ : V → Bool, (∀ a b, G.Adj a b → κ a ≠ κ b) → (∀ u, Unc l h u → κ u = false) →
        ∃ κ : V → Bool, (∀ a b, G.Adj a b → κ a ≠ κ b) ∧
          (Finset.univ.filter (fun v => κ v = true)).card = m ∧
          (Finset.univ.filter (fun v => κ v = false)).card = Fintype.card V - m := by
        intro κ hκ hu
        have h1 : (Finset.univ.filter (fun v => κ v = true)).card = m := by
          rw [Finset.card_filter, sum_dec hO, ← Finset.sum_add_distrib]
          rw [Finset.sum_eq_zero (s := Finset.univ.filter (Unc l h))]
          · rw [Finset.sum_congr rfl (g := fun _ => 1)]
            · simp
            · intro i _
              have := hκ _ _ (hO.adj i)
              revert this
              cases κ (l i) <;> cases κ (h i) <;> simp
          · intro v hv
            simp [hu v (Finset.mem_filter.1 hv).2]
        refine ⟨κ, hκ, h1, ?_⟩
        have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (fun v => κ v = true)
        have h3 : Finset.univ.filter (fun v => ¬ κ v = true) = Finset.univ.filter (fun v => κ v = false) := by
          ext v; simp
        rw [h3, h1, Finset.card_univ] at h2
        omega
      by_cases hall : ∀ u, Unc l h u → κ u = false
      · exact main κ hκ hall
      · push Not at hall
        obtain ⟨u, hu, hu'⟩ := hall
        apply main (fun v => !κ v)
        · intro a b e h
          exact hκ a b e (by simpa using h)
        · intro w hw
          have := hb u w hu hw
          rw [← this]
          simpa using hu'
  · left
    have := strong_le hG hN v0 hO hB
    omega

theorem final {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    2^(Fintype.card V - matchingNumber G)+2^(matchingNumber G)-2 ≤ facetCount G ∧
    (2^(Fintype.card V - matchingNumber G)+2^(matchingNumber G)-2 = facetCount G ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin (matchingNumber G)) (Fin (Fintype.card V - matchingNumber G)))) := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨v0⟩ := hG.nonempty
  rw [facetCount_eq hG v0]
  have hL := lower hG v0
  have p1 := Nat.one_le_two_pow (n := Fintype.card V - matchingNumber G)
  have p2 := Nat.one_le_two_pow (n := matchingNumber G)
  refine ⟨?_, ?_, ?_⟩
  · rcases hL with h | ⟨κ, h1, h2, h3⟩
    · omega
    · have a := card_JJ κ
      have b := bip_ge hG v0 h1
      rw [h2, h3] at a
      omega
  · intro he
    rcases hL with h | ⟨κ, h1, h2, h3⟩
    · omega
    · have a := card_JJ κ
      rw [h2, h3] at a
      refine iso_of (κ := κ) (fun u v => ⟨h1 u v, fun huv => ?_⟩) h2 h3
      by_contra hc
      have b := bip_gt hG v0 h1 huv hc
      omega
  · rintro ⟨φ⟩
    obtain ⟨κ, h1, h2, h3⟩ := of_iso φ
    have a := card_JJ κ
    rw [h2, h3] at a
    have b := bip_ge hG v0 (fun a b => (h1 a b).1)
    have c := bip_le hG v0 h1
    omega

end Prove2MeBraunBrueggeMatching.Proof_sharp_matching_bound

open Prove2MeBraunBrueggeMatching.Proof_sharp_matching_bound

theorem Prove2MeBraunBrueggeMatching.sharp_matching_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (_hG : G.Connected)
    (_hn : 3 ≤ Fintype.card V) :
    let n := Fintype.card V
    let m := matchingNumber G
    let bound := 2^(n-m)+2^m-2
    bound ≤ facetCount G ∧ (bound = facetCount G ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin m) (Fin (n-m)))) := by
  exact final G _hG _hn
