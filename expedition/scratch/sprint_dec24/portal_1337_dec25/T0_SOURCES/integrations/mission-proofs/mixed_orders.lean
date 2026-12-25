-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosHajnalMixedOrdinalChromatic.Proof_mixed_orders.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosHajnalMixedOrdinalChromatic

open Prove2MeErdosHajnalMixedOrdinalChromatic

open scoped BigOperators

namespace Prove2MeErdosHajnalMixedOrdinalChromatic.Proof_mixed_orders

universe u
open Ordinal Cardinal

theorem type_le_map {A B : Type u} (r : A → A → Prop) (s : B → B → Prop) [IsWellOrder A r] [IsWellOrder B s]
    (f : A → B) (h : ∀ a a', r a a' → s (f a) (f a')) : type r ≤ type s :=
  type_le_iff'.2 ⟨RelEmbedding.ofMonotone f h⟩

noncomputable def sty {V : Type u} (r : V → V → Prop) [IsWellOrder V r] (S : Set V) : Ordinal.{u} :=
  type (Subrel r (· ∈ S))

theorem sty_mono {V : Type u} (r : V → V → Prop) [IsWellOrder V r] {S T : Set V} (h : S ⊆ T) :
    sty r S ≤ sty r T :=
  type_le_map _ _ (fun x => ⟨x.1, h x.2⟩) (fun _ _ h => h)

theorem sty_lt {V : Type u} (r : V → V → Prop) [IsWellOrder V r] (s : V) :
    sty r {x | r x s} < type r := by
  have : sty r {x | r x s} = typein r s := rfl
  rw [this]
  exact typein_lt_type r s

theorem exists_cofinal {V : Type u} (r : V → V → Prop) [IsWellOrder V r] :
    ∃ S : Set V, (∀ x, x ∈ S ∨ ∃ s ∈ S, r x s) ∧ sty r S ≤ (Cardinal.mk V).ord := by
  classical
  letI : LinearOrder V := linearOrderOfSTO r
  haveI : WellFoundedLT V := ⟨(inferInstance : IsWellOrder V r).wf⟩
  obtain ⟨S, h1, h2⟩ := Ordinal.exists_ord_cof_eq V
  refine ⟨S, fun x => ?_, ?_⟩
  · obtain ⟨s, hs, hx⟩ := h1 x
    rcases eq_or_lt_of_le hx with h | h
    · left; rwa [h]
    · right; exact ⟨s, hs, h⟩
  · have h3 : Order.cof V ≤ Cardinal.mk V := by
      have := Order.cof_le (s := (Set.univ : Set V)) (fun x => ⟨x, trivial, le_rfl⟩)
      simpa using this
    calc sty r S = (Order.cof V).ord := h2
      _ ≤ _ := ord_le_ord.2 h3

theorem MR (ρ : Cardinal.{u}) (α : Ordinal.{u}) : ∀ (V : Type u) (r : V → V → Prop) [IsWellOrder V r],
    type r = α → Cardinal.mk V ≤ ρ → ∃ p : V → ℕ, ∀ n, sty r (p ⁻¹' {n}) ≤ (ρ.ord)^(n+1) := by
  classical
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro V r _ hr hV
  obtain ⟨S, hS, hS2⟩ := exists_cofinal r
  have hex : ∀ x, ∃ s, x ∉ S → (s ∈ S ∧ r x s ∧ ∀ t ∈ S, r x t → ¬ r t s) := by
    intro x
    by_cases hx : x ∈ S
    · exact ⟨x, fun h => absurd hx h⟩
    · have hne : {s | s ∈ S ∧ r x s}.Nonempty := by
        rcases hS x with h | ⟨s, h1, h2⟩
        · exact absurd h hx
        · exact ⟨s, h1, h2⟩
      have wf := (inferInstance : IsWellOrder V r).wf
      obtain ⟨w, hw, hw2⟩ := wf.has_min _ hne
      exact ⟨w, fun _ => ⟨hw.1, hw.2, fun t ht hxt => hw2 _ ⟨ht, hxt⟩⟩⟩
  choose j hj using hex
  have hp : ∀ s : V, ∃ p : {x | r x s} → ℕ, ∀ n, sty (Subrel r (· ∈ {x | r x s})) (p ⁻¹' {n}) ≤ (ρ.ord)^(n+1) := by
    intro s
    exact ih _ (hr ▸ sty_lt r s) _ _ rfl ((mk_subtype_le _).trans hV)
  choose p hp using hp
  refine ⟨fun x => if h : x ∈ S then 0 else p (j x) ⟨x, (hj x h).2.1⟩ + 1, fun n => ?_⟩
  rcases n with _ | n
  · refine (sty_mono r (T := S) ?_).trans ?_
    · intro x hx
      by_contra h
      simp [h] at hx
    · simpa using hS2.trans (ord_le_ord.2 hV)
  · have key : ∀ s, ∃ f : {x // ∃ h : r x s, p s ⟨x, h⟩ = n} → ((ρ.ord)^(n+1)).ToType, ∀ a b, r a.1 b.1 → f a < f b := by
      intro s
      have h1 := hp s n
      rw [← type_toType ((ρ.ord)^(n+1))] at h1
      obtain ⟨e⟩ := type_le_iff'.1 h1
      refine ⟨fun a => e ⟨⟨a.1, a.2.1⟩, a.2.2⟩, fun a b hab => e.map_rel_iff.2 hab⟩
    choose f hf using key
    have hmem : ∀ x, x ∈ (fun x => if h : x ∈ S then 0 else p (j x) ⟨x, (hj x h).2.1⟩ + 1) ⁻¹' {n+1} →
      ∃ hS : x ∉ S, ∃ h : r x (j x), p (j x) ⟨x, h⟩ = n := by
      intro x hx
      by_cases h : x ∈ S
      · simp [h] at hx
      · refine ⟨h, (hj x h).2.1, ?_⟩
        simpa [h] using hx
    have h2 : sty r ((fun x => if h : x ∈ S then 0 else p (j x) ⟨x, (hj x h).2.1⟩ + 1) ⁻¹' {n+1})
        ≤ (ρ.ord)^(n+1) * sty r S := by
      conv_rhs => rw [← type_toType ((ρ.ord)^(n+1))]
      unfold sty
      rw [← type_prod_lex]
      refine type_le_map _ _ (fun x => (⟨j x.1, (hj x.1 (hmem _ x.2).1).1⟩, f (j x.1) ⟨x.1, (hmem _ x.2).2⟩)) ?_
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab : r a b := hab
      obtain ⟨ha1, ha2⟩ := hmem _ ha
      obtain ⟨hb1, hb2⟩ := hmem _ hb
      have h3 := (hj a ha1).2.2 (j b) (hj b hb1).1 (_root_.trans hab (hj b hb1).2.1)
      rcases trichotomous_of r (j a) (j b) with h | h | h
      · exact Prod.Lex.left _ _ h
      · rw [Prod.lex_def]
        right
        refine ⟨Subtype.ext h, ?_⟩
        have : ∀ (s t) (hst : s = t) (h1) (h2), f s ⟨a, h1⟩ < f t ⟨b, h2⟩ := by
          rintro s t rfl h1 h2
          exact hf s _ _ hab
        exact this _ _ h _ _
      · exact absurd h h3
    refine h2.trans ?_
    rw [pow_succ (ρ.ord) (n+1)]
    exact mul_le_mul_right (hS2.trans (ord_le_ord.2 hV)) _

def Ind (μ : Cardinal.{u}) (τ : Ordinal.{u}) : Prop :=
  ∀ (V : Type u) (r : V → V → Prop) [IsWellOrder V r], type r = τ → ∀ (I : Type u), Cardinal.mk I ≤ μ →
    ∀ p : V → I, ∃ i, τ ≤ sty r (p ⁻¹' {i})

theorem Ind_mul {μ : Cardinal.{u}} {b δ : Ordinal.{u}} (h : Ind μ (b * δ)) (D : Type u) (s : D → D → Prop)
    [IsWellOrder D s] (hs : type s = δ) (I : Type u) (hI : Cardinal.mk I ≤ μ) (q : D → I) :
    ∃ i, b * δ ≤ b * sty s (q ⁻¹' {i}) := by
  obtain ⟨i, hi⟩ := h (D × b.ToType) (Prod.Lex s (· < ·)) (by rw [type_prod_lex, hs, type_toType]) I hI
    (fun x => q x.1)
  refine ⟨i, hi.trans ?_⟩
  conv_rhs => rw [← type_toType b]
  unfold sty
  rw [← type_prod_lex]
  refine type_le_map _ _ (fun x => (⟨x.1.1, x.2⟩, x.1.2)) ?_
  rintro ⟨⟨a, a'⟩, ha⟩ ⟨⟨b, b'⟩, hb⟩ hab
  have hab : Prod.Lex s (· < ·) (a, a') (b, b') := hab
  rw [Prod.lex_def] at hab ⊢
  rcases hab with h | ⟨h, h'⟩
  · left; exact h
  · right; exact ⟨Subtype.ext h, h'⟩

theorem Ind_add {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {a b : Ordinal.{u}} (h : Ind μ (a + b)) :
    a + b ≤ a ∨ a + b ≤ b := by
  obtain ⟨⟨i⟩, hi⟩ := h (a.ToType ⊕ b.ToType) (Sum.Lex (· < ·) (· < ·)) (by rw [type_sum_lex, type_toType, type_toType])
    (ULift.{u} Bool) (le_trans (by simpa using (Cardinal.nat_lt_aleph0 2).le) hμ) (fun x => ⟨x.isLeft⟩)
  cases i
  · right
    refine hi.trans ?_
    conv_rhs => rw [← type_toType b]
    have hx : ∀ x : ((fun x : a.ToType ⊕ b.ToType => (⟨x.isLeft⟩ : ULift.{u} Bool)) ⁻¹' {⟨false⟩}), ∃ y, x.1 = Sum.inr y := by
      rintro ⟨x | x, hx⟩
      · simp at hx
      · exact ⟨x, rfl⟩
    choose f hf using hx
    refine type_le_map _ _ f ?_
    intro x y hxy
    have hxy : Sum.Lex (· < ·) (· < ·) x.1 y.1 := hxy
    rw [hf, hf] at hxy
    simpa using hxy
  · left
    refine hi.trans ?_
    conv_rhs => rw [← type_toType a]
    have hx : ∀ x : ((fun x : a.ToType ⊕ b.ToType => (⟨x.isLeft⟩ : ULift.{u} Bool)) ⁻¹' {⟨true⟩}), ∃ y, x.1 = Sum.inl y := by
      rintro ⟨x | x, hx⟩
      · exact ⟨x, rfl⟩
      · simp at hx
    choose f hf using hx
    refine type_le_map _ _ f ?_
    intro x y hxy
    have hxy : Sum.Lex (· < ·) (· < ·) x.1 y.1 := hxy
    rw [hf, hf] at hxy
    simpa using hxy

theorem lemA {μ ρ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hρ : ℵ₀ ≤ ρ) {b δ : Ordinal.{u}} (hb : b ≠ 0) (hδ : δ ≠ 0)
    (h : Ind μ (b * δ)) (hc : δ.card ≤ ρ) :
    ∃ (e : ℕ) (ε : Ordinal.{u}), ε < ρ.ord ∧ ε ≠ 0 ∧ b * δ = b * ρ.ord ^ e * ε := by
  classical
  have hb0 : 0 < b := pos_iff_ne_zero.2 hb
  have hρ1 : 1 < ρ.ord := by
    refine lt_of_lt_of_le one_lt_omega0 ?_
    rw [← ord_aleph0]; exact ord_le_ord.2 hρ
  have hρ0 : 0 < ρ.ord := zero_lt_one.trans hρ1
  obtain ⟨p, hp⟩ := MR ρ δ δ.ToType (· < ·) (type_toType _) (by simpa using hc)
  obtain ⟨⟨n⟩, hn⟩ := Ind_mul h δ.ToType (· < ·) (type_toType _) (ULift.{u} ℕ) (by simpa using hμ) (fun x => ⟨p x⟩)
  have hn2 : b * δ ≤ b * ρ.ord ^ (n+1) := by
    refine hn.trans (mul_le_mul_right ((sty_mono _ ?_).trans (hp n)) _)
    intro x hx
    simpa using hx
  have hn3 : δ ≤ ρ.ord ^ (n+1) := by
    by_contra hh
    exact absurd hn2 (not_le.2 (mul_lt_mul_of_pos_left (not_le.1 hh) hb0))
  have hpos : ∀ k : ℕ, 0 < ρ.ord ^ k := fun k => pow_pos hρ0 k
  have hex : ∃ k : ℕ, δ < ρ.ord ^ (k+1) := by
    refine ⟨n+1, hn3.trans_lt ?_⟩
    rw [pow_succ _ (n+1)]
    simpa using mul_lt_mul_of_pos_left hρ1 (hpos (n+1))
  have hk1 := Nat.find_spec hex
  have hk2 : ρ.ord ^ (Nat.find hex) ≤ δ := by
    rcases hh : Nat.find hex with _ | k
    · simpa using Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hδ)
    · exact not_lt.1 (Nat.find_min hex (m := k) (by omega))
  set k := Nat.find hex
  have hdm := Ordinal.div_add_mod δ (ρ.ord ^ k)
  have hmod : δ % ρ.ord ^ k < ρ.ord ^ k := Ordinal.mod_lt _ (hpos k).ne'
  have heq : b * δ = b * ρ.ord ^ k * (δ / ρ.ord ^ k) := by
    have h4 : b * δ = b * ρ.ord ^ k * (δ / ρ.ord ^ k) + b * (δ % ρ.ord ^ k) := by
      conv_lhs => rw [← hdm]
      rw [mul_add, mul_assoc]
    have h5 := h
    rw [h4] at h5
    rcases Ind_add hμ h5 with h6 | h6
    · rw [← h4] at h6
      refine le_antisymm h6 ?_
      conv_rhs => rw [h4]
      exact le_self_add
    · rw [← h4] at h6
      exact absurd h6 (not_le.2 (mul_lt_mul_of_pos_left (hmod.trans_le hk2) hb0))
  refine ⟨k, δ / ρ.ord ^ k, ?_, ?_, heq⟩
  · rw [Ordinal.div_lt (hpos k).ne', ← pow_succ]; exact hk1
  · intro h0
    rw [h0, mul_zero] at heq
    exact (mul_pos hb0 (pos_iff_ne_zero.2 hδ)).ne' heq

theorem card_pow_le {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) (e : ℕ) : (l.ord ^ e).card ≤ l := by
  induction e with
  | zero => simpa using one_le_aleph0.trans hl
  | succ e ih => rw [pow_succ, card_mul, card_ord]; exact mul_le_of_le hl ih le_rfl

theorem form {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {τ : Ordinal.{u}} (hτ : τ.card = Order.succ (Order.succ μ))
    (h : Ind μ τ) : ∃ d e : ℕ, 1 ≤ d ∧ τ = (Order.succ (Order.succ μ)).ord ^ d * (Order.succ μ).ord ^ e := by
  have hl : ℵ₀ ≤ Order.succ μ := hμ.trans (Order.le_succ _)
  have hk : ℵ₀ ≤ Order.succ (Order.succ μ) := hl.trans (Order.le_succ _)
  have ht0 : τ ≠ 0 := by
    rintro rfl
    rw [card_zero] at hτ
    rw [← hτ] at hk
    exact absurd hk (not_le.2 aleph0_pos)
  obtain ⟨d, δ, h1, h2, h3⟩ := lemA (b := 1) hμ hk one_ne_zero ht0 (by simpa using h) hτ.le
  simp only [one_mul] at h3
  have hd0 : (Order.succ (Order.succ μ)).ord ^ d ≠ 0 := by
    intro h; rw [h, zero_mul] at h3; exact ht0 h3
  obtain ⟨e, ε, h4, h5, h6⟩ := lemA (δ := δ) hμ hl hd0 h2 (h3 ▸ h) (Order.lt_succ_iff.1 (lt_ord.1 h1))
  have h7 : τ = (Order.succ (Order.succ μ)).ord ^ d * (Order.succ μ).ord ^ e := by
    rw [← h3] at h6
    have h8 : Ind μ ((Order.succ (Order.succ μ)).ord ^ d * (Order.succ μ).ord ^ e * ε) := h6 ▸ h
    obtain ⟨i, hi⟩ := Ind_mul h8 ε.ToType (· < ·) (type_toType _) ε.ToType
      (by simpa using Order.lt_succ_iff.1 (lt_ord.1 h4)) id
    refine le_antisymm ?_ ?_
    · rw [h6]
      refine hi.trans ?_
      conv_rhs => rw [← mul_one ((Order.succ (Order.succ μ)).ord ^ d * (Order.succ μ).ord ^ e)]
      refine mul_le_mul_right ?_ _
      have : sty (V := ε.ToType) (· < ·) (id ⁻¹' {i}) ≤ type (emptyRelation : PUnit.{u+1} → PUnit.{u+1} → Prop) := by
        refine type_le_map _ _ (fun _ => PUnit.unit) ?_
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        have hab : a < b := hab
        simp at ha hb
        subst ha hb
        exact absurd hab (lt_irrefl _)
      simpa using this
    · rw [h6]
      conv_lhs => rw [← mul_one ((Order.succ (Order.succ μ)).ord ^ d * (Order.succ μ).ord ^ e)]
      exact mul_le_mul_right (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h5)) _
  refine ⟨d, e, ?_, h7⟩
  by_contra hd
  have hd : d = 0 := by omega
  subst hd
  have h9 := card_pow_le hl e
  rw [pow_zero, one_mul] at h7
  rw [← h7, hτ] at h9
  exact absurd h9 (not_le.2 (Order.lt_succ _))


def ColOn {V : Type u} (G : SimpleGraph V) (S : Set V) (c : Cardinal.{u}) : Prop :=
  ∃ f : V → c.ord.ToType, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v

theorem ColOn.of {V : Type u} {G : SimpleGraph V} {S : Set V} {c : Cardinal.{u}} {I : Type u}
    (hI : Cardinal.mk I ≤ c) (f : V → I) (h : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v) : ColOn G S c := by
  have : Cardinal.mk I ≤ Cardinal.mk c.ord.ToType := by simpa using hI
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 this
  exact ⟨fun x => e (f x), fun u hu v hv huv h' => h u hu v hv huv (e.injective h')⟩

theorem ColOn.map {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V} {T : Set W} {c : Cardinal.{u}}
    (h : ColOn H T c) (φ : V → W) (h1 : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj (φ x) (φ y)) (h2 : ∀ x ∈ S, φ x ∈ T) :
    ColOn G S c := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun x => f (φ x), fun u hu v hv huv => hf _ (h2 u hu) _ (h2 v hv) (h1 u hu v hv huv)⟩

theorem ColOn.union {V : Type u} {G : SimpleGraph V} {S T : Set V} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (h : ColOn G S c) (h' : ColOn G T c) : ColOn G (S ∪ T) c := by
  classical
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ColOn.of (I := c.ord.ToType ⊕ c.ord.ToType) ?_ (fun x => if x ∈ S then Sum.inl (f x) else Sum.inr (g x)) ?_
  · simp [Cardinal.add_eq_self hc]
  · intro u hu v hv huv
    by_cases h1 : u ∈ S <;> by_cases h2 : v ∈ S
    · simpa [h1, h2] using hf u h1 v h2 huv
    · simp [h1, h2]
    · simp [h1, h2]
    · simpa [h1, h2] using hg u (hu.resolve_left h1) v (hv.resolve_left h2) huv

theorem colorable_iff {V : Type u} (G : SimpleGraph V) (c : Cardinal.{u}) : Colorable G c ↔ ColOn G Set.univ c := by
  simp [Colorable, ColOn]

theorem exact_iff {V : Type u} (G : SimpleGraph V) (μ : Cardinal.{u}) : ExactColor G (Order.succ μ) ↔
    ColOn G Set.univ (Order.succ μ) ∧ ¬ ColOn G Set.univ μ := by
  unfold ExactColor
  simp only [colorable_iff]
  refine and_congr Iff.rfl ⟨fun h => h μ (Order.lt_succ _), fun h d hd h' => h ?_⟩
  obtain ⟨f, hf⟩ := h'
  exact ColOn.of (by simpa using Order.lt_succ_iff.1 hd) f hf

theorem induce_iff {V : Type u} (G : SimpleGraph V) (S : Set V) (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) :
    Colorable (G.induce S) c ↔ ColOn G S c := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    have hne : Nonempty c.ord.ToType := by
      rw [← Cardinal.mk_ne_zero_iff]
      simpa using (aleph0_pos.trans_le hc).ne'
    refine ⟨fun x => if h : x ∈ S then f ⟨x, h⟩ else Classical.arbitrary _, fun u hu v hv huv => ?_⟩
    simpa [hu, hv] using hf ⟨u, hu⟩ ⟨v, hv⟩ huv
  · rintro ⟨f, hf⟩
    exact ⟨fun x => f x.1, fun u v huv => hf _ u.2 _ v.2 huv⟩

noncomputable def vv {ρ : Cardinal.{u}} (z : ρ.ord.ToType) : Ordinal.{u} :=
  typein ((· < ·) : ρ.ord.ToType → ρ.ord.ToType → Prop) z

theorem vv_lt {ρ : Cardinal.{u}} (z : ρ.ord.ToType) : vv z < ρ.ord := by
  have := typein_lt_type ((· < ·) : ρ.ord.ToType → ρ.ord.ToType → Prop) z
  rwa [type_toType] at this

theorem vv_surj {ρ : Cardinal.{u}} {γ : Ordinal.{u}} (h : γ < ρ.ord) : ∃ z : ρ.ord.ToType, vv z = γ :=
  typein_surj ((· < ·) : ρ.ord.ToType → ρ.ord.ToType → Prop) (by rwa [type_toType])

theorem vv_lt_iff {ρ : Cardinal.{u}} {a b : ρ.ord.ToType} : vv a < vv b ↔ a < b :=
  typein_lt_typein ((· < ·) : ρ.ord.ToType → ρ.ord.ToType → Prop)

theorem succ_lt_ord {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) {γ : Ordinal.{u}} (h : γ < ρ.ord) : γ + 1 < ρ.ord := by
  simpa using (isSuccLimit_ord hρ).succ_lt h

theorem card_vv_le {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) {γ : Ordinal.{u}} (h : γ < ρ.ord) :
    Cardinal.mk {z : ρ.ord.ToType | vv z ≤ γ} < ρ := by
  obtain ⟨w, hw⟩ := vv_surj (succ_lt_ord hρ h)
  refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (t := Set.Iio w) ?_) (Cardinal.mk_Iio_toType_ord_lt w)
  intro z hz
  have hz : vv z ≤ γ := hz
  refine vv_lt_iff.1 ?_
  rw [hw]
  exact Order.lt_add_one_iff.2 hz

theorem unb_of_card {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) {A : Set ρ.ord.ToType} (hA : ρ ≤ Cardinal.mk A)
    {γ : Ordinal.{u}} (h : γ < ρ.ord) : ∃ z ∈ A, γ < vv z := by
  by_contra hh
  push Not at hh
  exact absurd (hA.trans (Cardinal.mk_le_mk_of_subset (t := {z | vv z ≤ γ}) hh)) (not_le.2 (card_vv_le hρ h))

theorem type_of_unb {ρ : Cardinal.{u}} (hρ : ρ.IsRegular) {A : Set ρ.ord.ToType}
    (hA : ∀ γ < ρ.ord, ∃ z ∈ A, γ < vv z) : ρ.ord ≤ sty (V := ρ.ord.ToType) (· < ·) A := by
  rw [ord_le]
  have : (sty (V := ρ.ord.ToType) (· < ·) A).card = Cardinal.mk A := rfl
  rw [this]
  by_contra hh
  obtain ⟨z, hz, hz2⟩ := hA (⨆ z : A, vv z.1) (iSup_lt_of_lt_cof (by rw [hρ.cof_ord]; exact not_le.1 hh) (fun z => vv_lt _))
  exact absurd (Ordinal.le_iSup (fun z : A => vv z.1) ⟨z, hz⟩) (not_le.2 hz2)

theorem pigeon {ρ μ : Cardinal.{u}} (hρ : ρ.IsRegular) (h : μ < ρ) (f : ρ.ord.ToType → μ.ord.ToType) :
    ∃ i, ρ ≤ Cardinal.mk (f ⁻¹' {i}) :=
  infinite_pigeonhole_card f ρ (by simp) hρ.aleph0_le (by rw [hρ.cof_ord]; simpa using h)

theorem sty_fib {ρ : Cardinal.{u}} (hρ : ρ.IsRegular) {U : Type u} (r : U → U → Prop) [IsWellOrder U r]
    (S : Set (U × ρ.ord.ToType)) (hS : sty (Prod.Lex r ((· < ·) : ρ.ord.ToType → ρ.ord.ToType → Prop)) S < type (Prod.Lex r ((· < ·) : ρ.ord.ToType → _ → Prop))) :
    sty r {u | ∀ γ < ρ.ord, ∃ z, (u, z) ∈ S ∧ γ < vv z} < type r := by
  by_contra hh
  have hh := not_lt.1 hh
  refine absurd hS (not_lt.2 ?_)
  rw [type_prod_lex]
  refine (mul_le_mul_right hh _).trans ?_
  have key : ∀ u : {u | ∀ γ < ρ.ord, ∃ z, (u, z) ∈ S ∧ γ < vv z}, ∃ f : ρ.ord.ToType → ρ.ord.ToType,
      (∀ z, (u.1, f z) ∈ S) ∧ ∀ a b, a < b → f a < f b := by
    rintro ⟨u, hu⟩
    have h1 := (type_toType ρ.ord).trans_le (type_of_unb hρ (A := {z | (u, z) ∈ S}) hu)
    obtain ⟨e⟩ := type_le_iff'.1 h1
    exact ⟨fun z => (e z).1, fun z => (e z).2, fun a b hab => e.map_rel_iff.2 hab⟩
  choose f hf1 hf2 using key
  have h0 : ρ.ord * sty r {u | ∀ γ < ρ.ord, ∃ z, (u, z) ∈ S ∧ γ < vv z} =
      type (Prod.Lex (Subrel r (· ∈ {u | ∀ γ < ρ.ord, ∃ z, (u, z) ∈ S ∧ γ < vv z}))
        ((· < ·) : ρ.ord.ToType → ρ.ord.ToType → Prop)) := by
    rw [type_prod_lex, type_toType]; rfl
  rw [type_toType, h0]
  refine type_le_map _ _ (fun x => (⟨(x.1.1, f x.1 x.2), hf1 _ _⟩ : {x // x ∈ S})) ?_
  rintro ⟨a, a'⟩ ⟨b, b'⟩ hab
  rw [Prod.lex_def] at hab
  show Prod.Lex r (· < ·) (a.1, f a a') (b.1, f b b')
  rw [Prod.lex_def]
  rcases hab with h | ⟨h, h'⟩
  · left; exact h
  · right
    have h : a = b := h
    subst h
    exact ⟨rfl, hf2 _ _ _ h'⟩

structure Good (ρ lam μ : Cardinal.{u}) {U : Type u} (r : U → U → Prop) [IsWellOrder U r] (H : SimpleGraph U)
    (m : U → Ordinal.{u}) : Prop where
  m_lt : ∀ u, m u < ρ.ord
  sub : ∀ ξ < ρ.ord, Cardinal.mk {u | m u ≤ ξ} < ρ
  up : ColOn H Set.univ lam
  big : ¬ ColOn H Set.univ μ
  small : ∀ S, sty r S < type r → ColOn H S μ
  card : ρ ≤ Cardinal.mk U

theorem Good.small' {ρ lam μ : Cardinal.{u}} {U : Type u} {r : U → U → Prop} [IsWellOrder U r] {H : SimpleGraph U}
    {m : U → Ordinal.{u}} (h : Good ρ lam μ r H m) (S : Set U) (hS : Cardinal.mk S < ρ) : ColOn H S μ := by
  refine h.small S ?_
  by_contra hh
  have := Ordinal.card_le_card (not_lt.1 hh)
  have h1 : (sty r S).card = Cardinal.mk S := rfl
  rw [h1, card_type] at this
  exact absurd (h.card.trans this) (not_le.2 hS)

def HasPos {U : Type u} (H : SimpleGraph U) (μ : Cardinal.{u}) : Prop :=
  ∃ Pos : Set U → Prop, (∀ f : U → μ.ord.ToType, ∃ c, Pos (f ⁻¹' {c})) ∧
    ∀ A A', Pos A → Pos A' → ∃ u ∈ A, ∃ u' ∈ A', H.Adj u u'

theorem club {ρ : Cardinal.{u}} (hρ : ρ.IsRegular) (hρ' : ℵ₀ < ρ) {U : Type u} (m g : U → Ordinal.{u})
    (hg : ∀ u, g u < ρ.ord) (sub : ∀ ξ < ρ.ord, Cardinal.mk {u | m u ≤ ξ} < ρ) (ξ : Ordinal.{u}) (hξ : ξ < ρ.ord) :
    ∃ c < ρ.ord, ξ < c ∧ ∀ u, m u < c → g u < c := by
  let G : Ordinal.{u} → Ordinal.{u} := fun x => max (⨆ u : {u | m u ≤ x}, g u.1) x + 1
  have hG : ∀ x < ρ.ord, G x < ρ.ord := fun x hx => succ_lt_ord hρ.aleph0_le
    (max_lt (iSup_lt_of_lt_cof (by rw [hρ.cof_ord]; exact sub x hx) (fun u => hg _)) hx)
  refine ⟨nfp G ξ, nfp_lt_ord (by rwa [hρ.cof_ord]) hG hξ, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (iterate_le_nfp G ξ 1)
    exact Order.lt_add_one_iff.2 (le_max_right _ _)
  · intro u hu
    obtain ⟨n, hn⟩ := lt_nfp_iff.1 hu
    refine lt_of_lt_of_le ?_ (iterate_le_nfp G ξ (n+1))
    rw [Function.iterate_succ_apply']
    exact Order.lt_add_one_iff.2 ((Ordinal.le_iSup (fun u : {u | m u ≤ G^[n] ξ} => g u.1) ⟨u, hn.le⟩).trans (le_max_left _ _))

def stepG {ρ : Cardinal.{u}} {U : Type u} (H : SimpleGraph U) (m : U → Ordinal.{u}) : SimpleGraph (U × ρ.ord.ToType) where
  Adj x y := H.Adj x.1 y.1 ∧ m x.1 < vv x.2 ∧ m y.1 < vv x.2 ∧ m x.1 < vv y.2 ∧ m y.1 < vv y.2
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.2.2.2, h.2.2.2.1, h.2.2.1, h.2.1⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl _ h.1⟩

theorem step {ρ lam μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hρ : ρ.IsRegular) (hμρ : μ < ρ) {U : Type u} (r : U → U → Prop)
    [IsWellOrder U r] (H : SimpleGraph U) (m : U → Ordinal.{u}) (h : Good ρ lam μ r H m) :
    Good ρ lam μ (Prod.Lex r ((· < ·) : ρ.ord.ToType → _ → Prop)) (stepG H m) (fun x => max (m x.1) (vv x.2)) ∧
      (HasPos H μ → HasPos (stepG (ρ := ρ) H m) μ) := by
  classical
  have hρ0 := hρ.aleph0_le
  have hedge : ∀ u u' (A A' : Set ρ.ord.ToType), H.Adj u u' → ρ ≤ Cardinal.mk A → ρ ≤ Cardinal.mk A' →
      ∃ z ∈ A, ∃ z' ∈ A', (stepG H m).Adj (u, z) (u', z') := by
    intro u u' A A' huu hA hA'
    obtain ⟨z, hz, hz2⟩ := unb_of_card hρ0 hA (max_lt (h.m_lt u) (h.m_lt u'))
    obtain ⟨z', hz', hz2'⟩ := unb_of_card hρ0 hA' (max_lt (h.m_lt u) (h.m_lt u'))
    exact ⟨z, hz, z', hz', huu, (max_lt_iff.1 hz2).1, (max_lt_iff.1 hz2).2, (max_lt_iff.1 hz2').1, (max_lt_iff.1 hz2').2⟩
  refine ⟨⟨fun x => max_lt (h.m_lt _) (vv_lt _), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ξ hξ
    refine lt_of_le_of_lt (b := Cardinal.mk ({u | m u ≤ ξ} × {z : ρ.ord.ToType | vv z ≤ ξ})) ?_ ?_
    · refine Cardinal.mk_le_of_injective (f := fun x => (⟨x.1.1, (le_max_left (m x.1.1) (vv x.1.2)).trans (show max (m x.1.1) (vv x.1.2) ≤ ξ from x.2)⟩,
        ⟨x.1.2, (le_max_right (m x.1.1) (vv x.1.2)).trans (show max (m x.1.1) (vv x.1.2) ≤ ξ from x.2)⟩)) ?_
      rintro ⟨⟨a, b⟩, ha⟩ ⟨⟨c, d⟩, hc⟩ hh
      simpa using hh
    · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.mul_lt_of_lt hρ0 (h.sub ξ hξ) (card_vv_le hρ0 hξ)
  · exact h.up.map Prod.fst (fun x _ y _ hxy => hxy.1) (fun _ _ => trivial)
  · rintro ⟨f, hf⟩
    have := fun u => pigeon hρ hμρ (fun z => f (u, z))
    choose c hc using this
    refine h.big ⟨c, fun u _ v _ huv heq => ?_⟩
    obtain ⟨z, hz, z', hz', hh⟩ := hedge u v _ _ huv (hc u) (hc v)
    refine hf _ trivial _ trivial hh ?_
    have h1 : f (u, z) = c u := hz
    have h2 : f (v, z') = c v := hz'
    rw [h1, h2, heq]
  · intro S hS
    have h1 := h.small _ (sty_fib hρ r S hS)
    set U1 := {u | ∀ γ < ρ.ord, ∃ z, (u, z) ∈ S ∧ γ < vv z} with hU1
    have hgex : ∀ u, ∃ γ < ρ.ord, u ∉ U1 → ∀ z, (u, z) ∈ S → vv z ≤ γ := by
      intro u
      by_cases hu : u ∈ U1
      · exact ⟨m u, h.m_lt u, fun h => absurd hu h⟩
      · have hu' := hu
        simp only [hU1, Set.mem_setOf_eq] at hu'
        push Not at hu'
        obtain ⟨γ, h1, h2⟩ := hu'
        exact ⟨γ, h1, fun _ => h2⟩
    choose g hg1 hg2 using hgex
    have hcl := club hρ (hμ.trans_lt hμρ) m g hg1 h.sub
    let N : Ordinal.{u} → Ordinal.{u} := fun ξ => sInf {c | c < ρ.ord ∧ ξ < c ∧ ∀ u, m u < c → g u < c}
    have hN : ∀ ξ < ρ.ord, N ξ ∈ {c | c < ρ.ord ∧ ξ < c ∧ ∀ u, m u < c → g u < c} := fun ξ hξ => csInf_mem (hcl ξ hξ)
    have hcol : ∀ c, ∃ f : U → μ.ord.ToType, c < ρ.ord → ∀ u, m u < c → ∀ v, m v < c → H.Adj u v → f u ≠ f v := by
      intro c
      by_cases hc : c < ρ.ord
      · obtain ⟨f, hf⟩ := h.small' {u | m u ≤ c} (h.sub c hc)
        exact ⟨f, fun _ u hu v hv => hf u hu.le v hv.le⟩
      · obtain ⟨f, hf⟩ := h.small' ∅ (by simpa using (aleph0_pos.trans_le hρ0))
        exact ⟨f, fun h => absurd h hc⟩
    choose col hcol using hcol
    have h2 : ColOn (stepG H m) {x | x ∈ S ∧ x.1 ∈ U1} μ :=
      h1.map Prod.fst (fun x _ y _ hxy => hxy.1) (fun _ h => h.2)
    have h3 : ColOn (stepG H m) {x | x ∈ S ∧ x.1 ∉ U1} μ := by
      refine ⟨fun x => col (N (m x.1)) x.1, ?_⟩
      rintro ⟨u, z⟩ ⟨hu, hu1⟩ ⟨v, w⟩ ⟨hv, hv1⟩ ⟨huv, e1, e2, e3, e4⟩
      simp only at *
      have a1 := hN (m u) (h.m_lt u)
      have a2 := hN (m v) (h.m_lt v)
      have b1 : m v < N (m u) := (e2.trans_le (hg2 u hu1 z hu)).trans (a1.2.2 u a1.2.1)
      have b2 : m u < N (m v) := (e3.trans_le (hg2 v hv1 w hv)).trans (a2.2.2 v a2.2.1)
      have c1 : N (m v) ≤ N (m u) := csInf_le' ⟨a1.1, b1, a1.2.2⟩
      have c2 : N (m u) ≤ N (m v) := csInf_le' ⟨a2.1, b2, a2.2.2⟩
      have c3 := le_antisymm c1 c2
      rw [c3]
      exact hcol _ a1.1 u a1.2.1 v b1 huv
    refine (h2.union hμ h3).map id (fun x _ y _ h => h) (fun x hx => ?_)
    by_cases hx1 : x.1 ∈ U1
    · left; exact ⟨hx, hx1⟩
    · right; exact ⟨hx, hx1⟩
  · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
    exact le_mul_of_one_le_left (by simp) ((one_le_aleph0.trans hρ0).trans h.card)
  · rintro ⟨Pos, hP1, hP2⟩
    refine ⟨fun A => ∃ B, Pos B ∧ ∀ u ∈ B, ρ ≤ Cardinal.mk {z | (u, z) ∈ A}, ?_, ?_⟩
    · intro f
      have := fun u => pigeon hρ hμρ (fun z => f (u, z))
      choose c hc using this
      obtain ⟨i, hi⟩ := hP1 c
      refine ⟨i, _, hi, ?_⟩
      rintro u rfl
      exact hc u
    · rintro A A' ⟨B, hB, hB1⟩ ⟨B', hB', hB1'⟩
      obtain ⟨u, hu, u', hu', huu⟩ := hP2 _ _ hB hB'
      obtain ⟨z, hz, z', hz', hh⟩ := hedge u u' _ _ huu (hB1 u hu) (hB1' u' hu')
      exact ⟨_, hz, _, hz', hh⟩


theorem base_top {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    Good (Order.succ μ) (Order.succ μ) μ ((· < ·) : (Order.succ μ).ord.ToType → (Order.succ μ).ord.ToType → Prop)
      (⊤ : SimpleGraph (Order.succ μ).ord.ToType) vv ∧ HasPos (⊤ : SimpleGraph (Order.succ μ).ord.ToType) μ := by
  have hρ := isRegular_succ hμ
  have hinj : ∀ f : (Order.succ μ).ord.ToType → μ.ord.ToType, ∃ a b, a ≠ b ∧ f a = f b := by
    intro f
    by_contra hh
    push Not at hh
    have := Cardinal.mk_le_of_injective (f := f) (fun a b h => by_contra fun h' => hh a b h' h)
    simp only [mk_ord_toType] at this
    exact absurd this (not_le.2 (Order.lt_succ _))
  refine ⟨⟨vv_lt, fun ξ hξ => card_vv_le hρ.aleph0_le hξ, ?_, ?_, ?_, by simp⟩, ?_⟩
  · exact ⟨id, fun u _ v _ h => h⟩
  · rintro ⟨f, hf⟩
    obtain ⟨a, b, h1, h2⟩ := hinj f
    exact hf a trivial b trivial h1 h2
  · intro S hS
    rw [type_toType, lt_ord] at hS
    have hS : Cardinal.mk S < Order.succ μ := hS
    refine (induce_iff _ _ _ hμ).1 ?_
    rw [colorable_iff]
    exact ColOn.of (Order.lt_succ_iff.1 hS) id (fun u _ v _ h => h.ne)
  · refine ⟨fun A => ∃ a ∈ A, ∃ b ∈ A, a ≠ b, ?_, ?_⟩
    · intro f
      obtain ⟨a, b, h1, h2⟩ := hinj f
      exact ⟨f b, a, h2, b, rfl, h1⟩
    · rintro A A' ⟨a, ha, b, hb, hab⟩ ⟨a', ha', b', hb', hab'⟩
      by_cases h : a = a'
      · refine ⟨a, ha, b', hb', ?_⟩
        rw [h]; exact hab'
      · exact ⟨a, ha, a', ha', h⟩

def mixG {U W : Type u} (H : SimpleGraph U) (G : SimpleGraph W) : SimpleGraph (U × W) where
  Adj x y := H.Adj x.1 y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl _ h.1⟩

theorem mixed {ρ lam μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hρ : ρ.IsRegular) {U : Type u} (hU : Cardinal.mk U < ρ)
    (r : U → U → Prop) [IsWellOrder U r] (H : SimpleGraph U) (hne : Cardinal.mk U ≠ 0)
    (hup : ColOn H Set.univ lam) (hsm : ∀ S, sty r S < type r → ColOn H S μ) (hP : HasPos H μ)
    (G : SimpleGraph ρ.ord.ToType) (hG : ¬ ColOn G Set.univ μ) (hG2 : ∀ S : Set ρ.ord.ToType, Cardinal.mk S < ρ → ColOn G S μ) :
    Good ρ lam μ (Prod.Lex r ((· < ·) : ρ.ord.ToType → ρ.ord.ToType → Prop)) (mixG H G) (fun x => vv x.2) := by
  classical
  have hρ0 := hρ.aleph0_le
  refine ⟨fun x => vv_lt _, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ hξ
    refine lt_of_le_of_lt (b := Cardinal.mk (U × {z : ρ.ord.ToType | vv z ≤ ξ})) ?_ ?_
    · refine Cardinal.mk_le_of_injective (f := fun x => (x.1.1, ⟨x.1.2, x.2⟩)) ?_
      rintro ⟨⟨a, b⟩, ha⟩ ⟨⟨c, d⟩, hc⟩ hh
      simpa using hh
    · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.mul_lt_of_lt hρ0 hU (card_vv_le hρ0 hξ)
  · exact hup.map Prod.fst (fun x _ y _ hxy => hxy.1) (fun _ _ => trivial)
  · rintro ⟨f, hf⟩
    obtain ⟨Pos, hP1, hP2⟩ := hP
    have := fun y => hP1 (fun x => f (x, y))
    choose c hc using this
    refine hG ⟨c, fun y _ y' _ hyy heq => ?_⟩
    obtain ⟨x, hx, x', hx', hxx⟩ := hP2 _ _ (hc y) (hc y')
    have h1 : f (x, y) = c y := hx
    have h2 : f (x', y') = c y' := hx'
    exact hf (x, y) trivial (x', y') trivial ⟨hxx, hyy⟩ (by rw [h1, h2, heq])
  · intro S hS
    have h1 := hsm _ (sty_fib hρ r S hS)
    set U1 := {u | ∀ γ < ρ.ord, ∃ z, (u, z) ∈ S ∧ γ < vv z} with hU1
    have hgex : ∀ u, ∃ γ < ρ.ord, u ∉ U1 → ∀ z, (u, z) ∈ S → vv z ≤ γ := by
      intro u
      by_cases hu : u ∈ U1
      · exact ⟨0, by simpa using (aleph0_pos.trans_le hρ0), fun h => absurd hu h⟩
      · have hu' := hu
        simp only [hU1, Set.mem_setOf_eq] at hu'
        push Not at hu'
        obtain ⟨γ, h1, h2⟩ := hu'
        exact ⟨γ, h1, fun _ => h2⟩
    choose g hg1 hg2 using hgex
    have hsup : (⨆ u, g u) < ρ.ord := iSup_lt_of_lt_cof (by rwa [hρ.cof_ord]) hg1
    have h2 : ColOn (mixG H G) {x | x ∈ S ∧ x.1 ∈ U1} μ :=
      h1.map Prod.fst (fun x _ y _ hxy => hxy.1) (fun _ h => h.2)
    have h3 : ColOn (mixG H G) {x | x ∈ S ∧ x.1 ∉ U1} μ := by
      refine (hG2 _ (card_vv_le hρ0 hsup)).map Prod.snd (fun x _ y _ hxy => hxy.2) ?_
      rintro ⟨u, z⟩ ⟨h, h'⟩
      exact (hg2 u h' z h).trans (Ordinal.le_iSup g u)
    refine (h2.union hμ h3).map id (fun x _ y _ h => h) (fun x hx => ?_)
    by_cases hx1 : x.1 ∈ U1
    · left; exact ⟨hx, hx1⟩
    · right; exact ⟨hx, hx1⟩
  · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
    exact le_mul_of_one_le_left (by simp) (Cardinal.one_le_iff_ne_zero.2 hne)

theorem lam_stage {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (e : ℕ) :
    ∃ (U : Type u) (r : U → U → Prop) (_ : IsWellOrder U r) (H : SimpleGraph U) (m : U → Ordinal.{u}),
      type r = (Order.succ μ).ord ^ (e+1) ∧ Good (Order.succ μ) (Order.succ μ) μ r H m ∧ HasPos H μ := by
  induction e with
  | zero => exact ⟨_, _, inferInstance, _, _, by simp, base_top hμ⟩
  | succ e ih =>
    obtain ⟨U, r, _, H, m, h1, h2, h3⟩ := ih
    have h4 := step hμ (isRegular_succ hμ) (Order.lt_succ μ) r H m h2
    exact ⟨_, _, inferInstance, _, _, by rw [type_prod_lex, type_toType, h1, ← pow_succ'], h4.1, h4.2 h3⟩

theorem kap_stage {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (hW : CardinalWitness (Order.succ (Order.succ μ)) μ (Order.succ μ)) (e d : ℕ) :
    ∃ (U : Type u) (r : U → U → Prop) (_ : IsWellOrder U r) (H : SimpleGraph U) (m : U → Ordinal.{u}),
      type r = (Order.succ (Order.succ μ)).ord ^ (d+1) * (Order.succ μ).ord ^ e ∧
      Good (Order.succ (Order.succ μ)) (Order.succ μ) μ r H m := by
  have hl : ℵ₀ ≤ Order.succ μ := hμ.trans (Order.le_succ _)
  have hκ := isRegular_succ hl
  obtain ⟨G, hG1, hG2⟩ := hW
  rw [exact_iff] at hG1
  have hG2 : ∀ S : Set (Order.succ (Order.succ μ)).ord.ToType, Cardinal.mk S < Order.succ (Order.succ μ) → ColOn G S μ :=
    fun S hS => (induce_iff _ _ _ hμ).1 (hG2 S hS)
  induction d with
  | zero =>
    rcases e with _ | e
    · refine ⟨_, ((· < ·) : (Order.succ (Order.succ μ)).ord.ToType → _ → Prop), inferInstance, G, vv, by simp,
        ⟨vv_lt, fun ξ hξ => card_vv_le hκ.aleph0_le hξ, hG1.1, hG1.2, ?_, by simp⟩⟩
      intro S hS
      rw [type_toType, lt_ord] at hS
      exact hG2 S hS
    · obtain ⟨U, r, _, H, m, h1, h2, h3⟩ := lam_stage hμ e
      have hc : Cardinal.mk U ≤ Order.succ μ := by
        rw [← card_type r, h1]; exact card_pow_le hl _
      exact ⟨_, _, inferInstance, _, _, by rw [type_prod_lex, type_toType, h1, zero_add, pow_one],
        mixed hμ hκ (Order.lt_succ_iff.2 hc) r H (aleph0_pos.trans_le (hl.trans h2.card)).ne' h2.up h2.small h3 G hG1.2 hG2⟩
  | succ d ih =>
    obtain ⟨U, r, _, H, m, h1, h2⟩ := ih
    have h4 := step hμ hκ ((Order.lt_succ μ).trans (Order.lt_succ _)) r H m h2
    exact ⟨_, _, inferInstance, _, _, by rw [type_prod_lex, type_toType, h1, pow_succ' _ (d+1), mul_assoc], h4.1⟩

theorem to_witness {ρ lam μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hl : lam = Order.succ μ) {U : Type u} (r : U → U → Prop) [IsWellOrder U r]
    (H : SimpleGraph U) (m : U → Ordinal.{u}) (h : Good ρ lam μ r H m) : OrdinalWitness (type r) μ lam := by
  subst hl
  obtain ⟨e⟩ := type_eq.1 (type_toType (type r))
  refine ⟨H.comap e, (exact_iff _ _).2 ⟨?_, ?_⟩, ?_⟩
  · exact h.up.map e (fun _ _ _ _ h => h) (fun _ _ => trivial)
  · intro hh
    refine h.big (hh.map e.symm (fun x _ y _ hxy => ?_) (fun _ _ => trivial))
    simpa using hxy
  · intro S hS
    rw [induce_iff _ _ _ hμ]
    refine (h.small (e '' S) (lt_of_le_of_lt ?_ hS)).map e (fun _ _ _ _ h => h) (fun x hx => ⟨x, hx, rfl⟩)
    refine type_le_map _ _ (fun x => (⟨e.symm x.1, by
      obtain ⟨y, hy, h⟩ := x.2
      rw [← h]; simpa using hy⟩ : S)) ?_
    intro a b hab
    exact e.symm.map_rel_iff.2 hab

theorem to_ind {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {τ : Ordinal.{u}} (h : OrdinalWitness τ μ (Order.succ μ)) : Ind μ τ := by
  intro V r _ hr I hI p
  by_contra hh
  push Not at hh
  obtain ⟨G, h1, h2⟩ := h
  rw [exact_iff] at h1
  obtain ⟨e⟩ := type_eq.1 ((type_toType τ).trans hr.symm)
  have h3 : ∀ i, ColOn G {x | p (e x) = i} μ := by
    intro i
    refine (induce_iff _ _ _ hμ).1 (h2 _ (lt_of_le_of_lt ?_ (hh i)))
    refine type_le_map _ _ (fun x => (⟨e x.1, x.2⟩ : {y // y ∈ p ⁻¹' {i}})) ?_
    intro a b hab
    exact e.map_rel_iff.2 hab
  choose f hf using h3
  refine h1.2 (ColOn.of (I := I × μ.ord.ToType) ?_ (fun x => (p (e x), f (p (e x)) x)) ?_)
  · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
    exact mul_le_of_le hμ hI le_rfl
  · intro u _ v _ huv heq
    obtain ⟨h4, h5⟩ := Prod.mk.inj heq
    rw [← h4] at h5
    exact hf (p (e u)) u rfl v h4.symm huv h5

theorem to_card {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {τ : Ordinal.{u}} (hτ : τ.card = κ)
    (h : OrdinalWitness τ μ (Order.succ μ)) : CardinalWitness κ μ (Order.succ μ) := by
  obtain ⟨G, h1, h2⟩ := h
  rw [exact_iff] at h1
  have : Cardinal.mk κ.ord.ToType = Cardinal.mk τ.ToType := by simp [hτ]
  obtain ⟨e⟩ := Cardinal.eq.1 this
  refine ⟨G.comap e, (exact_iff _ _).2 ⟨?_, ?_⟩, ?_⟩
  · exact h1.1.map e (fun _ _ _ _ h => h) (fun _ _ => trivial)
  · intro hh
    refine h1.2 (hh.map e.symm (fun x _ y _ hxy => ?_) (fun _ _ => trivial))
    simpa using hxy
  · intro S hS
    rw [induce_iff _ _ _ hμ]
    refine ((induce_iff _ _ _ hμ).1 (h2 (e '' S) ?_)).map e (fun _ _ _ _ h => h) (fun x hx => ⟨x, hx, rfl⟩)
    by_contra hh
    have h3 := Ordinal.card_le_card (not_lt.1 hh)
    have h4 : (inheritedOrder τ (e '' S)).card = Cardinal.mk (e '' S) := rfl
    rw [h4, hτ] at h3
    exact absurd (h3.trans Cardinal.mk_image_le) (not_le.2 hS)

end Prove2MeErdosHajnalMixedOrdinalChromatic.Proof_mixed_orders

open Prove2MeErdosHajnalMixedOrdinalChromatic.Proof_mixed_orders

theorem Prove2MeErdosHajnalMixedOrdinalChromatic.mixed_orders (μ : Cardinal) (hμ : Cardinal.aleph0 ≤ μ) (τ : Ordinal)
    (hτ : τ.card=Order.succ (Order.succ μ)) :
    let lambdaCard := Order.succ μ
    let κ := Order.succ lambdaCard
    OrdinalWitness τ μ lambdaCard ↔ CardinalWitness κ μ lambdaCard ∧
      ∃ d e : ℕ, 1 ≤ d ∧ τ=(κ.ord)^d*(lambdaCard.ord)^e := by
  intro lambdaCard κ
  constructor
  · intro h
    exact ⟨to_card hμ hτ h, form hμ hτ (to_ind hμ h)⟩
  · rintro ⟨hW, d, e, hd, rfl⟩
    obtain ⟨d, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    obtain ⟨U, r, _, H, m, h1, h2⟩ := kap_stage hμ hW e d
    have h3 := to_witness hμ rfl r H m h2
    rw [h1] at h3
    exact h3
