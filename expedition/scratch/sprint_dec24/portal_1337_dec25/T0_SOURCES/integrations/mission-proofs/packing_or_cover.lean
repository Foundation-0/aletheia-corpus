-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MePrescribedPairCongestion.Proof_packing_or_cover.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MePrescribedPairCongestion

open Prove2MePrescribedPairCongestion

open scoped BigOperators

namespace Prove2MePrescribedPairCongestion.Proof_packing_or_cover

def Conn {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S) u v

lemma rtg_mono {V : Type*} {G : SimpleGraph V} {S T : Set V} (h : S ⊆ T) {u v : V}
    (p : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S) u v) :
    Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ T ∧ b ∈ T) u v := by
  induction p with
  | refl => exact .refl
  | tail _ q ih => exact ih.tail ⟨q.1, h q.2.1, h q.2.2⟩

lemma rtg_symm {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}
    (p : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S) u v) :
    Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S) v u := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact Relation.ReflTransGen.head ⟨h.1.symm, h.2.2, h.2.1⟩ ih

lemma conn_center {V : Type*} {G : SimpleGraph V} {S : Set V} (c : V)
    (h : ∀ u ∈ S, Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S) c u) : Conn G S :=
  fun u hu v hv => (rtg_symm (h u hu)).trans (h v hv)

lemma conn_sub {V : Type*} {G : SimpleGraph V} {S : Set V} (hS : Conn G S) (T : Set V)
    {a : V} (ha : a ∈ S) (haT : a ∈ T)
    (hc : ∀ a ∈ S, a ∈ T → ∀ b ∈ S, G.Adj a b → b ∈ T) : S ⊆ T := by
  intro v hv
  have p := hS a ha v hv
  induction p with
  | refl => exact haT
  | tail _ h ih => exact hc _ h.2.1 (ih h.2.1) _ h.2.2 h.1

lemma conn_singleton {V : Type*} {G : SimpleGraph V} (a : V) : Conn G {a} := by
  intro u hu v hv
  rw [Set.mem_singleton_iff] at hu hv
  subst hu; subst hv; exact .refl

lemma conn_union {V : Type*} {G : SimpleGraph V} {S T : Set V} (hS : Conn G S) (hT : Conn G T)
    {c : V} (h1 : c ∈ S) (h2 : c ∈ T) : Conn G (S ∪ T) := by
  apply conn_center c
  rintro u (hu | hu)
  · exact rtg_mono Set.subset_union_left (hS c h1 u hu)
  · exact rtg_mono Set.subset_union_right (hT c h2 u hu)

lemma conn_union_adj {V : Type*} {G : SimpleGraph V} {S T : Set V} (hS : Conn G S) (hT : Conn G T)
    {a b : V} (h1 : a ∈ S) (h2 : b ∈ T) (hab : G.Adj a b) : Conn G (S ∪ T) := by
  apply conn_center a
  rintro u (hu | hu)
  · exact rtg_mono Set.subset_union_left (hS a h1 u hu)
  · exact Relation.ReflTransGen.head ⟨hab, Or.inl h1, Or.inr h2⟩
      (rtg_mono Set.subset_union_right (hT b h2 u hu))

lemma conn_biUnion {V ι : Type*} {G : SimpleGraph V} {P : Set V} {J : Set ι} {Q : ι → Set V}
    (hne : P.Nonempty)
    (hQ : ∀ j ∈ J, Conn G (P ∪ Q j)) (hP : Conn G P) : Conn G (P ∪ ⋃ j ∈ J, Q j) := by
  obtain ⟨p, hp⟩ := hne
  apply conn_center p
  rintro u (hu | hu)
  · exact rtg_mono Set.subset_union_left (hP p hp u hu)
  · simp only [Set.mem_iUnion] at hu
    obtain ⟨j, hj, hu⟩ := hu
    refine rtg_mono ?_ (hQ j hj p (Or.inl hp) u (Or.inr hu))
    apply Set.union_subset_union_right
    intro x hx
    simp only [Set.mem_iUnion]
    exact ⟨j, hj, hx⟩

def Comp {V : Type*} (G : SimpleGraph V) (R : Set V) (c : V) : Set V :=
  {y | Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ R ∧ b ∈ R) c y}

lemma comp_sub {V : Type*} {G : SimpleGraph V} {R : Set V} {c : V} (hc : c ∈ R) :
    Comp G R c ⊆ R := by
  intro y hy
  induction hy with
  | refl => exact hc
  | tail _ h _ => exact h.2.2

lemma comp_self {V : Type*} {G : SimpleGraph V} {R : Set V} {c : V} : c ∈ Comp G R c :=
  Relation.ReflTransGen.refl

lemma comp_closed {V : Type*} {G : SimpleGraph V} {R : Set V} {c a b : V} (hc : c ∈ R)
    (ha : a ∈ Comp G R c) (hb : b ∈ R) (hab : G.Adj a b) : b ∈ Comp G R c :=
  Relation.ReflTransGen.tail ha ⟨hab, comp_sub hc ha, hb⟩

lemma comp_conn {V : Type*} {G : SimpleGraph V} {R : Set V} {c : V} : Conn G (Comp G R c) := by
  apply conn_center c
  intro u hu
  induction hu with
  | refl => exact .refl
  | tail h1 h ih => exact ih.tail ⟨h.1, h1, h1.tail h⟩

lemma conn_sub_comp {V : Type*} {G : SimpleGraph V} {R K : Set V} {c a : V} (hc : c ∈ R)
    (hK : Conn G K) (hKR : K ⊆ R) (ha : a ∈ K) (hac : a ∈ Comp G R c) : K ⊆ Comp G R c :=
  conn_sub hK _ ha hac (fun _ _ h _ hb hab => comp_closed hc h (hKR hb) hab)

open Classical in
noncomputable def bd {V : Type*} (G : SimpleGraph V) (Z : Set V) (U A : Finset V) : Finset V :=
  A.filter (fun a => a ∈ Z ∨ ∃ b ∈ U, b ∉ A ∧ G.Adj a b)

lemma mem_bd {V : Type*} {G : SimpleGraph V} {Z : Set V} {U A : Finset V} {a : V} :
    a ∈ bd G Z U A ↔ a ∈ A ∧ (a ∈ Z ∨ ∃ b ∈ U, b ∉ A ∧ G.Adj a b) := by
  classical
  unfold bd; rw [Finset.mem_filter]

lemma bd_submod {V : Type*} [DecidableEq V] (G : SimpleGraph V) (Z : Set V) (U A B : Finset V) :
    (bd G Z U (A ∪ B)).card + (bd G Z U (A ∩ B)).card ≤ (bd G Z U A).card + (bd G Z U B).card := by
  rw [← Finset.card_union_add_card_inter (bd G Z U (A ∪ B)),
    ← Finset.card_union_add_card_inter (bd G Z U A)]
  apply Nat.add_le_add <;> apply Finset.card_le_card <;> intro v
  · simp only [Finset.mem_union, Finset.mem_inter, mem_bd]
    grind
  · simp only [Finset.mem_union, Finset.mem_inter, mem_bd]
    grind

lemma menger_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V) (Z : Set V) (n : ℕ) :
    ∀ (U X : Finset V), U.card = n → X ⊆ U →
    (∀ A : Finset V, A ⊆ U → X ⊆ A → X.card ≤ (bd G Z U A).card) →
    ∃ C : V → Set V, (∀ x ∈ X, x ∈ C x ∧ Conn G (C x) ∧ (∃ z ∈ Z, z ∈ C x) ∧ C x ⊆ U) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (C x) (C y) := by
  induction n with
  | zero =>
    intro U X hU hX _
    have : U = ∅ := Finset.card_eq_zero.mp hU
    subst this
    have : X = ∅ := Finset.subset_empty.mp hX
    subst this
    exact ⟨fun _ => ∅, by simp, by simp⟩
  | succ n ih =>
    intro U X hU hX hcut
    by_cases hXZ : ∀ x ∈ X, x ∈ Z
    · refine ⟨fun x => {x}, fun x hx => ⟨rfl, conn_singleton x, ⟨x, hXZ x hx, rfl⟩, ?_⟩, ?_⟩
      · simpa using hX hx
      · intro x _ y _ hxy; simpa using hxy
    push Not at hXZ
    obtain ⟨x, hx, hxZ⟩ := hXZ
    have hcX : (X.erase x).card + 1 = X.card := Finset.card_erase_add_one hx
    have hxU := hX hx
    have hUc : (U.erase x).card = n := by
      have := Finset.card_erase_add_one hxU; omega
    -- lower bound in U - x
    have low : ∀ A : Finset V, A ⊆ U.erase x → X.erase x ⊆ A →
        (X.erase x).card ≤ (bd G Z (U.erase x) A).card := by
      intro A hA hXA
      have h1 := hcut (insert x A) (by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hxU
        · exact Finset.mem_of_mem_erase (hA hv)) (by
        intro v hv
        by_cases h : v = x
        · simp [h]
        · exact Finset.mem_insert_of_mem (hXA (Finset.mem_erase.mpr ⟨h, hv⟩)))
      have h2 : bd G Z U (insert x A) ⊆ insert x (bd G Z (U.erase x) A) := by
        intro v
        simp only [Finset.mem_insert, mem_bd, Finset.mem_erase]
        grind
      have h3 := Finset.card_le_card h2
      have h4 := Finset.card_insert_le x (bd G Z (U.erase x) A)
      omega
    by_cases hmove : ∃ u ∈ U, u ∉ X ∧ G.Adj x u ∧ ∀ A : Finset V, A ⊆ U.erase x →
        insert u (X.erase x) ⊆ A → (insert u (X.erase x)).card ≤ (bd G Z (U.erase x) A).card
    · obtain ⟨u, huU, huX, hxu, hA⟩ := hmove
      have hux : u ≠ x := fun h => huX (h ▸ hx)
      obtain ⟨C, hC, hD⟩ := ih (U.erase x) (insert u (X.erase x)) hUc (by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Finset.mem_erase.mpr ⟨hux, huU⟩
        · exact Finset.erase_subset_erase x hX hv) hA
      have hxC : ∀ y ∈ insert u (X.erase x), x ∉ C y := by
        intro y hy h
        have := (hC y hy).2.2.2 h
        simp at this
      have key : ∀ y ∈ X, y ≠ x → Disjoint (insert x (C u)) (C y) := by
        intro y hy hyx
        have hy' : y ∈ insert u (X.erase x) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩)
        rw [Set.disjoint_insert_left]
        exact ⟨hxC y hy', hD u (Finset.mem_insert_self _ _) y hy' (fun h => huX (h ▸ hy))⟩
      refine ⟨fun y => if y = x then insert x (C u) else C y, ?_, ?_⟩
      · intro y hy
        by_cases hyx : y = x
        · subst hyx
          obtain ⟨h1, h2, ⟨z, hz, hzC⟩, h4⟩ := hC u (Finset.mem_insert_self _ _)
          simp only [if_true]
          refine ⟨Set.mem_insert _ _, ?_, ⟨z, hz, Set.mem_insert_of_mem _ hzC⟩, ?_⟩
          · have := conn_union_adj (conn_singleton (G := G) y) h2 rfl h1 hxu
            simpa [Set.singleton_union] using this
          · intro v hv
            rcases hv with rfl | hv
            · exact hxU
            · exact Finset.mem_of_mem_erase (h4 hv)
        · simp only [if_neg hyx]
          obtain ⟨h1, h2, h3, h4⟩ := hC y (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩))
          exact ⟨h1, h2, h3, fun v hv => Finset.mem_of_mem_erase (h4 hv)⟩
      · intro a ha b hb hab
        by_cases h1 : a = x
        · have h2 : b ≠ x := fun h => hab (h1.trans h.symm)
          simp only [if_pos h1, if_neg h2]
          exact key b hb h2
        · by_cases h2 : b = x
          · simp only [if_neg h1, if_pos h2]
            exact (key a ha h1).symm
          · simp only [if_neg h1, if_neg h2]
            exact hD a (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h1, ha⟩)) b
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, hb⟩)) hab
    · exfalso
      push Not at hmove
      let F := (U.erase x).powerset.filter (fun A => X.erase x ⊆ A ∧
        (bd G Z (U.erase x) A).card ≤ (X.erase x).card)
      have hF : F.Nonempty := ⟨X.erase x, by
        simp only [F, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.erase_subset_erase x hX, le_rfl, Finset.card_le_card ?_⟩
        intro v hv; exact (mem_bd.mp hv).1⟩
      obtain ⟨A, hAF, hmax⟩ := Finset.exists_max_image F Finset.card hF
      simp only [F, Finset.mem_filter, Finset.mem_powerset] at hAF hmax
      obtain ⟨hAU, hXA, hAc⟩ := hAF
      have hnb : ∀ u ∈ U, G.Adj x u → u ∈ A := by
        intro u hu hxu
        by_cases huX : u ∈ X
        · exact hXA (Finset.mem_erase.mpr ⟨hxu.ne', huX⟩)
        obtain ⟨B, hBU, hXB, hBc⟩ := hmove u hu huX hxu
        rw [Finset.card_insert_of_notMem (by simp [huX])] at hBc
        have hXB' : X.erase x ⊆ B := (Finset.subset_insert _ _).trans hXB
        have h1 := bd_submod G Z (U.erase x) A B
        have h2 := low (A ∩ B) (Finset.inter_subset_left.trans hAU) (Finset.subset_inter hXA hXB')
        have h3 := hmax (A ∪ B) ⟨Finset.union_subset hAU hBU,
          hXA.trans Finset.subset_union_left, by omega⟩
        have h4 : A = A ∪ B := Finset.eq_of_subset_of_card_le Finset.subset_union_left h3
        rw [h4]
        exact Finset.mem_union_right _ (hXB (Finset.mem_insert_self _ _))
      have h1 := hcut (insert x A) (by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hxU
        · exact Finset.mem_of_mem_erase (hAU hv)) (by
        intro v hv
        by_cases h : v = x
        · simp [h]
        · exact Finset.mem_insert_of_mem (hXA (Finset.mem_erase.mpr ⟨h, hv⟩)))
      have h2 : bd G Z U (insert x A) ⊆ bd G Z (U.erase x) A := by
        intro v
        simp only [Finset.mem_insert, mem_bd, Finset.mem_erase]
        grind
      have h3 := Finset.card_le_card h2
      omega

lemma menger {V : Type*} [Fintype V] (G : SimpleGraph V) (Z : Set V) (X : Finset V)
    (h : ∀ A : Finset V, X ⊆ A → X.card ≤ (bd G Z Finset.univ A).card) :
    ∃ C : V → Set V, (∀ x ∈ X, x ∈ C x ∧ Conn G (C x) ∧ (∃ z ∈ Z, z ∈ C x)) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (C x) (C y) := by
  classical
  obtain ⟨C, h1, h2⟩ := menger_aux G Z _ Finset.univ X rfl (Finset.subset_univ _)
    (fun A _ hA => h A hA)
  exact ⟨C, fun x hx => ⟨(h1 x hx).1, (h1 x hx).2.1, (h1 x hx).2.2.1⟩, h2⟩

structure Haven {V : Type*} (G : SimpleGraph V) (θ : ℕ) where
  β : Finset V → Set V
  conn : ∀ S : Finset V, S.card ≤ θ → Conn G (β S)
  ne : ∀ S : Finset V, S.card ≤ θ → (β S).Nonempty
  disj : ∀ S : Finset V, S.card ≤ θ → ∀ v ∈ S, v ∉ β S
  closed : ∀ S : Finset V, S.card ≤ θ → ∀ a ∈ β S, ∀ b, b ∉ S → G.Adj a b → b ∈ β S
  anti : ∀ S S' : Finset V, S ⊆ S' → S'.card ≤ θ → β S' ⊆ β S

lemma haven_eq {V : Type*} {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (B : Set V)
    (hB : Conn G B) (I : Finset V) (hI : I.card ≤ θ) (hIB : ∀ v, v ∈ I ↔ v ∉ B ∧ ∃ b ∈ B, G.Adj b v)
    {c : V} (hc : c ∈ B) (hc' : c ∈ h.β I) : h.β I = B := by
  apply Set.Subset.antisymm
  · refine conn_sub (h.conn I hI) B hc' hc ?_
    intro a _ ha b hb hab
    by_contra hbB
    exact h.disj I hI b ((hIB b).2 ⟨hbB, a, ha, hab⟩) hb
  · refine conn_sub hB _ hc hc' ?_
    intro a _ ha b hb hab
    exact h.closed I hI a ha b (fun hbI => ((hIB b).1 hbI).1 hb) hab

lemma haven_submod {V : Type*} [Fintype V] {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ)
    (S1 S2 : Finset V) (hs : S1.card + S2.card ≤ θ) :
    ∃ U I : Finset V, U.card + I.card ≤ S1.card + S2.card ∧ h.β U ⊆ h.β S1 ∧ h.β U ⊆ h.β S2 ∧
      h.β I = h.β S1 ∪ h.β S2 := by
  classical
  have hc12 : (S1 ∪ S2).card ≤ θ := (Finset.card_union_le _ _).trans hs
  have a1 := h.anti S1 (S1 ∪ S2) Finset.subset_union_left hc12
  have a2 := h.anti S2 (S1 ∪ S2) Finset.subset_union_right hc12
  obtain ⟨c, hc⟩ := h.ne _ hc12
  let U := Finset.univ.filter (fun v => v ∉ h.β (S1 ∪ S2) ∧ ∃ b ∈ h.β (S1 ∪ S2), G.Adj b v)
  let I := Finset.univ.filter (fun v => v ∉ h.β S1 ∪ h.β S2 ∧ ∃ b ∈ h.β S1 ∪ h.β S2, G.Adj b v)
  have hUs : U ⊆ S1 ∪ S2 := by
    intro v hv
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨h1, b, hb, hbv⟩ := hv
    by_contra hv
    exact h1 (h.closed _ hc12 b hb v hv hbv)
  have hs1 : S1.card ≤ θ := by omega
  have hs2 : S2.card ≤ θ := by omega
  have hIs : I ⊆ S1 ∪ S2 := by
    intro v hv
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union, not_or] at hv
    obtain ⟨⟨h1, h2⟩, b, hb | hb, hbv⟩ := hv
    · by_contra hv
      exact h1 (h.closed _ hs1 b hb v (fun h => hv (Finset.mem_union_left _ h)) hbv)
    · by_contra hv
      exact h2 (h.closed _ hs2 b hb v (fun h => hv (Finset.mem_union_right _ h)) hbv)
  have hUI : U ∩ I ⊆ S1 ∩ S2 := by
    intro v hv
    simp only [U, I, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union,
      not_or] at hv
    obtain ⟨⟨_, b, hb, hbv⟩, ⟨h1, h2⟩, _⟩ := hv
    rw [Finset.mem_inter]
    constructor
    · by_contra hv; exact h1 (h.closed _ hs1 b (a1 hb) v hv hbv)
    · by_contra hv; exact h2 (h.closed _ hs2 b (a2 hb) v hv hbv)
  have hUeq : h.β U = h.β (S1 ∪ S2) := by
    refine haven_eq h _ (h.conn _ hc12) U ((Finset.card_le_card hUs).trans hc12) ?_ hc
      (h.anti U _ hUs hc12 hc)
    intro v; simp [U]
  have hIeq : h.β I = h.β S1 ∪ h.β S2 := by
    refine haven_eq h _ (conn_union (h.conn _ hs1) (h.conn _ hs2) (a1 hc) (a2 hc)) I
      ((Finset.card_le_card hIs).trans hc12) ?_ (Or.inl (a1 hc)) (h.anti I _ hIs hc12 hc)
    intro v; simp [I]
  refine ⟨U, I, ?_, hUeq ▸ a1, hUeq ▸ a2, hIeq⟩
  rw [← Finset.card_union_add_card_inter U I, ← Finset.card_union_add_card_inter S1 S2]
  exact Nat.add_le_add (Finset.card_le_card (Finset.union_subset hUs hIs)) (Finset.card_le_card hUI)

open Classical in
noncomputable def beh {V : Type*} {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (A S : Finset V) :
    Finset V := A.filter (fun a => a ∉ h.β S)

lemma mem_beh {V : Type*} {G : SimpleGraph V} {θ : ℕ} {h : Haven G θ} {A S : Finset V} {a : V} :
    a ∈ beh h A S ↔ a ∈ A ∧ a ∉ h.β S := by
  classical
  unfold beh; rw [Finset.mem_filter]

def Ind {V : Type*} {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (A : Finset V) : Prop :=
  ∀ S : Finset V, (beh h A S).card ≤ S.card

lemma ext_ind {V : Type*} [Fintype V] {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (k : ℕ)
    (P : Set V) (hk : 2 * k ≤ θ) (hbig : ∀ S : Finset V, S.card < k → ∃ p ∈ P, p ∈ h.β S) :
    ∀ j, j ≤ k → ∃ A : Finset V, (∀ a ∈ A, a ∈ P) ∧ A.card = j ∧ Ind h A := by
  classical
  intro j
  induction j with
  | zero => intro _; exact ⟨∅, by simp, by simp, fun S => by simp [beh]⟩
  | succ j ih =>
    intro hj
    obtain ⟨A, hAP, hAc, hA⟩ := ih (by omega)
    by_contra hcon
    push Not at hcon
    have hbA : ∀ S, (beh h A S).card ≤ j := fun S => by
      rw [← hAc]; exact Finset.card_le_card (fun v hv => (mem_beh.mp hv).1)
    have tight : ∀ p ∈ P, ∃ S : Finset V, S.card ≤ (beh h A S).card ∧ p ∉ h.β S := by
      intro p hp
      by_cases hpA : p ∈ A
      · refine ⟨A, Finset.card_le_card ?_, h.disj A (by omega) p hpA⟩
        intro v hv
        exact mem_beh.mpr ⟨hv, h.disj A (by omega) v hv⟩
      have h1 := hcon (insert p A) (by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hp
        · exact hAP a ha) (by rw [Finset.card_insert_of_notMem hpA, hAc])
      unfold Ind at h1
      push Not at h1
      obtain ⟨S, hS⟩ := h1
      have h2 : beh h (insert p A) S ⊆ insert p (beh h A S) := by
        intro v; simp only [mem_beh, Finset.mem_insert]; tauto
      have h3 := Finset.card_le_card h2
      have h4 := Finset.card_insert_le p (beh h A S)
      refine ⟨S, by omega, fun hpS => ?_⟩
      have h5 : beh h (insert p A) S ⊆ beh h A S := by
        intro v; simp only [mem_beh, Finset.mem_insert]
        rintro ⟨rfl | h6, h7⟩
        · exact absurd hpS h7
        · exact ⟨h6, h7⟩
      have h6 := Finset.card_le_card h5
      have h7 := hA S
      omega
    let F : Finset (Finset V) := Finset.univ.filter (fun S => S.card ≤ (beh h A S).card)
    have hF : F.Nonempty := ⟨∅, by simp [F]⟩
    obtain ⟨S, hSF, hmin⟩ := Finset.exists_min_image F (fun S => (h.β S).ncard) hF
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hSF hmin
    have hSj := hbA S
    obtain ⟨p, hp, hpS⟩ := hbig S (by omega)
    obtain ⟨T, hT, hpT⟩ := tight p hp
    have hTj := hbA T
    obtain ⟨U, I, hUI, hU1, hU2, hIe⟩ := haven_submod h S T (by omega)
    have e1 : beh h A I = beh h A S ∩ beh h A T := by
      ext v; simp only [mem_beh, Finset.mem_inter, hIe, Set.mem_union]; tauto
    have e2 : beh h A S ∪ beh h A T ⊆ beh h A U := by
      intro v; simp only [mem_beh, Finset.mem_union]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, fun h => h2 (hU1 h)⟩
      · exact ⟨h1, fun h => h2 (hU2 h)⟩
    have h1 := hA I
    rw [e1] at h1
    have h2 := Finset.card_le_card e2
    have h3 := Finset.card_union_add_card_inter (beh h A S) (beh h A T)
    have h4 := hmin U (by omega)
    have h5 : h.β U = h.β S := Set.eq_of_subset_of_ncard_le hU1 h4 (Set.toFinite _)
    exact hpT (hU2 (h5 ▸ hpS))

lemma linkage {V : Type*} [Fintype V] {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (k : ℕ)
    (A : Finset V) (hA : Ind h A) (hAk : A.card = k) (P : Set V) (hk : k ≤ θ)
    (hbig : ∀ S : Finset V, S.card < k → ∃ p ∈ P, p ∈ h.β S) :
    ∃ C : V → Set V, (∀ x ∈ A, x ∈ C x ∧ Conn G (C x) ∧ (∃ z ∈ P, z ∈ C x)) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (C x) (C y) := by
  apply menger
  intro T hT
  by_contra hlt
  push Not at hlt
  set S := bd G P Finset.univ T with hS
  have hSθ : S.card ≤ θ := by omega
  have h1 := hA S
  obtain ⟨a, haA, ha⟩ : ∃ a ∈ A, a ∈ h.β S := by
    by_contra hcon
    push Not at hcon
    have : A ⊆ beh h A S := fun a ha => mem_beh.mpr ⟨ha, hcon a ha⟩
    have := Finset.card_le_card this
    omega
  have h2 : h.β S ⊆ (T : Set V) := by
    refine conn_sub (h.conn S hSθ) _ ha (hT haA) ?_
    intro c hc hcT b _ hcb
    by_contra hbT
    exact h.disj S hSθ c (mem_bd.mpr ⟨hcT, Or.inr ⟨b, Finset.mem_univ _, hbT, hcb⟩⟩) hc
  obtain ⟨p, hp, hpS⟩ := hbig S (by omega)
  exact h.disj S hSθ p (mem_bd.mpr ⟨h2 hpS, Or.inl hp⟩) hpS

lemma grow {V : Type*} [Fintype V] {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (K : ℕ)
    (hK : 2 * K ≤ θ) (n : ℕ) : ∀ (C : Set V) (l : List V) (u : V), C.ncard ≤ n → Conn G C → u ∈ C →
      (u :: l).Nodup → List.IsChain G.Adj (u :: l) → (∀ v ∈ l, v ∉ C) →
      (∀ S : Finset V, S.card ≤ K → (∃ v ∈ l, v ∈ h.β S) ∨ h.β S ⊆ C) →
      ∃ l' : List V, l'.Nodup ∧ List.IsChain G.Adj l' ∧
        ∀ S : Finset V, S.card ≤ K → ∃ v ∈ l', v ∈ h.β S := by
  classical
  induction n with
  | zero =>
    intro C l u hC _ hu
    have : C = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    simp [this] at hu
  | succ n ih =>
    intro C l u hC hCc hu hnd hch hlC hS
    by_cases hall : ∀ S : Finset V, S.card ≤ K → ∃ v ∈ u :: l, v ∈ h.β S
    · exact ⟨u :: l, hnd, hch, hall⟩
    push Not at hall
    obtain ⟨S0, hS0, hun⟩ := hall
    have sub : ∀ S : Finset V, S.card ≤ K → (∃ v ∈ u :: l, v ∈ h.β S) ∨ h.β S ⊆ C \ {u} := by
      intro S hSc
      by_cases huS : u ∈ h.β S
      · exact Or.inl ⟨u, by simp, huS⟩
      rcases hS S hSc with ⟨v, hv, hvS⟩ | h1
      · exact Or.inl ⟨v, by simp [hv], hvS⟩
      · right
        intro v hv
        refine ⟨h1 hv, fun e => huS ?_⟩
        rw [Set.mem_singleton_iff] at e
        exact e ▸ hv
    have h0 : h.β S0 ⊆ C \ {u} := by
      rcases sub S0 hS0 with ⟨v, hv, hvS⟩ | h1
      · exact absurd hvS (hun v hv)
      · exact h1
    obtain ⟨c, hc⟩ := h.ne S0 (by omega)
    have hcR := h0 hc
    have hC'R : Comp G (C \ {u}) c ⊆ C \ {u} := comp_sub hcR
    obtain ⟨w, hw, hwu⟩ : ∃ w ∈ Comp G (C \ {u}) c, G.Adj w u := by
      by_contra hcon
      push Not at hcon
      have := conn_sub hCc (Comp G (C \ {u}) c) hcR.1 comp_self (by
        intro a _ ha b hb hab
        have hbu : b ≠ u := fun e => hcon a ha (e ▸ hab)
        exact comp_closed hcR ha ⟨hb, hbu⟩ hab)
      exact (hC'R (this hu)).2 rfl
    have hwR := hC'R hw
    refine ih (Comp G (C \ {u}) c) (u :: l) w ?_ comp_conn hw ?_ ?_ ?_ ?_
    · have h1 : (Comp G (C \ {u}) c).ncard ≤ (C \ {u}).ncard :=
        Set.ncard_le_ncard hC'R (Set.toFinite _)
      have h2 := Set.ncard_diff_singleton_add_one hu (Set.toFinite _)
      omega
    · rw [List.nodup_cons]
      refine ⟨?_, hnd⟩
      rw [List.mem_cons]
      rintro (e | e)
      · exact hwR.2 e
      · exact hlC w e hwR.1
    · exact List.isChain_cons_cons.mpr ⟨hwu, hch⟩
    · intro v hv hvC
      have := hC'R hvC
      rcases List.mem_cons.mp hv with e | e
      · exact this.2 e
      · exact hlC v e this.1
    · intro S hSc
      rcases sub S hSc with h1 | h1
      · exact Or.inl h1
      right
      have hcc : (S ∪ S0).card ≤ θ := (Finset.card_union_le _ _).trans (by omega)
      obtain ⟨x, hx⟩ := h.ne _ hcc
      have hx1 := h.anti S _ Finset.subset_union_left hcc hx
      have hx2 := h.anti S0 _ Finset.subset_union_right hcc hx
      exact conn_sub_comp hcR (h.conn S (by omega)) h1 hx1
        (conn_sub_comp hcR (h.conn S0 (by omega)) h0 hc comp_self hx2)

lemma list_conn {V : Type*} {G : SimpleGraph V} (l : List V) (hl : List.IsChain G.Adj l) :
    Conn G {v | v ∈ l} := by
  induction l with
  | nil => intro u hu; simp at hu
  | cons a l ih =>
    cases l with
    | nil => simpa using conn_singleton a
    | cons b l =>
      rw [List.isChain_cons_cons] at hl
      have := conn_union_adj (conn_singleton (G := G) a) (ih hl.2) rfl
        (show b ∈ {v | v ∈ b :: l} by simp) hl.1
      have e : {v | v ∈ a :: b :: l} = {a} ∪ {v | v ∈ b :: l} := by
        ext v; simp
      rw [e]; exact this

lemma prefix_split {V : Type*} (Q : List V → Prop) (l : List V) (hn : ¬ Q []) (hl : Q l) :
    ∃ l1 a r, l = l1 ++ a :: r ∧ Q (l1 ++ [a]) ∧ ¬ Q l1 := by
  induction l using List.reverseRecOn with
  | nil => exact absurd hl hn
  | append_singleton l a ih =>
    by_cases h : Q l
    · obtain ⟨l1, b, r, h1, h2, h3⟩ := ih h
      exact ⟨l1, b, r ++ [a], by simp [h1], h2, h3⟩
    · exact ⟨l, a, [], by simp, hl, h⟩

lemma split {V : Type*} [Fintype V] {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (k : ℕ)
    (hk : 1 ≤ k) (m : ℕ) : ∀ l : List V, m * k ≤ θ → l.Nodup → List.IsChain G.Adj l →
      (∀ S : Finset V, S.card < m * k → ∃ v ∈ l, v ∈ h.β S) →
      ∃ P : ℕ → Set V, (∀ i < m, Conn G (P i) ∧ (∀ v ∈ P i, v ∈ l) ∧
        ∀ S : Finset V, S.card < k → ∃ v ∈ P i, v ∈ h.β S) ∧
        ∀ i < m, ∀ j < m, i ≠ j → Disjoint (P i) (P j) := by
  classical
  induction m with
  | zero => intro l _ _ _ _; exact ⟨fun _ => ∅, by simp, by simp⟩
  | succ m ih =>
    intro l hmk hnd hch hl
    have e : (m + 1) * k = m * k + k := by ring
    rw [e] at hmk hl
    obtain ⟨l1, a, r, rfl, h2, h3⟩ := prefix_split
      (fun l => ∀ S : Finset V, S.card < k → ∃ v ∈ l, v ∈ h.β S) l
      (fun hh => by obtain ⟨v, hv, _⟩ := hh ∅ (by rw [Finset.card_empty]; omega); simp at hv)
      (fun S hS => hl S (by omega))
    push Not at h3
    obtain ⟨S1, hS1, hS1'⟩ := h3
    have hnd' := hnd
    rw [List.nodup_append] at hnd'
    obtain ⟨n1, n2, n3⟩ := hnd'
    rw [List.nodup_cons] at n2
    have hch' : List.IsChain G.Adj ((l1 ++ [a]) ++ r) := by simpa using hch
    obtain ⟨P, hP, hPd⟩ := ih r (by omega) n2.2 (List.IsChain.right_of_append hch') (by
      intro S hS
      have hc : (insert a (S ∪ S1)).card ≤ S.card + S1.card + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1)
      obtain ⟨v, hv, hvS⟩ := hl (insert a (S ∪ S1)) (by omega)
      have v1 := h.anti S (insert a (S ∪ S1)) (by
        intro x hx; simp [hx]) (by omega) hvS
      have v2 := h.anti S1 (insert a (S ∪ S1)) (by
        intro x hx; simp [hx]) (by omega) hvS
      have v3 : v ≠ a := by
        rintro rfl
        exact h.disj _ (by omega) v (Finset.mem_insert_self _ _) hvS
      refine ⟨v, ?_, v1⟩
      rw [List.mem_append, List.mem_cons] at hv
      rcases hv with hv | hv | hv
      · exact absurd v2 (hS1' v hv)
      · exact absurd hv v3
      · exact hv)
    have hd : ∀ i < m, Disjoint {v | v ∈ l1 ++ [a]} (P i) := by
      intro i hi
      rw [Set.disjoint_left]
      intro v hv hvP
      have hvr := (hP i hi).2.1 v hvP
      simp only [Set.mem_setOf_eq, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | hv
      · exact n3 v hv v (List.mem_cons_of_mem _ hvr) rfl
      · exact n2.1 (hv ▸ hvr)
    refine ⟨fun i => match i with
      | 0 => {v | v ∈ l1 ++ [a]}
      | i + 1 => P i, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        refine ⟨list_conn _ (List.IsChain.left_of_append hch'), ?_, h2⟩
        intro v hv
        simp only [Set.mem_setOf_eq, List.mem_append, List.mem_singleton] at hv
        simp only [List.mem_append, List.mem_cons]; tauto
      | succ i =>
        obtain ⟨p1, p2, p3⟩ := hP i (by omega)
        exact ⟨p1, fun v hv => by simp [p2 v hv], p3⟩
    · intro i hi j hj hij
      cases i with
      | zero => cases j with
        | zero => exact absurd rfl hij
        | succ j => exact hd j (by omega)
      | succ i => cases j with
        | zero => exact (hd i (by omega)).symm
        | succ j => exact hPd i (by omega) j (by omega) (by omega)

lemma big_sets {V : Type*} [Fintype V] {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (k m : ℕ)
    (hk : 1 ≤ k) (hm : 2 * (m * k) ≤ θ) (hG : Conn G (h.β ∅)) :
      ∃ P : ℕ → Set V, (∀ i < m, Conn G (P i) ∧
        ∀ S : Finset V, S.card < k → ∃ v ∈ P i, v ∈ h.β S) ∧
        ∀ i < m, ∀ j < m, i ≠ j → Disjoint (P i) (P j) := by
  obtain ⟨u, hu⟩ := h.ne ∅ (by simp)
  obtain ⟨l, h1, h2, h3⟩ := grow h (m * k) hm _ (h.β ∅) [] u le_rfl hG hu (by simp) (by simp)
    (by simp) (fun S hS => Or.inr (h.anti ∅ S (by simp) (by omega)))
  obtain ⟨P, hP, hd⟩ := split h k hk m l (by omega) h1 h2 (fun S hS => h3 S (by omega))
  exact ⟨P, fun i hi => ⟨(hP i hi).1, (hP i hi).2.2⟩, hd⟩

open Classical in
noncomputable def rho {W : Type*} (D : ℕ → Set W) (r : ℕ → W) (J : Finset ℕ) (w : W) : W :=
  if h : ∃ j ∈ J, w ∈ D j then r h.choose else w

lemma rho_mem {W : Type*} {D : ℕ → Set W} {r : ℕ → W} {J : Finset ℕ}
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (D i) (D j)) {w : W} {j : ℕ} (hj : j ∈ J)
    (hw : w ∈ D j) : rho D r J w = r j := by
  have h : ∃ j ∈ J, w ∈ D j := ⟨j, hj, hw⟩
  unfold rho
  rw [dif_pos h]
  have := h.choose_spec
  by_contra hne
  have hne' : h.choose ≠ j := fun e => hne (by rw [e])
  exact Set.disjoint_left.mp (hd _ this.1 _ hj hne') this.2 hw

lemma rho_not {W : Type*} {D : ℕ → Set W} {r : ℕ → W} {J : Finset ℕ}
    {w : W} (hw : ∀ j ∈ J, w ∉ D j) : rho D r J w = w := by
  unfold rho
  rw [dif_neg]
  rintro ⟨j, hj, h⟩; exact hw j hj h

def Quo {W : Type*} (H : SimpleGraph W) (ρ : W → W) : SimpleGraph W where
  Adj u v := u ≠ v ∧ ∃ a b, ρ a = u ∧ ρ b = v ∧ H.Adj a b
  symm := ⟨by
    rintro u v ⟨h, a, b, h1, h2, h3⟩
    exact ⟨h.symm, b, a, h2, h1, h3.symm⟩⟩
  loopless := ⟨by rintro u ⟨h, _⟩; exact h rfl⟩

lemma quo_conn {W : Type*} {H : SimpleGraph W} {ρ : W → W}
    (hf : ∀ u v, ρ u = ρ v → Relation.ReflTransGen
      (fun a b => H.Adj a b ∧ ρ a = ρ u ∧ ρ b = ρ u) u v)
    {C : Set W} (hC : Conn (Quo H ρ) C) : Conn H (ρ ⁻¹' C) := by
  have hf' : ∀ u v, ρ u ∈ C → ρ u = ρ v → Relation.ReflTransGen
      (fun a b => H.Adj a b ∧ a ∈ ρ ⁻¹' C ∧ b ∈ ρ ⁻¹' C) u v := by
    intro u v hu huv
    have := hf u v huv
    clear huv
    induction this with
    | refl => exact .refl
    | tail _ h ih =>
      exact ih.tail ⟨h.1, by simpa [h.2.1] using hu, by simpa [h.2.2] using hu⟩
  intro u hu v hv
  have p := hC (ρ u) hu (ρ v) hv
  have key : ∀ y, Relation.ReflTransGen (fun a b => (Quo H ρ).Adj a b ∧ a ∈ C ∧ b ∈ C) (ρ u) y →
      ∀ w, ρ w = y → Relation.ReflTransGen
        (fun a b => H.Adj a b ∧ a ∈ ρ ⁻¹' C ∧ b ∈ ρ ⁻¹' C) u w := by
    intro y hy
    induction hy with
    | refl => intro w hw; exact hf' u w hu hw.symm
    | tail _ h ih =>
      intro w hw
      obtain ⟨⟨_, a, b, ha, hb, hab⟩, h1, h2⟩ := h
      have hbC : ρ b ∈ C := by rw [hb]; exact h2
      have haC : ρ a ∈ C := by rw [ha]; exact h1
      exact ((ih a ha).tail ⟨hab, haC, hbC⟩).trans (hf' b w hbC (hb.trans hw.symm))
  exact key _ p v rfl

lemma rooted_step {W : Type*} [Fintype W] (H : SimpleGraph W) (X : Finset W) (D : ℕ → Set W)
    (r : ℕ → W) (J0 : Finset ℕ) (hr : ∀ j ∈ J0, r j ∈ D j) (hc : ∀ j ∈ J0, Conn H (D j))
    (hd : ∀ i ∈ J0, ∀ j ∈ J0, i ≠ j → Disjoint (D i) (D j))
    (ha : ∀ i ∈ J0, ∀ j ∈ J0, i ≠ j → ∃ a ∈ D i, ∃ b ∈ D j, H.Adj a b)
    (hXD : ∀ x ∈ X, ∀ j ∈ J0, x ∉ D j)
    (hreal : ∀ A : Finset W, X ⊆ A → (bd H ∅ Finset.univ A).card < X.card →
      ∀ j ∈ J0, ∃ v ∈ D j, v ∈ A) (s : ℕ) :
    ∀ J ⊆ J0, (s + 1) * (X.card + 1) ≤ J.card →
      (∀ A : Finset W, X ⊆ A →
        X.card ≤ s + (bd (Quo H (rho D r J)) {w | ∃ j ∈ J, w = r j} Finset.univ A).card) →
      ∃ J' ⊆ J0, ∀ A : Finset W, X ⊆ A →
        X.card ≤ (bd (Quo H (rho D r J')) {w | ∃ j ∈ J', w = r j} Finset.univ A).card := by
  classical
  induction s with
  | zero => intro J hJ _ h; exact ⟨J, hJ, by simpa using h⟩
  | succ s ih =>
    intro J hJ hJc hm
    have hexp : (s + 1 + 1) * (X.card + 1) = (s + 1) * (X.card + 1) + (X.card + 1) := by ring
    rw [hexp] at hJc
    have hJc2 : X.card + 1 ≤ J.card := (Nat.le_add_left _ _).trans hJc
    by_cases hstep : ∀ A : Finset W, X ⊆ A →
        X.card ≤ s + (bd (Quo H (rho D r J)) {w | ∃ j ∈ J, w = r j} Finset.univ A).card
    · exact ih J hJ (by omega) hstep
    push Not at hstep
    set b1 := bd (Quo H (rho D r J)) {w | ∃ j ∈ J, w = r j} Finset.univ with hb1
    let F : Finset (Finset W) := Finset.univ.filter
      (fun A => X ⊆ A ∧ s + (b1 A).card < X.card)
    have hF : F.Nonempty := by
      obtain ⟨A, h1, h2⟩ := hstep
      exact ⟨A, by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, h2⟩⟩
    obtain ⟨A, hAF, hmax⟩ := Finset.exists_max_image F Finset.card hF
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hAF hmax
    obtain ⟨hXA, hAc⟩ := hAF
    let K := J.filter (fun j => r j ∈ A)
    have rinj : ∀ i ∈ J0, ∀ j ∈ J0, r i = r j → i = j := by
      intro i hi j hj hij
      by_contra hne
      exact Set.disjoint_left.mp (hd i hi j hj hne) (hr i hi) (hij ▸ hr j hj)
    have hK : K.card ≤ (b1 A).card := by
      apply Finset.card_le_card_of_injOn r
      · intro j hj
        have hj := Finset.mem_filter.mp hj
        exact mem_bd.mpr ⟨hj.2, Or.inl ⟨j, hj.1, rfl⟩⟩
      · intro i hi j hj hij
        exact rinj i (hJ (Finset.mem_filter.mp hi).1) j (hJ (Finset.mem_filter.mp hj).1) hij
    have hJ' : J \ K ⊆ J0 := Finset.sdiff_subset.trans hJ
    have hJ'c : (J \ K).card + K.card = J.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    refine ih (J \ K) hJ' (by omega) ?_
    intro B hXB
    by_contra hBc
    push Not at hBc
    set b2 := bd (Quo H (rho D r (J \ K))) {w | ∃ j ∈ J \ K, w = r j} Finset.univ B with hb2
    have dJ : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (D i) (D j) :=
      fun i hi j hj => hd i (hJ hi) j (hJ hj)
    have dJ' : ∀ i ∈ J \ K, ∀ j ∈ J \ K, i ≠ j → Disjoint (D i) (D j) :=
      fun i hi j hj => hd i (hJ' hi) j (hJ' hj)
    -- a clean index
    have hJKc : X.card + 1 ≤ (J \ K).card := by
      have h1 : X.card + 1 ≤ (s + 1) * (X.card + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    obtain ⟨i0, hi0, hi0B⟩ : ∃ i ∈ J \ K, r i ∉ B := by
      by_contra hcon
      push Not at hcon
      have : (J \ K).card ≤ b2.card := by
        apply Finset.card_le_card_of_injOn r
        · intro j hj
          exact mem_bd.mpr ⟨hcon j hj, Or.inl ⟨j, hj, rfl⟩⟩
        · intro i hi j hj hij
          exact rinj i (hJ' hi) j (hJ' hj) hij
      omega
    -- vertices of K-sets are ordinary in the second quotient
    have ordK : ∀ j ∈ K, ∀ v ∈ D j, rho D r (J \ K) v = v := by
      intro j hj v hv
      apply rho_not
      intro i hi hvi
      have hi' := Finset.mem_sdiff.mp hi
      have hne : i ≠ j := fun e => hi'.2 (e ▸ hj)
      exact Set.disjoint_left.mp (hd i (hJ' hi) j (hJ (Finset.mem_filter.mp hj).1) hne) hvi hv
    let B' : Finset W := B.filter (fun v => ∀ j ∈ K, v ∉ D j) ∪
      (K.filter (fun j => ∃ v ∈ D j, v ∈ B)).image r
    have memB' : ∀ v, v ∈ B' ↔ (v ∈ B ∧ ∀ j ∈ K, v ∉ D j) ∨
        ∃ j ∈ K, (∃ v ∈ D j, v ∈ B) ∧ r j = v := by
      intro v
      simp only [B', Finset.mem_union, Finset.mem_filter, Finset.mem_image, and_assoc]
    have KJ : ∀ j ∈ K, j ∈ J := fun j hj => (Finset.mem_filter.mp hj).1
    have hXB' : X ⊆ B' := by
      intro x hx
      exact (memB' x).2 (Or.inl ⟨hXB hx, fun j hj => hXD x hx j (hJ (KJ j hj))⟩)
    have hbdB' : b1 B' ⊆ b2.image (rho D r J) := by
      intro a haa
      obtain ⟨haB, haZ⟩ := mem_bd.mp haa
      rw [Finset.mem_image]
      rcases (memB' a).1 haB with ⟨haB1, haK⟩ | ⟨j, hj, ⟨v, hvD, hvB⟩, rfl⟩
      · -- ordinary a
        rcases haZ with ⟨j, hj, rfl⟩ | ⟨b, _, hbB, hab, a', b', ha', hb', hab'⟩
        · have hjK : j ∉ K := fun hjK => haK j hjK (hr j (hJ hj))
          exact ⟨r j, mem_bd.mpr ⟨haB1, Or.inl ⟨j, Finset.mem_sdiff.mpr ⟨hj, hjK⟩, rfl⟩⟩,
            rho_mem dJ hj (hr j (hJ hj))⟩
        · -- a in quotient; rho a = a
          have haa : rho D r J a = a := by
            by_cases h : ∃ j ∈ J, a' ∈ D j
            · obtain ⟨j, hj, h⟩ := h
              have : a = r j := by rw [← ha']; exact rho_mem dJ hj h
              rw [this]; exact rho_mem dJ hj (hr j (hJ hj))
            · push Not at h
              have : a = a' := by rw [← ha']; exact rho_not h
              rw [this]; exact rho_not h
          -- first quotient image of a' in second quotient is a
          have ha2 : rho D r (J \ K) a' = a := by
            by_cases h : ∃ j ∈ J, a' ∈ D j
            · obtain ⟨j, hj, h⟩ := h
              have e : a = r j := by rw [← ha']; exact rho_mem dJ hj h
              have hjK : j ∉ K := fun hjK => haK j hjK (e ▸ hr j (hJ hj))
              rw [e]; exact rho_mem dJ' (Finset.mem_sdiff.mpr ⟨hj, hjK⟩) h
            · push Not at h
              have : a = a' := by rw [← ha']; exact rho_not h
              rw [this]; exact rho_not (fun j hj => h j (Finset.mem_sdiff.mp hj).1)
          refine ⟨a, mem_bd.mpr ⟨haB1, Or.inr ⟨rho D r (J \ K) b', Finset.mem_univ _, ?_, ?_⟩⟩, haa⟩
          · intro hbad
            apply hbB
            rw [memB']
            by_cases h : ∃ j ∈ J, b' ∈ D j
            · obtain ⟨j, hj, h⟩ := h
              have e : b = r j := by rw [← hb']; exact rho_mem dJ hj h
              by_cases hjK : j ∈ K
              · right
                rw [ordK j hjK b' h] at hbad
                exact ⟨j, hjK, ⟨b', h, hbad⟩, e.symm⟩
              · left
                rw [rho_mem dJ' (Finset.mem_sdiff.mpr ⟨hj, hjK⟩) h] at hbad
                rw [e]
                refine ⟨hbad, fun i hi hri => ?_⟩
                have hne : j ≠ i := fun e => hjK (e ▸ hi)
                exact Set.disjoint_left.mp (dJ j hj i (KJ i hi) hne) (hr j (hJ hj)) hri
            · push Not at h
              have e : b = b' := by rw [← hb']; exact rho_not h
              rw [rho_not (fun j hj => h j (Finset.mem_sdiff.mp hj).1)] at hbad
              left; rw [e]
              exact ⟨hbad, fun i hi => h i (KJ i hi)⟩
          · refine ⟨?_, a', b', ha2, rfl, hab'⟩
            intro e
            -- a = rho2 b' ; then rho1 b' = rho1 a = a, contradiction
            apply hab
            rw [← hb']
            by_cases h : ∃ j ∈ J, b' ∈ D j
            · obtain ⟨j, hj, h⟩ := h
              by_cases hjK : j ∈ K
              · rw [ordK j hjK b' h] at e
                exact absurd (e ▸ h) (haK j hjK)
              · rw [rho_mem dJ' (Finset.mem_sdiff.mpr ⟨hj, hjK⟩) h] at e
                rw [e, rho_mem dJ hj h]
            · push Not at h
              rw [rho_not (fun j hj => h j (Finset.mem_sdiff.mp hj).1)] at e
              rw [e, rho_not h]
      · -- contracted representative
        have hjJ := KJ j hj
        suffices hs : ∃ w ∈ D j, w ∈ b2 by
          obtain ⟨w, hw, hwb⟩ := hs
          exact ⟨w, hwb, rho_mem dJ hjJ hw⟩
        by_contra hcon
        push Not at hcon
        have hstay : ∀ w ∈ D j, w ∈ B → ∀ c, H.Adj w c → rho D r (J \ K) c ∈ B := by
          intro w hw hwB c hwc
          by_contra hcB
          apply hcon w hw
          refine mem_bd.mpr ⟨hwB, Or.inr ⟨_, Finset.mem_univ _, hcB, ?_, w, c, ordK j hj w hw, rfl, hwc⟩⟩
          intro e; exact hcB (e ▸ hwB)
        have hsub : D j ⊆ (B : Set W) := by
          refine conn_sub (hc j (hJ hjJ)) _ hvD hvB ?_
          intro w hw hwB c hcD hwc
          have := hstay w hw hwB c hwc
          rwa [ordK j hj c hcD] at this
        have hne : j ≠ i0 := fun e => (Finset.mem_sdiff.mp hi0).2 (e ▸ hj)
        obtain ⟨p, hp, q, hq, hpq⟩ := ha j (hJ hjJ) i0 (hJ' hi0) hne
        have := hstay p hp (hsub hp) q hpq
        rw [rho_mem dJ' hi0 hq] at this
        exact hi0B this
    have hB'c : (b1 B').card ≤ b2.card :=
      (Finset.card_le_card hbdB').trans Finset.card_image_le
    have hsm := bd_submod (Quo H (rho D r J)) {w | ∃ j ∈ J, w = r j} Finset.univ A B'
    have hlow := hm (A ∩ B') (Finset.subset_inter hXA hXB')
    rw [← hb1] at hsm
    have hB'A : B' ⊆ A := by
      have h1 := hmax (A ∪ B') ⟨hXA.trans Finset.subset_union_left, by omega⟩
      have h2 : A = A ∪ B' := Finset.eq_of_subset_of_card_le Finset.subset_union_left h1
      rw [h2]; exact Finset.subset_union_right
    have hclean : ∀ j ∈ J \ K, r j ∉ B := by
      intro j hj hjB
      have hj' := Finset.mem_sdiff.mp hj
      apply hj'.2
      refine Finset.mem_filter.mpr ⟨hj'.1, hB'A ((memB' _).2 (Or.inl ⟨hjB, fun i hi hri => ?_⟩))⟩
      have hne : j ≠ i := fun e => hj'.2 (e ▸ hi)
      exact Set.disjoint_left.mp (dJ j hj'.1 i (KJ i hi) hne) (hr j (hJ hj'.1)) hri
    let B2 := B.filter (fun v => ∀ j ∈ J \ K, v ∉ D j)
    have hXB2 : X ⊆ B2 := fun x hx =>
      Finset.mem_filter.mpr ⟨hXB hx, fun j hj => hXD x hx j (hJ' hj)⟩
    have hB2 : bd H ∅ Finset.univ B2 ⊆ b2 := by
      intro a haa
      obtain ⟨h1, h2⟩ := mem_bd.mp haa
      obtain ⟨haB, haD⟩ := Finset.mem_filter.mp h1
      rcases h2 with h2 | ⟨b, _, hb, hab⟩
      · exact absurd h2 (Set.notMem_empty _)
      have hbB : rho D r (J \ K) b ∉ B := by
        by_cases h : ∃ j ∈ J \ K, b ∈ D j
        · obtain ⟨j, hj, h⟩ := h
          rw [rho_mem dJ' hj h]; exact hclean j hj
        · push Not at h
          rw [rho_not h]
          exact fun hbB => hb (Finset.mem_filter.mpr ⟨hbB, h⟩)
      refine mem_bd.mpr ⟨haB, Or.inr ⟨_, Finset.mem_univ _, hbB, ?_, a, b, rho_not haD, rfl, hab⟩⟩
      intro e; exact hbB (e ▸ haB)
    have hB2c := Finset.card_le_card hB2
    obtain ⟨v, hv, hvB⟩ := hreal B2 hXB2 (by omega) i0 (hJ' hi0)
    exact (Finset.mem_filter.mp hvB).2 i0 hi0 hv

lemma rooted {W : Type*} [Fintype W] (H : SimpleGraph W) (X : Finset W) (D : ℕ → Set W)
    (J0 : Finset ℕ) (hne : ∀ j ∈ J0, (D j).Nonempty) (hc : ∀ j ∈ J0, Conn H (D j))
    (hd : ∀ i ∈ J0, ∀ j ∈ J0, i ≠ j → Disjoint (D i) (D j))
    (ha : ∀ i ∈ J0, ∀ j ∈ J0, i ≠ j → ∃ a ∈ D i, ∃ b ∈ D j, H.Adj a b)
    (hXD : ∀ x ∈ X, ∀ j ∈ J0, x ∉ D j)
    (hreal : ∀ A : Finset W, X ⊆ A → (bd H ∅ Finset.univ A).card < X.card →
      ∀ j ∈ J0, ∃ v ∈ D j, v ∈ A) (hcard : (X.card + 1) * (X.card + 1) ≤ J0.card) :
    ∃ C : W → Set W, (∀ x ∈ X, x ∈ C x ∧ Conn H (C x) ∧ ∃ j ∈ J0, D j ⊆ C x) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (C x) (C y) := by
  classical
  have hex : ∀ j, ∃ w : W, j ∈ J0 → w ∈ D j := by
    intro j
    by_cases hj : j ∈ J0
    · obtain ⟨w, hw⟩ := hne j hj; exact ⟨w, fun _ => hw⟩
    · have : J0.Nonempty := Finset.card_pos.mp (by nlinarith)
      obtain ⟨i, hi⟩ := this
      obtain ⟨w, _⟩ := hne i hi
      exact ⟨w, fun h => absurd h hj⟩
  choose r hr using hex
  obtain ⟨J, hJ, hm⟩ := rooted_step H X D r J0 hr hc hd ha hXD hreal X.card J0 subset_rfl hcard
    (fun A _ => by omega)
  obtain ⟨C, hC, hCd⟩ := menger _ _ X hm
  have dJ : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (D i) (D j) :=
    fun i hi j hj => hd i (hJ hi) j (hJ hj)
  refine ⟨fun x => rho D r J ⁻¹' C x, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2, z, ⟨j, hj, rfl⟩, hz⟩ := hC x hx
    refine ⟨?_, quo_conn ?_ h2, j, hJ hj, ?_⟩
    · show rho D r J x ∈ C x
      rw [rho_not (fun j hj => hXD x hx j (hJ hj))]; exact h1
    · intro u v huv
      by_cases hu : ∃ j ∈ J, u ∈ D j
      · obtain ⟨j, hj, hu⟩ := hu
        have e1 := rho_mem (r := r) dJ hj hu
        have hv : v ∈ D j := by
          by_cases hv : ∃ i ∈ J, v ∈ D i
          · obtain ⟨i, hi, hv⟩ := hv
            have e2 := rho_mem (r := r) dJ hi hv
            by_cases hij : i = j
            · exact hij ▸ hv
            · exact absurd (e2 ▸ hr i (hJ hi)) (fun h => by
                have : r i ∈ D j := by rw [← e2, ← huv, e1]; exact hr j (hJ hj)
                exact Set.disjoint_left.mp (dJ i hi j hj hij) (hr i (hJ hi)) this)
          · push Not at hv
            rw [e1, rho_not hv] at huv
            rw [← huv]; exact hr j (hJ hj)
        have p := hc j (hJ hj) u hu v hv
        clear huv hv
        induction p with
        | refl => exact .refl
        | tail _ h ih =>
          exact ih.tail ⟨h.1, by rw [e1, rho_mem dJ hj h.2.1], by rw [e1, rho_mem dJ hj h.2.2]⟩
      · push Not at hu
        by_cases hv : ∃ i ∈ J, v ∈ D i
        · obtain ⟨i, hi, hv⟩ := hv
          rw [rho_not hu, rho_mem dJ hi hv] at huv
          exact absurd (huv ▸ hr i (hJ hi)) (hu i hi)
        · push Not at hv
          rw [rho_not hu, rho_not hv] at huv
          rw [huv]
    · intro w hw
      show rho D r J w ∈ C x
      rw [rho_mem dJ hj hw]; exact hz
  · intro x hx y hy hxy
    exact Disjoint.preimage _ (hCd x hx y hy hxy)

lemma transversal (m L : ℕ) : ∃ K : ℕ, ∀ (ι α V : Type) (E : Finset ι), E.card ≤ L →
    ∀ (F : ι → α → Set V) (T : ι → Finset α), (∀ e ∈ E, K ≤ (T e).card) →
    (∃ f : ι → Option α, (∀ e ∈ E, ∃ a ∈ T e, f e = some a) ∧ ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' →
      ∀ a b, f e = some a → f e' = some b → Disjoint (F e a) (F e' b)) ∨
    ∃ e ∈ E, ∃ e' ∈ E, e ≠ e' ∧ ∃ T1 ⊆ T e, ∃ T2 ⊆ T e', T1.card = m ∧ T2.card = m ∧
      ∀ a ∈ T1, ∀ b ∈ T2, ¬ Disjoint (F e a) (F e' b) := by
  classical
  induction L with
  | zero =>
    refine ⟨0, fun ι α V E hE F T _ => Or.inl ⟨fun _ => none, ?_, ?_⟩⟩ <;>
    · have : E = ∅ := Finset.card_eq_zero.mp (by omega)
      subst this; simp
  | succ L ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨L * m + m * K + m + 1, fun ι α V E hE F T hT => ?_⟩
    by_cases hE0 : E = ∅
    · subst hE0; exact Or.inl ⟨fun _ => none, by simp, by simp⟩
    obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
    have hEc := Finset.card_erase_add_one he0
    let N : α → ι → Finset α := fun q f => (T f).filter (fun b => Disjoint (F e0 q) (F f b))
    by_cases hq : ∃ q ∈ T e0, ∀ f ∈ E.erase e0, K ≤ (N q f).card
    · obtain ⟨q, hq, hqN⟩ := hq
      rcases hK ι α V (E.erase e0) (by omega) F (N q) hqN with ⟨f, hf, hfd⟩ | hbad
      · left
        refine ⟨fun e => if e = e0 then some q else f e, ?_, ?_⟩
        · intro e he
          by_cases h : e = e0
          · subst h; exact ⟨q, hq, by simp⟩
          · obtain ⟨a, ha, hfa⟩ := hf e (Finset.mem_erase.mpr ⟨h, he⟩)
            exact ⟨a, (Finset.mem_filter.mp ha).1, by simp [h, hfa]⟩
        · have key : ∀ e ∈ E, e ≠ e0 → ∀ b, f e = some b → Disjoint (F e0 q) (F e b) := by
            intro e he h b hb
            obtain ⟨a, ha, hfa⟩ := hf e (Finset.mem_erase.mpr ⟨h, he⟩)
            rw [hfa] at hb
            cases hb
            exact (Finset.mem_filter.mp ha).2
          intro e he e' he' hne a b hea heb
          by_cases h : e = e0
          · have h' : e' ≠ e0 := fun h' => hne (h.trans h'.symm)
            simp only [if_pos h, Option.some.injEq] at hea
            simp only [if_neg h'] at heb
            rw [h, ← hea]; exact key e' he' h' b heb
          · simp only [if_neg h] at hea
            by_cases h' : e' = e0
            · simp only [if_pos h', Option.some.injEq] at heb
              rw [h', ← heb]; exact (key e he h a hea).symm
            · simp only [if_neg h'] at heb
              exact hfd e (Finset.mem_erase.mpr ⟨h, he⟩) e' (Finset.mem_erase.mpr ⟨h', he'⟩) hne
                a b hea heb
      · right
        obtain ⟨e, he, e', he', hne, T1, hT1, T2, hT2, h⟩ := hbad
        exact ⟨e, Finset.mem_of_mem_erase he, e', Finset.mem_of_mem_erase he', hne, T1,
          hT1.trans (Finset.filter_subset _ _), T2, hT2.trans (Finset.filter_subset _ _), h⟩
    · right
      push Not at hq
      have hex : ∀ q, ∃ f, q ∈ T e0 → f ∈ E.erase e0 ∧ (N q f).card < K := by
        intro q
        by_cases h : q ∈ T e0
        · obtain ⟨f, hf⟩ := hq q h; exact ⟨f, fun _ => hf⟩
        · exact ⟨e0, fun h' => absurd h' h⟩
      choose g hg using hex
      have h0 := hT e0 he0
      have hlt : (E.erase e0).card * m < (T e0).card := by
        have : (E.erase e0).card * m ≤ L * m := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨f, hf, hfc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (fun q hq => (hg q hq).1) hlt
      obtain ⟨T1, hT1, hT1c⟩ := Finset.exists_subset_card_eq hfc.le
      have hT1' : ∀ q ∈ T1, q ∈ T e0 ∧ g q = f := fun q hq => Finset.mem_filter.mp (hT1 hq)
      have hb : (T1.biUnion (fun q => N q f)).card ≤ m * K := by
        rw [← hT1c]
        apply Finset.card_biUnion_le_card_mul
        intro q hq
        obtain ⟨h1, h2⟩ := hT1' q hq
        have := (hg q h1).2
        rw [h2] at this; exact this.le
      have hfT := hT f (Finset.mem_of_mem_erase hf)
      have hsd := Finset.le_card_sdiff (T1.biUnion (fun q => N q f)) (T f)
      obtain ⟨T2, hT2, hT2c⟩ := Finset.exists_subset_card_eq
        (show m ≤ (T f \ T1.biUnion (fun q => N q f)).card by omega)
      refine ⟨e0, he0, f, Finset.mem_of_mem_erase hf, (Finset.ne_of_mem_erase hf).symm, T1,
        fun q hq => (hT1' q hq).1, T2, hT2.trans Finset.sdiff_subset, hT1c, hT2c, ?_⟩
      intro a ha b hb' hdis
      have h1 := Finset.mem_sdiff.mp (hT2 hb')
      exact h1.2 (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨h1.1, hdis⟩⟩)

def Hg {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj p q := G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
  symm := ⟨by
    rintro p q (h | ⟨h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by
    rintro p (h | ⟨_, h⟩)
    · exact G.loopless.irrefl _ h
    · exact h rfl⟩

def lay {V : Type*} (S : Set V) (b : Bool) : Set (V × Bool) := {p | p.1 ∈ S ∧ p.2 = b}

lemma lay_conn {V : Type*} {G : SimpleGraph V} {S : Set V} (hS : Conn G S) (b : Bool) :
    Conn (Hg G) (lay S b) := by
  rintro ⟨u, bu⟩ ⟨hu, hbu⟩ ⟨v, bv⟩ ⟨hv, hbv⟩
  simp only at hu hv hbu hbv
  subst hbu; subst hbv
  have p := hS u hu v hv
  clear hv
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨Or.inl h.1, ⟨h.2.1, rfl⟩, ⟨h.2.2, rfl⟩⟩

lemma lay_twin {V : Type*} {G : SimpleGraph V} {S T : Set V} (hS : Conn G S) (hT : Conn G T)
    {c : V} (h1 : c ∈ S) (h2 : c ∈ T) : Conn (Hg G) (lay S false ∪ lay T true) :=
  conn_union_adj (a := (c, false)) (b := (c, true)) (lay_conn hS _) (lay_conn hT _)
    ⟨h1, rfl⟩ ⟨h2, rfl⟩ (Or.inr ⟨rfl, by simp⟩)

lemma enum {α : Type*} (T : Finset α) (M : ℕ) (hM : 1 ≤ M) (hT : T.card = M) :
    ∃ a : ℕ → α, (∀ i < M, a i ∈ T) ∧ ∀ i < M, ∀ j < M, a i = a j → i = j := by
  obtain ⟨a0, _⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  let e := T.equivFinOfCardEq hT
  refine ⟨fun i => if h : i < M then (e.symm ⟨i, h⟩ : α) else a0, ?_, ?_⟩
  · intro i hi; simp only [dif_pos hi]; exact (e.symm ⟨i, hi⟩).2
  · intro i hi j hj h
    simp only [dif_pos hi, dif_pos hj] at h
    have := e.symm.injective (Subtype.ext h)
    simpa using this

lemma model (M q : ℕ) (hM : 1 ≤ M) : ∃ θ0 : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (θ : ℕ)
    (h : Haven G θ), θ0 ≤ θ → ∃ D : ℕ → Set (V × Bool),
      (∀ i < M, Conn (Hg G) (D i)) ∧
      (∀ i < M, ∀ j < M, i ≠ j → Disjoint (D i) (D j)) ∧
      (∀ i < M, ∀ j < M, i ≠ j → ∃ a ∈ D i, ∃ b ∈ D j, (Hg G).Adj a b) ∧
      (∀ i < M, (D i).Nonempty) ∧
      ∀ S : Finset V, S.card < q →
        ∀ T : Finset ℕ, (∀ i ∈ T, i < M ∧ ¬ ∃ v ∈ h.β S, (v, false) ∈ D i) → T.card ≤ S.card := by
  classical
  obtain ⟨K, hK⟩ := transversal M (M * M)
  refine ⟨2 * (M * (K + q + 1)) + 2 * (K + q + 1), fun V _ G θ h hθ => ?_⟩
  set k := K + q + 1 with hk
  obtain ⟨P, hP, hPd⟩ := big_sets h k M (by omega) (by omega) (h.conn ∅ (by simp))
  have hA : ∀ i, ∃ A : Finset V, i < M → (∀ a ∈ A, a ∈ P i) ∧ A.card = k ∧ Ind h A := by
    intro i
    by_cases hi : i < M
    · obtain ⟨A, hA⟩ := ext_ind h k (P i) (by omega) (hP i hi).2 k le_rfl
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose A hA using hA
  have hC : ∀ e : ℕ × ℕ, ∃ C : V → Set V, e.1 < M → e.2 < M →
      (∀ x ∈ A e.1, x ∈ C x ∧ Conn G (C x) ∧ (∃ z ∈ P e.2, z ∈ C x)) ∧
      ∀ x ∈ A e.1, ∀ y ∈ A e.1, x ≠ y → Disjoint (C x) (C y) := by
    intro e
    by_cases h1 : e.1 < M
    · by_cases h2 : e.2 < M
      · obtain ⟨C, hC⟩ := linkage h k (A e.1) (hA _ h1).2.2 (hA _ h1).2.1 (P e.2) (by omega)
          (hP _ h2).2
        exact ⟨C, fun _ _ => hC⟩
      · exact ⟨fun _ => ∅, fun _ h => absurd h h2⟩
    · exact ⟨fun _ => ∅, fun h => absurd h h1⟩
  choose C hC using hC
  let E : Finset (ℕ × ℕ) := (Finset.range M ×ˢ Finset.range M).filter (fun e => e.1 < e.2)
  have memE : ∀ e, e ∈ E ↔ (e.1 < M ∧ e.2 < M) ∧ e.1 < e.2 := by
    intro e; simp [E]
  have hEc : E.card ≤ M * M := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  rcases hK (ℕ × ℕ) V V E hEc C (fun e => A e.1) (fun e he => by
      rw [(hA _ ((memE e).1 he).1.1).2.1]; omega) with ⟨f, hf, hfd⟩ | hdense
  · -- sparse
    let R : ℕ × ℕ → Set V := fun e => {v | ∃ a, f e = some a ∧ v ∈ C e a}
    have hR : ∀ e ∈ E, Conn G (R e) ∧ (∃ v ∈ P e.1, v ∈ R e) ∧ (∃ v ∈ P e.2, v ∈ R e) := by
      intro e he
      obtain ⟨a, haA, hfa⟩ := hf e he
      obtain ⟨⟨h1, h2⟩, _⟩ := (memE e).1 he
      obtain ⟨c1, c2, z, hz, hzC⟩ := (hC e h1 h2).1 a haA
      have : R e = C e a := by
        ext v; simp [R, hfa]
      rw [this]
      exact ⟨c2, ⟨a, (hA _ h1).1 a haA, c1⟩, ⟨z, hz, hzC⟩⟩
    have hRd : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → Disjoint (R e) (R e') := by
      intro e he e' he' hne
      rw [Set.disjoint_left]
      rintro v ⟨a, ha, hv⟩ ⟨b, hb, hv'⟩
      exact Set.disjoint_left.mp (hfd e he e' he' hne a b ha hb) hv hv'
    let D : ℕ → Set (V × Bool) := fun i => lay (P i) false ∪ ⋃ j ∈ {j | (i, j) ∈ E}, lay (R (i, j)) true
    have memD : ∀ i p, p ∈ D i ↔ (p.1 ∈ P i ∧ p.2 = false) ∨
        ∃ j, (i, j) ∈ E ∧ p.1 ∈ R (i, j) ∧ p.2 = true := by
      intro i p
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · exact Or.inl ⟨h1, h2⟩
        · simp only [Set.mem_iUnion] at h1
          obtain ⟨j, hj, h1, h2⟩ := h1
          exact Or.inr ⟨j, hj, h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩)
        · exact Or.inl ⟨h1, h2⟩
        · refine Or.inr ?_
          simp only [Set.mem_iUnion]
          exact ⟨j, hj, h1, h2⟩
    have hPne : ∀ i < M, (P i).Nonempty := by
      intro i hi
      obtain ⟨v, hv, _⟩ := (hP i hi).2 ∅ (by rw [Finset.card_empty]; omega)
      exact ⟨v, hv⟩
    have hadj : ∀ i < M, ∀ j < M, i < j → ∃ a ∈ D i, ∃ b ∈ D j, (Hg G).Adj a b := by
      intro i hi j hj hij
      have he : (i, j) ∈ E := (memE _).2 ⟨⟨hi, hj⟩, hij⟩
      obtain ⟨_, _, v, hv, hvR⟩ := hR _ he
      exact ⟨(v, true), (memD _ _).2 (Or.inr ⟨j, he, hvR, rfl⟩), (v, false),
        (memD _ _).2 (Or.inl ⟨hv, rfl⟩), Or.inr ⟨rfl, by simp⟩⟩
    refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      apply conn_biUnion
      · obtain ⟨v, hv⟩ := hPne i hi
        exact ⟨(v, false), hv, rfl⟩
      · intro j hj
        obtain ⟨h1, ⟨v, hv, hvR⟩, _⟩ := hR _ hj
        exact lay_twin (hP i hi).1 h1 hv hvR
      · exact lay_conn (hP i hi).1 _
    · intro i hi j hj hij
      rw [Set.disjoint_left]
      intro p hp hp'
      rcases (memD i p).1 hp with ⟨h1, h2⟩ | ⟨a, ha, h1, h2⟩
      · rcases (memD j p).1 hp' with ⟨h3, h4⟩ | ⟨b, hb, h3, h4⟩
        · exact Set.disjoint_left.mp (hPd i hi j hj hij) h1 h3
        · rw [h2] at h4; cases h4
      · rcases (memD j p).1 hp' with ⟨h3, h4⟩ | ⟨b, hb, h3, h4⟩
        · rw [h2] at h4; cases h4
        · exact Set.disjoint_left.mp (hRd _ ha _ hb (fun e => hij (Prod.ext_iff.mp e).1)) h1 h3
    · intro i hi j hj hij
      rcases Nat.lt_or_gt_of_ne hij with h1 | h1
      · exact hadj i hi j hj h1
      · obtain ⟨a, ha, b, hb, hab⟩ := hadj j hj i hi h1
        exact ⟨b, hb, a, ha, hab.symm⟩
    · intro i hi
      obtain ⟨v, hv⟩ := hPne i hi
      exact ⟨(v, false), (memD _ _).2 (Or.inl ⟨hv, rfl⟩)⟩
    · intro S hS T hT
      have hTe : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨hi, hcon⟩ := hT i hi
        obtain ⟨v, hv, hvS⟩ := (hP i hi).2 S (by omega)
        exact hcon ⟨v, hvS, (memD _ _).2 (Or.inl ⟨hv, rfl⟩)⟩
      rw [hTe]; simp
  · -- dense
    obtain ⟨e, he, e', he', _, T1, hT1, T2, hT2, hc1, hc2, hmeet⟩ := hdense
    obtain ⟨a, ha, hai⟩ := enum T1 M hM hc1
    obtain ⟨b, hb, hbi⟩ := enum T2 M hM hc2
    have he := ((memE e).1 he).1
    have he' := ((memE e').1 he').1
    have Ca := hC e he.1 he.2
    have Cb := hC e' he'.1 he'.2
    have hm : ∀ i < M, ∀ j < M, ∃ v, v ∈ C e (a i) ∧ v ∈ C e' (b j) := by
      intro i hi j hj
      exact Set.not_disjoint_iff.mp (hmeet _ (ha i hi) _ (hb j hj))
    refine ⟨fun i => lay (C e (a i)) false ∪ lay (C e' (b i)) true, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨v, h1, h2⟩ := hm i hi i hi
      exact lay_twin (Ca.1 _ (hT1 (ha i hi))).2.1 (Cb.1 _ (hT2 (hb i hi))).2.1 h1 h2
    · intro i hi j hj hij
      rw [Set.disjoint_left]
      rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact Set.disjoint_left.mp (Ca.2 _ (hT1 (ha i hi)) _ (hT1 (ha j hj))
          (fun h => hij (hai i hi j hj h))) h1 h3
      · rw [h2] at h4; cases h4
      · rw [h2] at h4; cases h4
      · exact Set.disjoint_left.mp (Cb.2 _ (hT2 (hb i hi)) _ (hT2 (hb j hj))
          (fun h => hij (hbi i hi j hj h))) h1 h3
    · intro i hi j hj hij
      obtain ⟨v, h1, h2⟩ := hm i hi j hj
      exact ⟨(v, false), Or.inl ⟨h1, rfl⟩, (v, true), Or.inr ⟨h2, rfl⟩, Or.inr ⟨rfl, by simp⟩⟩
    · intro i hi
      obtain ⟨v, h1, h2⟩ := hm i hi i hi
      exact ⟨(v, false), Or.inl ⟨h1, rfl⟩⟩
    · intro S hS T hT
      refine le_trans ?_ ((hA e.1 he.1).2.2 S)
      apply Finset.card_le_card_of_injOn a
      · intro i hi
        obtain ⟨hi, hn⟩ := hT i hi
        refine mem_beh.mpr ⟨hT1 (ha i hi), fun hbad => hn ⟨a i, hbad, Or.inl ⟨?_, rfl⟩⟩⟩
        exact (Ca.1 _ (hT1 (ha i hi))).1
      · intro i hi j hj hij
        exact hai i (hT i hi).1 j (hT j hj).1 hij

lemma card_hit {W α : Type*} (X : Finset W) (D : α → Set W) (T : Finset α)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (D i) (D j)) (h : ∀ j ∈ T, ∃ x ∈ X, x ∈ D j) :
    T.card ≤ X.card := by
  classical
  by_cases hT : T = ∅
  · subst hT; simp
  obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hT
  obtain ⟨w, _⟩ := h j0 hj0
  haveI : Nonempty W := ⟨w⟩
  choose! f hf using h
  apply Finset.card_le_card_of_injOn f (fun j hj => (hf j hj).1)
  intro i hi j hj hij
  by_contra hne
  exact Set.disjoint_left.mp (hd i hi j hj hne) (hf i hi).2 (hij ▸ (hf j hj).2)

def Pack {V ι : Type} (G : SimpleGraph V) (e : ι × Bool ↪ V) (I : Finset ι) : Prop :=
  ∃ C : ι → Set V, (∀ i ∈ I, Conn G (C i) ∧ e (i, false) ∈ C i ∧ e (i, true) ∈ C i) ∧
    ∀ v, ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, v ∈ C a → v ∈ C b → v ∈ C c → a = b ∨ a = c ∨ b = c

def ends {V ι : Type} (e : ι × Bool ↪ V) (I : Finset ι) : Finset V :=
  (I ×ˢ (Finset.univ : Finset Bool)).map e

lemma mem_ends {V ι : Type} {e : ι × Bool ↪ V} {I : Finset ι} {v : V} :
    v ∈ ends e I ↔ ∃ i ∈ I, ∃ b, e (i, b) = v := by
  unfold ends
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨i, b⟩, h, rfl⟩
    exact ⟨i, (Finset.mem_product.mp h).1, b, rfl⟩
  · rintro ⟨i, hi, b, rfl⟩
    exact ⟨(i, b), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩

lemma card_ends {V ι : Type} (e : ι × Bool ↪ V) (I : Finset ι) : (ends e I).card = 2 * I.card := by
  unfold ends
  rw [Finset.card_map, Finset.card_product]
  simp [mul_comm]

lemma proj_conn {V : Type*} {G : SimpleGraph V} {K : Set (V × Bool)} (hK : Conn (Hg G) K) :
    Conn G (Prod.fst '' K) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have p := hK u hu v hv
  clear hv
  induction p with
  | refl => exact .refl
  | tail _ h ih =>
    rcases h.1 with h1 | ⟨h1, _⟩
    · exact ih.tail ⟨h1, ⟨_, h.2.1, rfl⟩, ⟨_, h.2.2, rfl⟩⟩
    · rw [← h1]; exact ih

lemma bool3 : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide

set_option maxHeartbeats 1000000 in
lemma route_ind (t : ℕ) : ∃ θ0 : ℕ, ∀ (V ι : Type) [Fintype V] (G : SimpleGraph V) (θ : ℕ)
    (h : Haven G θ) (e : ι × Bool ↪ V) (I : Finset ι), θ0 ≤ θ → I.card = t → Ind h (ends e I) →
    Pack G e I := by
  classical
  obtain ⟨θ0, hθ0⟩ := model ((2 * t + 1) * (2 * t + 1) + 2 * t + 4 * t + 1) (2 * t + 1) (by omega)
  set M := (2 * t + 1) * (2 * t + 1) + 2 * t + 4 * t + 1 with hM
  refine ⟨θ0 + 2 * t, fun V ι _ G θ h e I hθ hI hInd => ?_⟩
  obtain ⟨D, Dc, Dd, Da, Dn, Dctl⟩ := hθ0 V G θ h (by omega)
  have hEc : (ends e I).card = 2 * t := by rw [card_ends, hI]
  let ii : V ↪ V × Bool := ⟨fun v => (v, false), fun a b h => (Prod.ext_iff.mp h).1⟩
  let ij : V ↪ V × Bool := ⟨fun v => (v, true), fun a b h => (Prod.ext_iff.mp h).1⟩
  let X := (ends e I).map ii
  have hXc : X.card = 2 * t := by rw [Finset.card_map, hEc]
  have hXm : ∀ v ∈ ends e I, (v, false) ∈ X := fun v hv => Finset.mem_map.mpr ⟨v, hv, rfl⟩
  let J0 := (Finset.range M).filter (fun j => ¬ ∃ x ∈ X, x ∈ D j)
  have memJ : ∀ j ∈ J0, j < M ∧ ∀ x ∈ X, x ∉ D j := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
    exact ⟨Finset.mem_range.mp h1, fun x hx hxD => h2 ⟨x, hx, hxD⟩⟩
  have hJc : (2 * t + 1) * (2 * t + 1) ≤ J0.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range M)
      (fun j => ∃ x ∈ X, x ∈ D j)
    have h2 : ((Finset.range M).filter (fun j => ∃ x ∈ X, x ∈ D j)).card ≤ X.card := by
      apply card_hit X D
      · intro i hi j hj
        exact Dd i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j
          (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      · intro j hj; exact (Finset.mem_filter.mp hj).2
    rw [Finset.card_range] at h1
    have h3 : ((Finset.range M).filter (fun j => ¬ ∃ x ∈ X, x ∈ D j)).card = J0.card := rfl
    omega
  obtain ⟨C, hC, hCd⟩ := rooted (Hg G) X D J0 (fun j hj => Dn j (memJ j hj).1)
    (fun j hj => Dc j (memJ j hj).1) (fun i hi j hj => Dd i (memJ i hi).1 j (memJ j hj).1)
    (fun i hi j hj => Da i (memJ i hi).1 j (memJ j hj).1) (fun x hx j hj => (memJ j hj).2 x hx)
    (by
      intro A hXA hAc j hj
      rw [hXc] at hAc
      set SH := bd (Hg G) ∅ Finset.univ A with hSH
      have nb : ∀ p ∈ A, p ∉ SH → ∀ q, (Hg G).Adj p q → q ∈ A := by
        intro p hp hpS q hpq
        by_contra hq
        exact hpS (mem_bd.mpr ⟨hp, Or.inr ⟨q, Finset.mem_univ _, hq, hpq⟩⟩)
      let S : Finset V := Finset.univ.filter (fun v => (v, false) ∈ SH ∧ (v, true) ∈ SH)
      let Xb := (ends e I).filter (fun v => (v, false) ∈ SH)
      have hsum : Xb.card + S.card ≤ SH.card := by
        have h1 : Disjoint (Xb.map ii) (S.map ij) := by
          rw [Finset.disjoint_left]
          intro p hp hp'
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
          obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hp'
          have := (Prod.ext_iff.mp hb).2
          simp [ii, ij] at this
        rw [← Finset.card_map ii, ← Finset.card_map (s := S) ij, ← Finset.card_union_of_disjoint h1]
        apply Finset.card_le_card
        intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
          exact (Finset.mem_filter.mp ha).2
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
          exact (Finset.mem_filter.mp ha).2.2
      have hbeh := hInd S
      obtain ⟨x, hx, hxS, hxβ⟩ : ∃ x ∈ ends e I, (x, false) ∉ SH ∧ x ∈ h.β S := by
        by_contra hcon
        push Not at hcon
        have : ends e I ⊆ Xb ∪ beh h (ends e I) S := by
          intro x hx
          by_cases hxS : (x, false) ∈ SH
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxS⟩)
          · exact Finset.mem_union_right _ (mem_beh.mpr ⟨hx, hcon x hx hxS⟩)
        have h1 := Finset.card_le_card this
        have h2 := Finset.card_union_le Xb (beh h (ends e I) S)
        omega
      have hSθ : S.card ≤ θ := by omega
      have hT : h.β S ⊆ {v | ∀ b, (v, b) ∉ SH → (v, b) ∈ A} := by
        have hxA : (x, false) ∈ A := hXA (hXm x hx)
        refine conn_sub (h.conn S hSθ) _ hxβ ?_ ?_
        · intro b hb
          cases b with
          | false => exact hxA
          | true => exact nb _ hxA hxS _ (Or.inr ⟨rfl, by simp⟩)
        · intro v hv hvT v' _ hvv' b _
          have hvS := h.disj S hSθ v
          have : ∃ b0, (v, b0) ∉ SH := by
            by_contra hcon
            push Not at hcon
            exact hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon false, hcon true⟩) hv
          obtain ⟨b0, hb0⟩ := this
          exact nb _ (hvT b0 hb0) hb0 _ (Or.inl hvv')
      -- find a clean index
      obtain ⟨i, hiM, hicl, v, hvβ, hvD⟩ : ∃ i < M, (∀ x ∈ SH, x ∉ D i) ∧
          ∃ v ∈ h.β S, (v, false) ∈ D i := by
        by_contra hcon
        push Not at hcon
        let T1 := (Finset.range M).filter (fun i => ∃ x ∈ SH, x ∈ D i)
        let T2 := (Finset.range M).filter (fun i => ¬ ∃ v ∈ h.β S, (v, false) ∈ D i)
        have c1 : T1.card ≤ SH.card := by
          apply card_hit SH D
          · intro i hi j hj
            exact Dd i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j
              (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
          · intro j hj; exact (Finset.mem_filter.mp hj).2
        have c2 : T2.card ≤ S.card := Dctl S (by omega) T2 (fun i hi =>
          ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
        have c3 : Finset.range M ⊆ T1 ∪ T2 := by
          intro i hi
          by_cases hh : ∃ x ∈ SH, x ∈ D i
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hh⟩)
          · push Not at hh
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, ?_⟩)
            rintro ⟨v, hv, hvD⟩
            exact hcon i (Finset.mem_range.mp hi) hh v hv hvD
        have c4 := Finset.card_le_card c3
        have c5 := Finset.card_union_le T1 T2
        rw [Finset.card_range] at c4
        omega
      have hvA : (v, false) ∈ A := hT hvβ false (fun hbad => hicl _ hbad hvD)
      have hDA : D i ⊆ (A : Set (V × Bool)) := by
        refine conn_sub (Dc i hiM) _ hvD hvA ?_
        intro a ha haA b _ hab
        exact nb a haA (fun hbad => hicl a hbad ha) b hab
      by_cases hij : i = j
      · subst hij; exact ⟨_, hvD, hvA⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := Da i hiM j (memJ j hj).1 hij
        exact ⟨b, hb, nb a (hDA ha) (fun hbad => hicl a hbad ha) b hab⟩)
    (by rw [hXc]; exact hJc)
  have hX' : ∀ i ∈ I, ∀ b, (e (i, b), false) ∈ X := fun i hi b =>
    hXm _ (mem_ends.mpr ⟨i, hi, b, rfl⟩)
  have hCu : ∀ i ∈ I, ∀ j ∈ I, ∀ b b', ∀ p, p ∈ C (e (i, b), false) → p ∈ C (e (j, b'), false) →
      i = j := by
    intro i hi j hj b b' p hp hp'
    by_contra hne
    refine Set.disjoint_left.mp (hCd _ (hX' i hi b) _ (hX' j hj b') ?_) hp hp'
    intro h1
    have := e.injective (Prod.ext_iff.mp h1).1
    exact hne (Prod.ext_iff.mp this).1
  refine ⟨fun i => Prod.fst '' (C (e (i, false), false) ∪ C (e (i, true), false)), ?_, ?_⟩
  · intro i hi
    obtain ⟨a1, a2, j, hj, a3⟩ := hC _ (hX' i hi false)
    obtain ⟨b1, b2, j', hj', b3⟩ := hC _ (hX' i hi true)
    refine ⟨proj_conn ?_, ⟨_, Or.inl a1, rfl⟩, ⟨_, Or.inr b1, rfl⟩⟩
    by_cases hjj : j = j'
    · subst hjj
      obtain ⟨p, hp⟩ := Dn j (memJ j hj).1
      exact conn_union a2 b2 (a3 hp) (b3 hp)
    · obtain ⟨a, ha, b, hb, hab⟩ := Da j (memJ j hj).1 j' (memJ j' hj').1 hjj
      exact conn_union_adj a2 b2 (a3 ha) (b3 hb) hab
  · have key : ∀ i, ∀ v ∈ Prod.fst '' (C (e (i, false), false) ∪ C (e (i, true), false)),
        ∃ β b, (v, β) ∈ C (e (i, b), false) := by
      rintro i _ ⟨⟨v, β⟩, hv | hv, rfl⟩
      · exact ⟨β, false, hv⟩
      · exact ⟨β, true, hv⟩
    intro v a ha b hb c hc hva hvb hvc
    obtain ⟨β1, s1, h1⟩ := key a v hva
    obtain ⟨β2, s2, h2⟩ := key b v hvb
    obtain ⟨β3, s3, h3⟩ := key c v hvc
    by_cases h12 : β1 = β2
    · subst h12; exact Or.inl (hCu a ha b hb _ _ _ h1 h2)
    by_cases h13 : β1 = β3
    · subst h13; exact Or.inr (Or.inl (hCu a ha c hc _ _ _ h1 h3))
    have h23 : β2 = β3 := bool3 β1 β2 β3 h12 h13
    subst h23; exact Or.inr (Or.inr (hCu b hb c hc _ _ _ h2 h3))

lemma sunflower_fin {V ι : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (θ : ℕ)
    (h : Haven G θ) (e : ι × Bool ↪ V) (w t : ℕ) (hw : w + 1 ≤ θ) (S0 : Finset V)
    (hS0 : S0.card = w) (hsat : ∀ s ∈ S0, ∃ b ∈ h.β S0, G.Adj b s) (F : Finset (Finset V))
    (hF : ∀ U ∈ F, U.card ≤ w + 1 ∧ h.β U ⊆ h.β S0 ∧ ∃ i, (e (i, false) ∈ h.β S0 ∧ e (i, true) ∈ h.β S0) ∧
      e (i, false) ∉ h.β U ∧ e (i, true) ∉ h.β U)
    (hFd : ∀ U ∈ F, ∀ U' ∈ F, U ≠ U' → h.β U ∪ h.β U' = h.β S0) (hFc : t + w ≤ F.card) :
    ∃ I : Finset ι, I.card = t ∧ Pack G e I := by
  classical
  have hS0θ : S0.card ≤ θ := by omega
  have hbad : (F.filter (fun U => ¬ S0 ⊆ U)).card ≤ S0.card := by
    apply card_hit S0 (fun U : Finset V => {s | s ∈ S0 ∧ s ∉ U})
    · intro U hU U' hU' hne
      have hU := (Finset.mem_filter.mp hU).1
      have hU' := (Finset.mem_filter.mp hU').1
      rw [Set.disjoint_left]
      rintro s ⟨hs, hsU⟩ ⟨_, hsU'⟩
      obtain ⟨b, hb, hbs⟩ := hsat s hs
      have hsn := h.disj S0 hS0θ s hs
      rw [← hFd U hU U' hU' hne] at hb
      rcases hb with hb | hb
      · exact hsn ((hF U hU).2.1 (h.closed U ((hF U hU).1.trans hw) b hb s hsU hbs))
      · exact hsn ((hF U' hU').2.1 (h.closed U' ((hF U' hU').1.trans hw) b hb s hsU' hbs))
    · intro U hU
      have := (Finset.mem_filter.mp hU).2
      rw [Finset.not_subset] at this
      obtain ⟨s, hs, hsU⟩ := this
      exact ⟨s, hs, hs, hsU⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun U => S0 ⊆ U)
  obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq
    (show t ≤ (F.filter (fun U => S0 ⊆ U)).card by omega)
  have hQF : ∀ U ∈ Q, U ∈ F ∧ S0 ⊆ U := fun U hU => Finset.mem_filter.mp (hQ hU)
  by_cases hQ0 : Q = ∅
  · subst hQ0
    refine ⟨∅, by simpa using hQc, fun _ => ∅, by simp, by simp⟩
  obtain ⟨U0, hU0⟩ := Finset.nonempty_iff_ne_empty.mpr hQ0
  obtain ⟨_, _, i0, _⟩ := hF U0 (hQF U0 hU0).1
  haveI : Nonempty ι := ⟨i0⟩
  have hF' : ∀ U ∈ Q, ∃ i, (e (i, false) ∈ h.β S0 ∧ e (i, true) ∈ h.β S0) ∧
      e (i, false) ∉ h.β U ∧ e (i, true) ∉ h.β U := fun U hU => (hF U (hQF U hU).1).2.2
  choose! g hg using hF'
  let E : Finset V → Set V := fun U => {v | v ∈ h.β S0 ∧ v ∉ h.β U}
  have hEd : ∀ U ∈ Q, ∀ U' ∈ Q, ∀ v, v ∈ E U → v ∈ E U' → U = U' := by
    intro U hU U' hU' v hv hv'
    by_contra hne
    have h1 := hv.1
    rw [← hFd U (hQF U hU).1 U' (hQF U' hU').1 hne] at h1
    rcases h1 with h1 | h1
    · exact hv.2 h1
    · exact hv'.2 h1
  have reach : ∀ U ∈ Q, ∀ z ∈ E U, ∃ c ∈ Comp G (E U) z, c ∈ U \ S0 := by
    intro U hU z hz
    by_contra hcon
    push Not at hcon
    have hUθ : U.card ≤ θ := (hF U (hQF U hU).1).1.trans hw
    have hsub : h.β S0 ⊆ Comp G (E U) z := by
      refine conn_sub (h.conn S0 hS0θ) _ hz.1 comp_self ?_
      intro a ha haC b hb hab
      by_cases hbU : b ∈ h.β U
      · exfalso
        have haE := comp_sub hz haC
        have haU : a ∈ U := by
          by_contra haU
          exact haE.2 (h.closed U hUθ b hbU a haU hab.symm)
        exact hcon a haC (Finset.mem_sdiff.mpr ⟨haU, fun h' => h.disj S0 hS0θ a h' ha⟩)
      · exact comp_closed hz haC ⟨hb, hbU⟩ hab
    obtain ⟨v, hv⟩ := h.ne U hUθ
    exact (comp_sub hz (hsub ((hF U (hQF U hU).1).2.1 hv))).2 hv
  let K : Finset V → Set V := fun U => Comp G (E U) (e (g U, false)) ∪ Comp G (E U) (e (g U, true))
  have hg1 : ∀ U ∈ Q, e (g U, false) ∈ E U := fun U hU => ⟨(hg U hU).1.1, (hg U hU).2.1⟩
  have hg2 : ∀ U ∈ Q, e (g U, true) ∈ E U := fun U hU => ⟨(hg U hU).1.2, (hg U hU).2.2⟩
  have hKE : ∀ U ∈ Q, K U ⊆ E U := fun U hU =>
    Set.union_subset (comp_sub (hg1 U hU)) (comp_sub (hg2 U hU))
  have hKc : ∀ U ∈ Q, Conn G (K U) := by
    intro U hU
    obtain ⟨c, hc, hcU⟩ := reach U hU _ (hg1 U hU)
    obtain ⟨c', hc', hcU'⟩ := reach U hU _ (hg2 U hU)
    have hone : (U \ S0).card ≤ 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (hQF U hU).2
      have h2 := (hF U (hQF U hU).1).1
      omega
    have : c = c' := Finset.card_le_one.mp hone c hcU c' hcU'
    subst this
    exact conn_union comp_conn comp_conn hc hc'
  have ginj : ∀ U ∈ Q, ∀ U' ∈ Q, g U = g U' → U = U' := by
    intro U hU U' hU' hgg
    exact hEd U hU U' hU' _ (hg1 U hU) (hgg ▸ hg1 U' hU')
  have hCe : ∀ U ∈ Q, {v | ∃ U' ∈ Q, g U' = g U ∧ v ∈ K U'} = K U := by
    intro U hU
    ext v
    constructor
    · rintro ⟨U', hU', hgg, hv⟩
      rw [ginj U hU U' hU' hgg.symm]; exact hv
    · intro hv; exact ⟨U, hU, rfl, hv⟩
  refine ⟨Q.image g, ?_, fun i => {v | ∃ U' ∈ Q, g U' = i ∧ v ∈ K U'}, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, hQc]
    intro U hU U' hU' hgg; exact ginj U hU U' hU' hgg
  · intro i hi
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hi
    simp only [hCe U hU]
    exact ⟨hKc U hU, Or.inl comp_self, Or.inr comp_self⟩
  · rintro v a _ b _ c _ ⟨U, hU, rfl, hv⟩ ⟨U', hU', rfl, hv'⟩ _
    left
    rw [hEd U hU U' hU' v (hKE U hU hv) (hKE U' hU' hv')]

set_option maxHeartbeats 1000000 in
lemma sunflower {V ι : Type} [Fintype V] [Fintype ι] (G : SimpleGraph V) (θ t : ℕ)
    (h : Haven G θ) (e : ι × Bool ↪ V) (hθ : 2 * t + (3 * t) * (2 * t + 1) + 4 * t + 4 ≤ θ)
    (hdem : ∀ S : Finset V, S.card ≤ θ → ∃ i, e (i, false) ∈ h.β S ∧ e (i, true) ∈ h.β S)
    (hno : ¬ ∃ I : Finset ι, I.card = t ∧ Ind h (ends e I)) :
    ∃ I : Finset ι, I.card = t ∧ Pack G e I := by
  classical
  have mono : ∀ A B : Finset V, A ⊆ B → Ind h B → Ind h A := by
    intro A B hAB hB S
    refine (Finset.card_le_card ?_).trans (hB S)
    intro v hv
    exact mem_beh.mpr ⟨hAB (mem_beh.mp hv).1, (mem_beh.mp hv).2⟩
  have hends : ∀ I J : Finset ι, I ⊆ J → ends e I ⊆ ends e J := by
    intro I J hIJ v hv
    obtain ⟨i, hi, b, hb⟩ := mem_ends.mp hv
    exact mem_ends.mpr ⟨i, hIJ hi, b, hb⟩
  -- maximal family
  let FI : Finset (Finset ι) := Finset.univ.filter (fun I => Ind h (ends e I))
  obtain ⟨I, hIF, hImax⟩ := Finset.exists_max_image FI Finset.card ⟨∅, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun S => ?_⟩
    simp [ends, beh]⟩
  have hInd : Ind h (ends e I) := (Finset.mem_filter.mp hIF).2
  have hIt : I.card < t := by
    by_contra hge
    push Not at hge
    obtain ⟨I', hI', hc⟩ := Finset.exists_subset_card_eq hge
    exact hno ⟨I', hc, mono _ _ (hends _ _ hI') hInd⟩
  set W := ends e I with hW
  obtain ⟨w, hw⟩ : ∃ w, w = W.card := ⟨_, rfl⟩
  have hw2 : w = 2 * I.card := by rw [hw, hW, card_ends]
  have hwt : w ≤ 2 * t := by omega
  have hfull : ∀ S : Finset V, (∀ v ∈ W, v ∉ h.β S) → w ≤ S.card := by
    intro S hS
    refine le_trans ?_ (hInd S)
    rw [hw]
    exact Finset.card_le_card (fun v hv => mem_beh.mpr ⟨hv, hS v hv⟩)
  let FS : Finset (Finset V) := Finset.univ.filter (fun S => S.card ≤ w ∧ ∀ v ∈ W, v ∉ h.β S)
  obtain ⟨S1, hS1F, hS1min⟩ := Finset.exists_min_image FS (fun S => (h.β S).ncard) ⟨W, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, fun v hv => h.disj W (by omega) v hv⟩⟩
  obtain ⟨_, hS1c, hS1W⟩ := Finset.mem_filter.mp hS1F
  -- saturate
  let S0 : Finset V := Finset.univ.filter (fun v => v ∉ h.β S1 ∧ ∃ b ∈ h.β S1, G.Adj b v)
  have hS01 : S0 ⊆ S1 := by
    intro v hv
    obtain ⟨_, h1, b, hb, hbv⟩ := Finset.mem_filter.mp hv
    by_contra hvS
    exact h1 (h.closed S1 (by omega) b hb v hvS hbv)
  have hS0c' := Finset.card_le_card hS01
  have hβ : h.β S0 = h.β S1 := by
    obtain ⟨c, hc⟩ := h.ne S1 (by omega)
    refine haven_eq h _ (h.conn S1 (by omega)) S0 (by omega) ?_ hc (h.anti _ _ hS01 (by omega) hc)
    intro v; simp [S0]
  have hS0W : ∀ v ∈ W, v ∉ h.β S0 := by rw [hβ]; exact hS1W
  have hS0c : S0.card = w := le_antisymm (by omega) (hfull S0 hS0W)
  have hsat : ∀ s ∈ S0, ∃ b ∈ h.β S0, G.Adj b s := by
    intro s hs; rw [hβ]; exact (Finset.mem_filter.mp hs).2.2
  have hmin : ∀ S : Finset V, S.card ≤ w → h.β S ⊆ h.β S0 → h.β S = h.β S0 := by
    intro S hSc hSs
    apply Set.eq_of_subset_of_ncard_le hSs _ (Set.toFinite _)
    rw [hβ]
    exact hS1min S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSc, fun v hv hvS =>
      hS0W v hv (hSs hvS)⟩)
  let PU : Finset V → Prop := fun U => U.card ≤ w + 1 ∧ h.β U ⊆ h.β S0 ∧ h.β U ≠ h.β S0
  have live : ∀ i, e (i, false) ∈ h.β S0 → e (i, true) ∈ h.β S0 →
      ∃ U, PU U ∧ e (i, false) ∉ h.β U ∧ e (i, true) ∉ h.β U := by
    intro i hx hy
    have hiI : i ∉ I := fun hi => hS0W _ (mem_ends.mpr ⟨i, hi, false, rfl⟩) hx
    have hnI : ¬ Ind h (ends e (insert i I)) := by
      intro hbad
      have := hImax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
      rw [Finset.card_insert_of_notMem hiI] at this
      omega
    unfold Ind at hnI
    push Not at hnI
    obtain ⟨S', hS'⟩ := hnI
    have memI : ∀ v, v ∈ ends e (insert i I) → v = e (i, false) ∨ v = e (i, true) ∨ v ∈ W := by
      intro v hv
      obtain ⟨j, hj, b, rfl⟩ := mem_ends.mp hv
      rcases Finset.mem_insert.mp hj with rfl | hj
      · cases b <;> simp
      · exact Or.inr (Or.inr (mem_ends.mpr ⟨j, hj, b, rfl⟩))
    have hS'c : S'.card ≤ w + 1 := by
      have h1 : (beh h (ends e (insert i I)) S').card ≤ (ends e (insert i I)).card :=
        Finset.card_le_card (fun v hv => (mem_beh.mp hv).1)
      rw [card_ends, Finset.card_insert_of_notMem hiI] at h1
      omega
    obtain ⟨U, J, hUJ, hU0, hU', hJ⟩ := haven_submod h S0 S' (by omega)
    have hJc : (beh h W S').card ≤ J.card := by
      refine le_trans (Finset.card_le_card ?_) (hInd J)
      intro v hv
      obtain ⟨h1, h2⟩ := mem_beh.mp hv
      refine mem_beh.mpr ⟨h1, ?_⟩
      rw [hJ]
      rintro (h3 | h3)
      · exact hS0W v h1 h3
      · exact h2 h3
    -- helper for one end only
    have one : ∀ z, z ∈ h.β S0 → z ∉ h.β S' →
        (∀ v ∈ beh h (ends e (insert i I)) S', v = z ∨ v ∈ beh h W S') → False := by
      intro z hz hzS hall
      have h1 : (beh h (ends e (insert i I)) S') ⊆ insert z (beh h W S') := by
        intro v hv; exact Finset.mem_insert.mpr (hall v hv)
      have h2 := Finset.card_le_card h1
      have h3 := Finset.card_insert_le z (beh h W S')
      have h4 := hmin U (by omega) hU0
      exact hzS (hU' (h4 ▸ hz))
    by_cases hxS : e (i, false) ∈ h.β S'
    · exfalso
      by_cases hyS : e (i, true) ∈ h.β S'
      · have h1 : (beh h (ends e (insert i I)) S') ⊆ beh h W S' := by
          intro v hv
          obtain ⟨h1, h2⟩ := mem_beh.mp hv
          rcases memI v h1 with rfl | rfl | h3
          · exact absurd hxS h2
          · exact absurd hyS h2
          · exact mem_beh.mpr ⟨h3, h2⟩
        have h2 := Finset.card_le_card h1
        have h3 := hInd S'
        omega
      · refine one _ hy hyS ?_
        intro v hv
        obtain ⟨h1, h2⟩ := mem_beh.mp hv
        rcases memI v h1 with rfl | rfl | h3
        · exact absurd hxS h2
        · exact Or.inl rfl
        · exact Or.inr (mem_beh.mpr ⟨h3, h2⟩)
    · by_cases hyS : e (i, true) ∈ h.β S'
      · exfalso
        refine one _ hx hxS ?_
        intro v hv
        obtain ⟨h1, h2⟩ := mem_beh.mp hv
        rcases memI v h1 with rfl | rfl | h3
        · exact Or.inl rfl
        · exact absurd hyS h2
        · exact Or.inr (mem_beh.mpr ⟨h3, h2⟩)
      · refine ⟨U, ⟨?_, hU0, fun hbad => hxS (hU' (hbad ▸ hx))⟩, fun hb => hxS (hU' hb),
          fun hb => hyS (hU' hb)⟩
        have h1 : (beh h (ends e (insert i I)) S') ⊆
            insert (e (i, false)) (insert (e (i, true)) (beh h W S')) := by
          intro v hv
          obtain ⟨h1, h2⟩ := mem_beh.mp hv
          rcases memI v h1 with rfl | rfl | h3
          · simp
          · simp
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_beh.mpr ⟨h3, h2⟩))
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_insert_le (e (i, false)) (insert (e (i, true)) (beh h W S'))
        have h4 := Finset.card_insert_le (e (i, true)) (beh h W S')
        omega
  let MU : Finset V → Prop := fun U => PU U ∧ ∀ U', PU U' → h.β U' ⊆ h.β U → h.β U' = h.β U
  have minex : ∀ U, PU U → ∃ M, MU M ∧ h.β M ⊆ h.β U := by
    intro U hU
    obtain ⟨M, hM, hMm⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun U' => PU U' ∧ h.β U' ⊆ h.β U)) (fun S => (h.β S).ncard)
      ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU, subset_rfl⟩⟩
    obtain ⟨_, hM1, hM2⟩ := Finset.mem_filter.mp hM
    refine ⟨M, ⟨hM1, fun U' hU' hs => ?_⟩, hM2⟩
    exact Set.eq_of_subset_of_ncard_le hs (hMm U' (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hU', hs.trans hM2⟩)) (Set.toFinite _)
  have cover : ∀ U U', MU U → MU U' → h.β U ≠ h.β U' → h.β U ∪ h.β U' = h.β S0 := by
    intro U U' hU hU' hne
    have c1 := hU.1.1
    have c2 := hU'.1.1
    obtain ⟨A, J, hAJ, hA1, hA2, hJ⟩ := haven_submod h U U' (by omega)
    have hAc : w + 2 ≤ A.card := by
      by_contra hlt
      have hPA : PU A := by
        refine ⟨by omega, hA1.trans hU.1.2.1, fun hbad => hU.1.2.2 ?_⟩
        exact Set.Subset.antisymm hU.1.2.1 (hbad ▸ hA1)
      exact hne ((hU.2 A hPA hA1).symm.trans (hU'.2 A hPA hA2))
    rw [← hJ]
    exact hmin J (by omega) (hJ ▸ Set.union_subset hU.1.2.1 hU'.1.2.1)
  let Good : Finset (Finset V) → Prop := fun F =>
    (∀ U ∈ F, MU U ∧ ∃ i, (e (i, false) ∈ h.β S0 ∧ e (i, true) ∈ h.β S0) ∧
      e (i, false) ∉ h.β U ∧ e (i, true) ∉ h.β U) ∧
    ∀ U ∈ F, ∀ U' ∈ F, U ≠ U' → h.β U ≠ h.β U'
  obtain ⟨F, hFF, hFmax⟩ := Finset.exists_max_image (Finset.univ.filter Good) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Good]⟩⟩
  have hF : Good F := (Finset.mem_filter.mp hFF).2
  by_cases hbig : t + w ≤ F.card
  · exact sunflower_fin G θ h e w t (by omega) S0 hS0c hsat F
      (fun U hU => ⟨(hF.1 U hU).1.1.1, (hF.1 U hU).1.1.2.1, (hF.1 U hU).2⟩)
      (fun U hU U' hU' hne => cover U U' (hF.1 U hU).1 (hF.1 U' hU').1 (hF.2 U hU U' hU' hne)) hbig
  exfalso
  let S := S0 ∪ F.biUnion id
  have hSc : S.card ≤ θ := by
    have h1 : (F.biUnion id).card ≤ F.card * (w + 1) :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun U hU => (hF.1 U hU).1.1.1)
    have h2 : F.card * (w + 1) ≤ (3 * t) * (2 * t + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 := Finset.card_union_le S0 (F.biUnion id)
    have h4 : S.card = (S0 ∪ F.biUnion id).card := rfl
    omega
  obtain ⟨i, hx, hy⟩ := hdem S hSc
  have hSS0 := h.anti S0 S Finset.subset_union_left hSc
  obtain ⟨U, hU, hxU, hyU⟩ := live i (hSS0 hx) (hSS0 hy)
  obtain ⟨M, hM, hMU⟩ := minex U hU
  by_cases hex : ∃ M' ∈ F, h.β M' = h.β M
  · obtain ⟨M', hM', hMM⟩ := hex
    have h1 : M' ⊆ S := by
      intro v hv
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨M', hM', hv⟩)
    exact hxU (hMU (hMM ▸ h.anti M' S h1 hSc hx))
  · push Not at hex
    have hMF : M ∉ F := fun hh => hex M hh rfl
    have hgood : Good (insert M F) := by
      constructor
      · intro U1 hU1
        rcases Finset.mem_insert.mp hU1 with rfl | hU1
        · exact ⟨hM, i, ⟨hSS0 hx, hSS0 hy⟩, fun hb => hxU (hMU hb), fun hb => hyU (hMU hb)⟩
        · exact hF.1 U1 hU1
      · intro U1 hU1 U2 hU2 hne
        rcases Finset.mem_insert.mp hU1 with h1 | h1
        · rcases Finset.mem_insert.mp hU2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · rw [h1]; exact (hex U2 h2).symm
        · rcases Finset.mem_insert.mp hU2 with h2 | h2
          · rw [h2]; exact hex U1 h1
          · exact hF.2 U1 h1 U2 h2 hne
    have := hFmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
    rw [Finset.card_insert_of_notMem hMF] at this
    omega

def Restr {V : Type} (G : SimpleGraph V) (R : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ R ∧ b ∈ R
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

lemma restr_conn {V : Type} {G : SimpleGraph V} {R K : Set V} (hK : Conn (Restr G R) K) :
    Conn G K := by
  intro u hu v hv
  have p := hK u hu v hv
  clear hv
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨h.1.1, h.2⟩

lemma restr_sub {V : Type} {G : SimpleGraph V} {R K : Set V} (hK : Conn (Restr G R) K)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) : K ⊆ R := by
  have hxR : x ∈ R := by
    rcases Relation.ReflTransGen.cases_head (hK x hx y hy) with h | ⟨c, h, _⟩
    · exact absurd h hxy
    · exact h.1.2.1
  exact conn_sub hK R hx hxR (fun _ _ _ _ _ hab => hab.2.2)

lemma conn_restr {V : Type} {G : SimpleGraph V} {R K : Set V} (hK : Conn G K) (hKR : K ⊆ R) :
    Conn (Restr G R) K := by
  intro u hu v hv
  have p := hK u hu v hv
  clear hv
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨⟨h.1, hKR h.2.1, hKR h.2.2⟩, h.2⟩

lemma add_pack {V ι : Type} {G : SimpleGraph V} {R : Set V} {e : ι × Bool ↪ V} {I : Finset ι}
    (hP : Pack (Restr G R) e I) (j : ι) (K : Set V) (hK : Conn G K) (h1 : e (j, false) ∈ K)
    (h2 : e (j, true) ∈ K) (hd : Disjoint K R) :
    ∃ I' : Finset ι, I'.card = I.card + 1 ∧ Pack G e I' := by
  classical
  obtain ⟨C, hC, hC3⟩ := hP
  have hCR : ∀ i ∈ I, C i ⊆ R := by
    intro i hi
    obtain ⟨c1, c2, c3⟩ := hC i hi
    refine restr_sub c1 c2 c3 (fun h => ?_)
    have := (Prod.ext_iff.mp (e.injective h)).2
    simp at this
  have hjI : j ∉ I := fun hj =>
    Set.disjoint_left.mp hd h1 (hCR j hj (hC j hj).2.1)
  have hne : ∀ i ∈ I, i ≠ j := fun i hi h => hjI (h ▸ hi)
  let C' : ι → Set V := fun i => if i = j then K else C i
  have cj : C' j = K := by simp [C']
  have ci : ∀ i ∈ I, C' i = C i := fun i hi => by simp [C', hne i hi]
  refine ⟨insert j I, Finset.card_insert_of_notMem hjI, C', ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [cj]; exact ⟨hK, h1, h2⟩
    · rw [ci i hi]
      exact ⟨restr_conn (hC i hi).1, (hC i hi).2⟩
  · intro v a ha b hb c hc hva hvb hvc
    by_cases hvK : v ∈ K
    · have key : ∀ i ∈ insert j I, v ∈ C' i → i = j := by
        intro i hi hv
        rcases Finset.mem_insert.mp hi with h | hi
        · exact h
        · rw [ci i hi] at hv
          exact absurd (hCR i hi hv) (Set.disjoint_left.mp hd hvK)
      exact Or.inl ((key a ha hva).trans (key b hb hvb).symm)
    · have key : ∀ i ∈ insert j I, v ∈ C' i → i ∈ I ∧ v ∈ C i := by
        intro i hi hv
        rcases Finset.mem_insert.mp hi with h | hi
        · rw [h, cj] at hv; exact absurd hv hvK
        · rw [ci i hi] at hv; exact ⟨hi, hv⟩
      obtain ⟨a1, a2⟩ := key a ha hva
      obtain ⟨b1, b2⟩ := key b hb hvb
      obtain ⟨c1, c2⟩ := key c hc hvc
      exact hC3 v a a1 b b1 c c1 a2 b2 c2

def Hit {V ι : Type} (G : SimpleGraph V) (e : ι × Bool ↪ V) (S : Finset V) : Prop :=
  ∀ (i : ι) (K : Set V), Conn G K → e (i, false) ∈ K → e (i, true) ∈ K → ∃ v ∈ S, v ∈ K

lemma main_sets (t : ℕ) : ∃ f : ℕ, ∀ (V ι : Type) [Fintype V] [Fintype ι] (G : SimpleGraph V)
    (e : ι × Bool ↪ V), (∃ I : Finset ι, I.card = t ∧ Pack G e I) ∨
      ∃ S : Finset V, S.card ≤ f ∧ Hit G e S := by
  classical
  induction t with
  | zero =>
    refine ⟨0, fun V ι _ _ G e => Or.inl ⟨∅, rfl, fun _ => ∅, by simp, by simp⟩⟩
  | succ t ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨θ0, hθ0⟩ := route_ind (t + 1)
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = θ0 + (2 * (t + 1) + (3 * (t + 1)) * (2 * (t + 1) + 1)
      + 4 * (t + 1) + 4) := ⟨_, rfl⟩
    refine ⟨θ + f + f, fun V ι _ _ G e => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨hnp, hnh⟩ := hcon
    have hex : ∀ S : Finset V, ∃ (i : ι) (K : Set V), S.card ≤ θ →
        Conn G K ∧ e (i, false) ∈ K ∧ e (i, true) ∈ K ∧ ∀ v ∈ S, v ∉ K := by
      intro S
      by_cases hS : S.card ≤ θ
      · have := hnh S (by omega)
        unfold Hit at this
        push Not at this
        obtain ⟨i, K, h⟩ := this
        exact ⟨i, K, fun _ => h⟩
      · have := hnh ∅ (by simp)
        unfold Hit at this
        push Not at this
        obtain ⟨i, K, h⟩ := this
        exact ⟨i, K, fun h => absurd h hS⟩
    choose i0 K0 hK0 using hex
    let β : Finset V → Set V := fun S => Comp G {v | v ∉ S} (e (i0 S, false))
    have hstart : ∀ S : Finset V, S.card ≤ θ → e (i0 S, false) ∈ {v | v ∉ S} := by
      intro S hS hbad
      exact (hK0 S hS).2.2.2 _ hbad (hK0 S hS).2.1
    have hKβ : ∀ S : Finset V, S.card ≤ θ → K0 S ⊆ β S := by
      intro S hS
      obtain ⟨k1, k2, k3, k4⟩ := hK0 S hS
      exact conn_sub_comp (hstart S hS) k1 (fun v hv hvS => k4 v hvS hv) k2 comp_self
    have huniq : ∀ S : Finset V, S.card ≤ θ → ∀ (j : ι) (K : Set V), Conn G K → e (j, false) ∈ K →
        e (j, true) ∈ K → (∀ v ∈ S, v ∉ K) → K ⊆ β S := by
      intro S hS j K hK h1 h2 hKS
      have hKS' : K ⊆ {v | v ∉ S} := fun v hv hvS => hKS v hvS hv
      by_contra hnot
      have hdisj : Disjoint K (β S) := by
        rw [Set.disjoint_left]
        intro v hv hvβ
        exact hnot (conn_sub_comp (hstart S hS) hK hKS' hv hvβ)
      rcases hf V ι (Restr G (β S)) e with ⟨I, hI, hP⟩ | ⟨S1, hS1, hh1⟩
      · obtain ⟨I', hI', hP'⟩ := add_pack hP j K hK h1 h2 hdisj
        exact hnp I' (by omega) hP'
      rcases hf V ι (Restr G {v | v ∉ S ∧ v ∉ β S}) e with ⟨I, hI, hP⟩ | ⟨S2, hS2, hh2⟩
      · obtain ⟨I', hI', hP'⟩ := add_pack hP (i0 S) (β S) comp_conn comp_self
          (hKβ S hS (hK0 S hS).2.2.1) (by
            rw [Set.disjoint_left]
            intro v hv hv'; exact hv'.2 hv)
        exact hnp I' (by omega) hP'
      refine hnh (S ∪ S1 ∪ S2) ?_ ?_
      · have c1 := Finset.card_union_le (S ∪ S1) S2
        have c2 := Finset.card_union_le S S1
        omega
      · intro i K' hK' k1 k2
        by_contra hno
        push Not at hno
        have hS' : K' ⊆ {v | v ∉ S} := fun v hv hvS =>
          hno v (Finset.mem_union_left _ (Finset.mem_union_left _ hvS)) hv
        by_cases hm : ∃ v ∈ K', v ∈ β S
        · obtain ⟨v, hv, hvβ⟩ := hm
          have hs := conn_sub_comp (hstart S hS) hK' hS' hv hvβ
          obtain ⟨u, hu, huK⟩ := hh1 i K' (conn_restr hK' hs) k1 k2
          exact hno u (Finset.mem_union_left _ (Finset.mem_union_right _ hu)) huK
        · push Not at hm
          obtain ⟨u, hu, huK⟩ := hh2 i K' (conn_restr hK' (fun v hv => ⟨hS' hv, hm v hv⟩)) k1 k2
          exact hno u (Finset.mem_union_right _ hu) huK
    let H : Haven G θ :=
      { β := β
        conn := fun S _ => comp_conn
        ne := fun S _ => ⟨_, comp_self⟩
        disj := fun S hS v hv hvβ => comp_sub (hstart S hS) hvβ hv
        closed := fun S hS a ha b hb hab => comp_closed (hstart S hS) ha hb hab
        anti := fun S S' hSS hS' => by
          have hS : S.card ≤ θ := (Finset.card_le_card hSS).trans hS'
          exact huniq S hS (i0 S') (β S') comp_conn comp_self (hKβ S' hS' (hK0 S' hS').2.2.1)
            (fun v hv hvβ => comp_sub (hstart S' hS') hvβ (hSS hv)) }
    by_cases hInd : ∃ I : Finset ι, I.card = t + 1 ∧ Ind H (ends e I)
    · obtain ⟨I, hI, hInd⟩ := hInd
      exact hnp I hI (hθ0 V ι G θ H e I (by omega) hI hInd)
    · obtain ⟨I, hI, hP⟩ := sunflower G θ (t + 1) H e (by omega)
        (fun S hS => ⟨i0 S, comp_self, hKβ S hS (hK0 S hS).2.2.1⟩) hInd
      exact hnp I hI hP

lemma conn_path {V : Type*} [DecidableEq V] {G : SimpleGraph V} {K : Set V} (hK : Conn G K) {u v : V}
    (hu : u ∈ K) (hv : v ∈ K) : ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ∈ K := by
  have h : ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ K := by
    have p := hK u hu v hv
    clear hv
    induction p with
    | refl => exact ⟨.nil, by simpa using hu⟩
    | tail _ h ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p.concat h.1, fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_concat] at hx
      simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hp x hx
      · exact h.2.2
  obtain ⟨p, hp⟩ := h
  exact ⟨p.bypass, p.bypass_isPath, fun x hx => hp x (p.support_bypass_subset hx)⟩

lemma walk_conn {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    Conn G {x | x ∈ p.support} := by
  induction p with
  | nil => simpa using conn_singleton _
  | @cons a b c h p ih =>
    have := conn_union_adj (conn_singleton (G := G) _) ih rfl p.start_mem_support h
    have e : {x | x ∈ (SimpleGraph.Walk.cons h p).support} = {a} ∪ {x | x ∈ p.support} := by
      ext x; simp only [SimpleGraph.Walk.support_cons, List.mem_cons, Set.mem_setOf_eq,
        Set.mem_union, Set.mem_singleton_iff]
    rw [e]; exact this

end Prove2MePrescribedPairCongestion.Proof_packing_or_cover

open Prove2MePrescribedPairCongestion.Proof_packing_or_cover

theorem Prove2MePrescribedPairCongestion.packing_or_cover (t : ℕ) (ht : 1 ≤ t) :
  ∃ bound : ℕ, ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (d : Demand n k),
    (∃ I : Fin t ↪ Fin k, ∃ P : ∀ j, Route G d (I j),
      ∀ v : Fin n, congestion P v ≤ 2) ∨
    ∃ S : Finset (Fin n), S.card ≤ bound ∧
      ∀ (i : Fin k) (p : Route G d i), ∃ v ∈ S, v ∈ p.walk.support := by
  classical
  obtain ⟨f, hf⟩ := main_sets t
  refine ⟨f, fun n k G d => ?_⟩
  rcases hf (Fin n) (Fin k) G d with ⟨I, hI, C, hC, hC3⟩ | ⟨S, hS, hH⟩
  · left
    let eq := I.equivFinOfCardEq hI
    let g : Fin t ↪ Fin k := ⟨fun j => (eq.symm j : Fin k), fun a b h =>
      eq.symm.injective (Subtype.ext h)⟩
    have hg : ∀ j, g j ∈ I := fun j => (eq.symm j).2
    have hex : ∀ j, ∃ p : Route G d (g j), ∀ x ∈ p.walk.support, x ∈ C (g j) := by
      intro j
      obtain ⟨c1, c2, c3⟩ := hC (g j) (hg j)
      obtain ⟨p, hp, hs⟩ := conn_path c1 c2 c3
      exact ⟨⟨p, hp⟩, hs⟩
    choose P hP using hex
    refine ⟨g, P, fun v => ?_⟩
    by_contra hlt
    push Not at hlt
    unfold congestion at hlt
    rw [Finset.two_lt_card] at hlt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hlt
    have ha := hP a v (Finset.mem_filter.mp ha).2
    have hb := hP b v (Finset.mem_filter.mp hb).2
    have hc := hP c v (Finset.mem_filter.mp hc).2
    rcases hC3 v _ (hg a) _ (hg b) _ (hg c) ha hb hc with h | h | h
    · exact hab (g.injective h)
    · exact hac (g.injective h)
    · exact hbc (g.injective h)
  · right
    refine ⟨S, hS, fun i p => ?_⟩
    exact hH i _ (walk_conn p.walk) p.walk.start_mem_support p.walk.end_mem_support
