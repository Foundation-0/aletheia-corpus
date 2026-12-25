-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeTwinDeficit.Proof_sharp_deficit.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeTwinDeficit

open Prove2MeTwinDeficit

namespace Prove2MeTwinDeficit.Proof_sharp_deficit

def Gad (r h d a k : ℕ) : Prop :=
  ∃ (Z W : Type) (_ : Fintype Z) (_ : Fintype W) (_ : DecidableEq Z) (Q : SimpleGraph Z)
    (S : Fin r → W → Finset Z) (F : Finset W),
    Fintype.card Z = h ∧ Fintype.card W = a ∧ F.card ≤ k ∧ F.Nonempty ∧
    (∀ i w, (S i w).card = d) ∧
    (∀ T : Finset Z, Q.IsClique (T : Set Z) → T.Nonempty → ∀ I : Finset (Fin r),
      (∀ i ∈ I, ∃ w, T ⊆ S i w) → I.card + T.card ≤ r) ∧
    (∀ i w z, z ∉ S i w → ∃ (T : Finset Z) (J : Finset (Fin r)),
      Q.IsClique ((insert z T : Finset Z) : Set Z) ∧ z ∉ T ∧ T ⊆ S i w ∧ i ∉ J ∧
      T.card + J.card = r - 1 ∧ ∀ j ∈ J, ∃ w ∈ F, insert z T ⊆ S j w) ∧
    (∀ i, Function.Injective (S i)) ∧
    (∀ z z', z ≠ z' → ∃ i, ∃ w ∈ F, ¬ (z ∈ S i w ↔ z' ∈ S i w)) ∧
    (∀ z i, (∃ w ∈ F, z ∈ S i w) ∨ ∃ j, j ≠ i ∧ ∃ w ∈ F, z ∉ S j w)

theorem gad2 (m : ℕ) (hm : 1 ≤ m) : Gad 2 (4 * m) m (2 ^ m) (m * 2) := by
  classical
  let Fs : Finset (Fin m → Fin 2) := (Finset.univ : Finset (Fin m × Fin 2)).image
      (fun p => Function.update (fun _ => 0) p.1 p.2)
  have hF : ∀ c e, Function.update (fun _ => (0 : Fin 2)) c e ∈ Fs := fun c e =>
    Finset.mem_image.2 ⟨(c, e), Finset.mem_univ _, rfl⟩
  refine ⟨Fin 2 × Fin m × Fin 2, Fin m → Fin 2, inferInstance, inferInstance, inferInstance,
    { Adj := fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
      loopless := ⟨fun x h => h.2.2 rfl⟩ },
    fun i w => Finset.univ.filter fun z => z.1 = i ∧ z.2.2 = w z.2.1, Fs,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp; ring
  · simp
  · refine Finset.card_image_le.trans ?_; simp
  · exact ⟨_, hF ⟨0, hm⟩ 0⟩
  · intro i w
    have : (Finset.univ.filter fun z : Fin 2 × Fin m × Fin 2 => z.1 = i ∧ z.2.2 = w z.2.1) =
        (Finset.univ : Finset (Fin m)).image (fun c => (i, c, w c)) := by
      ext ⟨a, b, c⟩; simp; constructor
      · rintro ⟨rfl, rfl⟩; simp
      · rintro ⟨rfl, rfl⟩; simp
    refine (congrArg Finset.card this).trans ?_
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1)]
    simp
  · intro T hT hne I hI
    have h2 : T.card ≤ 2 := by
      have := Finset.card_le_card_of_injOn (s := T) (t := (Finset.univ : Finset (Fin 2))) (fun z => z.2.2) (by simp)
        (by
          intro x hx y hy hxy
          by_contra hne
          exact (hT hx hy hne).2.2 hxy)
      simpa using this
    obtain ⟨z, hz⟩ := hne
    have hI1 : I ⊆ {z.1} := by
      intro i hi
      obtain ⟨w, hw⟩ := hI i hi
      have := hw hz
      simp at this
      simp [this.1]
    have hc := Finset.card_le_card hI1
    simp at hc
    by_cases h1 : T.card ≤ 1
    · omega
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (not_le.1 h1)
      have : I = ∅ := by
        by_contra hI0
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hI0
        obtain ⟨w, hw⟩ := hI i hi
        have a := hw hx
        have b := hw hy
        have e := hT hx hy hxy
        simp at a b
        exact e.2.2 (by rw [a.2, b.2, e.2.1])
      simp [this, h2]
  · rintro i w ⟨p, c, e⟩ hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hz
    by_cases hp : p = i
    · have he := hz hp
      refine ⟨{(p, c, w c)}, ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        simp at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact ⟨rfl, rfl, he⟩
        · exact ⟨rfl, rfl, fun h => he h.symm⟩
        · exact absurd rfl hxy
      · simp; exact he
      · simp [hp]
      · simp
      · simp
      · simp
    · refine ⟨∅, {p}, by simp, by simp, by simp, by simpa using fun h => hp h.symm, by simp, ?_⟩
      intro j hj
      simp at hj
      subst hj
      exact ⟨_, hF c e, by simp⟩
  · intro i w w' h
    funext c
    have : (i, c, w c) ∈ (Finset.univ.filter fun z : Fin 2 × Fin m × Fin 2 => z.1 = i ∧ z.2.2 = w' z.2.1) := by
      simp only at h
      rw [← h]; simp
    simpa using this
  · rintro ⟨p, c, e⟩ ⟨p', c', e'⟩ hne
    by_cases hp : p = p'
    · subst hp
      by_cases hc : c = c'
      · subst hc
        exact ⟨p, _, hF c e, by simp; intro h; exact hne (by simp [h])⟩
      · by_cases he : e = 0
        · by_cases he' : e' = 0
          · refine ⟨p, _, hF c 1, ?_⟩
            simp [he, he', Function.update_of_ne (Ne.symm hc)]
          · refine ⟨p, _, hF c e, ?_⟩
            simp [Function.update_of_ne (Ne.symm hc), he']
        · refine ⟨p, _, hF c' e', ?_⟩
          simp [Function.update_of_ne hc, he]
    · exact ⟨p, _, hF c e, by simp [Ne.symm hp]⟩
  · rintro ⟨p, c, e⟩ i
    by_cases hp : p = i
    · exact Or.inl ⟨_, hF c e, by simp [hp]⟩
    · exact Or.inr ⟨p, hp, _, hF c (1 - e), by
        simp; revert e; decide⟩

def R3 (ρ : Fin 3) (x : Fin 3 × Fin 2) (l : Fin 3) : Bool :=
  if ρ = 0 then decide (l ≠ x.1) else if ρ = 1 then decide (l = x.2.castSucc) else decide (l = 2)

def L3 (i g : Fin 3) (x : Fin 3 × Fin 2) (l : Fin 3) : Finset (Fin 3) :=
  if i + g = 0 then Finset.univ.filter (fun l' => R3 (i + g) x l' = true)
  else if i + g = 1 ∧ l ≠ 2 then {x.2.castSucc} else ∅

def J3 (i g : Fin 3) (l : Fin 3) : Finset (Fin 3) :=
  if i + g = 0 then ∅ else if i + g = 1 ∧ l ≠ 2 then {i + 2} else Finset.univ.erase i

theorem gad3 (m : ℕ) (hm : 1 ≤ m) : Gad 3 (9 * m) (4 * m) (6 ^ m) (m * 6) := by
  let Fs : Finset (Fin m → Fin 3 × Fin 2) := (Finset.univ : Finset (Fin m × Fin 3 × Fin 2)).image
      (fun p => Function.update (fun _ => (0, 0)) p.1 p.2)
  have hF : ∀ c e, Function.update (fun _ => ((0, 0) : Fin 3 × Fin 2)) c e ∈ Fs := fun c e =>
    Finset.mem_image.2 ⟨(c, e), Finset.mem_univ _, rfl⟩
  have d1 : ∀ i x, (∑ g : Fin 3, ∑ l : Fin 3, if R3 (i + g) x l = true then 1 else 0) = 4 := by
    decide +kernel
  have d2 : ∀ L : Finset (Fin 3), L.Nonempty → ∀ g : Fin 3,
      (Finset.univ.filter fun i : Fin 3 => ∃ x, ∀ l ∈ L, R3 (i + g) x l = true).card + L.card ≤ 3 := by
    decide +kernel
  have d3' : ∀ i g x l, R3 (i + g) x l = true ∨ (l ∉ L3 i g x l ∧
      (∀ l' ∈ L3 i g x l, R3 (i + g) x l' = true) ∧ i ∉ J3 i g l ∧ (L3 i g x l).card + (J3 i g l).card = 2 ∧
      ∀ j ∈ J3 i g l, ∃ x', R3 (j + g) x' l = true ∧ ∀ l' ∈ L3 i g x l, R3 (j + g) x' l' = true) := by
    decide +kernel
  have d3 : ∀ i g x l, ¬ R3 (i + g) x l = true → ∃ (L J : Finset (Fin 3)), l ∉ L ∧
      (∀ l' ∈ L, R3 (i + g) x l' = true) ∧ i ∉ J ∧ L.card + J.card = 2 ∧
      ∀ j ∈ J, ∃ x', ∀ l' ∈ insert l L, R3 (j + g) x' l' = true := by
    intro i g x l h
    obtain ⟨h1, h2, h3, h4, h5⟩ := (d3' i g x l).resolve_left h
    refine ⟨L3 i g x l, J3 i g l, h1, h2, h3, h4, fun j hj => ?_⟩
    obtain ⟨x', a, b⟩ := h5 j hj
    refine ⟨x', fun l' hl' => ?_⟩
    rcases Finset.mem_insert.1 hl' with rfl | h
    · exact a
    · exact b _ h
  have d4 : ∀ i x x', (∀ g l, R3 (i + g) x l = R3 (i + g) x' l) → x = x' := by
    decide +kernel
  have d5 : ∀ g l g' l', (g, l) ≠ (g', l') → ∃ i x, ¬ (R3 (i + g) x l = true ↔ R3 (i + g') x l' = true) := by
    decide +kernel
  have d6 : ∀ g l g' l', ∃ i x, ¬ (R3 (i + g) x l = true ↔ R3 (i + g') (0, 0) l' = true) := by
    decide +kernel
  have d7 : ∀ g l i, (∃ x, R3 (i + g) x l = true) ∨ ∃ j, j ≠ i ∧ ∃ x, ¬ R3 (j + g) x l = true := by
    decide +kernel
  classical
  refine ⟨Fin 3 × Fin m × Fin 3, Fin m → Fin 3 × Fin 2, inferInstance, inferInstance, inferInstance,
    { Adj := fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
      loopless := ⟨fun x h => h.2.2 rfl⟩ },
    fun i w => Finset.univ.filter fun z => R3 (i + z.1) (w z.2.1) z.2.2 = true, Fs,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp; ring
  · simp
  · refine Finset.card_image_le.trans ?_; simp
  · exact ⟨_, hF ⟨0, hm⟩ 0⟩
  · intro i w
    show (Finset.univ.filter fun z : Fin 3 × Fin m × Fin 3 => R3 (i + z.1) (w z.2.1) z.2.2 = true).card = 4 * m
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp_rw [d1]
    simp [mul_comm]
  · intro T hT hne I hI
    obtain ⟨⟨g, c, l0⟩, hz⟩ := hne
    have hs : ∀ t ∈ T, t.1 = g ∧ t.2.1 = c := by
      intro t ht
      by_cases h : t = (g, c, l0)
      · simp [h]
      · have := hT ht hz h
        exact ⟨this.1, this.2.1⟩
    have hc : (T.image fun z => z.2.2).card = T.card := by
      refine Finset.card_image_of_injOn ?_
      intro x hx y hy hxy
      by_contra hne
      exact (hT hx hy hne).2.2 hxy
    have := d2 (T.image fun z => z.2.2) ⟨l0, Finset.mem_image.2 ⟨_, hz, rfl⟩⟩ g
    rw [hc] at this
    refine le_trans (Nat.add_le_add_right (Finset.card_le_card ?_) _) this
    intro i hi
    obtain ⟨w, hw⟩ := hI i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨w c, ?_⟩
    rintro l ⟨t, ht, rfl⟩
    have h1 := hw ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rwa [(hs t ht).1, (hs t ht).2] at h1
  · rintro i w ⟨g, c, l⟩ hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨L, J, h1, h2, h3, h4, h5⟩ := d3 i g (w c) l hz
    refine ⟨L.image fun l => (g, c, l), J, ?_, ?_, ?_, h3, ?_, ?_⟩
    · intro x hx y hy hxy
      have key : ∀ x ∈ ((insert (g, c, l) (L.image fun l => (g, c, l)) : Finset (Fin 3 × Fin m × Fin 3)) : Set (Fin 3 × Fin m × Fin 3)), x.1 = g ∧ x.2.1 = c := by
        intro x hx
        simp at hx
        rcases hx with rfl | ⟨a, _, rfl⟩ <;> simp
      have a := key x hx
      have b := key y hy
      refine ⟨a.1.trans b.1.symm, a.2.trans b.2.symm, fun h => hxy ?_⟩
      exact Prod.ext (a.1.trans b.1.symm) (Prod.ext (a.2.trans b.2.symm) h)
    · simpa using h1
    · intro t ht
      simp at ht
      obtain ⟨a, ha, rfl⟩ := ht
      simpa using h2 a ha
    · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      exact h4
    · intro j hj
      obtain ⟨x, hx⟩ := h5 j hj
      refine ⟨_, hF c x, ?_⟩
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_image] at ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases ht with rfl | ⟨a, ha, rfl⟩
      · simpa using hx l (by simp)
      · simpa using hx a (by simp [ha])
  · intro i w w' h
    funext c
    refine d4 i _ _ fun g l => ?_
    have : (g, c, l) ∈ (Finset.univ.filter fun z : Fin 3 × Fin m × Fin 3 => R3 (i + z.1) (w z.2.1) z.2.2 = true) ↔ (g, c, l) ∈ (Finset.univ.filter fun z : Fin 3 × Fin m × Fin 3 => R3 (i + z.1) (w' z.2.1) z.2.2 = true) := by
      simp only at h
      rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Bool.eq_iff_iff.2 this
  · rintro ⟨g, c, l⟩ ⟨g', c', l'⟩ hne
    by_cases hc : c = c'
    · subst hc
      obtain ⟨i, x, h⟩ := d5 g l g' l' (by
        intro h; apply hne; simp at h; simp [h])
      exact ⟨i, _, hF c x, by simpa using h⟩
    · obtain ⟨i, x, h⟩ := d6 g l g' l'
      refine ⟨i, _, hF c x, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
        Function.update_of_ne (Ne.symm hc)]
      exact h
  · rintro ⟨g, c, l⟩ i
    rcases d7 g l i with ⟨x, h⟩ | ⟨j, hj, x, h⟩
    · exact Or.inl ⟨_, hF c x, by simpa using h⟩
    · exact Or.inr ⟨j, hj, _, hF c x, by simpa using h⟩

theorem gad4 (s : ℕ) (hs : 3 ≤ s) (m : ℕ) (hm : 1 ≤ m) :
    Gad (s + 1) ((s + 1) * (1 + s * m)) (1 + (s + 1) * (s - 1) * m) (s ^ m) (m * s) := by
  classical
  let o : Fin s := ⟨0, by omega⟩
  let o1 : Fin s := ⟨1, by omega⟩
  have ho : o1 ≠ o := by simp [o, o1]
  let Fs : Finset (Fin m → Fin s) := (Finset.univ : Finset (Fin m × Fin s)).image
      (fun p => Function.update (fun _ => o) p.1 p.2)
  have hF : ∀ c e, Function.update (fun _ => o) c e ∈ Fs := fun c e =>
    Finset.mem_image.2 ⟨(c, e), Finset.mem_univ _, rfl⟩
  let c0 : Fin m := ⟨0, hm⟩
  have hother : ∀ a : Fin s, ∃ b, b ≠ a := fun a => by
    by_cases h : a = o
    · exact ⟨o1, h ▸ ho⟩
    · exact ⟨o, Ne.symm h⟩
  have hthird : ∀ a b : Fin (s + 1), ∃ c, c ≠ a ∧ c ≠ b := fun a b => by
    have : (({a, b} : Finset (Fin (s + 1)))ᶜ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_two (a := a) (b := b)
      omega
    obtain ⟨c, hc⟩ := this
    simp at hc
    exact ⟨c, hc.1, hc.2⟩
  let S : Fin (s + 1) → (Fin m → Fin s) → Finset (Fin (s + 1) × Option (Fin m × Fin s)) := fun i w =>
    Finset.univ.filter fun z => Option.elim z.2 (z.1 = i)
      (fun p => if z.1 = i then p.2 ≠ w p.1 else z.1.succAbove p.2 ≠ i)
  have S0 : ∀ i w A, (A, none) ∈ S i w ↔ A = i := by intro i w A; simp [S]
  have S1 : ∀ i w c l, (i, some (c, l)) ∈ S i w ↔ l ≠ w c := by intro i w c l; simp [S]
  have S2 : ∀ i w A c l, A ≠ i → ((A, some (c, l)) ∈ S i w ↔ A.succAbove l ≠ i) := by
    intro i w A c l h; simp [S, h]
  let Q : SimpleGraph (Fin (s + 1) × Option (Fin m × Fin s)) :=
    { Adj := fun x y => x.1 = y.1 ∧ x ≠ y ∧ ∀ p q, x.2 = some p → y.2 = some q → p.1 = q.1
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.1.symm, fun p q hp hq => (h.2.2 q p hq hp).symm⟩⟩
      loopless := ⟨fun x h => h.2.1 rfl⟩ }
  refine ⟨Fin (s + 1) × Option (Fin m × Fin s), Fin m → Fin s, inferInstance, inferInstance,
    inferInstance, Q, S, Fs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp; ring
  · simp
  · refine Finset.card_image_le.trans ?_; simp
  · exact ⟨_, hF c0 o⟩
  · intro i w
    have e1 : ∀ A : Fin (s + 1), (∑ p : Fin m × Fin s, if (A, some p) ∈ S i w then 1 else 0) = m * (s - 1) := by
      intro A
      rw [Fintype.sum_prod_type]
      have : ∀ c : Fin m, (∑ l : Fin s, if (A, some (c, l)) ∈ S i w then 1 else 0) = s - 1 := by
        intro c
        rw [← Finset.card_filter]
        by_cases hA : A = i
        · subst hA
          simp_rw [S1]
          rw [Finset.filter_ne' Finset.univ (w c)]
          simp
        · obtain ⟨l0, hl0⟩ := Fin.exists_succAbove_eq (Ne.symm hA)
          have : (Finset.univ.filter fun l => (A, some (c, l)) ∈ S i w) = Finset.univ.erase l0 := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            rw [S2 _ _ _ _ _ hA, ← hl0]
            simp
          rw [this]; simp
      simp [this]
    have e2 : (S i w).card = ∑ z, if z ∈ S i w then 1 else 0 := by simp
    rw [e2, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_option, e1, S0]
    rw [Finset.sum_add_distrib]
    simp; ring
  · intro T hT hne I hI
    let φ : Fin (s + 1) × Option (Fin m × Fin s) → Fin (s + 1) := fun z =>
      Option.elim z.2 z.1 (fun p => z.1.succAbove p.2)
    obtain ⟨z0, hz0⟩ := hne
    have hA : ∀ t ∈ T, t.1 = z0.1 := by
      intro t ht
      by_cases h : t = z0
      · rw [h]
      · exact (hT ht hz0 h).1
    have hφ : (T.image φ).card = T.card := by
      refine Finset.card_image_of_injOn ?_
      rintro ⟨A, x⟩ hx ⟨B, y⟩ hy hxy
      by_contra hne
      have h := hT hx hy hne
      obtain rfl : A = B := h.1
      rcases x with _ | ⟨c, l⟩ <;> rcases y with _ | ⟨c', l'⟩
      · exact hne rfl
      · simp [φ] at hxy
      · simp [φ] at hxy
      · simp [φ] at hxy
        have := h.2.2 _ _ rfl rfl
        simp at this
        exact hne (by simp [hxy, this])
    obtain ⟨A, x0⟩ := z0
    simp only at hA
    by_cases hnone : (A, none) ∈ T
    · have hIA : I ⊆ {A} := by
        intro i hi
        obtain ⟨w, hw⟩ := hI i hi
        have := (S0 _ _ _).1 (hw hnone)
        simp [this]
      have hI1 := Finset.card_le_card hIA
      simp only [Finset.card_singleton] at hI1
      have hT1 : T.card ≤ s + 1 := by
        rw [← hφ]; simpa using Finset.card_le_univ (T.image φ)
      by_cases hI0 : I = ∅
      · simp [hI0, hT1]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hI0
        obtain rfl : i = A := by simpa using hIA hi
        obtain ⟨w, hw⟩ := hI i hi
        have hmiss : ∃ l : Fin s, ∀ t ∈ T, φ t ≠ i.succAbove l := by
          by_cases hex : ∃ c l, (i, some (c, l)) ∈ T
          · obtain ⟨c, l, hcl⟩ := hex
            refine ⟨w c, ?_⟩
            rintro ⟨B, y⟩ ht
            obtain rfl : B = i := hA _ ht
            rcases y with _ | ⟨c', l'⟩
            · simp [φ]
            · have h1 := (S1 _ _ _ _).1 (hw ht)
              have : c' = c := by
                by_cases h : ((B, some (c', l')) : Fin (s + 1) × Option (Fin m × Fin s)) = (B, some (c, l))
                · simp at h; exact h.1
                · exact (hT ht hcl h).2.2 _ _ rfl rfl
              subst this
              simpa [φ] using h1
          · refine ⟨o, ?_⟩
            rintro ⟨B, y⟩ ht
            obtain rfl : B = i := hA _ ht
            rcases y with _ | ⟨c', l'⟩
            · simp [φ]
            · exact absurd ⟨c', l', ht⟩ hex
        obtain ⟨l, hl⟩ := hmiss
        have : T.image φ ⊆ Finset.univ.erase (i.succAbove l) := by
          intro x hx
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
          simpa using hl t ht
        have := Finset.card_le_card this
        rw [hφ] at this
        simp at this
        omega
    · have hdis : Disjoint I (T.image φ) := by
        rw [Finset.disjoint_left]
        intro i hi hi'
        obtain ⟨⟨B, y⟩, ht, hti⟩ := Finset.mem_image.1 hi'
        obtain rfl : B = A := hA _ ht
        obtain ⟨w, hw⟩ := hI i hi
        rcases y with _ | ⟨c', l'⟩
        · exact hnone ht
        · simp [φ] at hti
          by_cases hB : B = i
          · subst hB
            simp at hti
          · exact (S2 _ _ _ _ _ hB).1 (hw ht) hti
      have := Finset.card_le_univ (I ∪ T.image φ)
      rw [Finset.card_union_of_disjoint hdis, hφ] at this
      simpa using this
  · rintro i w ⟨A, x⟩ hz
    rcases x with _ | ⟨c, l⟩
    · rw [S0] at hz
      obtain ⟨l0, hl0⟩ := Fin.exists_succAbove_eq (Ne.symm hz)
      refine ⟨(Finset.univ.erase l0).image fun l => (A, some (c0, l)), {A}, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        simp at hx hy
        rcases hx with rfl | ⟨a, _, rfl⟩ <;> rcases hy with rfl | ⟨b, _, rfl⟩
        · exact absurd rfl hxy
        · exact ⟨rfl, hxy, by simp⟩
        · exact ⟨rfl, hxy, by simp⟩
        · exact ⟨rfl, hxy, by simp⟩
      · simp
      · intro t ht
        simp at ht
        obtain ⟨a, ha, rfl⟩ := ht
        rw [S2 _ _ _ _ _ hz, ← hl0]
        simpa using ha
      · simpa using Ne.symm hz
      · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
        simp; omega
      · intro j hj
        obtain rfl : j = A := by simpa using hj
        refine ⟨_, hF c0 l0, ?_⟩
        intro t ht
        simp at ht
        rcases ht with rfl | ⟨a, ha, rfl⟩
        · simp [S0]
        · simpa [S1] using ha
    · by_cases hA : A = i
      · subst hA
        rw [S1, not_not] at hz
        refine ⟨insert (A, none) ((Finset.univ.erase l).image fun l => (A, some (c, l))), ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx y hy hxy
          simp at hx hy
          rcases hx with rfl | rfl | ⟨a, _, rfl⟩ <;> rcases hy with rfl | rfl | ⟨b, _, rfl⟩ <;>
            first | exact absurd rfl hxy | exact ⟨rfl, hxy, by simp⟩
        · simp
        · intro t ht
          simp at ht
          rcases ht with rfl | ⟨a, ha, rfl⟩
          · simp [S0]
          · rw [S1, ← hz]; exact ha
        · simp
        · rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
          simp; omega
        · simp
      · rw [S2 _ _ _ _ _ hA, not_not] at hz
        refine ⟨∅, Finset.univ.erase i, by simp, by simp, by simp, by simp, by simp, ?_⟩
        intro j hj
        have hj : j ≠ i := by simpa using hj
        by_cases hjA : A = j
        · subst hjA
          obtain ⟨b, hb⟩ := hother l
          refine ⟨_, hF c b, ?_⟩
          simpa [S1] using Ne.symm hb
        · refine ⟨_, hF c o, ?_⟩
          simp only [insert_empty_eq, Finset.singleton_subset_iff]
          rw [S2 _ _ _ _ _ hjA, hz]
          exact Ne.symm hj
  · intro i w w' h
    funext c
    by_contra hne
    have h1 := S1 i w c (w c)
    rw [h, S1] at h1
    simp at h1
    exact hne h1
  · have key : ∀ A B c l, ∃ i, ∃ w ∈ Fs, ¬ ((A, none) ∈ S i w ↔ (B, some (c, l)) ∈ S i w) := by
      intro A B c l
      obtain ⟨i, h1, h2⟩ := hthird A (B.succAbove l)
      obtain ⟨b, hb⟩ := hother l
      refine ⟨i, _, hF c b, ?_⟩
      rw [S0]
      by_cases hB : B = i
      · subst hB
        rw [S1]; simp [Ne.symm h1, Ne.symm hb]
      · rw [S2 _ _ _ _ _ hB]; simp [Ne.symm h1, Ne.symm h2]
    rintro ⟨A, x⟩ ⟨B, y⟩ hne
    rcases x with _ | ⟨c, l⟩ <;> rcases y with _ | ⟨c', l'⟩
    · refine ⟨A, _, hF c0 o, ?_⟩
      rw [S0, S0]
      simp at hne
      simp [Ne.symm hne]
    · exact key A B c' l'
    · obtain ⟨i, w, hw, h⟩ := key B A c l
      exact ⟨i, w, hw, fun h' => h h'.symm⟩
    · by_cases hA : A = B
      · subst hA
        refine ⟨A, ?_⟩
        simp_rw [S1]
        by_cases hc : c = c'
        · subst hc
          refine ⟨_, hF c l, ?_⟩
          have : l' ≠ l := by rintro rfl; exact hne rfl
          simp [this]
        · by_cases he : l = o
          · by_cases he' : l' = o
            · refine ⟨_, hF c o1, ?_⟩
              simp [he, he', Function.update_of_ne (Ne.symm hc), Ne.symm ho]
            · refine ⟨_, hF c l, ?_⟩
              simp [Function.update_of_ne (Ne.symm hc), he']
          · refine ⟨_, hF c' l', ?_⟩
            simp [Function.update_of_ne hc, he]
      · obtain ⟨b, hb⟩ := hother l
        by_cases h' : B.succAbove l' = A
        · refine ⟨A, _, hF c b, ?_⟩
          rw [S1, S2 _ _ _ _ _ (Ne.symm hA)]
          simp [h', Ne.symm hb]
        · refine ⟨A, _, hF c l, ?_⟩
          rw [S1, S2 _ _ _ _ _ (Ne.symm hA)]
          simp [h']
  · rintro ⟨A, x⟩ i
    rcases x with _ | ⟨c, l⟩
    · obtain ⟨j, h1, h2⟩ := hthird A i
      exact Or.inr ⟨j, h2, _, hF c0 o, by rw [S0]; exact Ne.symm h1⟩
    · right
      by_cases h : A.succAbove l = i
      · have hA : A ≠ i := by rintro rfl; simp at h
        exact ⟨A, hA, _, hF c l, by rw [S1]; simp⟩
      · refine ⟨_, h, _, hF c o, ?_⟩
        rw [S2 _ _ _ _ _ (by simp)]; simp

theorem two_edges {n : ℕ} (G : SimpleGraph (Fin n)) : by
    classical exact 2 * edges G = ∑ x, ∑ y, if G.Adj x y then 1 else 0 := by
  classical
  have h1 : edges G = ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.2 < p.1 ∧ G.Adj p.1 p.2).card := by
    unfold edges
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp at h ⊢
      exact ⟨h.1, h.2.symm⟩
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp at h; simp [h]
    · rintro ⟨a, b⟩ h
      simp at h
      exact ⟨(b, a), by simp; exact ⟨h.1, h.2.symm⟩, rfl⟩
  have h2 : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2).card =
      edges G + edges G := by
    nth_rewrite 2 [h1]
    unfold edges
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        rcases lt_or_gt_of_ne h.ne with h' | h'
        · exact Or.inl ⟨h', h⟩
        · exact Or.inr ⟨h', h⟩
      · rintro (h | h) <;> exact h.2
    · rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h h'
      simp at h h'
      omega
  rw [Finset.card_filter, Fintype.sum_prod_type] at h2
  rw [two_mul]
  convert h2.symm

theorem word_map (r N : ℕ) (hr : 2 ≤ r) (W : Type) [Fintype W] (F : Finset W)
    (hk : F.card * r ≤ N) (ha : N ≤ Fintype.card W) :
    ∃ f : Fin N → W, (∀ u v, u.1 % r = v.1 % r → f u = f v → u = v) ∧
      ∀ i < r, ∀ w ∈ F, ∃ u : Fin N, u.1 % r = i ∧ f u = w := by
  classical
  have e1 : Fin F.card ≃ {x // x ∈ F} := F.equivFin.symm
  have e2 : Fin (Fintype.card {x // ¬ x ∈ F}) ≃ {x // ¬ x ∈ F} := (Fintype.equivFin _).symm
  let e : Fin (F.card + Fintype.card {x // ¬ x ∈ F}) ≃ W :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl _))
  have hc : F.card + Fintype.card {x // ¬ x ∈ F} = Fintype.card W := by
    simpa using Fintype.card_congr e
  refine ⟨fun u => e ⟨u.1 / r, lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩, ?_, ?_⟩
  · intro u v h1 h2
    have h3 := e.injective h2
    simp at h3
    ext
    rw [← Nat.div_add_mod u.1 r, ← Nat.div_add_mod v.1 r, h1, h3]
  · intro i hi w hw
    let k := e1.symm ⟨w, hw⟩
    have hk2 := k.2
    have hkr : k.1 * r + r ≤ F.card * r := by nlinarith
    refine ⟨⟨k.1 * r + i, by omega⟩, ?_, ?_⟩
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hi]
    · have : (k.1 * r + i) / r = k.1 := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]
      have h4 : (⟨(k.1 * r + i) / r, by rw [this]; omega⟩ : Fin (F.card + Fintype.card {x // ¬ x ∈ F})) =
          Fin.castAdd _ k := by ext; simp [this]
      simp only [h4]
      simp [e, k]

theorem eligible_transfer {V : Type} (r n : ℕ) (e : V ≃ Fin n) (G : SimpleGraph V)
    (h1 : G.CliqueFree (r + 1)) (h2 : ∀ H : SimpleGraph V, G ≤ H → H.CliqueFree (r + 1) → H ≤ G)
    (h3 : ∀ x y, (∀ z, G.Adj x z ↔ G.Adj y z) → x = y) : eligible r (G.comap e.symm) := by
  refine ⟨h1.comap ⟨(SimpleGraph.Embedding.comap e.symm.toEmbedding G).toCopy⟩, ?_, ?_⟩
  · intro H hlt hH
    have h4 : (H.comap e).CliqueFree (r + 1) := hH.comap ⟨(SimpleGraph.Embedding.comap e.toEmbedding H).toCopy⟩
    have h5 := h2 (H.comap e) (by
      intro x y hxy
      exact hlt.le (by simpa using hxy)) h4
    refine absurd (le_antisymm hlt.le ?_) hlt.ne
    intro x y hxy
    have : (H.comap e).Adj (e.symm x) (e.symm y) := by simpa using hxy
    exact h5 this
  · intro x y h
    have := h3 (e.symm x) (e.symm y) (fun z => by simpa using h (e z))
    exact e.symm.injective this

theorem frame (r h d a k N : ℕ) (hr : 2 ≤ r) (hg : Gad r h d a k) (hk : k * r ≤ N) (ha : N ≤ a) :
    ∃ G : SimpleGraph (Fin (N + h)), eligible r G ∧
      (1 - 1 / (r : ℝ)) * N ^ 2 / 2 - N / 2 + d * N ≤ edges G := by
  classical
  obtain ⟨Z, W, _, _, _, Q, S, F, hZ, hW, hFk, hFne, hd, hcl, hbl, hinj, hz, hzc⟩ := hg
  obtain ⟨f, hf1, hf2⟩ := word_map r N hr W F ((Nat.mul_le_mul_right r hFk).trans hk) (hW ▸ ha)
  let part : Fin N → Fin r := fun u => ⟨u.1 % r, Nat.mod_lt _ (by omega)⟩
  have hpart : ∀ u v, part u = part v ↔ u.1 % r = v.1 % r := by intro u v; simp [part]
  have hf1' : ∀ u v, part u = part v → f u = f v → u = v := fun u v h => hf1 u v ((hpart u v).1 h)
  have hf2' : ∀ i, ∀ w ∈ F, ∃ u, part u = i ∧ f u = w := by
    intro i w hw
    obtain ⟨u, h1, h2⟩ := hf2 i.1 i.2 w hw
    exact ⟨u, Fin.ext h1, h2⟩
  let A : Fin N ⊕ Z → Fin N ⊕ Z → Prop := fun x y =>
    Sum.elim (fun u => Sum.elim (fun v => part u ≠ part v) (fun z => z ∈ S (part u) (f u)) y)
      (fun z => Sum.elim (fun v => z ∈ S (part v) (f v)) (fun z' => Q.Adj z z') y) x
  let G0 : SimpleGraph (Fin N ⊕ Z) :=
    { Adj := A
      symm := ⟨by
        rintro (u | z) (v | z') h
        · exact fun h' => h h'.symm
        · exact h
        · exact h
        · exact Q.adj_symm h⟩
      loopless := ⟨by
        rintro (u | z) h
        · exact h rfl
        · exact Q.loopless.irrefl z h⟩ }
  have A1 : ∀ u v, G0.Adj (Sum.inl u) (Sum.inl v) ↔ part u ≠ part v := fun u v => Iff.rfl
  have A2 : ∀ u z, G0.Adj (Sum.inl u) (Sum.inr z) ↔ z ∈ S (part u) (f u) := fun u z => Iff.rfl
  have A2' : ∀ u z, G0.Adj (Sum.inr z) (Sum.inl u) ↔ z ∈ S (part u) (f u) := fun u z => Iff.rfl
  have A3 : ∀ z z', G0.Adj (Sum.inr z) (Sum.inr z') ↔ Q.Adj z z' := fun u v => Iff.rfl
  have hfree : G0.CliqueFree (r + 1) := by
    intro t ht
    have hc := Finset.card_toLeft_add_card_toRight (u := t)
    rw [ht.card_eq] at hc
    have hI : (t.toLeft.image part).card = t.toLeft.card := by
      refine Finset.card_image_of_injOn ?_
      intro u hu v hv huv
      by_contra hne
      exact (A1 u v).1 (ht.isClique (Finset.mem_toLeft.1 hu) (Finset.mem_toLeft.1 hv) (by simpa using hne)) huv
    by_cases hT : t.toRight.Nonempty
    · have := hcl t.toRight (by
        intro z hz z' hz' hne
        exact (A3 z z').1 (ht.isClique (Finset.mem_toRight.1 hz) (Finset.mem_toRight.1 hz') (by simpa using hne))) hT
        (t.toLeft.image part) (by
          intro i hi
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi
          refine ⟨f u, fun z hz => ?_⟩
          exact (A2 u z).1 (ht.isClique (Finset.mem_toLeft.1 hu) (Finset.mem_toRight.1 hz) (by simp)))
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      rw [hT] at hc
      have := Finset.card_le_univ (t.toLeft.image part)
      simp at this hc
      omega
  have hblock : ∀ u y, Sum.inl u ≠ y → ¬ G0.Adj (Sum.inl u) y →
      ∃ K : Finset (Fin N ⊕ Z), G0.IsNClique (r - 1) K ∧ ∀ k ∈ K, G0.Adj (Sum.inl u) k ∧ G0.Adj y k := by
    rintro u (v | z) hne hna
    · rw [A1, not_not] at hna
      obtain ⟨w, hw⟩ := hFne
      choose g hg1 hg2 using fun i => hf2' i w hw
      refine ⟨(Finset.univ.erase (part u)).image (fun i => Sum.inl (g i)), ⟨?_, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        simp at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        rw [A1, hg1, hg1]
        rintro rfl; exact hxy rfl
      · rw [Finset.card_image_of_injective _ (fun a b h => by
          have := congrArg part (Sum.inl.inj h); rwa [hg1, hg1] at this)]
        simp
      · intro x hx
        simp at hx
        obtain ⟨a, ha, rfl⟩ := hx
        rw [A1, A1, hg1, ← hna]
        exact ⟨Ne.symm ha, Ne.symm ha⟩
    · rw [A2] at hna
      obtain ⟨T, J, h1, h2, h3, h4, h5, h6⟩ := hbl _ _ _ hna
      have : ∀ j : Fin r, ∃ v, part v = j ∧ (j ∈ J → insert z T ⊆ S j (f v)) := by
        intro j
        by_cases hj : j ∈ J
        · obtain ⟨w, hw, h⟩ := h6 j hj
          obtain ⟨v, hv, hv'⟩ := hf2' j w hw
          exact ⟨v, hv, fun _ => hv' ▸ h⟩
        · obtain ⟨w, hw⟩ := hFne
          obtain ⟨v, hv, hv'⟩ := hf2' j w hw
          exact ⟨v, hv, fun h => absurd h hj⟩
      choose g hg1 hg2 using this
      refine ⟨T.map Function.Embedding.inr ∪ J.image (fun i => Sum.inl (g i)), ⟨?_, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        simp at hx hy
        rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
        · rw [A3]
          exact h1 (by simp [ha]) (by simp [hb]) (by simpa using hxy)
        · rw [A2', hg1]
          exact hg2 b hb (by simp [ha])
        · rw [A2, hg1]
          exact hg2 a ha (by simp [hb])
        · rw [A1, hg1, hg1]
          rintro rfl; exact hxy rfl
      · rw [Finset.card_union_of_disjoint, Finset.card_map,
          Finset.card_image_of_injective _ (fun a b h => by
          have := congrArg part (Sum.inl.inj h); rwa [hg1, hg1] at this), h5]
        rw [Finset.disjoint_left]
        intro x hx hy
        simp at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        simp at hy
      · intro x hx
        simp at hx
        rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
        · rw [A2, A3]
          exact ⟨h3 ha, h1 (by simp) (by simp [ha]) (by rintro rfl; exact h2 ha)⟩
        · rw [A1, A2', hg1]
          exact ⟨by rintro rfl; exact h4 ha, hg2 a ha (by simp)⟩
  obtain ⟨G, hle, hmax⟩ := Finite.exists_le_maximal (p := fun G : SimpleGraph (Fin N ⊕ Z) => G.CliqueFree (r + 1)) hfree
  have hag : ∀ u y, G.Adj (Sum.inl u) y ↔ G0.Adj (Sum.inl u) y := by
    intro u y
    refine ⟨fun h => ?_, fun h => hle h⟩
    by_contra hna
    obtain ⟨K, hK, hK'⟩ := hblock u y h.ne hna
    have hK1 : G.IsNClique (r - 1) K := hK.mono hle
    have hK2 := hK1.insert (a := y) (fun b hb => hle (hK' b hb).2)
    have hK3 := hK2.insert (a := Sum.inl u) (fun b hb => by
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact h
      · exact hle (hK' b hb).1)
    rw [show r - 1 + 1 + 1 = r + 1 by omega] at hK3
    exact hmax.prop _ hK3
  have B1 : ∀ u v, G.Adj (Sum.inl u) (Sum.inl v) ↔ part u ≠ part v := fun u v => (hag _ _).trans (A1 u v)
  have B2 : ∀ u z, G.Adj (Sum.inl u) (Sum.inr z) ↔ z ∈ S (part u) (f u) := fun u v => (hag _ _).trans (A2 u v)
  have B2' : ∀ u z, G.Adj (Sum.inr z) (Sum.inl u) ↔ z ∈ S (part u) (f u) := fun u v => by
    rw [G.adj_comm, B2]
  have hcz : ∀ u z, ¬ ∀ x, G.Adj (Sum.inl u) x ↔ G.Adj (Sum.inr z) x := by
    intro u z h
    rcases hzc z (part u) with ⟨w, hw, h1⟩ | ⟨j, hj, w, hw, h1⟩
    · obtain ⟨v, hv, hv'⟩ := hf2' (part u) w hw
      have := h (Sum.inl v)
      rw [B1, B2', hv, hv'] at this
      exact this.2 h1 rfl
    · obtain ⟨v, hv, hv'⟩ := hf2' j w hw
      have := h (Sum.inl v)
      rw [B1, B2', hv, hv'] at this
      exact h1 (this.1 (Ne.symm hj))
  have htwin : ∀ x y, (∀ z, G.Adj x z ↔ G.Adj y z) → x = y := by
    rintro (u | z) (v | z') h
    · have hp : part u = part v := by
        by_contra hne
        exact G.loopless.irrefl _ ((h (Sum.inl v)).1 ((B1 u v).2 hne))
      have : S (part u) (f u) = S (part u) (f v) := by
        ext z
        have := h (Sum.inr z)
        rw [B2, B2, ← hp] at this
        exact this
      rw [hf1' u v hp (hinj _ this)]
    · exact absurd h (hcz u z')
    · exact absurd (fun x => (h x).symm) (hcz v z)
    · by_contra hne
      obtain ⟨i, w, hw, h1⟩ := hz z z' (by simpa using hne)
      obtain ⟨v, hv, hv'⟩ := hf2' i w hw
      have := h (Sum.inl v)
      rw [B2', B2', hv, hv'] at this
      exact h1 this
  let e : Fin N ⊕ Z ≃ Fin (N + h) := Fintype.equivFinOfCardEq (by simp [hZ])
  refine ⟨G.comap e.symm, eligible_transfer r _ e G hmax.prop (fun H h1 h2 => hmax.le_of_ge h2 h1) htwin, ?_⟩
  have h2 : 2 * edges (G.comap e.symm) = ∑ x, ∑ y, if G.Adj x y then 1 else 0 := by
    have := two_edges (G.comap e.symm)
    refine (this.trans ?_)
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp
  have h3 : ∀ u : Fin N, (N : ℝ) - N / r - 1 ≤ ((∑ v : Fin N, if G.Adj (Sum.inl u) (Sum.inl v) then 1 else 0 : ℕ) : ℝ) := by
    intro u
    have e1 : (∑ v : Fin N, if G.Adj (Sum.inl u) (Sum.inl v) then 1 else 0) + (Finset.univ.filter fun v => part u = part v).card = N := by
      rw [← Finset.card_filter]
      simp_rw [B1]
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (fun v => part u = part v)
      simp only [Finset.card_univ, Fintype.card_fin, ne_eq] at this ⊢
      omega
    have e2 : (Finset.univ.filter fun v => part u = part v).card ≤ N / r + 1 := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun v => part u = part v)
        (t := Finset.range (N / r + 1)) (fun v => v.1 / r) (by
          intro v _
          simp only [Finset.coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right v.2.le)) (by
          intro v hv v' hv' h
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, hpart] at hv hv'
          ext
          simp only at h
          rw [← Nat.div_add_mod v.1 r, ← Nat.div_add_mod v'.1 r, h, ← hv, ← hv'])
      simpa using this
    have e3 : ((N / r : ℕ) : ℝ) ≤ N / r := Nat.cast_div_le
    have e4 : ((∑ v : Fin N, if G.Adj (Sum.inl u) (Sum.inl v) then 1 else 0 : ℕ) : ℝ) + ((Finset.univ.filter fun v => part u = part v).card : ℝ) = N := by exact_mod_cast e1
    have e5 : ((Finset.univ.filter fun v => part u = part v).card : ℝ) ≤ (N / r : ℕ) + 1 := by exact_mod_cast e2
    linarith
  have h4 : ∀ u : Fin N, (∑ z : Z, if G.Adj (Sum.inl u) (Sum.inr z) then 1 else 0) = d := by
    intro u
    simp_rw [B2]
    rw [← hd (part u) (f u)]
    simp
  have h5 : (∑ z : Z, ∑ u : Fin N, if G.Adj (Sum.inr z) (Sum.inl u) then 1 else 0) = N * d := by
    rw [Finset.sum_comm]
    simp_rw [G.adj_comm (Sum.inr _), h4]
    simp
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib] at h2
  simp_rw [h4, h5] at h2
  have h6 : (N : ℝ) * (N - N / r - 1) ≤ ((∑ u : Fin N, ∑ v : Fin N, if G.Adj (Sum.inl u) (Sum.inl v) then 1 else 0 : ℕ) : ℝ) := by
    push_cast
    calc (N : ℝ) * (N - N / r - 1) = ∑ u : Fin N, ((N : ℝ) - N / r - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun u _ => by simpa using h3 u
  have h7 : ((∑ u : Fin N, ∑ v : Fin N, if G.Adj (Sum.inl u) (Sum.inl v) then 1 else 0 : ℕ) : ℝ) + 2 * (N * d) ≤ 2 * (edges (G.comap e.symm) : ℝ) := by
    have : (∑ u : Fin N, ∑ v : Fin N, if G.Adj (Sum.inl u) (Sum.inl v) then 1 else 0) + 2 * (N * d) ≤ 2 * edges (G.comap e.symm) := by
      rw [h2]; simp; omega
    exact_mod_cast this
  have h8 : (N : ℝ) * (N - N / r - 1) = (1 - 1 / (r : ℝ)) * N ^ 2 - N := by ring
  linarith

theorem turan_formula (r n : ℕ) (hr : 2 ≤ r) :
    (turan r n : ℝ) = ((1 - 1 / (r : ℝ)) * n ^ 2 - (n % r : ℕ) * (r - (n % r : ℕ)) / r) / 2 := by
  have hlt := Nat.mod_lt n (show 0 < r by omega)
  have hdm := Nat.div_add_mod n r
  unfold turan
  set s := n % r
  set q := n / r
  have hr0 : (r:ℝ) ≠ 0 := by positivity
  have key : (s * (q+1).choose 2 + (r - s) * q.choose 2) ≤ n.choose 2 := by
    have h1 : ((s * (q+1).choose 2 + (r - s) * q.choose 2 : ℕ):ℝ) ≤ (n.choose 2 : ℕ) := by
      push_cast [Nat.cast_choose_two, Nat.cast_sub hlt.le]
      have : (n:ℝ) = r * q + s := by exact_mod_cast hdm.symm
      rw [this]
      have a1 : (0:ℝ) ≤ s := by positivity
      have a2 : (0:ℝ) ≤ q := by positivity
      have a3 : (2:ℝ) ≤ r := by exact_mod_cast hr
      have a4 : (s:ℝ) * s ≥ s := by exact_mod_cast Nat.le_mul_self s
      nlinarith [mul_nonneg a1 a2, mul_nonneg (mul_nonneg a2 a2) (mul_nonneg (by linarith : (0:ℝ) ≤ r) (by linarith : (0:ℝ) ≤ r-1)), mul_nonneg (mul_nonneg a1 a2) (by linarith : (0:ℝ) ≤ r-1)]
    exact_mod_cast h1
  rw [Nat.cast_sub key]
  push_cast [Nat.cast_choose_two, Nat.cast_sub hlt.le]
  have : (n:ℝ) = r * q + s := by exact_mod_cast hdm.symm
  rw [this]
  field_simp
  ring

theorem upper_arith (r a h0 h1 d0 d1 κ : ℕ) (c : ℝ) (hr : 2 ≤ r) (ha : 2 ≤ a)
    (hg : ∀ m, 1 ≤ m → Gad r (h0 + h1 * m) (d0 + d1 * m) (a ^ m) (m * κ))
    (hc : (1 - 1 / (r : ℝ)) * h1 - d1 = c) (hc0 : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∃ G : SimpleGraph (Fin n), eligible r G ∧
        deficit r G ≤ c * (n * Real.log n / Real.log a) + C * n := by
  have hla : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, ((h0 + h1 * (Real.log n / Real.log a + 1) + κ * (Real.log n / Real.log a + 1) * r + 1)) ^ 2 ≤ (n : ℝ) := by
    have h1 : (fun x : ℝ => (h0 + h1 * (Real.log x / Real.log a + 1) + κ * (Real.log x / Real.log a + 1) * r + 1)) =o[Filter.atTop] (fun x : ℝ => x ^ (1/2 : ℝ)) := by
      have hl := isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)
      have hconst : ∀ K : ℝ, (fun _ : ℝ => K) =o[Filter.atTop] (fun x : ℝ => x ^ (1/2 : ℝ)) := fun K =>
        Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by norm_num))))
      have := (hl.const_mul_left ((h1 + κ * r) / Real.log a)).add (hconst (h0 + h1 + κ * r + 1))
      refine this.congr_left fun x => ?_
      field_simp
      ring
    have h2 := tendsto_natCast_atTop_atTop.eventually (h1.bound (show (0:ℝ) < 1 by norm_num))
    filter_upwards [h2] with n hn
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← sq_le_sq] at hn
    refine hn.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hlog
  refine ⟨h0 + c + 2, by positivity, max N0 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hq := hN0 n (le_trans (le_max_left _ _) hn)
  set m := Nat.clog a n with hm
  have hm1 : 1 ≤ m := Nat.clog_pos ha hn2
  have ham : n ≤ a ^ m := Nat.le_pow_clog ha n
  have hmL : (m : ℝ) ≤ Real.log n / Real.log a + 1 := by
    have h3 : a ^ (m - 1) < n := Nat.pow_pred_clog_lt_self ha hn2
    have h4 : ((a : ℝ)) ^ (m - 1) < n := by exact_mod_cast h3
    have h5 := Real.log_le_log (by positivity) h4.le
    rw [Real.log_pow, Nat.cast_sub hm1] at h5
    have : ((m : ℝ) - 1) ≤ Real.log n / Real.log a := by
      rw [le_div_iff₀ hla]; simpa using h5
    linarith
  set L := Real.log n / Real.log a + 1 with hL
  have hL1 : 1 ≤ L := le_trans (by exact_mod_cast hm1) hmL
  set h := h0 + h1 * m with hh
  have hr0 : (0:ℝ) < r := by positivity
  have hhL : (h : ℝ) ≤ h0 + h1 * L := by rw [hh]; push_cast; gcongr
  have hsmall : ((h : ℝ) + m * κ * r + 1) ^ 2 ≤ n := by
    refine le_trans ?_ hq
    have : (m : ℝ) * κ * r ≤ κ * L * r := by
      calc (m : ℝ) * κ * r ≤ L * κ * r := by gcongr
        _ = κ * L * r := by ring
    gcongr
  have hx1 : (1:ℝ) ≤ (h : ℝ) + m * κ * r + 1 := by
    have : (0:ℝ) ≤ (h : ℝ) + m * κ * r := by positivity
    linarith
  have hsum : h + m * κ * r + 1 ≤ n := by
    have : (h : ℝ) + m * κ * r + 1 ≤ n := by nlinarith
    exact_mod_cast this
  have hhsq : (h : ℝ) ^ 2 ≤ n := by
    refine le_trans ?_ hsmall
    have : (0:ℝ) ≤ m * κ * r := by positivity
    have : (h : ℝ) ≤ (h : ℝ) + m * κ * r + 1 := by linarith
    gcongr
  obtain ⟨G, hG, he⟩ := frame r h (d0 + d1 * m) (a ^ m) (m * κ) (n - h) hr (hg m hm1) (by omega) (by omega)
  have ht := turan_formula r n hr
  have hsr : (0:ℝ) ≤ (n % r : ℕ) * (r - (n % r : ℕ)) / r := by
    have : ((n % r : ℕ) : ℝ) ≤ r := by exact_mod_cast (Nat.mod_lt _ (by omega)).le
    have := sub_nonneg.2 this
    positivity
  have hMn : (n : ℝ) = ((n - h : ℕ) : ℝ) + h := by rw [Nat.cast_sub (by omega)]; ring
  have hnn : n - h + h = n := by omega
  suffices H : (turan r n : ℝ) - edges G ≤ c * (n * Real.log n / Real.log a) + (h0 + c + 2) * n by
    have key : ∀ k (hk : k = n) (G : SimpleGraph (Fin k)), eligible r G →
        (turan r n : ℝ) - edges G ≤ c * (n * Real.log n / Real.log a) + (h0 + c + 2) * n →
        ∃ G : SimpleGraph (Fin n), eligible r G ∧ deficit r G ≤ c * (n * Real.log n / Real.log a) + (h0 + c + 2) * n := by
      rintro k rfl G h1 h2
      exact ⟨G, h1, h2⟩
    exact key _ hnn G hG H
  rw [ht]
  set M : ℝ := ((n - h : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hrr : 0 ≤ 1 - 1 / (r:ℝ) ∧ 1 - 1 / (r:ℝ) ≤ 1 := by
    constructor
    · rw [sub_nonneg, div_le_one hr0]; exact_mod_cast (by omega : 1 ≤ r)
    · have : 0 ≤ 1 / (r:ℝ) := by positivity
      linarith
  set ρ := 1 - 1 / (r:ℝ)
  push_cast at he
  have h9 : (h : ℝ) = h0 + h1 * m := by rw [hh]; push_cast; ring
  have hh0 : (0:ℝ) ≤ h := by positivity
  have g1 : ρ * n ^ 2 / 2 - (ρ * M ^ 2 / 2 - M / 2 + (d0 + d1 * m) * M) = (ρ * h0 - d0 + c * m) * M + ρ * h ^ 2 / 2 + M / 2 := by
    rw [hMn, ← hc, h9]; ring
  have hMn' : M ≤ n := by linarith
  have g2 : (ρ * h0 - d0 + c * m) * M ≤ (h0 + c * L) * n := by
    have : (ρ * h0 - d0 + c * m) ≤ h0 + c * L := by
      have : ρ * h0 ≤ h0 := by nlinarith [hrr.2, (Nat.cast_nonneg h0 : (0:ℝ) ≤ h0)]
      have : c * m ≤ c * L := by gcongr
      have : (0:ℝ) ≤ d0 := by positivity
      linarith
    calc _ ≤ (h0 + c * L) * M := by gcongr
      _ ≤ _ := by gcongr
  have g3 : ρ * h ^ 2 / 2 ≤ n / 2 := by
    have : ρ * (h:ℝ) ^ 2 ≤ 1 * n := by gcongr; exact hrr.2
    linarith
  have g5 : c * (n * Real.log n / Real.log a) + (h0 + c + 2) * n = (h0 + c * L) * n + 2 * n := by
    rw [hL]; ring
  have : (0:ℝ) ≤ n := by positivity
  rw [g5]
  linarith

theorem upper_bound (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∃ G : SimpleGraph (Fin n), eligible r G ∧ deficit r G ≤ cost r n + C * n := by
  rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | h4
  · obtain ⟨C, hC, N, H⟩ := upper_arith 2 2 0 4 0 1 2 1 le_rfl le_rfl
      (fun m hm => by simpa using gad2 m hm) (by norm_num) (by norm_num)
    refine ⟨C, hC, N, fun n hn => ?_⟩
    obtain ⟨G, h1, h2⟩ := H n hn
    refine ⟨G, h1, h2.trans (le_of_eq ?_)⟩
    simp [cost]
  · obtain ⟨C, hC, N, H⟩ := upper_arith 3 6 0 9 0 4 6 2 (by norm_num) (by norm_num)
      (fun m hm => by simpa using gad3 m hm) (by norm_num) (by norm_num)
    refine ⟨C, hC, N, fun n hn => ?_⟩
    obtain ⟨G, h1, h2⟩ := H n hn
    refine ⟨G, h1, h2.trans (le_of_eq ?_)⟩
    simp [cost]
    field_simp
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    obtain ⟨C, hC, N, H⟩ := upper_arith (s + 1) s (s + 1) ((s + 1) * s) 1 ((s + 1) * (s - 1)) s 1 hr (by omega)
      (fun m hm => by
        have := gad4 s (by omega) m hm
        rwa [show (s + 1) * (1 + s * m) = s + 1 + (s + 1) * s * m by ring] at this)
      (by
        push_cast [Nat.cast_sub (show 1 ≤ s by omega)]
        field_simp
        ring) (by norm_num)
    refine ⟨C, hC, N, fun n hn => ?_⟩
    obtain ⟨G, h1, h2⟩ := H n hn
    refine ⟨G, h1, h2.trans (le_of_eq ?_)⟩
    unfold cost
    rw [if_neg (by omega), if_neg (by omega)]
    push_cast
    simp

noncomputable def qr (r : ℕ) : ℝ :=
  if r = 2 then 1 / 2 else if r = 3 then 1 / Real.sqrt 6 else 1 / ((r : ℝ) - 1)

def IsMC {Z : Type} [DecidableEq Z] (H : Finset (Finset Z)) (C : Finset Z) : Prop :=
  (∀ e ∈ H, (e ∩ C).Nonempty) ∧ ∀ z ∈ C, ∃ e ∈ H, e ∩ C = {z}

noncomputable def WW {Z : Type} [Fintype Z] [DecidableEq Z] (q : ℝ) (H : Finset (Finset Z)) : ℝ :=
  ∑ C ∈ @Finset.filter _ (IsMC H) (Classical.decPred _) Finset.univ, q ^ C.card

noncomputable def HH {Z : Type} [Fintype Z] [DecidableEq Z] (r : ℕ) (Q : SimpleGraph Z)
    (s : Finset Z → Prop) : Finset (Finset Z) :=
  @Finset.filter _ (fun e => Q.IsClique (e : Set Z) ∧ e.card ≤ r ∧ (∀ z ∈ e, s {z}) ∧ ¬ s e ∧
    ∀ e', e' ⊂ e → s e') (Classical.decPred _) Finset.univ

theorem mem_HH {Z : Type} [Fintype Z] [DecidableEq Z] (r : ℕ) (Q : SimpleGraph Z)
    (s : Finset Z → Prop) (e : Finset Z) : e ∈ HH r Q s ↔ Q.IsClique (e : Set Z) ∧ e.card ≤ r ∧
      (∀ z ∈ e, s {z}) ∧ ¬ s e ∧ ∀ e', e' ⊂ e → s e' := by
  simp [HH]

noncomputable def nsee {Z : Type} {r : ℕ} (sees : Fin r → Finset Z → Prop) (T : Finset Z) : ℕ :=
  (@Finset.filter _ (fun i => sees i T) (Classical.decPred _) Finset.univ).card

def tk {Z : Type} [DecidableEq Z] (x : Z) (H : Finset (Finset Z)) : Finset (Finset Z) :=
  H.filter fun e => x ∉ e

def om {Z : Type} [DecidableEq Z] (x : Z) (H : Finset (Finset Z)) : Finset (Finset Z) :=
  H.image fun e => e.erase x

theorem mem_tk {Z : Type} [DecidableEq Z] (x : Z) (H : Finset (Finset Z)) (e : Finset Z) :
    e ∈ tk x H ↔ e ∈ H ∧ x ∉ e := by simp [tk]

theorem mem_om {Z : Type} [DecidableEq Z] (x : Z) (H : Finset (Finset Z)) (e : Finset Z) :
    e ∈ om x H ↔ ∃ f ∈ H, f.erase x = e := by simp [om]

theorem WW_nonneg {Z : Type} [Fintype Z] [DecidableEq Z] (q : ℝ) (hq : 0 ≤ q) (H : Finset (Finset Z)) :
    0 ≤ WW q H := Finset.sum_nonneg fun _ _ => by positivity

theorem WW_nil {Z : Type} [Fintype Z] [DecidableEq Z] (q : ℝ) : WW q (∅ : Finset (Finset Z)) = 1 := by
  classical
  unfold WW
  have : @Finset.filter _ (IsMC (∅ : Finset (Finset Z))) (Classical.decPred _) Finset.univ = {∅} := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, IsMC]
    constructor
    · rintro ⟨_, h⟩
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨e, he, _⟩ := h z hz
      simp at he
    · rintro rfl; simp
  rw [this]; simp

theorem WW_take {Z : Type} [Fintype Z] [DecidableEq Z] (q : ℝ) (hq : 0 ≤ q) (H : Finset (Finset Z)) (x : Z) :
    ∑ C ∈ @Finset.filter _ (IsMC H) (Classical.decPred _) Finset.univ, (if x ∈ C then q ^ C.card else 0) ≤
      q * WW q (tk x H) := by
  classical
  rw [← Finset.sum_filter]
  have h1 : ∀ C ∈ (@Finset.filter _ (IsMC H) (Classical.decPred _) Finset.univ).filter (fun C => x ∈ C),
      q ^ C.card = q * q ^ (C.erase x).card := by
    intro C hC
    have hx := (Finset.mem_filter.1 hC).2
    rw [← pow_succ', Finset.card_erase_add_one hx]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hq
  rw [← Finset.sum_image (f := fun c : Finset Z => q ^ c.card) (g := fun C : Finset Z => C.erase x) (by
    intro C hC D hD h
    have hx := (Finset.mem_filter.1 hC).2
    have hy := (Finset.mem_filter.1 hD).2
    rw [← Finset.insert_erase hx, ← Finset.insert_erase hy]
    exact congrArg (insert x) h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro c hc
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
  obtain ⟨⟨h1, h2⟩, hx⟩ := hC
  constructor
  · intro e he
    rw [mem_tk] at he
    obtain ⟨z, hz⟩ := h1 e he.1
    rw [Finset.mem_inter] at hz
    exact ⟨z, by simp [hz.1, hz.2]; rintro rfl; exact he.2 hz.1⟩
  · intro z hz
    rw [Finset.mem_erase] at hz
    obtain ⟨e, he, hez⟩ := h2 z hz.2
    have hxe : x ∉ e := by
      intro hxe
      have : x ∈ e ∩ C := by simp [hxe, hx]
      rw [hez] at this
      exact hz.1 (Finset.mem_singleton.1 this).symm
    refine ⟨e, (mem_tk _ _ _).2 ⟨he, hxe⟩, ?_⟩
    rw [← hez]
    ext t
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨a, by rintro rfl; exact hxe a, c⟩

theorem WW_branch {Z : Type} [Fintype Z] [DecidableEq Z] (q : ℝ) (hq : 0 ≤ q) (H : Finset (Finset Z)) (x : Z) :
    WW q H ≤ q * WW q (tk x H) + WW q (om x H) := by
  classical
  have h1 : WW q H = ∑ C ∈ @Finset.filter _ (IsMC H) (Classical.decPred _) Finset.univ, (if x ∈ C then q ^ C.card else 0) +
      ∑ C ∈ @Finset.filter _ (IsMC H) (Classical.decPred _) Finset.univ, (if x ∉ C then q ^ C.card else 0) := by
    unfold WW
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases h : x ∈ C <;> simp [h]
  rw [h1]
  refine add_le_add (WW_take q hq H x) ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro C hC
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
  obtain ⟨⟨h1, h2⟩, hx⟩ := hC
  have key : ∀ e : Finset Z, e.erase x ∩ C = e ∩ C := by
    intro e; ext t
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, a⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨by rintro rfl; exact hx b, a⟩, b⟩
  constructor
  · intro e he
    obtain ⟨f, hf, rfl⟩ := (mem_om _ _ _).1 he
    rw [key]; exact h1 f hf
  · intro z hz
    obtain ⟨e, he, hez⟩ := h2 z hz
    exact ⟨e.erase x, (mem_om _ _ _).2 ⟨e, he, rfl⟩, by rw [key, hez]⟩

theorem WW_edge {Z : Type} [Fintype Z] [DecidableEq Z] (q : ℝ) (hq : 0 ≤ q) (H : Finset (Finset Z))
    (e : Finset Z) (he : e ∈ H) : WW q H ≤ ∑ x ∈ e, q * WW q (tk x H) := by
  classical
  refine le_trans ?_ (Finset.sum_le_sum fun x _ => WW_take q hq H x)
  rw [Finset.sum_comm]
  unfold WW
  refine Finset.sum_le_sum fun C hC => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
  obtain ⟨z, hz⟩ := hC.1 e he
  rw [Finset.mem_inter] at hz
  calc q ^ C.card = if z ∈ C then q ^ C.card else 0 := by simp [hz.2]
    _ ≤ _ := Finset.single_le_sum (f := fun x => if x ∈ C then q ^ C.card else 0) (fun x _ => by positivity) hz.1

theorem WW_edge' {Z : Type} [Fintype Z] [DecidableEq Z] (q : ℝ) (hq : 0 ≤ q) (H : Finset (Finset Z))
    (e : Finset Z) (he : e ∈ H) (k : ℕ) (hk : e.card ≤ k) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ x ∈ e, WW q (tk x H) ≤ M) : WW q H ≤ k * q * M := by
  refine (WW_edge q hq H e he).trans ?_
  calc ∑ x ∈ e, q * WW q (tk x H) ≤ ∑ x ∈ e, q * M := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) hq
    _ = e.card * (q * M) := by simp
    _ ≤ k * (q * M) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    _ = _ := by ring

theorem sub_tk {Z : Type} [DecidableEq Z] {x : Z} {H : Finset (Finset Z)} {V : Finset Z}
    (h : ∀ e ∈ H, e ⊆ V) : ∀ e ∈ tk x H, e ⊆ V.erase x := by
  intro e he
  rw [mem_tk] at he
  exact fun z hz => Finset.mem_erase.2 ⟨by rintro rfl; exact he.2 hz, h e he.1 hz⟩

theorem sub_om {Z : Type} [DecidableEq Z] {x : Z} {H : Finset (Finset Z)} {V : Finset Z}
    (h : ∀ e ∈ H, e ⊆ V) : ∀ e ∈ om x H, e ⊆ V.erase x := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := (mem_om _ _ _).1 he
  exact Finset.erase_subset_erase _ (h f hf)

theorem om_full {Z : Type} [DecidableEq Z] {x : Z} {H : Finset (Finset Z)} {k : ℕ}
    (h : ∀ e ∈ H, e.card ≤ k) : ∀ e ∈ om x H, e.card ≤ k ∧ (e.card = k → e ∈ H) := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := (mem_om _ _ _).1 he
  refine ⟨(Finset.card_le_card (Finset.erase_subset _ _)).trans (h f hf), fun hc => ?_⟩
  by_cases hx : x ∈ f
  · have := Finset.card_erase_add_one hx
    have := h f hf
    omega
  · rwa [Finset.erase_eq_of_notMem hx]

theorem W_big {Z : Type} [Fintype Z] [DecidableEq Z] (r : ℕ) (hr : 1 ≤ r) (q : ℝ) (hq : 0 < q)
    (hrq : ((r - 1 : ℕ) : ℝ) * q ≤ 1) (mk : Z → ℕ) : ∀ (V : Finset Z) (H : Finset (Finset Z)),
    (∀ e ∈ H, e ⊆ V) → (∀ e ∈ H, e.card ≤ r) → (∀ e ∈ H, e.card = r → ∃ z ∈ e, 1 ≤ mk z) →
    WW q H ≤ (1 + q) ^ (∑ z ∈ V, mk z) := by
  intro V
  induction V using Finset.strongInduction with
  | H V ih =>
  intro H h1 h2 h3
  have hb : (1:ℝ) ≤ 1 + q := by linarith
  have hmon : ∀ x, (1 + q) ^ (∑ z ∈ V.erase x, mk z) ≤ (1 + q) ^ (∑ z ∈ V, mk z) := fun x =>
    pow_le_pow_right₀ hb (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
  by_cases hH : H = ∅
  · subst hH; rw [WW_nil]; exact one_le_pow₀ hb
  have htk : ∀ x ∈ V, WW q (tk x H) ≤ (1 + q) ^ (∑ z ∈ V.erase x, mk z) := fun x hx =>
    ih _ (Finset.erase_ssubset hx) _ (sub_tk h1) (fun e he => h2 e ((mem_tk _ _ _).1 he).1)
      (fun e he => h3 e ((mem_tk _ _ _).1 he).1)
  by_cases hs : ∃ e ∈ H, e.card < r
  · obtain ⟨e, he, hc⟩ := hs
    refine (WW_edge' q hq.le H e he (r - 1) (by omega) _ (by positivity) (fun x hx => (htk x (h1 e he hx)).trans (hmon x))).trans ?_
    exact mul_le_of_le_one_left (by positivity) hrq
  · push Not at hs
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hH
    obtain ⟨z, hz, hmz⟩ := h3 e he (le_antisymm (h2 e he) (hs e he))
    have hzV := h1 e he hz
    have hom : WW q (om z H) ≤ (1 + q) ^ (∑ z ∈ V.erase z, mk z) :=
      ih _ (Finset.erase_ssubset hzV) _ (sub_om h1) (fun e he => (om_full h2 e he).1)
        (fun e he hc => h3 e ((om_full h2 e he).2 hc) hc)
    have h4 := WW_branch q hq.le H z
    have h5 := mul_le_mul_of_nonneg_left (htk z hzV) hq.le
    have h6 : (1 + q) ^ (∑ z ∈ V.erase z, mk z + 1) ≤ (1 + q) ^ (∑ z ∈ V, mk z) := by
      refine pow_le_pow_right₀ hb ?_
      rw [← Finset.sum_erase_add _ _ hzV]; omega
    rw [pow_succ] at h6
    nlinarith

theorem W_three {Z : Type} [Fintype Z] [DecidableEq Z] (q s : ℝ) (hq : 0 < q) (hs : 1 ≤ s)
    (hqs : 2 * q * s = 1) (hqs2 : q * s + 1 = s ^ 2) (mk : Z → ℕ) : ∀ (V : Finset Z) (H : Finset (Finset Z)) (t : ℕ),
    (∀ e ∈ H, e ⊆ V) → (∀ e ∈ H, e.card ≤ 3) → (∀ e ∈ H, e.card = 3 → ∃ z ∈ e, 1 ≤ mk z) →
    (∀ R : Finset Z, (∀ e ∈ H, e.card ≤ 2 → (e ∩ R).Nonempty) → t ≤ R.card) →
    WW q H * s ^ t ≤ s ^ (∑ z ∈ V, mk z) := by
  intro V
  induction V using Finset.strongInduction with
  | H V ih =>
  intro H t h1 h2 h3 h4
  have hs0 : 0 < s := by linarith
  have hmon : ∀ x, s ^ (∑ z ∈ V.erase x, mk z) ≤ s ^ (∑ z ∈ V, mk z) := fun x =>
    pow_le_pow_right₀ hs (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
  by_cases hH : H = ∅
  · subst hH
    have : t = 0 := by simpa using h4 ∅ (by simp)
    subst this
    rw [WW_nil]; simpa using one_le_pow₀ hs
  have htk : ∀ x ∈ V, WW q (tk x H) * s ^ (t - 1) ≤ s ^ (∑ z ∈ V.erase x, mk z) := fun x hx =>
    ih _ (Finset.erase_ssubset hx) _ _ (sub_tk h1) (fun e he => h2 e ((mem_tk _ _ _).1 he).1)
      (fun e he => h3 e ((mem_tk _ _ _).1 he).1) (by
        intro R hR
        have := h4 (insert x R) (by
          intro e he hc
          by_cases hx : x ∈ e
          · exact ⟨x, by simp [hx]⟩
          · obtain ⟨z, hz⟩ := hR e ((mem_tk _ _ _).2 ⟨he, hx⟩) hc
            rw [Finset.mem_inter] at hz
            exact ⟨z, by simp [hz.1, hz.2]⟩)
        have := Finset.card_insert_le x R
        omega)
  by_cases hsm : ∃ e ∈ H, e.card ≤ 2
  · obtain ⟨e, he, hc⟩ := hsm
    have h5 := WW_edge' q hq.le H e he 2 hc (s ^ (∑ z ∈ V, mk z) / s ^ (t - 1)) (by positivity) (fun x hx => by
      rw [le_div_iff₀ (by positivity)]
      exact (htk x (h1 e he hx)).trans (hmon x))
    have h6 : s ^ t ≤ s * s ^ (t - 1) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hs (by omega)
    calc WW q H * s ^ t ≤ ((2:ℕ) * q * (s ^ (∑ z ∈ V, mk z) / s ^ (t - 1))) * (s * s ^ (t - 1)) := by gcongr
      _ = (2 * q * s) * s ^ (∑ z ∈ V, mk z) := by push_cast; field_simp
      _ = _ := by rw [hqs, one_mul]
  · push Not at hsm
    have : t = 0 := by simpa using h4 ∅ (fun e he hc => absurd (hsm e he) (by omega))
    subst this
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hH
    have hec : e.card = 3 := le_antisymm (h2 e he) (hsm e he)
    obtain ⟨z, hz, hmz⟩ := h3 e he hec
    have hzV := h1 e he hz
    have hom : WW q (om z H) * s ^ 1 ≤ s ^ (∑ z ∈ V.erase z, mk z) :=
      ih _ (Finset.erase_ssubset hzV) _ _ (sub_om h1) (fun e he => (om_full h2 e he).1)
        (fun e he hc => h3 e ((om_full h2 e he).2 hc) hc) (by
          intro R hR
          obtain ⟨y, hy⟩ := hR (e.erase z) ((mem_om _ _ _).2 ⟨e, he, rfl⟩) (by rw [Finset.card_erase_of_mem hz]; omega)
          exact Finset.card_pos.2 ⟨y, (Finset.mem_inter.1 hy).2⟩)
    have h4 := WW_branch q hq.le H z
    have h5 := htk z hzV
    have h6 : s ^ (∑ z ∈ V.erase z, mk z + 1) ≤ s ^ (∑ z ∈ V, mk z) := by
      refine pow_le_pow_right₀ hs ?_
      rw [← Finset.sum_erase_add _ _ hzV]; omega
    rw [pow_succ] at h6
    simp only [Nat.zero_sub, pow_zero, mul_one, pow_one] at h5 hom ⊢
    set E := s ^ (∑ z ∈ V.erase z, mk z)
    have hE : 0 < E := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 hq.le
    have h8 : WW q H * s ≤ (q * s + 1) * E := by nlinarith
    rw [hqs2] at h8
    have h9 : WW q H ≤ s * E := by
      have : WW q H * s ≤ (s * E) * s := by nlinarith
      exact le_of_mul_le_mul_right this hs0
    linarith

def Inv4 {Z : Type} [DecidableEq Z] (mk ml : Z → ℕ) (V : Finset Z) (H : Finset (Finset Z)) : Prop :=
  ∀ e ∈ H, e ⊆ V ∧ e.card ≤ 4 ∧ (e.card = 4 → (∃ z ∈ e, 1 ≤ mk z) ∧ 2 ≤ ∑ z ∈ e, (mk z + ml z))

theorem inv_tk {Z : Type} [DecidableEq Z] {mk ml : Z → ℕ} {V : Finset Z} {H : Finset (Finset Z)} (x : Z)
    (h : Inv4 mk ml V H) : Inv4 mk ml (V.erase x) (tk x H) := fun e he =>
  ⟨sub_tk (fun e he => (h e he).1) e he, (h e ((mem_tk _ _ _).1 he).1).2⟩

theorem inv_om {Z : Type} [DecidableEq Z] {mk ml : Z → ℕ} {V : Finset Z} {H : Finset (Finset Z)} (x : Z)
    (h : Inv4 mk ml V H) : Inv4 mk ml (V.erase x) (om x H) := fun e he =>
  have h1 := om_full (fun e he => (h e he).2.1) e he
  ⟨sub_om (fun e he => (h e he).1) e he, h1.1, fun hc => (h e (h1.2 hc)).2.2 hc⟩

theorem inv_mono {Z : Type} [DecidableEq Z] {mk ml : Z → ℕ} {V V' : Finset Z} {H : Finset (Finset Z)}
    (hV : V ⊆ V') (h : Inv4 mk ml V H) : Inv4 mk ml V' H := fun e he =>
  ⟨(h e he).1.trans hV, (h e he).2⟩

theorem inv_drop {Z : Type} [DecidableEq Z] {mk ml : Z → ℕ} {V : Finset Z} {H : Finset (Finset Z)} (x : Z)
    (h : Inv4 mk ml V H) (hx : ∀ e ∈ H, x ∉ e) : Inv4 mk ml (V.erase x) H := fun e he =>
  ⟨fun z hz => Finset.mem_erase.2 ⟨by rintro rfl; exact hx e he hz, (h e he).1 hz⟩, (h e he).2⟩

theorem hit3 {Z : Type} [Fintype Z] [DecidableEq Z] {mk ml : Z → ℕ} {V : Finset Z} {H : Finset (Finset Z)}
    (hI : Inv4 mk ml V H) (g : Finset Z) (hg : g ∈ H) (hc : g.card = 3) (y : Z) (hy : y ∈ g) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ K, Inv4 mk ml (V.erase y) K → (∀ f ∈ H, Disjoint f g → f ∈ K) → WW (1/3) K ≤ M) : WW (1/3) H ≤ M := by
  have h1 := WW_branch (1/3) (by norm_num) H y
  have h2 := h (tk y H) (inv_tk y hI) (fun f hf hd => (mem_tk _ _ _).2 ⟨hf, fun h => Finset.disjoint_left.1 hd h hy⟩)
  have h3 := WW_edge' (1/3) (by norm_num) (om y H) (g.erase y) ((mem_om _ _ _).2 ⟨g, hg, rfl⟩) 2
    (by rw [Finset.card_erase_of_mem hy, hc]) M hM (fun v hv => by
      refine h _ (inv_mono (Finset.erase_subset _ _) (inv_tk v (inv_om y hI))) (fun f hf hd => ?_)
      refine (mem_tk _ _ _).2 ⟨(mem_om _ _ _).2 ⟨f, hf, ?_⟩, fun h => Finset.disjoint_left.1 hd h (Finset.mem_of_mem_erase hv)⟩
      exact Finset.erase_eq_of_notMem fun h => Finset.disjoint_left.1 hd h hy)
  push_cast at h3
  linarith

theorem two_pairs {Z : Type} [Fintype Z] [DecidableEq Z] {mk ml : Z → ℕ} {V : Finset Z} {H : Finset (Finset Z)}
    (hI : Inv4 mk ml V H) (a b : Finset Z) (ha : a ∈ H) (hb : b ∈ H) (hac : a.card = 2) (hbc : b.card = 2)
    (hab : a ≠ b) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ K, Inv4 mk ml V K → WW (1/3) K ≤ M) : WW (1/3) H ≤ 4 / 9 * M := by
  have ht : ∀ x K, Inv4 mk ml V K → Inv4 mk ml V (tk x K) := fun x K hK => inv_mono (Finset.erase_subset _ _) (inv_tk x hK)
  have ho : ∀ x K, Inv4 mk ml V K → Inv4 mk ml V (om x K) := fun x K hK => inv_mono (Finset.erase_subset _ _) (inv_om x hK)
  by_cases hd : Disjoint a b
  · have h1 := WW_edge' (1/3) (by norm_num) H a ha 2 hac.le (2 / 3 * M) (by positivity) (fun x hx => by
      have h2 := WW_edge' (1/3) (by norm_num) (tk x H) b ((mem_tk _ _ _).2 ⟨hb, Finset.disjoint_left.1 hd hx⟩) 2 hbc.le M hM
        (fun y _ => h _ (ht y _ (ht x _ hI)))
      push_cast at h2; linarith)
    push_cast at h1; linarith
  · rw [Finset.not_disjoint_iff] at hd
    obtain ⟨c, hca, hcb⟩ := hd
    have h1 := WW_branch (1/3) (by norm_num) H c
    have h2 := h _ (ht c _ hI)
    have hne : ¬ a.erase c ⊆ b.erase c := by
      intro hs
      have := Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_erase_of_mem hca, Finset.card_erase_of_mem hcb, hac, hbc])
      exact hab (by rw [← Finset.insert_erase hca, ← Finset.insert_erase hcb, this])
    have hac' : (a.erase c).card = 1 := by rw [Finset.card_erase_of_mem hca, hac]
    have h3 := WW_edge' (1/3) (by norm_num) (om c H) (a.erase c) ((mem_om _ _ _).2 ⟨a, ha, rfl⟩) 1 hac'.le
      (1 / 3 * M) (by positivity) (fun x hx => by
        have hxb : x ∉ b.erase c := by
          intro hxb
          apply hne
          obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hac'
          rw [hw] at hx ⊢
          rw [Finset.mem_singleton] at hx
          rw [Finset.singleton_subset_iff, ← hx]; exact hxb
        have h4 := WW_edge' (1/3) (by norm_num) (tk x (om c H)) (b.erase c)
          ((mem_tk _ _ _).2 ⟨(mem_om _ _ _).2 ⟨b, hb, rfl⟩, hxb⟩) 1 (by rw [Finset.card_erase_of_mem hcb, hbc]) M hM
          (fun y _ => h _ (ht y _ (ht x _ (ho c _ hI))))
        push_cast at h4; linarith)
    push_cast at h3
    linarith

set_option maxHeartbeats 1000000 in
theorem W4a {Z : Type} [Fintype Z] [DecidableEq Z] (u : ℝ) (hu1 : 1 ≤ u) (hu4 : u ^ 4 = 3 / 2) (hu3 : 4 / 3 ≤ u ^ 3)
    (hu2 : 6 / 5 ≤ u ^ 2) (mk ml : Z → ℕ) : ∀ (V : Finset Z) (H : Finset (Finset Z)), Inv4 mk ml V H →
    WW (1/3) H ≤ u ^ (∑ z ∈ V, (2 * mk z + ml z)) := by
  intro V
  induction V using Finset.strongInduction with
  | H V ih =>
  intro H hI
  have hu0 : 0 < u := by linarith
  have hE : ∀ V : Finset Z, 0 < u ^ (∑ z ∈ V, (2 * mk z + ml z)) := fun V => by positivity
  have IH : ∀ x ∈ V, ∀ V' ⊆ V.erase x, ∀ K, Inv4 mk ml V' K → WW (1/3) K ≤ u ^ (∑ z ∈ V', (2 * mk z + ml z)) := fun x hx V' hV' K hK =>
    ih V' (lt_of_le_of_lt hV' (Finset.erase_ssubset hx)) K hK
  -- weight comparison
  have hw : ∀ (V V' : Finset Z) (x : Z) (k : ℕ), x ∈ V → V' ⊆ V.erase x → k ≤ 2 * mk x + ml x →
      u ^ k * u ^ (∑ z ∈ V', (2 * mk z + ml z)) ≤ u ^ (∑ z ∈ V, (2 * mk z + ml z)) := by
    intro V V' x k hx hV' hk
    rw [← pow_add]
    refine pow_le_pow_right₀ hu1 ?_
    rw [← Finset.sum_erase_add _ _ hx]
    have := Finset.sum_le_sum_of_subset (f := fun z => 2 * mk z + ml z) hV'
    omega
  set E := u ^ (∑ z ∈ V, (2 * mk z + ml z)) with hEdef
  have hE0 : 0 < E := hE V
  by_cases hH : H = ∅
  · subst hH; rw [WW_nil]; exact one_le_pow₀ hu1
  by_cases hs : ∃ e ∈ H, e.card ≤ 3
  · obtain ⟨e, he, hc⟩ := hs
    have := WW_edge' (1/3) (by norm_num) H e he 3 hc E hE0.le (fun x hx => by
      have hxV := (hI e he).1 hx
      refine (IH x hxV _ subset_rfl _ (inv_tk x hI)).trans ?_
      simpa using hw V _ x 0 hxV subset_rfl (Nat.zero_le _))
    push_cast at this; linarith
  push Not at hs
  have h4 : ∀ e ∈ H, e.card = 4 := fun e he => by have := hs e he; have := (hI e he).2.1; omega
  by_cases D1 : ∃ e ∈ H, ∃ z ∈ e, 3 ≤ 2 * mk z + ml z
  · obtain ⟨e, he, z, hz, h3⟩ := D1
    have hzV := (hI e he).1 hz
    have a1 := IH z hzV _ subset_rfl _ (inv_tk z hI)
    have a2 := IH z hzV _ subset_rfl _ (inv_om z hI)
    have a3 := WW_branch (1/3) (by norm_num) H z
    have a4 := hw V _ z 3 hzV subset_rfl h3
    have a5 := hE (V.erase z)
    nlinarith
  push Not at D1
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hH
  by_cases D2 : ∃ e ∈ H, ∃ y ∈ e, ∃ z ∈ e, y ≠ z ∧ 1 ≤ mk y ∧ 1 ≤ mk z
  · obtain ⟨e, he, y, hy, z, hz, hyz, h1, h2⟩ := D2
    have hyV := (hI e he).1 hy
    have hzV : z ∈ V.erase y := Finset.mem_erase.2 ⟨Ne.symm hyz, (hI e he).1 hz⟩
    have a1 := IH y hyV _ subset_rfl _ (inv_tk y hI)
    have a3 := WW_branch (1/3) (by norm_num) H y
    have a4 := WW_branch (1/3) (by norm_num) (om y H) z
    have a5 := IH y hyV _ (Finset.erase_subset z _) _ (inv_tk z (inv_om y hI))
    have hze : z ∈ e.erase y := Finset.mem_erase.2 ⟨Ne.symm hyz, hz⟩
    have a6 := WW_edge' (1/3) (by norm_num) (om z (om y H)) ((e.erase y).erase z)
      ((mem_om _ _ _).2 ⟨_, (mem_om _ _ _).2 ⟨e, he, rfl⟩, rfl⟩) 2
      (by rw [Finset.card_erase_of_mem hze, Finset.card_erase_of_mem hy, h4 e he]) _ (hE ((V.erase y).erase z)).le
      (fun x hx => IH y hyV _ (Finset.erase_subset z _) _ (inv_mono (Finset.erase_subset _ _) (inv_tk x (inv_om z (inv_om y hI)))))
    have b1 := hw V _ y 2 hyV subset_rfl (by omega)
    have b2 := hw (V.erase y) _ z 2 hzV subset_rfl (by omega)
    have b3 : u ^ 4 * u ^ (∑ z ∈ (V.erase y).erase z, (2 * mk z + ml z)) ≤ E := by
      calc _ = u ^ 2 * (u ^ 2 * u ^ (∑ z ∈ (V.erase y).erase z, (2 * mk z + ml z))) := by ring
        _ ≤ u ^ 2 * u ^ (∑ z ∈ (V.erase y), (2 * mk z + ml z)) := by gcongr
        _ ≤ E := b1
    rw [hu4] at b3
    have b4 := hE (V.erase y)
    push_cast at a6
    have b5 : 6 / 5 * u ^ (∑ z ∈ (V.erase y), (2 * mk z + ml z)) ≤ E := le_trans (by gcongr) b1
    linarith
  push Not at D2
  obtain ⟨x, hx, hmx⟩ := ((hI e he).2.2 (h4 e he)).1
  have hxV := (hI e he).1 hx
  have hsec : ∀ f ∈ H, x ∈ f → ∃ y ∈ f, y ≠ x ∧ 1 ≤ 2 * mk y + ml y := by
    intro f hf hxf
    have h1 := ((hI f hf).2.2 (h4 f hf)).2
    rw [← Finset.sum_erase_add _ _ hxf] at h1
    have h2 := D1 f hf x hxf
    obtain ⟨y, hy, hy2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := f.erase x) (f := fun z => mk z + ml z) (by omega)
    exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy, by omega⟩
  have c1 := hw V _ x 2 hxV subset_rfl (by omega)
  have c1' : 6 / 5 * u ^ (∑ z ∈ (V.erase x), (2 * mk z + ml z)) ≤ E := le_trans (by gcongr) c1
  by_cases D3 : ∃ f ∈ H, x ∈ f ∧ f ≠ e
  · obtain ⟨f, hf, hxf, hfe⟩ := D3
    have a1 := IH x hxV _ subset_rfl _ (inv_tk x hI)
    have a3 := WW_branch (1/3) (by norm_num) H x
    have he' : e.erase x ∈ om x H := (mem_om _ _ _).2 ⟨e, he, rfl⟩
    have hf' : f.erase x ∈ om x H := (mem_om _ _ _).2 ⟨f, hf, rfl⟩
    have hec : (e.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, h4 e he]
    have hfc : (f.erase x).card = 3 := by rw [Finset.card_erase_of_mem hxf, h4 f hf]
    have hne : e.erase x ≠ f.erase x := fun h => hfe (by rw [← Finset.insert_erase hx, ← Finset.insert_erase hxf, h])
    have a0 := hE (V.erase x)
    by_cases hd : Disjoint (f.erase x) (e.erase x)
    · obtain ⟨y1, hy1, hy1x, hw1⟩ := hsec e he hx
      obtain ⟨y2, hy2, hy2x, hw2⟩ := hsec f hf hxf
      have m1 : y1 ∈ e.erase x := Finset.mem_erase.2 ⟨hy1x, hy1⟩
      have m2 : y2 ∈ f.erase x := Finset.mem_erase.2 ⟨hy2x, hy2⟩
      have hV1 : y1 ∈ V.erase x := Finset.erase_subset_erase _ (hI e he).1 m1
      have hV2 : y2 ∈ (V.erase x).erase y1 := Finset.mem_erase.2
        ⟨fun h => Finset.disjoint_left.1 hd m2 (h ▸ m1), Finset.erase_subset_erase _ (hI f hf).1 m2⟩
      have a5 := hit3 (inv_om x hI) _ he' hec y1 m1 _ (hE (((V.erase x).erase y1).erase y2)).le (fun K hK hK2 =>
        hit3 hK _ (hK2 _ hf' hd) hfc y2 m2 _ (hE _).le (fun K' hK' _ =>
          IH x hxV _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) _ hK'))
      have b2 := hw (V.erase x) _ y1 1 hV1 subset_rfl hw1
      have b3 := hw ((V.erase x).erase y1) _ y2 1 hV2 subset_rfl hw2
      have b4 : u ^ 4 * u ^ (∑ z ∈ ((V.erase x).erase y1).erase y2, (2 * mk z + ml z)) ≤ E := by
        calc _ = u ^ 2 * (u ^ 1 * (u ^ 1 * u ^ (∑ z ∈ ((V.erase x).erase y1).erase y2, (2 * mk z + ml z)))) := by ring
          _ ≤ u ^ 2 * (u ^ 1 * u ^ (∑ z ∈ ((V.erase x).erase y1), (2 * mk z + ml z))) := by gcongr
          _ ≤ u ^ 2 * u ^ (∑ z ∈ ((V.erase x)), (2 * mk z + ml z)) := by gcongr
          _ ≤ E := c1
      rw [hu4] at b4
      linarith
    · rw [Finset.not_disjoint_iff] at hd
      obtain ⟨c, hcf, hce⟩ := hd
      have a4 := WW_branch (1/3) (by norm_num) (om x H) c
      have a5 := IH x hxV _ (Finset.erase_subset c _) _ (inv_tk c (inv_om x hI))
      have a5' : u ^ (∑ z ∈ (V.erase x).erase c, (2 * mk z + ml z)) ≤ u ^ (∑ z ∈ (V.erase x), (2 * mk z + ml z)) :=
        pow_le_pow_right₀ hu1 (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
      have a6 := two_pairs (inv_om c (inv_om x hI)) ((e.erase x).erase c) ((f.erase x).erase c)
        ((mem_om _ _ _).2 ⟨_, he', rfl⟩) ((mem_om _ _ _).2 ⟨_, hf', rfl⟩)
        (by rw [Finset.card_erase_of_mem hce, hec]) (by rw [Finset.card_erase_of_mem hcf, hfc])
        (fun h => hne (by rw [← Finset.insert_erase hce, ← Finset.insert_erase hcf, h])) _ (hE _).le
        (fun K hK => IH x hxV _ (Finset.erase_subset c _) K hK)
      linarith
  · push Not at D3
    obtain ⟨y, hy, hyx, hwy⟩ := hsec e he hx
    have hyV : y ∈ V.erase x := Finset.mem_erase.2 ⟨hyx, (hI e he).1 hy⟩
    have a3 := WW_branch (1/3) (by norm_num) H y
    have hcomm : (V.erase y).erase x = (V.erase x).erase y := Finset.erase_right_comm
    have a1 : WW (1/3) (tk y H) ≤ u ^ (∑ z ∈ (V.erase x).erase y, (2 * mk z + ml z)) := by
      refine IH x hxV _ (Finset.erase_subset _ _) _ ?_
      rw [← hcomm]
      refine inv_drop x (inv_tk y hI) (fun f hf hxf => ?_)
      rw [mem_tk] at hf
      rw [D3 f hf.1 hxf] at hf
      exact hf.2 hy
    have a2 := WW_edge' (1/3) (by norm_num) (om y H) (e.erase y) ((mem_om _ _ _).2 ⟨e, he, rfl⟩) 3
      (by rw [Finset.card_erase_of_mem hy, h4 e he]) _ (hE ((V.erase x).erase y)).le (fun v hv => by
        refine IH x hxV _ (Finset.erase_subset _ _) _ ?_
        rw [← hcomm]
        refine inv_drop x (inv_mono (Finset.erase_subset _ _) (inv_tk v (inv_om y hI))) (fun f hf hxf => ?_)
        rw [mem_tk, mem_om] at hf
        obtain ⟨⟨g, hg, rfl⟩, hvg⟩ := hf
        rw [D3 g hg (Finset.mem_of_mem_erase hxf)] at hvg
        exact hvg hv)
    have b2 := hw (V.erase x) _ y 1 hyV subset_rfl hwy
    have b4 : u ^ 3 * u ^ (∑ z ∈ (V.erase x).erase y, (2 * mk z + ml z)) ≤ E := by
      calc _ = u ^ 2 * (u ^ 1 * u ^ (∑ z ∈ (V.erase x).erase y, (2 * mk z + ml z))) := by ring
        _ ≤ u ^ 2 * u ^ (∑ z ∈ (V.erase x), (2 * mk z + ml z)) := by gcongr
        _ ≤ E := c1
    have b5 := hE ((V.erase x).erase y)
    push_cast at a2
    nlinarith

set_option maxHeartbeats 1000000 in
theorem W4b {Z : Type} [Fintype Z] [DecidableEq Z] (u : ℝ) (hu1 : 1 ≤ u) (hu4 : u ^ 4 = 3 / 2) (hu3 : 4 / 3 ≤ u ^ 3)
    (hu2 : 6 / 5 ≤ u ^ 2) (mk ml : Z → ℕ) : ∀ (V : Finset Z) (H Tg : Finset (Finset Z)) (τ : ℕ), Inv4 mk ml V H →
    Tg ⊆ H → (∀ e ∈ Tg, e.card ≤ 3) → (∀ e ∈ Tg, e.card = 3 → ∃ z ∈ e, 1 ≤ mk z) →
    (∀ R : Finset Z, (∀ e ∈ Tg, (e ∩ R).Nonempty) → τ ≤ R.card) →
    WW (1/3) H * (u ^ 2) ^ τ ≤ u ^ (∑ z ∈ V, (2 * mk z + ml z)) := by
  intro V
  induction V using Finset.strongInduction with
  | H V ih =>
  intro H Tg τ hI hsub h3 hmk hτ
  have hu0 : 0 < u := by linarith
  set E := u ^ (∑ z ∈ V, (2 * mk z + ml z)) with hEdef
  have hE0 : 0 < E := by positivity
  have hmono : ∀ V' ⊆ V, u ^ (∑ z ∈ V', (2 * mk z + ml z)) ≤ E := fun V' h =>
    pow_le_pow_right₀ hu1 (Finset.sum_le_sum_of_subset h)
  have hu22 : u ^ 2 ≤ 3 / 2 := by nlinarith
  have hu21 : 1 ≤ u ^ 2 := by linarith
  by_cases hT : Tg = ∅
  · subst hT
    have : τ = 0 := by simpa using hτ ∅ (by simp)
    subst this
    simpa using W4a u hu1 hu4 hu3 hu2 mk ml V H hI
  have hstep : (u ^ 2) ^ τ ≤ u ^ 2 * (u ^ 2) ^ (τ - 1) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hu21 (by omega)
  have htk : ∀ x, ∀ R : Finset Z, (∀ e ∈ tk x Tg, (e ∩ R).Nonempty) → τ - 1 ≤ R.card := by
    intro x R hR
    have := hτ (insert x R) (by
      intro e he
      by_cases hx : x ∈ e
      · exact ⟨x, by simp [hx]⟩
      · obtain ⟨z, hz⟩ := hR e ((mem_tk _ _ _).2 ⟨he, hx⟩)
        rw [Finset.mem_inter] at hz
        exact ⟨z, by simp [hz.1, hz.2]⟩)
    have := Finset.card_insert_le x R
    omega
  have htksub : ∀ (x : Z) (A B : Finset (Finset Z)), A ⊆ B → tk x A ⊆ tk x B := by
    intro x A B h e he
    rw [mem_tk] at he ⊢
    exact ⟨h he.1, he.2⟩
  have hP : 0 < (u ^ 2) ^ (τ - 1) := by positivity
  have hW0 := WW_nonneg (1/3) (by norm_num) H
  by_cases hs : ∃ e ∈ Tg, e.card ≤ 2
  · obtain ⟨e, he, hc⟩ := hs
    have := WW_edge' (1/3) (by norm_num) H e (hsub he) 2 hc (E / (u ^ 2) ^ (τ - 1)) (by positivity) (fun x hx => by
      have hxV := (hI e (hsub he)).1 hx
      rw [le_div_iff₀ hP]
      exact (ih _ (Finset.erase_ssubset hxV) _ (tk x Tg) (τ - 1) (inv_tk x hI) (htksub x _ _ hsub)
        (fun e he => h3 e ((mem_tk _ _ _).1 he).1) (fun e he => hmk e ((mem_tk _ _ _).1 he).1) (htk x)).trans
        (hmono _ (Finset.erase_subset _ _)))
    have h5 : WW (1/3) H * (u ^ 2) ^ (τ - 1) ≤ 2 / 3 * E := by
      rw [← le_div_iff₀ hP]; push_cast at this; rw [mul_div_assoc]; linarith
    calc WW (1/3) H * (u ^ 2) ^ τ ≤ WW (1/3) H * (u ^ 2 * (u ^ 2) ^ (τ - 1)) := by gcongr
      _ = u ^ 2 * (WW (1/3) H * (u ^ 2) ^ (τ - 1)) := by ring
      _ ≤ 3 / 2 * (2 / 3 * E) := by gcongr
      _ = E := by ring
  · push Not at hs
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hT
    have hec : e.card = 3 := by have := hs e he; have := h3 e he; omega
    obtain ⟨z, hz, hmz⟩ := hmk e he hec
    have hzV := (hI e (hsub he)).1 hz
    set E' := u ^ (∑ z ∈ V.erase z, (2 * mk z + ml z)) with hE'
    have hE'0 : 0 < E' := by positivity
    have hEE : u ^ 2 * E' ≤ E := by
      rw [hE', hEdef, ← pow_add]
      refine pow_le_pow_right₀ hu1 ?_
      rw [← Finset.sum_erase_add _ _ hzV]; omega
    have a1 : WW (1/3) (tk z H) ≤ E' / (u ^ 2) ^ (τ - 1) := by
      rw [le_div_iff₀ hP]
      exact ih _ (Finset.erase_ssubset hzV) _ (tk z Tg) (τ - 1) (inv_tk z hI) (htksub z _ _ hsub)
        (fun e he => h3 e ((mem_tk _ _ _).1 he).1) (fun e he => hmk e ((mem_tk _ _ _).1 he).1) (htk z)
    have a2 := WW_edge' (1/3) (by norm_num) (om z H) (e.erase z) ((mem_om _ _ _).2 ⟨e, hsub he, rfl⟩) 2
      (by rw [Finset.card_erase_of_mem hz, hec]) (E' / (u ^ 2) ^ (τ - 1)) (by positivity) (fun x hx => by
        rw [le_div_iff₀ hP]
        have hs3 : ∀ f ∈ tk x (om z Tg), f.card ≤ 3 ∧ (f.card = 3 → f ∈ Tg) := fun f hf =>
          om_full h3 f ((mem_tk _ _ _).1 hf).1
        refine ih _ (Finset.erase_ssubset hzV) _ (tk x (om z Tg)) (τ - 1)
          (inv_mono (Finset.erase_subset _ _) (inv_tk x (inv_om z hI))) (htksub x _ _ ?_)
          (fun f hf => (hs3 f hf).1) (fun f hf hc => hmk f ((hs3 f hf).2 hc) hc) ?_
        · intro f hf
          obtain ⟨g, hg, rfl⟩ := (mem_om _ _ _).1 hf
          exact (mem_om _ _ _).2 ⟨g, hsub hg, rfl⟩
        · intro R hR
          refine htk x R (fun f hf => ?_)
          rw [mem_tk] at hf
          obtain ⟨y, hy⟩ := hR (f.erase z) ((mem_tk _ _ _).2 ⟨(mem_om _ _ _).2 ⟨f, hf.1, rfl⟩, fun h => hf.2 (Finset.mem_of_mem_erase h)⟩)
          rw [Finset.mem_inter] at hy
          exact ⟨y, Finset.mem_inter.2 ⟨Finset.mem_of_mem_erase hy.1, hy.2⟩⟩)
    have a3 := WW_branch (1/3) (by norm_num) H z
    have h5 : WW (1/3) H * (u ^ 2) ^ (τ - 1) ≤ E' := by
      rw [← le_div_iff₀ hP]; push_cast at a2; linarith
    calc WW (1/3) H * (u ^ 2) ^ τ ≤ WW (1/3) H * (u ^ 2 * (u ^ 2) ^ (τ - 1)) := by gcongr
      _ = u ^ 2 * (WW (1/3) H * (u ^ 2) ^ (τ - 1)) := by ring
      _ ≤ u ^ 2 * E' := by gcongr
      _ ≤ E := hEE

theorem nsee_eq {Z : Type} {r : ℕ} (sees : Fin r → Finset Z → Prop) (T : Finset Z)
    [DecidablePred fun i => sees i T] : nsee sees T = (Finset.univ.filter fun i => sees i T).card := by
  unfold nsee
  congr 1
  ext; simp

noncomputable def HP {Z : Type} [Fintype Z] [DecidableEq Z] {r : ℕ} (Q : SimpleGraph Z)
    (sees : Fin r → Finset Z → Prop) (P : Fin r → Finset Z) (i : Fin r) : Finset (Finset Z) :=
  (HH r Q (sees i)).filter fun e => Disjoint e (P i)

theorem pair_tree {Z : Type} [Fintype Z] [DecidableEq Z] {r : ℕ} (Q : SimpleGraph Z)
    (sees : Fin r → Finset Z → Prop) (q K : ℝ) (hq : 0 < q)
    (hleaf : ∀ P : Fin r → Finset Z, (∀ j, ∀ z ∈ P j, sees j {z}) → (∀ i, ∀ e ∈ HP Q sees P i, e.card ≠ 2) →
      (∏ i, WW q (HP Q sees P i)) * (2 * q) ^ (∑ i, (P i).card) ≤ K) :
    ∀ (N : ℕ) (P : Fin r → Finset Z), ∑ i, (HP Q sees P i).card ≤ N → (∀ j, ∀ z ∈ P j, sees j {z}) →
      (∏ i, WW q (HP Q sees P i)) * (2 * q) ^ (∑ i, (P i).card) ≤ K := by
  classical
  intro N
  induction N with
  | zero =>
    intro P hN hP
    refine hleaf P hP (fun i e he => ?_)
    have h1 := Finset.single_le_sum (f := fun i => (HP Q sees P i).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 := Finset.card_pos.2 ⟨e, he⟩
    omega
  | succ N ih =>
    intro P hN hP
    by_cases hl : ∀ i, ∀ e ∈ HP Q sees P i, e.card ≠ 2
    · exact hleaf P hP hl
    push Not at hl
    obtain ⟨i, e, he, hc⟩ := hl
    have he' := he
    simp only [HP, Finset.mem_filter, mem_HH] at he'
    have hrest : 0 ≤ ∏ j ∈ Finset.univ.erase i, WW q (HP Q sees P j) := Finset.prod_nonneg fun _ _ => WW_nonneg q hq.le _
    have hx : ∀ x ∈ e, (WW q (tk x (HP Q sees P i)) * ∏ j ∈ Finset.univ.erase i, WW q (HP Q sees P j)) *
        (2 * q) ^ (∑ i, (P i).card + 1) ≤ K := by
      intro x hx
      let P' := Function.update P i (insert x (P i))
      have hxP : x ∉ P i := Finset.disjoint_left.1 he'.2 hx
      have e1 : HP Q sees P' i = tk x (HP Q sees P i) := by
        ext f
        simp only [HP, P', mem_tk, Finset.mem_filter, Function.update_self, Finset.disjoint_insert_right]
        tauto
      have e2 : ∀ j ∈ Finset.univ.erase i, HP Q sees P' j = HP Q sees P j := by
        intro j hj
        simp only [HP, P', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have e3 : ∑ j, (P' j).card = ∑ i, (P i).card + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (fun j => (P j).card) (Finset.mem_univ i)]
        rw [Finset.sum_congr rfl (fun j hj => by
          show (P' j).card = (P j).card
          simp only [P', Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
        simp only [P', Function.update_self, Finset.card_insert_of_notMem hxP]
        ring
      have h1 := ih P' (by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hN ⊢
        rw [Finset.sum_congr rfl (fun j hj => by rw [e2 j hj]), e1]
        have : (tk x (HP Q sees P i)).card < (HP Q sees P i).card :=
          Finset.card_lt_card (Finset.filter_ssubset.2 ⟨e, he, by simpa using hx⟩)
        omega) (by
        intro j z hz
        by_cases hj : j = i
        · subst hj
          simp only [P', Function.update_self, Finset.mem_insert] at hz
          rcases hz with rfl | hz
          · exact he'.1.2.2.1 _ hx
          · exact hP _ z hz
        · simp only [P', Function.update_of_ne hj] at hz
          exact hP j z hz)
      rw [e3, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), e1, Finset.prod_congr rfl (fun j hj => by rw [e2 j hj])] at h1
      exact h1
    have h2 := WW_edge q hq.le _ e he
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    set R := ∏ j ∈ Finset.univ.erase i, WW q (HP Q sees P j)
    set p := ∑ i, (P i).card
    have hp : 0 < (2 * q) ^ p := by positivity
    calc WW q (HP Q sees P i) * R * (2 * q) ^ p ≤ (∑ x ∈ e, q * WW q (tk x (HP Q sees P i))) * R * (2 * q) ^ p := by gcongr
      _ = ∑ x ∈ e, 1 / 2 * ((WW q (tk x (HP Q sees P i)) * R) * (2 * q) ^ (p + 1)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pow_succ]; ring
      _ ≤ ∑ x ∈ e, 1 / 2 * K := Finset.sum_le_sum fun x h => mul_le_mul_of_nonneg_left (hx x h) (by norm_num)
      _ = K := by rw [Finset.sum_const, hc]; simp

noncomputable def cntP {Z : Type} [DecidableEq Z] {r : ℕ} (P : Fin r → Finset Z) (i : Fin r) (z : Z) : ℕ :=
  (Finset.univ.filter fun k => k ≠ i ∧ z ∈ P k).card

theorem prim {Z : Type} [Fintype Z] [DecidableEq Z] (r : ℕ) (hr : 2 ≤ r) (Q : SimpleGraph Z)
    (sees : Fin r → Finset Z → Prop) (hmono : ∀ i T T', T' ⊆ T → sees i T → sees i T')
    (hcl : ∀ T : Finset Z, Q.IsClique (T : Set Z) → T.Nonempty → nsee sees T + T.card ≤ r)
    (P : Fin r → Finset Z)
    (hleaf : ∀ k y z, y ≠ z → ({y, z} : Finset Z) ∈ HH r Q (sees k) → y ∈ P k ∨ z ∈ P k)
    (S0 : Finset (Fin r)) (i : Fin r) (hi : i ∈ S0) (e : Finset Z) (he : Q.IsClique (e : Set Z))
    (hc : r < e.card + S0.card) (h1 : ∀ z ∈ e, ∀ k ∈ S0, sees k {z})
    (h2 : ∀ y ∈ e, ∀ z ∈ e, y ≠ z → ∀ k ∈ S0, sees k {y, z}) :
    ∃ z ∈ e, 1 ≤ (r - 1 - nsee sees {z}) + cntP P i z := by
  classical
  by_contra hcon
  push Not at hcon
  have hP : ∀ z ∈ e, ∀ k, k ≠ i → z ∉ P k := by
    intro z hz k hk hzk
    have : 0 < cntP P i z := Finset.card_pos.2 ⟨k, by simp [hk, hzk]⟩
    have := hcon z hz
    omega
  have huniq : ∀ z, ∃ k, z ∈ e → ¬ sees k {z} ∧ ∀ k', ¬ sees k' {z} → k' = k := by
    intro z
    by_cases hz : z ∈ e
    · have a1 := hcl {z} (by simp) (by simp)
      have a2 := hcon z hz
      rw [Finset.card_singleton] at a1
      have a3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r))) (fun i => sees i {z})
      rw [← nsee_eq] at a3
      simp only [Finset.card_univ, Fintype.card_fin] at a3
      have a4 : (Finset.univ.filter fun i => ¬ sees i {z}).card = 1 := by omega
      obtain ⟨k, hk⟩ := Finset.card_eq_one.1 a4
      have a5 : ∀ k', ¬ sees k' {z} ↔ k' = k := by
        intro k'
        have : k' ∈ (Finset.univ.filter fun i => ¬ sees i {z}) ↔ k' ∈ ({k} : Finset (Fin r)) := by rw [hk]
        simpa using this
      exact ⟨k, fun _ => ⟨(a5 k).2 rfl, fun k' => (a5 k').1⟩⟩
    · exact ⟨i, fun h => absurd h hz⟩
  choose f hf using huniq
  obtain ⟨y, hy, z, hz, hyz, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := e) (t := S0ᶜ) (f := f)
    (by
      have := Finset.card_le_univ S0
      rw [Fintype.card_fin] at this
      rw [Finset.card_compl, Fintype.card_fin]; omega) (by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_compl]
      intro h
      exact (hf z hz).1 (h1 z hz _ h))
  have hpc : Q.IsClique ((({y, z} : Finset Z)) : Set Z) := he.subset (by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · exact hy
    · exact hz)
  have b1 := hcl {y, z} hpc (by simp)
  rw [Finset.card_pair hyz] at b1
  have hex : ∃ k', k' ≠ f y ∧ ¬ sees k' {y, z} := by
    by_contra hno
    push Not at hno
    have : (Finset.univ.erase (f y)).card ≤ nsee sees {y, z} := by
      rw [nsee_eq]
      refine Finset.card_le_card fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hno k (Finset.ne_of_mem_erase hk)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at this
    simp at this
    omega
  obtain ⟨k', hk1, hk2⟩ := hex
  have hk'i : k' ≠ i := by
    rintro rfl
    exact hk2 (h2 y hy z hz hyz _ hi)
  have sy : sees k' {y} := by
    by_contra h; exact hk1 ((hf y hy).2 _ h)
  have sz : sees k' {z} := by
    by_contra h; exact hk1 (hfe ▸ (hf z hz).2 _ h)
  rcases hleaf k' y z hyz (by
    rw [mem_HH]
    refine ⟨hpc, by rw [Finset.card_pair hyz]; exact hr, ?_, hk2, ?_⟩
    · intro t ht
      simp at ht
      rcases ht with rfl | rfl
      · exact sy
      · exact sz
    · intro e' he'
      have hcard := Finset.card_lt_card he'
      rw [Finset.card_pair hyz] at hcard
      by_cases hye : y ∈ e'
      · refine hmono k' {y} e' ?_ sy
        intro t ht
        rw [Finset.mem_singleton]
        exact Finset.card_le_one.1 (by omega) t ht y hye
      · refine hmono k' {z} e' ?_ sz
        intro t ht
        have := he'.1 ht
        simp at this
        rcases this with rfl | rfl
        · exact absurd ht hye
        · simp) with h | h
  · exact hP y hy k' hk'i h
  · exact hP z hz k' hk'i h

noncomputable def av {Z : Type} [Fintype Z] {r : ℕ} (sees : Fin r → Finset Z → Prop) (i : Fin r) : Finset Z :=
  @Finset.filter _ (fun z => sees i {z}) (Classical.decPred _) Finset.univ

theorem mem_av {Z : Type} [Fintype Z] {r : ℕ} (sees : Fin r → Finset Z → Prop) (i : Fin r) (z : Z) :
    z ∈ av sees i ↔ sees i {z} := by simp [av]

theorem dcount {Z : Type} [Fintype Z] [DecidableEq Z] (r : ℕ)
    (sees : Fin r → Finset Z → Prop)
    (hn : ∀ z, nsee sees {z} + 1 ≤ r) (P : Fin r → Finset Z) (hP : ∀ j, ∀ z ∈ P j, sees j {z}) :
    ∑ i, ∑ z ∈ av sees i, cntP P i z ≤ (r - 2) * ∑ j, (P j).card := by
  classical
  have h1 : ∑ i, ∑ z ∈ av sees i, cntP P i z = ∑ k, ∑ z, ∑ i, if (sees i {z} ∧ k ≠ i ∧ z ∈ P k) then 1 else 0 := by
    have : ∀ i, ∑ z ∈ av sees i, cntP P i z = ∑ z, ∑ k, if (sees i {z} ∧ k ≠ i ∧ z ∈ P k) then 1 else 0 := by
      intro i
      unfold av
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : sees i {z}
      · simp only [h, if_true, true_and, cntP, Finset.card_filter]
      · simp [h]
    simp_rw [this]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h2 : ∀ z, (∑ i, if (sees i {z} ∧ k ≠ i ∧ z ∈ P k) then 1 else 0) ≤ if z ∈ P k then r - 2 else 0 := by
    intro z
    by_cases hz : z ∈ P k
    · simp only [hz, and_true, if_true]
      rw [← Finset.card_filter]
      have : (Finset.univ.filter fun i => sees i {z} ∧ k ≠ i) = (Finset.univ.filter fun i => sees i {z}).erase k := by
        ext i; simp [and_comm, eq_comm]
      rw [this, Finset.card_erase_of_mem (by simpa using hP k z hz), ← nsee_eq]
      have := hn z
      omega
    · simp [hz]
  refine (Finset.sum_le_sum fun z _ => h2 z).trans ?_
  rw [← Finset.sum_filter]
  simp [mul_comm]

theorem bcount {Z : Type} [Fintype Z] [DecidableEq Z] (r : ℕ) (A : Finset Z)
    (sees : Fin r → Finset Z → Prop) (hA : ∀ i z, sees i {z} → z ∈ A) :
    ∑ i, ∑ z ∈ av sees i, (r - 1 - nsee sees {z}) ≤ (r - 2) * ∑ z ∈ A, (r - 1 - nsee sees {z}) := by
  classical
  have h1 : ∀ i, ∑ z ∈ av sees i, (r - 1 - nsee sees {z}) = ∑ z ∈ A, if sees i {z} then (r - 1 - nsee sees {z}) else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext z
    rw [mem_av, Finset.mem_filter]
    exact ⟨fun h => ⟨hA i z h, h⟩, fun h => h.2⟩
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, ← nsee_eq, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (r - 1 - nsee sees {z}) with h | h
  · simp [h]
  · exact Nat.mul_le_mul_right _ (by omega)

theorem cover_core (r : ℕ) (hr : 2 ≤ r) {Z : Type} [Fintype Z] [DecidableEq Z] (Q : SimpleGraph Z)
    (sees : Fin r → Finset Z → Prop) (q g : ℝ) (B : ℕ) (hq : 0 < q) (hg : 1 ≤ g) (hqg : 2 * q * g ≤ 1)
    (hleaf : ∀ P : Fin r → Finset Z, (∀ j, ∀ z ∈ P j, sees j {z}) → (∀ i, ∀ e ∈ HP Q sees P i, e.card ≠ 2) →
      (∏ i, WW q (HP Q sees P i)) ≤ g ^ (B + ∑ i, (P i).card)) :
    ∏ i, WW q (HH r Q (sees i)) ≤ (1 / q) ^ B := by
  have h1 := pair_tree Q sees q (g ^ B) hq (fun P h1 h2 => by
    have h3 := hleaf P h1 h2
    calc _ ≤ g ^ (B + ∑ i, (P i).card) * (2 * q) ^ (∑ i, (P i).card) := by gcongr
      _ = g ^ B * (2 * q * g) ^ (∑ i, (P i).card) := by rw [pow_add, mul_pow (2 * q) g]; ring
      _ ≤ g ^ B * 1 := by gcongr; exact pow_le_one₀ (by positivity) hqg
      _ = _ := mul_one _) _ (fun _ => ∅) le_rfl (by simp)
  have h2 : ∀ i, HP Q sees (fun _ => ∅) i = HH r Q (sees i) := by intro i; simp [HP]
  simp only [h2, Finset.card_empty, Finset.sum_const_zero, pow_zero, mul_one] at h1
  refine h1.trans ?_
  gcongr
  rw [le_div_iff₀ hq]
  nlinarith

theorem cover_lemma (r : ℕ) (hr : 2 ≤ r) {Z : Type} [Fintype Z] [DecidableEq Z] (Q : SimpleGraph Z)
    (A : Finset Z) (sees : Fin r → Finset Z → Prop) (h0 : ∀ i, sees i ∅)
    (hmono : ∀ i T T', T' ⊆ T → sees i T → sees i T') (hA : ∀ i z, sees i {z} → z ∈ A)
    (hcl : ∀ T : Finset Z, Q.IsClique (T : Set Z) → T.Nonempty → nsee sees T + T.card ≤ r) :
    ∏ i, WW (qr r) (HH r Q (sees i)) ≤ (1 / qr r) ^ (∑ z ∈ A, (r - 1 - nsee sees {z})) := by
  classical
  have hn : ∀ z, nsee sees {z} + 1 ≤ r := fun z => by simpa using hcl {z} (by simp) (by simp)
  have hsub : ∀ P i, ∀ e ∈ HP Q sees P i, e ⊆ av sees i := by
    intro P i e he z hz
    simp only [HP, Finset.mem_filter, mem_HH] at he
    rw [mem_av]; exact he.1.2.2.1 z hz
  have hcard : ∀ P i, ∀ e ∈ HP Q sees P i, e.card ≤ r := by
    intro P i e he
    simp only [HP, Finset.mem_filter, mem_HH] at he
    exact he.1.2.1
  have hlf : ∀ P : Fin r → Finset Z, (∀ i, ∀ e ∈ HP Q sees P i, e.card ≠ 2) →
      ∀ k y z, y ≠ z → ({y, z} : Finset Z) ∈ HH r Q (sees k) → y ∈ P k ∨ z ∈ P k := by
    intro P hP k y z hyz he
    by_contra hno
    push Not at hno
    refine hP k {y, z} ?_ (Finset.card_pair hyz)
    simp only [HP, Finset.mem_filter]
    refine ⟨he, ?_⟩
    simp [hno.1, hno.2]
  have hpr : 3 ≤ r → ∀ P : Fin r → Finset Z, (∀ i, ∀ e ∈ HP Q sees P i, e.card ≠ 2) →
      ∀ i, ∀ e ∈ HP Q sees P i, e.card = r → ∃ z ∈ e, 1 ≤ (r - 1 - nsee sees {z}) + cntP P i z := by
    intro h3 P hP i e he hc
    simp only [HP, Finset.mem_filter, mem_HH] at he
    refine prim r hr Q sees hmono hcl P (hlf P hP) {i} i (by simp) e he.1.1 (by simp; omega) ?_ ?_
    · intro z hz k hk
      rw [Finset.mem_singleton.1 hk]; exact he.1.2.2.1 z hz
    · intro y hy z hz hyz k hk
      rw [Finset.mem_singleton.1 hk]
      refine he.1.2.2.2.2 _ (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
      · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
      · rintro rfl; rw [Finset.card_pair hyz] at hc; omega
  set B := ∑ z ∈ A, (r - 1 - nsee sees {z}) with hB
  have hmarks : ∀ P : Fin r → Finset Z, (∀ j, ∀ z ∈ P j, sees j {z}) →
      ∑ i, ∑ z ∈ av sees i, ((r - 1 - nsee sees {z}) + cntP P i z) ≤ (r - 2) * (B + ∑ i, (P i).card) := by
    intro P hP
    simp_rw [Finset.sum_add_distrib]
    rw [mul_add]
    exact add_le_add (bcount r A sees hA) (dcount r sees hn P hP)
  rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4 ∨ 5 ≤ r) with rfl | rfl | rfl | h5
  · have hq : qr 2 = 1 / 2 := by simp [qr]
    rw [hq]
    refine (Finset.prod_le_one (fun i _ => WW_nonneg _ (by norm_num) _) (fun i _ => ?_)).trans (one_le_pow₀ (by norm_num))
    have := W_big 3 (by norm_num) (1/2) (by norm_num) (by norm_num) (fun _ => 0) Finset.univ (HH 2 Q (sees i)) (by simp)
      (fun e he => by rw [mem_HH] at he; omega) (fun e he hc => by rw [mem_HH] at he; omega)
    simpa using this
  · set s := Real.sqrt (3 / 2) with hs
    have hs2 : s ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 < s := Real.sqrt_pos.2 (by norm_num)
    have hs1 : 1 ≤ s := by nlinarith
    have hq : qr 3 = 1 / (2 * s) := by
      have : Real.sqrt 6 = 2 * s := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]; nlinarith
      simp [qr, this]
    have hq0 : 0 < qr 3 := by rw [hq]; positivity
    have hqs : 2 * qr 3 * s = 1 := by rw [hq]; field_simp
    refine cover_core 3 hr Q sees _ s B hq0 hs1 hqs.le (fun P h1 h2 => ?_)
    have hW : ∀ i, WW (qr 3) (HP Q sees P i) ≤ s ^ (∑ z ∈ av sees i, ((3 - 1 - nsee sees {z}) + cntP P i z)) := by
      intro i
      have := W_three (qr 3) s hq0 hs1 hqs (by nlinarith) (fun z => (3 - 1 - nsee sees {z}) + cntP P i z) (av sees i)
        (HP Q sees P i) 0 (hsub P i) (hcard P i) (hpr le_rfl P h2 i) (fun _ _ => Nat.zero_le _)
      simpa using this
    refine (Finset.prod_le_prod (fun i _ => WW_nonneg _ hq0.le _) (fun i _ => hW i)).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    refine pow_le_pow_right₀ hs1 ((hmarks P h1).trans ?_)
    simp
  · have hq : qr 4 = 1 / 3 := by simp [qr]; norm_num
    rw [hq]
    set t := Real.sqrt (3 / 2) with ht
    have ht2 : t ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have ht0 : 0 < t := Real.sqrt_pos.2 (by norm_num)
    set u := Real.sqrt t with hu
    have hu2 : u ^ 2 = t := Real.sq_sqrt ht0.le
    have hu0 : 0 < u := Real.sqrt_pos.2 ht0
    have ht1 : 6 / 5 ≤ t := by nlinarith
    have ht12 : 61 / 50 ≤ t := by nlinarith
    have hu1 : 11 / 10 ≤ u ∧ 1 ≤ u := by constructor <;> nlinarith
    have hu3 : 4 / 3 ≤ u ^ 3 := by
      have : u ^ 3 = t * u := by rw [← hu2]; ring
      rw [this]; nlinarith [hu1.1]
    have hu4 : u ^ 4 = 3 / 2 := by rw [← ht2, ← hu2]; ring
    refine cover_core 4 hr Q sees _ (3 / 2) B (by norm_num) (by norm_num) (by norm_num) (fun P h1 h2 => ?_)
    let mk : Fin 4 → Z → ℕ := fun i z => (4 - 1 - nsee sees {z}) + cntP P i z
    let Tg : Fin 4 → Finset (Finset Z) := fun i => (HP Q sees P i).filter fun e => e.card = 3 ∧ ∃ z ∈ e, 1 ≤ mk i z
    have hR : ∀ i, ∃ R : Finset Z, (∀ e ∈ Tg i, (e ∩ R).Nonempty) ∧ (∀ z ∈ R, sees i {z}) ∧
        ∀ R', (∀ e ∈ Tg i, (e ∩ R').Nonempty) → R.card ≤ R'.card := by
      intro i
      have hav : ∀ e ∈ Tg i, e ⊆ av sees i := fun e he => hsub P i e (Finset.mem_filter.1 he).1
      obtain ⟨R, hR, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun R => ∀ e ∈ Tg i, (e ∩ R).Nonempty) Finset.card
        ⟨Finset.univ, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.inter_univ]
          intro e he
          have := (Finset.mem_filter.1 he).2.1
          exact Finset.card_pos.1 (by omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR hmin
      refine ⟨R ∩ av sees i, ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨z, hz⟩ := hR e he
        rw [Finset.mem_inter] at hz
        exact ⟨z, by simp [hz.1, hz.2, hav e he hz.1]⟩
      · intro z hz
        exact (mem_av _ _ _).1 (Finset.mem_inter.1 hz).2
      · intro R' hR'
        exact (Finset.card_le_card Finset.inter_subset_left).trans (hmin R' hR')
    choose R hR1 hR2 hR3 using hR
    have hfour : ∀ i, ∀ T ∈ HP Q sees P i, T.card = 4 → 2 ≤ ∑ z ∈ T, (mk i z + cntP R i z) := by
      intro i T hT hTc
      have hT' := hT
      simp only [HP, Finset.mem_filter, mem_HH] at hT'
      obtain ⟨⟨t1, _, t3, t4, t5⟩, t6⟩ := hT'
      have htri : ∀ j, j ≠ i → 2 ≤ (T.filter fun z => ¬ sees j {z} ∨ z ∈ P j ∨ z ∈ R j).card := by
        intro j hj
        by_contra hlt
        have a1 := Finset.card_filter_add_card_filter_not (s := T) (fun z => ¬ sees j {z} ∨ z ∈ P j ∨ z ∈ R j)
        obtain ⟨T', hT's, hT'c⟩ := Finset.exists_subset_card_eq (s := T.filter fun z => ¬ (¬ sees j {z} ∨ z ∈ P j ∨ z ∈ R j)) (n := 3) (by omega)
        have hprop : ∀ z ∈ T', z ∈ T ∧ sees j {z} ∧ z ∉ P j ∧ z ∉ R j := by
          intro z hz
          have := hT's hz
          simp only [Finset.mem_filter] at this
          push Not at this
          exact this
        have hT'T : T' ⊆ T := fun z hz => (hprop z hz).1
        have hT'cl : Q.IsClique (T' : Set Z) := t1.subset (by exact_mod_cast hT'T)
        have hsi : ∀ X ⊆ T', sees i X := by
          intro X hX
          refine t5 X (Finset.ssubset_iff_subset_ne.2 ⟨hX.trans hT'T, ?_⟩)
          rintro rfl
          have := Finset.card_le_card hX
          omega
        have hnsj : ¬ sees j T' := by
          intro hsj
          have b1 := hcl T' hT'cl (Finset.card_pos.1 (by omega))
          have b2 : ({i, j} : Finset (Fin 4)).card ≤ nsee sees T' := by
            rw [nsee_eq]
            refine Finset.card_le_card ?_
            intro k hk
            simp at hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hk with rfl | rfl
            · exact hsi T' subset_rfl
            · exact hsj
          rw [Finset.card_pair (Ne.symm hj)] at b2
          omega
        have hpj : ∀ y ∈ T', ∀ z ∈ T', y ≠ z → sees j {y, z} := by
          intro y hy z hz hyz
          by_contra hns
          have := hlf P h2 j y z hyz (by
            rw [mem_HH]
            refine ⟨hT'cl.subset ?_, by rw [Finset.card_pair hyz]; norm_num, ?_, hns, ?_⟩
            · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
            · intro t ht; simp at ht; rcases ht with rfl | rfl
              · exact (hprop _ hy).2.1
              · exact (hprop _ hz).2.1
            · intro e' he'
              have hcard := Finset.card_lt_card he'
              rw [Finset.card_pair hyz] at hcard
              rcases Finset.eq_empty_or_nonempty e' with rfl | ⟨w, hw⟩
              · exact h0 j
              · have hw' : w ∈ T' := by
                  have := he'.1 hw
                  simp at this; rcases this with rfl | rfl <;> assumption
                refine hmono j {w} e' ?_ (hprop w hw').2.1
                intro t ht
                rw [Finset.mem_singleton]
                exact Finset.card_le_one.1 (by omega) t ht w hw)
          rcases this with h | h
          · exact (hprop y hy).2.2.1 h
          · exact (hprop z hz).2.2.1 h
        have hmem : T' ∈ HP Q sees P j := by
          simp only [HP, Finset.mem_filter, mem_HH]
          refine ⟨⟨hT'cl, by omega, fun z hz => (hprop z hz).2.1, hnsj, ?_⟩, ?_⟩
          · intro e' he'
            have hcard := Finset.card_lt_card he'
            by_cases hle : e'.card ≤ 1
            · rcases Finset.eq_empty_or_nonempty e' with rfl | ⟨w, hw⟩
              · exact h0 j
              · refine hmono j {w} e' ?_ (hprop w (he'.1 hw)).2.1
                intro t ht
                rw [Finset.mem_singleton]
                exact Finset.card_le_one.1 hle t ht w hw
            · obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.1 (by omega : e'.card = 2)
              exact hpj y (he'.1 (by simp)) z (he'.1 (by simp)) hyz
          · rw [Finset.disjoint_left]
            exact fun z hz => (hprop z hz).2.2.1
        have hmark := prim 4 hr Q sees hmono hcl P (hlf P h2) {i, j} j (by simp) T' hT'cl
          (by rw [Finset.card_pair (Ne.symm hj)]; omega) (by
            intro z hz k hk
            simp at hk
            rcases hk with rfl | rfl
            · exact hsi _ (by simpa using hz)
            · exact (hprop z hz).2.1) (by
            intro y hy z hz hyz k hk
            simp at hk
            rcases hk with rfl | rfl
            · exact hsi _ (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption)
            · exact hpj y hy z hz hyz)
        obtain ⟨w, hw⟩ := hR1 j T' (Finset.mem_filter.2 ⟨hmem, hT'c, hmark⟩)
        rw [Finset.mem_inter] at hw
        exact (hprop w hw.1).2.2.2 hw.2
      have hsum6 : 6 ≤ ∑ j ∈ Finset.univ.erase i, (T.filter fun z => ¬ sees j {z} ∨ z ∈ P j ∨ z ∈ R j).card := by
        have := Finset.sum_le_sum (s := Finset.univ.erase i) (f := fun _ => 2) (fun j hj => htri j (Finset.ne_of_mem_erase hj))
        simpa using this
      simp_rw [Finset.card_filter] at hsum6
      rw [Finset.sum_comm] at hsum6
      have hz : ∀ z ∈ T, (∑ j ∈ Finset.univ.erase i, if (¬ sees j {z} ∨ z ∈ P j ∨ z ∈ R j) then 1 else 0) ≤ 1 + (mk i z + cntP R i z) := by
        intro z hz
        have c1 : (∑ j ∈ Finset.univ.erase i, if ¬ sees j {z} then 1 else 0) ≤ 4 - nsee sees {z} := by
          rw [← Finset.card_filter]
          have a3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4))) (fun i => sees i {z})
          rw [← nsee_eq] at a3
          simp only [Finset.card_univ, Fintype.card_fin] at a3
          have := Finset.card_le_card (Finset.filter_subset_filter (fun j => ¬ sees j {z}) (Finset.erase_subset i Finset.univ))
          omega
        have c2 : ∀ P : Fin 4 → Finset Z, (∑ j ∈ Finset.univ.erase i, if z ∈ P j then 1 else 0) = cntP P i z := by
          intro P
          rw [← Finset.card_filter]
          unfold cntP
          congr 1
          ext k; simp
        have c3 : (∑ j ∈ Finset.univ.erase i, if (¬ sees j {z} ∨ z ∈ P j ∨ z ∈ R j) then 1 else 0) ≤
            ∑ j ∈ Finset.univ.erase i, ((if ¬ sees j {z} then 1 else 0) + (if z ∈ P j then 1 else 0) + (if z ∈ R j then 1 else 0)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases a : sees j {z} <;> by_cases b : z ∈ P j <;> by_cases c : z ∈ R j <;> simp [a, b, c]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, c2, c2] at c3
        have := hn z
        simp only [mk]
        omega
      have := hsum6.trans (Finset.sum_le_sum hz)
      rw [Finset.sum_add_distrib] at this
      simp only [Finset.sum_const, hTc, smul_eq_mul, mul_one] at this
      omega
    have hW : ∀ i, WW (1/3) (HP Q sees P i) * (u ^ 2) ^ (R i).card ≤ u ^ (∑ z ∈ av sees i, (2 * mk i z + cntP R i z)) := by
      intro i
      refine W4b u hu1.2 hu4 hu3 (by rw [hu2]; exact ht1) (mk i) (cntP R i) (av sees i) (HP Q sees P i) (Tg i) (R i).card ?_
        (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.1 he).2.1.le) (fun e he _ => (Finset.mem_filter.1 he).2.2) (hR3 i)
      intro e he
      exact ⟨hsub P i e he, hcard P i e he, fun hc => ⟨hpr (by norm_num) P h2 i e he hc, hfour i e he hc⟩⟩
    have hprod := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin 4))) (fun i _ => mul_nonneg (WW_nonneg (1/3) (by norm_num) (HP Q sees P i)) (by positivity : 0 ≤ (u ^ 2) ^ (R i).card)) (fun i _ => hW i)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
    have hexp : ∑ i, ∑ z ∈ av sees i, (2 * mk i z + cntP R i z) ≤ 4 * (B + ∑ i, (P i).card) + 2 * ∑ i, (R i).card := by
      have d1 := hmarks P h1
      have d2 := dcount 4 sees hn R hR2
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at d1 ⊢
      simp only [mk, Finset.sum_add_distrib]
      omega
    have h6 := hprod.trans (pow_le_pow_right₀ hu1.2 hexp)
    rw [pow_add, pow_mul, pow_mul, hu4] at h6
    exact le_of_mul_le_mul_right h6 (by positivity)
  · have hr5 : (5 : ℝ) ≤ r := by exact_mod_cast h5
    have hq : qr r = 1 / ((r : ℝ) - 1) := by simp [qr, show r ≠ 2 by omega, show r ≠ 3 by omega]
    have hq0 : 0 < qr r := by rw [hq]; apply div_pos <;> linarith
    have hnum : 2 * qr r * (1 + qr r) ^ (r - 2) ≤ 1 := by
      rcases (by omega : r = 5 ∨ r = 6 ∨ 7 ≤ r) with rfl | rfl | h7
      · rw [hq]; norm_num
      · rw [hq]; norm_num
      · have h7' : (7 : ℝ) ≤ r := by exact_mod_cast h7
        have e1 : (1 + qr r) ^ (r - 2) ≤ 3 := by
          calc (1 + qr r) ^ (r - 2) ≤ (Real.exp (qr r)) ^ (r - 2) := by
                gcongr; rw [add_comm]; exact Real.add_one_le_exp _
            _ = Real.exp ((r - 2 : ℕ) * qr r) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp 1 := by
                apply Real.exp_le_exp.2
                rw [hq, mul_one_div, div_le_one (by linarith), Nat.cast_sub (by omega)]
                push_cast; linarith
            _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
        have e2 : qr r ≤ 1 / 6 := by rw [hq]; apply one_div_le_one_div_of_le <;> linarith
        have e3 : 0 < (1 + qr r) ^ (r - 2) := by positivity
        nlinarith
    refine cover_core r hr Q sees _ ((1 + qr r) ^ (r - 2)) B hq0 (one_le_pow₀ (by linarith)) hnum (fun P h1 h2 => ?_)
    have hW : ∀ i, WW (qr r) (HP Q sees P i) ≤ (1 + qr r) ^ (∑ z ∈ av sees i, ((r - 1 - nsee sees {z}) + cntP P i z)) := by
      intro i
      refine W_big r (by omega) (qr r) hq0 (le_of_eq ?_) (fun z => (r - 1 - nsee sees {z}) + cntP P i z) (av sees i)
        (HP Q sees P i) (hsub P i) (hcard P i) (hpr (by omega) P h2 i)
      rw [hq, Nat.cast_sub (by omega)]; push_cast
      rw [mul_one_div, div_self (by linarith)]
    refine (Finset.prod_le_prod (fun i _ => WW_nonneg _ hq0.le _) (fun i _ => hW i)).trans ?_
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (hmarks P h1)

theorem qr_pos (r : ℕ) (hr : 2 ≤ r) : 0 < qr r ∧ qr r < 1 := by
  unfold qr
  split_ifs with h1 h2
  · norm_num
  · constructor
    · positivity
    · rw [div_lt_one (by positivity)]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · have : (4 : ℝ) ≤ r := by exact_mod_cast (by omega : 4 ≤ r)
    constructor
    · apply div_pos <;> linarith
    · rw [div_lt_one (by linarith)]; linarith

theorem sat_witness {n : ℕ} (r : ℕ) (hr : 2 ≤ r) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree (r + 1))
    (hmax : ∀ H : SimpleGraph (Fin n), G < H → ¬ H.CliqueFree (r + 1)) (x y : Fin n) (hxy : x ≠ y)
    (hna : ¬ G.Adj x y) : ∃ K : Finset (Fin n), G.IsNClique (r - 1) K ∧ ∀ k ∈ K, G.Adj x k ∧ G.Adj y k := by
  classical
  have h1 := hmax (G ⊔ SimpleGraph.edge x y) (SimpleGraph.lt_sup_edge G x y hxy hna)
  unfold SimpleGraph.CliqueFree at h1
  push Not at h1
  obtain ⟨t, ht⟩ := h1
  have hadj : ∀ a b, (G ⊔ SimpleGraph.edge x y).Adj a b → G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    intro a b h
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h
    tauto
  have hx : x ∈ t := by
    by_contra hx
    refine hG t ⟨fun a ha b hb hab => ?_, ht.card_eq⟩
    rcases hadj a b (ht.isClique ha hb hab) with h | h | h
    · exact h
    · exact absurd (h.1 ▸ ha) hx
    · exact absurd (h.2 ▸ hb) hx
  have hy : y ∈ t := by
    by_contra hy
    refine hG t ⟨fun a ha b hb hab => ?_, ht.card_eq⟩
    rcases hadj a b (ht.isClique ha hb hab) with h | h | h
    · exact h
    · exact absurd (h.2 ▸ hb) hy
    · exact absurd (h.1 ▸ ha) hy
  refine ⟨(t.erase x).erase y, ⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    simp at ha hb
    rcases hadj a b (ht.isClique ha.1.1 hb.1.1 hab) with h | h | h
    · exact h
    · exact absurd h.1 ha.1.2
    · exact absurd h.1 ha.2
  · rw [Finset.card_erase_of_mem (by simp [hy, Ne.symm hxy]), Finset.card_erase_of_mem hx, ht.card_eq]
    omega
  · intro k hk
    simp at hk
    constructor
    · rcases hadj x k (ht.isClique hx hk.2.2 (Ne.symm hk.2.1)) with h | h | h
      · exact h
      · exact absurd h.2 hk.1
      · exact absurd h.1 hxy
    · rcases hadj y k (ht.isClique hy hk.2.2 (Ne.symm hk.1)) with h | h | h
      · exact h
      · exact absurd h.1.symm hxy
      · exact absurd h.2 hk.2.1

theorem jensen_part {α : Type} (s : Finset α) (hs : s.Nonempty) (c : α → ℕ) (q W : ℝ) (hq : 0 < q)
    (hW : ∑ v ∈ s, q ^ c v ≤ W) :
    Real.log s.card ≤ Real.log (1 / q) * ((∑ v ∈ s, (c v : ℝ)) / s.card) + Real.log W := by
  have hu : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  set W' := ∑ v ∈ s, q ^ c v with hW'
  have hWp : 0 < W' := Finset.sum_pos (fun v _ => by positivity) hs
  have h1 : ∑ v ∈ s, Real.log (q ^ c v * s.card / W') ≤ ∑ v ∈ s, (q ^ c v * s.card / W' - 1) :=
    Finset.sum_le_sum fun v _ => Real.log_le_sub_one_of_pos (by positivity)
  have h2 : ∑ v ∈ s, (q ^ c v * s.card / W' - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← hW']
    field_simp
    simp
  have h3 : ∑ v ∈ s, Real.log (q ^ c v * s.card / W') =
      Real.log q * (∑ v ∈ s, (c v : ℝ)) + s.card * (Real.log s.card - Real.log W') := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  have h4 : Real.log W' ≤ Real.log W := Real.log_le_log hWp hW
  rw [h2, h3] at h1
  rw [one_div, Real.log_inv]
  have h5 : Real.log s.card - Real.log W' ≤ - Real.log q * ((∑ v ∈ s, (c v : ℝ)) / s.card) := by
    rw [mul_div_assoc', le_div_iff₀ hu]
    linarith
  linarith

set_option maxHeartbeats 4000000 in
theorem core_ineq (r n : ℕ) (hr : 2 ≤ r) (G : SimpleGraph (Fin n)) (hG : eligible r G)
    (U : Fin r → Finset (Fin n)) (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hadj : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v)
    (hnon : ∀ i, ∀ u ∈ U i, ∀ v ∈ U i, ¬ G.Adj u v)
    (u : ℝ) (hu0 : 1 ≤ u) (hu : ∀ i, u ≤ (U i).card) (I : ℝ)
    (hI : ∀ a : Fin n → Fin r, (∀ i, ∀ v ∈ U i, a v = i) →
      (∀ z, (∀ i, z ∉ U i) → ∀ v ∈ U (a z), ¬ G.Adj z v) →
      ((@Finset.filter _ (fun p : Fin n × Fin n => a p.1 = a p.2 ∧ G.Adj p.1 p.2) (Classical.decPred _) Finset.univ).card : ℝ) ≤ I) :
    u * (r * Real.log u) / Real.log (1 / qr r) - I ≤ (1 - 1 / (r : ℝ)) * n ^ 2 / 2 - edges G := by
  classical
  obtain ⟨hfree, hmax, htw⟩ := hG
  have hune : ∀ i, (U i).Nonempty := fun i => by
    rw [← Finset.card_pos]
    have : (0:ℝ) < (U i).card := lt_of_lt_of_le (by linarith) (hu i)
    exact_mod_cast this
  let Zs : Finset (Fin n) := Finset.univ.filter fun z => ∀ i, z ∉ U i
  have hZs : ∀ z, z ∈ Zs ↔ ∀ i, z ∉ U i := by intro z; simp [Zs]
  let s : Fin r → Finset (Fin n) → Prop := fun i T => T ⊆ Zs ∧ ∃ v ∈ U i, ∀ t ∈ T, G.Adj v t
  have hs0 : ∀ i, s i ∅ := fun i => by
    obtain ⟨v, hv⟩ := hune i
    exact ⟨by simp, v, hv, by simp⟩
  have hsmono : ∀ i T T', T' ⊆ T → s i T → s i T' := by
    rintro i T T' h ⟨h1, v, hv, h2⟩
    exact ⟨h.trans h1, v, hv, fun t ht => h2 t (h ht)⟩
  have hcl : ∀ T : Finset (Fin n), G.IsClique (T : Set (Fin n)) → T.Nonempty → nsee s T + T.card ≤ r := by
    intro T hT hne
    by_contra hlt
    have hex : ∀ i, ∃ v ∈ U i, s i T → ∀ t ∈ T, G.Adj v t := by
      intro i
      by_cases h : s i T
      · obtain ⟨_, v, hv, h2⟩ := h
        exact ⟨v, hv, fun _ => h2⟩
      · obtain ⟨v, hv⟩ := hune i
        exact ⟨v, hv, fun h' => absurd h' h⟩
    choose g hg1 hg2 using hex
    have hginj : Function.Injective g := by
      intro i j hij
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj i j hne) (hg1 i) (hij ▸ hg1 j)
    let J : Finset (Fin r) := Finset.univ.filter fun i => s i T
    have hJ : J.card = nsee s T := (nsee_eq s T).symm
    have hclq : G.IsNClique (J.card + T.card) (J.image g ∪ T) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp [J] at hx hy
        rcases hx with ⟨i, hi, rfl⟩ | hx <;> rcases hy with ⟨j, hj, rfl⟩ | hy
        · exact hadj i j (fun h => hxy (by rw [h])) _ (hg1 i) _ (hg1 j)
        · exact hg2 i hi y hy
        · exact (hg2 j hj x hx).symm
        · exact hT hx hy hxy
      · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hginj]
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp [J] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact G.loopless.irrefl _ (hg2 i hi _ hx')
    exact (hfree.mono (by omega)) _ hclq
  let C : Fin r → Fin n → Finset (Fin n) := fun i v => Zs.filter fun z => s i {z} ∧ ¬ G.Adj v z
  have hsz : ∀ i z v, z ∈ Zs → v ∈ U i → G.Adj v z → s i {z} := by
    intro i z v hz hv h
    exact ⟨by simpa using hz, v, hv, by simpa using h⟩
  have hMC : ∀ i, ∀ v ∈ U i, IsMC (HH r G (s i)) (C i v) := by
    intro i v hv
    constructor
    · intro e he
      rw [mem_HH] at he
      obtain ⟨h1, h2, h3, h4, h5⟩ := he
      have heZ : e ⊆ Zs := fun z hz => by simpa using (h3 z hz).1
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      refine h4 ⟨heZ, v, hv, fun t ht => ?_⟩
      by_contra hna
      have : t ∈ e ∩ C i v := by simp [C, ht, heZ ht, hna, h3 t ht]
      rw [hem] at this
      simp at this
    · intro z hz
      simp only [C, Finset.mem_filter] at hz
      obtain ⟨hzZ, hzs, hzv⟩ := hz
      have hvz : v ≠ z := by
        rintro rfl
        exact (hZs v).1 hzZ i hv
      obtain ⟨K, hK, hK'⟩ := sat_witness r hr G hfree hmax v z hvz hzv
      let T0 := insert z (K.filter fun k => k ∈ Zs)
      have hT0 : ¬ s i T0 := by
        rintro ⟨_, w, hw, hw2⟩
        have h1 := hK.insert (a := z) (fun b hb => (hK' b hb).2)
        have h2 := h1.insert (a := w) (fun b hb => by
          rcases Finset.mem_insert.1 hb with rfl | hb
          · exact hw2 _ (by simp [T0])
          · by_cases hbZ : b ∈ Zs
            · exact hw2 _ (by simp [T0, hb, hbZ])
            · rw [hZs] at hbZ
              push Not at hbZ
              obtain ⟨j, hj⟩ := hbZ
              refine hadj i j ?_ _ hw _ hj
              rintro rfl
              exact hnon _ _ hv _ hj (hK' b hb).1)
        rw [show r - 1 + 1 + 1 = r + 1 by omega] at h2
        exact hfree _ h2
      obtain ⟨e, he, hemin⟩ := Finset.exists_min_image (T0.powerset.filter fun e => ¬ s i e) Finset.card
        ⟨T0, by simp [hT0]⟩
      simp only [Finset.mem_filter, Finset.mem_powerset] at he hemin
      have hT0s : ∀ t ∈ T0, s i {t} := by
        intro t ht
        simp [T0] at ht
        rcases ht with rfl | ⟨h1, h2⟩
        · exact hzs
        · exact hsz i t v h2 hv (hK' t h1).1
      have hT0c : G.IsClique (T0 : Set (Fin n)) := by
        intro x hx y hy hxy
        simp [T0] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact (hK' y hy.1).2
        · exact (hK' x hx.1).2.symm
        · exact hK.isClique hx.1 hy.1 hxy
      have hT0card : T0.card ≤ r := by
        have h1 := Finset.card_insert_le z (K.filter fun k => k ∈ Zs)
        have h2 := Finset.card_filter_le K (fun k => k ∈ Zs)
        rw [hK.card_eq] at h2
        simp only [T0]; omega
      have hvK : ∀ t ∈ e, t ≠ z → G.Adj v t := by
        intro t ht htz
        have := he.1 ht
        simp [T0, htz] at this
        exact (hK' t this.1).1
      have heZ : e ⊆ Zs := fun t ht => by simpa using (hT0s t (he.1 ht)).1
      have hze : z ∈ e := by
        by_contra hze
        exact he.2 ⟨heZ, v, hv, fun t ht => hvK t ht (by rintro rfl; exact hze ht)⟩
      refine ⟨e, ?_, ?_⟩
      · rw [mem_HH]
        refine ⟨hT0c.subset (by exact_mod_cast he.1), (Finset.card_le_card he.1).trans hT0card,
          fun t ht => hT0s t (he.1 ht), he.2, ?_⟩
        intro e' he'
        by_contra hns
        have := hemin e' ⟨he'.1.trans he.1, hns⟩
        exact absurd (Finset.card_lt_card he') (by omega)
      · ext t
        simp only [C, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, _, _, h2⟩
          by_contra hne
          exact h2 (hvK t h1 hne)
        · rintro rfl
          exact ⟨hze, hzZ, hzs, hzv⟩
  have hCinj : ∀ i, ∀ v ∈ U i, ∀ w ∈ U i, C i v = C i w → v = w := by
    intro i v hv w hw h
    refine htw v w fun x => ?_
    by_cases hx : x ∈ Zs
    · have key : ∀ v ∈ U i, (G.Adj v x ↔ s i {x} ∧ x ∉ C i v) := by
        intro v hv
        constructor
        · intro h; exact ⟨hsz i x v hx hv h, by simp [C, h]⟩
        · rintro ⟨h1, h2⟩
          by_contra hna
          exact h2 (by simp only [C, Finset.mem_filter]; exact ⟨hx, h1, hna⟩)
      rw [key v hv, key w hw, h]
    · rw [hZs] at hx
      push Not at hx
      obtain ⟨j, hj⟩ := hx
      by_cases hij : i = j
      · subst hij
        exact ⟨fun h => absurd h (hnon i v hv x hj), fun h => absurd h (hnon i w hw x hj)⟩
      · exact ⟨fun _ => hadj i j hij w hw x hj, fun _ => hadj i j hij v hv x hj⟩
  obtain ⟨hq0, hq1⟩ := qr_pos r hr
  set q := qr r with hq
  have hWi : ∀ i, ∑ v ∈ U i, q ^ (C i v).card ≤ WW q (HH r G (s i)) := by
    intro i
    unfold WW
    rw [← Finset.sum_image (f := fun c : Finset (Fin n) => q ^ c.card) (g := C i) (fun v hv w hw h => hCinj i v hv w hw h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
    simpa using hMC i v hv
  have hWpos : ∀ i, 0 < WW q (HH r G (s i)) := fun i =>
    lt_of_lt_of_le (Finset.sum_pos (fun v _ => by positivity) (hune i)) (hWi i)
  have hcov := cover_lemma r hr G Zs s hs0 hsmono (fun i z h => by simpa using h.1) hcl
  rw [← hq] at hcov
  set B := ∑ z ∈ Zs, (r - 1 - nsee s {z}) with hB
  have hlam : 0 < Real.log (1 / q) := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  have hsum1 : ∑ i : Fin r, Real.log (U i).card ≤ Real.log (1 / q) * (∑ i, (∑ v ∈ U i, ((C i v).card : ℝ)) / (U i).card) + Real.log (1 / q) * B := by
    have h1 : ∑ i, Real.log (WW q (HH r G (s i))) ≤ Real.log (1 / q) * B := by
      rw [← Real.log_prod (fun i _ => (hWpos i).ne')]
      refine (Real.log_le_log (Finset.prod_pos fun i _ => hWpos i) hcov).trans (le_of_eq ?_)
      rw [Real.log_pow]; ring
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) =>
      jensen_part (U i) (hune i) (fun v => (C i v).card) q _ hq0 (hWi i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    linarith
  have hsum2 : (r : ℝ) * Real.log u ≤ ∑ i : Fin r, Real.log (U i).card := by
    calc (r : ℝ) * Real.log u = ∑ i : Fin r, Real.log u := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => Real.log_le_log (by linarith) (hu i)
  have hmain1 : u * (r * Real.log u) / Real.log (1 / q) ≤ u * B + ∑ i, ∑ v ∈ U i, ((C i v).card : ℝ) := by
    rw [div_le_iff₀ hlam]
    have h1 : u * (∑ i, (∑ v ∈ U i, ((C i v).card : ℝ)) / (U i).card) ≤ ∑ i, ∑ v ∈ U i, ((C i v).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 : (0:ℝ) < (U i).card := by exact_mod_cast (hune i).card_pos
      rw [mul_div_assoc', div_le_iff₀ h2, mul_comm]
      exact mul_le_mul_of_nonneg_left (hu i) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left (hsum2.trans hsum1) (by linarith : 0 ≤ u)
    have h4 := mul_le_mul_of_nonneg_left h1 hlam.le
    nlinarith
  -- the assignment
  have hns : ∀ z ∈ Zs, ∃ i, ¬ s i {z} := by
    intro z _
    by_contra hall
    push Not at hall
    have h1 := hcl {z} (by simp) (by simp)
    have : nsee s {z} = r := by rw [nsee_eq, Finset.filter_true_of_mem (fun i _ => hall i)]; simp
    simp [this] at h1
  have hassign : ∀ z, ∃ i, (z ∈ Zs → ¬ s i {z}) ∧ (∀ j, z ∈ U j → i = j) := by
    intro z
    by_cases hz : z ∈ Zs
    · obtain ⟨i, hi⟩ := hns z hz
      exact ⟨i, fun _ => hi, fun j hj => absurd hj ((hZs z).1 hz j)⟩
    · have hz' := hz
      rw [hZs] at hz'
      push Not at hz'
      obtain ⟨j, hj⟩ := hz'
      refine ⟨j, fun h => absurd h hz, fun k hk => ?_⟩
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj j k hne) hj hk
  choose a ha1 ha2 using hassign
  have hII := hI a (fun i v hv => ha2 v i hv) (by
    intro z hz v hv h
    exact ha1 z ((hZs z).2 hz) (hsz _ z v ((hZs z).2 hz) hv h.symm))
  let F : Fin n → Fin n → ℕ := fun x y => if x ∉ Zs ∧ y ∈ Zs ∧ a x ≠ a y ∧ ¬ G.Adj x y then 1 else 0
  have hF1 : (B : ℝ) * u + ∑ i, ∑ v ∈ U i, ((C i v).card : ℝ) ≤ ((∑ x, ∑ y, F x y : ℕ) : ℝ) := by
    have h1 : ∑ i, ∑ v ∈ U i, ∑ y, F v y ≤ ∑ x, ∑ y, F x y := by
      rw [← Finset.sum_biUnion (fun i _ j _ hij => hdisj i j hij)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    let β : Fin r → ℕ := fun i => (Zs.filter fun z => a z ≠ i ∧ ¬ s i {z}).card
    have h2 : ∀ i, ∀ v ∈ U i, β i + (C i v).card ≤ ∑ y, F v y := by
      intro i v hv
      have hav : a v = i := ha2 v i hv
      have hvZ : v ∉ Zs := fun h => (hZs v).1 h i hv
      simp only [F, ← Finset.card_filter]
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card ?_
        intro z hz
        simp only [C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rcases hz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact ⟨hvZ, h1, by rw [hav]; exact Ne.symm h2, fun h => h3 (hsz i z v h1 hv h)⟩
        · refine ⟨hvZ, h1, ?_, h3⟩
          rw [hav]; rintro rfl
          exact ha1 z h1 h2
      · rw [Finset.disjoint_left]
        intro z hz hz'
        simp only [C, Finset.mem_filter] at hz hz'
        exact hz.2.2 hz'.2.1
    have h3 : ∑ i, β i = B := by
      simp only [β, Finset.card_filter]
      rw [Finset.sum_comm, hB]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [← Finset.card_filter]
      have h4 : (Finset.univ.filter fun i => a z ≠ i ∧ ¬ s i {z}) = (Finset.univ.filter fun i => ¬ s i {z}).erase (a z) := by
        ext i; simp [eq_comm]
      rw [h4, Finset.card_erase_of_mem (by simpa using ha1 z hz)]
      have h5 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r))) (fun i => s i {z})
      have h6 : (Finset.univ.filter fun i => s i {z}).card = nsee s {z} := (nsee_eq s {z}).symm
      rw [h6] at h5
      simp only [Finset.card_univ, Fintype.card_fin] at h5
      omega
    have h4 : (B : ℝ) * u ≤ ∑ i, ((U i).card : ℝ) * β i := by
      rw [← h3]; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hu i) (Nat.cast_nonneg _)
    have h5 : ∑ i, ((U i).card * β i + ∑ v ∈ U i, (C i v).card) ≤ ∑ x, ∑ y, F x y := by
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) h1
      rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v hv => h2 i v hv
    have h6 : ((∑ i, ((U i).card * β i + ∑ v ∈ U i, (C i v).card) : ℕ) : ℝ) ≤ ((∑ x, ∑ y, F x y : ℕ) : ℝ) := by exact_mod_cast h5
    push_cast [Finset.sum_add_distrib] at h6 ⊢
    linarith
  have hpt : ∀ x y, (if G.Adj x y then 1 else 0) + F x y + F y x ≤ (if a x ≠ a y then 1 else 0) + (if a x = a y ∧ G.Adj x y then 1 else 0) := by
    intro x y
    simp only [F, G.adj_comm y x, ne_eq, eq_comm (a := a y) (b := a x)]
    by_cases h1 : G.Adj x y <;> by_cases h2 : a x = a y <;> by_cases h3 : x ∈ Zs <;> by_cases h4 : y ∈ Zs <;>
      simp [h1, h2, h3, h4]
  have hpt2 : 2 * edges G + 2 * ∑ x, ∑ y, F x y ≤ (∑ x, ∑ y, if a x ≠ a y then 1 else 0) + ∑ x, ∑ y, if a x = a y ∧ G.Adj x y then 1 else 0 := by
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin n))) =>
      Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (Fin n))) => hpt x y
    simp only [Finset.sum_add_distrib] at h1
    rw [Finset.sum_comm (f := fun x y => F y x)] at h1
    have h2 := two_edges G
    have h3 : 2 * edges G = ∑ x, ∑ y, if G.Adj x y then 1 else 0 := by convert h2
    omega
  have hint : ((∑ x, ∑ y, if a x = a y ∧ G.Adj x y then 1 else 0 : ℕ) : ℝ) ≤ I := by
    refine le_trans (le_of_eq ?_) hII
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
    by_cases h : a x = a y ∧ G.Adj x y <;> simp [h]
  have hcross : ((∑ x, ∑ y, if a x ≠ a y then 1 else 0 : ℕ) : ℝ) ≤ (1 - 1 / (r : ℝ)) * n ^ 2 := by
    have h1 : (∑ x, ∑ y, if a x ≠ a y then 1 else 0) + (∑ x, ∑ y, if a x = a y then 1 else 0) = n * n := by
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib]
      have : ∀ x y, ((if a x ≠ a y then 1 else 0) + (if a x = a y then 1 else 0)) = 1 := by
        intro x y; by_cases h : a x = a y <;> simp [h]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => this x y]
      simp
    let c : Fin r → ℕ := fun i => (Finset.univ.filter fun x => a x = i).card
    have h2 : (∑ x, ∑ y, if a x = a y then 1 else 0) = ∑ i, c i * c i := by
      have : ∀ x, (∑ y, if a x = a y then 1 else 0) = c (a x) := by
        intro x; rw [← Finset.card_filter]; simp only [c]; congr 1; ext; simp [eq_comm]
      simp_rw [this]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := a) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => c i) (fun x hx => by rw [(Finset.mem_filter.1 hx).2])]
      simp [c]
    have h3 : ∑ i, c i = n := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ) (f := a) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      simpa using this.symm
    have h4 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := fun i => (c i : ℝ))
    have h5 : (∑ i, (c i : ℝ)) = n := by exact_mod_cast h3
    rw [h5] at h4
    simp only [Finset.card_univ, Fintype.card_fin] at h4
    have h6 : ((∑ x, ∑ y, if a x ≠ a y then 1 else 0 : ℕ) : ℝ) + ((∑ x, ∑ y, if a x = a y then 1 else 0 : ℕ) : ℝ) = n * n := by exact_mod_cast h1
    have h7 : ((∑ x, ∑ y, if a x = a y then 1 else 0 : ℕ) : ℝ) = ∑ i, (c i : ℝ) ^ 2 := by
      rw [h2]; push_cast; simp [sq]
    have hr0 : (0:ℝ) < r := by positivity
    have h8 : (n:ℝ) ^ 2 / r ≤ ∑ i, (c i : ℝ) ^ 2 := by
      rw [div_le_iff₀ hr0]; linarith
    have h9 : (1 - 1 / (r : ℝ)) * n ^ 2 = n * n - n ^ 2 / r := by ring
    rw [h9]
    linarith
  have hfin : (2 * (edges G : ℝ) + 2 * ((∑ x, ∑ y, F x y : ℕ) : ℝ)) ≤ ((∑ x, ∑ y, if a x ≠ a y then 1 else 0 : ℕ) : ℝ) + ((∑ x, ∑ y, if a x = a y ∧ G.Adj x y then 1 else 0 : ℕ) : ℝ) := by exact_mod_cast hpt2
  have hI0 : 0 ≤ I := le_trans (by positivity) hII
  linarith

noncomputable def missc {n r : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (col : Fin n → Fin r) (v : Fin n) : ℕ :=
  (@Finset.filter _ (fun w => w ∈ W ∧ col w ≠ col v ∧ ¬ G.Adj v w) (Classical.decPred _) Finset.univ).card

noncomputable def Hv {n r : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (col : Fin n → Fin r) (M : ℝ) : Finset (Fin n) :=
  @Finset.filter _ (fun v => v ∉ W ∨ M ≤ missc G W col v) (Classical.decPred _) Finset.univ

theorem struct_comb (r n : ℕ) (hr : 2 ≤ r) (G : SimpleGraph (Fin n)) (hfree : G.CliqueFree (r + 1))
    (hmax : ∀ H : SimpleGraph (Fin n), G < H → ¬ H.CliqueFree (r + 1))
    (W : Finset (Fin n)) (col : Fin n → Fin r) (hcol : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → col x ≠ col y)
    (M : ℕ → ℝ) (hM0 : ∀ s, 0 ≤ M s) (hM : Antitone M) :
    ∃ U : Fin r → Finset (Fin n), (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (∀ i j, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v) ∧
      (∀ i, ∀ u ∈ U i, ∀ v ∈ U i, ¬ G.Adj u v) ∧ (∀ i, U i ⊆ W) ∧
      (((Finset.univ.filter fun z => ∀ i, z ∉ U i).card : ℕ) : ℝ) ≤ (Hv G W col (M r)).card +
        ∑ s ∈ Finset.range r, ((Hv G W col (M s)).card + 1 : ℝ) ^ (r - 1) * r * (r * M (s + 1)) := by
  classical
  have hHv : ∀ m v, v ∈ Hv G W col m ↔ (v ∉ W ∨ m ≤ missc G W col v) := by intro m v; simp [Hv]
  let X : (Fin (r - 1) → Option (Fin n)) × Fin r → Finset (Fin n) := fun p =>
    Finset.univ.filter fun b => b ∈ W ∧ col b = p.2 ∧ ∀ i, ∀ t, p.1 i = some t → G.Adj b t
  let Idx : ℕ → Finset ((Fin (r - 1) → Option (Fin n)) × Fin r) := fun s =>
    (((Fintype.piFinset fun _ : Fin (r - 1) => Finset.insertNone (Hv G W col (M s))) ×ˢ Finset.univ)).filter
      fun p => ((X p).card : ℝ) ≤ r * M (s + 1)
  let Bad : ℕ → Finset (Fin n) := fun s => (Idx s).biUnion X
  have hBad : ∀ s, ((Bad s).card : ℝ) ≤ ((Hv G W col (M s)).card + 1 : ℝ) ^ (r - 1) * r * (r * M (s + 1)) := by
    intro s
    have h1 : ((Bad s).card : ℝ) ≤ ∑ p ∈ Idx s, ((X p).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ p ∈ Idx s, ((X p).card : ℝ) ≤ (Idx s).card * (r * M (s + 1)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun p hp => (Finset.mem_filter.1 hp).2
    have h3 : (Idx s).card ≤ ((Hv G W col (M s)).card + 1) ^ (r - 1) * r := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Fintype.card_piFinset]
      simp
    have h4 : ((Idx s).card : ℝ) ≤ ((Hv G W col (M s)).card + 1 : ℝ) ^ (r - 1) * r := by exact_mod_cast h3
    have := hM0 (s + 1)
    calc _ ≤ _ := h1.trans h2
      _ ≤ _ := by gcongr
  let Zz : Finset (Fin n) := Hv G W col (M r) ∪ (Finset.range r).biUnion Bad
  have key : ∀ a b, a ∉ Zz → b ∉ Zz → col a ≠ col b → G.Adj a b := by
    intro a b ha hb hab
    by_contra hna
    have hane : a ≠ b := by rintro rfl; exact hab rfl
    simp only [Zz, Finset.mem_union, not_or, hHv, not_not, not_le] at ha hb
    obtain ⟨K, hK, hK'⟩ := sat_witness r hr G hfree hmax a b hane hna
    have hanti : ∀ s t, s ≤ t → Hv G W col (M s) ⊆ Hv G W col (M t) := by
      intro s t hst v hv
      rw [hHv] at hv ⊢
      exact hv.imp id fun h => (hM hst).trans h
    -- pigeonhole
    have hpig : ∃ s ∈ Finset.range r, ∀ k ∈ K, k ∈ Hv G W col (M (s + 1)) → k ∈ Hv G W col (M s) := by
      by_contra hno
      push Not at hno
      haveI : Nonempty (Fin n) := ⟨a⟩
      choose! g hg1 hg2 hg3 using hno
      have hinj : Set.InjOn g (Finset.range r : Set ℕ) := by
        intro s hs t ht hst
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hg3 t ht (hanti (s + 1) t h (hst ▸ hg2 s hs))
        · exact hg3 s hs (hanti (t + 1) s h (hst ▸ hg2 t ht))
      have := Finset.card_le_card_of_injOn g hg1 hinj
      rw [Finset.card_range, hK.card_eq] at this
      omega
    obtain ⟨s, hs, hsK⟩ := hpig
    have hs' := Finset.mem_range.1 hs
    apply hb.2
    rw [Finset.mem_biUnion]
    refine ⟨s, hs, ?_⟩
    let κ : Fin (r - 1) ≃ {x // x ∈ K} := (Finset.equivFinOfCardEq hK.card_eq).symm
    let g : Fin (r - 1) → Option (Fin n) := fun i => if (κ i).1 ∈ Hv G W col (M s) then some (κ i).1 else none
    have hgs : ∀ i t, g i = some t → t ∈ K ∧ t ∈ Hv G W col (M s) := by
      intro i t h
      simp only [g] at h
      split_ifs at h with hh
      cases h
      exact ⟨(κ i).2, hh⟩
    have hgs' : ∀ t ∈ K, t ∈ Hv G W col (M s) → ∃ i, g i = some t := by
      intro t ht hts
      refine ⟨κ.symm ⟨t, ht⟩, ?_⟩
      simp [g, hts]
    have hbX : b ∈ X (g, col b) := by
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hb.1.1, fun i t h => (hK' t (hgs i t h).1).2⟩
    refine Finset.mem_biUnion.2 ⟨(g, col b), ?_, hbX⟩
    simp only [Idx, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, and_true]
    refine ⟨fun i => ?_, ?_⟩
    · rw [Finset.mem_insertNone]
      intro t ht
      exact (hgs i t ht).2
    · let K2 := insert a (K.filter fun k => k ∉ Hv G W col (M (s + 1)))
      have hK2 : ∀ k ∈ K2, k ∈ W ∧ (missc G W col k : ℝ) ≤ M (s + 1) ∧ col k ≠ col b := by
        intro k hk
        simp only [K2, Finset.mem_insert, Finset.mem_filter] at hk
        rcases hk with rfl | ⟨h1, h2⟩
        · exact ⟨ha.1.1, (ha.1.2.le).trans (hM (by omega)), hab⟩
        · rw [hHv, not_or, not_not, not_le] at h2
          exact ⟨h2.1, h2.2.le, (hcol b hb.1.1 k h2.1 (hK' k h1).2).symm⟩
      have hcov : X (g, col b) ⊆ K2.biUnion fun k => Finset.univ.filter fun w => w ∈ W ∧ col w ≠ col k ∧ ¬ G.Adj k w := by
        intro b' hb'
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
        rw [Finset.mem_biUnion]
        by_contra hno
        push Not at hno
        have hadj : ∀ k ∈ K2, G.Adj k b' := by
          intro k hk
          have := hno k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          by_contra hna
          exact this ⟨hb'.1, by rw [hb'.2.1]; exact (hK2 k hk).2.2.symm, hna⟩
        have h1 := hK.insert (a := a) (fun k hk => (hK' k hk).1)
        have h2 := h1.insert (a := b') (fun k hk => by
          rcases Finset.mem_insert.1 hk with rfl | hk
          · exact (hadj _ (by simp [K2])).symm
          · by_cases hh : k ∈ Hv G W col (M (s + 1))
            · obtain ⟨i, hi⟩ := hgs' k hk (hsK k hk hh)
              exact hb'.2.2 i k hi
            · exact (hadj k (by simp [K2, hk, hh])).symm)
        rw [show r - 1 + 1 + 1 = r + 1 by omega] at h2
        exact hfree _ h2
      have c1 : ((X (g, col b)).card : ℝ) ≤ ∑ k ∈ K2, (missc G W col k : ℝ) := by
        have := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        have h2 : ∀ k, (Finset.univ.filter fun w => w ∈ W ∧ col w ≠ col k ∧ ¬ G.Adj k w).card = missc G W col k := by
          intro k; unfold missc; congr 1; ext; simp
        simp_rw [h2] at this
        exact_mod_cast this
      have c2 : ∑ k ∈ K2, (missc G W col k : ℝ) ≤ K2.card * M (s + 1) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun k hk => (hK2 k hk).2.1
      have c3 : K2.card ≤ r := by
        have h1 := Finset.card_insert_le a (K.filter fun k => k ∉ Hv G W col (M (s + 1)))
        have h2 := Finset.card_filter_le K (fun k => k ∉ Hv G W col (M (s + 1)))
        rw [hK.card_eq] at h2
        simp only [K2]; omega
      have c4 : (K2.card : ℝ) ≤ r := by exact_mod_cast c3
      exact c1.trans (c2.trans (mul_le_mul_of_nonneg_right c4 (hM0 _)))
  have hZW : ∀ v, v ∉ Zz → v ∈ W := by
    intro v hv
    simp only [Zz, Finset.mem_union, not_or, hHv, not_not] at hv
    exact hv.1.1
  refine ⟨fun i => Finset.univ.filter fun v => v ∉ Zz ∧ col v = i, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hij (h1.2.symm.trans h2.2)
  · intro i j hij u hu v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact key u v hu.1 hv.1 (by rw [hu.2, hv.2]; exact hij)
  · intro i u hu v hv h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hcol u (hZW u hu.1) v (hZW v hv.1) h (hu.2.trans hv.2.symm)
  · intro i v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hZW v hv.1
  · have h1 : (Finset.univ.filter fun z => ∀ i, z ∉ (Finset.univ.filter fun v => v ∉ Zz ∧ col v = i)) ⊆ Zz := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      by_contra h
      exact hz (col z) ⟨h, rfl⟩
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : (((Finset.range r).biUnion Bad).card : ℝ) ≤ ∑ s ∈ Finset.range r, ((Bad s).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h4 := Finset.sum_le_sum fun s (_ : s ∈ Finset.range r) => hBad s
    have h5 : ((Finset.univ.filter fun z => ∀ i, z ∉ (Finset.univ.filter fun v => v ∉ Zz ∧ col v = i)).card : ℝ) ≤ (Hv G W col (M r)).card + ((Finset.range r).biUnion Bad).card := by exact_mod_cast h2
    linarith

theorem turan_on (r n : ℕ) (hr : 2 ≤ r) (G : SimpleGraph (Fin n)) (hfree : G.CliqueFree (r + 1)) (W : Finset (Fin n)) : by
    classical exact ((∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then 1 else 0 : ℕ) : ℝ) ≤ (1 - 1 / (r : ℝ)) * (W.card : ℝ) ^ 2 := by
  classical
  let G' : SimpleGraph {x // x ∈ W} := G.comap Subtype.val
  have h1 : G'.CliqueFree (r + 1) := hfree.comap ⟨(SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G).toCopy⟩
  have h2 := h1.card_edgeFinset_le
  have h3 := G'.sum_degrees_eq_twice_card_edges
  have h4 : (∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then 1 else 0) = ∑ v, G'.degree v := by
    rw [← Finset.sum_coe_sort W]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_coe_sort W, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
    rfl
  rw [h4, h3]
  simp only [Fintype.card_coe] at h2
  set m := W.card
  have h5 : (G'.edgeFinset.card : ℝ) ≤ ((m ^ 2 - (m % r) ^ 2) * (r - 1) / (2 * r) + (m % r).choose 2 : ℕ) := by exact_mod_cast h2
  have hsm : m % r ≤ m := Nat.mod_le _ _
  have hsr : m % r < r := Nat.mod_lt _ (by omega)
  have h6 : (((m ^ 2 - (m % r) ^ 2) * (r - 1) / (2 * r) : ℕ) : ℝ) ≤ ((m:ℝ) ^ 2 - (m % r : ℕ) ^ 2) * (r - 1) / (2 * r) := by
    refine Nat.cast_div_le.trans (le_of_eq ?_)
    rw [Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_left hsm 2), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [Nat.cast_add, Nat.cast_choose_two] at h5
  set s : ℝ := ((m % r : ℕ) : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hsr' : s ≤ r := by rw [hs]; exact_mod_cast hsr.le
  have hr0 : (0:ℝ) < r := by positivity
  have h7 : ((m:ℝ) ^ 2 - s ^ 2) * (r - 1) / (2 * r) + s * (s - 1) / 2 = ((1 - 1 / (r : ℝ)) * m ^ 2 - s * (r - s) / r) / 2 := by
    field_simp; ring
  have h8 : 0 ≤ s * (r - s) / r := by have := sub_nonneg.2 hsr'; positivity
  push_cast
  linarith

theorem e3aux (x : ℝ) (h1 : x ≠ 0) (h2 : 3 * x - 1 ≠ 0) :
    1 - 1 / x - 1 / (4 * x ^ 2) = (3 * x - 4) / (3 * x - 1) + (x + 1) / (4 * x ^ 2 * (3 * x - 1)) := by
  obtain ⟨y, hy⟩ : ∃ y, y = 3 * x - 1 := ⟨_, rfl⟩
  rw [← hy] at h2 ⊢
  have : x = (y + 1) / 3 := by linarith
  rw [div_add_div _ _ h2 (by positivity), sub_sub, div_add_div _ _ h1 (by positivity), sub_eq_iff_eq_add, div_add_div _ _ (by positivity) (by positivity), eq_div_iff (by positivity)]
  rw [hy]; ring

theorem logpow_small (A : ℝ) (p : ℕ) (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n : ℕ in Filter.atTop, A * Real.log n ^ p ≤ (n : ℝ) ^ δ := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (p : ℝ) hδ).const_mul_left A
  have h2 := tendsto_natCast_atTop_atTop.eventually (h1.bound (show (0:ℝ) < 1 by norm_num))
  filter_upwards [h2] with n hn
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) ^ δ), Real.rpow_natCast] at hn
  exact (le_abs_self _).trans hn

theorem log_large (A : ℝ) : ∀ᶠ n : ℕ in Filter.atTop, A ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop A

noncomputable def dg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (@Finset.filter _ (fun y => G.Adj v y) (Classical.decPred _) Finset.univ).card

theorem dg_le {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : dg G v ≤ n := by
  unfold dg; refine (Finset.card_le_univ _).trans ?_; simp

theorem edge_split {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : by
    classical exact 2 * edges G ≤ (∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, if G.Adj x y then 1 else 0) + 2 * ∑ x ∈ S, dg G x := by
  classical
  have h1 : 2 * edges G = ∑ x, ∑ y, if G.Adj x y then 1 else 0 := by convert two_edges G
  have hd : ∀ x, dg G x = ∑ y, if G.Adj x y then 1 else 0 := by
    intro x; rw [← Finset.card_filter]; unfold dg; congr 1
  rw [h1, ← Finset.sum_add_sum_compl S]
  have h2 : ∑ x ∈ Sᶜ, ∑ y, (if G.Adj x y then 1 else 0) = ∑ x ∈ Sᶜ, ∑ y ∈ S, (if G.Adj x y then 1 else 0) + ∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, (if G.Adj x y then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (Finset.sum_add_sum_compl S _).symm
  have h3 : ∑ x ∈ Sᶜ, ∑ y ∈ S, (if G.Adj x y then 1 else 0) ≤ ∑ x ∈ S, dg G x := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [hd]
    simp_rw [G.adj_comm _ y]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [h2]
  simp_rw [← hd]
  omega

theorem turan_lb (r n : ℕ) (hr : 2 ≤ r) : (1 - 1 / (r : ℝ)) * n ^ 2 ≤ 2 * turan r n + 2 * r := by
  rw [turan_formula r n hr]
  have h1 : ((n % r : ℕ) : ℝ) ≤ r := by exact_mod_cast (Nat.mod_lt _ (by omega)).le
  have hr0 : (0:ℝ) < r := by positivity
  have h0 : (0:ℝ) ≤ ((n % r : ℕ) : ℝ) := by positivity
  have : ((n % r : ℕ) : ℝ) * (r - (n % r : ℕ)) / r ≤ r := by
    rw [div_le_iff₀ hr0]; nlinarith
  linarith

set_option maxHeartbeats 4000000 in
theorem lowdeg (r : ℕ) (hr : 2 ≤ r) (K : ℝ) (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ G : SimpleGraph (Fin n), G.CliqueFree (r + 1) → deficit r G ≤ K * (n * Real.log n) →
      ((@Finset.filter _ (fun v => (dg G v : ℝ) < (1 - 1 / (r : ℝ) - 1 / (4 * r ^ 2)) * n) (Classical.decPred _) Finset.univ).card : ℝ) ≤ C * Real.log n := by
  classical
  have hr0 : (0:ℝ) < r := by positivity
  set η : ℝ := 1 / (4 * r ^ 2) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨2 * K / η + 2, by positivity, ?_⟩
  filter_upwards [log_large 1, logpow_small (((2 * K / η + 2) ^ 2 + 2 * r) / η) 2 1 one_pos, Filter.eventually_ge_atTop 1] with n hL hsm hn1 G hG hD
  by_contra hlt
  push Not at hlt
  set L := Real.log n with hLdef
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  set h := ⌈2 * K / η * L⌉₊ + 1 with hh
  have hh1 : 2 * K / η * L + 1 ≤ h := by rw [hh]; push_cast; linarith [Nat.le_ceil (2 * K / η * L)]
  have hh2 : (h : ℝ) ≤ (2 * K / η + 2) * L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * K / η * L by positivity)
    rw [hh]; push_cast; nlinarith
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (n := h) (s := Finset.univ.filter fun v => (dg G v : ℝ) < (1 - 1 / (r : ℝ) - η) * n) (by
    have h1 := hh2.trans hlt.le
    have h2 : ((h : ℕ) : ℝ) ≤ ((Finset.univ.filter fun v => (dg G v : ℝ) < (1 - 1 / (r : ℝ) - η) * n).card : ℝ) := by convert h1
    exact_mod_cast h2)
  have h1 := edge_split G S
  have h2 := turan_on r n hr G hG Sᶜ
  have h3 : (∑ x ∈ S, (dg G x : ℝ)) ≤ h * ((1 - 1 / (r : ℝ) - η) * n) := by
    rw [← hSc, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 (hS hx)).2.le
  have h4 : 2 * (edges G : ℝ) ≤ ((∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, if G.Adj x y then 1 else 0 : ℕ) : ℝ) + 2 * ∑ x ∈ S, (dg G x : ℝ) := by exact_mod_cast h1
  have hle : h ≤ n := by rw [← hSc]; simpa using Finset.card_le_univ S
  have h5 : ((Sᶜ).card : ℝ) = n - h := by rw [Finset.card_compl, Fintype.card_fin, hSc, Nat.cast_sub hle]
  rw [h5] at h2
  have h6 := turan_lb r n hr
  unfold deficit at hD
  have hr1 : 0 ≤ 1 / (r : ℝ) := by positivity
  have h7 : 2 * η * (h * n) ≤ h ^ 2 + 2 * r + 2 * (K * (n * L)) := by
    have : (1 - 1 / (r:ℝ)) * h ^ 2 ≤ h ^ 2 := by nlinarith [sq_nonneg (h:ℝ)]
    nlinarith
  have h8 : 2 * η * ((2 * K / η * L + 1) * n) ≤ 2 * η * (h * n) := by gcongr
  have h9 : 2 * η * ((2 * K / η * L + 1) * n) = 4 * (K * (n * L)) + 2 * η * n := by field_simp; ring
  have h10 : (h : ℝ) ^ 2 + 2 * r ≤ ((2 * K / η + 2) ^ 2 + 2 * r) * L ^ 2 := by
    have : (h : ℝ) ^ 2 ≤ ((2 * K / η + 2) * L) ^ 2 := by gcongr
    have : 2 * (r : ℝ) ≤ 2 * r * L ^ 2 := by nlinarith [one_le_pow₀ hL (n := 2)]
    nlinarith
  rw [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hη0] at hsm
  have : 0 < K * (n * L) := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
theorem structure_thm (r : ℕ) (hr : 2 ≤ r) (K : ℝ) (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ G : SimpleGraph (Fin n), G.CliqueFree (r + 1) → (∀ H : SimpleGraph (Fin n), G < H → ¬ H.CliqueFree (r + 1)) →
      deficit r G ≤ K * (n * Real.log n) →
      ∃ (U : Fin r → Finset (Fin n)) (L : Finset (Fin n)), (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
        (∀ i j, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v) ∧
        (∀ i, ∀ u ∈ U i, ∀ v ∈ U i, ¬ G.Adj u v) ∧ (L.card : ℝ) ≤ C * Real.log n ∧
        (∀ v, v ∉ L → (1 - 1 / (r : ℝ) - 1 / (4 * r ^ 2)) * n ≤ dg G v) ∧
        (((Finset.univ.filter fun z => ∀ i, z ∉ U i).card : ℕ) : ℝ) * Real.log n ^ 2 ≤ n := by
  classical
  obtain ⟨C1, hC1, hlow⟩ := lowdeg r hr K hK
  have hr0 : (0:ℝ) < r := by positivity
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  set γ : ℝ := (r + 1) / (4 * r ^ 2 * (3 * r - 1)) with hγ
  have h3r : (0:ℝ) < 3 * r - 1 := by linarith
  have hγ0 : 0 < γ := by positivity
  set C2 := 2 * K + 2 * r + 2 * C1 with hC2
  set C3 := C1 + C2 + 1 with hC3
  set δ : ℝ := 1 / (2 * r ^ r) with hδ
  have hδ0 : 0 < δ := by positivity
  set A := C3 + r * (C3 ^ (r - 1) * r * r) with hA
  have hC20 : 0 < C2 := by positivity
  have hC30 : 0 < C3 := by positivity
  refine ⟨C1, hC1, ?_⟩
  filter_upwards [hlow, log_large 1, logpow_small (2 * C1 / γ) 1 1 one_pos, logpow_small A (r + 2) δ hδ0, Filter.eventually_ge_atTop 1] with n hlow hL1 hsm1 hsm2 hn1 G hG hmax hD
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hLc := hlow G hG hD
  set ℓ := Real.log n with hℓ
  set L := @Finset.filter _ (fun v => (dg G v : ℝ) < (1 - 1 / (r : ℝ) - 1 / (4 * r ^ 2)) * n) (Classical.decPred _) Finset.univ with hLdef
  have hdeg : ∀ v, v ∉ L → (1 - 1 / (r : ℝ) - 1 / (4 * r ^ 2)) * n ≤ dg G v := by
    intro v hv
    simp only [hLdef, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
    exact hv
  rw [Real.rpow_one, pow_one, div_mul_eq_mul_div, div_le_iff₀ hγ0] at hsm1
  -- colouring
  let W : Finset (Fin n) := Lᶜ
  have hLn : L.card < n := by
    have h1 : γ ≤ 1 := by
      rw [hγ, div_le_one (by positivity)]
      nlinarith [mul_pos hr0 hr0]
    have h2 : (L.card : ℝ) < n := by nlinarith [mul_pos hC1 (by linarith : 0 < ℓ)]
    exact_mod_cast h2
  have hWc : W.card = n - L.card := by simp only [W]; rw [Finset.card_compl, Fintype.card_fin]
  have hcolr : ∃ col : Fin n → Fin r, ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → col x ≠ col y := by
    let G' : SimpleGraph {x // x ∈ W} := G.comap Subtype.val
    have h1 : G'.CliqueFree (r + 1) := hG.comap ⟨(SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G).toCopy⟩
    haveI : Nonempty {x // x ∈ W} := by
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < W.card by omega)
      exact ⟨⟨x, hx⟩⟩
    have hd' : ∀ v : {x // x ∈ W}, dg G v.1 ≤ G'.degree v + L.card := by
      intro v
      have e1 : dg G v.1 = (Finset.univ.filter fun y => G.Adj v.1 y).card := by unfold dg; congr 1
      have e2 : G'.degree v = (W.filter fun y => G.Adj v.1 y).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter, Finset.card_filter,
          ← Finset.sum_coe_sort W]
        rfl
      rw [e1, e2]
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro y hy
      by_cases hyL : y ∈ L
      · simp [hyL]
      · simp only [Finset.mem_union, Finset.mem_filter]
        exact Or.inl ⟨by simp [W, hyL], (Finset.mem_filter.1 hy).2⟩
    have hmd : (3 * r - 4) * n < (3 * r - 1) * G'.minDegree := by
      obtain ⟨v, hv⟩ := G'.exists_minimal_degree_vertex
      rw [hv]
      have e1 := hdeg v.1 (Finset.mem_compl.1 v.2)
      have e2 : (dg G v.1 : ℝ) ≤ G'.degree v + L.card := by exact_mod_cast hd' v
      have e3 : (1 - 1 / (r : ℝ) - 1 / (4 * r ^ 2)) = (3 * r - 4) / (3 * r - 1) + γ := by
        have h3r' : (3 * (r:ℝ) - 1) ≠ 0 := h3r.ne'
        rw [hγ]; exact e3aux _ hr0.ne' h3r'
      have e4 : (3 * r - 4 : ℝ) / (3 * r - 1) * n < G'.degree v := by
        rw [e3] at e1; nlinarith [mul_pos hC1 (by linarith : 0 < ℓ)]
      rw [div_mul_eq_mul_div, div_lt_iff₀ h3r] at e4
      have e5 : (((3 * r - 4) * n : ℕ) : ℝ) < (((3 * r - 1) * G'.degree v : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (show 4 ≤ 3 * r by omega), Nat.cast_sub (show 1 ≤ 3 * r by omega)]
        linarith
      exact_mod_cast e5
    obtain ⟨c⟩ := SimpleGraph.colorable_of_cliqueFree_lt_minDegree h1 (by
      rw [Fintype.card_coe]
      refine Nat.div_lt_of_lt_mul (lt_of_le_of_lt ?_ hmd)
      exact Nat.mul_le_mul_left _ (by omega))
    refine ⟨fun v => if h : v ∈ W then c ⟨v, h⟩ else ⟨0, by omega⟩, fun x hx y hy h => ?_⟩
    simp only [hx, hy, dif_pos]
    exact c.valid (show G'.Adj ⟨x, hx⟩ ⟨y, hy⟩ from h)
  obtain ⟨col, hcol⟩ := hcolr
  -- total number of missing pairs
  have hnl : (1:ℝ) ≤ n * ℓ := by nlinarith
  have hmiss : (∑ v ∈ W, (missc G W col v : ℝ)) ≤ C2 * (n * ℓ) := by
    let Gc : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin r)).comap col
    have hGc : Gc.CliqueFree (r + 1) := by
      have : Gc.Colorable r := ⟨⟨col, fun {a b} h => h⟩⟩
      exact this.cliqueFree (by omega)
    have h1 : ((∑ x ∈ W, ∑ y ∈ W, if Gc.Adj x y then 1 else 0 : ℕ) : ℝ) ≤ (1 - 1 / (r : ℝ)) * (W.card : ℝ) ^ 2 := by
      convert turan_on r n hr Gc hGc W
    have h2 := edge_split G L
    have h3 : ∑ v ∈ W, missc G W col v + ∑ x ∈ W, ∑ y ∈ W, (if G.Adj x y then 1 else 0) ≤ ∑ x ∈ W, ∑ y ∈ W, if Gc.Adj x y then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x hx => ?_
      have : missc G W col x = ∑ y ∈ W, if (col y ≠ col x ∧ ¬ G.Adj x y) then 1 else 0 := by
        rw [← Finset.card_filter]; unfold missc; congr 1; ext; simp
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y hy => ?_
      have hiff : Gc.Adj x y ↔ col x ≠ col y := by simp [Gc]
      simp only [hiff]
      by_cases h : G.Adj x y
      · simp [h, hcol x hx y hy h]
      · by_cases h' : col x = col y <;> simp [h, h', eq_comm]
    have h4 : (∑ x ∈ L, (dg G x : ℝ)) ≤ L.card * n := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x _ => by exact_mod_cast dg_le G x
    have h5 : 2 * (edges G : ℝ) ≤ ((∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then 1 else 0 : ℕ) : ℝ) + 2 * ∑ x ∈ L, (dg G x : ℝ) := by exact_mod_cast h2
    have h6 : (∑ v ∈ W, (missc G W col v : ℝ)) + ((∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then 1 else 0 : ℕ) : ℝ) ≤ ((∑ x ∈ W, ∑ y ∈ W, if Gc.Adj x y then 1 else 0 : ℕ) : ℝ) := by exact_mod_cast h3
    have h7 : (W.card : ℝ) ≤ n := by exact_mod_cast (by omega : W.card ≤ n)
    have h8 : 0 ≤ 1 - 1 / (r:ℝ) := by rw [sub_nonneg, div_le_one hr0]; linarith
    have h9 : (1 - 1 / (r : ℝ)) * (W.card : ℝ) ^ 2 ≤ (1 - 1 / (r : ℝ)) * n ^ 2 := by gcongr
    have h10 := turan_lb r n hr
    unfold deficit at hD
    have h11 : (L.card : ℝ) * n ≤ C1 * ℓ * n := by gcongr
    have h12 : 2 * (r : ℝ) ≤ 2 * r * (n * ℓ) := by nlinarith
    have h13 : C2 * (n * ℓ) = 2 * (K * (n * ℓ)) + 2 * r * (n * ℓ) + 2 * (C1 * ℓ * n) := by rw [hC2]; ring
    linarith
  let M : ℕ → ℝ := fun s => (n : ℝ) ^ (1 - δ * (r : ℝ) ^ s)
  have hn00 : (0:ℝ) < n := by linarith
  have hMpos : ∀ s, 0 < M s := fun s => Real.rpow_pos_of_pos hn00 _
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hManti : Antitone M := by
    intro s t hst
    refine Real.rpow_le_rpow_of_exponent_le hn0 ?_
    have : (r:ℝ) ^ s ≤ (r:ℝ) ^ t := pow_le_pow_right₀ hr1 hst
    nlinarith
  obtain ⟨U, hU1, hU2, hU3, hU4, hU5⟩ := struct_comb r n hr G hG hmax W col hcol M (fun s => (hMpos s).le) hManti
  refine ⟨U, L, hU1, hU2, hU3, hLc, hdeg, ?_⟩
  have hHv : ∀ s, ((Hv G W col (M s)).card + 1 : ℝ) ≤ C3 * (n : ℝ) ^ (δ * (r : ℝ) ^ s) * ℓ := by
    intro s
    have h1 : Hv G W col (M s) ⊆ L ∪ W.filter (fun v => M s ≤ missc G W col v) := by
      intro v hv
      simp only [Hv, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      by_cases hvL : v ∈ L
      · simp [hvL]
      · have : v ∈ W := by simp [W, hvL]
        rcases hv with h | h
        · exact absurd this h
        · simp [this, h]
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : ((W.filter (fun v => M s ≤ missc G W col v)).card : ℝ) * M s ≤ C2 * (n * ℓ) := by
      refine le_trans ?_ hmiss
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    have h4 : (n : ℝ) = (n : ℝ) ^ (δ * (r : ℝ) ^ s) * M s := by
      simp only [M]; rw [← Real.rpow_add hn00]; ring_nf; simp
    have h5 : ((W.filter (fun v => M s ≤ missc G W col v)).card : ℝ) ≤ C2 * (n : ℝ) ^ (δ * (r : ℝ) ^ s) * ℓ := by
      refine le_of_mul_le_mul_right ?_ (hMpos s)
      calc _ ≤ _ := h3
        _ = C2 * (((n : ℝ) ^ (δ * (r : ℝ) ^ s) * M s) * ℓ) := by rw [← h4]
        _ = _ := by ring
    have h6 : ((Hv G W col (M s)).card : ℝ) ≤ L.card + (W.filter (fun v => M s ≤ missc G W col v)).card := by exact_mod_cast h2
    have h7 : 1 ≤ (n : ℝ) ^ (δ * (r : ℝ) ^ s) := Real.one_le_rpow hn0 (by positivity)
    have h8 : C1 * ℓ ≤ C1 * (n : ℝ) ^ (δ * (r : ℝ) ^ s) * ℓ := by
      have : C1 * 1 * ℓ ≤ C1 * (n : ℝ) ^ (δ * (r : ℝ) ^ s) * ℓ := by gcongr
      linarith
    have h9 : 1 ≤ (n : ℝ) ^ (δ * (r : ℝ) ^ s) * ℓ := by nlinarith
    rw [hC3]; nlinarith
  have hℓ0 : 0 < ℓ := by linarith
  have hδr : δ * (r:ℝ) ^ r = 1 / 2 := by rw [hδ]; field_simp
  have hδ1 : δ ≤ 1 / 2 := by
    have : 1 ≤ (r:ℝ) ^ r := one_le_pow₀ hr1
    nlinarith
  have hterm : ∀ s ∈ Finset.range r, ((Hv G W col (M s)).card + 1 : ℝ) ^ (r - 1) * r * (r * M (s + 1)) ≤
      C3 ^ (r - 1) * r * r * ℓ ^ r * (n : ℝ) ^ (1 - δ) := by
    intro s _
    have h1 : ((Hv G W col (M s)).card + 1 : ℝ) ^ (r - 1) ≤ (C3 * (n : ℝ) ^ (δ * (r : ℝ) ^ s) * ℓ) ^ (r - 1) := by
      gcongr; exact hHv s
    have h2 : ((n : ℝ) ^ (δ * (r : ℝ) ^ s)) ^ (r - 1) * M (s + 1) ≤ (n : ℝ) ^ (1 - δ) := by
      simp only [M]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn00.le, ← Real.rpow_add hn00]
      refine Real.rpow_le_rpow_of_exponent_le hn0 ?_
      rw [Nat.cast_sub (by omega)]
      have : 1 ≤ (r:ℝ) ^ s := one_le_pow₀ hr1
      push_cast; rw [pow_succ]; nlinarith
    have h3 : ℓ ^ (r - 1) ≤ ℓ ^ r := pow_le_pow_right₀ hL1 (by omega)
    have := hMpos (s + 1)
    calc _ ≤ (C3 * (n : ℝ) ^ (δ * (r : ℝ) ^ s) * ℓ) ^ (r - 1) * r * (r * M (s + 1)) := by gcongr
      _ = C3 ^ (r - 1) * r * r * ℓ ^ (r - 1) * (((n : ℝ) ^ (δ * (r : ℝ) ^ s)) ^ (r - 1) * M (s + 1)) := by
        rw [mul_pow, mul_pow]; ring
      _ ≤ _ := by gcongr
  have hsum := (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hlast : ((Hv G W col (M r)).card : ℝ) ≤ C3 * ℓ ^ r * (n : ℝ) ^ (1 - δ) := by
    have h1 := hHv r
    rw [hδr] at h1
    have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_le hn0 (by linarith)
    have h3 : ℓ ≤ ℓ ^ r := le_self_pow₀ hL1 (by omega)
    calc _ ≤ C3 * (n : ℝ) ^ (1 / 2 : ℝ) * ℓ := by linarith
      _ ≤ C3 * (n : ℝ) ^ (1 - δ) * ℓ ^ r := by gcongr
      _ = _ := by ring
  have htot : (((Finset.univ.filter fun z => ∀ i, z ∉ U i).card : ℕ) : ℝ) ≤ A * ℓ ^ r * (n : ℝ) ^ (1 - δ) := by
    refine hU5.trans ?_
    rw [hA]
    calc _ ≤ _ := add_le_add hlast hsum
      _ = _ := by ring
  calc _ ≤ A * ℓ ^ r * (n : ℝ) ^ (1 - δ) * ℓ ^ 2 := by gcongr
    _ = (A * ℓ ^ (r + 2)) * (n : ℝ) ^ (1 - δ) := by rw [pow_add]; ring
    _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (1 - δ) := by gcongr
    _ = n := by rw [← Real.rpow_add hn00]; simp

theorem cost_eq (r n : ℕ) (hr : 2 ≤ r) : cost r n = n * Real.log n / Real.log (1 / qr r) := by
  unfold cost qr
  split_ifs with h1 h2
  · norm_num
  · rw [one_div_one_div, Real.log_sqrt (by norm_num)]
  · rw [one_div_one_div]

set_option maxHeartbeats 400000 in
theorem sizes (r n : ℕ) (hr : 2 ≤ r) (G : SimpleGraph (Fin n)) (U : Fin r → Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hnon : ∀ i, ∀ u ∈ U i, ∀ v ∈ U i, ¬ G.Adj u v)
    (z : ℕ) (hz : z = (Finset.univ.filter fun z => ∀ i, z ∉ U i).card) (i : Fin r) :
    (((n : ℝ) - z) / r - (U i).card) ^ 2 ≤ 2 * deficit r G + 2 * r + 2 * (n * z) := by
  classical
  let V := Finset.univ.biUnion U
  let Zs := Finset.univ.filter fun z => ∀ i, z ∉ U i
  have hVZ : V = Zsᶜ := by ext x; simp [V, Zs]
  have hVc : V.card = ∑ i, (U i).card := Finset.card_biUnion fun i _ j _ hij => hdisj i j hij
  have hzn : z = Zs.card := by rw [hz]
  have hsumn : ∑ i, (U i).card + z = n := by
    rw [← hVc, hVZ, Finset.card_compl, Fintype.card_fin, hzn]
    have := Finset.card_le_univ Zs
    rw [Fintype.card_fin] at this
    omega
  have h1 := edge_split G Zs
  rw [← hVZ] at h1
  have h2 : ∑ x ∈ V, ∑ y ∈ V, (if G.Adj x y then 1 else 0) + ∑ i, (U i).card * (U i).card ≤ (∑ i, (U i).card) * V.card := by
    have e1 : ∑ x ∈ V, ∑ y ∈ V, (if G.Adj x y then 1 else 0) = ∑ i, ∑ x ∈ U i, ∑ y ∈ V, (if G.Adj x y then 1 else 0) :=
      Finset.sum_biUnion fun i _ j _ hij => hdisj i j hij
    rw [e1, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← smul_eq_mul, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.card_filter, ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card ?_
      intro y hy
      rcases Finset.mem_union.1 hy with h | h
      · exact (Finset.mem_filter.1 h).1
      · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩
    · rw [Finset.disjoint_left]
      intro y hy hy'
      exact hnon i x hx y hy' (Finset.mem_filter.1 hy).2
  have h3 : ∑ x ∈ Zs, dg G x ≤ z * n := by
    rw [hzn, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x _ => dg_le G x
  rw [hVc] at h2
  set c : Fin r → ℝ := fun i => ((U i).card : ℝ) with hc
  set m : ℝ := ∑ i, c i with hm
  have hmn : m = n - z := by
    have : ((∑ i, (U i).card + z : ℕ) : ℝ) = n := by exact_mod_cast hsumn
    push_cast at this; rw [hm]; linarith
  have h4 : 2 * (edges G : ℝ) + ∑ i, c i ^ 2 ≤ m * m + 2 * (z * n) := by
    have : 2 * edges G + ∑ i, (U i).card * (U i).card ≤ (∑ i, (U i).card) * (∑ i, (U i).card) + 2 * (z * n) := by omega
    have h5 : ((2 * edges G + ∑ i, (U i).card * (U i).card : ℕ) : ℝ) ≤ (((∑ i, (U i).card) * (∑ i, (U i).card) + 2 * (z * n) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h5
    simp only [hm, hc, sq]
    linarith
  have hr0 : (0:ℝ) < r := Nat.cast_pos.2 (by omega)
  have h5 : ∑ i, (m / r - c i) ^ 2 = ∑ i, c i ^ 2 - m ^ 2 / r := by
    have : ∀ i, (m / r - c i) ^ 2 = m ^ 2 / r ^ 2 - 2 * (m / r) * c i + c i ^ 2 := by intro i; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have h6 := Finset.single_le_sum (f := fun i => (m / r - c i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have h7 := turan_lb r n hr
  have h8 : (1 - 1 / (r:ℝ)) * m ^ 2 ≤ (1 - 1 / (r:ℝ)) * n ^ 2 := by
    have h01 : 0 ≤ 1 - 1 / (r:ℝ) := by rw [sub_nonneg, div_le_one hr0]; exact_mod_cast (by omega : 1 ≤ r)
    have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    have hz0 : (0:ℝ) ≤ z := Nat.cast_nonneg z
    have hmn' : m ≤ n := by rw [hmn]; linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hmn' 2) h01
  have h9 : (1 - 1 / (r:ℝ)) * m ^ 2 = m * m - m ^ 2 / r := by ring
  rw [← hmn]
  unfold deficit
  show (m / r - c i) ^ 2 ≤ _
  linarith

theorem internal (r n : ℕ) (hr : 2 ≤ r) (G : SimpleGraph (Fin n)) (hfree : G.CliqueFree (r + 1))
    (U : Fin r → Finset (Fin n)) (L : Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hadj : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v)
    (hnon : ∀ i, ∀ u ∈ U i, ∀ v ∈ U i, ¬ G.Adj u v) (u δ : ℝ)
    (hu : ∀ i, u ≤ (U i).card) (hdeg : ∀ v, v ∉ L → δ ≤ dg G v) (hbig : 2 * (n - u - δ) < u)
    (a : Fin n → Fin r) (ha1 : ∀ i, ∀ v ∈ U i, a v = i)
    (ha2 : ∀ z, (∀ i, z ∉ U i) → ∀ v ∈ U (a z), ¬ G.Adj z v) :
    (@Finset.filter _ (fun p : Fin n × Fin n => a p.1 = a p.2 ∧ G.Adj p.1 p.2) (Classical.decPred _) Finset.univ).card ≤
      2 * (L.card * (Finset.univ.filter fun z => ∀ i, z ∉ U i).card) := by
  classical
  let Zs := Finset.univ.filter fun z => ∀ i, z ∉ U i
  have hno : ∀ x, ∀ v ∈ U (a x), ¬ G.Adj x v := by
    intro x v hv
    by_cases hx : ∀ i, x ∉ U i
    · exact ha2 x hx v hv
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      rw [ha1 i x hi] at hv
      exact hnon i x hi v hv
  have hZ : ∀ x y, a x = a y → G.Adj x y → y ∈ Zs := by
    intro x y hxy h
    by_contra hy
    simp only [Zs, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    push Not at hy
    obtain ⟨i, hi⟩ := hy
    exact hno x y (by rw [hxy, ha1 i y hi]; exact hi) h
  have hL : ∀ x y, a x = a y → G.Adj x y → x ∈ L ∨ y ∈ L := by
    intro x y hxy h
    by_contra hcon
    push Not at hcon
    have hmiss : ∀ x, x ∉ L → ∀ j, j ≠ a x → (((U j).filter fun v => ¬ G.Adj x v).card : ℝ) ≤ n - u - δ := by
      intro x hx j hj
      have h1 := hdeg x hx
      have e1 : dg G x = (Finset.univ.filter fun y => G.Adj x y).card := by unfold dg; congr 1
      have h2 : ((U j).filter fun v => ¬ G.Adj x v).card + (U (a x)).card + (Finset.univ.filter fun y => G.Adj x y).card ≤ n := by
        rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
        · refine (Finset.card_le_univ _).trans ?_; simp
        · rw [Finset.disjoint_left]
          intro v hv hv'
          have hv' := (Finset.mem_filter.1 hv').2
          rcases Finset.mem_union.1 hv with h | h
          · exact (Finset.mem_filter.1 h).2 hv'
          · exact hno x v h hv'
        · rw [Finset.disjoint_left]
          intro v hv hv'
          exact Finset.disjoint_left.1 (hdisj j (a x) hj) (Finset.mem_filter.1 hv).1 hv'
      have h3 : (((U j).filter fun v => ¬ G.Adj x v).card : ℝ) + (U (a x)).card + dg G x ≤ n := by rw [e1]; exact_mod_cast h2
      have := hu (a x)
      linarith
    have hcommon : ∀ j, ∃ v, j ≠ a x → v ∈ U j ∧ G.Adj x v ∧ G.Adj y v := by
      intro j
      by_cases hj : j = a x
      · exact ⟨x, fun h => absurd hj h⟩
      by_contra hno2
      push Not at hno2
      have h1 := hmiss x hcon.1 j hj
      have h2 := hmiss y hcon.2 j (hxy ▸ hj)
      have h3 : U j ⊆ ((U j).filter fun v => ¬ G.Adj x v) ∪ ((U j).filter fun v => ¬ G.Adj y v) := by
        intro v hv
        have := (hno2 v).2 hv
        by_cases hxv : G.Adj x v
        · simp [hv, this hxv]
        · simp [hv, hxv]
      have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
      have h5 : ((U j).card : ℝ) ≤ ((U j).filter fun v => ¬ G.Adj x v).card + ((U j).filter fun v => ¬ G.Adj y v).card := by exact_mod_cast h4
      have := hu j
      linarith
    choose g hg using hcommon
    have hK : G.IsNClique (r - 1) ((Finset.univ.erase (a x)).image g) := by
      have hinj : ∀ i, i ≠ a x → ∀ j, j ≠ a x → g i = g j → i = j := by
        intro i hi j hj hij
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj i j hne) (hg i hi).1 (hij ▸ (hg j hj).1)
      refine ⟨?_, ?_⟩
      · intro v hv w hw hvw
        simp at hv hw
        obtain ⟨i, hi, rfl⟩ := hv
        obtain ⟨j, hj, rfl⟩ := hw
        exact hadj i j (fun h => hvw (by rw [h])) _ (hg i hi).1 _ (hg j hj).1
      · rw [Finset.card_image_of_injOn (fun i hi j hj h => hinj i (by simpa using hi) j (by simpa using hj) h)]
        simp
    have h1 := hK.insert (a := y) (fun v hv => by
      simp at hv
      obtain ⟨i, hi, rfl⟩ := hv
      exact (hg i hi).2.2)
    have h2 := h1.insert (a := x) (fun v hv => by
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact h
      · simp at hv
        obtain ⟨i, hi, rfl⟩ := hv
        exact (hg i hi).2.1)
    rw [show r - 1 + 1 + 1 = r + 1 by omega] at h2
    exact hfree _ h2
  have hsub : (@Finset.filter _ (fun p : Fin n × Fin n => a p.1 = a p.2 ∧ G.Adj p.1 p.2) (Classical.decPred _) Finset.univ) ⊆
      L ×ˢ Zs ∪ Zs ×ˢ L := by
    rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
    rcases hL x y hp.1 hp.2 with h | h
    · exact Or.inl ⟨h, hZ x y hp.1 hp.2⟩
    · exact Or.inr ⟨hZ y x hp.1.symm hp.2.symm, h⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (le_of_eq ?_))
  rw [Finset.card_product, Finset.card_product]
  ring

set_option maxHeartbeats 1000000 in
theorem lower_bound (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ G : SimpleGraph (Fin n), eligible r G → cost r n - C * n ≤ deficit r G := by
  classical
  obtain ⟨hq0, hq1⟩ := qr_pos r hr
  set lam := Real.log (1 / qr r) with hlam
  have hlam0 : 0 < lam := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  obtain ⟨C1, hC1, hst⟩ := structure_thm r hr (1 / lam) (by positivity)
  have hr0 : (0:ℝ) < r := by positivity
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hl2r : 0 ≤ Real.log (2 * r) := Real.log_nonneg (by linarith)
  refine ⟨(3 * r + Real.log (2 * r)) / lam + 2 * C1 + r, by positivity, ?_⟩
  have hev := hst.and ((log_large (12 * r + 1)).and ((logpow_small (2 * (1 / lam)) 3 1 one_pos).and
    ((logpow_small (2 * r) 2 1 one_pos).and (Filter.eventually_ge_atTop (2 * r)))))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨hst, hL1, hs1, hs2, hn2⟩ := hN n hn
  rw [cost_eq r n hr, ← hlam]
  set ℓ := Real.log n with hℓ
  have hn2' : 2 * (r:ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  by_cases hD : deficit r G ≤ 1 / lam * (n * ℓ)
  swap
  · push Not at hD
    have : 0 ≤ ((3 * r + Real.log (2 * r)) / lam + 2 * C1 + r) * n := by positivity
    have : n * ℓ / lam = 1 / lam * (n * ℓ) := by ring
    linarith
  obtain ⟨U, L, hU1, hU2, hU3, hLc, hdeg, hz⟩ := hst G hG.1 hG.2.1 hD
  set z := (Finset.univ.filter fun z => ∀ i, z ∉ U i).card with hzdef
  rw [Real.rpow_one] at hs1 hs2
  set x : ℝ := n / ℓ with hx
  have hx0 : 0 < x := by positivity
  have hxl : x * ℓ = n := by rw [hx]; field_simp
  have hzx : (z : ℝ) ≤ x := by
    rw [hx, le_div_iff₀ hℓ0]
    have : (z:ℝ) * ℓ ≤ z * ℓ ^ 2 := by gcongr; nlinarith
    linarith
  have hnx2 : (n : ℝ) * n = x ^ 2 * ℓ ^ 2 := by rw [← hxl]; ring
  have hsz : ∀ i, (n : ℝ) / r - 3 * x ≤ (U i).card := by
    intro i
    have h1 := sizes r n hr G U hU1 hU3 z hzdef i
    have e1 : 2 * (r:ℝ) ≤ x ^ 2 := by
      have : 2 * r * ℓ ^ 2 ≤ x ^ 2 * ℓ ^ 2 := by rw [← hnx2]; nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    have e2 : 2 * (1 / lam * (n * ℓ)) ≤ x ^ 2 := by
      have : 2 * (1 / lam * (n * ℓ)) * ℓ ^ 2 ≤ x ^ 2 * ℓ ^ 2 := by
        rw [← hnx2]
        calc _ = (2 * (1 / lam) * ℓ ^ 3) * n := by ring
          _ ≤ _ := by gcongr
      exact le_of_mul_le_mul_right this (by positivity)
    have e3 : (n:ℝ) * z ≤ x ^ 2 := by
      have : n * z * ℓ ^ 2 ≤ x ^ 2 * ℓ ^ 2 := by
        rw [← hnx2]
        calc (n:ℝ) * z * ℓ ^ 2 = n * (z * ℓ ^ 2) := by ring
          _ ≤ _ := by gcongr
      exact le_of_mul_le_mul_right this (by positivity)
    have e4 : (((n : ℝ) - z) / r - (U i).card) ^ 2 ≤ (2 * x) ^ 2 := by nlinarith
    have e5 := abs_le_of_sq_le_sq e4 (by positivity)
    have e6 := (abs_le.1 e5).2
    have e7 : (z : ℝ) / r ≤ x := by
      rw [div_le_iff₀ hr0]; nlinarith
    rw [sub_div] at e6
    linarith
  set u : ℝ := (n : ℝ) / r - 3 * x with hu
  have hxr : 12 * r * x ≤ n := by rw [← hxl]; nlinarith
  have hx12 : 12 * x ≤ n / r := by rw [le_div_iff₀ hr0]; linarith
  have hu2 : n / (2 * r) ≤ u := by
    have : (n:ℝ) / (2 * r) = n / r / 2 := by field_simp
    rw [this, hu]; linarith
  have hu1 : 1 ≤ u := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) hu2
  have hx12' : 12 * x < n / r := by
    rw [lt_div_iff₀ hr0]
    have : 12 * x * r < x * ℓ := by nlinarith
    linarith
  have hci := core_ineq r n hr G hG U hU1 hU2 hU3 u hu1 hsz (2 * C1 * n) (fun a ha1 ha2 => by
    have h1 := internal r n hr G hG.1 U L hU1 hU2 hU3 u ((1 - 1 / (r : ℝ) - 1 / (4 * r ^ 2)) * n) hsz hdeg (by
      have e1 : (n:ℝ) - u - (1 - 1 / (r : ℝ) - 1 / (4 * r ^ 2)) * n = 3 * x + 1 / (4 * r ^ 2) * n := by rw [hu]; ring
      have e2 : 1 / (4 * (r:ℝ) ^ 2) * n ≤ n / r / 8 := by
        have : 1 / (4 * (r:ℝ) ^ 2) * n = n / r / (4 * r) := by field_simp
        rw [this]
        gcongr; linarith
      rw [e1, hu]
      linarith) a ha1 ha2
    have h2 : ((@Finset.filter _ (fun p : Fin n × Fin n => a p.1 = a p.2 ∧ G.Adj p.1 p.2) (Classical.decPred _) Finset.univ).card : ℝ) ≤ 2 * (L.card * z) := by exact_mod_cast h1
    refine h2.trans ?_
    calc 2 * ((L.card : ℝ) * z) ≤ 2 * (C1 * ℓ * x) := by gcongr
      _ = 2 * C1 * n := by rw [← hxl]; ring)
  have ht := turan_lb r n hr
  rw [← hlam] at hci
  have hlogu : ℓ - Real.log (2 * r) ≤ Real.log u := by
    rw [hℓ, ← Real.log_div (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) hu2
  have hmain : n * ℓ - (3 * r + Real.log (2 * r)) * n ≤ u * (r * Real.log u) := by
    have h1 : u * (r * (ℓ - Real.log (2 * r))) ≤ u * (r * Real.log u) := by gcongr
    have h2 : u * (r * (ℓ - Real.log (2 * r))) = (n - 3 * r * x) * (ℓ - Real.log (2 * r)) := by
      rw [hu]; field_simp
    have h3 : (n - 3 * r * x) * (ℓ - Real.log (2 * r)) = n * ℓ - 3 * r * (x * ℓ) - n * Real.log (2 * r) + 3 * r * x * Real.log (2 * r) := by ring
    have h4 : 0 ≤ 3 * r * x * Real.log (2 * r) := by positivity
    rw [hxl] at h3
    linarith
  have h5 : (n * ℓ - (3 * r + Real.log (2 * r)) * n) / lam ≤ u * (r * Real.log u) / lam := by gcongr
  have h6 : (n * ℓ - (3 * r + Real.log (2 * r)) * n) / lam = n * ℓ / lam - (3 * r + Real.log (2 * r)) / lam * n := by ring
  have h7 : (r : ℝ) ≤ r * n := by nlinarith
  unfold deficit
  rw [h6] at h5
  linarith

end Prove2MeTwinDeficit.Proof_sharp_deficit

open Prove2MeTwinDeficit.Proof_sharp_deficit

theorem Prove2MeTwinDeficit.sharp_deficit (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      (∀ G : SimpleGraph (Fin n), eligible r G →
        cost r n - C * n ≤ deficit r G) ∧
      ∃ G : SimpleGraph (Fin n), eligible r G ∧ deficit r G ≤ cost r n + C * n := by
  obtain ⟨C₁, h₁, N₁, H₁⟩ := upper_bound r hr
  obtain ⟨C₂, h₂, N₂, H₂⟩ := lower_bound r hr
  refine ⟨max C₁ C₂, lt_max_of_lt_left h₁, max N₁ N₂, fun n hn => ⟨fun G hG => ?_, ?_⟩⟩
  · have := H₂ n (le_trans (le_max_right _ _) hn) G hG
    have h3 : C₂ * n ≤ max C₁ C₂ * n := by gcongr; exact le_max_right _ _
    linarith
  · obtain ⟨G, hG, h⟩ := H₁ n (le_trans (le_max_left _ _) hn)
    have h3 : C₁ * n ≤ max C₁ C₂ * n := by gcongr; exact le_max_left _ _
    exact ⟨G, hG, by linarith⟩
