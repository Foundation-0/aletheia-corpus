/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Union-Closed Sets Conjecture / Frankl's Conjecture (Problem 11)

Formalizes `IsUnionClosed`, `FranklConjecture`, and proves (`sorry`-free):
1. `frankl_of_singleton_mem`: if `F` is union-closed and `{x} ∈ F`, then `x` belongs to at least
   half of the sets in `F` (via the injection `A ↦ A ∪ {x}` from `{A ∈ F | x ∉ A}` to `{A ∈ F | x ∈ A}`).
-/

namespace PostMillenniumProblems.Combinatorics

/-- A family `F` of finite sets is union-closed if `A ∪ B ∈ F` for all `A, B ∈ F`. -/
def IsUnionClosed {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- **Frankl's Union-Closed Sets Conjecture:** every nonempty finite union-closed family
not equal to `{∅}` contains an element belonging to at least half of its sets. -/
def FranklConjecture.{u} : Prop :=
  ∀ (α : Type u) [DecidableEq α] (F : Finset (Finset α)),
    IsUnionClosed F → F.Nonempty → F ≠ {∅} →
      ∃ x : α, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card

/-- **Singleton-element case of Frankl's conjecture:** if `F` is union-closed and
contains a singleton `{x}`, then `x` belongs to at least half of the sets in `F`. -/
theorem frankl_of_singleton_mem {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (hF : IsUnionClosed F) {x : α} (hx : ({x} : Finset α) ∈ F) :
    F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card := by
  have h_le : (F.filter (fun A => x ∉ A)).card ≤ (F.filter (fun A => x ∈ A)).card := by
    apply Finset.card_le_card_of_injOn (fun A => A ∪ {x})
    · intro A hA
      simp only [Finset.mem_coe, Finset.mem_filter] at hA ⊢
      exact ⟨hF A hA.1 {x} hx, by simp⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
      have h1 : (A₁ ∪ {x}).erase x = A₁ := by
        simp [hA₁.2]
      have h2 : (A₂ ∪ {x}).erase x = A₂ := by
        simp [hA₂.2]
      calc A₁ = (A₁ ∪ {x}).erase x := h1.symm
        _ = (A₂ ∪ {x}).erase x := congrArg (fun S => Finset.erase S x) heq
        _ = A₂ := h2
  have h_part : (F.filter (fun A => x ∈ A)).card + (F.filter (fun A => x ∉ A)).card = F.card :=
    Finset.card_filter_add_card_filter_not (fun A => x ∈ A)
  omega

/-- **Singleton-family case of Frankl's conjecture:** if `F = {A}` with `A.Nonempty`,
any `x ∈ A` belongs to all (hence at least half) of the sets in `F`. -/
theorem frankl_singleton {α : Type*} [DecidableEq α]
    {A : Finset α} (hA : A.Nonempty) :
    ∃ x : α, ({A} : Finset (Finset α)).card ≤
      2 * (({A} : Finset (Finset α)).filter (fun B => x ∈ B)).card := by
  obtain ⟨x, hx⟩ := hA
  refine ⟨x, ?_⟩
  simp [Finset.filter_singleton, hx]

/-- **2-element-set case of Frankl's conjecture:** if `F` is union-closed and contains
`{x, y}`, then either `x` or `y` belongs to at least half of the sets in `F`. -/
theorem frankl_of_pair_mem {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (hF : IsUnionClosed F) {x y : α}
    (hxy : ({x, y} : Finset α) ∈ F) :
    F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card ∨
    F.card ≤ 2 * (F.filter (fun A => y ∈ A)).card := by
  let Fx := F.filter (fun A => x ∈ A)
  let Fy := F.filter (fun A => y ∈ A)
  let Fboth := F.filter (fun A => x ∈ A ∧ y ∈ A)
  let Fnone := F.filter (fun A => x ∉ A ∧ y ∉ A)
  have h_inj : Fnone.card ≤ Fboth.card := by
    apply Finset.card_le_card_of_injOn (fun A => A ∪ {x, y})
    · intro A hA
      simp only [Fnone, Fboth, Finset.mem_coe, Finset.mem_filter] at hA ⊢
      exact ⟨hF A hA.1 {x, y} hxy, by simp, by simp⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [Fnone, Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
      have h1 : ((A₁ ∪ {x, y}).erase x).erase y = A₁ := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hzy, hzx, h⟩ => h.elim id (fun h' => h'.elim (fun hx => absurd hx hzx) (fun hy => absurd hy hzy)),
               fun hz => ⟨fun h => hA₁.2.2 (h ▸ hz), fun h => hA₁.2.1 (h ▸ hz), Or.inl hz⟩⟩
      have h2 : ((A₂ ∪ {x, y}).erase x).erase y = A₂ := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hzy, hzx, h⟩ => h.elim id (fun h' => h'.elim (fun hx => absurd hx hzx) (fun hy => absurd hy hzy)),
               fun hz => ⟨fun h => hA₂.2.2 (h ▸ hz), fun h => hA₂.2.1 (h ▸ hz), Or.inl hz⟩⟩
      calc A₁ = ((A₁ ∪ {x, y}).erase x).erase y := h1.symm
        _ = ((A₂ ∪ {x, y}).erase x).erase y := congrArg (fun S => (S.erase x).erase y) heq
        _ = A₂ := h2
  have h_union : (Fx ∪ Fy).card + Fnone.card = F.card := by
    have h_eq : Fx ∪ Fy = F.filter (fun A => x ∈ A ∨ y ∈ A) := by
      ext A; simp [Fx, Fy, Finset.mem_filter]; tauto
    rw [h_eq]
    have h_part := Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A ∨ y ∈ A)
    have h_none : F.filter (fun A => ¬(x ∈ A ∨ y ∈ A)) = Fnone := by
      ext A; simp [Fnone, Finset.mem_filter, not_or]
    rw [h_none] at h_part
    exact h_part
  have h_inter : Fx ∩ Fy = Fboth := by
    ext A; simp only [Fx, Fy, Fboth, Finset.mem_inter, Finset.mem_filter]; tauto
  have h_card : (Fx ∪ Fy).card + Fboth.card = Fx.card + Fy.card := by
    rw [← h_inter]
    exact Finset.card_union_add_card_inter Fx Fy
  have h_sum : F.card ≤ Fx.card + Fy.card := by omega
  dsimp only [Fx, Fy] at h_sum
  omega

/-- **Small-set case:** if `F` is union-closed and contains a nonempty set `A` with `A.card ≤ 2`,
then some element of `A` belongs to at least half of the sets in `F`. -/
theorem frankl_of_min_card_le_two {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (hF : IsUnionClosed F)
    {A : Finset α} (hAF : A ∈ F) (hAne : A.Nonempty) (hAcard : A.card ≤ 2) :
    ∃ x : α, F.card ≤ 2 * (F.filter (fun B => x ∈ B)).card := by
  have h12 : A.card = 1 ∨ A.card = 2 := by
    have := hAne.card_pos
    omega
  rcases h12 with h1 | h2
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    exact ⟨x, frankl_of_singleton_mem hF hAF⟩
  · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp h2
    rcases frankl_of_pair_mem hF hAF with hx | hy
    · exact ⟨x, hx⟩
    · exact ⟨y, hy⟩

/-- **Empty-universe case:** `FranklConjecture` holds vacuously when `α` is empty. -/
theorem frankl_of_isEmpty {α : Type*} [DecidableEq α] [IsEmpty α]
    (F : Finset (Finset α)) (hF_ne : F.Nonempty) (hF_not_empty : F ≠ {∅}) :
    ∃ x : α, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card := by
  exfalso
  apply hF_not_empty
  ext A
  simp only [Finset.mem_singleton]
  constructor
  · intro _
    ext x
    exact isEmptyElim x
  · rintro rfl
    obtain ⟨B, hB⟩ := hF_ne
    have hB_empty : B = ∅ := by ext x; exact isEmptyElim x
    rwa [← hB_empty]

/-- **Universe of size ≤ 2:** `FranklConjecture` holds for any type `α` with `Fintype.card α ≤ 2`. -/
theorem frankl_of_card_le_two {α : Type*} [DecidableEq α] [Fintype α]
    (hcard : Fintype.card α ≤ 2)
    (F : Finset (Finset α)) (hF : IsUnionClosed F)
    (hF_ne : F.Nonempty) (hF_not_empty : F ≠ {∅}) :
    ∃ x : α, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card := by
  have h_exists : ∃ A ∈ F, A.Nonempty := by
    by_contra h_none
    push Not at h_none
    apply hF_not_empty
    ext A
    simp only [Finset.mem_singleton]
    constructor
    · intro hA
      exact h_none A hA
    · rintro rfl
      obtain ⟨B, hB⟩ := hF_ne
      have hB_empty : B = ∅ := h_none B hB
      rwa [← hB_empty]
  obtain ⟨A, hAF, hAne⟩ := h_exists
  exact frankl_of_min_card_le_two hF hAF hAne
    (le_trans (Finset.card_le_univ A) hcard)

end PostMillenniumProblems.Combinatorics
