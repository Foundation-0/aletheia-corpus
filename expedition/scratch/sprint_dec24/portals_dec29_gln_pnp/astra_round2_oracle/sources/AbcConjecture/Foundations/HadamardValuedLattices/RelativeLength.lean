module

public import AbcConjecture.Foundations.HadamardValuedLattices.DefinableSubmoduleCalculus

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

structure PreLen (R : Type) [CommRing R] extends PP.{u} R where
  rel : ∀ {ι : Type} [Fintype ι], toPP.Sub ι → toPP.Sub ι → ℝ≥0∞
  rel_of_le : ∀ {ι} [Fintype ι] {A B : toPP.Sub ι}, A ≤ B → rel A B = 0
  rel_inf : ∀ {ι} [Fintype ι] (A B : toPP.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : toPP.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : toPP.Sub ι) (B : toPP.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.comap t)

structure PreLen.Complete {R : Type} [CommRing R] (M : PreLen.{u} R) : Prop where
  up : ∀ {ι} [Fintype ι] (A : ℕ → M.toPP.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.toPP.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)

structure Len (R : Type) [CommRing R] extends PreLen.{u} R where
  strict : ∀ {ι} [Fintype ι] {A B : toPP.Sub ι}, rel A B = 0 → A ≤ B
  complete : toPreLen.Complete

structure FiniteLengthSystem (R : Type) [CommRing R] extends Len.{u} R where
  fin : rel (⊤ : toPP.Sub Unit) ⊥ ≠ ∞

structure IsPreLen {R : Type} [CommRing R] (M : PP.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) : Prop where
  rel_of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → rel A B = 0
  rel_inf : ∀ {ι} [Fintype ι] (A B : M.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.comap t)
@[reducible] def PreLen.of {R : Type} [CommRing R] (M : PP.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h : IsPreLen M rel) : PreLen.{u} R where
  toPP := M
  rel := rel
  rel_of_le := h.rel_of_le
  rel_inf := h.rel_inf
  rel_add := h.rel_add
  rel_map := h.rel_map
structure IsFLen {R : Type} [CommRing R] (M : PreLen.{u} R) : Prop where
  strict : ∀ {ι} [Fintype ι] {A B : M.toPP.Sub ι}, M.rel A B = 0 → A ≤ B
  complete : M.Complete
  fin : M.rel (⊤ : M.toPP.Sub Unit) ⊥ ≠ ∞
@[reducible] def FiniteLengthSystem.of {R : Type} [CommRing R] (M : PreLen.{u} R) (h : IsFLen M) : FiniteLengthSystem.{u} R where
  toPreLen := M
  strict := h.strict
  complete := h.complete
  fin := h.fin

end AbcFoundations
