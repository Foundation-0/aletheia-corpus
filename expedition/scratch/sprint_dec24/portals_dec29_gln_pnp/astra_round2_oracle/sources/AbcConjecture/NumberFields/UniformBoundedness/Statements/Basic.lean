module
public import AbcConjecture.NumberFields.UniformBoundedness.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound

open MvPolynomial

def LiftSmul : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : RatMap F δ) (a : F) (x : Fin 2 → F), f.lift (a • x) = a ^ δ • f.lift x

def LiftNeZero : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : RatMap F δ) (x : Fin 2 → F), x ≠ 0 → f.lift x ≠ 0

def IsPreperiodicSmul : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : RatMap F δ) (a : F) (x : Fin 2 → F), a ≠ 0 →
    (f.IsPreperiodic (a • x) ↔ f.IsPreperiodic x)

def IsPreperiodicLift : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : RatMap F δ) (x : Fin 2 → F), f.IsPreperiodic x → f.IsPreperiodic (f.lift x)

def CountLeOfAffine : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : RatMap F δ) (S : Set F) (B : ℕ),
    {t : F | f.IsPreperiodic ![t, 1]} ⊆ S → S.encard ≤ B → f.CountLe (B + 1)

end AbcNumberFields.UniformBound
