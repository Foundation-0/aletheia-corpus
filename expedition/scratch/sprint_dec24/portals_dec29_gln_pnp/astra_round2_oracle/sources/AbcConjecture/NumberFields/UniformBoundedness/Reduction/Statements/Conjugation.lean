module
public import AbcConjecture.NumberFields.UniformBoundedness.Defs
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def ConjTrans : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g h : RatMap F δ) (M N : GL (Fin 2) F), f.Conj g M → g.Conj h N → f.Conj h (N * M)

def ConjIsPreperiodic : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : RatMap F δ) (M : GL (Fin 2) F), f.Conj g M →
    ∀ x, g.IsPreperiodic ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) ↔ f.IsPreperiodic x

def ConjCount : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : RatMap F δ) (M : GL (Fin 2) F) (B : ℕ), f.Conj g M → (g.CountLe B ↔ f.CountLe B)

def ConjCountOf : Prop := ConjIsPreperiodic → IsPreperiodicSmul → ConjCount

def ExistsConj : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : RatMap F δ) (M : GL (Fin 2) F), ∃ g : RatMap F δ, f.Conj g M

def ExistsFramedConj : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : RatMap F δ) (a b c : Fin 2 → F), f.IsPreperiodic a → f.IsPreperiodic b →
    f.IsPreperiodic c → bracket a b ≠ 0 → bracket a c ≠ 0 → bracket b c ≠ 0 →
      ∃ (g : RatMap F δ) (M : GL (Fin 2) F), f.Conj g M ∧ g.Framed

def ExistsFramedConjOf : Prop := ExistsConj → ConjIsPreperiodic → IsPreperiodicSmul → ExistsFramedConj

end AbcNumberFields.UniformBound
