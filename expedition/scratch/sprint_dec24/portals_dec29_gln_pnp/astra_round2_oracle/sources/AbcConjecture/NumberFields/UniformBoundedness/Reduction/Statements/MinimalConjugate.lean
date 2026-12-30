module
public import AbcConjecture.NumberFields.UniformBoundedness.Defs
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Basic
public import AbcConjecture.NumberFields.UniformBoundedness.Reduction.Statements.Conjugation
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.FixedNumberField

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def SizesFinite : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (X : ℝ), {s : ℝ | s ≤ X ∧ ∃ g : RatMap F δ, g.size = s}.Finite

def ExistsMinimalFramed : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : RatMap F δ), ¬ f.CountLe 2 →
    ∃ (g : RatMap F δ) (M : GL (Fin 2) F), f.Conj g M ∧ MinimalFramed g

def ExistsMinimalFramedOf : Prop := SizesFinite → ExistsFramedConj → ConjTrans → ExistsMinimalFramed

def ReductionOverOf : Prop := ConjCount → ExistsMinimalFramed → ReductionOver

end AbcNumberFields.UniformBound
