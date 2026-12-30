module
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Basic
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.BraidArrangement
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.LocalConfigurationInequality
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Heights
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Fekete
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.LargeCrossRatios

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def MinimalFramed {F : Type} [Field F] [NumberField F] {δ : ℕ} (f : RatMap F δ) : Prop :=
  f.Framed ∧ ∀ g M, f.Conj g M → g.Framed → f.size ≤ g.size

def BraidWeak : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), MultiForm G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, Distinct x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (cyclicForm x) ≤ collisions x + ε * crossRatioSum x + C * (1 + log |(discr F : ℝ)|)

def BraidWeakOfVojta : Prop := AbcVojtaHyperbolicity.VojtaWeak → BraidWeak

def SpreadMinimal : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : RatMap F δ),
    MinimalFramed f → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.IsPreperiodic (u i)) →
      (∀ s, Distinct (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ crossRatioSum (choice f u s)

def PreperiodicBoundOver (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : RatMap F δ, f.CountLe B

def ReductionOver : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : RatMap F δ, MinimalFramed f → f.CountLe B) → PreperiodicBoundOver F

def PreperiodicBoundOverOf : Prop :=
  LiftNeZero → IsPreperiodicSmul → IsPreperiodicLift → CountLeOfAffine → BraidWeak → Configuration →
    ReductionOver → OrbitHeight → Fekete → SpreadMinimal → Generic → Northcott →
      ∀ (F : Type) [Field F] [NumberField F], PreperiodicBoundOver F

def SpreadOfMinimal : Prop := SpreadMinimal → Spread

end AbcNumberFields.UniformBound
