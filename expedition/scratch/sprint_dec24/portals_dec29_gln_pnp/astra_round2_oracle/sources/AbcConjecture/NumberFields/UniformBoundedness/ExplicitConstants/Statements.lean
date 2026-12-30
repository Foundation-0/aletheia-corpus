module
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.FixedNumberField
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Heights
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.BraidArrangement
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.LocalConfigurationInequality
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Fekete
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.LargeCrossRatios

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound.ExplicitConstants

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def FeketeWith (C : ℕ → ℕ) : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : RatMap F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), Distinct x → (∀ i, f.IsPreperiodic (x i)) →
      collisions x ≤ (C δ : ℝ) * ((δ ^ j : ℕ) : ℝ) * j * f.size

def OrbitHeightWith (C : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F] (f : RatMap F δ) (x : Fin 2 → F),
    f.IsPreperiodic x → logHeight x ≤ (C δ : ℝ) * f.size

def DiscriminantWith (C : ℕ → ℕ) : Prop :=
  ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ →
      log |(discr F : ℝ)| ≤ (C d : ℝ) * J

def NorthcottWith (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def ConfigurationWith (C : ℕ → ℕ) : Prop :=
  ∀ k, 13 ≤ k → ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), Distinct x →
    crossRatioSum x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (cyclicForm x) - collisions x) +
      10 * k ^ 2 * collisions x + (C k : ℝ) * finrank ℚ F

def SpreadWith (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : RatMap F δ),
    f.Normal → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.IsPreperiodic (u i)) → (∀ s, Distinct (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ crossRatioSum (choice f u s)

def SpreadMinimalWith (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : RatMap F δ),
    MinimalFramed f → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.IsPreperiodic (u i)) → (∀ s, Distinct (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ crossRatioSum (choice f u s)

def GenericWith (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k E e, e ≤ E → ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, MultiForm G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : RatMap F δ), ¬ f.CountLe (B δ k E) → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.IsPreperiodic (u i)) ∧ ∀ s, Distinct (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

def reductionBound (B : ℕ → ℕ → ℕ) (δ d : ℕ) : ℕ := 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d'

def ReductionWith : Prop :=
  ∀ B : ℕ → ℕ → ℕ, (∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : RatMap F δ, f.Normal → f.CountLe (B δ d)) →
  ∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : RatMap F δ, f.CountLe (reductionBound B δ d)

def ReductionOverWith : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (∀ δ, 2 ≤ δ → ∀ f : RatMap F δ, MinimalFramed f → f.CountLe (B δ)) →
      ∀ δ, 2 ≤ δ → ∀ f : RatMap F δ, f.CountLe (B δ + 2)

def BraidWith (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ MultiForm G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, Distinct x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (cyclicForm x) ≤ collisions x + 1 / ((n : ℝ) + 1) * crossRatioSum x + log |(discr F : ℝ)| +
          (C k d n : ℝ)

def BraidWeakWith (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ MultiForm G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, Distinct x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (cyclicForm x) ≤ collisions x + 1 / ((n : ℝ) + 1) * crossRatioSum x +
          (C k d n : ℝ) * (1 + log |(discr F : ℝ)|)

end AbcNumberFields.UniformBound.ExplicitConstants
