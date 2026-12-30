module
public import AbcConjecture.NumberFields.UniformBoundedness.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def Spread : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : RatMap F δ),
    f.Normal → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.IsPreperiodic (u i)) →
      (∀ s, Distinct (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ crossRatioSum (choice f u s)

def Generic : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k e, ∃ B : ℕ, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, MultiForm G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : RatMap F δ), ¬ f.CountLe B → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.IsPreperiodic (u i)) ∧ ∀ s, Distinct (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

end AbcNumberFields.UniformBound
