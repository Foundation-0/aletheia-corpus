module
public import AbcConjecture.NumberFields.UniformBoundedness.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def Fekete : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : RatMap F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), Distinct x → (∀ i, f.IsPreperiodic (x i)) →
      collisions x ≤ C * ((δ ^ j : ℕ) : ℝ) * j * f.size

end AbcNumberFields.UniformBound
