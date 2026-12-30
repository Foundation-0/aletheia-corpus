module
public import AbcConjecture.NumberFields.UniformBoundedness.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def Configuration : Prop :=
  ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), Distinct x →
    crossRatioSum x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (cyclicForm x) - collisions x) +
      10 * k ^ 2 * collisions x + C * finrank ℚ F

end AbcNumberFields.UniformBound
