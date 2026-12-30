module
public import AbcConjecture.NumberFields.UniformBoundedness.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def Braid : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), MultiForm G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, Distinct x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (cyclicForm x) ≤ collisions x + ε * crossRatioSum x + log |(discr F : ℝ)| + C

def BraidOfVojta : Prop := AbcVojtaHyperbolicity.VojtaSharp → Braid

end AbcNumberFields.UniformBound
