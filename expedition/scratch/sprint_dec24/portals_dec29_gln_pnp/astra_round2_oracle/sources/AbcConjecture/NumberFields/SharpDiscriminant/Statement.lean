module
public import AbcConjecture.NumberFields.Foundations.Statement

@[expose] public section

namespace AbcVojtaHyperbolicity

open NumberField Real Module

def AtSharp (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (normalizedLogRadical x + log |(discr F : ℝ)| / d) + C

def UniformSharp : Prop := ∀ ε > 0, ∀ d, ∃ C, AtSharp d ε C

def UniformSharpEff : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ, AtSharp d (1 / (n + 1)) (C d n)

end AbcVojtaHyperbolicity
