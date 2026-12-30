module
public import AbcConjecture.NumberFields.EllipticHeight.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.EllipticHeight

open NumberField Real Module AbcVojtaHyperbolicity

def WeightedSharp : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * (weightedCount a b c x + log |(discr F : ℝ)| / d) + C

def WeightedWeak : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * weightedCount a b c x + A * (1 + log |(discr F : ℝ)|)

def JSharp : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * (badCount W + log |(discr F : ℝ)| / d) + C

def WeakJInvariantHeightBound : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * badCount W + A * (1 + log |(discr F : ℝ)|)

def SzpiroSharp : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => minDiscExp v W).Finite ∧
        minDiscCount W ≤ (6 + ε) * (condCount W + log |(discr F : ℝ)| / d) + C

def SzpiroWeak : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => minDiscExp v W).Finite ∧
        minDiscCount W ≤ (6 + ε) * condCount W + A * (1 + log |(discr F : ℝ)|)

end AbcNumberFields.EllipticHeight
