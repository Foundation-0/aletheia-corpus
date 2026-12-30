import AbcConjecture.NumberFields.Foundations.Statement
import AbcConjecture.NumberFields.Statement.Explicit

namespace AbcNumberFields.Relative
open NumberField Module AbcVojtaHyperbolicity

def RelativeAt (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (normalizedLogRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)

def AbcRelative : Prop := ∀ r n : ℕ, RelativeAt r n (tower 3 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))
  (tower 2 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))

end AbcNumberFields.Relative
