import AbcConjecture.NumberFields.Effective.Bounds.StatementRational
import AbcConjecture.NumberFields.UniformInequality.RelationBounds

namespace AbcNumberFields.E.Bounds
open AbcNumberFields AbcNumberFields.UniformInequality

theorem atMonoA : AtMonoA := by
  intro d ε A A' h hA F _ _ hF x h0 h1
  have h2 := hA F hF x h0 h1
  have h3 := one_le_logDiscriminantSize F
  unfold lD at h3
  have h4 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)|)
  linarith

end AbcNumberFields.E.Bounds
