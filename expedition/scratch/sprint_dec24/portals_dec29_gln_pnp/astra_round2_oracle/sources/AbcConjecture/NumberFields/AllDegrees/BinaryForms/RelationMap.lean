import AbcConjecture.NumberFields.AllDegrees.BinaryForms.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form
open MvPolynomial

theorem relationMap : RelationMap := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [formRelation, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end AbcNumberFields.DegreeFree.Form
