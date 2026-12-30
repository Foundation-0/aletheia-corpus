import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.PlaneBasis.HigherDegreeReducedBasis
import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.PlaneBasis.RationalField

namespace AbcNumberFields.DegreeFree
open Module

theorem existsPlaneBasisOf : ExistsPlaneBasisOf := by
  intro wide reduced F _ _
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · exact exists_isPlaneBasis_of_finrank_eq_one (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  · exact exists_isPlaneBasis_of_two_le wide reduced h

end AbcNumberFields.DegreeFree
