import ZilberPink.Siegel.ThetaHeightExplicit.GoodLevel
import ZilberPink.Siegel.ThetaHeightExplicit.Height
import ZilberPink.Siegel.ThetaHeightExplicit.NullRelations

set_option autoImplicit false

namespace SiegelZilberPink.N

theorem closed : SiegelReductionExplicit ∧ ThetaBaseExplicitLevel ∧ ThetaConjugationExplicitLevel ∧ ThetaHeightBoundWith (siegelFactorialLevel ThetaHeightTheory.size) (szA ThetaHeightTheory.size) (szB ThetaHeightTheory.size) ∧ ThetaNullRelationWith nullRelationLevel rel :=
  ⟨jacobi_reduction_holds, base_named_level_holds, conjugate_point_named_level_holds, theta_height_named_constants_holds, thetaNull_relations_holds⟩

end SiegelZilberPink.N
