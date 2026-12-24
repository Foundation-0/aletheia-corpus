/- Reading edition
Repackages previously proven results on slash lifts, local freeness of the arithmetic
action, and height domination extension as named propositional statements for later use.
-/

import P.SpecialPoints.P.ProjectiveClosureAndFixedPointCriteria
import P.SpecialPoints.I.IntegralityAndGrowthEstimates

set_option autoImplicit false
namespace PureShimuraBounds2.ThetaCoordinateBounds.IndexBound

theorem slash_lift_statement : LevelChangeReduction := exists_automorphy_factor
theorem local_free_action_statement : LocalFreenessFromLieCharts := eventually_eq_one_of_fixed
theorem height_domination_statement : HeightDominationReduction := fun bs hAux D k κ _ u h => height_domination_extension bs hAux D k κ u h.1 h.2

end PureShimuraBounds2.ThetaCoordinateBounds.IndexBound
