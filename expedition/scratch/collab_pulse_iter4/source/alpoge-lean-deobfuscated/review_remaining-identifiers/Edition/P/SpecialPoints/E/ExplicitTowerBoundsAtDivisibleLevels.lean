/- Reading edition
Combines intermediate estimates at tower levels 30 and 8 with existing bounds to obtain
two level 90 estimates for positive levels satisfying the divisibility condition.
-/

import P.PureShimura.E.ExplicitEndomorphismBounds
import P.SpecialSubvarieties.E.ExplicitCoordinateBoundsAssembly

namespace PureShimuraBounds2.J
theorem paired_tower_bounds_at_thirty : GrowthBounds.KernelAndDescentFromGrowthBounds := Siegel2.ThetaAndLieBounds.tower_bound_from_frame GrowthBounds.J.dyadic_theta_frame GrowthBounds.combined_hypotheses.lieTrace_divisibility_bound
theorem tower_equation_bound_at_eight : GrowthBounds.ThetaRatioEquationsFromGrowthBounds := GrowthBounds.combined_hypotheses.eqn (ZilberPinkAssembly3.uniform_height_key_assembly ⟨⟩) GrowthBounds.combined_hypotheses.cut
theorem hTagSpec : Ackermann2.uniformSiegelLevelEstimates := PureShimura2.SubdataAndModularForms.T.hTagSpec GrowthBounds.J.mem_admissible_iff GrowthBounds.growth_at_twentieth_iterate paired_tower_bounds_at_thirty tower_equation_bound_at_eight GrowthBounds.J.htBound6
end PureShimuraBounds2.J
