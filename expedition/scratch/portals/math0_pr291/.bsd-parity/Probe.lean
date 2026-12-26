import Mathlib
open Filter Topology WeierstrassCurve
variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
#check E.toAffine.Point
#check E.Point
#check Affine.finite_torsion
#check Affine.finite_torsion (W := E.toAffine)
#check isAddTorsion_iff_isTorsion_int
#check IsAddTorsion.of_finite
#check isOfFinAddOrder_of_finite
#check AddCommGroup.mem_torsion
#check Module.rank_eq_zero_iff_isTorsion
#check Module.finrank_eq_of_rank_eq
#check ENat.map_natCast
#check ENat.map_injective
#check ENat.map_eq_top_iff
#check WithTop.coe_injective
#check AnalyticAt.meromorphicOrderAt_eq
#check analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
#check analyticOrderAt_eq_one_iff
#check AnalyticAt.analyticOrderAt_eq_one
#check MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected
#check Meromorphic.meromorphicOn
#check Complex.hasDerivAt_one_div_Gamma_zero
#check Complex.deriv_one_div_Gamma_zero
#check Complex.hasDerivAt_one_div_Gamma_neg_nat
#check Complex.deriv_one_div_Gamma_neg_nat
#check analyticOrderAt_mul
#check LSeries.tendsto_atTop
#check LSeriesSummable
#check Complex.ofReal_mul_re
#check Complex.re_ofReal_mul
#check Nat.cast_analyticOrderNatAt
