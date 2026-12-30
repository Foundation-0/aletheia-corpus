import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.CountRational
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.BoundedRelationReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X

theorem X3_holds : IsogenyEstimate.X.X3 := IsogenyEstimate.X.boundedRelation_of_rational_count IsogenyEstimate.E.elimination_count_rational

end IsogenyEstimate.X
