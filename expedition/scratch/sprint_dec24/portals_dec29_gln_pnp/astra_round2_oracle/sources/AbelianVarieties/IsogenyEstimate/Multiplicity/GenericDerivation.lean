import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.CountRational
import AbelianVarieties.IsogenyEstimate.Multiplicity.GenericDerivationReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M

theorem M4_holds : IsogenyEstimate.M.M4 := IsogenyEstimate.M.M4_of_E4a IsogenyEstimate.E.elimination_count_rational

end IsogenyEstimate.M
