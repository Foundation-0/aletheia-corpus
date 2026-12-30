import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.Shears
import AbelianVarieties.IsogenyEstimate.Elimination.DescendingInduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E

theorem E2_holds : IsogenyEstimate.E.E2 := IsogenyEstimate.E.E2_of_E1 IsogenyEstimate.E.E1a_holds IsogenyEstimate.E.E1b_holds

end IsogenyEstimate.E
