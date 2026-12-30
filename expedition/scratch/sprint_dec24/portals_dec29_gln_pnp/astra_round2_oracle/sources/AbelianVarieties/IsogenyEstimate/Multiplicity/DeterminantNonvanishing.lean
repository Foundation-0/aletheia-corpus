import Mathlib
import AbelianVarieties.IsogenyEstimate.Multiplicity.Global
import AbelianVarieties.IsogenyEstimate.Multiplicity.NoRiccatiSolution

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M

theorem M3_holds : IsogenyEstimate.M.M3 := IsogenyEstimate.M.NoRiccatiSolution.m3_of_m2 IsogenyEstimate.M.M2_holds

end IsogenyEstimate.M
