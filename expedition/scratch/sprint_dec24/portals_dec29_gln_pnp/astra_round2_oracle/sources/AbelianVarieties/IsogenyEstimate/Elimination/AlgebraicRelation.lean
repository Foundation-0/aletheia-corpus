import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.CountInteger
import AbelianVarieties.IsogenyEstimate.Elimination.RelationFromCount
import AbelianVarieties.IsogenyEstimate.Elimination.RelationAtGenericPoint
import AbelianVarieties.IsogenyEstimate.Elimination.VanishAtGeneric
import AbelianVarieties.IsogenyEstimate.Elimination.Derivations
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.RelationBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E

theorem E5a_holds : IsogenyEstimate.E.E5a := IsogenyEstimate.E.E5a_of_E4b IsogenyEstimate.E.elimination_count_integer
theorem E5b_holds : IsogenyEstimate.E.E5b := IsogenyEstimate.E.E5b_of_E5a E5a_holds
theorem E5c_holds : IsogenyEstimate.E.E5c := IsogenyEstimate.E.E5c_of_E5b E5b_holds
theorem E5d_holds : IsogenyEstimate.E.E5d := IsogenyEstimate.E.E5d_of_E5b E5b_holds
theorem E6d_holds : IsogenyEstimate.E.E6d := IsogenyEstimate.E.E6d_of_E5c E5c_holds
theorem E6e_holds : IsogenyEstimate.E.E6e := IsogenyEstimate.E.E6e_of_E5a E5a_holds

end IsogenyEstimate.E

namespace IsogenyEstimate.X

theorem X0a_holds : IsogenyEstimate.X.X0a := IsogenyEstimate.X.X0a_of_E5b IsogenyEstimate.E.E5b_holds

end IsogenyEstimate.X
