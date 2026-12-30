import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.States
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Shear
import AbelianVarieties.IsogenyEstimate.Elimination.Shears

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X

theorem shearTransformation_holds : ShearedStateBound := shearTransformation_of_e1b IsogenyEstimate.E.E1b_holds

theorem X0c_of_E6a (h6a : IsogenyEstimate.E.E6a) : X0c :=
  X0c_of_E1a_E1b_E6a IsogenyEstimate.E.E1a_holds IsogenyEstimate.E.E1b_holds h6a

end IsogenyEstimate.X
