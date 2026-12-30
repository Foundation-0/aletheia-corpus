import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.Derivations
import AbelianVarieties.IsogenyEstimate.Multiplicity.VectorExistence
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.ShearTransformation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M

theorem derivationCoordMemFrac_holds : IsogenyEstimate.M.DerivationCoordMemFrac := IsogenyEstimate.M.derivationCoordMemFrac_of_E6b IsogenyEstimate.E.E6b_holds

end IsogenyEstimate.M

namespace IsogenyEstimate.X

theorem X0c_holds : IsogenyEstimate.X.X0c := IsogenyEstimate.X.X0c_of_E6a IsogenyEstimate.E.E6a_holds

end IsogenyEstimate.X
