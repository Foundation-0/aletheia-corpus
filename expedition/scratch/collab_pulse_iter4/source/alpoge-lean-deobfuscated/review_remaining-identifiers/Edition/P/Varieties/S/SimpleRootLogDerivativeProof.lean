/- Reading edition
Proves the simple root logarithmic derivative statement by applying a previously
established lemma to the given residue data and nonvanishing Jacobian.
-/

import P.Varieties.I.IntegralOrbitIngredientList
import P.Varieties.L.LineSubstitutionAndJacobianUniqueness

set_option autoImplicit false

namespace ProjectiveVarieties2.W

theorem jacobianPrimitive_of_imports : DirectionsIncluded → SmoothHypersurfaces2.Vojta.ArithmeticComputability2 → JacobianPrimitiveElement := by
  intro _ _ N c D K L _ _ _ _ O ξ κ I t x χ hI hom hFormulaForall int evalHom hChiSpec hChiBound sep
  exact IntegralResidueLifting.exists_pderiv_eq_smul_linear_coeffs N c D K L O ξ κ I t _ IsLocalRing.residue_surjective x (Set.image_eq_range ξ _) χ hI hom hFormulaForall int evalHom hChiSpec hChiBound sep

end ProjectiveVarieties2.W
