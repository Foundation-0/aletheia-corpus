/- Reading edition
Proves a dichotomy between a valuation bound on the Jacobian determinant and an adapted
basis built from ratios of powers. In the second case both exponents are bounded.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.V.ValuationsOfJacobiansAndDerivations
set_option autoImplicit false

namespace UniformPoints2.JacobianValuationBounds.W

theorem log2 (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends) : UniformPoints2.W.JacobianOrPowerRatioBasis :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _ _ _ d u h => jacobian_bound_or_power_ratios hDualDerivations hAdaptedBasisProps shiftDerivation f d u h

end UniformPoints2.JacobianValuationBounds.W
