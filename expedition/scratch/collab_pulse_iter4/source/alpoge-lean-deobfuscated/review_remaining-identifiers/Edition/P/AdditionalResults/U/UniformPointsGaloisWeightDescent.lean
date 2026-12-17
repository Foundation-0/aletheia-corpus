/- Reading edition
Combines analytic frame coordinates, a valuation-uniformizer dichotomy,
transcendence-basis frame properties, multiplicative valuation-height bounds, and a
Jacobian or power-ratio basis hypothesis to deduce a uniform-points Galois weight descent
statement.
-/

import P.UniformPoints.G.GaloisDescentOfSectionDegreeBounds
import P.UniformPoints.R.RamificationAndValuationBounds
set_option autoImplicit false

theorem UniformPoints2.RamificationComparison.P.mul (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hFramework2 : UniformBounds2.jacobianBoundOrAdaptedBasis) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hLocalJacobianBound : UniformBounds2.localJacobianBoundProperties) (size2 : UniformBounds2.JacobianOrPowerRatioBasis) : UniformPoints2.P.GaloisWeightDescent := by
  intro k K N _ _ _ _ _ _ _ _ hFg σ _ _ z D f
  exact UniformPoints2.RamificationComparison.P.reduction_main hDualDerivations hFramework2 hAdaptedBasisProps hLocalJacobianBound size2 f
