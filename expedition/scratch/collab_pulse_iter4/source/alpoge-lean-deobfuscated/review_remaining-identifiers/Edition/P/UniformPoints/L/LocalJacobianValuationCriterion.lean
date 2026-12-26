/- Reading edition
Derives a nonzero Jacobian, a valuation criterion for the differential bound, and a
degree-dependent lower bound for polynomial evaluations in suitable coordinates.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.D.DerivationsAndPolynomialValuations

set_option autoImplicit false
namespace UniformPoints2.DifferentialValuationBounds
theorem local_jacobian_valuation_criterion (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformPoints2.chartWronskianProperties := by
  intro k K _ _ _ _ fg σ _ _ z D coordForm O y hyProp ⟨yo, D', f, hfProp⟩
  obtain ⟨n, ch⟩ := (hDualDerivations k K fg σ y f.tb).2 z D coordForm
  exact ⟨n, height_conductor_bound_iff_valuation_le yo hfProp (ch D' f), fun π un p p0 => ord2 hyProp f.dual hfProp un _ p p0 le_rfl⟩
end UniformPoints2.DifferentialValuationBounds
