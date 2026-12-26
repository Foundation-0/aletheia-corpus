/- Reading edition
States that analytic frame coordinates, together with two further auxiliary hypotheses,
imply a corresponding bounded-field consequence for the uniform points framework.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.AdditionalResults.U.UniformDenominatorClearing
import P.UniformPoints.C.ComputableSpanPowerExponent

set_option autoImplicit false
namespace UniformPoints2.LangFieldBounds
theorem sections_in_bounded_span (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (eta : UniformBounds2.derivationPreservationEtaleAdjoin) : UniformPoints2.sectionsInBoundedSpan := by
  refine ⟨_, diagonal_exponent_computable, fun σ N a m b => ?_⟩
  intro k K _ _ _ _ _ κ _ _ y D f ξ p q r
  obtain ⟨d, d0, h⟩ := UniformBounds2.AdaptedBasisValuations.exists_uniform_denominator2 hDualDerivations hAdaptedBasisProps f eta (N := N) (B := σ) (m := m) (a := 2 * N * m) rfl rfl ξ p q r
  exact ⟨d, d0, fun g u => span_pow_le_diagonal_span_pow _ a b (h g u)⟩
end UniformPoints2.LangFieldBounds
