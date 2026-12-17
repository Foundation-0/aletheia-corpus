/- Reading edition
Bounds an auxiliary expression by an Ackermann iterate and combines valuation hypotheses
to place scaled sections in a bounded power of the coordinate span.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.AdditionalResults.U.UniformDenominatorClearing
import P.UniformPoints.C.ComputableSpanPowerExponent

set_option autoImplicit false
namespace UniformPoints2.UniformBoundReduction.W
open UniformPoints2.W UniformPoints2.LangFieldBounds
theorem diagonal_parameter_le_ack (s : ℕ) : langFieldDegreeBound s s s ≤ E (100 ^ 1) s := by
  unfold langFieldDegreeBound
  exact Control.mono (j := 14) (.add (.mul (.add (.mul .pairSub (.add (.add (.mul (.mul .pairSub .pairSub) (.mul (.mul .discriminant_estimates_le_bound .pairSub) .pairSub))
    (.mul (.succ_of_scale_by_q (.mul (.mul .pairSub (.mul .pairSub (.add .pairSub .pairSub))) .pairSub)) .pairSub)) (.mul .pairSub .pairSub))) (.mul .pairSub (.mul .pairSub (.add .pairSub .pairSub)))) .pairSub) (.mul (.succ_of_scale_by_q .pairSub) .pairSub))
theorem bounded_common_section_denominator (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (eta : UniformBounds2.derivationPreservationEtaleAdjoin) : UniformPoints2.W.sectionsInBoundedSpan := by
  refine ⟨fun s => langFieldDegreeBound s s s, diagonal_parameter_le_ack, fun σ N a m b => ?_⟩
  intro k K _ _ _ _ _ κ _ _ y D f ξ p q r
  obtain ⟨d, d0, h⟩ := UniformBounds2.AdaptedBasisValuations.exists_uniform_denominator2 hDualDerivations hAdaptedBasisProps f eta (N := N) (B := σ) (m := m) (a := 2 * N * m) rfl rfl ξ p q r
  exact ⟨d, d0, fun g u => span_pow_le_diagonal_span_pow _ a b (h g u)⟩
end UniformPoints2.UniformBoundReduction.W
