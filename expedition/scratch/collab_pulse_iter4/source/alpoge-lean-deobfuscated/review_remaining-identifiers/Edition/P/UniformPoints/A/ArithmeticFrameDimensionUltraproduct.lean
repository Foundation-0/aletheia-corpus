/- Reading edition
Combines irreducible ideal facts with analytic frame coordinates to establish the
dimension ultraproduct transfer statement for arithmetic frames.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.AdditionalResults.P.PureTranscendentalGeneralTypeDescent
import P.UniformPoints.V.ValuationAndEvaluationLemmas
set_option autoImplicit false

open MvPolynomial DerivationHeights.Frame2.J

namespace UniformPoints2.ArithmeticFrameBounds

theorem up (irreducible_ideal_facts_proof : UniformPoints2.irreducibleIdealFacts) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformPoints2.DimensionUltraproduct := by
  rintro k F L _ _ _ _ _ _ _ _ K _ _ j cl ⟨hj, hTotalDegLe⟩ σ _ _ u m f ⟨η, q, χ, A, B, i, D, top, coordForm, ir, e1, e2, hDualPairing, hAlgProjection, hCentralizer, hTwistedBlockNe⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have top' := ValuationEvaluationLemmas.top (F := F) j η top hj
  obtain ⟨D', hDerivSpec, -⟩ := (hDualDerivations F L (IntermediateField.fg_def.2 ⟨_, Set.finite_range (j ∘ η), top'⟩) σ (j ∘ η ∘ some)
    (UniformBounds2.ValuationDescent2.vertexProduct hj hTotalDegLe coordForm.tb)).1
  have J : map_log_jacobian_det D' (j ∘ u) = j (map_log_jacobian_det D u) := by
    rw [map_log_jacobian_det, map_log_jacobian_det, AlgHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun a b => UniformBounds2.ValuationDescent2.composeLeft j coordForm.tb coordForm.dual hDerivSpec.dual a (u b))
  have ev := ValuationEvaluationLemmas.ev (F := F) j η q
  refine ⟨j ∘ η, algebraMap k F ∘ q, map (algebraMap k F) χ, map (algebraMap k F) A, map (algebraMap k F) B, i, D', top', hDerivSpec,
    ((irreducible_ideal_facts_proof k F (Option σ)).1 cl χ).2 ir, by rw [(ev χ).1, e1, map_zero], by rw [(ev χ).2, e2, map_zero], ?_, ?_, ?_, ?_⟩
  · rw [pderiv_map, (ev _).2]
    exact (_root_.map_ne_zero _).2 hDualPairing
  · rw [(ev _).2]
    exact (_root_.map_ne_zero _).2 hAlgProjection
  · rw [Function.comp_apply, hCentralizer, map_zero]
  · rw [(ev _).1, (ev _).1, hTwistedBlockNe, J, map_mul, map_mul, map_mul, map_pow, Function.comp_apply]

end UniformPoints2.ArithmeticFrameBounds
