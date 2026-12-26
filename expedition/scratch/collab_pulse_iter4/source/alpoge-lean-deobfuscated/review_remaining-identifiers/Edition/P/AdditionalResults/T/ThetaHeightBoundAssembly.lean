/- Reading edition
Derives the theta height bound for a generating set from analytic frame coordinates, using
a transcendence basis obtained from equal transcendence degree.
-/

import P.AdditionalResults.S.SubfieldDescentAndFinitenessPipeline
import P.AdditionalResults.P.PureTranscendentalGeneralTypeDescent
import P.AdditionalResults.T.TraceDualIntegralityCriteria
set_option autoImplicit false
namespace UniformBounds2.TraceIntegrality
theorem den (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformBounds2.TaggedElementsDescend := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fr σ ι _ _ _ z D x m c g fg coordF hCoord
  have t := isTranscendenceBasis_of_trdeg_eq j coordF.tb fr.2
  obtain ⟨D₀, d0, -⟩ := (hDualDerivations k K fg σ z t).1
  refine mem_span_range_of_mem_derivation_stable_dvr j t fg coordF.tb coordF.fg fr.1 g fun O o a b hOSpec => ?_
  obtain ⟨u, hu, e⟩ := hCoord O ⟨o, a⟩
  have h1 : ht (j ∘ x) O ≤ 1 := max_le le_rfl (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b (x i)))
  have h2 : O.valuation (DerivationHeights.Frame2.J.map_log_jacobian_det D u) ≤ 1 := valuation_det_le_one2 O _ fun p q => hOSpec (D p) (fun y => ⟨_, (UniformBounds2.ValuationDescent2.composeLeft j t d0.dual coordF.dual p y).symm⟩) _ (hu q)
  exact (O.valuation_le_one_iff _).1 (e.trans (mul_le_one' (pow_le_one' h1 c) (pow_le_one' h2 m)))
end UniformBounds2.TraceIntegrality
