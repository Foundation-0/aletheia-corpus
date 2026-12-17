/- Reading edition
Combines integer relations among logarithmic derivatives, valuation descriptions of graded
spaces, and differential bounds to establish the required graded criterion.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.L.LogDerivativesAndGradedCoefficients
set_option autoImplicit false

namespace UniformPoints2.DifferentialValuationBounds.C
theorem gauss_norm_mul (exists_integer_log_deriv_relation : UniformPoints2.C.IntegralLogDerivativeRelation) (graded_mem_iff_valuation_bounds : UniformPoints2.C.GradedSpanValuationDescription) (hComparison5 : UniformPoints2.C.LiftScaledLocalBounds) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasis5 : UniformBounds2.adaptedBasisProperties) : UniformPoints2.C.ScaledBasisOfAlgebraicSectionSpan := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E coordForm hVanishingIff evenForm μ c m0 al
  obtain ⟨𝒱, I, hVI, un, hU⟩ := graded_mem_iff_valuation_bounds k K M σ z D y E coordForm hVanishingIff evenForm μ
  have rr := (weighted_section_properties k K coordForm.fg σ z D coordForm).1 μ
  have := (hVI I (.inl rfl)).1.1
  obtain ⟨m, l, p, q, r⟩ := graded_section_bound_of_valuation_bounds (R := UniformPoints2.C.weightedSections D μ) coordForm evenForm hDualDerivations hAdaptedBasis5 (fun O h => (hVI O (.inr h)).2)
    (fun a g => ⟨fun h => ((hU a _).1 (Submodule.subset_span ⟨a, le_rfl, g, h, rfl⟩)).1, fun h => (exists_valuation_le_pow_of_inv_uniformizer un _).elim fun n w => mem_graded_piece_of_monomial_mem_span (field_setup_consequence coordForm evenForm) ((hU n _).2 ⟨h, w⟩)⟩)
    (fun w h g a => (hComparison5 k K M σ z D y E coordForm hVanishingIff evenForm w h).1 g ((rr w).2.2.1 m0 g a)) (exists_integer_log_deriv_relation k M evenForm.fg _) al
  exact ⟨m, l, (rr m).2.2.2 p q r⟩
end UniformPoints2.DifferentialValuationBounds.C
