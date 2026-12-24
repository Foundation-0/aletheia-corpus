/- Reading edition
Proves that products of weighted sections lie in the component of summed degree and
combines section properties with valuation estimates to establish graded span growth.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.G.GradedPowerSpansAndDimensionGrowth
import P.UniformPoints.W.WeightedControlAndCommonDenominators
set_option autoImplicit false

namespace UniformPoints2.GradedSectionGrowth.C
open UniformPoints2.C

theorem weighted_sections_mul_le (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (control_assignment_properties_proof : UniformBounds2.ControlAssignmentProperties) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ]
    [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : UniformBounds2.TranscendenceBasisWithDualDerivations z D) (μ : ValuationSubring K → ℕ) (a b : ℕ) :
    weightedSections D μ a * weightedSections D μ b ≤ weightedSections D μ (a + b) :=
  have r := fun m => ((weighted_section_properties k K f.fg σ z D f).1 μ m).1
  Submodule.mul_le.2 fun _ p _ q => (r _ _).2 (by simpa only [mul_one] using control_mul control_assignment_properties_proof f ((r _ _).1 p) ((r _ _).1 q))

theorem section_growth_of_weighted_section_properties (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (level2 : UniformBounds2.uniformGeneralTypeBound) (control_assignment_properties_proof : UniformBounds2.ControlAssignmentProperties) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hJacobian7 : UniformBounds2.localJacobianBoundProperties) : UniformPoints2.C.GradedSpanGrowth := by
  rintro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top f' μ l hLevel ⟨relativeMass, u, g, tb, n, hg⟩
  have r := (weighted_section_properties k K f.fg σ z D f).1 μ
  have h := low fun a m => ((r l).1 _).1 (hg a m)
  obtain ⟨c, c0, hc⟩ := exists_nonzero_control_one_of_inv_ht control_assignment_properties_proof f hDualDerivations hJacobian7 tb n h
  obtain ⟨S, hS⟩ := f.fg
  obtain ⟨d, d0, L, hd⟩ := den control_assignment_properties_proof f level2 tb n h (Subtype.val : S → K)
  exact ⟨fun c c' => ⟨fg_truncated_power_span (fun a => (r a).2.1 hLevel) c, hCoordNeZero (weighted_sections_mul_le weighted_section_properties control_assignment_properties_proof f μ) c c'⟩, exists_generating_span_with_finrank_growth (weighted_sections_mul_le weighted_section_properties control_assignment_properties_proof f μ) (((r 0).1 _).2 hStepAux5)
    (fun a => (r a).2.1 hLevel) (translateWitt f.tb f'.tb.1) top relativeMass tb.1 n c0 d0 hg (((r _).1 _).2 hc) hS fun a m =>
      ((r _).1 _).2 (hd a (m.imp_right fun q => ⟨⟨a, q⟩, rfl⟩))⟩

end UniformPoints2.GradedSectionGrowth.C
