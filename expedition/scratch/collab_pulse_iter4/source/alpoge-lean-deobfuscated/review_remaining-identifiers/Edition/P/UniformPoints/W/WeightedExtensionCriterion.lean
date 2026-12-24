/- Reading edition
Combines valuation structure, adapted basis estimates, and graded submodule properties to
obtain weighted bounds for elements transported to a field extension.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.AdditionalResults.L.LowerComparisonBaseChange
import P.UniformPoints.V.ValuationBoundsUnderFieldExtension
set_option autoImplicit false

namespace UniformPoints2.ValuationSeparation.C
open UniformBounds2

theorem hComparison5 (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hJacobianOrBasis : UniformBounds2.jacobianBoundOrAdaptedBasis) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hLocalJacobian2 : UniformBounds2.localJacobianBoundProperties) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) : UniformPoints2.C.LiftScaledLocalBounds := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f _ F w hwSpec
  have hIntegralOrDvr : ∀ O : ValuationSubring M, IsDiscreteValuationRingOver k O → (∀ a, algebraMap K M a ∈ O) ∨ IsDiscreteValuationRing (O.comap (algebraMap K M)) := fun O d =>
    have _ := d.1
    UniformBounds2.LowerComparisonBaseChange.map_mem_or_isDVR_comap (algebraMap K M) O
  refine ⟨fun g h O d n ϖ p => ?_, fun ι κ _ b g m m0 hmBound _ hg O d j o => ?_⟩
  · have e : w ⌈/⌉ w = 1 := le_antisymm ((ceilDiv_le_iff_le_mul hwSpec).2 (mul_one w).ge) (Nat.pos_of_ne_zero fun t => hwSpec.not_ge ((ceilDiv_le_iff_le_mul hwSpec).1 t.le))
    show HasLogJacobianValuationBound E O w (_ * ϖ ^ (w - w ⌈/⌉ w)) 1
    rw [e]
    exact ((height_conductor_bound_inv_square_pow f F hDualDerivations hJacobianOrBasis hAdaptedBasisProps hLocalJacobian2 d (hIntegralOrDvr O d) hwSpec hwSpec (h _)).1 ϖ p).2 n
  · obtain ⟨a, c⟩ := height_conductor_bound_inv_square_pow f F hDualDerivations hJacobianOrBasis hAdaptedBasisProps hLocalJacobian2 d (hIntegralOrDvr O d) m0 (μ := UniformPoints2.C.hMeasB D w b (O.comap (algebraMap K M))) (lt_max_of_lt_left one_pos)
      ((((weighted_section_properties k K f.fg σ z D f).1 _ m).1 _).1 (hg j) _)
    refine ⟨fun ϖ p => ?_, c ι b w hwSpec hmBound (fun r hrLe h => max_le hrLe (Nat.sInf_le ⟨hrLe, h⟩)) o⟩
    show HasLogJacobianValuationBound E O m (_ * ϖ ^ (m - m ⌈/⌉ 0)) 1
    rw [ceilDiv_zero]
    exact (a ϖ p).1
end UniformPoints2.ValuationSeparation.C
