/- Reading edition
Extends a transcendence basis and linear independence along the field
embedding. Constructs a base change field over the new ground field.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.T.TensorLiftsOfFieldEmbeddings

set_option autoImplicit false
namespace UniformBounds2.FieldTensorLift
theorem field_base_change_properties : UniformBounds2.BaseChangeProperties2 := by
  refine ⟨fun k F L _ _ _ _ _ _ _ _ K _ _ j fg hg fr => ?_, fun k K _ _ _ _ fg F _ _ => ?_⟩
  · obtain ⟨σ, _, z, hz⟩ := exists_finite_transcendenceBasis_of_fg fg
    have hStep := algebraicIndependent_comp_of_trdeg_eq j hz fr.1 fr.2
    exact ⟨interp hg j hz hStep fr.1, fun ι ψ h => linearIndependent_extend_scalars hg j hz hStep h, fun F' L' _ _ _ _ _ _ j' s fr' => exists_algHom_extension hg j hz hStep fr.1 j' s (algebraicIndependent_comp_of_trdeg_eq j' hz fr'.1 fr'.2)⟩
  · obtain ⟨σ, _, z, hz⟩ := exists_finite_transcendenceBasis_of_fg fg
    exact exists_base_change_field hz F
end UniformBounds2.FieldTensorLift
