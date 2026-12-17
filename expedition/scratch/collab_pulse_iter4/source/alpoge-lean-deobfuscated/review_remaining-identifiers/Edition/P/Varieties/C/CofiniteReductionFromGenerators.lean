/- Reading edition
Derives cofinite reduction from the generator laws by choosing a dominant cubic element
for the saturated generated ideal.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
import P.Varieties.H.HomogeneousSaturationByGenericForm
set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties2
theorem cofinite_reduction_of_generators : GeneratorLaws → LinearFormNonZeroDivisor := fun gb N E J _ _ _ G d hd => by
  obtain ⟨e, he⟩ := HomogeneousSaturation.exists_degree_mem_of_saturation (I := gen G) (S := hom_isSaturated (gen G)) (fun _ h => h) ((gb N E J G).2.1 d hd).1
  obtain ⟨l, hl⟩ := HomogeneousSaturation.exists_linear_nonzerodivisor_of_saturated (S := hom_isSaturated (gen G)) fun f h i => by
    obtain ⟨u, hu⟩ := h i i
    exact ⟨u + 1, by rwa [pow_succ, mul_assoc]⟩
  exact ⟨l, e, fun k hk f hf h => he k hk f (hl f fun _ => ⟨0, by simpa using h⟩) hf⟩
end ProjectiveVarieties2
