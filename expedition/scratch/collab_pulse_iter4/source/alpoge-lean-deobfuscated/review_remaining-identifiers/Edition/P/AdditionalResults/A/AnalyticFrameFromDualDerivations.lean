/- Reading edition
Constructs analytic frame coordinates by taking dual derivations for a transcendence basis
and showing uniqueness of derivations determined by values on the basis.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.J.JacobiansOverTranscendenceBases
set_option autoImplicit false

namespace UniformBounds2.AdaptedBasisValuations

theorem analytic_frame_coordinates : UniformBounds2.DualDerivationsAndJacobianChange := by
  intro k K _ _ _ _ fg σ _ _ z tb
  obtain ⟨D, du⟩ := exists_dual_derivations9 tb
  exact ⟨⟨D, ⟨fg, tb, du⟩, fun D' h => funext fun a => derivation_ext_of_transcendenceBasis tb fun b => (h.dual a b).trans (du a b).symm⟩,
    fun z' E h => ⟨jacobian_ne_zero2 tb h.dual, fun D' h' u => jacobian_eq_mul_jacobian_dual tb h'.dual E u⟩⟩

end UniformBounds2.AdaptedBasisValuations
