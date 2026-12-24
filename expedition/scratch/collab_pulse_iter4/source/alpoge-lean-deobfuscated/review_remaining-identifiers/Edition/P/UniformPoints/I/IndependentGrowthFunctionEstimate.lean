/- Reading edition
Bounds quotient denominators by s · (s · (s + 1))ˢ. The proof checks the growth bound and applies
the polynomial valuation estimate separately according as the selected coordinate vanishes or not.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.D.DimensionGrowthAndPolynomialRelations

set_option autoImplicit false
namespace UniformPoints2.GradedDimensionBounds.W
open UniformPoints2.W
theorem uniform_quotient_denominator_bound (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) : UniformPoints2.W.UniformQuotientDenominatorBound := by
  refine ⟨fun s => s * (s * (s + 1)) ^ s, fun s => Control.mono (j := 4) (.mul .pairSub (.pow (.mul .pairSub (.succ_of_scale_by_q .pairSub)) .pairSub)), fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D coordForm hs ι _ x l u b J hTransfer y _ j hInvJNonneg t mt t' mt'
  have p := UniformBounds2.ResidueFieldSpecialization.taggedIndex_inv_iff.1 hTransfer.2.2.1
  have f := fun m => (derivation_space_properties_proof k K fg σ z D coordForm m).1
  by_cases hXbZero : x b = 0
  · exact exists_poly_valuation_mul_div_le f hs hTransfer.2.2.2 (mul_ne_zero hTransfer.2.1 one_ne_zero) (p none) (fun i => by simp [y, hXbZero]) hInvJNonneg mt mt'
  · refine exists_poly_valuation_mul_div_le f hs hTransfer.2.2.2 (mul_ne_zero hTransfer.2.1 hXbZero) (p (some b)) (fun i => ?_) hInvJNonneg mt mt'
    rw [mul_assoc, mul_div_cancel₀ _ hXbZero]
    exact p (some (J i))
end UniformPoints2.GradedDimensionBounds.W
