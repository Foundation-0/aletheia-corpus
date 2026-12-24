/- Reading edition
Establishes an auxiliary bounded property at the iterated scale via a scale built from the
growth function and definable equivalence extension.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds
open PureShimura2 PureShimura2.Datum2 K K.P
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)

theorem auxiliaryBound_scale {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : DefinableBasicSetsAtPeriodPoints (hxPolar F) := by
  intro D R b h l
  have := equivalenceExtension.scaleOfGrowthBound everyAtom.real_equivalence_extension g h.1
  have : DomainSizeBound (scaleOfGrowthBound g h.1) D 0 := ⟨h⟩
  have k : (scaleOfGrowthBound g h.1).affineLineGrading 95 ≤ b := iterate_le_of_scale_le g l
  refine ⟨predicate_bound_mono (predicate_bound_of_prod_unit (scaleOfGrowthBound g h.1) 95) k, predicate_bound_mono (predicate_bound_of_prod_unit (scaleOfGrowthBound g h.1) 95) k, predicate_bound_mono (predicate_bound_of_prod_unit (scaleOfGrowthBound g h.1) 95) k,
    predicate_bound_mono (predicate_bound_of_prod_unit (scaleOfGrowthBound g h.1) 95) k, predicate_bound_mono (predicate_bound_of_prod_unit (scaleOfGrowthBound g h.1) 95) k, predicate_bound_mono (predicate_bound_of_prod_unit (scaleOfGrowthBound g h.1) 95) k, predicate_bound_mono (predicate_bound_of_prod_unit (scaleOfGrowthBound g h.1) 95) k⟩

end PureShimuraBounds2.ValuationMatrixBounds
