/- Reading edition
Derives the explicit atypical cover, combined explicit bounds and the two-variety
statement from the mixed effective bound, the imported Zilber–Pink input and earlier
assembled lemmas.
-/

import P.SpecialSubvarieties.E.ExplicitCoordinateBoundsAssembly
import P.SpecialSubvarieties.I.ImportedBoundAssembly
import P.AdditionalResults.D.DimensionAndDefectLemmas

set_option autoImplicit false
namespace GrowthBounds.ExplicitBoundsAndTwoVarietyInputs
open Siegel2 ZilberPinkAssembly3

theorem importedMixedShimuraEffectiveBound : GrowthBounds.CombinedExplicitBoundsForm := GrowthBounds.importedMixedShimuraEffectiveBound
theorem explicit_atypical_cover_proof : X.ExplicitAtypicalCover := X.few_optimal_of_combined importedMixedShimuraZilberPink GrowthBounds.importedMixedShimuraEffectiveBound
theorem combined_explicit_bounds_proof : Y.CombinedExplicitBoundsForm := Y.importedMixedShimuraEffectiveBound growth_at_twentieth_iterate GrowthBounds.importedMixedShimuraEffectiveBound
theorem twoVarietyResultProof : Y.MinimalSpecialSetComplexityBound :=
  Y.two_variety_result_of_hypotheses smul_up_eq_self J.mem_admissible_iff growth_at_twentieth_iterate explicit_projection_entry_bound (ThetaAndLieBounds.tower_bound_from_frame J.dyadic_theta_frame lie_congruence_divisibility) (combined_hypotheses.eqn (uniform_height_key_assembly ⟨⟩) combined_hypotheses.cut) J.htBound6
    (ThetaAndLieBounds.explicit_bound_from_frame J.dyadic_theta_frame)

end GrowthBounds.ExplicitBoundsAndTwoVarietyInputs
