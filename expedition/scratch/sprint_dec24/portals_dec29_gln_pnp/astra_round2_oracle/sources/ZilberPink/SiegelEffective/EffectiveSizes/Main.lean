import ZilberPink.SiegelEffective.EffectiveSizes.IntegralProjector
import ZilberPink.SiegelEffective.EffectiveSizes.HalfLines
import ZilberPink.SiegelEffective.EffectiveSizes.Ideals
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
import ZilberPink.Siegel.WeaklySpecial.TraceProjector

set_option autoImplicit false
namespace SiegelZilberPink

theorem effectiveProjectorSizeBound_holds : SiegelEffective.EffectiveProjectorSizeBound := effectiveProjectorSizeBound_of L1_holds L5_holds
theorem part1n : S1n ∧ S2n ∧ S4n ∧ S5n ∧ A1n ∧ EffectiveIdealBound ∧ SiegelEffective.EffectiveProjectorSizeBound :=
  ⟨inverse_bound_of_comparable_diagonal, annihilated_vector_bound_small_weights, siegel_quadratic_form_comparable_of_reduced, integral_matrix_bound_weighted_form, halfLine_into_cusp_reduced_effective, effectiveIdealBound_holds L1_holds L3_holds L5_holds, effectiveProjectorSizeBound_holds⟩

end SiegelZilberPink
