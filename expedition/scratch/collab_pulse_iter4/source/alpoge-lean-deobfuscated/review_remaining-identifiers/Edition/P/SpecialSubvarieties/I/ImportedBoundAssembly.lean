/- Reading edition
Instantiates the uniform explicit bound and the mixed effective bound using the core
record and the imported Zilber–Pink input.
-/

import P.AdditionalResults.O.OptimalSubvarietyStructure
import P.SpecialSubvarieties.C.CoreAssemblyOfBounds

set_option autoImplicit false
namespace GrowthBounds.Y

theorem uniform_coordinate_bounds : Uniform3 := uniform_of_explicit_tower_bounds smul_up_eq_self ZilberPinkAssembly3.importedMixedShimuraZilberPink (ZilberPinkAssembly3.atypical_reduction ⟨⟩) GrowthBounds.uniform_coordinate_bounds
theorem importedMixedShimuraEffectiveBound (good : unipotentGrowth) (e : GrowthBounds.CombinedExplicitBoundsForm) : CombinedExplicitBoundsForm := combine_explicit_coordinate_bounds smul_up_eq_self ZilberPinkAssembly3.importedMixedShimuraZilberPink good e

end GrowthBounds.Y
