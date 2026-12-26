/- Reading edition
Combines the required reduction and valuation results to establish localized étale lift
bounds and enlarges them to iterated growth bounds.
-/

import P.SpecialPoints.V.ValuationComplexityForLocalizedLifts
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.PureShimura.R.RootSubalgebraSemisimpleEquality

set_option autoImplicit false
namespace PureShimuraBounds2.LocalizedEtaleBounds

theorem jacobson_etale_lifts_under_localization_at_A100 : BoundedValuationDuality (A 100) := hLocNe PureShimura2.BinaryPolynomial2.pointAtSix.intermediate_subalgebra_eq_isKilling K.everyAtom.uniform_valuation_exponent K.everyAtom.valuation_equivalence_extension
theorem localized_etale_lifts_of_growth {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : BoundedValuationDuality (hxPolar F) := jacobson_etale_lifts_under_localization_at_A100.mono (K.aLeM g (n := 99) (by omega))

end PureShimuraBounds2.LocalizedEtaleBounds
