/- Reading edition
Records that finite separable extensions of Laurent series over an algebraically closed
field are again isomorphic to Laurent series, compatibly with the base and with
integrality.
-/

import P.PureShimura.E.EtaleModPChartsAndFrobeniusStructures
import P.PureShimura.F.FiniteExtensionsOfLaurentSeriesFields
set_option autoImplicit false
namespace PureShimura2.FrobeniusChartsAndTransfer.ramanujanIdentities
theorem exists_laurent_lift : LaurentSeriesExtensionTrivial := fun _ K _ _ _ _ _ _ => separable_ext_laurentSeries_equiv K
end PureShimura2.FrobeniusChartsAndTransfer.ramanujanIdentities
