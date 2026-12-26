/- Reading edition
Defines the statement that, for all large-prime data, the admissible chart family of each
environment satisfies the dimension ultraproduct property.
-/

import P.PureShimura.R.ReductionDataForFrobeniusAdmissibleGauges
import P.PureShimura.L.LiftToLevelThreeMultiple

set_option autoImplicit false
namespace PureShimura2.FrobeniusChartsAndTransfer
def DimensionUltraproductData : Prop := LatticeModel.forAllLargePrimeData fun e _ => normProduct.DimensionUltraproduct e.𝒜
end PureShimura2.FrobeniusChartsAndTransfer
