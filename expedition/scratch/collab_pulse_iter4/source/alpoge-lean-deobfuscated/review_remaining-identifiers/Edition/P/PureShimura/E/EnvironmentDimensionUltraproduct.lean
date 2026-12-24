/- Reading edition
Defines the statement that, for all large primes and every environment, the admissible
chart family satisfies the dimension ultraproduct property.
-/

import P.PureShimura.D.DataDimensionUltraproduct
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.U.UniformLargePrimeQuantifiers
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
namespace PureShimura2.FrobeniusChartsAndTransfer
def DimensionUltraproductEnv : Prop := LatticeModel.forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => normProduct.DimensionUltraproduct e.𝒜
end PureShimura2.FrobeniusChartsAndTransfer
