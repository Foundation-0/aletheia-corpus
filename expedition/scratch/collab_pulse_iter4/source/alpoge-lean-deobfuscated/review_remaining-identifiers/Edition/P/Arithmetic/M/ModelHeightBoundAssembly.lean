/- Reading edition
Combines two auxiliary results to establish the model-based height estimate used in
deriving the source Siegel statement.
-/

import P.Arithmetic.I.IntegralParameterHeightSupplement
import P.Arithmetic.S.ShiftedIntegralModelConstruction
import P.Arithmetic.A.AuxiliaryPolynomialModPrimeAssembly

namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds

theorem s_integral_point_height_bound : SIntegralPointHeightBound :=
    base_supplement_of_model_and_aux shifted_integral_model_exists aux_polynomial_mod_p

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
