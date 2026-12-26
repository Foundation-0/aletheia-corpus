/- Reading edition
Combines the established Witt coefficient, derivative, nonvanishing, and weighted relation
results to obtain the auxiliary polynomial statement modulo sufficiently large primes.
-/

import P.Arithmetic.B.BoundedAuxiliaryPairAssembly
import P.Arithmetic.W.WittHomogenizationCoefficientMaps
import P.Arithmetic.W.WittCorrectionAuxiliaryData
import P.Arithmetic.W.WeightedWittDerivativeEvaluation
import P.Arithmetic.H.HomogenizedAuxiliaryNonvanishing
import P.Arithmetic.U.UnivariateWittHomogenization
import P.Arithmetic.T.TwistedDerivationWeightedRelations
import P.Arithmetic.W.WeightedWittRelationMembership
import P.Arithmetic.W.WittRelationCoordinateEmbedding
import P.Arithmetic.W.WittAuxiliaryComponentAssembly

namespace ArithmeticCore.EffectiveDiophantineBounds

theorem aux_polynomial_mod_p : AuxPolynomialModPStatement :=
  witt_auxiliary_from_component_bounds exists_pointwise_nonvanishing_pair bounded_representatives_with_witness
      maps_integer_steps auxiliary_data_from_witt_correction witt_derivative_and_evaluation_bounds
      homogenized_auxiliary_nonvanishing weighted_homogeneous_power_decomposition
    weighted_homogeneous_relation mem_weighted_witt_relation_product witt_relation_embedding_properties

end ArithmeticCore.EffectiveDiophantineBounds
