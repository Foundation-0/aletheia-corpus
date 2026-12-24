/- Reading edition
Combines many structural hypotheses about Lie subalgebras, period domains, Galois actions
and torsion levels to derive the existence of a mod p span witness statement.
-/

import P.PureShimura.G.GaloisLevelSubringsOfIntegerMatrices
import P.PureShimura.L.LadicLieAlgebraTorsionBoundStatements

set_option autoImplicit false
namespace PureShimura2.HasPermutationExpansion
open Siegel2
theorem span_bounded_elements_eq_top (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (minLie : MinimalLieDomainProperties) (hBlock5 : BlockLieProducts) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) (defectIdeal : LatticeIndexBound)
    (base : Siegel2.ThetaBaseExistence) (a1 : NormalizedThetaGaloisExistence) (hBaseAux9 : Siegel2.torsionLevelFromThreeBounds) (hThetaAux24 : ThetaAndLieBounds.ThetaStandardAndRational) (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (f1 : ThetaMatrixArithmetic.pairedRowProduct) : BinaryPolynomial2.ModPSpanWitness :=
  projector_eq_frame_formula l1 routing_lower_bound locUnif overflow_le_bucket_capacity energyBounds minLie hBlock5 map_arithmeticAction2 defectIdeal base a1 hBaseAux9 hThetaAux24 c2 f1
end PureShimura2.HasPermutationExpansion
