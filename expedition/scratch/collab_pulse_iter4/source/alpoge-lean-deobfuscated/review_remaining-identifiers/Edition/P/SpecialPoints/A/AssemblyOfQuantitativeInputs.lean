/- Reading edition
Collects the hypotheses needed for point counting into one class and combines intermediate
statements, such as finite index classification, to derive bounded model and constant
statements.
-/

import P.SpecialPoints.B.BoundedGeneratorFieldDegreeStatement
import P.SpecialPoints.E.ExplicitConstantsForDescentStatements
import P.SpecialPoints.B.BoundedMatrixModelsFromFiniteIndex
import P.PureShimura.B.BoundedAlgebraicLinearKernels
import P.SpecialPoints.B.BoundedIntegerPairingsOnFiniteSets
import P.SpecialPoints.P.PadicReductionAndCountingStatements
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.PureShimura.H.HeightBoundStatementInterfaces
import P.PureShimura.E.EffectiveAlgebraicGroupBounds
import P.PureShimura.E.EffectiveChebotarevStatement

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
namespace PureShimuraBounds2.QuantitativeReduction
open PureShimura2 PureShimura2.LatticeModel PureShimura2.TangentSymplecticCorrespondence PureShimuraBounds2.Y
variable [TenVarPoly]
class PointCountHypotheses : Prop where
  env : ∀ S, EnvironmentExistsForPlace S
  joint_consequence_of_inputs : ∀ S, GeometricPointStabilizers.SmallBoundaryBoundQuantified S
  uniform_bound_of_inputs : GeometricPointStabilizers.RestrictedStabilizerBoundQuantified
  ch : E.EffectiveChebotarevFrobenius
  hd : ProjectiveDescentBound
  embedding6 : frameSeriesHeightStmt
  gen : boundedGeneratorFieldStatement
  hb : ∀ S, PolynomialHeightBound3 S
  cn : PadicQuantitativeReduction.SmallPointGapAndCounting
  hbMem : PadicQuantitativeReduction.ReductionFromSubgroupCounting
  ce : PadicQuantitativeReduction.DeltaBoundFromSubgroupCounting
namespace QuantitativeInputReductions
theorem conjugator_height_bound (o : TangentSymplecticCorrespondence.SupportEquationsHeightBound) : definingEquationHeightStmt := fun s a => bracket2 9 (o s a) fun R b h => AuxiliaryHypothesis.slot_parameter_bound_holds s R b h a
theorem exists_integral_conjugate (o : TangentSymplecticCorrespondence.CartanConjugacy) : rationalGeneratorsStmt := fun s => pair_bound_of_step 15 (o s) fun _ b h =>
  let ⟨c, a, r, d, e⟩ := PolynomialValueDescent.embedding_constants_bound (PolynomialValueDescent.presentedSubmodule K.everyAtom.complex_fiber_witnesses K.everyAtom.affineHeight2 reindexRat) s b (s.hH.2.1 ▸ h); ⟨c, a, r, Setup6.up d, e⟩
theorem series_coeff_height_bound (_ : TangentSymplecticCorrespondence.AlgebraicSeriesCoeffHeightBound) : algebraicSeriesHeightStmt := fun d J => ⟨(2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1), PolynomialValueDescent.series_coeff_constant_witness d J⟩
theorem bad_prime_product_bound (_ : TangentSymplecticCorrespondence.BoundedBadPrimeProduct) : numberFieldReductionStmt := fun n => ⟨n * n + n + 4 + (2 * (n + 2) + 3), PolynomialValueDescent.height_constant_witness n⟩
theorem hkLe3 (o : Wiring2) : EffectiveAutomorphismFiniteIndex := fun n l H σ => bracket2 9 (o n l H σ) fun R b h => BoundedMatrixModels.bounded_models_of_finite_index o n l H σ R b h.2.2
theorem doubleLowerThreshold (idealUnit : hasTranslationInvariantSize.FixingEndomorphismProperties) : ThetaBoundForTorusVectors := fun D => .intro (quadraticDimensionBound D.n (∑ i, ∑ j, ∑ k, (D.L.c k i j).natAbs))
  (b := by unfold quadraticDimensionBound hCompat7 hE5 Params.K; infer_instance) (QuantitativeReduction.doubleLowerThreshold idealUnit D fun i => Finset.single_le_sum
    (f := fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
end QuantitativeInputReductions
end PureShimuraBounds2.QuantitativeReduction
