/- Reading edition
Computes local map defects under pair expansion and tensoring with an identity matrix,
including the scaling factors from the number field degree.
-/

import P.NumberFields.D.DoubledCoordinateEmbeddingPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

namespace TensorPowerLemmas

variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithmeticModel2 A F} (hBAdmissible2 : ArithmeticRestrictionOfScalars (ω := ω) B) (e : Basis (DoubleIntegralBasisIndex F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem local_defect_pair_expansion (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    A.localMapDefect ℓ (pairExpansion2 e t) (doubledEmbed hBAdmissible2 e S) = 2 * A.localMapDefect ℓ (restrictScalarsMatrix ω t) (hBAdmissible2.st.e ι S) := by
  classical
  have hV : pairToSplitMatrix ω e ι * splitToPairMatrix ω e ι = 1 := pairToSplit_mul_splitToPair ω e
  have hV' : splitToPairMatrix ω e ι * pairToSplitMatrix ω e ι = 1 := splitToPair_mul_pairToSplit ω e
  have hPairSplitMul : pairToSplitMatrix ω e κ * splitToPairMatrix ω e κ = 1 := pairToSplit_mul_splitToPair ω e
  have hCastMulInv : intMatrixCast ℚ (pairToSplitMatrix ω e ι) * intMatrixCast ℚ (splitToPairMatrix ω e ι) = 1 := by
    rw [← MatrixAndDegreeTheory.intMatrixCast_mul, hV, MatrixAndDegreeTheory.intMatrixCast_one]
  have hCastInvMul : intMatrixCast ℚ (splitToPairMatrix ω e ι) * intMatrixCast ℚ (pairToSplitMatrix ω e ι) = 1 := by
    rw [← MatrixAndDegreeTheory.intMatrixCast_mul, hV', MatrixAndDegreeTheory.intMatrixCast_one]
  have hCastMulInvK : intMatrixCast ℚ (pairToSplitMatrix ω e κ) * intMatrixCast ℚ (splitToPairMatrix ω e κ) = 1 := by
    rw [← MatrixAndDegreeTheory.intMatrixCast_mul, hPairSplitMul, MatrixAndDegreeTheory.intMatrixCast_one]
  have hc := splitToPair_mul_block_expansion ω e t
  set Z := ArithmeticModel.blockSum2 (hBAdmissible2.st.e ι S) (hBAdmissible2.st.e ι S)
  have ha := ArithmeticModel.extendedLocalDefect_mul_add_rel ℓ (pairExpansion2 e t) (splitToPairMatrix ω e ι) Z
  have hb := ArithmeticModel.extendedLocalDefect_mul_add_rel ℓ (splitToPairMatrix ω e κ) (Matrix.fromBlocks (restrictScalarsMatrix ω t) 0 0 (restrictScalarsMatrix ω t)) Z
  rw [ArithmeticModel.extendedLocalDefect_of_left_inverse ℓ hV, add_zero] at ha
  rw [ArithmeticModel.extendedLocalDefect_of_left_inverse ℓ hPairSplitMul, zero_add] at hb
  have hBotEq : ArithmeticModel.infKer (splitToPairMatrix ω e κ) (ArithmeticModel.mapIntMatrix (Matrix.fromBlocks (restrictScalarsMatrix ω t) 0 0 (restrictScalarsMatrix ω t)) Z) = ⊥ := by
    rw [ArithmeticModel.infKer, SubmoduleModel.Sub.comap_bot_of_leftInverse hCastMulInvK, inf_bot_eq]
  rw [hBotEq, ArithmeticModel.lift_bot, (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, hc] at hb
  have hka : ArithmeticModel.infKer (pairExpansion2 e t) (ArithmeticModel.mapIntMatrix (splitToPairMatrix ω e ι) Z) =
      ArithmeticModel.mapIntMatrix (splitToPairMatrix ω e ι) (ArithmeticModel.infKer (pairExpansion2 e t * splitToPairMatrix ω e ι) Z) := by
    rw [ArithmeticModel.mapIntMatrix, ArithmeticModel.mapIntMatrix, SubmoduleModel.Sub.map_eq_comap_of_inverse hCastInvMul hCastMulInv, SubmoduleModel.Sub.map_eq_comap_of_inverse hCastInvMul hCastMulInv, ArithmeticModel.infKer, ArithmeticModel.infKer,
      SubmoduleModel.Sub.comap_inf2, SubmoduleModel.Sub.comap_comap2, MatrixAndDegreeTheory.intMatrixCast_mul, Matrix.mul_assoc, hCastInvMul, Matrix.mul_one]
  rw [hka, ArithmeticModel.lift_map_of_left_inverse ℓ hV, (A.pl ℓ).T.rel_eq_zero_of_le le_rfl, add_zero] at ha
  show A.localMapDefect ℓ (pairExpansion2 e t) (ArithmeticModel.mapIntMatrix (splitToPairMatrix ω e ι) Z) = _
  rw [← ha, hb, ArithmeticModel.extendedLocalDefect_blockDiagonal, two_mul]

theorem local_defect_tensor_identity (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.localMapDefect ℓ (matrixTensorIdentity (DoubleIntegralBasisIndex F) t) (doubledEmbed hBAdmissible2 e S) = 2 * finrank ℚ F * B.localMapDefect ℓ t S := by
  have h := local_defect_pair_expansion hBAdmissible2 e ℓ (intMatrixCast (𝓞 F) t) S
  rw [pair_expansion_int_cast, expansion_int_cast, ← hBAdmissible2.tau ℓ ι κ t S] at h
  rw [h, mul_assoc]

omit hBAdmissible2 e in
theorem degree_mul_defect_eq_local_defect (scale2 : IntegralBasisChange2 (ω := ω) B) (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F))
    (S : B.M.Sub ι) : (finrank ℚ F : ℝ≥0∞) * B.opDefect ℓ t S = A.localMapDefect ℓ (restrictScalarsMatrix ω t) (scale2.st.e ι S) := by
  have hp := (scale2.pow ℓ).rel (B.placeImage ℓ (S.map (toFieldMatrix t))) (B.op ℓ t (B.placeImage ℓ S))
  rw [Fintype.card_fin, scale2.pow_e_sub, scale2.e_op, scale2.pow_e_sub, scale2.st.map, FieldBounds2.restrict_scalars_integral_matrix ω scale2.b_eq] at hp
  exact hp

end TensorPowerLemmas

end ArithmeticCore.NumberFields
