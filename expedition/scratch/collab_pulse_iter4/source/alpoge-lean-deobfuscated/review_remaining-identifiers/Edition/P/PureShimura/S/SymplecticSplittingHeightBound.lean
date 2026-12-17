/- Reading edition
Gives polynomially bounded symplectic splittings for idempotents compatible with a
nondegenerate antisymmetric rational form whose rank is even.
-/

import P.PureShimura.S.SymplecticNormsAndIntegralMatrices
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.P.PeriodMapEffectiveStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.WeightProof
open Matrix Siegel2
open SubdataAndModularForms (symplecticTrace Db AuxiliaryPolynomialExistence4 boundedSymplecticBasisChange)
variable {κ ι ν μ R R' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing R] [CommRing R'] {g g' m N N' : ℕ}
section
variable {Ψ M M' A A' E E' : Matrix κ κ R} {S T : Matrix (SymplecticIndex g) κ R} {S' T' : Matrix κ (SymplecticIndex g) R} {φ φ' : MatrixFamily g R}
variable (F : SymplecticSplitting Ψ E S S') (F' : SymplecticSplitting Ψ E' T T')
include F
include F'
end
theorem symplectic_splitting_height_bound (h : boundedSymplecticBasisChange) (m : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition m) (PureShimuraBounds2.WeightedTensor.affineLineGrading 9) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (ψ e : SquareMatrix m ℚ) g g' B, ψᵀ = -ψ → ψ.det ≠ 0 → Db B ψ → Db B ψ⁻¹ → Db B e → e * e = e →
    coordIndex5 ψ e e → e.rank = 2 * g → ∃ S S', SymplecticSplitting (g := g + g') (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) (fromBlocks e 0 0 1) S S' ∧
      Db ((B + 2) ^ c) S ∧ Db ((B + 2) ^ c) S' := (h m).imp_of_const fun c h ψ e g g' B s d b b' b'' i j r => by
  obtain ⟨σ, σ', a1, a2, a3, hSigmaSpec, hOtherSigmaSpec⟩ := h (-ψ) e g B (by rw [transpose_neg, s]) (s ▸ (det_transpose ψ).trans_ne d)
    (b.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 i j⟩)
    (by rw [← s, ← transpose_nonsing_inv]; exact b'.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩) b'' i
    (by rw [mul_neg, neg_mul, j]) r
  have hSigmaPrimeTransposePsi : σ'ᵀ * ψ = -(J (Fin g) ℚ * σ) := by
    rw [← a3, Matrix.mul_assoc, a2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← j, ← Matrix.mul_assoc, ← transpose_mul,
      ← a2, Matrix.mul_assoc, a1, Matrix.mul_one]
  have hSigmaTransposeJ : σᵀ * J (Fin g) ℚ = -(ψ * σ') := by simpa [s] using (congrArg transpose hSigmaPrimeTransposePsi).symm
  let P : SymplecticIndex (g + g') ≃ SymplecticIndex g ⊕ SymplecticIndex g' := (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have hJBlockDecomp : J (Fin (g + g')) ℚ = (fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ)).submatrix P P := Matrix.ext (by
    rintro (a | a) (b | b) <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
      simp [P, J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
  have l1 : (fromBlocks σ' 0 0 (1 : MatrixFamily g' ℚ))ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) =
      -(fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) * fromBlocks σ 0 0 (1 : MatrixFamily g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, hSigmaPrimeTransposePsi]
  have hBlockTransposeMulJ : (fromBlocks σ 0 0 (1 : MatrixFamily g' ℚ))ᵀ * fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) =
      -(fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks σ' 0 0 (1 : MatrixFamily g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, hSigmaTransposeJ]
  refine ⟨(fromBlocks σ 0 0 1).submatrix P id, (fromBlocks σ' 0 0 1).submatrix id P, ⟨?_, ?_, ?_, ?_⟩,
    (heightDominated_fromBlocks hSigmaSpec hOneLeZ2).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩, (heightDominated_fromBlocks hOtherSigmaSpec hOneLeZ2).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩⟩
  · exact (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp [fromBlocks_multiply, a1])
  · simp [fromBlocks_multiply, a2]
  · rw [hJBlockDecomp, submatrix_mul_equiv]
    exact congrArg (submatrix · P id) l1
  · rw [hJBlockDecomp, transpose_submatrix, submatrix_mul_equiv]
    exact congrArg (submatrix · id P) hBlockTransposeMulJ
end PureShimura2.ModularFunctionBounds.WeightProof
