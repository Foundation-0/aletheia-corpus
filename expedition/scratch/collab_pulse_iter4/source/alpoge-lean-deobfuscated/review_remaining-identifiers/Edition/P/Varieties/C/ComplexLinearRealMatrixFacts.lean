/- Reading edition
Shows a real-linear map commuting with multiplication by i acts by its complex matrix, has
real determinant |det|², and composes multiplicatively, and realifies complex matrices
accordingly.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates

set_option autoImplicit false
noncomputable section
open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace ProjectiveVarieties2.OperatorModel
namespace ComplexLinearMatrix
variable {n : ℕ}

theorem antilinearPart_apply (X : E n →L[ℝ] E n) (w : E n) : complexLinearPart3 X w = (1 / 2 : ℝ) • (X w + I • X (I • w)) := rfl

theorem map_complex_smul {A : E n →L[ℝ] E n} (h : isComplexLinear A) (c : ℂ) (w : E n) : A (c • w) = c • A w := by
  have e : ∀ y : E n, c • y = c.re • y + c.im • I • y := fun y => by
    conv_lhs => rw [← re_add_im c, add_smul, mul_smul]
    rfl
  rw [e, map_add, map_smul, map_smul, h, ← e]

theorem apply_eq_complexMatrix_mulVec {A : E n →L[ℝ] E n} (h : isComplexLinear A) (w : E n) : A w = toMatrix5 A *ᵥ w := by
  have e : w = ∑ j, w j • (Pi.single j 1 : E n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_lhs => rw [e, map_sum]
  simp [map_complex_smul h, toMatrix5, mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem det_eq_norm_complex_det_sq {A : E n →L[ℝ] E n} (h : isComplexLinear A) : A.det = ‖(toMatrix5 A).det‖ ^ 2 := by
  have e : (A : E n →ₗ[ℝ] E n) = (toLin' (toMatrix5 A)).restrictScalars ℝ := LinearMap.ext fun w => apply_eq_complexMatrix_mulVec h w
  rw [ContinuousLinearMap.det, e, LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, normSq_eq_norm_sq]

theorem complexMatrix_comp {A : E n →L[ℝ] E n} (h : isComplexLinear A) (B : E n →L[ℝ] E n) : toMatrix5 (A ∘L B) = toMatrix5 A * toMatrix5 B :=
  Matrix.ext fun i j => congrFun (apply_eq_complexMatrix_mulVec h (B (Pi.single j 1))) i

theorem det_map_star_eq (J : SquareMatrix n) : (J.map (starRingEnd ℂ)).det = starRingEnd ℂ J.det := ((starRingEnd ℂ).map_det J).symm

theorem conjTranspose_map_conj (J : SquareMatrix n) : (J.map (starRingEnd ℂ))ᴴ = Jᵀ := by
  ext i j
  simp

def toRealCLM (J : SquareMatrix n) : E n →L[ℝ] E n := (LinearMap.toContinuousLinearMap (toLin' J)).restrictScalars ℝ
theorem realifyMatrix_apply (J : SquareMatrix n) (w : E n) : toRealCLM J w = J *ᵥ w := rfl
theorem realifyMatrix_complexLinear (J : SquareMatrix n) : isComplexLinear (toRealCLM J) := fun y => mulVec_smul J I y
theorem matrixOf_realifyMatrix (J : SquareMatrix n) : toMatrix5 (toRealCLM J) = J := by
  ext i j
  simp [toMatrix5, realifyMatrix_apply]
theorem toRealCLM_comp_of_mul_eq_one {J K : SquareMatrix n} (h : J * K = 1) : toRealCLM J ∘L toRealCLM K = .id ℝ _ := ContinuousLinearMap.ext fun w => by
  show J *ᵥ K *ᵥ w = w
  rw [mulVec_mulVec, h, one_mulVec]

open scoped MatrixOrder in
theorem exists_eq_conjTranspose_mul {g : SquareMatrix n} (h : g.PosDef) : ∃ B : SquareMatrix n, g = Bᴴ * B := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.posSemidef.nonneg

end ComplexLinearMatrix
open ComplexLinearMatrix

theorem complex_linear_facts_assembly : ComplexLinearPullFacts := by
  intro n
  refine ⟨fun A h => ⟨det_eq_norm_complex_det_sq h, apply_eq_complexMatrix_mulVec h, complexMatrix_comp h, fun X => ⟨?_, ?_⟩, ?_, fun g => ⟨fun B => ?_, fun w => ?_, ?_, fun p d => ?_⟩⟩,
    fun g p => ?_, fun a X Y => ⟨?_, ?_⟩⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    show complexLinearPart3 _ w = A (complexLinearPart3 X w)
    rw [antilinearPart_apply, antilinearPart_apply, A.map_smul, A.map_add, h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    show complexLinearPart3 _ w = complexLinearPart3 X (A w)
    rw [antilinearPart_apply, antilinearPart_apply, ← h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [antilinearPart_apply, h, smul_smul, I_mul_I]
    simp
  · simp only [pull, complexMatrix_comp h, transpose_mul, Matrix.map_mul, Matrix.mul_assoc]
  · have e : star (toMatrix5 A *ᵥ w) = (toMatrix5 A).map (starRingEnd ℂ) *ᵥ star w := by
      ext i
      simp [mulVec, dotProduct]
    rw [hermQuadForm, hermQuadForm, pull, apply_eq_complexMatrix_mulVec h, e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  · rw [pull, det_mul, det_mul, det_transpose, det_map_star_eq, det_eq_norm_complex_det_sq h, ← normSq_eq_norm_sq, ← mul_conj]
    ring
  · rw [pull, ← conjTranspose_map_conj]
    refine p.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun e => d ?_)))
    rw [det_map_star_eq, map_eq_zero] at e
    rw [det_eq_norm_complex_det_sq h, e, norm_zero, zero_pow two_ne_zero]
  · have d := p.det_pos
    obtain ⟨B, rfl⟩ := exists_eq_conjTranspose_mul p
    have d0 : (B.map (starRingEnd ℂ)).det ≠ 0 := fun e => by
      rw [det_map_star_eq, map_eq_zero] at e
      rw [det_mul, e, mul_zero] at d
      exact d.ne rfl
    have u := isUnit_iff_ne_zero.2 d0
    refine ⟨(Complex.pos_iff.1 d).1, Complex.ext rfl (Complex.pos_iff.1 d).2.symm, toRealCLM (B.map (starRingEnd ℂ)), toRealCLM (B.map (starRingEnd ℂ))⁻¹,
      realifyMatrix_complexLinear _, realifyMatrix_complexLinear _, toRealCLM_comp_of_mul_eq_one (mul_nonsing_inv _ u), toRealCLM_comp_of_mul_eq_one (nonsing_inv_mul _ u), ?_, ?_⟩
    · rw [det_eq_norm_complex_det_sq (realifyMatrix_complexLinear _), matrixOf_realifyMatrix]
      exact pow_pos (norm_pos_iff.2 d0) 2
    · rw [pull, matrixOf_realifyMatrix, Matrix.mul_one]
      congr 1
      ext i j
      simp
  · refine ContinuousLinearMap.ext fun w => ?_
    show complexLinearPart3 _ w = a • complexLinearPart3 X w + complexLinearPart3 Y w
    rw [antilinearPart_apply, antilinearPart_apply, antilinearPart_apply]
    ext i
    simp only [_root_.add_apply, _root_.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, real_smul]
    ring
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [antilinearPart_apply, antilinearPart_apply, antilinearPart_apply, smul_smul I I w, I_mul_I, neg_one_smul, map_neg]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, real_smul]
    push_cast
    linear_combination (-4⁻¹ * X w i) * I_mul_I

end ProjectiveVarieties2.OperatorModel
