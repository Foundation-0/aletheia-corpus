/- Reading edition
Proves that inverting a matrix with bounded algebraic entries gives a determinant inverse
and entries of height bounded at Ackermann level nine, then packages it as a statement.
-/

import P.SpecialPoints.A.AlgebraicNumberBoundStatements
import P.SpecialPoints.A.AlgebraicMatrixSolutionLifting
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly
import P.SpecialPoints.A.AckermannIterateAndEquivalence

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction.CoordPolynomial
open Matrix PureShimuraBounds2 PureShimuraBounds2.AlgebraicHeight

theorem matrix_inverse_entries_bounded (R n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) (b : ScaleAtLeast65536 R) (c : n ≤ R) (h : ∀ i j, flagWeightsSatisfy R (P i j)) :
    flagWeightsSatisfy (A 9 R) P.det⁻¹ ∧ ∀ i j, flagWeightsSatisfy (A 9 R) (P⁻¹ i j) := by
  have t : 2 ≤ R := le_trans (by norm_num) b
  have c' : Fintype.card (Fin n) ≤ R := by simpa using c
  have hd : flagWeightsSatisfy (scale2^[12] R) P.det := PureShimuraBounds2.K.TriBits.flagWeightsSatisfy_det t c' h
  have hadj : ∀ i j, flagWeightsSatisfy (scale2^[12] R) (P.adjugate i j) := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine PureShimuraBounds2.K.TriBits.flagWeightsSatisfy_det t c' fun k l => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · simpa using of_int_cast_abs_le (K := ℂ) (c := 1) (R := R) (by norm_num; omega) (by omega)
      · simpa using of_int_cast_abs_le (K := ℂ) (c := 0) (R := R) (by norm_num) (by omega)
    · exact h _ _
  have up : scale2^[16] R ≤ A 9 R := (iterate_le_A_one_of_large b).trans (monotone_A (by norm_num) R)
  have up' : scale2^[12] R ≤ A 9 R := (iterated_scale_mono (by norm_num) R).trans up
  refine ⟨PureShimuraBounds2.AlgebraicHeight.alg_bound_mono (PureShimuraBounds2.K.EqualityExpansion.bounded_inv hd) up', fun i j => ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  have m := bounded_mul6 (PureShimuraBounds2.K.EqualityExpansion.bounded_inv hd) (hadj i j) (t.trans (ground_le_iterated_scale 12 R))
  rw [← Function.iterate_add_apply] at m
  exact PureShimuraBounds2.AlgebraicHeight.alg_bound_mono m up

theorem bounded_matrix_inverse_holds : boundedMatrixInverse := fun R n P b c h => matrix_inverse_entries_bounded R n P b c h

end PureShimuraBounds2.QuantitativeReduction.CoordPolynomial
