import Mathlib
import AbelianVarieties.IsogenyEstimate.Multiplicity.GenericPointStatements
import AbelianVarieties.IsogenyEstimate.Multiplicity.MatrixSeries

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M.GenericPointDerivations

open MvPolynomial IsogenyEstimate IsogenyEstimate.M IsogenyEstimate.M.MatrixSeries

open MvPolynomial IsogenyEstimate IsogenyEstimate.M IsogenyEstimate.M.MatrixSeries

theorem V_BY (p r c : Fin 3) : V ℚ p (BracketMatrixGeneric ℚ r c) = 0 := by
  have hl : ∀ q : Fin 3, V ℚ q (X 0) = 0 := by
    intro q; fin_cases q <;> simp [V, e_X', h_X', ff_X_eq_vec]
  have ha : ∀ q : Fin 3, V ℚ q (X 1) = 0 := by
    intro q; fin_cases q <;> simp [V, e_X', h_X', ff_X_eq_vec]
  have h2 : V ℚ p (2 : FiveVariablePolynomialRing ℚ) = 0 := d2 ℚ _
  fin_cases r <;> fin_cases c <;>
    simp [BracketMatrixGeneric, BracketMatrix, cY, VariableA, VariableL, Derivation.leibniz, hl, ha, h2]

theorem V_connectionMatrixSeq (j : ℕ) : ∀ (p m c : Fin 3), V ℚ p (ConnectionMatrixSeq j m c) = 0 := by
  induction j with
  | zero =>
    intro p m c
    by_cases hmc : m = c
    · subst hmc; simp [ConnectionMatrixSeq]
    · simp [ConnectionMatrixSeq, hmc]
  | succ j ih =>
    intro p m c
    simp only [ConnectionMatrixSeq, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_add, map_sum,
      Derivation.leibniz, matrix_series_aux, ih, V_BY, smul_zero, add_zero, Finset.sum_const_zero,
      map_zero, mul_zero]


theorem coeff_step (b : FiveVariablePolynomialRing ℚ) (j : ℕ) :
    ((j.factorial : ℚ)⁻¹) • (D ℚ)^[j + 1] b =
      ((j : FiveVariablePolynomialRing ℚ) + 1) * (((j + 1).factorial : ℚ)⁻¹ • (D ℚ)^[j + 1] b) := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
  congr 1
  rw [show ((j : FiveVariablePolynomialRing ℚ) + 1) = algebraMap ℚ (FiveVariablePolynomialRing ℚ) ((j + 1 : ℕ) : ℚ) by simp, ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  have h1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : ((j.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

open MvPolynomial IsogenyEstimate IsogenyEstimate.M

section G
variable {kap K : Type} [Field kap] [Field K] [Algebra kap K]

theorem der_mat_mul (dd : Derivation kap K K) (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map dd = A.map dd * B + A * B.map dd := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem nablaWronskian_step (dd : Derivation kap K K) (l : K) (n : Fin 3 → K) (Sm : Matrix (Fin 3) (Fin 3) K)
    (h2 : ∀ i, (nablaWronskian dd l n * Sm) i 2 = nab dd l (nab dd l (nab dd l n)) i)
    (h0 : ∀ r, Sm r 0 = ![0, 1, 0] r) (h1 : ∀ r, Sm r 1 = ![0, 0, 1] r) :
    (nablaWronskian dd l n).map dd - dd l • (BracketMatrixAtPoint l * nablaWronskian dd l n) = nablaWronskian dd l n * Sm := by
  ext i j
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h0, nablaWronskian, nab, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h1, nablaWronskian, nab, Matrix.mulVec, dotProduct]
  · show _ = (nablaWronskian dd l n * Sm) i 2
    rw [h2 i]
    simp [Matrix.mul_apply, Fin.sum_univ_three, nablaWronskian, nab, Matrix.mulVec, dotProduct]

end G


end IsogenyEstimate.M.GenericPointDerivations

namespace IsogenyEstimate.M

open MvPolynomial IsogenyEstimate.M.GenericPointDerivations

theorem vectorField_matrix_entry_eq_zero : M1j := by
  intro k j
  ext m c
  simp [IsogenyEstimate.M.GenericPointDerivations.V_connectionMatrixSeq]

theorem M5d_holds : M5d := by
  intro b
  refine ⟨PowerSeries.ext fun j => ?_, PowerSeries.ext fun j => ?_⟩
  · simp only [coefficientwiseDerivation, ExpDerivationSeries, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, Derivation.map_smul,
      ← Function.iterate_succ_apply' (D ℚ)]
    rw [coeff_step b j, mul_comm]
  · simp only [ExpDerivationSeries, PowerSeries.coeff_mk, PowerSeries.coeff_derivative,
      ← Function.iterate_succ_apply (D ℚ)]
    rw [coeff_step b j, mul_comm]

theorem M5g_holds : M5g := by
  intro kap K _ _ _ dd l l' n n' hdet hyp
  set Nm := nablaWronskian dd l n with hNm
  set Nm' := nablaWronskian dd l' n' with hNm'
  set v := nab dd l (nab dd l (nab dd l n))
  have hU : IsUnit Nm.det := isUnit_iff_ne_zero.mpr hdet
  let Sm : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r j => (![![0, 1, 0] r, ![0, 0, 1] r, (Nm⁻¹.mulVec v) r] : Fin 3 → K) j
  have hS0 : ∀ r, Sm r 0 = ![0, 1, 0] r := fun r => rfl
  have hS1 : ∀ r, Sm r 1 = ![0, 0, 1] r := fun r => rfl
  have hcol : ∀ (A : Matrix (Fin 3) (Fin 3) K) i, (A * Sm) i 2 = (A.mulVec (Nm⁻¹.mulVec v)) i := by
    intro A i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Sm]
  have hT : Nm.map dd - dd l • (BracketMatrixAtPoint l * Nm) = Nm * Sm := by
    apply nablaWronskian_step dd l n Sm _ hS0 hS1
    intro i
    rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hT' : Nm'.map dd - dd l' • (BracketMatrixAtPoint l' * Nm') = Nm' * Sm := by
    apply nablaWronskian_step dd l' n' Sm _ hS0 hS1
    intro i
    rw [hcol, Matrix.inv_def, Matrix.smul_mulVec, Matrix.mulVec_smul, ← hyp, smul_smul,
      Ring.inverse_mul_cancel _ hU, one_smul]
  set Ps := Nm' * Nm⁻¹
  have hPN : Ps * Nm = Nm' := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]
  have key : Ps.map dd * Nm = (dd l' • (BracketMatrixAtPoint l' * Ps) - dd l • (Ps * BracketMatrixAtPoint l)) * Nm := by
    have e1 := der_mat_mul dd Ps Nm
    rw [hPN] at e1
    have e2 : Nm'.map dd = dd l' • (BracketMatrixAtPoint l' * Nm') + Nm' * Sm := by rw [← hT']; abel
    have e3 : Nm.map dd = dd l • (BracketMatrixAtPoint l * Nm) + Nm * Sm := by rw [← hT]; abel
    rw [e3, e2, Matrix.mul_add, ← Matrix.mul_assoc Ps Nm Sm, hPN, Matrix.mul_smul] at e1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (BracketMatrixAtPoint l') Ps Nm, hPN,
      Matrix.mul_assoc Ps (BracketMatrixAtPoint l) Nm]
    rw [← sub_eq_zero] at e1 ⊢
    rw [← neg_eq_zero, ← e1]
    abel
  have := congrArg (· * Nm⁻¹) key
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU] using this

end IsogenyEstimate.M
