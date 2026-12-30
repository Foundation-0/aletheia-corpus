import PCurvature.Units.OperatorAction.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Polynomial

namespace PCurvatureTheory.Diag.Wick
open Matrix Polynomial Finset Action
variable {S κ : Type*} [CommRing S] [Fintype κ] [DecidableEq κ] {k N : ℕ}

theorem derivative_charpoly (L : Matrix κ κ S) : derivative L.charpoly = L.charmatrix.adjugate.trace := by
  have (i : κ) : L.charmatrix.adjugate i i = (L.charmatrix.updateCol i (Pi.single i 1)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]; simp
  simp only [trace, diag_apply, this, Matrix.charpoly, det_apply', derivative_sum, derivative_intCast_mul, derivative_prod_finset, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun σ _ => ?_
  rw [← prod_erase_mul univ _ (mem_univ i)]
  congr 2
  · exact prod_congr rfl fun j hj => (updateCol_ne (ne_of_mem_erase hj)).symm
  · by_cases h : σ i = i <;> simp [h]

variable (L : Matrix (Fin (k + 1)) (Fin (k + 1)) S)

theorem coeff_adjugate (i j) : (L.charmatrix.adjugate i j).coeff (k + 1) = 0 := by
  have e : L.charmatrix = (X : S[X]) • (1 : Matrix _ _ S).map C + (-L).map C := by
    ext a b : 1; by_cases h : a = b <;> simp [h, sub_eq_add_neg]
  have := natDegree_det_X_add_C_le ((1 : Matrix _ _ S).submatrix j.succAbove i.succAbove) ((-L).submatrix j.succAbove i.succAbove)
  rw [adjugate_fin_succ_eq_det_submatrix, ← C_1, ← C_neg, ← C_pow, coeff_C_mul, e]
  exact mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt (this.trans_lt (by simp)))

theorem coeff_charpoly (n : ℕ) : L.charpoly.coeff (k + n + 1) = if n = 0 then 1 else 0 := by
  nontriviality S
  split_ifs with h
  · simpa [h] using L.charpoly_monic.coeff_natDegree
  · exact coeff_eq_zero_of_natDegree_lt (by simp; omega)

theorem coeff_rem (N n : ℕ) : (rem L N).coeff (k + n + 1) = 0 := by
  induction N generalizing n with
  | zero => simp [rem, coeff_one]
  | succ N ih =>
    rw [rem, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_charpoly]
    cases n <;> simp [← add_assoc, ih]

theorem rem_small (h : N ≤ k) : rem L N = X ^ N ∧ grad L N = 0 := by
  induction N with
  | zero => simp [rem, grad]
  | succ N ih => simp [rem, grad, ih (by omega), show k ≠ N by omega, pow_succ']

theorem newton (N : ℕ) : (L * grad L N).trace = (N - k) * (rem L N).coeff k := by
  let a := L.charmatrix.adjugate
  let e (N : ℕ) := (a * (grad L (N + 1)).map C).trace + derivative (rem L (N + 1)) - C (N + 1 : S) * rem L N
  let c (N : ℕ) := (N - k) * (rem L N).coeff k - (L * grad L N).trace
  have ha : a * L.map C = (X : S[X]) • a - L.charpoly • 1 := by
    rw [Matrix.charpoly, ← adjugate_mul]
    change _ = _ - a * (scalar _ X - L.map C)
    rw [mul_sub, scalar_apply, ← smul_eq_mul_diagonal, sub_sub_cancel]
  have hg (N) : (a * (grad L (N + 1)).map C).trace =
      X * (a * (grad L N).map C).trace - L.charpoly * C (grad L N).trace + C ((rem L N).coeff k) * a.trace := by
    have : (grad L (N + 1)).map C = L.map C * (grad L N).map C + C ((rem L N).coeff k) • 1 := by
      rw [← Matrix.map_mul]; ext i j : 1; by_cases h : i = j <;> simp [grad, h, -Matrix.map_mul]
    simp [this, mul_add, ← mul_assoc, ha, sub_mul, AddMonoidHom.map_trace]
  have step (N) : e (N + 1) = X * e N + C (c N) * L.charpoly := by
    have : (grad L (N + 1)).trace = (L * grad L N).trace + (rem L N).coeff k * (k + 1) := by simp [grad]
    simp only [e, c]
    rw [hg (N + 1), rem.eq_2 L (N + 1), this]
    simp only [derivative_mul, derivative_X, derivative_C, derivative_charpoly, map_sub, map_add, map_mul, map_one, Nat.cast_succ]
    linear_combination (-C (N : S) - 1) * rem.eq_2 L N
  have hc (N) (h : e N = 0) : c N = 0 := by
    have := congrArg (coeff · (k + 1)) (step N)
    rw [h] at this
    simp only [e, coeff_add, coeff_sub, coeff_C_mul, coeff_derivative, coeff_rem L _ 0, coeff_rem L _ 1, coeff_charpoly L 0] at this
    simpa [trace, mul_apply, a, coeff_adjugate] using this.symm
  refine (sub_eq_zero.1 (hc N ?_)).symm
  induction N with
  | zero => simp only [e, hg]; simp [rem, grad, derivative_charpoly, a]
  | succ N ih => simp [step, ih, hc N ih]

end PCurvatureTheory.Diag.Wick
