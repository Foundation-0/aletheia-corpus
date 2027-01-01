import Ising.Shared.DifferentialEquations.Chudnovsky.Definitions

/-!
# Chudnovsky's theorem over `ℚ`: a formal fundamental matrix

For every matrix `A` of power series there is a matrix `W` of power series with `W' = -W A` and
`W(0) = 1`.
-/

open Polynomial Matrix

namespace Ising3D

/-- The coefficient matrices of the formal fundamental matrix: `W_0 = 1`,
`W_{k+1} = -(1/(k+1)) Σ_{i ≤ k} W_i A_{k-i}`. -/
noncomputable def chudFundCoeff {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℚ) :
    ℕ → Matrix (Fin n) (Fin n) ℚ
  | 0 => 1
  | k + 1 => -((k + 1 : ℚ)⁻¹) • ∑ i : Fin (k + 1), chudFundCoeff A i * A (k - i)
decreasing_by exact i.isLt

/-- The recursion for `chudFundCoeff`, as a sum over `Finset.range`. -/
theorem chudFundCoeff_succ {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    chudFundCoeff A (k + 1) =
      -((k + 1 : ℚ)⁻¹) • ∑ i ∈ Finset.range (k + 1), chudFundCoeff A i * A (k - i) := by
  rw [chudFundCoeff, Fin.sum_univ_eq_sum_range (fun i ↦ chudFundCoeff A i * A (k - i))]

/-- **Formal fundamental matrix (A9.1).** For `A ∈ M_n(ℚ⟦X⟧)` there is `W ∈ M_n(ℚ⟦X⟧)` with
`W' = -(W A)` (entrywise derivative) and constant term `W(0) = 1`.
Proof: define the coefficient matrices by strong recursion, `W_0 = 1`,
`W_{k+1} = -(1/(k+1)) Σ_{i ≤ k} W_i A_{k-i}` with `A_j := A.map (coeff j)`, and put
`W a b := PowerSeries.mk fun k ↦ W_k a b`; compare coefficients using
`PowerSeries.coeff_derivative` and `PowerSeries.coeff_mul`. -/
theorem chud_exists_fundamental {n : ℕ} (A : Matrix (Fin n) (Fin n) (PowerSeries ℚ)) :
    ∃ W : Matrix (Fin n) (Fin n) (PowerSeries ℚ),
      (∀ a b, PowerSeries.derivative (W a b) = -(W * A) a b) ∧
      ∀ a b, PowerSeries.constantCoeff (W a b) = (1 : Matrix (Fin n) (Fin n) ℚ) a b := by
  set Ac : ℕ → Matrix (Fin n) (Fin n) ℚ := fun j ↦ A.map (PowerSeries.coeff j) with hAc
  refine ⟨Matrix.of fun a b ↦ PowerSeries.mk fun k ↦ chudFundCoeff Ac k a b, fun a b ↦ ?_,
    fun a b ↦ ?_⟩
  · ext k
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [PowerSeries.coeff_derivative, Matrix.of_apply, PowerSeries.coeff_mk, chudFundCoeff_succ,
      map_neg, Matrix.mul_apply, map_sum]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      smul_eq_mul, PowerSeries.coeff_mul, Matrix.of_apply, PowerSeries.coeff_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hAc, Matrix.map_apply]
    rw [neg_mul, neg_mul, neg_inj, mul_comm, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    exact Finset.sum_comm
  · rw [Matrix.of_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      chudFundCoeff]

end Ising3D
