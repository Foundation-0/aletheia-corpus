/- Reading edition
Computes partial derivatives of normalized evaluations and expresses a residue ratio
through an alternating derivative divided by a cubed evaluation.
-/

module
public import P.Arithmetic.E.EvaluationRatioHeightInputs

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.EvaluationDerivatives
open ArithmeticResults.Curves2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {M : Type} [DecidableEq M]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M)

theorem pd_coordinate_self (i : M) (u : K) : P.pd (.inr i) (P.x (.inr i) u) = P.x (.inr i) (𝓑.D u) := by
  rw [P.pdOnVars, if_pos rfl]

theorem pd_coordinate_other {i l : M} (h : l ≠ i) (u : K) : P.pd (.inr i) (P.x (.inr l) u) = 0 := by
  rw [P.pdOnVars, if_neg (by simpa [eq_comm] using h)]

theorem pd_parameter_difference {i l : M} (h : l ≠ i) : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
  rw [map_sub, pd_coordinate_self, pd_coordinate_other P h, 𝓑.hTrans4, map_one, sub_zero]

theorem pd_inverse_evaluation_entry_eq_zero {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.Index2) : P.pd (.inr i) (inverseEvaluationEntry P j a b) = 0 := by
  classical
  set A : Matrix 𝓑.Index2 𝓑.Index2 P.L := Matrix.of fun b' c => coordinateValue P (.inr (j c)) b' with hADef
  have hA : ∀ b' c, P.pd (.inr i) (A b' c) = 0 := fun b' c =>
    pd_coordinate_other P (fun h => hi ⟨c, h⟩) _
  show P.pd (.inr i) (A⁻¹ a b) = 0
  by_cases hDetNe63 : IsUnit A.det
  · set pdMatrix : Matrix 𝓑.Index2 𝓑.Index2 P.L := Matrix.of fun a b => P.pd (.inr i) (A⁻¹ a b)
    have hDA : pdMatrix * A = 0 := by
      ext a c
      have h1 := congrArg (P.pd (.inr i)) (congrFun (congrFun (Matrix.nonsing_inv_mul A hDetNe63) a) c)
      rw [Matrix.mul_apply, map_sum] at h1
      have h2 : P.pd (.inr i) ((1 : Matrix 𝓑.Index2 𝓑.Index2 P.L) a c) = 0 := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      rw [h2] at h1
      simp only [Derivation.leibniz, hA, smul_eq_mul, mul_zero, zero_add] at h1
      rw [Matrix.mul_apply, Matrix.zero_apply, ← h1]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hD : pdMatrix = 0 := by
      rw [← Matrix.mul_one pdMatrix, ← Matrix.mul_nonsing_inv A hDetNe63, ← Matrix.mul_assoc, hDA, Matrix.zero_mul]
    exact congrFun (congrFun hD a) b
  · rw [Matrix.nonsing_inv_apply_not_isUnit A hDetNe63]
    simp

theorem pd_normalized_eval_other {i l : M} (hi : i ∉ Set.range j) (h : l ≠ i) (a : 𝓑.Index2) :
    P.pd (.inr i) (normalizedEvaluation P j a l) = 0 := by
  simp only [normalizedEvaluation, map_sum, Derivation.leibniz, pd_inverse_evaluation_entry_eq_zero P j hi, coordinateValue, pd_coordinate_other P h, smul_zero, add_zero,
    Finset.sum_const_zero]

theorem pd_normalized_evaluation {i : M} (hi : i ∉ Set.range j) (a : 𝓑.Index2) :
    P.pd (.inr i) (normalizedEvaluation P j a i) = ∑ b, inverseEvaluationEntry P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)) := by
  simp only [normalizedEvaluation, map_sum, Derivation.leibniz, pd_inverse_evaluation_entry_eq_zero P j hi, coordinateValue, pd_coordinate_self, smul_eq_mul, mul_zero,
    add_zero]

theorem residue_ratio_eq_derivative_quotient {o i : M} (a₀ a₁ : 𝓑.Index2) (hi : i ∉ Set.range j) (hiNeO : o ≠ i)
    (hZeroBound2 : normalizedEvaluation P j a₀ i ≠ 0) (hWeightA0 : normalizedEvaluation P j a₀ o ≠ 0) (hOrder9 : normalizedEvaluation P j a₁ o ≠ 0) :
    ArithmeticResults.Curves2.normalizedFactor2 P j o a₀ a₁ i = normalizedEvaluation P j a₀ o / normalizedEvaluation P j a₁ o *
      (normalizedEvaluation P j a₀ i * P.pd (.inr i) (normalizedEvaluation P j a₁ i) -
        normalizedEvaluation P j a₁ i * P.pd (.inr i) (normalizedEvaluation P j a₀ i)) / normalizedEvaluation P j a₀ i ^ 3 := by
  have hr : relativeEvalRatio P j o a₀ a₁ i =
      normalizedEvaluation P j a₀ o / normalizedEvaluation P j a₁ o * (normalizedEvaluation P j a₁ i / normalizedEvaluation P j a₀ i) := by
    unfold relativeEvalRatio
    field_simp
  have hc : P.pd (.inr i) (normalizedEvaluation P j a₀ o / normalizedEvaluation P j a₁ o) = 0 := by
    rw [Derivation.leibniz_div, pd_normalized_eval_other P j hi hiNeO, pd_normalized_eval_other P j hi hiNeO]
    simp
  unfold ArithmeticResults.Curves2.normalizedFactor2
  rw [hr, Derivation.leibniz, hc, smul_zero, add_zero, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  field_simp

end ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.EvaluationDerivatives
