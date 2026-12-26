/- Reading edition
Evaluates the homogeneous form and both factor products at the assigned indeterminates to
show that all five relations vanish for admissible sheared form data.
-/

import P.Arithmetic.S.ShearedRelationDataSpecifications

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

namespace ShearedConstraintVanishing

theorem eval_homogeneous_eval {S : Type} [CommRing S] {r : ℕ} (z : Constraint r → S) (G : MvPolynomial (Fin 2) S) :
    eval z (constraintForm S r G) = evalBinaryForm G (z Constraint.denominatorVar) (z Constraint.numeratorVar) := by
  have h : constraintForm S r G = rename ![Constraint.denominatorVar, Constraint.numeratorVar] G := by
    rw [constraintForm, rename_eq_aeval]
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [h, eval_rename, evalBinaryForm]
  congr 2
  funext i
  fin_cases i <;> rfl

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem eval_weighted_factor_product (R : ShearedFormData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.constraintValues G K') (weightedFactorProduct (𝓞 F) r) = ∏ j, R.part j ^ ex r j := by
  simp [weightedFactorProduct, map_prod, ShearedFormData.constraintValues]

theorem eval_reduced_factor_product (R : ShearedFormData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.constraintValues G K') (auxMonomialProduct (𝓞 F) r) = R.reducedPartPowerProduct := by
  simp [auxMonomialProduct, map_prod, ShearedFormData.constraintValues, ShearedFormData.reducedPartPowerProduct]

theorem eval_sheared_form (R : ShearedFormData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.constraintValues G K') (constraintForm (𝓞 F) r (R.tripleForm G)) = R.value2 G := by
  rw [eval_homogeneous_eval]
  rfl

end ShearedConstraintVanishing

open ShearedConstraintVanishing in
theorem sheared_constraint_vanishing : ShearedConstraintVanishing := by
  intro F _ _ q r K' G B a b R hR i
  have hAux := eval_sheared_form R G K'
  have hp := eval_weighted_factor_product R G K'
  have hg := eval_reduced_factor_product R G K'
  match i with
  | 0 =>
    simp only [constraintPolynomial, Matrix.cons_val_zero, map_sub, map_mul, map_pow, eval_C, eval_X, hAux]
    simp only [ShearedFormData.constraintValues, Sum.elim_inl, Matrix.cons_val]
    rw [← hR.controlled_approx_of_same_point]
    ring
  | 1 =>
    simp only [constraintPolynomial, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul, eval_C, eval_X, hAux, hp]
    simp only [ShearedFormData.constraintValues, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.split
  | 2 =>
    simp only [constraintPolynomial, Matrix.cons_val, map_sub, map_mul, eval_C, eval_X]
    simp only [ShearedFormData.constraintValues, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.controlled_approx_of_same_point
  | 3 =>
    simp only [constraintPolynomial, Matrix.cons_val, map_sub, map_mul, map_pow, eval_X, hg]
    simp only [ShearedFormData.constraintValues, Sum.elim_inl, Matrix.cons_val, sub_self]
  | 4 =>
    simp only [constraintPolynomial, Matrix.cons_val, map_sub, map_add, map_mul, eval_C, eval_X]
    simp only [ShearedFormData.constraintValues, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.exists_bounded_integral_representative

end ArithmeticCore.Gadget
