/- Reading edition
Relates algebraic height bounds for rationals to bounds on numerator and denominator,
deduces integer absolute value bounds, and shows factorial clearing of denominators.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.G.GraphBoundsAndFunctionComposition

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.E
open Matrix PureShimuraBounds2 PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight PureShimuraBounds2.K.P Submodule

variable {s : Sc} {i j k R : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ] {q : ℚ}
theorem partitionEntropy {A : Matrix σ τ ℚ} (h : ∀ x y, flagWeightsSatisfy (s.affineLineGrading j) (A x y)) : smallCols ℚ s A j := ⟨fun y => h y.1 y.2.1⟩
theorem flagWeightsSatisfy_of_poly (s : Sc) (n : ℕ) {j : ℕ} [h : polyQbar ℚ s (fun _ : Unit => q) j] (l : j ≤ n := by first | decide | omega) : flagWeightsSatisfy (s.affineLineGrading n) q :=
  (degreeBlock s n (h := h) l : hasBoundedCoords ℚ _ q) ()
instance boundedCoords_inv [DecidableEq σ] [levelPowerOperator s (Fintype.card σ) k] {A : Matrix σ σ ℚ} [h : smallCols ℚ s A i] : smallCols ℚ s A⁻¹ (max k i + 7) := partitionEntropy fun x y => by
  have : smallCols ℚ s (A.updateRow y (Pi.single x 1)) (i + 1) := partitionEntropy fun a b => by
    rw [updateRow_apply]
    split_ifs <;> exact flagWeightsSatisfy_of_poly s _
  have : smallCols ℚ s A.det (max k i + 3) := ⟨degreeBlock s _⟩
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  exact flagWeightsSatisfy_of_poly s _
theorem flagWeights_of_num_den_le (h : q.num.natAbs ≤ R) (h' : q.den ≤ R) : flagWeightsSatisfy R q := by
  refine ⟨Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num, fun e => ?_, ?_, fun i => ?_, by simp⟩
  · simpa [-map_natCast, -eq_intCast] using congrArg (Polynomial.coeff · 1) e
  · rw [Polynomial.natDegree_sub_C]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (q.pos.trans_le h'))
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs <;> rw [abs_le] <;> omega
variable (algebraic_height_properties : algebraicHeightProperties)
include algebraic_height_properties
theorem den_num_le_of_flagWeights (h : flagWeightsSatisfy R q) : q.den ≤ R ∧ |q.num| ≤ R := (algebraic_height_properties R q (height_bound_map (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl
theorem int_abs_le_of_height_bound {z : ℤ} (h : flagWeightsSatisfy R (z : ℚ)) : |z| ≤ R := (den_num_le_of_flagWeights algebraic_height_properties h).2
theorem den (h : flagWeightsSatisfy R q) : ∃ z : ℤ, (z : ℚ) = R.factorial * q := by
  obtain ⟨c, e⟩ := Nat.dvd_factorial q.pos (den_num_le_of_flagWeights algebraic_height_properties h).1
  exact ⟨c * q.num, by rw [e]; push_cast; linear_combination -(c : ℚ) * q.den_mul_eq_num⟩
omit algebraic_height_properties
theorem ackIterate_add (a b R : ℕ) : A a (A b R) = A (a + b) R := (Function.iterate_add_apply _ _ _ _).symm
theorem output (w : realFiberWitnesses) (mem_roots_map_of_eval_eq_zero : coordinateHeightTransfer) (B : ScaleAtLeast65536 R) {β : Type} [FiniteCoords ℝ β] [levelPowerOperator (hcLe3 B) (lexKey ℝ β) i] {S : β → Prop} (h : IsBoundedDefinable realOrder (hcLe3 B) (fun _ => S) i) {x : β} (m : S x)
    (c : {x | S x}.Countable) : smallCols ℝ (hcLe3 B) x (i + 5) := by
  have := (w Unit β _ ((hcLe3 B).exists_model_with_given_periods (i + 2)) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (fun _ p => S p.2) (h.comp (Unit × β) Prod.snd _).up.h () () x m).2 c
  rw [show A 2 ((hcLe3 B).affineLineGrading (i + 2)) = (hcLe3 B).affineLineGrading (i + 4) from (ackIterate_add 2 (i + 2) R).trans (congrArg (A · R) (by omega))] at this
  exact ⟨((hcLe3 B).succ_of_scale_by_q (i + 4)).symm ▸ mem_roots_map_of_eval_eq_zero.2.1 Unit β _ ((hcLe3 B).exists_model_with_given_periods (i + 4)) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) () x (·.elim) this.1⟩
end ShimuraComponentBounds.E
