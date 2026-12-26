/- Reading edition
Combines bounds on exponents, variable weights, and certificate depth to verify the form
conditions for variable powers and relation polynomials.
-/

import P.Arithmetic.S.SlopeOnePeriodConstructionStatements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.One.ConstraintFormBounds
open MvPolynomial HeightElimination ArithmeticCore.Gadget ArithmeticCore.Gadget.LocalCertificateExistence

theorem exponent_le_sq {r : ℕ} (f : RelationIndex3 r) : f.e ≤ r ^ 2 := by
  obtain ⟨j, _ | i⟩ := f
  · exact Nat.le_self_pow two_ne_zero r
  · exact i.2

theorem loss_weight_pos_le_quadratic {r : ℕ} (q : Constraint r) : 0 < lossWeight r q ∧ lossWeight r q ≤ 12 * r ^ 2 + 9 := by
  have h := Nat.le_self_pow two_ne_zero r
  rcases q with i | ⟨⟨j, _ | i⟩, s⟩
  · exact ⟨one_pos, by show 1 ≤ _; omega⟩
  · fin_cases s
    · show 0 < 1 ∧ 1 ≤ _; omega
    · show 0 < 2 ∧ 2 ≤ _; omega
    · show 0 < r + 1 ∧ r + 1 ≤ _; omega
  · have := i.2
    fin_cases s
    · show 0 < 4 ∧ 4 ≤ _; omega
    · show 0 < 8 * ((i : ℕ) + 1) + 9 ∧ 8 * ((i : ℕ) + 1) + 9 ≤ _; omega
    · show 0 < 12 * ((i : ℕ) + 1) + 8 ∧ 12 * ((i : ℕ) + 1) + 8 ≤ _; omega

theorem DegreeEstimates3 (t : ℕ) : 324 ≤ clippedFloor t ^ 2 ∧
    baseMultiplicity (certificateDepth 3 (certificateLevel t)) * certificateLevel t ≤ auxiliaryDegreeAllowance (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) ∧
    auxiliaryDegreeAllowance (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) ≤ depthScaledWeightBound (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) ∧
    1 ≤ depthScaledWeightBound (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) ∧
    20 * clippedFloor t ^ 2 * depthScaledWeightBound (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) ≤ certificateWeightBound t := by
  refine ⟨Nat.pow_le_pow_left (show 18 ≤ clippedFloor t by unfold clippedFloor exponentR2; omega) 2,
    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ two_pos) (Nat.le_add_right _ _), Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    ?_, Nat.le_add_right _ _⟩
  unfold depthScaledWeightBound auxiliaryDegreeAllowance baseMultiplicity rootAuxiliaryOffset
  exact Nat.succ_le_of_lt (by positivity)

theorem twenty_mul_clipped_sq_le_degree (t : ℕ) : 20 * clippedFloor t ^ 2 ≤ certificateWeightBound t :=
  (Nat.le_mul_of_pos_right _ (DegreeEstimates3 t).2.2.2.1).trans (DegreeEstimates3 t).2.2.2.2

theorem loss_weight_pos_le_certificate_weight_bound (t : ℕ) (q : Constraint (clippedFloor t)) : 0 < lossWeight (clippedFloor t) q ∧ lossWeight (clippedFloor t) q ≤ certificateWeightBound t := by
  have h₁ := loss_weight_pos_le_quadratic q
  have h₂ := twenty_mul_clipped_sq_le_degree t
  have h₃ := (DegreeEstimates3 t).1
  omega

theorem depth_scaled_weight_le_degree (t : ℕ) : depthScaledWeightBound (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) ≤ certificateWeightBound t :=
  (Nat.le_mul_of_pos_left _ (by have := (DegreeEstimates3 t).1; omega)).trans (DegreeEstimates3 t).2.2.2.2

theorem exponent_le_certificate_weight_bound (t : ℕ) (f : RelationIndex3 (clippedFloor t)) : f.multiplicityExponent (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) ≤ certificateWeightBound t := by
  obtain ⟨-, h₁, h₂, -, h₃⟩ := DegreeEstimates3 t
  refine ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
    (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (exponent_le_sq f)))))).trans (le_trans ?_ h₃)
  rw [mul_left_comm]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) (h₁.trans h₂)

private theorem abs_coeff_monomial_le_one {ι : Type} (s a : ι →₀ ℕ) {c : ℤ} (hc : |c| ≤ 1) : |(monomial s c).coeff a| ≤ 1 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · simp

theorem is_form_variable_pow (t : ℕ) (q : Constraint (clippedFloor t)) {n : ℕ} (hn : n ≤ certificateWeightBound t) :
    BoundedWeightedHomogeneous (certificateWeightBound t) (lossWeight (clippedFloor t)) (X q ^ n) (n * lossWeight (clippedFloor t) q) := by
  refine ⟨(totalDegree_X_pow q n).trans_le hn, fun a => ?_, (isWeightedHomogeneous_X ℤ _ q).pow n, ?_⟩
  · rw [X_pow_eq_monomial]
    exact (abs_coeff_monomial_le_one _ a (by simp)).trans (one_le_pow₀ one_le_two)
  · rw [sq]
    exact Nat.mul_le_mul hn (loss_weight_pos_le_certificate_weight_bound t q).2

theorem is_form_relation_poly (t : ℕ) (f : RelationIndex3 (clippedFloor t)) :
    BoundedWeightedHomogeneous (certificateWeightBound t) (lossWeight (clippedFloor t)) f.constraintPolynomial (f.lossWeight 2 + 1) := by
  have h₁ := twenty_mul_clipped_sq_le_degree t
  have h₂ := (DegreeEstimates3 t).1
  have h₃ := exponent_le_sq f
  have h₄ : f.lossWeight 2 ≤ 12 * clippedFloor t ^ 2 + 9 := (loss_weight_pos_le_quadratic (.inr (f, 2))).2
  have hw : f.e * f.lossWeight 0 + f.lossWeight 1 = f.lossWeight 2 + 1 := by
    obtain ⟨j, _ | i⟩ := f
    · show clippedFloor t * 1 + 2 = clippedFloor t + 1 + 1
      omega
    · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
      omega
  have hrel : f.constraintPolynomial = monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 1) 1) 1 +
      monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 0) 1) (-periodSlopes f.1) +
      monomial (Finsupp.single (.inr (f, 0)) f.e + Finsupp.single (.inr (f, 1)) 1) (-1) := by
    simp only [RelationIndex3.constraintPolynomial, joinedRays, monomial_single_add, ← C_mul_X_pow_eq_monomial, map_neg, map_one, eq_intCast,
      Int.cast_one]
    ring
  have hAbsLeOne : |-periodSlopes f.1| ≤ 1 := by
    generalize f.1 = j
    fin_cases j <;> simp [periodSlopes]
  have hStep : ∀ (x y : Constraint (clippedFloor t)) (i : ℕ) (c : ℤ), i + 1 ≤ certificateWeightBound t →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).totalDegree ≤ certificateWeightBound t := fun x y i c h =>
    (totalDegree_monomial_le _ _).trans (by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      exact h)
  have hhom : ∀ (x y : Constraint (clippedFloor t)) (i : ℕ) (c : ℤ), i * lossWeight (clippedFloor t) x + lossWeight (clippedFloor t) y = f.lossWeight 2 + 1 →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).IsWeightedHomogeneous (lossWeight (clippedFloor t)) (f.lossWeight 2 + 1) :=
    fun x y i c h => isWeightedHomogeneous_monomial _ _ _ (by
      rw [map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, one_smul, h])
  rw [hrel]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (hStep _ _ _ _ (by omega)) (hStep _ _ _ _ (by omega)))) (hStep _ _ _ _ (by omega))), fun a => ?_,
    ((hhom _ _ _ _ (by rw [one_mul]; rfl)).add (hhom _ _ _ _ (by rw [one_mul]; rfl))).add (hhom _ _ _ _ hw),
    le_trans (by omega) (Nat.le_self_pow two_ne_zero _)⟩
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (abs_coeff_monomial_le_one _ a (by simp))
    (abs_coeff_monomial_le_one _ a hAbsLeOne)) (abs_coeff_monomial_le_one _ a (by simp))).trans ?_)
  exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (show 2 ≤ certificateWeightBound t by omega))

end ArithmeticCore.Flat.One.ConstraintFormBounds
