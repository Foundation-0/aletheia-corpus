/- Reading edition
Relates the pole degree of a function to its order at its only pole, and shows the
weighted plane equation is monic of degree a in one variable and b in the other after
normalization.
-/

import P.Arithmetic.B.BivariateEvaluationRegularity
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.curve2.PlaneCurveGenus

open ArithmeticCore.ValuedFunctionFields Polynomial

theorem degree_eq_of_unique_pole {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : FunctionFieldInputs) (P : Place5 k F) (t : F) (n : ℕ) (hn : 1 ≤ n) (hP : P.order3 t = -n)
    (hreg : ∀ Q : Place5 k F, Q ≠ P → Q.OrderAtLeast3 0 t) : (principalDivisor k t).poleDegree = n := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [Place5.valuation_order_zero] at hP
    omega
  unfold Divisor2.poleDegree
  rw [Finsupp.sum_eq_single P]
  · rw [principal_divisor_apply2 hL.finiteSupport2 ht, hP]
    omega
  · intro Q _ hQ
    rw [principal_divisor_apply2 hL.finiteSupport2 ht]
    have := (hreg Q hQ).resolve_left ht
    omega
  · intro _
    simp

private theorem weight_lt_of_ne_endpoint {a b : ℕ} (ha : 1 ≤ a) (hab : a.Coprime b) {p : ℕ × ℕ}
    (hp : p ∈ curve2.le_ack_five_factorial_add a b) (hNonzero : p ≠ (b, 0)) : a * p.1 + b * p.2 < a * b := by
  simp only [curve2.le_ack_five_factorial_add, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨⟨_, hj⟩, hle⟩ := hp
  refine lt_of_le_of_ne hle fun heq => hNonzero ?_
  have hdvd : a ∣ p.2 * b := by
    refine ⟨b - p.1, ?_⟩
    rw [Nat.mul_sub, ← heq, Nat.add_sub_cancel_left, mul_comm]
  have hj0 : p.2 = 0 := by
    by_contra h0
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (hab.dvd_of_dvd_mul_right hdvd)) (by omega)
  rw [hj0, mul_zero, add_zero] at heq
  have hi : p.1 = b := Nat.eq_of_mul_eq_mul_left (by omega) heq
  exact Prod.ext hi hj0

theorem leading_coeff_ne_zero_of_presentation {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : FunctionFieldInputs) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : Place5 k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : curve2.OnePlacePlaneModel F a b c x y P) :
    c (b, 0) ≠ 0 := by
  intro h0
  have hx0 : x ≠ 0 := by
    intro hx
    have := hIs.pole.1
    rw [hx, Place5.valuation_order_zero] at this
    omega
  have hy0 : y ≠ 0 := by
    intro hy
    have := hIs.pole.2
    rw [hy, Place5.valuation_order_zero] at this
    omega
  have heq : y ^ a + ∑ p ∈ curve2.le_ack_five_factorial_add a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0 := by
    have := hIs.eq
    simpa only [curve2.planeCurvePolynomial, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] using this
  have hS : P.OrderAtLeast3 (1 - ((a * b : ℕ) : ℤ))
      (∑ p ∈ curve2.le_ack_five_factorial_add a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) := by
    refine P.bounded_sum27 hL.dualSpan _ _ _ fun p hp => ?_
    by_cases hp0 : p = (b, 0)
    · subst hp0
      exact Or.inl (by simp [h0])
    have hlt := weight_lt_of_ne_endpoint (by omega) hab hp hp0
    have hxp : P.OrderAtLeast3 ((p.1 : ℤ) * -a) (x ^ p.1) :=
      Or.inr (le_of_eq (by rw [P.order_pow18 hL.existence3 hx0, hIs.pole.1]))
    have hyp : P.OrderAtLeast3 ((p.2 : ℤ) * -b) (y ^ p.2) :=
      Or.inr (le_of_eq (by rw [P.order_pow18 hL.existence3 hy0, hIs.pole.2]))
    refine P.bounded_mono232 ?_ (P.bounded_mul67 hL.existence3 (P.bounded_mul67 hL.existence3 (P.ordGe_zero_algebraMap hL.valZero _) hxp) hyp)
    have : ((a * p.1 + b * p.2 + 1 : ℕ) : ℤ) ≤ ((a * b : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this ⊢
    nlinarith
  have hya : P.order3 (y ^ a) = (a : ℤ) * -b := by rw [P.order_pow18 hL.existence3 hy0, hIs.pole.2]
  have hneg : y ^ a = -∑ p ∈ curve2.le_ack_five_factorial_add a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 :=
    eq_neg_of_add_eq_zero_left heq
  have hSumNe : (∑ p ∈ curve2.le_ack_five_factorial_add a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) ≠ 0 := by
    intro hz
    rw [hz, neg_zero] at hneg
    exact pow_ne_zero a hy0 hneg
  have h1 := hS.resolve_left hSumNe
  rw [← P.order_neg10 hL.existence3, ← hneg, hya] at h1
  push_cast at h1
  nlinarith

theorem polyInVar_one_monic_natDegree {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) :
    (polyInVar 1 (curve2.planeCurvePolynomial a b c)).Monic ∧ (polyInVar 1 (curve2.planeCurvePolynomial a b c)).natDegree = a := by
  have hExpand29 : polyInVar 1 (curve2.planeCurvePolynomial a b c) =
      X ^ a + ∑ p ∈ curve2.le_ack_five_factorial_add a b, C (C (c p) * X ^ p.1) * X ^ p.2 := by
    simp [polyInVar, curve2.planeCurvePolynomial, Polynomial.algebraMap_apply, C_mul, C_pow]
  have hSumDeg : (∑ p ∈ curve2.le_ack_five_factorial_add a b, C (C (c p) * X ^ p.1) * X ^ p.2).degree < (a : WithBot ℕ) := by
    rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [mem_degreeLT]
    simp only [curve2.le_ack_five_factorial_add, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hp.1.2)
  rw [hExpand29]
  refine ⟨monic_X_pow_add hSumDeg, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem polyInVar_zero_normalized_monic {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : c (b, 0) ≠ 0) :
    (polyInVar 0 (MvPolynomial.C (c (b, 0))⁻¹ * curve2.planeCurvePolynomial a b c)).Monic ∧
      (polyInVar 0 (MvPolynomial.C (c (b, 0))⁻¹ * curve2.planeCurvePolynomial a b c)).natDegree = b := by
  have hmem : ((b, 0) : ℕ × ℕ) ∈ curve2.le_ack_five_factorial_add a b := by
    simp only [curve2.le_ack_five_factorial_add, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  set R : (Polynomial k)[X] := C X ^ a + ∑ p ∈ (curve2.le_ack_five_factorial_add a b).erase (b, 0),
    C (C (c p)) * X ^ p.1 * C X ^ p.2 with hR
  have hExpand29 : polyInVar 0 (MvPolynomial.C (c (b, 0))⁻¹ * curve2.planeCurvePolynomial a b c) =
      X ^ b + C (C (c (b, 0))⁻¹) * R := by
    have h1 : polyInVar 0 (MvPolynomial.C (c (b, 0))⁻¹ * curve2.planeCurvePolynomial a b c) =
        C (C (c (b, 0))⁻¹) * (C X ^ a + ∑ p ∈ curve2.le_ack_five_factorial_add a b,
          C (C (c p)) * X ^ p.1 * C X ^ p.2) := by
      simp [polyInVar, curve2.planeCurvePolynomial, Polynomial.algebraMap_apply]
    have hInvMul : C (C (c (b, 0))⁻¹) * C (C (c (b, 0))) = (1 : (Polynomial k)[X]) := by
      rw [← C_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, C_1]
    rw [h1, ← Finset.add_sum_erase _ _ hmem, hR]
    linear_combination (X : (Polynomial k)[X]) ^ b * hInvMul
  have hRDeg : R.degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, hR]
    refine add_mem ?_ (Submodule.sum_mem _ fun p hp => ?_)
    · rw [mem_degreeLT, ← C_pow]
      exact (degree_C_le).trans_lt (by exact_mod_cast hb)
    · rw [mem_degreeLT, mul_right_comm, ← C_pow, ← C_mul]
      have hNonzero := Finset.ne_of_mem_erase hp
      have hp' := Finset.mem_of_mem_erase hp
      simp only [curve2.le_ack_five_factorial_add, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp'
      have hi : p.1 < b := by
        obtain ⟨⟨hi, _⟩, hle⟩ := hp'
        by_contra hControl4
        have hpb : p.1 = b := by omega
        have hj : p.2 = 0 := by
          rw [hpb] at hle
          by_contra hj
          have : b ≤ b * p.2 := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hj)
          nlinarith
        exact hNonzero (Prod.ext hpb hj)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hi)
  have hScaledDeg : (C (C (c (b, 0))⁻¹) * R).degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (mem_degreeLT.mpr hRDeg)
  rw [hExpand29]
  refine ⟨monic_X_pow_add hScaledDeg, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

end ArithmeticCore.ValuedFunctionFields.curve2.PlaneCurveGenus
