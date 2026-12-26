/- Reading edition
Shows that an irreducible curve with a nonconstant polynomial parametrization admits a
polynomial parametrization covering all but finitely many integer points at integer
parameters.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice
public import P.Arithmetic.B.BinaryEliminationAndFiniteIntersections
public import P.Arithmetic.P.PolynomialParametrizationIdentities
public import P.Arithmetic.C.CoefficientDegreeFromDifferenceDivisibility
public import P.Arithmetic.P.PolynomialGeneratorAndReparametrization

@[expose] public section

noncomputable section

namespace ArithmeticCore.Deduction2.BinaryValues2

open MvPolynomial
open scoped Polynomial

theorem integral_parametrization_cofinite : RationalCurveParam := by
  intro G p q hG hpq hAevalZero
  obtain ⟨c, p₁, q₁, A, B, hc, rfl, rfl, hB, hAB⟩ := RationalCurveParam.PolynomialParametrization2.exists_common_right_factor_with_inverse hpq
  have hG₁ : aeval ![p₁, q₁] G = 0 := by
    apply RationalCurveParam.PolynomialParametrization2.eq_zero_of_comp_eq_zero hc
    rw [← RationalCurveParam.PolynomialParametrization2.aeval_comp_pair_eq_comp_aeval]
    exact hAevalZero
  have hDegreePosOr : 0 < p₁.natDegree ∨ 0 < q₁.natDegree := by
    rcases hpq with h | h
    · left
      rw [Polynomial.natDegree_comp] at h
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    · right
      rw [Polynomial.natDegree_comp] at h
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  have hGNotDvd : ¬ G ∣ B := by
    rintro ⟨K, rfl⟩
    exact hB (by rw [map_mul, hG₁, zero_mul])
  have hU : ∀ (w : ℚ[X]) (j : Fin 2), ![p₁, q₁] j = w →
      G ∣ RationalCurveParam.PolynomialParametrization2.homogenizeAt5 w A B - X j * B ^ w.natDegree := by
    intro w j hj
    apply RationalCurveParam.PolynomialParametrization2.dvd_of_common_parametrization hG hDegreePosOr hG₁
    rw [map_sub, RationalCurveParam.PolynomialParametrization2.map_homogenize_at_of_eq_mul _ w A B Polynomial.X hAB, map_mul, map_pow,
      aeval_X, hj,
      Polynomial.aeval_X_left_apply]
    ring
  obtain ⟨w, hw, i, hi⟩ : ∃ w : ℚ[X], 0 < w.natDegree ∧ ∃ i : Fin 2, ![p₁, q₁] i = w := by
    rcases hDegreePosOr with h | h
    exacts [⟨p₁, h, 0, rfl⟩, ⟨q₁, h, 1, rfl⟩]
  obtain ⟨a, ha, hden⟩ := RationalCurveParam.PolynomialParametrization2.exists_denominator_for_integral_values w hw
  refine ⟨p₁.comp (Polynomial.C a⁻¹ * Polynomial.X), q₁.comp (Polynomial.C a⁻¹ * Polynomial.X),
    (RationalCurveParam.PolynomialParametrization2.finite_common_integer_zeros hG hGNotDvd).toFinset, ?_⟩
  intro z hz hzNotMem
  have hBValNe : val B z ≠ 0 := fun h => hzNotMem ((Set.Finite.mem_toFinset _).2 ⟨hz, h⟩)
  have hf : ∀ F : BinaryPolynomial2, aeval ![(z.1 : ℚ), (z.2 : ℚ)] F = val F z := fun _ => rfl
  have key : ∀ (w' : ℚ[X]) (j : Fin 2), ![p₁, q₁] j = w' →
      w'.eval (val A z / val B z) = ![(z.1 : ℚ), (z.2 : ℚ)] j := by
    intro w' j hj
    obtain ⟨K, hK⟩ := hU w' j hj
    have h0 := congrArg (aeval ![(z.1 : ℚ), (z.2 : ℚ)]) hK
    rw [map_mul, hf G, hz, zero_mul, map_sub,
      RationalCurveParam.PolynomialParametrization2.map_homogenize_at_of_eq_mul _ w' A B (val A z / val B z)
        (by rw [hf, hf, div_mul_cancel₀ _ hBValNe]),
      map_mul, map_pow, aeval_X, hf B, Polynomial.coe_aeval_eq_eval] at h0
    have h1 : (Polynomial.eval (val A z / val B z) w' - ![(z.1 : ℚ), (z.2 : ℚ)] j) *
        val B z ^ w'.natDegree = 0 := by
      rw [← h0]
      ring
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact sub_eq_zero.1 h0
    · exact absurd (pow_eq_zero_iff'.1 h0).1 hBValNe
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (t : ℚ) = a * (val A z / val B z) := by
    refine hden _ (![z.1, z.2] i) ?_
    rw [key w i hi]
    fin_cases i <;> simp
  refine ⟨t, ?_⟩
  have hτ : a⁻¹ * (t : ℚ) = val A z / val B z := by
    rw [ht, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hτ]
  rw [key p₁ 0 rfl, key q₁ 1 rfl]
  simp

end ArithmeticCore.Deduction2.BinaryValues2
