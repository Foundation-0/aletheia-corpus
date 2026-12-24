/- Reading edition
Gives Ackermann-type explicit bounds on heights and integer sizes for four-term vanishing
sums with seventh or higher powers, deducing finiteness of such solutions over number
fields and ℤ.
-/

import P.Arithmetic.F.FourPointHypothesesAssembly
import P.Arithmetic.F.FourTermPowerEquationOverIntegers
import P.Arithmetic.T.TwistedPowerFinitenessReduction
import P.Arithmetic.C.ClosedFormAckermannDiophantineBoundsPart2
import P.Arithmetic.E.EffectiveAbcFromExplicitVanishingBounds
import P.Vojta.A.AckermannBoundsForEffectiveGrowth
import P.Consequences.C.ComputableAbcConstantsForPolynomials
import P.Consequences.E.EffectiveShearAndResultantBounds
import P.Consequences.S.SmallHeightAlgebraicSolutions
import P.Consequences.D.DiscriminantAndNorthcottBoundsPart2
import P.Arithmetic.N.NumberFieldHeightAndCurveTransfers
import P.Arithmetic.A.AckermannHeightBoundForQuadruples
import P.Arithmetic.I.InfinitelyManySexticSolutions
import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.Q.QuarticDescentAndFourthPowerObstruction
import P.Arithmetic.R.RatioPlacesHeightBound
import P.Arithmetic.B.BoundedIrreducibleFrameConstruction
import P.Arithmetic.B.BoundedExceptionalProjectionPolynomial
import P.Arithmetic.C.ComplexCurveFactorFunctionFields
import P.Arithmetic.C.ComplexCurvePlacesAndDiophantineBounds
import P.Arithmetic.P.PlaneCurveValuationsAndIntegralBounds
import P.Arithmetic.E.ExceptionalEighthPowerSpecialization
import P.Arithmetic.F.FrameSystemDescentToNumberFields
import P.Arithmetic.B.BoundedPolynomialRelationsUnderBaseChange
import P.Arithmetic.N.NormalizedPlaceCountUnderExtension
import P.Arithmetic.F.FrameValuationsAndHeightBounds
import P.Arithmetic.F.FrameAndPolynomialRootHeightBounds
import P.Arithmetic.U.UniformCountConsequencesAssembly

namespace ArithmeticCore.FourPointHypotheses
open ArithmeticCore.V.Vojta ArithmeticResults ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field EffectiveDiophantineBounds2.Closed2 NumberField IsDedekindDomain Height Module

theorem sum_eq_zero_of_special_form {R : Type} [Field R] {u : Fin 4 → R} (h : GaussNorm.OctavicParametrization u) : ∑ i, u i = 0 := by
  obtain ⟨σ, α, A, B, C, E, a, h0, h1, h2, h3, e, e'⟩ := h
  have p : ∀ x y : R, x ^ 8 + y ^ 8 =
      (x ^ 2 + y ^ 2) ^ 4 - 4 * (x * y) ^ 2 * (x ^ 2 + y ^ 2) ^ 2 + 2 * (x * y) ^ 4 := fun x y => by ring
  have p1 := p A B
  have p2 := p C E
  rw [e] at p1
  rw [e'] at p2
  rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
  linear_combination p1 - p2 - h0 - h1 + h2 + h3 + ((C * E) ^ 4 - (A * B) ^ 4) * a

def iteratedTowerGrowth : ℕ → ℕ := jump2^[2] fun b => (b + 2) ^ (b + 2)

theorem auxLogBound_le_ack (b : ℕ) : iteratedTowerGrowth b ≤ ack 12 b :=
  (iterate_amplify_le_ack_iterate ExplicitInequalities2.self_pow_le_iterate_ack_four 2 b).trans ((ExplicitInequalities2.iterate_ack_le_ack_succ2 6 5 b).trans (ExplicitInequalities2.ack_add_right_le_add_left 7 b 5))

theorem jump_iterate_properties {G : ℕ → ℕ} (h : Good G) :
    ExplicitInequalities2.BoundedNumberFieldZero (jump2^[2] G) ∧ BoundedCommonExtension fun m => jump2^[2] G m * (2 * m + 3) :=
  have hJumpOne : IteratedLift 1 G (jump2^[1] G) := ⟨h, fun _ => le_rfl⟩
  have hJumpTwo : IteratedLift 1 (jump2^[1] G) (jump2^[2] G) := ⟨h.jump_iterate_step_bounded 1, fun _ => le_rfl⟩
  ⟨IntegralPointCounting.small_solution_of_lift _ _ hJumpTwo (Curves2.discriminant_and_northcott_bounds _ _ hJumpOne.lift) (IntegralPointCounting.elimination_bounds_of_lift _ _ hJumpOne.lift),
    field_bound_of_monotone_curve_bound (h.jump_iterate_step_bounded 2).1 (Curves2.discriminant_and_northcott_bounds _ _ hJumpTwo.lift)⟩

theorem uniform_count_consequences_hold : HeightBoundStatement2 ackTwelveBound (growthValue ackTwelveBound) iteratedTowerGrowth (fun m => iteratedTowerGrowth m * (2 * m + 3))
    (composedConstUniform polynomialTransferDenominator polynomialTransferConstant E.explicitTotalBound) :=
  have j := jump_iterate_properties (G := fun b => (b + 2) ^ (b + 2)) ⟨fun a b h =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun _ => le_rfl⟩
  uniform_count_consequences_of_bounds _ _ _ _ _ (of_effective_form ack_twelve_bounds_bundle.2.2.1) (linear_discriminant_bound_of_corollary (linear_disc_poly_bound_of_abc explicit_height_conductor_bound)) j.1 j.2 height_invariant_under_embedding
    ratio_place_height_bound bounded_frame_of_polynomial_relation frame_reduction split_frame_into_complex_charts (approximation_dichotomy_of_curve_inputs four_polynomial_degree_bound_char_zero low_genus_model_exists function_field_main_theorem) diophantine_conclusion_of_few_options
    generic_relation_specialization frame_descends_to_number_field growth_parameters_map normalized_count_le_under_embedding frame_bound_of_auxiliary_relations frame_and_root_height_bounds

theorem ackBound_three_eq : ackTwelveBound 3 = ack 12 8 := congrArg (ack 12) (rfl : 3 + 5 = 8)

theorem ack_bound_holds : AckermannQuadrupleHeightBound :=
  ackermann_height_of_uniform_count auxLogBound_le_ack (fun d n => (E.height_constant_le_ninefold_tower d n).trans (tower_le_ack_four 9 _)) ackBound_three_eq
    (fun d => congrArg (ack 12) (by omega : 3 + d + 5 = d + 8)) uniform_count_consequences_hold

theorem valuation_pattern_finiteness : ExceptionalValuationFiniteness := exceptional_quadruple_finiteness _ (linear_discriminant_bound_of_corollary (linear_disc_poly_bound_of_abc explicit_height_conductor_bound))

theorem height_bound_number_field (F : Type) [Field F] [NumberField F] (s : Fin 4 → F) (h : NondegenerateZeroSum s) :
    (GaussNorm.OctavicParametrization fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
      logHeight s ≤ ack 13 28 * smallOrderCount s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  ack_bound_holds F s h

theorem integer_power_solutions_finite : Field.BasicProperties := number_field_power_bound_reduction _ _ _ _ _ uniform_count_consequences_hold valuation_pattern_finiteness

theorem height_bound_twisted_powers (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (c x : Fin 4 → F)
    (h : NondegenerateZeroSum fun i => c i * x i ^ N) :
    (GaussNorm.OctavicParametrization fun i => algebraMap F (AlgebraicClosure F) (c i * x i ^ N)) ∨ logHeight (fun i => c i * x i ^ N) ≤
      ack 13 28 * (primeLogNormSum fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) +
        ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  (height_bound_number_field F _ h).imp_right fun a => a.trans (add_le_add (mul_le_mul_of_nonneg_left (by
    simpa only [div_one] using count_le_bad_coefficient_places (t := 1) hN fun i => (div_one _).trans_ne (h.2.1 i))
      (Nat.cast_nonneg _)) le_rfl)

theorem twisted_power_solutions_finite (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (hMulLe33 : N ≠ 8) (c : Fin 4 → F) :
    {x : Fin 4 → F | x 0 = 1 ∧ NondegenerateZeroSum fun i => c i * x i ^ N}.Finite :=
  finite_of_height_inequality (Nat.cast_nonneg _) valuation_pattern_finiteness hN hMulLe33 (height_bound_number_field F)

theorem rational_height_bound {A : ℕ} {B : ℕ → ℕ} {s : Fin 4 → ℚ} (p : NondegenerateZeroSum s)
    (h : (GaussNorm.OctavicParametrization fun i => algebraMap ℚ (AlgebraicClosure ℚ) (s i)) ∨
      logHeight s ≤ A * smallOrderCount s + B (finrank ℚ ℚ + 28) * (1 + Real.log |(discr ℚ : ℝ)|)) :
    logHeight s ≤ A * smallOrderCount s + B 29 := by
  simpa [discr_rat] using h.resolve_left (by simpa only [eq_ratCast] using ExplicitInequalities2.fourth_power_obstruction _ s p)

theorem le_three_mul_pow_of_le {A B R n : ℕ} (hA : A ≤ B) (hR : R ≠ 0) (h : n ≤ 3 ^ B * R ^ A) : n ≤ (3 * R) ^ B :=
  h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) hA)).trans_eq (mul_pow 3 R B).symm)

theorem abs_le_of_primitive_solution (s : Fin 4 → ℤ) (h : NondegenerateZeroSum s) (hg : Finset.univ.gcd s = 1) (i : Fin 4) :
    (s i).natAbs ≤ (3 * ExplicitInequalities2.radicalOfValuationsBelowSeven s) ^ ack 13 29 :=
  le_three_mul_pow_of_le (ack_mono_right 13 (Nat.le_succ 28)) (Finset.prod_ne_zero_iff.2 fun l hl =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter l hl)).ne_zero)
    (natAbs_le_of_smooth_orbit (fun s p => rational_height_bound (B := ack 13) p (height_bound_number_field ℚ s p)) s h hg i)

theorem abs_term_le_of_coprime_powers (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ) (hk : ∀ i, 7 ≤ k i) (h : NondegenerateZeroSum fun i => c i * x i ^ k i)
    (hg : Finset.univ.gcd x = 1) (i : Fin 4) : (c i * x i ^ k i).natAbs ≤ (3 * (∏ j, c j).natAbs) ^ ack 13 29 :=
  le_three_mul_pow_of_le (Nat.succ_le_of_lt (ack_strictMono_right 13 (Nat.lt_succ_self 28)))
    (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => left_ne_zero_of_mul (h.2.1 j)))
    (term_natAbs_le_of_coprime_solution (fun s p => rational_height_bound (B := ack 13) p (height_bound_number_field ℚ s p)) c x k hk h hg i)

end ArithmeticCore.FourPointHypotheses
