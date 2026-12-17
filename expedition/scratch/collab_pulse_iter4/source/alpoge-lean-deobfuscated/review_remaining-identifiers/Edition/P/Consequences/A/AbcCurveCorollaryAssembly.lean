/- Reading edition
Assembles corollaries by feeding previously proved abc consequences, height comparisons
and period bounds into hypothesis-driven implications about invariants, Faltings heights
and conductors.
-/

module
public import P.Consequences.E.ExplicitAbcCorollaryDependencies
public import P.Consequences.N.NumberFieldAbcToSzpiroAndJHeight
public import P.Consequences.M.MainCurveTheorems
public import P.Consequences.F.FaltingsToNaturalInequalityDefinitions
public import P.Consequences.T.TripleCurveInvariants

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem invariant_power_bound_of_natural :
    ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → AbcInequalityAt ε K → ExplicitInvariantPowerBound ε K :=
  fun ε K hε hε' hK h ↦ invariant_power_of_radical_power ε K hε hε' hK minimal_model_common_scale_bound
    (gcd_scaled_abc_implies_radical_bound ε K hε hε' hK (abc_bound_implies_gcd_scaled_bound ε K h))

private theorem pointwise_abc_curve_height_bound2 : PointwiseAbcCurveHeightBound :=
  pointwise_abc_curve_height_bound divAt_six_of_minimal_invariants local_bound_of_minimal_model_bound invariant_bounds_of_normalized_j
    exceptional_j_discriminant_bound disc_and_archimedean_j_height_bound global_estimate_of_local_and_abc

private theorem faltings_height_upper_comparison2 : FaltingsHeightUpperComparison :=
  faltings_height_upper_comparison complex_period_integrability complex_period_lower_of_integrability faltings_comparison_of_period_lower

theorem hall_route_corollary (h : FirstPrimaryOfHallInputs) : NaturalAbcImpliesFirstPrimary :=
  h abc_bound_implies_gcd_scaled_bound gcd_scaled_abc_radical_power_bound

theorem primitive_radical_route_corollary (h : SecondPrimaryOfRadicalInputs) : NaturalAbcImpliesSecondPrimary :=
  h abc_bound_implies_gcd_scaled_bound gcd_scaled_abc_implies_radical_bound

theorem invariant_bound_route_corollary (h : ThirdPrimaryOfInvariantInputs) : NaturalAbcImpliesThirdPrimary :=
  h abc_bound_implies_gcd_scaled_bound gcd_scaled_abc_implies_radical_bound minimal_model_common_scale_bound invariant_power_of_radical_power

theorem invariant_route_first_corollary (hThird12 : ThirdPrimaryOfInvariantInputs) (h : ThirdPrimaryImpliesAltAndFourth) :
    NaturalAbcImpliesThirdPrimaryAlt :=
  (h (invariant_bound_route_corollary hThird12)).1

theorem invariant_route_second_corollary (hThird12 : ThirdPrimaryOfInvariantInputs) (h : ThirdPrimaryImpliesAltAndFourth) :
    NaturalAbcImpliesFourthPrimary :=
  (h (invariant_bound_route_corollary hThird12)).2

theorem explicit_faltings_corollary (h : FifthPrimaryOfFaltingsBound) : NaturalAbcImpliesFifthPrimary :=
  h explicit_abc_faltings_bound

theorem period_route_corollary (h : SixthPrimaryOfPeriodAndPowerBounds) : NaturalAbcImpliesSixthPrimary :=
  h (real_period_lower_bound real_period_integrability real_lower_bound_of_integrability)
    (lattice_period_lower_bound2 even_eisenstein_recurrence period_lower_bound) invariant_power_bound_of_natural

theorem divisibility_invariant_corollary (hDiv : ExplicitDivisorCountBound) (hThird12 : ThirdPrimaryOfInvariantInputs)
    (h : SeventhPrimaryOfDivisorAndThird) : NaturalAbcImpliesSeventhPrimary :=
  h hDiv (invariant_bound_route_corollary hThird12)

theorem disc_j_height_corollary (h : SecondarySharpOfUniformInputs) : UniformAbcImpliesSecondarySharp :=
  h disc_j_height_bound_of_aux (local_bound_of_minimal_model_bound divAt_six_of_minimal_invariants) invariant_bounds_of_normalized_j
    exceptional_j_discriminant_bound

theorem normalized_j_height_corollary (h : FieldSzpiroAndJOfSharpInputs) :
    SharpAbcImpliesFieldSzpiroAndJ :=
  h normalized_j_height_bound_of_aux (local_bound_of_minimal_model_bound divAt_six_of_minimal_invariants) invariant_bounds_of_normalized_j
    exceptional_j_discriminant_bound

theorem pointwise_faltings_corollary (h : SecondaryAltOfHeightComparisons) : UniformAbcImpliesSecondaryAlt :=
  h pointwise_abc_curve_height_bound2 faltings_height_upper_comparison2

theorem pointwise_faltings_variant (h : GeneralisedSzpiroOfHeightComparisons) :
    SharpAbcImpliesGeneralisedSzpiro :=
  h pointwise_abc_curve_height_bound2 faltings_height_upper_comparison2

theorem conductor_height_corollary (hInput45 : SecondarySharpOfUniformInputs)
    (h : SecondaryThirdOfSharpCompanion) : UniformAbcImpliesSecondaryThird :=
  fun A hA ↦ h A (disc_j_height_corollary hInput45 A hA).2

theorem natural_inequality_via_minimal_curve (hPeriod9 : ComplexPeriodUpperBound2) (hMinimalCurve : MinimalCurveBoundOfPeriodBounds)
    (h : NaturalInequalityOfMinimalCurveBound) : NaturalInequalityOfFifthPrimary :=
  h (hMinimalCurve exists_minimal_triple_curve complex_period_lower_bound hPeriod9)

end ArithmeticResults
