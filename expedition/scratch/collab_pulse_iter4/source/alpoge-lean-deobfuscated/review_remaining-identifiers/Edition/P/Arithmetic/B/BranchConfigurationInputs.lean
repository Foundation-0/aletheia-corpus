/- Reading edition
Supplies the height bound for four nonzero terms summing to zero without pairwise
cancellation. Other results here provide radical and function field inputs for the octic
arguments.
-/

import P.Arithmetic.F.FourTermHeightBoundsOverNumberFields
import P.Arithmetic.P.PlaneOcticReductionStatements

namespace ArithmeticCore.PlaneOctic2
open ArithmeticResults

theorem pairing_radical_bound : PrimitiveSumRadicalBound := FourPointHypotheses.height_bound_number_field

theorem four_nonzero_terms_height_bound : FourNonzeroTermsHeightBound := fun _ _ _ N h7 hArg c x p => FourPointHypotheses.exponent_mul_logHeight_le_ack N h7 hArg c x p

theorem low : LowGenusCurveModelDichotomy := fun k L _ _ _ _ _ h g => FourPointHypotheses.low_genus_model_exists k L h g (QuadrilateralBound.CurveReduction2.curve_function_field_has_parameter h)

theorem quadratic_model_genus_formula : PadicCubicGrowth.QuadraticModelGenusFormula :=
  FourPointHypotheses.quadratic_cover_case (Curves2.integral_basis_corollaries_reduction Curves2.exists_two_chart_integral_basis Curves2.trace_dual_denominator_bounds (Curves2.differential_basis_of_trace_duality Curves2.trace_dual_denominator_bounds)).1

theorem transcendental_parameter_input : CurveSpaceFiniteDimensional := by
  intro k L _ _ _ _ h
  obtain ⟨t, ht, -⟩ := h.1
  obtain ⟨B, -⟩ := Curves2.exists_two_chart_integral_basis k L h t ht
  obtain ⟨-, h1, -, -, h2⟩ := Curves2.differential_basis_of_trace_duality Curves2.trace_dual_denominator_bounds k L B
  let φ := (LinearMap.toSpanSingleton L _ (KaehlerDifferential.D k L B.t)).restrictScalars k
  have := FiniteDimensional.span_of_finite k (Set.finite_range B.s)
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span k (Set.range B.s)).map φ) fun ω hω => ?_
  obtain ⟨s, rfl⟩ := h2.2 ω
  exact ⟨s, h1 s hω, rfl⟩

end ArithmeticCore.PlaneOctic2
