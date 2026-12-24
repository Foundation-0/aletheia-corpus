/- Reading edition
Combines uniform arithmetic estimates to derive explicit curve and section height bounds,
coefficient sharpness statements, prime selection results, and pointed curve existence.
-/

import P.GeometricBounds.C.ComputableUniformBoundsProof
import P.GeometricBounds.P.PointHeightCoefficientSharpness
import P.GeometricBounds.C.CofiniteGoodReductionProof
import P.GeometricBounds.T.ThreeStepMordellConeCorollaries
import P.GeometricBounds.P.PointedDifferentialHeightExplicit
import P.GeometricBounds.H.HyperellipticCurveExistence
import P.GeometricBounds.E.ExplicitPlaneCurveBounds
import P.GeometricBounds.S.SharpnessExamplesAssemblyPart2
import P.Curves.S.SectionHeightDependencyAssembly
import P.Curves.A.ArithmeticHeightBoundTranslations

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2

def EffectiveMixedShimuraModelForm : Prop := ∀ s : ℕ,
  (∀ n ≤ s, LineHeightWith2 n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound2 24 s)) ∧ ∀ g, 0 < g →
    (g ≤ s → DiscHeightAt2 g s (1 / (s + 1)) (nestedBound2 22 s) ∧
      HeightWith2 g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound2 22 s + 4 * s)) ∧ ∀ n, g + n ≤ s →
    PairHeightAt2 g n s (1 / (s + 1)) (nestedBound2 23 s) ∧ PoleHeightAt2 g n s (1 / (s + 1)) (nestedBound2 23 s + 4 * s)

def ExplicitSectionHeightBounds : Prop := ∀ s g : ℕ, 0 < g →
  (g ≤ s → CanonicalHeightWith2 g 0 s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound2 22 s + 4 * s)) ∧
    ∀ n, g + n ≤ s → CanonicalHeightWith2 g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound2 23 s + 4 * s)

def SectionHeightCoefficientSharpness : Prop := ∀ c < (1 : ℝ), ∀ c' B,
  (∀ n : ℕ, 0 < n → ¬ CanonicalHeightWith2 (2 * n + 1 - n.gcd 4) 0 1 c c' B) ∧
    ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ¬ CanonicalHeightWith2 g 0 r c' c B

theorem line_bound_eq_nested_bound : ackermannBound3 = nestedBound2 24 := by
  rw [ackermannBound3, nestedBound2]

theorem three_step_corollaries_of_uniform (T : ExplicitBoundsAndTwoVarietyInputs) (U : AuxiliaryNonvanishingResults) : EffectiveMixedShimuraModelForm := fun s =>
  ⟨fun n le => lineHeightWith_of_polynomial_bound T U ArithmeticModel.finite_place_facts (by positivity)
      (line_bound_eq_nested_bound ▸ (computable_uniform_bounds.2 s n le).2.1),
    fun g pos => ⟨fun le => ⟨discHeightAt_of_pointHeightAt T U pos (importedPointHeightDiagonal.2 s g pos le),
        heightWith_of_expansion_height T U pos ((Algebra3.uniform_iff_weighted_height_bound _ _ _ _).1 (reciprocalTaylorHeight s g pos le))⟩,
      fun n le => ⟨pairHeightAt_of_divisorHeightAt T U pos (importedPairHeightDiagonal.2 s g n pos le).2,
        poleHeightAt_of_expansion_bound T U pos (pointed_differential_height_bound s g n pos le)⟩⟩⟩

theorem sharp_bounds_and_prime_selection (T : ExplicitBoundsAndTwoVarietyInputs) (U : AuxiliaryNonvanishingResults) : DifferenceHeightCoefficientsSharp ∧ AbcCriteria :=
  ⟨diff_height_coefficients_sharp_of_roots_sharp T U ArithmeticModel.finite_place_facts MilnorWood2.sharp_inequalities_and_all_degrees.1 MilnorWood2.sharp_inequalities_and_all_degrees.2.1,
    arithmetic_conclusions_of_inputs T Field.PoleBoundedDimension.pointed_curve_field_realization Algebra3.point_height_coefficient_lower_bounds⟩

theorem conclusion_of_auxiliary_bounds (T : ExplicitBoundsAndTwoVarietyInputs) (U : AuxiliaryNonvanishingResults) (V : SectionHeightResults) : ExplicitSectionHeightBounds ∧ SectionHeightCoefficientSharpness :=
  ⟨fun s g pos => ⟨fun le => (V.comparison6 _ _ _ _ _).1.2 (((three_step_corollaries_of_uniform T U s).2 g pos).1 le).2,
      fun n le => ((V.comparison6 _ _ _ 0 _).2 n).2 (((three_step_corollaries_of_uniform T U s).2 g pos).2 n le).2⟩,
    fun c hc c' B => ⟨fun n pos h => (sharp_bounds_and_prime_selection T U).2.1 n pos c hc c' B ((V.comparison6 _ _ _ _ _).1.1 h),
      fun g r hg hr h => (sharp_bounds_and_prime_selection T U).2.2 g r hg hr c hc c' B ((V.comparison6 _ _ _ _ _).1.1 h)⟩⟩

theorem pointed_curve_existence_and_bounds (T : ExplicitBoundsAndTwoVarietyInputs) (U : AuxiliaryNonvanishingResults) : PointedCurveExistence ∧ DegreeTwoPairsAndGoodOutside :=
  ⟨pointedCurveExistence_of T Field.PoleBoundedDimension.pointed_curve_field_realization good_reduction_almost_everywhere MilnorWood2.curve_existence_of_inputs,
    degree_two_pairs_and_good_outside_of_existence T U Field.PoleBoundedDimension.pointed_curve_field_realization good_reduction_cofinite MilnorWood2.curve_existence_of_inputs⟩

end ArithmeticCore.SmoothCurveData
