/- Reading edition
Packages integral, counting and height estimates under common growth hypotheses and
specializes them to explicit Ackermann bounds at levels seven, eleven and twelve.
-/

import P.Arithmetic.A.AckermannBoundsForIteratedGrowth
import P.Consequences.R.RegularDifferentialsFromTraceDuality
import P.Consequences.T.TwoChartIntegralBasisConstruction
import P.Consequences.T.TwoChartRegularTraceDualBasis
import P.Consequences.T.TraceDualityByClearingDenominators
import P.Consequences.Q.QuantitativeBoundsAssembly
import P.Consequences.D.DiscriminantAndNorthcottBounds
import P.Consequences.R.RationalDistanceBoundsFromCurveCounts
import P.Consequences.C.ComputableIntegralAndThueBounds
import P.Consequences.H.HeightBoundLiftImplications
import P.Vojta.E.ExplicitAtlasBoundConclusionsPart2

namespace ArithmeticCore.AckermannEstimates
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticResults ArithmeticResults.Curves2 ArithmeticResults.RelativeHeightBounds

structure CountingAndHeightBounds (A B C : ℕ → ℕ) : Prop where
  integral_point_bound : Integral.integralPointBoundWith A
  degree : UniformPointCountBound B
  affineZeroCountBound : UniformAffineZeroCountBound B
  thue_bound : Integral.numberFieldThueBoundWith C
  line : ConjugateSquareBounds.RationalDistanceStructureAt (C 0)
  generalPositionBound : ConjugateSquareBounds.GeneralPositionBoundAt (C 0)
  final_bound2 : HyperellipticHeights.lineOrCircleExceptionBound (C 0)

theorem bounds_of_step_estimates {G A B C : ℕ → ℕ} (h : Good G) (frames : DegreeBoundStatement G G) (hA : IteratedLift 1 (jump2^[1] G) A)
    (hB : IteratedLift 5 (jump2^[1] G) B) (hC : IteratedLift (0 + 1) (jump2^[6] G) C) : CountingAndHeightBounds A B C := by
  have integral : Integral.QuantitativeIntegralAndThueBounds := Integral.quantitative_integral_thue_bounds discriminant_and_northcott_bounds
    (integral_basis_to_regular_dual_basis exists_two_chart_integral_basis trace_dual_denominator_bounds) (differential_basis_of_trace_duality trace_dual_denominator_bounds) trace_dual_denominator_bounds
  have up : ∀ i k n, k + i ≤ n → IteratedLift k (jump2^[i] G) (jump2^[n] G) := fun i k n hn => ⟨h.jump_iterate_step_bounded i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.jump_iterate_mono (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → BoundedDegreeDenseHeightBound (jump2^[n] G) := fun n hn =>
    (height_bound_implications_of_lift (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (Curves2.quantitative_bounds_of_pipeline _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have c := (Curves2.quantitative_bounds_of_pipeline _ _ hB).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have d := HyperellipticHeights.quantitative_conjugate_square_bounds _ _ hC f₆ c₆.1 c₆.2
  exact ⟨(integral _ _ hA).2.1 (first 1 le_rfl), c.1, c.2, (integral _ _ hC).2.2 c₆.2, d.1, d.2,
    HyperellipticHeights.sharp_concentration hC.lift f₆ c₆.1 c₆.2⟩

theorem closing_condition : CountingAndHeightBounds (fun g => ack 7 (g + 5)) (fun g => ack 11 (g + 5)) fun g => ack 12 (g + 5) :=
  bounds_of_step_estimates arithmetic_tower_is_growth_function V.AtlasAssembly.explicit_tangent_and_radical_bounds.1 (iterated_lift_jump_to_ack arithmetic_tower_is_growth_function arithmetic_tower_le_ack_four_iterate 1 1 rfl)
    (iterated_lift_jump_to_ack arithmetic_tower_is_growth_function arithmetic_tower_le_ack_four_iterate 5 1 rfl) (iterated_lift_jump_to_ack arithmetic_tower_is_growth_function arithmetic_tower_le_ack_four_iterate (0 + 1) 6 rfl)

theorem uniform_count_ack : UniformPointCountBound fun g => ack 11 (g + 5) := closing_condition.degree

theorem uniform_affine_zero_count_ack : UniformAffineZeroCountBound fun g => ack 11 (g + 5) := closing_condition.affineZeroCountBound

theorem integral_bound_ack_seven : Integral.integralPointBoundWith fun g => ack 7 (g + 5) := closing_condition.integral_point_bound

theorem integral_bound_ack_twelve : Integral.numberFieldThueBoundWith fun g => ack 12 (g + 5) := closing_condition.thue_bound

theorem line_bound_ack : ConjugateSquareBounds.RationalDistanceStructureAt (ack 12 5) := by
  have h := closing_condition.line
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem general_position_bound_ack : ConjugateSquareBounds.GeneralPositionBoundAt (ack 12 5) := by
  have h := closing_condition.generalPositionBound
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem auxiliary_bound_ack_twelve : HyperellipticHeights.lineOrCircleExceptionBound (ack 12 5) := by
  have h := closing_condition.final_bound2
  beta_reduce at h
  rwa [Nat.zero_add] at h

end ArithmeticCore.AckermannEstimates
