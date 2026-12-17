/- Reading edition
Shows 4 times the (0,∞) integral of gaussianHinge d is d^2, identifies laws matching
it with d·N(0,1), giving tails and atomlessness (d ≠ 0). In a complete CAT(0)
MetricCone, norm2 y = ξ·norm2 x and dist y x = |ξ-1|·norm2 x (ξ ≥ 0) force y = ξ•x.
-/

module

public import P.Auxiliary.I.IntegratedStepDimension
import P.Auxiliary.P.PositivePartMomentsDetermineMeasure
import P.Auxiliary.G.GaussianHingeDecay

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.GaussianLimits
open MetricCone

private theorem integrable_const_mul_gaussian2 (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem integral_neg_pos_part_eq_hinge (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = gaussianHinge d ϑ := by
  have sym : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [gaussianHinge, ← sym, integral_map (by fun_prop) (by fun_prop), sym]
  simp only [mul_neg, neg_neg]

theorem two_mul_integral_gaussianHinge_add_eq_sq (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (gaussianHinge d ϑ + gaussianHinge d ϑ) = d ^ 2 := by
  have anti : Antitone (gaussianHinge d) := fun ϑ thetaTwo h =>
    integral_mono (PositivePartMoments.integrable_pos_part_sub (integrable_const_mul_gaussian2 d) _)
        (PositivePartMoments.integrable_pos_part_sub (integrable_const_mul_gaussian2 d) _)
      fun z => max_le_max_right 0 (sub_le_sub_left h _)
  have int := integrableOn_of_le_gaussianHinge anti (gaussianHinge_nonneg d) fun _ => le_rfl
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have sq := (PositivePartMoments.integral_sq_eq_twice_pos_parts (by fun_prop) (integrable_const_mul_gaussian2 d)
    (by simp only [integral_neg_pos_part_eq_hinge]; exact int.add int)).2
  simp only [integral_neg_pos_part_eq_hinge, mul_pow, integral_const_mul, second, mul_one] at sq
  exact sq.symm

variable {L : Type*} [CompleteValuedLattice L]

theorem integral_joint_eq_pos_part (y : Filtration2 L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Filtration2.jointMeasure y 0 = ∫ a, max (a - ϑ) 0 ∂y.marginalMeasure := by
  have e := Filtration2.jointMeasure_scale 1 0 y y
  rw [Filtration2.scale_one, Filtration2.scale_zero, ← Filtration2.zero_eq_const] at e
  rw [e, Filtration2.marginalMeasure, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp

theorem eq_gaussian_of_hinge {y : Filtration2 L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.marginalMeasure = gaussianHinge d ϑ) :
    y.marginalMeasure = (gaussianReal 0 1).map fun z => d * z := by
  refine PositivePartMoments.measure_eq_of_positivePart_integrals_eq ((Filtration2.memLp_two_id2 y).integrable one_le_two)
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrable_const_mul_gaussian2 d)) fun ϑ => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), gaussianHinge]

theorem gaussian_map_Ici_eq (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = scaledGaussianTail d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem gaussian_map_singleton_eq_zero {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
  exact Set.Subsingleton.measure_zero (Set.subsingleton_singleton.preimage (mul_right_injective₀ hd)) _

theorem eq_smul_of_norm_dist {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {x y : X} {ξ : ℝ≥0}
    (hn : norm2 y = ξ * norm2 x) (hd : dist y x = |(ξ : ℝ) - 1| * norm2 x) : y = ξ • x := by
  have prod := dist_sq_eq_norm_sq_sub_inner y x
  have sq := dist_sq_eq_norm_sq_sub_inner y (ξ • x)
  rw [hd, mul_pow, sq_abs, hn] at prod
  rw [inner_smul_right2, normOf_smul, hn] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination sq - ξ * prod))

end AuxiliaryTheory.GaussianLimits
