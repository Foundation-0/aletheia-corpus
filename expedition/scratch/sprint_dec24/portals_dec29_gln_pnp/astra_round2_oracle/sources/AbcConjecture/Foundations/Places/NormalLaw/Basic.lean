module

public import AbcConjecture.Foundations.Places.JoinDegree.Defs
import AbcConjecture.Foundations.Preliminaries.Probability.IntegratedTailUniqueness
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.NormalExcess

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace AbcFoundations.NormalLaw
open HCone

private theorem integrable_mul (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem excess_neg (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = normalExcess d ϑ := by
  have sym : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [normalExcess, ← sym, integral_map (by fun_prop) (by fun_prop), sym]
  simp only [mul_neg, neg_neg]

theorem two_mul_integral_excess (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (normalExcess d ϑ + normalExcess d ϑ) = d ^ 2 := by
  have anti : Antitone (normalExcess d) := fun ϑ ϑ' h =>
    integral_mono (StopLoss.integrable_cut (integrable_mul d) _) (StopLoss.integrable_cut (integrable_mul d) _)
      fun z => max_le_max_right 0 (sub_le_sub_left h _)
  have int := integrableOn_of_le_normalExcess anti (normalExcess_nonneg d) fun _ => le_rfl
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have sq := (StopLoss.integral_sq (by fun_prop) (integrable_mul d)
    (by simp only [excess_neg]; exact int.add int)).2
  simp only [excess_neg, mul_pow, integral_const_mul, second, mul_one] at sq
  exact sq.symm

variable {L : Type*} [RkLat L]

theorem integral_excess_zero (y : Fil L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Fil.law2 y 0 = ∫ a, max (a - ϑ) 0 ∂y.law := by
  have e := Fil.law2_scale 1 0 y y
  rw [Fil.scale_one, Fil.scale_zero, ← Fil.zero_def] at e
  rw [e, Fil.law, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp

theorem law_eq_normal {y : Fil L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.law = normalExcess d ϑ) :
    y.law = (gaussianReal 0 1).map fun z => d * z := by
  refine StopLoss.measure_ext ((Fil.memLp_law y).integrable one_le_two)
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrable_mul d)) fun ϑ => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), normalExcess]

theorem normal_Ici (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = normalTail d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem normal_singleton {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
  exact Set.Subsingleton.measure_zero (Set.subsingleton_singleton.preimage (mul_right_injective₀ hd)) _

theorem eq_smul_of_dist {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] {x y : X} {ξ : ℝ≥0}
    (hn : nrm y = ξ * nrm x) (hd : dist y x = |(ξ : ℝ) - 1| * nrm x) : y = ξ • x := by
  have prod := dist_sq_eq y x
  have sq := dist_sq_eq y (ξ • x)
  rw [hd, mul_pow, sq_abs, hn] at prod
  rw [coneInner_smul_right, nrm_smul, hn] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination sq - ξ * prod))

end AbcFoundations.NormalLaw
