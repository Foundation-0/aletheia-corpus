/- Reading edition
Shows the distribution attached to each vector scales linearly and flips under negation,
computes exponential moments exp((t‖e‖)²/2), and concludes it is a centered Gaussian
scaled by ‖e‖ with zero mean.
-/

module

public import P.Auxiliary.S.StepSpanIntegralRepresentation
public import P.Auxiliary.B.BivariateMgfGaussianPairs

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.IntervalModel2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : TaggedMatrixRank E E}
  (h : IsGaussianRank r) {ρ : RankRealization r} (W : UnitIntervalModel ρ)
include h

theorem step_pos_smul (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (coordinateFiltration h W (y • e)).step b = (coordinateFiltration h W e).step (b / y) := by
  rw [step_eq_read_coordinate_submodule, step_eq_read_coordinate_submodule, ← coordinate_pos_smul _ e hy (b / y), mul_div_cancel₀ b hy.ne']

theorem joint_measure_pos_smul (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Filtration2.jointMeasure (coordinateFiltration h W (s • ξ)) (coordinateFiltration h W (t • η)) =
      (Filtration2.jointMeasure (coordinateFiltration h W ξ) (coordinateFiltration h W η)).map fun p => (s * p.1, t * p.2) := by
  refine Filtration2.jointMeasure_unique _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    step_pos_smul h W ξ hs, step_pos_smul h W η ht, ← Filtration2.jointMeasure_Ici_prod_Ici]
  congr 1
  ext p
  simp [Prod.le_def, div_le_iff₀' hs, div_le_iff₀' ht]

theorem measure_pos_smul (e : E) {y : ℝ} (hy : 0 < y) :
    (coordinateFiltration h W (y • e)).extendedGroupLaw = (coordinateFiltration h W e).extendedGroupLaw.map (y * ·) := by
  refine Filtration2.extendedGroupLaw_eq_of_tail _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, step_pos_smul h W e hy,
    ← Filtration2.distribution_Ici]
  congr 1
  ext x
  simp [div_le_iff₀' hy]

theorem measure_neg (e : E) : (coordinateFiltration h W (-e)).extendedGroupLaw = (coordinateFiltration h W e).extendedGroupLaw.map fun x => -x := by
  have low : ∀ b, (coordinateFiltration h W e).extendedGroupLaw.real (Iio b) = 1 - coordinateTail ρ e b := fun b => by
    rw [Filtration2.distribution_Iio, unit_interval_mass_eq_one h, step_eq_read_coordinate_submodule, val_read_coordinate_eq_tail]
  have pre : ∀ c, (fun x : ℝ => -x) ⁻¹' Ici c = Iic (-c) := fun c => by
    ext x
    simp
  apply measure_eq_of_interlaced_tails <;> intro c c' hc <;>
    rw [map_measureReal_apply measurable_neg measurableSet_Ici, pre, measure_real_Ici_eq_tail]
  · calc coordinateTail ρ (-e) c' ≤ 1 - coordinateTail ρ e (-c) := by
          have := separated_tail_sum_le_one h ρ e (neg_lt_neg hc)
          rw [neg_neg] at this
          linarith
      _ = _ := (low _).symm
      _ ≤ _ := measureReal_mono Iio_subset_Iic_self
  · calc _ ≤ (coordinateFiltration h W e).extendedGroupLaw.real (Iio (-c)) :=
          measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))
      _ ≤ coordinateTail ρ (-e) c := by
          have := one_le_opposite_tail_sum h ρ e (-c)
          rw [neg_neg] at this
          linarith [low (-c)]

theorem lintegral_exp_mul (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(coordinateFiltration h W e).extendedGroupLaw =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ e : E, ∀ t > (0 : ℝ), ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(coordinateFiltration h W e).extendedGroupLaw =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := lintegral_exp_filtration h W (t • e)
    rwa [measure_pos_smul h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul,
      Real.norm_of_nonneg ht.le] at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (-t) (neg_pos.2 ht)
    rw [measure_neg, lintegral_map (by fun_prop) (by fun_prop), norm_neg, neg_mul,
      neg_sq] at this
    simpa using this
  · simp
  · exact pos e t ht

theorem integrable_exp_mul (e : E) (t : ℝ) :
    Integrable (fun x => Real.exp (t * x)) (coordinateFiltration h W e).extendedGroupLaw :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (.of_forall fun _ => (Real.exp_pos _).le)).1 (by simp [lintegral_exp_mul])

theorem integral_exp_mul (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(coordinateFiltration h W e).extendedGroupLaw = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), lintegral_exp_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem measure_eq_scaled_gaussian (e : E) : (coordinateFiltration h W e).extendedGroupLaw = (gaussianReal 0 1).map (‖e‖ * ·) := by
  have := map_eq_of_mgf_eq (μ := (coordinateFiltration h W e).extendedGroupLaw) (μ' := gaussianReal 0 1) (X := id)
    (Y := (‖e‖ * ·)) measurable_id (by fun_prop) (integrable_exp_mul h W e) (by
      ext t
      simp only [mgf, id, ← mul_assoc, integral_exp_mul, integral_exp_mul_standard_gaussian])
  rwa [Measure.map_id] at this

theorem first_moment_eq_zero (e : E) : (coordinateFiltration h W e).mean2 = 0 := by
  rw [Filtration2.mean2, measure_eq_scaled_gaussian, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem step_inf_eq_read_inf (ξ η : E) (a b : ℝ) : (coordinateFiltration h W ξ).step a ⊓ (coordinateFiltration h W η).step b =
    W.read Unit (ρ.coordinateSubmodule ξ a ⟨0, 0⟩ ⊓ ρ.coordinateSubmodule η b ⟨0, 0⟩) := by
  rw [step_eq_read_coordinate_submodule, step_eq_read_coordinate_submodule, read_inf_eq W (base_le_coordinate _ _ _ _) (coordinate_le_const_sup_base _ _ _ _)
    (base_le_coordinate _ _ _ _) (coordinate_le_const_sup_base _ _ _ _)]

theorem measure_add_eq_map_joint (ξ η : E) :
    (coordinateFiltration h W (ξ + η)).extendedGroupLaw = (Filtration2.jointMeasure (coordinateFiltration h W ξ) (coordinateFiltration h W η)).map fun p => p.1 + p.2 :=
  Filtration2.distribution_eq_map_add (fun a b => by
      rw [step_inf_eq_read_inf, step_eq_read_coordinate_submodule]
      exact (W.read Unit).monotone (h.inf_cuts_le_cut_add ρ ξ η 0 a b))
    (by simp [first_moment_eq_zero])

theorem joint_mgf_of_pos (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    bivariateMgf (Filtration2.jointMeasure (coordinateFiltration h W ξ) (coordinateFiltration h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := integral_exp_mul h W (s • ξ + t • η) 1
  rw [measure_add_eq_map_joint, joint_measure_pos_smul h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa [bivariateMgf] using this

theorem joint_has_all_exponential_moments (ξ η : E) : HasAllExponentialMoments (Filtration2.jointMeasure (coordinateFiltration h W ξ) (coordinateFiltration h W η)) := by
  refine all_exp_moments_of_marginals (fun s => ?_) (fun t => ?_)
  · have := integrable_exp_mul h W ξ s
    rwa [← Filtration2.map_fst_jointMeasure _ (coordinateFiltration h W η), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this
  · have := integrable_exp_mul h W η t
    rwa [← Filtration2.map_snd_jointMeasure (coordinateFiltration h W ξ), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this

theorem joint_measure_eq_gaussian_pair (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : Filtration2.jointMeasure (coordinateFiltration h W ξ) (coordinateFiltration h W η) = gaussianPair p q s := by
  refine measure_eq_of_bivariate_mgf_eq_pos (joint_has_all_exponential_moments h W ξ η) (gaussian_pair_has_all_exp_moments p q s) fun a ha b hb => ?_
  rw [joint_mgf_of_pos h W ξ η ha hb, bivariate_mgf_gaussian_pair, norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  linear_combination (-a ^ 2) * hp - 2 * a * b * hq - b ^ 2 * hs

end AuxiliaryTheory.PlanarValuation.IntervalModel2
