/- Reading edition
Combines vector filtration and Néron model estimates to obtain an equivariant lift and two
height bounds with explicit Ackermann growth.
-/

import P.Arithmetic.A.AckermannBoundsForReductionHeightsPart2
import P.AbelianHeights.A.AckermannHeightBoundAssemblyPart3
import P.AbelianHeights.N.NeronHeightBoundAssembly

namespace ArithmeticCore.Effective.TwoPoleHeights
open ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.Neron2 ArithmeticCore.AbelianHeights2.FaltingsHeightBounds ArithmeticCore.V.Vojta ArithmeticCore.Effective.TranscendenceBasisAlgSize ArithmeticCore.Effective.EffectiveHeightBounds3 PeriodLatticeRealization
open scoped Nat

theorem counting_prerequisites : CountingPrerequisites := by
  have hStep := theta_poly_analytic_consequence analyticOnNhd_theta_series2 analytic_zero_set_null
  have hClaim : thetaRatioJacobianNonzero := theta_reduction_of_first_condition ThetaNonvanishing3.theta_derivatives_linearIndependent
  have hU := valuationSubring_eq_of_comap_eq henselian_two_valuations_false
  have hT := henselian_of_unique_valuation_extension hU
  exact ⟨exists_gauss_valuation_extension, projective_coord_normalization, form_scalar_relation_base_change,
    derivation_bound_assembly2
      (local_extension_bound (completion_to_extension_statement completion_henselian_extension))
      (derivation_integrality_transfer (henselian_dvr_upward_closed isDVR_comap_mono_intermediateField hT))
      (tame_derivation_bound (integral_iff_norm_integral hU) (tame_derivation_unit_bound
        (tame_extension_presentation hU isDVR_comap_mono_intermediateField hT)))
      (log_deriv_bound_of_power_basis (henselian_generator_implication prime_degree_generator hU)),
    valuation_chart_cover (theta_coordinate_nonvanishing theta_not_identically_zero),
    regular_form_chart_expansion2 theta_not_identically_zero analyticOnNhd_theta_series2 analytic_zero_set_null hClaim
      theta_relation_zero_locus_characterized
      (final_of_core2 ThetaNonvanishing3.theta_derivatives_linearIndependent theta_polynomial_finrank_bound theta_ideal_base_change_eventually)
      theta_local_fraction_representation (theta_function_field_assembly regular_jacobian_const_ae
        (fun _ => ⟨2, two_pos, fun _ hM hd => theta_coords_separate_points hM (even_iff_two_dvd.mpr hd)⟩)
        analyticOnNhd_theta_series2 hStep hClaim (theta_top_form_comparison analyticOnNhd_theta_series2 hStep))
      theta_poly_analytic_consequence theta_top_form_comparison point_eval_of_inputs_proof algebraic_theta_specialization
      theta_function_field_model_assembly theta_chart_specialization_assembly regular_form_chart_expansion,
    unramified_away_from_factorial, torsion_field_instance_holds, theta_realization_over_number_field, differential_model_base_change,
    discriminant_bound_instance, theta_ideal_defined_over_field⟩

noncomputable def auxiliaryLevelFactor : ℕ → ℕ :=
  finalModulusLevel thetaDimensionLevelTwo productLevel reductionLevelBound (fun _ => 4) (fun _ => 12) thetaLevelBound

theorem auxiliary_level_estimates : HasThetaModelData auxiliaryLevelFactor separationFactorialBound thetaRelationCountingBound thetaFrameLowerConstant :=
  has_theta_model_data_of_parts (quartic_ref_normalization_holds explicit_bounds_computable_ackermann.1.1 explicit_bounds_computable_ackermann.1.2.1
    (B := reductionLevelBound) level_bound_holds theta_bound_level_two_four
    (theta_bound_level_twelve theta_even_level_translate_holds ThetaNonvanishing3.theta_values_not_all_zero) explicit_bounds_computable_ackermann.1.2.2)
    theta_nondegeneracy_level_holds scaled_growth_parameter_pos fun _ _ hM hd => constant_functions_rational hM hd

def logarithmicErrorBound (g M : ℕ) : ℕ := separationFactorialBound g M * (thetaRelationCountingBound g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g

theorem logarithmic_error_le_bound (g M : ℕ) : Real.log (separationFactorialBound g M * (thetaRelationCountingBound g M)! ^ (6 * g) : ℕ) -
    Real.log ((2 * Real.pi) ^ g * √(thetaFrameLowerConstant g M)) ≤ logarithmicErrorBound g M := by
  have hA : (1 : ℝ) ≤ (16 * (2 * (g + 1)!) ^ g : ℕ) := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by positivity))
  have hb : thetaFrameLowerConstant g M = ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ)⁻¹ := by
    rw [thetaFrameLowerConstant, one_div_pow]; push_cast; field_simp
  rw [logarithmicErrorBound, Nat.cast_add, hb]
  generalize ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ) = A at hA
  have h₁ := Real.log_nonneg (one_le_pow₀ (n := g) (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three]))
  have h₂ := Real.log_le_self (zero_le_one.trans hA)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity), Real.log_inv]
  linarith [Real.log_le_self (Nat.cast_nonneg (separationFactorialBound g M * (thetaRelationCountingBound g M)! ^ (6 * g)))]

theorem two_pole_bounds_of_filtration (S : Neron2.NeronHeightAssemblySteps) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : VectorFiltrationSystem.thetaHeightDiscriminantBound2 M₁ C₁)
    {C : ℕ → ℕ → ℕ → ℕ}
    (le : ∀ g n d, degreeBound21 M₁ (fun g => auxiliaryLevelFactor g * auxiliaryLevelFactor g) C₁ logarithmicErrorBound g n d ≤ C g n d) :
    MultipliersEqSmoothOfNeronOrProper ∧ conductorHeightBound C ∧ modelHeightBound C :=
  cases_of_input_bound counting_prerequisites S hθ auxiliary_level_estimates (fun g M hM hd =>
    level_structure_transfer g M hM ((auxiliary_level_estimates g).2 M hM hd).2.2.2.2.1) logarithmic_error_le_bound le

theorem two_pole_factor_le_growth_iterate {H : ℕ → ℕ} (h : Good H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ) :
    degreeBound21 M₁ (fun g => L₁ g * L₂ g * L₃ g * (L₁ g * L₂ g * L₃ g)) (fun g n M d => C₁ (g + n + M + d))
      (fun g M => N g M * (δ g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g) g n d ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.growth_le_step (h.val_add_le hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  unfold degreeBound21 torsionFieldDegreeBound2
  refine h.val_add_le (i := 199) (h.val_add_le (i := 198) ?_ (val_sum_le_log_card h (n := 100) 97 ?_ fun _ _ => ?_)) ?_
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply two hM | apply two hN
    | apply two hδ | apply unary_iterate_bound_of_le h h₁ | apply unary_iterate_bound_of_le h h₂ | apply unary_iterate_bound_of_le h h₃ | apply unary_iterate_bound_of_le h hC
    | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le | apply h.factorial_le_growth | beta_reduce

theorem two_pole_height_bounds_ack (S : VectorFiltrationSystem.ThetaHeightReductionSteps) (S' : Neron2.NeronHeightAssemblySteps) {M₃ : ℕ → ℕ → ℕ} (hA : VectorFiltrationSystem.SeparationWithHeights M₃)
    (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) :
    MultipliersEqSmoothOfNeronOrProper ∧ (conductorHeightBound fun g n d => ack 28 (g + n + d + 5)) ∧ modelHeightBound fun g n d => ack 28 (g + n + d + 5) := by
  have hN := explicit_tower_constant_bounds
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (ack_add_five_le_iterate_ack_succ (m := 25) (by omega) _)
  refine two_pole_bounds_of_filtration S' (height_bound_ack_twenty_three S hA) fun g n d => ?_
  rw [Nat.add_comm _ 5]
  exact (iterate_le_ack_succ_fivefold (m := 26) (by omega) (two_pole_factor_le_growth_iterate (C₁ := fun t => ack 23 (t + 5)) (isGrowthFunction_ack_iterate (by omega))
    (fun g n => up (reduction_depth_le_ack_nine hM g n) (by omega)) (fun g M => up ((explicit_bounds_computable_ackermann.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (counting_bound_le_ack g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) theta_level_bound_le_ack scaled_growth_le_ackermann
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (scaled_growth_le_ackermann g) (by omega)) (fun t => up le_rfl (by omega)) g n d) (by omega)).trans
      (iterate_ack_le_ack_succ 27 5 _)

end ArithmeticCore.Effective.TwoPoleHeights
