/- Reading edition
Defines a positive projective level bound and controls the sum of its associated height
and logarithmic error terms by Ackermann growth at level 28.
-/

import P.Arithmetic.E.ExplicitTwoPoleHeightConsequencesPart2
import P.AbelianHeights.T.ThetaHeightReductionStatements

namespace ArithmeticCore.Effective.DualAssembly
open ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.Neron2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.FaltingsHeightBounds ArithmeticCore.V.Vojta ArithmeticCore.Effective.TranscendenceBasisAlgSize ArithmeticCore.Effective.EffectiveHeightBounds3
open ArithmeticCore.Effective.TwoPoleHeights PeriodLatticeRealization
open scoped Nat

noncomputable def importedProjectiveLevelBound (g n : ℕ) : ℕ :=
  8 * reductionDepthIndex auxiliaryFiltrationLevel (8 * g) n * (auxiliaryLevelFactor (8 * g) * auxiliaryLevelFactor (8 * g))

theorem projectiveLevelBound_pos (g n : ℕ) : 0 < importedProjectiveLevelBound g n :=
  Nat.mul_pos (Nat.mul_pos (by omega) (theta_height_bound_auxiliary_level _ n).1) (Nat.mul_pos (auxiliary_level_estimates _).1 (auxiliary_level_estimates _).1)

theorem squared_level_factor_estimate : thetaModelHeightBound (fun g => auxiliaryLevelFactor g * auxiliaryLevelFactor g) fun g M => logarithmicErrorBound g M :=
  (theta_height_assembly (theta_bound_assembly counting_prerequisites.auxiliaryValue2 counting_prerequisites.localChart counting_prerequisites.form chart_of_gauss_valuation chart_baseChange_stable
    (valuation_descent_assembly_holds counting_prerequisites.auxiliaryValue2 chart_of_gauss_valuation) (derivation_chart_implies_scaled_holds counting_prerequisites.atlas3 (chart_implies_derivation_chart chart_of_gauss_valuation)))
    formIdeal_height_bound formHeight_baseChange_invariant _ _ _ _ _ auxiliary_level_estimates (fun g => (auxiliary_level_estimates g).1) fun g M hM hd =>
      level_structure_transfer g M hM ((auxiliary_level_estimates g).2 M hM hd).2.2.2.2.1).mono logarithmic_error_le_bound

theorem combined_bound_le_growth {H : ℕ → ℕ} (h : Good H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ)
    {R : ℕ → ℕ → ℕ} (hR : R g n = 8 * M₁ (8 * g) n *
      (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g) * (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g)))) :
    finalHeightConstant2 R C₁ g n d + (N (8 * g) (R g n) * (δ (8 * g) (R g n))! ^ (6 * (8 * g)) +
      16 * (2 * (8 * g + 1)!) ^ (8 * g)) + 1 ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.growth_le_step (h.val_add_le hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  have hR' : R g n ≤ H^[30] (g + n + d) := by
    rw [hR]
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply two hM | apply unary_iterate_bound_of_le h h₁
      | apply unary_iterate_bound_of_le h h₂ | apply unary_iterate_bound_of_le h h₃ | apply h.val_prod_le_add
  have hS : g + R g n + d ≤ H^[32] (g + n + d) :=
    h.val_add_le (i := 31) (h.val_add_le (i := 30) (h.up hg (by omega)) hR') (h.up hd (by omega))
  have hD : FieldOfDefinitionBounds.torsionFieldDegreeBound (g + R g n + d) ≤ H^[100] (g + n + d) := by
    unfold FieldOfDefinitionBounds.torsionFieldDegreeBound
    repeat' with_reducible first
      | exact h.up hS (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
      | apply h.twice_pow_le | apply h.factorial_le_growth
  unfold finalHeightConstant2 FieldOfDefinitionBounds.ramificationConst
  generalize FieldOfDefinitionBounds.torsionFieldDegreeBound (g + R g n + d) = D at hD
  generalize R g n = r at hR'
  clear hR hS
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply two hN | apply two hδ
    | apply unary_iterate_bound_of_le h hC | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le | apply h.factorial_le_growth

theorem projective_height_error_le_ack (g n d : ℕ) : finalHeightConstant2 importedProjectiveLevelBound (fun t => ack 23 (t + 5)) g n d +
    logarithmicErrorBound (8 * g) (importedProjectiveLevelBound g n) + 1 ≤ ack 28 (g + n + d + 5) := by
  have hN := explicit_tower_constant_bounds
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (ack_add_five_le_iterate_ack_succ (m := 25) (by omega) _)
  rw [Nat.add_comm _ 5]
  exact (iterate_le_ack_succ_fivefold (m := 26) (by omega) (combined_bound_le_growth (C₁ := fun t => ack 23 (t + 5)) (isGrowthFunction_ack_iterate (by omega))
    (fun g n => up (reduction_depth_le_ack_nine auxiliary_filtration_level_le_ack g n) (by omega))
    (fun g M => up ((explicit_bounds_computable_ackermann.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (counting_bound_le_ack g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) theta_level_bound_le_ack scaled_growth_le_ackermann
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (scaled_growth_le_ackermann g) (by omega)) (fun t => up le_rfl (by omega)) g n d rfl) (by omega)).trans
      (iterate_ack_le_ack_succ 27 5 _)

theorem regular_model_and_theta_form_properties : regularModelExists ∧ regularThetaFormsProportional ∧ archSqNormEqOfSameForm :=
  ⟨theta_height_assembly_step aut_theta_transformation_and_normalization.2 aut_theta_transformation_and_normalization.1 theta_level_data_exists
      theta_relation_zero_locus_characterized, regular_theta_forms_proportional aut_theta_transformation_and_normalization.2 theta_level_data_exists,
    archSqNorm_eq_of_jacobian (theta_embedding_data_all_embeddings aut_theta_transformation_and_normalization.1 theta_level_data_exists
      theta_relation_zero_locus_characterized) jacobian_scales_with_form eval_algebraMap_ae regular_jacobian_const_ae
      base_coord_not_mem_ideal archSqNorm_of_constant_jacobian⟩

end ArithmeticCore.Effective.DualAssembly
