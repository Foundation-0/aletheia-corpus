/- Reading edition
Bounds iterated Vojta jumps by Ackermann functions and combines torsion, good reduction,
conjugate and unconditional estimates to obtain the final tower bound.
-/

import P.Consequences.T.TorsionAndGaloisBoundStatements
import P.AdditionalResults.I.IteratedVojtaAbelianBounds
import P.Vojta.A.AckermannBoundsForEffectiveGrowth

namespace ArithmeticCore.VojtaJumpTower

open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2 ArithmeticCore.Effective.LogCotangent2

theorem importedIteratedJumpAckermannBound (j b : ℕ) : ArithmeticCore.V.Vojta.jump2^[j] importedVojtaConst b ≤ ack (12 + j) (b + 5) := by
  have hVojtaDef : importedVojtaConst = ArithmeticCore.V.Vojta.jump2^[7] (importedBaseBound E.importedConstantZero importedBlockSize) := rfl
  rw [hVojtaDef, ← Function.iterate_add_apply]
  refine (iterate_amplify_le_ack_iterate imported_base_le_ack_four_iterate _ b).trans ((iterate_ack_le_ack_succ _ 5 b).trans ?_)
  rw [Nat.add_comm 5 b]
  exact ack_mono_left _ (by omega)

theorem iterated_jump_step_bounded_by_ack (i j : ℕ) (h : i + 13 ≤ j := by norm_num) :
    IteratedLift 1 (ArithmeticCore.V.Vojta.jump2^[i] importedVojtaConst) fun b => ack j (b + 5) :=
  ⟨(jump_iterate_step_bounded i (i + 1) i.lt_succ_self).1, fun b => ((jump_iterate_step_bounded i (i + 1) i.lt_succ_self).2 b).trans
    ((importedIteratedJumpAckermannBound (i + 1) b).trans (ack_mono_left _ (by omega)))⟩

structure TowerReductionSteps : Prop where
  frobenius : TorsionPolynomialReductionStep
  torsion : TorsionCoordinateStep
  good : ValuationTestSetStep
  place : AuxiliaryPrimeValuationStep
  retraction : SubgroupInvariantPolynomialStep
  conjugate : GaloisDifferencePolynomialStep
  towerInit : GaloisDifferenceMultipleStep
  towerStep2 : TowerFinalBoundStep

variable (s : TowerReductionSteps)
include s

theorem torsion_bound_of_iterated_jump (j : ℕ) (h : 5 < j := by norm_num) : TorsionCoordinateBound (ArithmeticCore.V.Vojta.jump2^[j] importedVojtaConst) :=
  s.torsion _ _ _ (jump_iterate_step_bounded 4 5) (jump_iterate_step_bounded 5 j h) (jump_iterate_property 4) (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 4 5) (jump_iterate_property 4))
    (lift_integer_combination_size_bound _ _ (jump_iterate_step_bounded 1 4) (jump_iterate_property 1)) (derive_specialisation_size_bound _ _ (jump_iterate_step_bounded 3 4) (jump_iterate_property 3) bounded_specialization_equations_three_jumps)

theorem good_bound_of_iterated_jump (j : ℕ) (h : 6 < j := by norm_num) : ValuationTestSetBound (ArithmeticCore.V.Vojta.jump2^[j] importedVojtaConst) :=
  s.good _ _ (jump_iterate_step_bounded 6 j h) (jump_iterate_property 6) (torsion_bound_of_iterated_jump s 6)

theorem conjugate_bound_eighth_jump : GaloisDifferencePolynomialBound (ArithmeticCore.V.Vojta.jump2^[8] importedVojtaConst) :=
  s.conjugate integral_and_reduction_subgroups local_addition_and_torsion prime_torsion_displacement _ _ (jump_iterate_step_bounded 7 8) (jump_iterate_property 7)
    (s.frobenius rational_subfield_degree_bound finite_torsion2 closed_subgroup_structure integral_and_reduction_subgroups _ _ (jump_iterate_step_bounded 1 7)
      (bounded_annihilator_of_degree_bound rational_subfield_degree_bound _ _ (base_step_bounded 1)))
    (torsion_bound_of_iterated_jump s 7) (good_bound_of_iterated_jump s 7) (s.place _ _ (jump_iterate_step_bounded 2 7) (exceptional_integral_scaling_holds _ _ (jump_iterate_step_bounded 1 2)))
    (derive_specialisation_size_bound _ _ (jump_iterate_step_bounded 3 7) (jump_iterate_property 3) bounded_specialization_equations_three_jumps)
    (s.retraction _ _ (jump_iterate_step_bounded 3 7) (jump_iterate_property 3) (bounded_specialisation_holds _ _ (jump_iterate_step_bounded 1 3))
      (lift_bound_for_two_point_data _ _ (jump_iterate_step_bounded 2 3) (jump_iterate_property 2) (bounded_specialisation_holds _ _ (jump_iterate_step_bounded 1 2))) bounded_specialization_equations_three_jumps)

omit s in
theorem unconditional_bound_eighth_jump : FactorialPeriodModuloFrame (ArithmeticCore.V.Vojta.jump2^[8] importedVojtaConst) :=
  combine_iterated_endomorphism_bounds uses_steps_of_subgroup_condition transcendence_of_logDeriv_holds _ _ _ (jump_iterate_step_bounded 4 5) (jump_iterate_step_bounded 5 8) (jump_iterate_property 4)
    (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 4 5) (jump_iterate_property 4)) (lift_bound_using_integer_linear_forms _ _ (jump_iterate_step_bounded 1 4) (jump_iterate_property 1) (reduceSubspacePreservingImage 1 (by norm_num)))
    (derive_specialisation_size_bound _ _ (jump_iterate_step_bounded 3 4) (jump_iterate_property 3) bounded_specialization_equations_three_jumps) (lift_integer_combination_size_bound _ _ (jump_iterate_step_bounded 1 4) (jump_iterate_property 1))
    (effective_semilinear_invariance _ _ (jump_iterate_step_bounded 1 4))

theorem tower_final_bound_of_jump_bound {A : ℕ → ℕ} (h : IteratedLift 1 (ArithmeticCore.V.Vojta.jump2^[10] importedVojtaConst) A) : CosetHeightBoundAwayFromPrimes A :=
  s.towerStep2 integral_and_reduction_subgroups _ _ _ (jump_iterate_step_bounded 9 10) h (jump_iterate_property 9) (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 9 10) (jump_iterate_property 9))
    (derive_generic_point_size_bound closed_subgroup_structure _ _ (jump_iterate_step_bounded 1 9).1 (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 1 9) (jump_iterate_property 1)))
    (lift_integer_combination_size_bound _ _ (jump_iterate_step_bounded 1 9) (jump_iterate_property 1))
    (lift_bound_for_point_with_basis closed_subgroup_structure _ _ (jump_iterate_step_bounded 3 9) (jump_iterate_property 3)
      (bounded_data_of_derivation_field (derivation_field_of_no_exact_forms exact_log_form_combination_vanishes) _ _ (jump_iterate_step_bounded 1 3) (jump_iterate_property 1))
      (lift_growth_stabilizer_bound specialisation_diff_stabilizer uses_steps_of_subgroup_condition _ _ (jump_iterate_step_bounded 2 3) (jump_iterate_property 2) (bounded_specialisation_holds _ _ (jump_iterate_step_bounded 1 2))) bounded_specialization_equations_three_jumps)
    (s.towerInit _ _ (jump_iterate_step_bounded 8 9) (conjugate_bound_eighth_jump s) unconditional_bound_eighth_jump)
    (bounded_data_of_derivation_field (derivation_field_of_no_exact_forms exact_log_form_combination_vanishes) _ _ (jump_iterate_step_bounded 1 9) (jump_iterate_property 1)) (bounded_integral_approximation_of_jump_iterate 9 (by norm_num))
    (valuative_chart_bound_holds _ _ (jump_iterate_step_bounded 1 9) (jump_iterate_property 1)) (good_bound_of_iterated_jump s 9) (specialised_coordinate_height_bound_of_quantitative_inputs _ _ (jump_iterate_step_bounded 1 9) (jump_iterate_property 1))
    (lift_discriminant_bound _ _ (jump_iterate_step_bounded 1 9))

end ArithmeticCore.VojtaJumpTower
