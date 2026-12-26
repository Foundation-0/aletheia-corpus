/- Reading edition
Derives periodicity and a first-zero bound from recurrence and discriminant estimates.
Computable versions of those inputs yield a decision procedure and a finite description of
the entire zero set.
-/

module
public import P.Roth.R.RecurrenceZeroBoundAssembly
public import P.Roth.R.RecurrenceFirstZeroUniformBound
public import P.Roth.E.ExponentialPolynomialInterpolationBounds
public import P.Roth.E.ExponentialPolynomialProgressionBounds
public import P.Roth.S.ShiftOperatorRecurrenceSolutions
public import P.Roth.E.ExponentialPolynomialInitialVanishing
public import P.Roth.F.FormHeightOfBoundedAlgebraicIntegers
public import P.Roth.I.IntegerRootCoefficientBound
public import P.Roth.R.RecurrenceZeroFromRootFacts
public import P.Roth.R.RecurrenceSequenceIterationFacts
public import P.Roth.R.RecurrenceSequenceComputability
public import P.Roth.R.RecurrenceLastCoefficientZero
public import P.Roth.R.RecurrenceRootIntegralityBound
public import P.Roth.E.EarlyZeroOfPeriodicSequence
public import P.Roth.R.RecurrenceZeroIndexAssembly
public import P.Roth.S.SkolemPeriodAndBoundComputability
public import P.Roth.S.SkolemDecidabilityByBoundedSearch
public import P.Roth.R.RecurrenceBoundFromRootCriterion
public import P.Roth.R.RecurrenceZeroBoundInduction
public import P.Roth.C.ComputablePeriodicRecurrenceZeros

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

theorem skolem_periodicity_of_bounds (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : SkolemPeriodicBoundFromAux A C :=
  recurrence_bound_of_hypotheses exp_poly_initial_vanishing polyExpSeq_satisfies_recurrence
      rec_seq_initial_recurrence_unique recurrence_root_integral_bounded
    interpolation_bound_of_uniqueness rec_seq_exp_poly_repr_of_root_facts integer_root_abs_le_of_coeff_bound
        form_height_le_log_of_house_bound
    exp_poly_progression_bound exp_poly_residue_collapse_of_inputs zeros_periodic_of_exp_poly_repr_and_residue_collapse rec_seq_succ_of_last_coeff_zero
    recurrence_zero_bound_by_induction A C

theorem skolem_bound_of_bounds (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : SkolemBoundFromAux A C :=
  recurrence_bound_with_modular exp_poly_initial_vanishing polyExpSeq_satisfies_recurrence
      rec_seq_initial_recurrence_unique recurrence_root_integral_bounded
    interpolation_bound_of_uniqueness rec_seq_exp_poly_repr_of_root_facts integer_root_abs_le_of_coeff_bound
        form_height_le_log_of_house_bound
    exp_poly_progression_bound exp_poly_residue_collapse_of_inputs zeros_periodic_of_exp_poly_repr_and_residue_collapse rec_seq_succ_of_last_coeff_zero
    recurrence_zero_bound_by_induction
    early_zero_of_periodic_zeros A C

theorem skolem_bound_existence_reduction : SkolemBoundExistsFromAux :=
  recurrence_bound_computable exp_poly_initial_vanishing polyExpSeq_satisfies_recurrence rec_seq_initial_recurrence_unique
      recurrence_root_integral_bounded
    interpolation_bound_of_uniqueness rec_seq_exp_poly_repr_of_root_facts integer_root_abs_le_of_coeff_bound
        form_height_le_log_of_house_bound
    exp_poly_progression_bound exp_poly_residue_collapse_of_inputs zeros_periodic_of_exp_poly_repr_and_residue_collapse rec_seq_succ_of_last_coeff_zero
    recurrence_zero_bound_by_induction
    early_zero_of_periodic_zeros computable_skolem_period_and_bounds

theorem skolem_decision_reduction : SkolemDecidableFromAux :=
  skolem_decidable_from_aux exp_poly_initial_vanishing polyExpSeq_satisfies_recurrence
      rec_seq_initial_recurrence_unique recurrence_root_integral_bounded
    interpolation_bound_of_uniqueness rec_seq_exp_poly_repr_of_root_facts integer_root_abs_le_of_coeff_bound
        form_height_le_log_of_house_bound
    exp_poly_progression_bound exp_poly_residue_collapse_of_inputs zeros_periodic_of_exp_poly_repr_and_residue_collapse rec_seq_succ_of_last_coeff_zero
    recurrence_zero_bound_by_induction
    early_zero_of_periodic_zeros computable_skolem_period_and_bounds computable_recSeqList
    skolem_decidable_of_computable_bound

theorem skolem_computability_reduction : SkolemZeroSetFromAux :=
  skolem_zero_set_from_aux exp_poly_initial_vanishing polyExpSeq_satisfies_recurrence
      rec_seq_initial_recurrence_unique recurrence_root_integral_bounded
    interpolation_bound_of_uniqueness rec_seq_exp_poly_repr_of_root_facts integer_root_abs_le_of_coeff_bound
        form_height_le_log_of_house_bound
    exp_poly_progression_bound exp_poly_residue_collapse_of_inputs zeros_periodic_of_exp_poly_repr_and_residue_collapse rec_seq_succ_of_last_coeff_zero
    recurrence_zero_bound_by_induction
    computable_skolem_period_and_bounds computable_recSeqList computable_zeros_of_periodicity

theorem skolem_auxiliary_input : ExistsSkolemBound := exists_uniform_first_zero_bound

end ArithmeticCore.Roth2.Subspace2
