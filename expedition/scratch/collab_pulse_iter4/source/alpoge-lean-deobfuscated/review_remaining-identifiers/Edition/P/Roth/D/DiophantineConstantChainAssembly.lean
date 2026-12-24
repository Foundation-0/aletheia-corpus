/- Reading edition
For each admissible starting bound, derives five estimates. The fourth supplies Ridout’s
inequality. A computable starting bound yields three computable variants, and the final
theorems specialize both constructions.
-/

import P.Roth.M.MainBoundsAssembly
import P.Roth.B.BinomialFactorParameterSelection
import P.Roth.B.BinomialDepthTwoSqrtBound
import P.Roth.B.BinomialTailAdmissibility
import P.Roth.B.BinomialAuxExistence
import P.Roth.B.BinomialTailWittIndexComparison
import P.Roth.W.WeightedLatticeCountVersusVolume
import P.Roth.T.TruncatedSimplexVolumeFormula
import P.Roth.B.BinomialUpperTailConvexity

namespace ArithmeticCore.Roth2

theorem assemble_auxiliary_estimate : binomialFactorAuxExistence :=
  binomial_factor_aux_of_estimates binomial_upper_tail_scaling binomial_factor_parameter_selection depth_two_factor_aux_exists binomial_depth_two_sqrt_bound
    (binomial_aux_exists_of_count (witt_count_lt_of_lattice_estimates lattice_count_volume_comparison weighted_truncated_simplex_volume)) factor_aux_assembly good_reduction_discriminant_exists witt_linear_factorization witt_linear_form_product_ideal_bound derivative_mem_wittIdeal_sub_weight
    bounded_frobenius_certificate binary_homogeneous_bezout witt_variables_pow_mul_coeff bounded_graph_approximation frobenius_y_factor_reduction (factor_system_weight_reduction witt_variables_pow_mul_coeff) frobenius_xy_nonvanishing

theorem assemble_five_arithmetic_estimates : TruncatedRadicalLowerBound ∧ SUnitSplitLowerBound ∧ SUnitValueLowerBound ∧ SAdicRootApproxBound ∧ AbcExponentBound :=
  lower_bounds_of_reductions hRule ConstantTuple2.integer_vanishing_reduction assemble_auxiliary_estimate prime_selection_to_truncated_count balanced_to_general_truncated_count truncated_count_bound_reduction truncated_bound_consequence truncated_bound_to_ridout
    (abc_exponent_from_truncated_bound cubic_xy_sum_squarefree) admissibility_implies_binomial

theorem constant_chain_bounds {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) :
    TruncatedRadicalBoundWith (truncatedCountHeightBound B) ∧ SUnitSplitBoundWith (truncatedCountHeightBound B) ∧ SUnitValueBoundWith (truncatedCountHeightBound B) ∧ RidoutBoundWithConstant (ridoutHeightBound (truncatedCountHeightBound B)) ∧
      AbcExponentBoundSeq (depthTwoHeightBound (truncatedCountHeightBound B)) :=
  explicit_bounds_of_reductions hB assemble_auxiliary_estimate prime_selection_to_truncated_count balanced_to_general_truncated_count truncated_count_bound_reduction truncated_bound_consequence truncated_bound_to_ridout
    (abc_exponent_from_truncated_bound cubic_xy_sum_squarefree) admissibility_implies_binomial

theorem computable_constant_chain_results {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hBComputable : Computable B) : TruncatedRadicalComputable ∧ SUnitValueComputable ∧ SAdicRootApproxComputable :=
  computable_bounds_of_reductions hB hBComputable explicit_bounds_computable assemble_auxiliary_estimate prime_selection_to_truncated_count balanced_to_general_truncated_count truncated_count_bound_reduction truncated_bound_consequence truncated_bound_to_ridout
    (abc_exponent_from_truncated_bound cubic_xy_sum_squarefree) admissibility_implies_binomial

theorem imported_constant_chain_bounds :
    TruncatedRadicalBoundWith (truncatedCountHeightBound E.importedConstantZero) ∧ SUnitSplitBoundWith (truncatedCountHeightBound E.importedConstantZero) ∧ SUnitValueBoundWith (truncatedCountHeightBound E.importedConstantZero) ∧ RidoutBoundWithConstant (ridoutHeightBound (truncatedCountHeightBound E.importedConstantZero)) ∧
      AbcExponentBoundSeq (depthTwoHeightBound (truncatedCountHeightBound E.importedConstantZero)) :=
  constant_chain_bounds uniform_integer_vanishing

theorem imported_computable_results : TruncatedRadicalComputable ∧ SUnitValueComputable ∧ SAdicRootApproxComputable := computable_constant_chain_results uniform_integer_vanishing computable_imported_constant_zero

end ArithmeticCore.Roth2
