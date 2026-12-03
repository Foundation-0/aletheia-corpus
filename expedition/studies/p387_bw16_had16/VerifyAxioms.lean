/-
SPDX-License-Identifier: Apache-2.0
Automated axiom audit for `BW16Hadamard`: every public theorem must depend on at most
`[propext, Quot.sound]` (zero `sorryAx`, zero `Classical.choice`, zero `Lean.ofReduceBool`).
-/
import BW16Hadamard

#print axioms BW16Had16.H16_eq_kron_H4
#print axioms BW16Had16.H4_symm
#print axioms BW16Had16.H16_symm
#print axioms BW16Had16.H4_orthog
#print axioms BW16Had16.H16_orthog
#print axioms BW16Had16.H16_orthog_left
#print axioms BW16Had16.H4_involution_dyadic
#print axioms BW16Had16.H16_involution_dyadic
#print axioms BW16Had16.H4_inner_scale4
#print axioms BW16Had16.H4_parseval_norm_sq
#print axioms BW16Had16.H16_inner_scale16
#print axioms BW16Had16.H16_parseval_norm_sq
#print axioms BW16Had16.perturbed_H4_not_orthog
#print axioms BW16Had16.Had163_orthog
#print axioms BW16Had16.Had163_orthog_left
#print axioms BW16Had16.Had163_parseval_norm_sq
#print axioms BW16Had16.hadToBitInt_one
#print axioms BW16Had16.hadToBitInt_neg_one
#print axioms BW16Had16.bitToHadInt_zero
#print axioms BW16Had16.bitToHadInt_one
#print axioms BW16Had16.bit_had_roundtrip
#print axioms BW16Had16.had_bit_roundtrip
#print axioms BW16Had16.H16_signedRows_biject_RM14
#print axioms BW16Had16.RM14_biject_signedH16Rows
#print axioms BW16Had16.geoRefineMasks_eq_RM14
#print axioms BW16Had16.RM14_injective
#print axioms BW16Had16.RM14_zero
#print axioms BW16Had16.RM14_xor_closed
#print axioms BW16Had16.RM14_weight_cases
#print axioms BW16Had16.RM14_weight_enumerator
#print axioms BW16Had16.RM14_min_distance
#print axioms BW16Had16.RM14_self_orthogonal
#print axioms BW16Had16.Had163_row9_not_in_RM14
#print axioms BW16Had16.LambdaA_RM14_zero
#print axioms BW16Had16.LambdaA_RM14_neg
#print axioms BW16Had16.LambdaA_RM14_add
#print axioms BW16Had16.BW16_zero
#print axioms BW16Had16.BW16_neg
#print axioms BW16Had16.BW16_add
#print axioms BW16Had16.BW16_int_mul
#print axioms BW16Had16.InBW16_iff_mod2_and_sum_mod4
#print axioms BW16Had16.LambdaA_RM24_zero
#print axioms BW16Had16.LambdaA_RM24_neg
#print axioms BW16Had16.LambdaA_RM24_add
#print axioms BW16Had16.LambdaA_RM14_subset_RM24
#print axioms BW16Had16.LambdaA_RM14_normSq_mod4
#print axioms BW16Had16.LambdaA_RM14_nonzero_coset_normSq_ge_8
#print axioms BW16Had16.LambdaA_RM14_min_norm_sq
#print axioms BW16Had16.LambdaA_RM14_minimal_eq_axes
#print axioms BW16Had16.BW16_strict_index2_sublattice
#print axioms BW16Had16.BW16_min_norm_sq
#print axioms BW16Had16.LambdaA_RM24_min_norm_sq
#print axioms BW16Had16.H16_automorphism_BW16
#print axioms BW16Had16.H16_automorphism_BW16_involutive
#print axioms BW16Had16.H16_breaks_LambdaA_RM14
#print axioms BW16Had16.hermite_gamma16_exact_values
#print axioms BW16Had16.hermite_gamma16_strict_chain
#print axioms BW16Had16.BW16_vs_LambdaRM14_exact_ratios
