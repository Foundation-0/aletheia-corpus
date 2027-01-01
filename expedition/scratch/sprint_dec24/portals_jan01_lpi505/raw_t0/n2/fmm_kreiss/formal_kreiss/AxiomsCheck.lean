import ExactKreiss

/-!
# Type-Signature and Axiom Audit for `ExactKreiss`

Verifies the exact Mathlib type signature (`#check`) and axiom footprint (`#print axioms`)
of every exported theorem in the formalization.
-/

-- Constants & algebraic identities (Section 1 & Section 7)
#check @ExactKreiss.bVal_eq_two_d_div
#check @ExactKreiss.bVal_KOfB
#check @ExactKreiss.bVal_strictMono
#check @ExactKreiss.bVal_tendsto_near_one
#check @ExactKreiss.one_sub_bVal_tendsto_atTop

-- Lemma 1 & Lemma 2 (Section 2)
#check @ExactKreiss.balanced_perturbation_ineq
#check @ExactKreiss.mobius_circle_balancing

-- Proposition 3 (Section 3)
#check @ExactKreiss.resolvent_sampling_bound

-- Main Upper Bound Theorem (Section 4)
#check @ExactKreiss.upper_bound_power_index
#check @ExactKreiss.upper_bound_minimal_poly
#check @ExactKreiss.upper_bound_fin_dim

-- Main Lower Bound Theorem (Sections 5 and 6)
#check @ExactKreiss.weightedShift_hasKreissBound
#check @ExactKreiss.finiteShift_hasKreissBound
#check @ExactKreiss.exists_nilpotent_lower_bound

-- Exact Limit Theorem (Section 1)
#check @ExactKreiss.M2_bddAbove
#check @ExactKreiss.M_pow_bddAbove
#check @ExactKreiss.tendsto_log_M2_div_log
#check @ExactKreiss.tendsto_log_M_pow_div_log

-- Corollary 4 (Section 6)
#check @ExactKreiss.weightedShift_exact_kreissConst
#check @ExactKreiss.sharp_critical_sampling_exponent

-- Endpoint & Asymptotics (Section 7)
#check @ExactKreiss.k_eq_one_power_bound
#check @ExactKreiss.k_eq_one_attained_dim2
#check @ExactKreiss.M2_k_eq_one_eq_two
#check @ExactKreiss.tendsto_log_M2_k_eq_one
#check @ExactKreiss.no_inv_K_gap_large_K

#print axioms ExactKreiss.balanced_perturbation_ineq
#print axioms ExactKreiss.mobius_circle_balancing
#print axioms ExactKreiss.resolvent_sampling_bound
#print axioms ExactKreiss.upper_bound_power_index
#print axioms ExactKreiss.upper_bound_minimal_poly
#print axioms ExactKreiss.upper_bound_fin_dim
#print axioms ExactKreiss.weightedShift_hasKreissBound
#print axioms ExactKreiss.finiteShift_hasKreissBound
#print axioms ExactKreiss.exists_nilpotent_lower_bound
#print axioms ExactKreiss.M2_bddAbove
#print axioms ExactKreiss.M_pow_bddAbove
#print axioms ExactKreiss.tendsto_log_M2_div_log
#print axioms ExactKreiss.tendsto_log_M_pow_div_log
#print axioms ExactKreiss.weightedShift_exact_kreissConst
#print axioms ExactKreiss.sharp_critical_sampling_exponent
#print axioms ExactKreiss.k_eq_one_power_bound
#print axioms ExactKreiss.k_eq_one_attained_dim2
#print axioms ExactKreiss.M2_k_eq_one_eq_two
#print axioms ExactKreiss.tendsto_log_M2_k_eq_one
#print axioms ExactKreiss.bVal_tendsto_near_one
#print axioms ExactKreiss.one_sub_bVal_tendsto_atTop
#print axioms ExactKreiss.no_inv_K_gap_large_K
