import S224

-- Family 1: 600-Cell V120 Covering vs Packing Obstruction & V720 Refinement (7 theorems)
#print axioms S224.zphi_ring_laws_and_golden_identity
#print axioms S224.v120_cardinality_strata_and_unit_norm
#print axioms S224.v120_binary_icosahedral_2I_closure_and_generators
#print axioms S224.v120_nearest_neighbor_packing_cos36_and_half_angle_18
#print axioms S224.v120_tetrahedral_cell_and_circumcenter_covering_radius
#print axioms S224.v120_covering_strictly_exceeds_packing_obstruction
#print axioms S224.v720_dual_union_covering_refinement_and_1389_corner_witness

-- Family 2: Hardware Layout & Register Bounds (4 theorems)
#print axioms S224.c4_table1_66b_cacheline_misalignment_obstruction
#print axioms S224.v720_uint16_64b_exact_cacheline_alignment_and_vram_4x
#print axioms S224.lut60_axis_major_spill_vs_token_transposed_30x_register_bound
#print axioms S224.c4_v720_codebook_bit_packing_injective_and_bounds

-- Family 3: Two-Sided Quaternion RoPE, Hopf 2*beta Doubling, & 0-bpw k_bias (6 theorems)
#print axioms S224.quaternion_rope_two_sided_exact_identity
#print axioms S224.quaternion_rope_basis_action_and_isometry
#print axioms S224.hopf_fibration_s3_to_s2_sphere_identity
#print axioms S224.hopf_left_fiber_invariance_and_right_2beta_doubling
#print axioms S224.rope_linear_kbias_separation_and_zero_bpw_residual
#print axioms S224.rope_adjoint_query_key_inner_product_invariance

-- Family 4: ANNA Rank-1 Antipodal Collapse vs EpiJEPA Gram-Det + SOP-16 Heritage Bridge (7 theorems)
#print axioms S224.anna_spherical_chordal_dirichlet_identity
#print axioms S224.anna_rank1_antipodal_collapse_zero_dirichlet_witness
#print axioms S224.epijepa_gram_det_rank1_vs_orthogonal_exact_inequality
#print axioms S224.epijepa_gram_det_4x4_antipodal_witness_separation
#print axioms S224.sop16_girih_half_zphi_closure_and_v120_bridge
#print axioms S224.sop16_kashi_rational_chord_and_cubic_contraction
#print axioms S224.sop16_tusi_couple_sum_difference_and_isoclinic_bridge
