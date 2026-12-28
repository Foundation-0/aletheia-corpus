import CodingHomology.Suite.Codes
import CodingHomology.Suite.Sizes
import CodingHomology.Suite.Complexes
import CodingHomology.Suite.Graphs
import CodingHomology.Suite.Refused
/-
Written by python/test_coding_homology.py. Do not edit by hand.
-/
namespace CodingHomology.Suite
open Raw

/-- All genuine inputs. -/
def genuine : List Raw :=
  [good_code_hamming, good_code_simplex, good_code_extended_hamming, good_code_hamming_15, good_code_repetition_5,
   good_code_repetition_ring, good_code_parity_6, good_code_six_three_three, good_code_twelve_four_five,
   good_code_whole_space, good_dual_hamming_simplex, good_dual_simplex_hamming, good_dual_repetition_parity,
   good_dual_golay_24, good_dual_reed_muller_16, good_self_dual_two, good_self_dual_pairs,
   good_self_dual_extended_hamming, good_self_dual_golay_24, good_weights_hamming, good_weights_simplex,
   good_weights_extended_hamming, good_weights_repetition_5, good_weights_reed_muller_16, good_decode_hamming_one,
   good_decode_repetition_two, good_decode_golay_three, good_decode_nothing, good_decode_stalled_pattern,
   good_decode_tie, good_perfect_hamming, good_perfect_hamming_15, good_perfect_golay, good_perfect_repetition_3,
   good_perfect_repetition_7, good_perfect_whole_space, good_optimal_simplex, good_optimal_hadamard_12,
   good_optimal_hamming, good_optimal_parity_4, good_optimal_repetition_6, good_optimal_four_three,
   good_optimal_empty_words, good_excluded_four_two_three, good_excluded_six_three_four,
   good_excluded_seven_five_three, good_excluded_five_three_four, good_excluded_sixty_four,
   good_excluded_quarter_rate, good_maximal_greedy_7_3, good_maximal_greedy_6_4, good_maximal_greedy_8_5,
   good_maximal_two_words, good_maximal_small_but_stuck, good_maximal_single, good_complex_steane,
   good_distance_steane, good_complex_shor, good_distance_shor, good_complex_four_two_two,
   good_distance_four_two_two, good_complex_torus_2, good_distance_torus_2, good_complex_torus_3,
   good_distance_torus_3, good_complex_planar_3, good_distance_planar_3, good_complex_rectangle,
   good_distance_rectangle, good_complex_hamming_path, good_distance_hamming_path, good_complex_hamming_ring,
   good_complex_exact, good_nontrivial_steane_all, good_nontrivial_shor_column, good_nontrivial_torus_3_loop,
   good_nontrivial_torus_3_other, good_nontrivial_torus_3_diagonal, good_nontrivial_torus_3_moved,
   good_filling_two_squares, good_filling_all_squares, good_filling_steane_word, good_filling_shor_pair,
   good_basis_torus_2, good_basis_torus_3, good_basis_steane, good_basis_shor, good_basis_four_two_two,
   good_basis_hamming_path, good_clash_shifted_hamming, good_clash_one_place, good_clash_odd_weight,
   good_clash_last_rows, good_product_torus_2, good_product_torus_3, good_product_planar_3,
   good_product_hamming_path, good_product_hamming_ring, good_product_ones, good_product_zero_factor,
   good_four_cycle_stall, good_four_cycle_hamming, good_four_cycle_smallest, good_one_round_plane_2,
   good_one_round_plane_3, good_one_round_plane_4, good_one_round_ring_5, good_one_round_tetrahedron,
   good_stall_twelve_places, good_stall_ring_5, good_stall_ring_7, good_stall_path_5, good_uniform_two_four,
   good_uniform_triangle, good_uniform_one_five, good_uniform_three_four, good_uniform_three_four_ternary,
   good_uniform_free, good_uniform_none, good_plane_fano, good_plane_fano_other_basis, good_plane_fano_four_rows,
   good_plane_non_fano, good_plane_non_fano_scaled, good_regular_four_vertices, good_regular_triangle,
   good_regular_parallel, good_regular_three_four, good_minor_fano_line, good_minor_signs, good_minor_triangle,
   good_minor_five_ring, good_minor_single_entry, good_minor_inside]

/-- All inputs with a fault. -/
def tampered : List Raw :=
  [bad_code_01, bad_code_02, bad_code_03, bad_code_04, bad_code_05, bad_code_06, bad_code_07, bad_code_08,
   bad_dual_01, bad_dual_02, bad_dual_03, bad_selfDual_01, bad_selfDual_02, bad_selfDual_03, bad_weights_01,
   bad_weights_02, bad_weights_03, bad_weights_04, bad_weights_05, bad_decode_01, bad_decode_02, bad_decode_03,
   bad_decode_04, bad_perfect_01, bad_perfect_02, bad_perfect_03, bad_perfect_04, bad_optimal_01, bad_optimal_02,
   bad_optimal_03, bad_optimal_04, bad_optimal_05, bad_optimal_06, bad_optimal_07, bad_excluded_01, bad_excluded_02,
   bad_excluded_03, bad_excluded_04, bad_excluded_05, bad_maximal_01, bad_maximal_02, bad_maximal_03, bad_maximal_04,
   bad_maximal_05, bad_maximal_06, bad_complex_01, bad_complex_02, bad_complex_03, bad_distance_01, bad_distance_02,
   bad_distance_03, bad_distance_04, bad_distance_05, bad_distance_06, bad_distance_07, bad_distance_08,
   bad_distance_09, bad_distance_10, bad_distance_11, bad_distance_12, bad_distance_13, bad_nontrivial_01,
   bad_nontrivial_02, bad_nontrivial_03, bad_nontrivial_04, bad_filling_01, bad_filling_02, bad_basis_01,
   bad_basis_02, bad_basis_03, bad_basis_04, bad_basis_05, bad_clash_01, bad_clash_02, bad_clash_03, bad_product_01,
   bad_product_02, bad_product_03, bad_product_04, bad_fourCycle_01, bad_fourCycle_02, bad_fourCycle_03,
   bad_fourCycle_04, bad_oneRound_01, bad_oneRound_02, bad_oneRound_03, bad_oneRound_04, bad_stall_01, bad_stall_02,
   bad_stall_03, bad_stall_04, bad_stall_05, bad_uniform_01, bad_uniform_02, bad_uniform_03, bad_plane_01,
   bad_plane_02, bad_plane_03, bad_plane_04, bad_regular_01, bad_regular_02, bad_minor_01, bad_minor_02,
   bad_minor_03, bad_minor_04, bad_minor_05, bad_minor_06, bad_minor_07]

/-- All inputs that do not fit the format. -/
def malformed : List Raw :=
  [odd_a_list, odd_a_number, odd_a_text, odd_null, odd_no_kind, odd_kind_unknown, odd_kind_capital, odd_kind_as_list,
   odd_field_missing, odd_field_extra, odd_field_renamed, odd_key_twice, odd_kind_twice, odd_key_twice_inside,
   odd_decimal, odd_exponent, odd_not_a_number, odd_infinite, odd_decimal_before_key, odd_natural_negative,
   odd_natural_as_text, odd_natural_as_boolean, odd_natural_null, odd_natural_65, odd_natural_60_digits,
   odd_bound_unknown, odd_bound_as_number, odd_digit_two, odd_digit_negative, odd_digit_boolean, odd_digit_text,
   odd_matrix_empty, odd_matrix_without_columns, odd_matrix_ragged, odd_matrix_flat, odd_matrix_as_number,
   odd_matrix_33_rows, odd_word_too_short, odd_search_too_large, odd_widths_differ, odd_no_rows_below,
   odd_weights_too_few, odd_dual_weights_too_few, odd_weights_negative, odd_weights_huge, odd_weights_17_places,
   odd_weights_7_rows, odd_decode_heavy_error, odd_perfect_heavy, odd_perfect_13_checks, odd_words_of_other_length,
   odd_no_words, odd_maximal_9_places, odd_filling_too_long, odd_product_too_long, odd_product_wrong_width,
   odd_field_of_5, odd_field_as_text, odd_digit_2_in_binary, odd_matroid_8_places, odd_matroid_5_rows,
   odd_plane_6_points, odd_lines_as_number, odd_lines_as_text, odd_regular_other_width, odd_entry_as_text,
   odd_entry_65, odd_determinant_boolean, odd_minor_of_size_6]

/-- **Every genuine input proves its claim.** There are 134 of them. -/
theorem genuine_claims : ∀ x ∈ genuine, ∃ c, x.certificate = .ok c ∧ c.Claim := by
  refine List.forall_mem_cons.2 ⟨accepted_claim good_code_hamming_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_code_simplex_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_code_extended_hamming_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_code_hamming_15_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_code_repetition_5_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_code_repetition_ring_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_code_parity_6_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_code_six_three_three_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_code_twelve_four_five_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_code_whole_space_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_dual_hamming_simplex_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_dual_simplex_hamming_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_dual_repetition_parity_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_dual_golay_24_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_dual_reed_muller_16_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_self_dual_two_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_self_dual_pairs_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_self_dual_extended_hamming_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_self_dual_golay_24_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_weights_hamming_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_weights_simplex_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_weights_extended_hamming_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_weights_repetition_5_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_weights_reed_muller_16_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_decode_hamming_one_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_decode_repetition_two_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_decode_golay_three_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_decode_nothing_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_decode_stalled_pattern_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_decode_tie_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_perfect_hamming_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_perfect_hamming_15_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_perfect_golay_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_perfect_repetition_3_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_perfect_repetition_7_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_perfect_whole_space_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_optimal_simplex_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_optimal_hadamard_12_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_optimal_hamming_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_optimal_parity_4_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_optimal_repetition_6_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_optimal_four_three_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_optimal_empty_words_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_excluded_four_two_three_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_excluded_six_three_four_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_excluded_seven_five_three_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_excluded_five_three_four_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_excluded_sixty_four_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_excluded_quarter_rate_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_maximal_greedy_7_3_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_maximal_greedy_6_4_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_maximal_greedy_8_5_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_maximal_two_words_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_maximal_small_but_stuck_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_maximal_single_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_complex_steane_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_distance_steane_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_complex_shor_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_distance_shor_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_complex_four_two_two_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_distance_four_two_two_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_complex_torus_2_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_distance_torus_2_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_complex_torus_3_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_distance_torus_3_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_complex_planar_3_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_distance_planar_3_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_complex_rectangle_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_distance_rectangle_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_complex_hamming_path_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_distance_hamming_path_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_complex_hamming_ring_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_complex_exact_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_nontrivial_steane_all_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_nontrivial_shor_column_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_nontrivial_torus_3_loop_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_nontrivial_torus_3_other_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_nontrivial_torus_3_diagonal_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_nontrivial_torus_3_moved_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_filling_two_squares_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_filling_all_squares_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_filling_steane_word_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_filling_shor_pair_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_basis_torus_2_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_basis_torus_3_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_basis_steane_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_basis_shor_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_basis_four_two_two_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_basis_hamming_path_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_clash_shifted_hamming_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_clash_one_place_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_clash_odd_weight_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_clash_last_rows_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_product_torus_2_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_product_torus_3_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_product_planar_3_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_product_hamming_path_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_product_hamming_ring_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_product_ones_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_product_zero_factor_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_four_cycle_stall_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_four_cycle_hamming_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_four_cycle_smallest_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_one_round_plane_2_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_one_round_plane_3_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_one_round_plane_4_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_one_round_ring_5_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_one_round_tetrahedron_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_stall_twelve_places_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_stall_ring_5_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_stall_ring_7_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_stall_path_5_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_uniform_two_four_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_uniform_triangle_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_uniform_one_five_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_uniform_three_four_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_uniform_three_four_ternary_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_uniform_free_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_uniform_none_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_plane_fano_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_plane_fano_other_basis_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_plane_fano_four_rows_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_plane_non_fano_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_plane_non_fano_scaled_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_regular_four_vertices_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_regular_triangle_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_regular_parallel_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_regular_three_four_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_minor_fano_line_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_minor_signs_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_minor_triangle_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_minor_five_ring_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_minor_single_entry_verdict, ?_⟩
  refine List.forall_mem_cons.2 ⟨accepted_claim good_minor_inside_verdict, ?_⟩
  exact fun _ h => nomatch h

/-- Every one of the 108 tampered inputs is rejected with a list of faults. -/
theorem tampered_rejected : ∀ x ∈ tampered, ∃ tags, x.verdict = .rejected tags := by
  refine List.forall_mem_cons.2 ⟨⟨_, bad_code_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_code_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_code_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_code_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_code_05_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_code_06_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_code_07_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_code_08_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_dual_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_dual_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_dual_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_selfDual_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_selfDual_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_selfDual_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_weights_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_weights_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_weights_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_weights_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_weights_05_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_decode_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_decode_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_decode_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_decode_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_perfect_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_perfect_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_perfect_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_perfect_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_optimal_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_optimal_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_optimal_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_optimal_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_optimal_05_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_optimal_06_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_optimal_07_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_excluded_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_excluded_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_excluded_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_excluded_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_excluded_05_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_maximal_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_maximal_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_maximal_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_maximal_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_maximal_05_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_maximal_06_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_complex_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_complex_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_complex_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_distance_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_distance_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_distance_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_distance_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_distance_05_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_distance_06_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_distance_07_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_distance_08_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_distance_09_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_distance_10_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_distance_11_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_distance_12_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_distance_13_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_nontrivial_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_nontrivial_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_nontrivial_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_nontrivial_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_filling_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_filling_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_basis_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_basis_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_basis_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_basis_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_basis_05_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_clash_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_clash_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_clash_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_product_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_product_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_product_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_product_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_fourCycle_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_fourCycle_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_fourCycle_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_fourCycle_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_oneRound_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_oneRound_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_oneRound_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_oneRound_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_stall_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_stall_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_stall_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_stall_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_stall_05_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_uniform_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_uniform_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_uniform_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_plane_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_plane_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_plane_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_plane_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_regular_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_regular_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_minor_01_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_minor_02_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_minor_03_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_minor_04_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_minor_05_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_minor_06_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, bad_minor_07_verdict⟩, ?_⟩
  exact fun _ h => nomatch h

/-- Every one of the 69 malformed inputs is refused with a reason. -/
theorem malformed_refused : ∀ x ∈ malformed, ∃ why, x.verdict = .refused why := by
  refine List.forall_mem_cons.2 ⟨⟨_, odd_a_list_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_a_number_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_a_text_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_null_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_no_kind_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_kind_unknown_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_kind_capital_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_kind_as_list_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_field_missing_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_field_extra_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_field_renamed_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_key_twice_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_kind_twice_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_key_twice_inside_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_decimal_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_exponent_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_not_a_number_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_infinite_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_decimal_before_key_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_natural_negative_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_natural_as_text_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_natural_as_boolean_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_natural_null_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_natural_65_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_natural_60_digits_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_bound_unknown_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_bound_as_number_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_digit_two_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_digit_negative_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_digit_boolean_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_digit_text_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_matrix_empty_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_matrix_without_columns_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_matrix_ragged_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_matrix_flat_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_matrix_as_number_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_matrix_33_rows_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_word_too_short_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_search_too_large_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_widths_differ_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_no_rows_below_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_weights_too_few_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_dual_weights_too_few_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_weights_negative_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_weights_huge_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_weights_17_places_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_weights_7_rows_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_decode_heavy_error_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_perfect_heavy_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_perfect_13_checks_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_words_of_other_length_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_no_words_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_maximal_9_places_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_filling_too_long_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_product_too_long_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_product_wrong_width_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_field_of_5_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_field_as_text_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_digit_2_in_binary_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_matroid_8_places_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_matroid_5_rows_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_plane_6_points_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_lines_as_number_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_lines_as_text_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_regular_other_width_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_entry_as_text_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_entry_65_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_determinant_boolean_verdict⟩, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨_, odd_minor_of_size_6_verdict⟩, ?_⟩
  exact fun _ h => nomatch h

end CodingHomology.Suite
