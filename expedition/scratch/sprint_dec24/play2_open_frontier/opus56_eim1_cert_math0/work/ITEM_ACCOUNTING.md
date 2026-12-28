# The 39 items marked COMPLETELY_MISSING, one by one (internal file, not for publication)

Baseline: EIM1_RETRO_GAP_AUDIT.md. It predates the merge of math0 #341. The live post now states these items
in prose, so none is missing from the text. This table is about certification in this deliverable.

L = core statement is a Lean theorem. P = part in Lean, rest named. N = no Lean proof here.

| Item | Class | Lean | What stays outside Lean |
|---|---|---|---|
| E05 | L | russell_width, hooke_width | |
| E10 | L | serial, parallel, normal_form, kernel | |
| E19 | L | picture_bits, picture_entropy | |
| E20 | P | shuffle_mean (exact mean 9689.81; the audit had a sampled 9687.36) | mean of the row-preserving null (simulation) |
| E22 | P | silence, steady (law for one voice) | same law for all voices together |
| E23 | P | single_dip (no empty lines, any clumping) | case with empty lines |
| E24 | N | (one_more gives the exact whole-number comparison) | Lambert-W formula, real analysis |
| E25 | L | doubling, clump_switch | |
| E26 | P | rare_switch, in_step, in_step_short, separate | run-count sum P_m(w) |
| E29 | P | runs_closed | growth constant tau_B |
| E30 | P | price_lower, rate_2..6,8,16, price_two, char_2..6, largest_root_2..6 | Kraft step from price to note length |
| E31 | P | late_story, late_injective (overflow obstruction) | asymptotics with kappa |
| E33 | L | gap_identity, below_root | |
| E34 | P | redundancy, equal_use_gap | integral form |
| E35 | N | | variance bounds, real analysis |
| E36 | P | tree_upper, most_upper (two letters) | total-cost recursion G(n), more letters |
| E37 | P | price_rule_misses (counterexample) | greedy bound and equality case |
| E38 | L | redundancy | |
| E39 | P | cheap_pair_loses | tree recursion and long-run rate |
| E41 | L | robin_channel, robin_wave, plan_lower | |
| E42 | L | window_bound | |
| E43 | P | global_bound, capped, uncapped, both_met | general min formula |
| E44 | P | byte_bound, layer_uneven | general skew and Gini curve |
| E45 | L | byte_met | |
| E53 | P | moves_iff, tight_iff, release_iff (free strings) | frozen strings (study program) |
| E54 | L | acts_iff, count_four, count_touch, count_both, four_tables, last_start | |
| E59 | L | eleven_signs | |
| E60 | L | code_iff_free, dual_iff, code_distance, minimum_words, dual_distance, tag_unique | weight table: Python |
| E61 | L | winter_wool | |
| E62 | L | darwin_diagonal | |
| E63 | L | one_or_two, one_or_two_met | |
| E64 | L | rhythm_game | |
| E65 | L | ring_pairs | |
| E66 | L | timetable | that the integer is a Unix time is an inference |
| E69 | N | | permutation test on archive data, not a theorem |
| E75 | L | agree_ne, match_wins, looks_back, looks_here, pointer_total | |
| E76 | L | match_wins, looks_back | |
| E77 | L | order_blind, blind_pair, summary_bound | |
| E78 | L | themes | |

Totals: L 22, P 14, N 3 (E24, E35, E69). Sum 39.
