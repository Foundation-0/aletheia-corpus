# Receipt: hist_op_matcher C11 engine
- Build: `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` and `-std=c11 -O0 -g -Wall -Wextra -Werror -fsanitize=address,undefined`; warnings 0; ASan/UBSan errors 0; `--self-test` PASS (both binaries, exit 0)
- stdout SHA-256, identical in 2x O3 and 1x sanitizer run: `3e93df845d1674a7ca9be44fc157c5d192d960bc2a06793834b34ad39c071ab2`
- JSON SHA-256 (`MATCHER_RESULTS_PURE_MATH.json`), identical in the same 3 runs: `7cb71941a842da3122dd24877356c951b92e7e522bc472b21a29ed414bbffdf1`
- Wall time: 64 ms and 67 ms (O3), 378 ms (sanitizer), B=10000, seed 0xA1E7E1A293
- Null: edge-swap chain on target x tag matrix, exact row and column sums checked on every sample, historical side fixed
- Counts: 58 historical records, 13 target classes, 754 pairs; raw p <= 0.05: 26; Holm-significant (p_holm <= 0.05): **0**
- Resolution limit: at B=10000 the lowest possible p_holm is 754/10001 = 0.0754, so 0.05 needs B >= 15079. At B=1000000 (3 seeds) the count is still 0, min p_holm 0.59 to 0.66
- Longest chain: 11 records, babylon_plimpton_regular_reciprocal (c. -18) -> minggatu_catalan_sine_series (c. 18); 6 chains tie at 11; edges mean tag overlap, not documented influence
- Top 5 missed forks (none significant after Holm; ranks 2 to 5 tie at p_holm 1 and are ordered by IDF):
  1. farisi_rainbow_caustic_order -> maxwell_caustic_6to4, 3/1, p_holm 0.678532, missing phase_cancellation
  2. buzjani_isoperimetric_ratios -> gram_envelope_3d, 3/1, p_holm 1, missing matrix_lifting_candidate
  3. sharaf_tusi_treatise_on_equations -> clebsch_2K2_saturation, 3/1, p_holm 1, missing exact_rational
  4. flux_helicity_projector_algebra -> spectral_turan_rank3, 3/1, p_holm 1, missing sos_margin
  5. hurwitz_quaternion_norm_composition -> spectral_turan_rank3, 3/1, p_holm 1, missing sos_margin
- Top hub: buzjani_isoperimetric_ratios (4 targets, 22105831 micro-IDF); top orphan: madhava_nilakantha_pi_end_correction (residual 8795530 micro-IDF)
- `hist_op_matcher.c` SHA-256: `0d05ac98d5c079ae408a8b3cbfd31c23ec9b29c309de4381dff2145a43d3d357`
