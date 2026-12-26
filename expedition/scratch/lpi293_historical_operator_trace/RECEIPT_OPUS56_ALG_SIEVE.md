# Receipt: exact algebraic-DNA sieve (`hist_alg_sieve.c`)
- Build: `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` and `-O0 -g -fsanitize=address,undefined` (plus `-ffile-prefix-map`, path hygiene only): 0 warnings, 0 ASan/UBSan errors; `--self-test` 29/29 PASS on both.
- Parity, 2x O3 + 1x sanitizer, byte-identical: stdout `b70fabb1a255bbb779f249e4ae05470764cf2a13bc02710b4cb2e904824b9fe2`; results JSON hash below. Wall about 90 to 120 ms (O3), 2200 ms (sanitizer).
- 22 historical x 14 modern = 308 pairs. **Holm-significant at 0.05: 17 (pooled slot null) and 7 (null stratified by spectral/sequence kind)**, versus 0 for coarse text tags (figure from the brief, not rerun).
- **Count is not stable at B=10000**: 0.030797 is the Holm floor (0 hits). Six other seeds gave 10 to 20 pooled, 5 to 10 stratified; a side run at B=1000000 gave 20 and 7.
- **Meaning**: the null breaks up slots that are correlated within an object, so it tests feature co-occurrence, not historical influence. Whole-object permutation has p >= 1/14, so could never pass Holm.
- Of the 17: 13 are proven affine equivalences over Q, 2 share a difference order, 2 are not equivalences (trisection/C7: different C3 fields; Madhava d3/Clebsch: spurious).
## Top 6 matches by score (Holm p: pooled / stratified)
1. `wasan_cyclic_inradius_poly` = `clebsch_2k2_gram_9x`: Frobenius 12/12 all 1+1+1, 3 real roots; 0.0308 / 0.0308. Any two cubics with equally spaced rational roots match.
2. `buzjani_heptagon_cubic` = `c7_spectral_minimal_cubic`: Frobenius 12/12, C3, only 7 ramified, 3 real roots; 0.0308 / 0.0308. Same polynomial under x to 2x.
3. `khayyam_tangency_cusp` = `gram_envelope_3d_cusp_poly`: 12/12, double root, 2 distinct real; 0.0308 / 0.0602.
4. `kashi_sin1_shifted_cubic` = `gram_envelope_3d_cusp_poly`: 12/12, double root, related by x to -x; 0.0308 / 0.0602.
5. `nasir_tusi_walsh_h4` = `rank4_axial_2plus2_gram`: 12/12, two double roots; 0.0308 / 0.0308.
6. `khayyam_tangency_cusp` = `incentre_sq_gram_8x`: 11/12, double root; 0.0582 / 0.0885, NOT significant (tied at score 84 with `heptagon_cone_gram_4x`, 0.0308 / 0.0885).
## Top 4 lifts, degree 3 to 4 (0 of 26 lift pairs significant; all four Holm p = 1.0000 / 1.0000; tied at lift score 30)
- `khayyam_tangency_cusp` to `rank4_axial_3plus1_gram`: 11/12, repeated degree 1 to 2 (triple root).  `khayyam_tangency_cusp` to `rank4_axial_2plus2_gram`: 11/12, 1 to 2 (two double roots).
- `khayyam_tangency_cusp` to `maxwell_caustic_fold_poly`: 11/12, 1 to 2 (triple root).  `khayyam_tangency_cusp` to `union_closed_b3_gram`: 11/12, 1 to 2 (same matrix as 3plus1, so a duplicate).
- Brief corrections: minimal order of n^3 mod 3 is 2, not 3 (n^3 = n); x^4+1 is reducible mod every prime but fully split only for p = 1 mod 8; at 12 terms Berlekamp-Massey gives 6 for both Catalan and n^5, so finite differences separate them.
- SHA-256: `hist_alg_sieve.c` `3a7fa3bc42e060827d3d6b39aa80f53e923f245f7d3dc534bb235643e5c9098c`; input JSON `0247a43c3620d582ffd33358f02473f30d8a2365f9991958c7e864147bf6a9cc`; `ALG_SIEVE_RESULTS.json` `5972d28b59aa3b46d5bbe324c040a1d4f49ac297f51e8d964fced7d1aee4fb8f`.
