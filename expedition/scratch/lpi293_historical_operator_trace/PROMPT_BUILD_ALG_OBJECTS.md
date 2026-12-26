# Build Exact-Integer Pure-Math Algebraic Objects Dataset (`ALGEBRAIC_OBJECTS_PURE_MATH.json`)

Build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ALGEBRAIC_OBJECTS_PURE_MATH.json` containing **exact integer payloads ONLY** (zero floats, zero ML/NN/quantization terms — 100% pure mathematics & classical science!) so our C11 algebraic-DNA fingerprinter (`hist_alg_sieve.c`) can immediately ingest it without repo browsing.

## Exact JSON Schema
```json
{
  "schema": "lpi293.algebraic_objects_pure_math.v1",
  "historical_objects": [
    {
      "id": "tusi_cubic_margin_poly",
      "scholar_or_domain": "Sharaf al-Din al-Tusi",
      "century_ce": 12,
      "kind": "poly",
      "description": "27*x^2*(1-x) - 4 = -27*x^3 + 27*x^2 - 4 (double root cusp at x=2/3)",
      "coeffs": [-4, 0, 27, -27]
    }
  ],
  "modern_objects": [
    {
      "id": "incentre_sq_gram_8x",
      "scholar_or_domain": "incentre-lattices",
      "century_ce": 21,
      "kind": "sym_matrix",
      "description": "8 * IncentreSq 3x3 Gram matrix (spectrum 3,3,2; tau=-1 cusp)",
      "dim": 3,
      "entries": [3, 0, 0, 0, 3, 0, 0, 0, 2]
    }
  ]
}
```
Allowed `kind` values:
- `"poly"`: `"coeffs": [c_0, c_1, ..., c_d]` (ascending powers of `x`, exact small integers, `1 <= d <= 10`, `c_d != 0`, keep magnitudes modest so integer arithmetic stays clean!)
- `"sym_matrix"`: `"dim": n` (`2 <= n <= 6`), `"entries": [n*n exact integers in row-major order, strictly symmetric M[i][j] == M[j][i]]`
- `"sequence"`: `"terms": [a_0, ..., a_m]` (`8 <= len <= 14` exact integers)

## Required Entries (`>= 20` historical + `>= 12` modern = `>= 32` total!)
Verify exact integer formulas cleanly (you may inspect `[REDACTED_SECRET:unix_home_path]/Projects/bayt-al-hikma` or `[REDACTED_SECRET:unix_home_path]/Projects/hist0ria` briefly if helpful, keeping total runtime `< 120s`!):

### Historical Objects (`>= 20`, exact integers!):
1. `tusi_cubic_margin_poly` (12c, poly): `[-4, 0, 27, -27]` (`27 x^2(1-x) - 4`, double-root cusp!)
2. `tusi_shifted_sos_poly` (12c, poly): `2(3s-1)^2(6s+1)` expanded: `[2, 0, -54, 108]` -> double root at `s=1/3`!
3. `khayyam_conic_cubic` (11c, poly): `x^3 + 2x - 2` -> `[-2, 2, 0, 1]` (irreducible `S_3` cubic)
4. `khayyam_tangency_cusp` (11c, poly): `x^3 - 3x + 2` -> `[2, -3, 0, 1]` (tangent conic double root!)
5. `haytham_specular_quartic` (11c, poly): real Alhazen specular quartic `x^4 - 2x^3 + 2x - 1` or non-degenerate rational case (verify exact integer Alhazen quartic from `bayt-al-hikma`/`hist0ria`, e.g. with irreducible mod-3 Ferrari resolvent!)
6. `haytham_ferrari_resolvent_mod3` (11c, poly): the corresponding exact Ferrari cubic resolvent irreducible mod 3 (e.g., `y^3 - y - 1` or exact resolvent from `bayt-al-hikma`/`hist0ria`!)
7. `kashi_trisection_sin1_poly` (15c, poly): integer Chebyshev/trisection cubic `4x^3 - 3x + 1` or `8x^3 - 6x + 1` (cyclic `C_3` Galois group for `cos(2pi/9)`!) — include BOTH `kashi_trisection_cubic` (`[1, -6, 0, 8]` `C_3`) AND `kashi_sin1_shifted` (`[-1, -3, 0, 4]` `S_3`)!
8. `farisi_rainbow_fold_poly` (14c, poly): exact rainbow fold cubic/quartic for rational refractive index `n = 4/3`, `k=1` (e.g. from `3*cos^2(i) = 4 - n^2` -> `27 x^2 - 20 = 0` or exact rational deviation derivative polynomial!)
9. `nasir_tusi_walsh_h4` (13c, sym_matrix, dim=4): 4x4 Walsh-Hadamard matrix `[[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]`
10. `nasir_tusi_couple_sym` (13c, sym_matrix, dim=2): `[[2,0],[0,0]]` or symmetric projection `[[1,1],[1,1]]`
11. `madhava_pade_denom_d3` (14c, poly): `4x^3 + 5x` -> `[0, 5, 0, 4]`
12. `madhava_pade_denom_d4` (15c, poly): `16x^4 + 56x^2 + 9` -> `[9, 0, 56, 0, 16]`
13. `shen_kuo_tetrahedral_seq` (11c, sequence): `[1, 4, 10, 20, 35, 56, 84, 120, 165, 220, 286, 364]` (exact `\Delta^4 = 0`!)
14. `haytham_fourth_power_sum_seq` (11c, sequence): `[0, 1, 17, 98, 354, 979, 2275, 4676, 8772, 15333, 25333, 39974]` (`sum_{j=0}^n j^4`, exact `\Delta^6 = 0`!)
15. `buzjani_heptagon_cubic` (10c, poly): `8x^3 + 4x^2 - 4x - 1` (`[-1, -4, 4, 8]`, minimal poly of `cos(2pi/7)`, `C_3` Galois group!)
16. `minggatu_catalan_seq` (18c, sequence): `[1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862, 16796, 58786]`
17. `karaji_binomial_pascal_seq` (11c, sequence): `[1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78]` (triangular numbers, `\Delta^3 = 0`)
18. `samawal_laurent_reciprocal_poly` (12c, poly): exact polynomial from al-Samawal's division witness (e.g. `x^4 + 2x^3 + 3x^2 + 2x + 1 = (x^2+x+1)^2` or exact witness from `bayt-al-hikma`)
19. `kindi_tree_vs_c4_dist_mat` (9c, sym_matrix, dim=4): `C_4` cycle distance matrix `[[0,1,2,1],[1,0,1,2],[2,1,0,1],[1,2,1,0]]`
20. `wasan_cyclic_inradius_poly` (18c, poly): exact Heron/Brahmagupta cyclic-quadrilateral inradius quadratic/cubic witness (e.g., `(x-1)(x-2)(x-3)` or Brahmagupta rational cyclic quad)
21. `plimpton_pythagorean_quad` (c=-18, poly): `x^2 - 2x - 1` or `120x^2 - 238x + 119` (Plimpton 322 row 1 `(119, 120, 169)`!)
22. `thabit_amicable_n3_poly` (9c, poly): `x^3 - 3x^2 + 2x` or exact Thabit polynomial from `bayt-al-hikma`!

### Modern Pure-Math Objects (`>= 12`, exact integers, ZERO ML/NN/quantization terms!):
1. `incentre_sq_gram_8x` (sym_matrix, dim=3): non-diagonal rotated exact integer Gram with spectrum `(3, 3, 2)` (e.g., orthogonal integer transform or exact scaled `IncentreSq` Gram matrix from `incentre-lattices`, `tau=-1` double root!)
2. `heptagon_cone_gram_4x` (sym_matrix, dim=3): exact integer Gram matrix with spectrum `(2, 1, 1)` (`tau=+1` double root!)
3. `clebsch_2k2_gram_9x` (sym_matrix, dim=3): exact integer Gram matrix with spectrum `(4, 3, 2)` (singular median `D=0`!)
4. `k14_apex_gram_3x` (sym_matrix, dim=3): `3*I_3` (triple root `s=(1/3,1/3,1/3)`)
5. `rank4_axial_3plus1_gram` (sym_matrix, dim=4): exact integer 4x4 symmetric matrix with spectrum `(5, 1, 1, 1)` (e.g. `I_4 + J_4`!)
6. `rank4_axial_2plus2_gram` (sym_matrix, dim=4): exact integer 4x4 symmetric matrix with spectrum `(3, 3, 1, 1)` (`2I_4 + block(J_2, J_2)`!)
7. `maxwell_caustic_6to4_poly` (poly): exact integer caustic fold / discriminant polynomial from `[REDACTED_SECRET:unix_home_path]/Projects/point-charges` (or exact degree-4 rational fold polynomial `x^4 - 6x^2 + 8x - 3` which has triple/double caustic root!)
8. `horn_copositive_5x5` (sym_matrix, dim=5): exact 5x5 Horn matrix (`[[1,-1,1,1,-1],[-1,1,-1,1,1],[1,-1,1,-1,1],[1,1,-1,1,-1],[-1,1,1,-1,1]]` — famous `COP \ (PSD + N)` witness!)
9. `c7_odd_girth_adj` (sym_matrix, dim=7 — wait keep `dim <= 6`, so use `c5_odd_girth_adj` dim=5 cyclic `C_5` adjacency matrix AND `c7_charpoly_factor` poly `x^3 + x^2 - 2x - 1` which is the exact `C_7` spectral minimal polynomial `2 cos(2pi/7)` — notice how that matches `buzjani_heptagon_cubic` `8x^3 + 4x^2 - 4x - 1` via exact `C_3` Galois DNA!!)
10. `fp_delta_b_cubic_seq` (sequence): exact values of `n^3` `[0, 1, 8, 27, 64, 125, 216, 343, 512, 729, 1000, 1331]` (`\Delta^4 = 0`, `\Delta^3 = 6 = 3!` -> vanishes mod 3!)
11. `fp_delta_b_quintic_seq` (sequence): exact values of `n^5` `[0, 1, 32, 243, 1024, 3125, 7776, 16807, 32768, 59049, 100000, 161051]` (`\Delta^5 = 120 = 5!` -> vanishes mod 5!)
12. `gram_envelope_3d_cusp_poly` (poly): `(3x - 1)^2(3x + 2) - 0` or exact centered cubic `x^3 - 3x + 2` / `4t^3 - 3t - 1`!
13. `union_closed_b3_incidence` (sym_matrix, dim=4): exact 4x4 intersection Gram matrix of a union-closed family!

## Validation
1. Verify EVERY symmetric matrix is strictly symmetric (`M[i][j] == M[j][i]`) and has exact expected spectrum/determinant using Python (`python3 -I -B`).
2. Verify valid JSON (`python3 -I -B -m json.tool`), ZERO floats anywhere in the JSON, ZERO ML/NN/quantization/inference strings, ZERO `/home/` paths, ZERO em/en dashes, ZERO `__pycache__`.
3. Write a `<= 12` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/RECEIPT_ALG_OBJECTS.md` with counts (`H`, `M`, total) and SHA-256 of `ALGEBRAIC_OBJECTS_PURE_MATH.json`.
