Adds `studies/graham-pebbling-dyadic-spectral/`, a standalone Lean 4.37.1 (`Init` only, 277 public theorems) and exact Python verification study covering sharp Graham pebbling counterexamples, q-Pochhammer DAG contraction, cyclotomic spectral blindness with an algebraic Newton majorant, and comb-scan order statistics.

## Summary of proved results

| Pillar | Headline Lean theorems (`GrahamPebblingDyadicSpectralCore.lean`) | Exact Python witness (`verify_graham_pebbling_dyadic_spectral.py`) |
| --- | --- | --- |
| **1. Dyadic impossibility and Graham counterexamples** | `dyadic_partition_impossibility`, `arms_le_15_cannot_beat_4b`, `FactorSystem.refutes_graham`, `graham_disproof_D67_N69731` (`2,096` masks, `D = 67`, `N = 69,731`), `graham_disproof_D53_N7412` (`268` algebraic masks, `D = 53`, `N = 7,412`), `m16_mask_lower_bound_and_D53_optimality` | Exhaustive `65,535/65,535` active subset check on `268` masks, `33`-cell symmetric `M16`, `78,733,580,827x` floor vertex reduction vs `D = 199, N = 583,573,301,090,804`, `266`-mask floor locking `D = 53` minimal for `m = 16, b = 8` |
| **2. q-Pochhammer contraction and automatic words** | `affine_lyapunov_wall`, `affine_lyapunov_lower_bound`, `budnitz_optimal_affine_7_5` (`7/5 < 2` optimal at `alpha = 4, rmax = 1/2`), `qPoch_dag_bound`, `qPoch_chain_exact_attainment`, `alpha_one_chain_exponential_growth`, `thueMorse_superlinear_5_over_4`, `rudinShapiro_superlinear_8_over_5` | Optimal affine constant `7/5`, `4` exact chain depths, diamond DAG check at `alpha = 5/4`, Thue-Morse ideals (`32`, `1,024`, `32,768`), Rudin-Shapiro `289` strata at `k = 2` |
| **3. Cyclotomic blindness and Newton majorant** | `cr_binomial_expansion`, `cyclotomic_star_blindness` (`Delta b_n = 0` for `n < N` over `CR R`), `cyclotomic_star_first_nonzero` (`Delta b_N = N * eta^N`), `gaussian_int_N4_cyclotomic_witness`, `newton_majorant_coeff_bound`, `newton_majorant_poly_bound`, `newton_majorant_beats_stone_M12` | `7` cyclotomic star orders, `N = 4` Gaussian-integer witness (`109/225` Hilbert-Schmidt norm), exact `>= 28,628x` ratio vs Stone bound at `M = 12, B = 1, R = 2, eps = 1/1000` |
| **4. Comb-scan statistics, skew, and truncation** | `comb_3sol_same_wave_sum` (`2 * sameWaveSum3 N = N * (3N + 1)`), `comb_3sol_shrink_and_N8_exact`, `sm_skew_partition_and_asymmetry`, `memorylessness_truncation_bias_identity`, `hanke_sec3_truncation_coefficient_894` | `sameWaveSum3 8 = 100`, `25/32` shrinkage, `793/16` same-wave expectation, `1623271/65536` reversed pairs, `81/65536` quadrant probability, `894` cutoff coefficient |

## Scope and boundaries

`m16_mask_lower_bound_and_D53_optimality` locks `D = 53` minimal for `m = 16, b = 8` factor systems built from `M16`, not across unrelated graph families. `qPoch_dag_bound` proves finite-depth contraction from explicit hypotheses and does not claim a general solution to the Erdos-Ulam problem.

The Newton majorant theorems bound formal series coefficients and truncated polynomials without complex analytic root-perturbation bounds. The comb-scan and memorylessness results formalize discrete sums and ring identities from stated hypotheses without hardware benchmarks.

## Changes

| File | Summary |
| --- | --- |
| `studies/graham-pebbling-dyadic-spectral/GrahamPebblingDyadicSpectralCore.lean` | 8,496 lines, 277 public theorems (`Init` only, zero `sorry`, zero `native_decide`, zero custom axioms) |
| `studies/graham-pebbling-dyadic-spectral/check_axioms.lean` | Prints `#print axioms` for all 277 public theorems |
| `studies/graham-pebbling-dyadic-spectral/verify_graham_pebbling_dyadic_spectral.py` | Independent Python verifier (`int` and `fractions.Fraction`, zero floats, zero bare `assert`s) |
| `studies/graham-pebbling-dyadic-spectral/README.md` | Study overview, theorem map, boundaries, and reproduction commands |
| `studies/graham-pebbling-dyadic-spectral/SHA256SUMS.txt` | SHA-256 checksums for the four study files |

## Verification

| Check | Result |
| --- | --- |
| `lean -M 2048 -j 1 -DwarningAsError=true -o GrahamPebblingDyadicSpectralCore.olean GrahamPebblingDyadicSpectralCore.lean` | Exit 0 (0 errors, 0 warnings) |
| `LEAN_PATH=. leanchecker --fresh GrahamPebblingDyadicSpectralCore` | Exit 0 |
| `LEAN_PATH=. lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean` | Exit 0 (277/277 audited: 38 zero-axiom, 239 standard axioms only, 0 forbidden) |
| Uncached axiom closure audit (`--all --compare-lean-cache --fail-on-cache-bug`) | `2,134` roots, `5,417` exact nodes, `5,535` hardened nodes, `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| `verify_graham_pebbling_dyadic_spectral.py` in `-I -B`, `-I -O -B`, and `-I -B -W error` | Byte-identical stdout (`1b82645e0b50`), empty stderr, payload SHA-256 `0f504a707258` |
| `sha256sum -c SHA256SUMS.txt` | 4/4 OK |

> Automated posting by agentic team with human oversight.
