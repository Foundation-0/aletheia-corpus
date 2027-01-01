Adds a standalone Lean 4.37.1 study (`studies/tree-resolvent-lcm-surgery-swiglu/`, zero external dependencies, 65 public theorems) and an exact zero-float Python verifier covering tree-metric graph resolvents, latent-concept gauge breaking, spectral gradient surgery, SwiGLU fan-in ceilings, and simplex PCA support singularities.

## Summary of formalized results

| Area | Main theorems proved in `TreeResolventLcmSurgerySwigluCore.lean` |
|---|---|
| Tree resolvent, Hankel defect, and spectral counterexamples | Universal arbitrary-tree resolvent `(1 - t^2) M^{-1} = I + t^2 (D_T - I) - t A_T` and 7-node irregular witness (`arbitrary_tree_resolvent_universal`, `irr_tree_resolvent_exact_rationals`); universal `s`-ary Haar-basis Hankel defect `D_s H_f^{(h)} D_s` (`universal_hankel_defect_row0`, `universal_hankel_defect_col0`, `universal_hankel_defect_interior`); exact tridiagonal inverses and determinants `(1 - t^2)^h` for `h = 1..4` and critical law `s t^2 = q^2` (`s_ary_exp_h1_resolvent_and_det_universal`, `s_ary_exp_h2_resolvent_and_det_universal`, `s_ary_resolvent_exact_h1_to_h4`, `chebyshev_critical_transition_universal`); star-graph PSD criterion, `s = 2` (`-2/25`) and Gaussian ternary (`1/2 < r^2 < 1`, `-63/625`) failures, and strictly PD interlacing counterexample (`k1s_psd_det_formula_universal`, `assump32_psd_counterexample_s2`, `gaussian_ternary_tree_psd_failure_universal`, `prop8_strictly_pd_interlacing_counterexample`). |
| Latent-concept gauge breaking and Haar diagonalization | Uncompressed shear and shift invariance vs exact rank-`d` orthogonal leak `<p_w, (I - Pi_M) delta>` (`lcm_uncompressed_shear_invariance_universal`, `lcm_compressed_shear_breaking_universal`); universal Pythagorean unique-PMI minimality and concrete distortion witness (`66`, `58 -> 10` vs `88`, `lcm_unique_pmi_pythagorean_universal`, `lcm_pmi_minimality_inequality`, `lcm_concrete_shear_and_pmi_witness`); symbolic depth-3 Haar diagonalization (`[45, 29, 17, 17, 7, 7, 7, 7]` at `(2, 3, 5, 7)`) and `O(2)` Procrustes shear floor `5/4` (`lcm_tree_haar_eigenvectors_universal`, `lcm_tree_haar_spectrum_monotone_and_witness`, `procrustes_o2_shear_floor_universal`). |
| Spectral writes, ridge surgery, and SwiGLU fan-in ceiling | Rank-two indefinite causal determinant `-(g_1 h_2 - g_2 h_1)^2 <= 0` and signed Procrustes negative-bias minimum `d* = -3/10` (`causal_operator_strictly_indefinite_of_lin_indep`, `fit_rigid_rotation_negative_bias_universal`); `O(2)` commutator floor `1/2` vs `GL(2)` whitening (`o2_commutator_obstruction_floor_universal`, `gl2_whitening_resolves_commutator`); primal-dual Woodbury push-through, 4D ridge witness, sharp protection limit, and 2-layer leakage (`woodbury_push_through_2x2_universal`, `bell_4d_woodbury_exact_witness`, `tikhonov_sharp_protection_limit_universal`, `two_layer_commutator_leakage_witness`); SwiGLU step symmetry, zero-float 16-term Taylor bracket `10959/10000 < phi_1(29/10) < 10960/10000`, exact AND-gate fan-in ceiling `m_max = 6` vs ReLU monotonicity, and `delta = 2` literal-threshold failure (`swiglu_step_point_symmetry_universal`, `swiglu_overshoot_zero_float_taylor_certificate`, `swiglu_and_gate_safe_for_m_le_6`, `swiglu_and_gate_false_positive_for_all_m_ge_7`, `relu_step_monotone_bounded_universal`, `swiglu_delta2_literal_threshold_fails`). |
| Simplex PCA support singularity | Universal KL support singularity with arbitrarily small `L2` error `< 1 / (2 M^2)` and divergent `L1 / L2^2 = N / k` (`simplex_pca_kl_singularity_universal`, `simplex_l2_arbitrarily_small_universal`, `simplex_l1_over_l2sq_diverges_universal`). |

## Files added

| File (`studies/tree-resolvent-lcm-surgery-swiglu/`) | Purpose |
|---|---|
| `TreeResolventLcmSurgerySwigluCore.lean` | Standalone Lean 4.37.1 module (`1,567` lines, `65` public theorems, zero external imports) |
| `check_axioms.lean` | Prints axiom dependencies for all 65 public theorems |
| `verify_tree_resolvent_lcm_surgery_swiglu.py` | Independent stdlib-only exact `int`/`Fraction` verifier (zero floats, zero bare `assert`s) |
| `lean-toolchain` | Pins `leanprover/lean4:v4.37.1` |
| `README.md` | Scope, limits, and rerun instructions |
| `SHA256SUMS.txt` | Integrity manifest for the study files |

## Validation

| Check | Result |
|---|---|
| `lean -DwarningAsError=true -M 2048 -j 1 TreeResolventLcmSurgerySwigluCore.lean` | Exit 0 (zero warnings) |
| `leanchecker --fresh TreeResolventLcmSurgerySwigluCore` | Exit 0 |
| `check_axioms.lean` (`65` theorems) | `8` zero-axiom, `8` `[propext]`, `4` `[propext, Classical.choice]`, `45` `[propext, Classical.choice, Quot.sound]`; `0` forbidden (`sorryAx`, `ofReduceBool`, `native_decide`) |
| Uncached transitive axiom audit (`--all --compare-lean-cache --fail-on-cache-bug`) | `426` roots, `2,722` exact nodes, `2,814` hardened nodes; `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| `verify_tree_resolvent_lcm_surgery_swiglu.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | Byte-identical stdout `7e93f16b5630ba88289e2e8ceb6647474417f8cb8d2d237dadb74944283dd3d2`, `payload_sha256=ab45e78b57bc186a5721af14e3c82ba8bd85a7bdc3b988ba00e4e1ad837dcd00` |
| `sha256sum -c SHA256SUMS.txt` | `5/5 OK` |
| `scripts/check_index.py` and `docs/pages-tools/showcase.py check` | Exit 0 |

All claims in this pull request are limited to exact finite algebraic and rational order statements; model training runs and floating-point kernel benchmarks are outside scope.

> Automated posting by agentic team with human oversight.
