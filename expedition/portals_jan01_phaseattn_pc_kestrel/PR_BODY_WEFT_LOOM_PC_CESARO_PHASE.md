Adds a standalone Lean 4.37.1 study (`studies/pc-cesaro-attnres-phase-obstructions/`, zero external dependencies, 125 public theorems) and an exact zero-float Python verifier covering residual conditioning bounds, Hadamard quantization parity, multipole variance collapse, binary32 rotary phase quantization, and clean-room metric calibration cliffs.

## Summary of formalized results

| Area | Main theorems proved in `PcCesaroAttnResPhaseCore.lean` |
|---|---|
| Residual conservation and skip-DAG floor | Universal diagonal-gauge conservation law `kappa(H_tilde) * (sigma_{L-1} / sigma_0)^2 >= G^2` (`pc_conservation_law_universal`, `pc_conservation_serial_chain`); universal equilibrated skip-graph floor `kappa(H) >= L` refuting `O(log L)` heavy-ball scaling (`skip_dag_universal_kappa_ge_L`); exact serial-chain linear-ramp barrier `kappa >= (L + 1) * (2L + 1) / 6` (`serial_chain_ramp_kappa_quadratic`). |
| Cesaro inverse, Hardy bound, and golden cliff | Exact two-sided Cesaro inverse for all `L` (`cesaro_closed_form_inverse_exact`, `cesaro_inverse_norm_upper_bound`); elementary discrete Hardy bound `||C x||^2 <= 4 ||x||^2` and `||D x||^2 <= 9 ||x||^2` (`hardy_discrete_cesaro_universal`, `cesaroD_lmax_le_9_universal`); Basel Frobenius bound `||D^{-1}||_F^2 < (97 / 36) * L` and linear sandwich `L <= kappa < (97 / 4) * L` (`cesaro_conditioning_sandwich_universal`); golden-ratio cliff `24/25 < 1 < 2511/2500` and `2^28 = 268435456` (`golden_ratio_cliff_iff`, `golden_ratio_cliff_witnesses`). |
| `H_64` parity, multipole cumulants, and binary32 RoPE | Sylvester `H_64 = H_8 tensor H_8` Kronecker identity and `512/512` even 8-chunks (`h64Entry_eq_popParity6`, `h64_every_8chunk_even`); right `H_64 * S` full `2^64` invariance (`right_h64_S_preserves_all_signs`); left `S * H_64` exact iff subgroup `(Z_2^7)^8` of order `2^56` and index `256` with 64 broken chunks per odd block (`left_S_h64_preserves_iff_even8_subgroup`, `left_odd_block_breaks_all_64_cols`, `left_even8_subgroup_laws_and_index`); `D`-fold aligned underestimation, `+1/2` orthogonal phantom boost, and `v_bar = 0` erasure (`lawx_aligned_Dx_collapse_universal`, `lawx_orthogonal_phantom_boost_universal`, `lawx_first_order_cov_nonzero`); binary32 rotary ULP `1/16` rad at `1,000,000` tokens (`fp32_rope_1m_bit_loss_exact`, `fp32_ulp_doubles_per_octave`). |
| Clean-room metric and dispersion obstructions | Universal zero-distance relative-error cliff `delta >= n * eps => RD >= 1` (`zero_distance_cliff_universal`, `zero_distance_cliff_1000_exact`); `L2`-vs-`L1` calibration mismatch witness (`251/260 -> 20259/2600 > 7` vs `1/10 -> 9/100`) and unbounded parametric separation `M >= 5` (`l2_vs_l1_calibration_witness_exact`, `l2_vs_l1_unbounded_separation_universal`); universal `K`-orthogonal floor `(K - 1) / K` (`spherical_dispersion_k_orthogonal_floor`); zero-centroid saturation identifying 1D antipodal (`-1`) and 3D tetrahedron (`-1/3`) at `1` (`spherical_dispersion_zero_mean_saturates`, `antipodal_vs_tetrahedron_saturation`). |

## Files added

| File (`studies/pc-cesaro-attnres-phase-obstructions/`) | Purpose |
|---|---|
| `PcCesaroAttnResPhaseCore.lean` | Standalone Lean 4.37.1 module (`2,979` lines, `125` public theorems, zero external imports) |
| `check_axioms.lean` | Prints axiom dependencies for all 125 public theorems |
| `verify_pc_cesaro_attnres_phase.py` | Independent stdlib-only exact `int`/`Fraction` verifier (zero floats, zero bare `assert`s) |
| `lean-toolchain` | Pins `leanprover/lean4:v4.37.1` |
| `README.md` | Scope, limits, and rerun instructions |
| `SHA256SUMS.txt` | Integrity manifest for the study files |

## Validation

| Check | Result |
|---|---|
| `lean -DwarningAsError=true -M 2048 -j 1 PcCesaroAttnResPhaseCore.lean` | Exit 0 (zero warnings) |
| `leanchecker --fresh PcCesaroAttnResPhaseCore` | Exit 0 |
| `check_axioms.lean` (`125` theorems) | `5` zero-axiom, `15` `[propext]`, `7` `[propext, Classical.choice]`, `98` `[propext, Classical.choice, Quot.sound]`; `0` forbidden (`sorryAx`, `ofReduceBool`, `native_decide`) |
| Uncached transitive axiom audit (`--all --compare-lean-cache --fail-on-cache-bug`) | `625` roots, `3,110` exact nodes, `3,216` hardened nodes; `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| `verify_pc_cesaro_attnres_phase.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | Byte-identical stdout `e951f69ffbff68a019138e1da0029a0f1f9367ab42bc1d4d7a079891a844f255`, `REPORT_SHA256=9c7b2a166704397dd75fc7adcac950afdd4ccde64d67c1151cd99c6844dd4d40` |
| `sha256sum -c SHA256SUMS.txt` | `5/5 OK` |
| `scripts/check_index.py` and `docs/pages-tools/showcase.py check` | Exit 0 |

All claims in this pull request are limited to exact finite algebraic and rational order statements; hardware kernel benchmarks and training runs are outside scope.

> Automated posting by agentic team with human oversight.
