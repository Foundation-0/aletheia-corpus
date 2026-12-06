# W7 Lean Verification Receipt (`MLASpecObstructionCert.lean`)

Lean `4.36.0`, Pure-`Init` (`0` Mathlib, `0` external packages, `0` `sorry`/`admit`/`axiom`/`native_decide`/`Classical.choice`/`partial`/`unsafe`/`elab`/`macro`/`syntax`, Apple ZERO-COPY clean-room).

| Command | Exit | Result |
| --- | ---: | --- |
| `lake build` | 0 | Both modules (`MLASpecObstructionCert`, `VerifyAxioms`) built; 0 warnings |
| `lake env lean VerifyAxioms.lean` | 0 | 190/190 theorems audited; 0 missing, 0 extra, 0 duplicate; 0 warnings |
| `lake env leanchecker --fresh MLASpecObstructionCert` | 0 | Fresh kernel check passed |
| `lake env leanchecker --fresh VerifyAxioms` | 0 | Fresh kernel check passed |

- **Axiom Breakdown (`190` theorems):** `[]`: **175**; `[propext]`: **5**; `[propext, Quot.sound]`: **10**. **Zero** `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.
- **Certified Results:** Exact custom `RatQ` ordered-field kernel (`124` theorems), universal Leviathan/Chen speculative verification unbiasedness (`spec_acceptMass_eq_q_mul_alpha`, `beta_add_resSum`, `resSum_symm`, `beta_bounds`, `spec_unbiased_reject`, `beta_eq_one_imp_eq`, `spec_unbiased`), exact clamped `tok-0` inverse-CDF (`cdf_last_eq_one`, `cdf_mono`, `invCDFClamped_bracket`, `invCDFClamped_no_spurious_tok0`, `invCDFClamped_tok0_iff`) + unclamped spurious-`tok-0` counterexample (`unclamped_cdf_spurious_tok0_witness`), universal EOS trim validity & no-post-EOS invariance (`eos_trim_preserves_valid`, `eos_trim_no_post_eos_tokens`) + naive length-mismatch counterexample (`naive_eos_length_mismatch_witness`), MLA compressed-latent `O(r)` prefix slice rollback, zero prefix recomputation, readout transport, & split-attention merge (`mla_prefix_rollback_exact`, `mla_zero_recompute_prefix_latents`, `mla_rollback_attention_readout_exact`, `split_attention_lse_merge_exact`, `mla_kv_compression_ratio`), structural-equality zero-cache recurrent rollback impossibility (`ssm_rollback_impossible_of_collision`) witnessed by forget-zero (`ssm_forget_zero_obstruction`), axis GDN (`gdn_axis_key_projection_obstruction`), and tilted unit-key `k=(3/5,4/5)` GDN (`gdn_tilted_key_projection_obstruction`), plus `gamma`-step ring-buffer recovery (`ssm_ring_buffer_exact_rollback`) and hybrid `EKA-1` layer-invariant conjunction (`hybrid_eka1_layer_stack_exact`).
- **Independent Read-Only Anti-Vacuity Check (`swe-2-flash-medium`):** **PASS** (`45.1s`, `0` vacuous hypotheses, `0` forbidden tokens).
