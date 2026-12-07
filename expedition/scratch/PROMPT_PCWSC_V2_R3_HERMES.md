# Read-Only Pre-Spend R3 Diff Sanity Audit (`EXP-PC-WSC-V2.1-CLOUD`)

You are performing a fast, strictly **READ-ONLY** pre-spend R3 verification audit on the isolated snapshot in your current working directory (`pcwsc/compiler.py`, `modal_pcwsc_v2_cloud.py`, `test_pcwsc_v2_cloud.py`, `prereg_pcwsc_v2_1_cloud.json`, `STAGE1_VERDICT.json`).

## Strict Constraints
- **READ-ONLY:** Do NOT modify, create, or delete any files.
- **ZERO SPEND:** Do NOT run `modal` or any network/cloud/GPU commands.
- Keep your inspection fast, focused, and exact (use file reads / grep on the changed functions below).

## Scope: Verify R2 Blockers (`P0-1`, `P1-1..3`) Are Cleanly Closed With Zero Regressions

1. **`P0-1` (Runtime Feasibility, Vectorized ActGram-EF, `comp_b`/`comp_s` Budget, CPU RAM Streaming & Modal Container Memory):**
   - Inspect `prepare_actgram_ef_factor_torch` and `quantize_matrix_actgram_ef_torch` in `pcwsc/compiler.py` (around lines 449-612).
   - Verify:
     - All `scale_mults` are batched into a single `(S * m, k)` tensor (no outer `for mult in scale_mults` loop and no per-column Python loop or inner-loop `.cpu().tolist()` syncs).
     - Two-level block-Schur-complement (`block_size=128`, `sub_block_size=32` / `16` fallback when `k % 32 != 0`) math is sound: `u_diag_inv = solve_triangular(u_blocks, I, upper=True)`, `u_scaled = u_diag_inv @ u_inv`, residual update `work[:, j2:].addmm_(res_blk, u_scaled[j1:j2, j2:], alpha=-1.0)`, exact FP64 reconstruction `(best_codes + 0.5) * best_scales`, zero-row handling, and `apply_block16_right_torch(..., r64.T)`.
   - Inspect `estimate_h200_wall_clock_budget` (`modal_pcwsc_v2_cloud.py`, lines ~350-480), `@app.function` (`lines ~1415-1436`), and `_run_one_model` (`lines ~1856-2630`):
     - Verify `comp_b`/`comp_s` forward tokens and realistic MFU are explicitly budgeted and total estimate `<= 0.5 * timeout` (`<= 900s`, `<= $12`).
     - Verify `cpu=16, memory=131072` is set on `@app.function`.
     - Verify `hoisted_grams` is eliminated, `base_b`/`base_t`/`base_s` use compact BF16, `C2` shares precomputed factors across `bits in {2, 3}`, `C3` streams single-layer GPU buffers (`_capture_single_layer_site`) reusing `base` on layer 0, and `_measure_comp_calibration_stats` streams RMS & 8-dir cone projections with minimal CPU RAM.
     - Verify Modal container image packages & Lean 4.36.0 installation will run `Qwen/Qwen3.5-9B` + `google/gemma-4-E4B-it` + live `leanchecker --fresh` cleanly without obvious crash bugs (e.g., missing imports, wrong variable names, shape/dtype/device mismatches in `_run_one_model`).

2. **`P1-1` (Consistent Post-Layer / Pre-Norm Safety-Cone Representation Space):**
   - Inspect `last_valid_token_indices` & `capture_block_output_masked` (`pcwsc/compiler.py`, lines ~394-447) and their call sites in `modal_pcwsc_v2_cloud.py` (`safe_basis` calibration, `_measure_comp_calibration_stats` -> `cone_bound_scaled`, and `_eval_prefill_and_decode` -> `worst_8dir_cone_drift`, plus `last_pos_t` on `tgt_h`).
   - Verify all three (`safe_basis`, `cone_bound_scaled`, `worst_8dir_cone_drift`) live strictly in the exact same post-layer / pre-final-norm `block_out[last_li]` space, left-padding safe, and tested in `test_18` (`test_pcwsc_v2_cloud.py`).

3. **`P1-2` (Padding-Clean `eval_per_layer_rms`):**
   - Inspect `_eval_prefill_and_decode` (`modal_pcwsc_v2_cloud.py`, lines ~1700-1755).
   - Verify `eval_cur_mask[0] = attn_m.reshape(-1).bool()` masks `_mk_ev_hook` before storing `eval_layer_buf`, `shift_mask = (attn_m[:, :-1].bool() & attn_m[:, 1:].bool()).reshape(-1)` excludes transitions across pad tokens, and `test_18` verifies unpadded parity.

4. **`P1-3` (`KG-CLOUD-4` `C2` Cone Dominance & `KG-CLOUD-5` Secondary NVML Window):**
   - Inspect `evaluate_kg_cloud_4` and `evaluate_kg_cloud_5` (`modal_pcwsc_v2_cloud.py`, lines ~656-920) and `test_15` (`test_pcwsc_v2_cloud.py`).
   - Verify `c3_cd < c2_cd` is enforced in `evaluate_kg_cloud_4`, `dur >= nvml_secondary_min_window_s` (`2.0s`) is enforced on all non-primary arms in `evaluate_kg_cloud_5`, and negative controls exist in `test_15`.

## Output Format (Concise, <= 60 lines)
Provide:
1. Per-item closure table for `P0-1`, `P1-1`, `P1-2`, `P1-3` (`CLOSED` / `OPEN`) with exact `file:line` evidence.
2. Any new `P0`/`P1`/`P2`/`P3` regressions found (with exact `file:line` and concrete failure mechanism). Do NOT invent stylistic/theoretical nits as `P0`/`P1`.
3. Final single verdict line:
   - `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: <n> | P3: <n>)` if and only if all 4 items are cleanly closed with 0 live-spend blockers, OR
   - `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)` if any real P0 or P1 blocker remains.
