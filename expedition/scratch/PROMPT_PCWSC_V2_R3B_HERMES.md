# Read-Only Pre-Spend R3b Delta Verification Audit (`EXP-PC-WSC-V2.1-CLOUD`)

You are performing a fast, strictly **READ-ONLY** pre-spend R3b delta verification on the isolated snapshot in your current working directory (`pcwsc/compiler.py`, `modal_pcwsc_v2_cloud.py`, `test_pcwsc_v2_cloud.py`, `prereg_pcwsc_v2_1_cloud.json`, `STAGE1_VERDICT.json`).

## Strict Constraints
- **READ-ONLY:** Do NOT modify, create, or delete any files.
- **ZERO SPEND:** Do NOT run `modal` or any network/cloud/GPU commands.
- Keep inspection focused and concise (check exact line citations).

## Scope: Verify R3 Delta Fix Closed Previous P1 (+ P2/P3-3) With Zero Regressions

Previously, all R2 items (`P1-1` cone space unification, `P1-2` pad-masked eval RMS, `P1-3` KG-4 C2 cone dominance & KG-5 `>=2.0s` secondary NVML window, plus Modal `cpu=16, memory=131072` & BF16 CPU RAM streaming) were verified CLOSED, with **one remaining P1**:
- **Prior P1:** `prepare_actgram_ef_factor_torch` / `quantize_matrix_actgram_ef_torch` used `sub_block_size=32` with `u_scaled = inv(U_bb) @ U_b`, eliminating intra-32-column error feedback (~2.2x higher MSE vs exact column-by-column ActGram-EF `_quantize_matrix_actgram_ef`).
- **Prior P2:** `estimate_h200_wall_clock_budget` omitted per-cell local-error GEMMs (`modal:2401-2420`) and per-eval prefill/target/safety forwards.
- **Prior P3-3:** `modal.Image` `pip_install` lacked version pins on `torch` and `transformers`.

Verify the delta fixes in this snapshot:
1. **Exact Column-by-Column ActGram-EF (`pcwsc/compiler.py`, lines ~449-715):**
   - Inspect `_get_ef_block_triton_kernel`, `prepare_actgram_ef_factor_torch`, and `quantize_matrix_actgram_ef_torch`.
   - Verify `u_norm = u_inv / diag(u_inv)` preserves exact column-by-column (`sub_bs=1`) GPTQ error feedback with zero intra-block approximation, matching `_quantize_matrix_actgram_ef`.
   - Verify the fused 128-col Triton SRAM kernel (`_ef_block_triton_kernel`, used on CUDA / `use_triton=True`) has sound pointer indexing, masking (`rm < M_tot`, `rk < B`, `rk > off`), exact row-wise update `w_tile = w_tile - r_col[:, None] * u_row[None, :]`, coalesced `ct/qt/rt` writes, and exact `work[:, j2:].addmm_(rt_buf[:b_len].T, u_norm[j1:j2, j2:], alpha=-1.0)` cross-block update — and that the CPU fallback runs the identical exact `u_norm` column loop.
   - Verify zero `.cpu().tolist()` syncs, zero `for mult in scale_mults` outer Python loops, exact FP64 `(best_codes + 0.5) * best_scales` reconstruction, and zero-row invariance.
2. **Honest Wall Budget & Image Pins (`modal_pcwsc_v2_cloud.py`):**
   - Inspect `estimate_h200_wall_clock_budget` (lines ~350-500), `modal.Image` `pip_install` (line ~1430), and FP32 Tensor-Core local-error GEMMs (lines ~2400-2455).
   - Verify `local_err_s` and `eval_prefill_s` are explicitly budgeted, total wall estimate `<= 720s` (prereg cap) and `<= 900s` (`0.5 * timeout`), peak CPU RAM `< 24 GiB`, and `torch==2.15.0` / `transformers>=5.24.0,<6.0.0` are pinned.
3. **Tests (`test_pcwsc_v2_cloud.py`, `test_18`):**
   - Verify `test_18` explicitly tests exact NumPy GPTQ parity (`loss_ef <= loss_np * 1.001`, `code_match >= 0.999`) AND `TRITON_INTERPRET=1` bit-exact kernel parity (`diff == 0.0`) against the PyTorch CPU `u_norm` path and NumPy reference.
4. **Regressions Check:**
   - Check if any new `P0` or `P1` bug (syntax, wrong arg order, shape/stride/dtype mismatch, CUDA crash bug in Triton kernel or `modal_pcwsc_v2_cloud.py`) was introduced by the delta.

## Output Format (Concise, <= 45 lines)
1. Short closure table for `R3-P1 (Exact ActGram-EF + Triton)`, `R3-P2 (Wall Budget)`, `R3-P3 (Image Pins)`, and `R2 P1-1..3 Intact`.
2. Any new `P0`/`P1`/`P2`/`P3` issues with exact `file:line`.
3. Final single verdict line:
   - `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: <n> | P3: <n>)` OR
   - `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
