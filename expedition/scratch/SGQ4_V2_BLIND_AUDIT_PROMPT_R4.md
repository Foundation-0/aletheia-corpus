# Blinded Pre-Spend Hotfix Audit Request — Round 4 Clearance (`EXP-SGQ4-V2`)

You are performing a focused, read-only Round-4 hotfix clearance audit on the updated 25-file self-contained snapshot (which previously cleared R3 with 0 P0 / 0 P1).
Do NOT modify any files. Verify ONLY the exact 5 hotfix items below after Run #1 (`$1.923` settled fail-fast on CUDA allocator fragmentation during `micro_batch_size=4/2`):

1. **OOM / Allocator Fragmentation Fix (`sgq4_v2_base_rlvr.py`, `modal_sgq4_v2_base_rlvr.py`, `PREREG_SGQ4_V2_BASE_RLVR.json`):**
   - Confirm `micro_batch_size=1` for BOTH `_compute_sequence_token_logps_nograd` (`nograd_mb = max(1, int(micro_batch_size))`) and training loop, eliminating GEMM/padding shape mismatch and fragmentation; confirm `torch.cuda.empty_cache()` after `ref_logps` and `old_logps`, `PYTORCH_CUDA_ALLOC_CONF="expandable_segments:True"` before `import torch` in `_v2_grpo_train_subprocess_worker`, and `"cublas_status_alloc_failed"` caught alongside `"out of memory"`.
2. **MoE Boundary-Token `k3` Spike Fix (`sgq4_v2_base_rlvr.py`, `PREREG_SGQ4_V2_BASE_RLVR.json`):**
   - Confirm `log_ratio_clamp=5.0` passed to `compute_chunked_dr_grpo_loss`, `lr_max=1.5e-5 -> lr_min=5e-6`, `kl_stop_threshold=0.50`, `kl_base_stop_threshold=1.50` — preventing single-token MoE router-flip `exp(10)=22,026` spikes while keeping PPO-clip (`eps=0.2`), `Dr. GRPO` `1/sqrt(c)` AST-dedup, and `beta=0.02` $k_3$ KL anchor intact.
3. **Cumulative Budget Cap & Timeout Safety (`modal_sgq4_v2_base_rlvr.py`, `PREREG_SGQ4_V2_BASE_RLVR.json`, `artifacts/modal_spend_ledger.json`, `artifacts/v2_dry_run_plan.json`):**
   - Confirm `V2_DEFAULT_TIMEOUT_SECONDS = 6600` (`$12.65` worst-case all-in bound) + prior `$1.9816` in `artifacts/modal_spend_ledger.json` = **`$14.6316 <= $15.00`** V2 cap (and `$28.453 <= $107.00` global ladder cap), verified fail-closed by `enforce_v2_cumulative_spend_guard` and recorded in `artifacts/v2_dry_run_plan.json`.
   - Confirm `1800 <= 6600 <= 7800` and `train_loop_deadline = t0 + 5340 < eval_deadline = t0 + 6420` (preserving `1,260s` eval reserve).
4. **Teardown & Remote Error Serialization Fixes (`modal_sgq4_v2_base_rlvr.py`):**
   - Confirm `int(q["active_apps"])` fixes the post-teardown key lookup (previously `active_apps_count`) and `_remote_sgq4_v2_h200_entrypoint` converts `SGQ4Error` to `RuntimeError(str(exc))` for clean remote error unpickling.
5. **Fresh `SHA256SUMS` & `v2_test_report.json` Consistency:**
   - Confirm `test_sgq4_v2_base_rlvr.py` covers the `1800` lower bound (`1700` rejected) and `12.65` default cap, and `SHA256SUMS` covers all 25 snapshot files cleanly.

## Required Output Format
Provide:
- Concise findings list (`P0`, `P1`, `P2`, `P3`) with `file:line` citations.
- Exact summary counts line: `P0: <n> | P1: <n> | P2: <n> | P3: <n>`.
- Final explicit verdict line: EITHER `VERDICT: CLEAR_FOR_LIVE_SPEND` (ONLY if `P0 == 0` AND `P1 == 0`) OR `VERDICT: HOLD`.
