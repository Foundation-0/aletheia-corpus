# Read-Only Pre-Spend R3 Diff Sanity Audit (`EXP-SGQ4-V1`)

You are performing a fast, strictly **READ-ONLY** pre-spend R3 verification audit on the isolated snapshot of `studies/siligoedel-qwen4/` in your current working directory (`modal_sgq4_stage01.py`, `sgq4_dataset.py`, `test_sgq4_stage0.py`, `sgq4_lean_verifier.py`, `sgq4_common.py`, `prereg_sgq4_v1.json`, `data/source_lock.json`, `data/dataset_summary.json`, `SHA256SUMS`).

## Strict Constraints
- **READ-ONLY:** Do NOT modify, create, or delete any files.
- **ZERO SPEND:** Do NOT run `modal`, network, cloud, or GPU commands.
- Keep your inspection fast, focused, and exact (use file reads / grep on the changed functions and live Stage-0 execution path below).

## Scope: Verify R2 Blockers (`P0-1/2`, `P1-1..5`) Are Cleanly Closed AND Check Live Stage-0 H200 Execution Readiness

1. **`P0-1` (BF16-safe Streaming PLE Freeze & Zero 38 GiB RAM Copy):**
   - Inspect `_stream_tensor_to_sha256` and `freeze_ple_parameters` (`modal_sgq4_stage01.py:1957-2020`) and `R5_23` (`test_sgq4_stage0.py:836-879`).
   - Verify: real `torch.bfloat16` tensors are reinterpreted cleanly via `view(torch.uint16).view(torch.uint8)` + `memoryview(raw_u8.numpy())` in bounded chunks (`8 MiB`), zero `.tobytes()` full copy, handles contiguous, non-contiguous, CUDA, scalar, empty tensors, and `R5_23` / `--cpu-selftest` exercise real `torch.bfloat16`.

2. **`P0-2` (Eliminate Fabricated `solved_count=3` Stage-1 Rollouts; Real Stage-0 Pass@8 Receipt):**
   - Inspect `run_pass_at_k_eval_loop`, `build_stage0_rollout_receipt`, `validate_stage0_rollout_receipt_doc`, `load_and_validate_stage0_rollout_receipt` (`modal_sgq4_stage01.py:1331-1620`), `_remote_sgq4_h200_entrypoint` (`L2289-2699`), `execute_live_modal_stage` (`L2762-2869`), and `R5_24` (`test_sgq4_stage0.py:880-983`).
   - Verify: Stage-0 runs real `k=8` Pass@8 + `verify_proof(use_leanchecker_fresh=True)` and persists verified rollouts (`sgq4_stage0_rollout_receipt.v1`); Stage-1 fails closed if missing, tampered, unverified, `attempts != 8`, count-mismatched, or outside `train.jsonl`.

3. **`P1-1` (Hermetic Pinned Dataset Snapshot & `source_lock.json`):**
   - Inspect `build_source_lock_doc`, `verify_source_lock_and_modules`, `build_dataset_from_locked_snapshot` (`sgq4_dataset.py:1191-1535`), `data/source_lock.json`, and `R5_27` (`test_sgq4_stage0.py:1074-1180`).
   - Verify: default locked mode hermetically verifies all 44 files + 4 pinned upstream repo commits & LICENSE SHA-256s against `module_sources.json`, re-runs quarantine/Pure-Init/dedup/split verification, and fails closed on tampering.

4. **`P1-2` (Full `layers.1`/`rotary_emb`/`mtp` Device Map & Vision/CPU LoRA Exclusion):**
   - Inspect `_is_cpu_offload_module_name`, `verify_device_map_coverage`, `build_qwen4_cpu_ple_device_map` (`modal_sgq4_stage01.py:1815-1955`), `_is_excluded_from_lora`, `run_stage1_rejection_sft_torch` (`L2023-2144`), `_remote_sgq4_h200_entrypoint` (`L2466-2483`), and `R5_25` (`test_sgq4_stage0.py:984-1039`).
   - Verify: both static and dynamic meta-model device map cover `layers.1` norms/`rotary_emb`/`mtp` with `model.visual` & `ple_embedding` pinned on `"cpu"`, and Stage-1 CUDA LoRA excludes `.ple.`, `model.visual`, `mtp`, and any off-device linear layers.

5. **`P1-3` (Fail-Closed `vLLM` + `bf16_cpu_ple` & Precision/Model Pair Guards):**
   - Inspect `build_qwen4_h200_config` (`modal_sgq4_stage01.py:680-745`), `_remote_sgq4_h200_entrypoint` (`L2370-2386`), and `R5_26` (`test_sgq4_stage0.py:1040-1073`).
   - Verify: `(vllm, bf16_cpu_ple)`, precision/model_id mismatches, and vLLM on training stages fail closed; valid `(vllm, fp8_native, Qwen/Qwen4-35B-A3B-FP8)` and `(transformers, bf16_cpu_ple, Qwen/Qwen4-35B-A3B)` are accepted.

6. **`P1-4` (Real Forward-Activation Empirical `G_dual` & Paired `n>=200` `KG-SGQ4-3` Lift Evaluation):**
   - Inspect `run_stage1_rejection_sft_torch` (`modal_sgq4_stage01.py:2145-2250`), `evaluate_kg_sgq4_3_lift` (`L1622-1743`), `_remote_sgq4_h200_entrypoint` (`L2609-2676`), and `R5_24`/`R5_25`.
   - Verify: 0 `torch.randn` calls, real forward pre-hooks with `try/finally` cleanup over `val.jsonl` benign & kept target trajectories, and paired `n>=200` Stage-1 lift receipt generation.

7. **`P1-5` (Stage-2/3 Verified Stage-1 Lift Receipt Gate & Pre-Modal Fail-Closed Unimplemented Reject):**
   - Inspect `IMPLEMENTED_LIVE_STAGES`, `verify_stage1_lift_receipt` (`L1744-1814`), `execute_live_modal_stage` (`L2762-2800`), `run_dry_run_plan` (`L2877-2950`), and `R5_27`.
   - Verify: bare `--stage1-kill-gate-passed`/`--stage3-parent-verified` fail closed without verified lift receipt, and unimplemented `stage2_grpo`/`stage3_quant_eval` fail closed BEFORE any Modal App/H200 boot.

8. **Live Stage-0 H200 Execution Feasibility Check (`stage0_baseline`, `$4.00` cap, `timeout_seconds=2700`):**
   - Inspect `build_modal_h200_app_spec` (`L2702-2759`), `_remote_sgq4_h200_entrypoint` (`L2289-2555`), `run_stage0_baseline_eval_loop` (`L1255-1329`), `run_pass_at_k_eval_loop` (`L1331-1430`), and `sgq4_lean_verifier.py` binary resolution.
   - Check specifically whether the live Modal H200 `stage0_baseline` execution path (`--stage stage0_baseline --hard-budget-usd 4.0 --timeout-seconds 2700`) has any remaining live-spend `P0`/`P1` crash, runtime/timeout blowout, image/dependency failure, or billing/profile bug.

## Output Format (Concise, <= 65 lines)
Provide:
1. Per-item closure table for `P0-1`, `P0-2`, `P1-1`, `P1-2`, `P1-3`, `P1-4`, `P1-5` (`CLOSED` / `OPEN`) with exact `file:line` evidence.
2. Any new or remaining `P0`/`P1`/`P2`/`P3` defects affecting live Stage-0 H200 spend (with exact `file:line` and concrete failure mechanism). Do NOT invent stylistic nits as `P0`/`P1`.
3. Final single verdict line:
   - `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: <n> | P3: <n>)` if and only if all 7 items are cleanly closed with 0 live-spend blockers, OR
   - `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)` if any real P0 or P1 blocker remains.
