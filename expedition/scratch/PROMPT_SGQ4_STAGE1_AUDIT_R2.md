# Blinded Read-Only Pre-Spend Delta Audit (R2): `EXP-SGQ4-V1` Stage-1 LoRA Rejection-SFT & Held-Out Pure-`Init` Evaluation

You are performing a strictly **READ-ONLY** blinded pre-spend delta audit on an isolated read-only snapshot of `studies/siligoedel-qwen4/` (DO NOT write, edit, create files, run cloud deployments, or make network calls).

## Exact R1 -> R2 Fixes Implemented (Closing All R1 P0/P1 & Key P2 Findings)
1. **Explicit `EngramConfig(cpu_offload=True)` in Phase C vLLM (`sgq4_stage1.py`):** Explicitly inspects `EngineArgs` and wires `engram_config=EngramConfig(cpu_offload=True)` (with `TypeError` fallback) alongside `KernelConfig(enable_flashinfer_autotune=False)` so Phase C reproduces Stage-0's 65.45 GiB weight / ~52 GiB KV profile rather than relying on implicit defaults.
2. **Fail-Closed Exact LoRA Module Count Enforcement (`modal_sgq4_stage01.py`, `sgq4_stage1.py`, `PREREG_AMENDMENT_002_STAGE1.json`):** `run_stage1_rejection_sft_torch` now enforces `expected_lora_modules=290` (`ERR_LORA_COUNT_MISMATCH`) and `expected_router_gate_modules=40` (`ERR_LORA_ROUTER_COUNT_MISMATCH`) matching `PREREG_AMENDMENT_002_STAGE1.json` before spending a single training step (tested fail-closed in `S1_03`).
3. **Streamed CPU `G_dual` Calibration + Graceful OOM Exit (`modal_sgq4_stage01.py`):** `_collect_empirical_input_grams` moves each finished Gram matrix to CPU between passes and frees GPU cache, cutting transient calibration GPU peak from ~17.5 GiB to ~5.9 GiB (at most 1 pass resident on GPU). Added graceful `stopped_on_oom` exit preserving trained adapters if OOM occurs at `micro_batch=1` after `>=10` steps.
4. **Zero Parent CUDA Context Pre-Spawn + Removed Redundant Child `Volume.commit()` + Real `spawn` Test (`modal_sgq4_stage01.py`, `sgq4_stage1.py`, `test_sgq4_stage1.py`):**
   - `_remote_sgq4_h200_entrypoint` queries GPU hardware via `pynvml` for `stage1_sft` before `spawn`, so parent initializes ZERO CUDA context prior to Phase A.
   - Removed the risky redundant `modal.Volume.commit()` inside the `spawn` child process; parent commits unconditionally after `proc.join()` and in `finally:`.
   - Added real `S1_07_SPAWN_SUBPROCESS_ISOLATION` executing `multiprocessing.get_context("spawn")`.
5. **Separated `val_loss_step0` vs `best_trained_val_step` Restoration (`modal_sgq4_stage01.py`):** Baseline `step=0` val loss is recorded separately (`val_loss_step0`), while `best_val_step` tracks strictly trained checkpoints (`step >= 1`) and restores cleanly whenever `best_val_step != steps_completed`.
6. **Resumed Axiom Accounting + Real 3-Shot Truncate/Resume/Idempotent-Resume Eval Test (`modal_sgq4_stage01.py`, `test_sgq4_stage1.py`):**
   - `attempt_verdicts` now records `lean_compile_ok`, and `_validate_resumed_passk_rows` counts axiom violations identically to the live path.
   - `S1_05` now executes a real 3-shot truncate -> resume (`resumed_from_checkpoint=True`) -> idempotent-resume (`0` new calls) test against live Lean `4.36.0` + `leanchecker --fresh`.
7. **Stronger On-Policy Adaptive Upweighting, Strict Cross-Split Hashes, Header-Preserving Truncation, Paired `Pass@1` McNemar, Separated NVML Units, & Full Report Provenance:**
   - `PREREG_AMENDMENT_002_STAGE1.json` sets `adaptive_1_to_6_of_8_on_policy_weight=10` (`800` weighted rows = ~`19%`), `hard_0_of_8_ground_truth_weight=4` (`104` weighted rows), `max_prompt_tokens=2048`.
   - `build_stage1_sft_corpus` requires non-empty `normalized_statement_sha256` & `alpha_canonical_statement_sha256` on every record and checks all pairs (`train↔test`, `val↔test`, `train↔val`).
   - `_format_qwen4_chat_prompt_ids` preserves the first 64 header/BOS tokens when truncating.
   - `execute_live_modal_stage` attaches aligned `stage0_a0_pass1_solved` for live `mcnemar_a3_pass1_vs_a0_pass1`; `nvml_separated` includes explicit `token_metric_unit` discriminators (`processed_train_tokens_incl_load_and_gdual` vs `generated_eval_tokens_incremental`).
   - `artifacts/stage1_test_report.json` (`7/7` checks, `3x -I` bit-identical SHA `4b8b7af2...`) now carries `runner_sha256`, `stage1_mod_sha256`, `amendment_002_sha256`, and `payload_sha256`; `artifacts/stage0_test_report.json` (`30/30` R5) is freshly bound to the exact same `runner_sha256`.

## Exact Command Under Review
```bash
modal_sgq4_stage01.py \
  --profile ahraz-arifuddin \
  --stage stage1_sft \
  --hard-budget-usd 10.0 \
  --timeout-seconds 7200 \
  --model-id Qwen/Qwen4-35B-A3B \
  --precision bf16_cpu_ple \
  --inference-backend transformers \
  --stage0-rollouts-receipt artifacts/stage0_verified_pass8_rollouts.json \
  --stage0-rollouts-sha 9e6cb0a7ede8e372a38b93a37e9eedd4d0652a93a70647a3a3a6735283e74e3e \
  --execute-live \
  --h4-clearance-sha <SHA> \
  --h4-receipt <PATH>
```

## Fast Verification Checklist
1. Verify `sha256sum -c SHA256SUMS` (`27/27 OK`) and confirm `artifacts/stage0_test_report.json` + `artifacts/stage1_test_report.json` provenance hashes match `modal_sgq4_stage01.py`, `sgq4_stage1.py`, `sgq4_lean_verifier.py`, and `PREREG_AMENDMENT_002_STAGE1.json`.
2. Confirm all 7 R1->R2 fixes above in `sgq4_stage1.py`, `modal_sgq4_stage01.py`, `PREREG_AMENDMENT_002_STAGE1.json`, and `test_sgq4_stage1.py`.
3. Confirm budget (`$6.1222 + $10.00 <= $22.00` eff / `$15.8778` Stage-1 cap / `$107.00` ladder), profile pinning (`ahraz-arifuddin` ONLY, RC=2 on other), zero leak, and zero new `P0`/`P1` regressions.

## Required Output Format (Concise)
1. Short checklist with exact `file:line` citations.
2. Any remaining `P0`/`P1`/`P2`/`P3` findings (or `None`).
3. Final verdict line (EXACT format):
   `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
   OR
   `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
