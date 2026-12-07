# Blinded Read-Only Pre-Spend Audit: `EXP-SGQ4-V1` Stage-1 LoRA Rejection-SFT & Held-Out Pure-`Init` Evaluation

You are performing a strictly **READ-ONLY** blinded pre-spend systems and scientific audit on an isolated read-only snapshot of `studies/siligoedel-qwen4/` (DO NOT write, edit, create files, execute cloud deployments, or make network calls).

## Live Execution Command Under Review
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

## Architecture & Scope Under Audit
1. **Preregistration & Budget (`PREREG_AMENDMENT_002_STAGE1.json`, `prereg_sgq4_v1.json`, `artifacts/modal_spend_ledger.json`, `artifacts/stage1_dry_run_plan.json`):**
   - Stage-0 cumulative conservative spend is `$6.1222`; effective Stage-1 cap is `$15.8778` (conserving `$107.00` total ladder cap).
   - Planned single-run hard cap is `$10.00` conservative (`timeout_seconds=7200`, leaving `$5.8778` reserve), strictly pinned to `--profile ahraz-arifuddin` (fail-closed `RC=2` on any other profile).
2. **Stage-1 Clean-Room Corpus Builder (`sgq4_stage1.py:build_stage1_sft_corpus`):**
   - Exclusively permissive `Apache-2.0` / `MIT` Pure-`Init` Lean `4.36.0` proofs (`data/train.jsonl` + verified `artifacts/stage0_verified_pass8_rollouts.json`).
   - Strictly `0/0` cross-split overlap with `data/test_pure_init.jsonl` and `data/val.jsonl`, strictly excludes `7..8/8` trivial Stage-0 theorems (`9` theorems), upweights adaptive `1..6/8` on-policy proofs (`80` unique x `3x`) and hard `0/8` ground-truth proofs (`2x`), skips truncated completions (`> 640` tokens), and applies completion-only loss masking (`labels = -100` on prompt/pad tokens).
3. **Phase A Training (`modal_sgq4_stage01.py:run_stage1_rejection_sft_torch`, `sgq4_stage1.py:_stage1_train_subprocess_worker`):**
   - Runs in a `multiprocessing.get_context("spawn")` subprocess so 100% of CPU-PLE RAM (`38.15 GiB`) and GPU CUDA context are reclaimed by the OS before vLLM starts.
   - BF16 base with CPU-offloaded frozen PLE (`ple_bit_exact_unchanged` SHA-256 verified pre/post), FP32 master LoRA adapters (`rank=16`, `alpha=32`, `0.5x` router gate damping supporting `Qwen4MoeTextTopKRouter` + `nn.Linear`, excluding `.ple.`, `.visual.`, `.mtp.`, `.indexer.`), empirical real-activation Ledoit-Wolf Dual-Gram `G_dual` using the exact low-rank trace identity (zero synthetic random noise), per-micro-batch gradient accumulation with OOM fallback, cosine warmup LR schedule, periodic `val.jsonl` eval with best-val checkpoint selection, `max_train_wall_s=3600`, separated `nvml_train` telemetry, and safetensors-only adapter persistence (zero pickle `torch.save`).
4. **Phase B 8-Shard Delta-Merge & Phase C Held-Out Eval (`sgq4_stage1.py:merge_lora_adapter_into_safetensors_dir`, `execute_stage1_eval_with_checkpoints`, `execute_stage1_remote_h200`):**
   - Resolves cached HF snapshot relative blob symlinks via `.resolve()`, symlinks all untouched shards (including all PLE shards), delta-merges only LoRA-touched shards in FP32 to ephemeral `/tmp`, verifies 100% LoRA coverage & finiteness.
   - Launches vLLM (`KernelConfig(enable_flashinfer_autotune=False)`, `EngramConfig(cpu_offload=True)`) on `/tmp/sgq4_stage1_merged`, runs paired `n=200/200` `test_pure_init` `Pass@8` (`Pass@1` + `Pass@8`) and `A3_repair3` (`Zero-Shot` + 3-turn repair) with RO `.olean` prefix cache + isolated-ns single-umbrella `leanchecker --fresh` + per-chunk mount-safe `/checkpoints` commit/resume + separated `nvml_eval` telemetry (tracking incremental vs cumulative eval tokens) + exact binomial McNemar + paired bootstrap CI + `KG-SGQ4-3` lift receipt.

## Audit Checklist (Be Adversarial & Concrete)
Inspect `sgq4_stage1.py`, `modal_sgq4_stage01.py` (especially `run_stage1_rejection_sft_torch`, `_remote_sgq4_h200_entrypoint`, `build_modal_h200_app_spec`, `execute_live_modal_stage`, `run_dry_run_plan`), `PREREG_AMENDMENT_002_STAGE1.json`, `test_sgq4_stage1.py`, `artifacts/stage1_test_report.json`, `artifacts/stage0_test_report.json`, `artifacts/stage1_dry_run_plan.json`, and `SHA256SUMS`.
Check specifically for:
1. Any live runtime crash bug on H200 (container image deps, `transformers` Qwen4 loading/device_map/PLE hooks, `spawn` subprocess IPC/volume commit, safetensors shard merge, vLLM launch, `/checkpoints` FUSE mount-safe leaf reads, OOM, or `finally:` teardown).
2. Any data leakage (`test_pure_init` or `val` into train), license/ToS taint, or `<=6/8` adaptive filter flaw.
3. Any mathematical error in completion-only loss masking, `Qwen4MoeTextTopKRouter` LoRA forward/merge, low-rank Dual-Gram `G_dual` trace, exact McNemar test, or `KG-SGQ4-3` lift receipt.
4. Any budget/profile/timeout bypass, NVML token accounting bug, or silent truncation producing a false passing lift receipt.
5. Verify `artifacts/stage0_test_report.json` (`30/30` R5, `runner_sha256` matching `modal_sgq4_stage01.py`), `artifacts/stage1_test_report.json` (`6/6`, `3x -I` bit-exact), and `sha256sum -c SHA256SUMS`.

## Required Output Format (Concise)
1. Short verification summary with exact `file:line` citations.
2. Exact findings grouped by severity (`P0` blocker / `P1` high / `P2` medium / `P3` minor), or explicit `None` if 0.
3. Final verdict line (EXACT format):
   `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
   OR
   `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
