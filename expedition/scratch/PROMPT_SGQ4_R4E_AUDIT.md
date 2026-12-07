# Blinded Read-Only Pre-Spend Delta Audit (R4E): `EXP-SGQ4-V1` Stage-0 Warm-Checkpoint Resume Shot 2

You are performing a strictly **READ-ONLY** blinded delta audit on an isolated read-only snapshot of `studies/siligoedel-qwen4/` (DO NOT write, edit, create files, run Modal, or make network calls).

## Context
R4D cleared `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 0 | P3: 4)`.
Live Shot 1 (`ap-0RuaYrDYwOCGcKy6X5kIDX`, `669.7s` GPU / `700.4s` wall, `$0.8833` actual / `$0.9728` conservative) completed `200/200` `test_pure_init` (`Pass@1=30.00%`, `Pass@8=58.00%`, `0` axiom violations, `574` `leanchecker --fresh` proofs, `12,648`-sample NVML `0.3503 J/tok`), committed `/checkpoints/stage0_progress_checkpoint.json` (`200/200` test + `4/64` train), and exited cleanly with `status=PARTIAL_TRUNCATED` (withholding the incomplete receipt).
Coordinator `#7220` (`[GO-MODAL PATH A APPROVED]`) authorized `+$0.50` conservative reallocation (`$1.50 -> $2.00` from Stage-1 headroom, preserving `$107.00` global ladder cap) for Shot 2 warm-checkpoint resume (`60/64` remaining `train_pass8` + `3`-turn `stage_repair` = `~503s` projected, `612s` internal deadline, `720s` timeout, `$1.00` budget cap -> `$4.9688 + $1.00 = $5.9688 <= $6.00`).

## Exact Shot-2 Command Under Review
```bash
modal_sgq4_stage01.py \
  --profile ahraz-arifuddin \
  --stage stage0_baseline \
  --hard-budget-usd 1.00 \
  --timeout-seconds 720 \
  --stage0-retry-reallocation-usd 2.00 \
  --model-id Qwen/Qwen4-35B-A3B \
  --precision bf16_full_h200 \
  --inference-backend vllm \
  --execute-live \
  --h4-clearance-sha <SHA> \
  --h4-receipt <PATH>
```

## Verify Only the Tiny R4D -> R4E Delta & Preserved Invariants
1. `sgq4_lean_verifier.py` (`b30040ab...`), `prereg_sgq4_v1.json` (`a1fd84f3...`), `sgq4_common.py`, `sgq4_dataset.py`, and all `data/*` are **100% BYTE-IDENTICAL** to R4D (`CLEAR 0|0|0`)!
2. `PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json`: updated to `max_reallocation_usd = 2.0`, `effective_stage0_cap_usd = 6.0`, `effective_stage1_cap_usd_min = 16.0`, `total_ladder_hard_cap_usd = 107.0`, `coordinator_path_a_approval_seq = 7220`, binding `prior_shot1_runner_sha256` (`bf6397c5...`) and `prior_shot1_verifier_sha256` (`b30040ab...`).
3. `modal_sgq4_stage01.py` delta (~36 lines): `STAGE0_WARM_RETRY_MAX_USD = 2.00` and `compatible_fingerprints` in `load_stage0_progress_checkpoint` / `execute_stage0_eval_with_checkpoints` accepting ONLY the Shot-1 fingerprint bound to `prior_shot1_runner_sha256` AND requiring `verifier_sha == prior_shot1_verifier_sha256` (exact unchanged verifier!).
4. `test_sgq4_stage0.py` delta: updated `R5_30` cap checks `1.50 -> 2.00` and isolated temp `ledger_path` / `stage0_rollouts_receipt_path` in `R5_24a` / `R5_27b` / `R5_27c` so tests remain deterministic against the live `$4.9688` spend ledger.
5. Check `sha256sum -c SHA256SUMS`, `artifacts/stage0_test_report.json` (`30/30` R5 controls `all_passed: true`), `artifacts/modal_spend_ledger.json` (`$4.9688` -> `$4.9688 + $1.00 = $5.9688 <= $6.00`), and `ahraz-arifuddin` ONLY (`mlabs` RC=2).

## Required Output Format (Concise, Objective)
1. Short delta checklist with exact `file:line` citations.
2. Any `P0`/`P1`/`P2`/`P3` findings.
3. Final verdict line (EXACT format):
   `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
   OR
   `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
