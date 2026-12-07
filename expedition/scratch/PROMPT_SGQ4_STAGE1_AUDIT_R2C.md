# Blinded Read-Only Pre-Spend Delta Audit (R2C): 12-Line Accelerate CPU-PLE Detach Fix for `EXP-SGQ4-V1` Stage-1

You are performing a strictly **READ-ONLY** blinded delta audit on an isolated read-only snapshot of `studies/siligoedel-qwen4/` (DO NOT write, edit, create files, run cloud deployments, or make network calls).

## Context
R2 and R2B both issued `CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0)`. On R2B (`ap-XbWyqup9k77gkpogTJYQkM`, `73.1s`, `$0.1015` conservative spend), the cached Modal image started cleanly, `use_kernels=False` + `experts_implementation="grouped_mm"` loaded all `1,308` weight tensors of `Qwen/Qwen4-35B-A3B` in `33s`, and our own `ERR_STAGE1_PLE_NOT_CPU` guard caught Accelerate's meta-offload hook (`Some parameters are on the meta device because they were offloaded to the cpu`, leaving `ple_embedding` on `meta` instead of real `cpu`).

## Exact R2B -> R2C Delta
1. `sgq4_stage1.py` (lines ~1314-1327): calls `accelerate.hooks.remove_hook_from_module(mod, recurse=True)` on `ple_embedding` (restoring the real `38.15 GiB` BF16 `ngram_embedding.weight` directly onto `device("cpu")` with zero GPU copy, letting `Qwen4MoeTextNGramEmbedding.forward`'s native `.to(execution_device).to(ngram_ids.device)` execute directly in host RAM and letting `freeze_ple_parameters` SHA-256 hash real CPU BF16 weights) and moves `ple_embedding`'s 3 tiny 1 KB hashing buffers (`_buffers`) to `cuda:0`, plus detaches `model.visual` onto CPU.
2. `test_sgq4_stage1.py`: added real Accelerate `AlignDevicesHook(offload=True)` -> `meta` -> `remove_hook_from_module` -> exact CPU BF16 weight restoration test in `S1_03`, re-ran `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, bit-identical `artifacts/stage1_test_report.json` `7/7 PASS`), and refreshed `SHA256SUMS` (`27/27 OK`). `modal_sgq4_stage01.py`, `sgq4_lean_verifier.py`, `prereg_sgq4_v1.json`, and `PREREG_AMENDMENT_002_STAGE1.json` remain 100% untouched.

## Exact Relaunch Command Under Review
```bash
modal_sgq4_stage01.py \
  --profile ahraz-arifuddin \
  --stage stage1_sft \
  --hard-budget-usd 10.50 \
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
1. Verify `sha256sum -c SHA256SUMS` (`27/27 OK`) and confirm `artifacts/stage1_test_report.json` `stage1_mod_sha256 == sha256(sgq4_stage1.py)`, `runner_sha256 == sha256(modal_sgq4_stage01.py)`, `all_passed: true`.
2. Inspect `sgq4_stage1.py` lines 1310-1340 (`remove_hook_from_module` + buffer placement + `ERR_STAGE1_PLE_NOT_CPU` guard) and `test_sgq4_stage1.py` `S1_03` hook detach test.
3. Confirm budget arithmetic with `artifacts/modal_spend_ledger.json`: Stage-0 `$6.1222` + prior Stage-1 `$0.3234` + `$10.50` = `$16.9456 <= $107.00` global cap; Stage-1 cumulative `$0.3234 + $10.50 = $10.8234 <= $15.8778` effective cap (`$5.0544` reserve remaining).

## Required Output Format (Concise)
1. Short checklist with exact `file:line` citations.
2. Any `P0`/`P1`/`P2`/`P3` findings introduced by this delta (or `None`).
3. Final verdict line (EXACT format):
   `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
   OR
   `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
