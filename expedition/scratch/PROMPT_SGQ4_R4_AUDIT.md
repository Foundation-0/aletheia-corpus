# Blinded Read-Only Pre-Spend Diff Audit: `EXP-SGQ4-V1` R4 Warm-Cache Stage-0 H200 Retry (`<= $1.50` Cap, `<= 900s`)

You are performing a strictly **READ-ONLY** blinded pre-spend audit on an isolated read-only snapshot of `studies/siligoedel-qwen4/` (DO NOT write, edit, run Modal, or make network calls).

## Audit Scope & Live Spend Command Under Review
This is the R4 warm-cache retry of Stage-0 H200 (`Qwen/Qwen4-35B-A3B` BF16 on `vllm/vllm-openai:qwen4`, warm `sgq4-v1-hf-cache`) after R3B (`CLEAR_FOR_LIVE_SPEND 0|0`) hit Modal's `2,400s` timeout inside `ThreadPoolExecutor-8` prior to `/checkpoints` commit.

Live spend command under review:
```bash
modal_sgq4_stage01.py \
  --profile ahraz-arifuddin \
  --stage stage0_baseline \
  --hard-budget-usd 1.50 \
  --timeout-seconds 900 \
  --stage0-retry-reallocation-usd 1.50 \
  --model-id Qwen/Qwen4-35B-A3B \
  --precision bf16_full_h200 \
  --inference-backend vllm \
  --execute-live \
  --h4-clearance-sha <SHA> \
  --h4-receipt <PATH>
```

## What Changed Since R3B (Verify Every Invariant Adversarially!)
Inspect `sgq4_lean_verifier.py`, `modal_sgq4_stage01.py`, `test_sgq4_stage0.py`, `SHA256SUMS`, `artifacts/stage0_test_report.json`, and `artifacts/modal_spend_ledger.json`:
1. **Fix 1 — Read-Only Shared `.olean` Prefix Cache + Batched Collision-Free `leanchecker --fresh` (`sgq4_lean_verifier.py`):**
   - Inspect `_extract_olean_cache_scope`, `SharedOleanPrefixCache`, `_verify_proof_compile_stage`, `verify_proof`, and `verify_proofs_batch`.
   - Adversarially test for ANY RCE loophole (`open System`, `#eval`, `unsafe`, `axiom`, `sorry`, `native_decide`, `private` cross-module leakage), writable `.olean` race/tamper (`0o555`/`0o444`), skipped `leanchecker --fresh`, silent collision/blame in batched umbrella checking, or temp-dir / subprocess leak!
2. **Fix 2 — Per-Chunk `/checkpoints` Commit + Resumability + Non-Destructive NVML Snapshot (`modal_sgq4_stage01.py`):**
   - Inspect `NvmlEnergyMonitor.snapshot` / idempotent `stop_and_summarize`, `compute_stage0_checkpoint_fingerprint`, `save_stage0_progress_checkpoint`, `load_stage0_progress_checkpoint`, `_validate_resumed_passk_rows`, `execute_stage0_eval_with_checkpoints`, and `_remote_sgq4_h200_entrypoint`.
   - Check for crash-recovery corruption, checkpoint tamper handling, NVML teardown ordering before `/checkpoints` commit, and zero lost progress on interrupt!
3. **Fix 3 — Tight Intra-Batch Deadline + Per-Proof Timeout + Hard `$1.50` / `900s` Retry Cap (`modal_sgq4_stage01.py`):**
   - Inspect `STAGE0_LEAN_TIMEOUT_S`, `STAGE0_LEANCHECKER_TIMEOUT_S`, `STAGE0_WARM_RETRY_MAX_USD`, `STAGE0_WARM_RETRY_MAX_TIMEOUT_S`, `STAGE0_REMOTE_VERIFY_WORKERS`, adaptive `deadline_margin_s`, intra-batch `deadline_monotonic` enforcement inside `verify_proofs_batch`, and `enforce_stage_budget_guard` (`stage0_retry_reallocation_usd` + `$107.00` global ladder conservation against Stage-1).
   - Check whether the warm-cache run can realistically complete inside `timeout_seconds=900` (`$1.25` conservative / `~$0.45-$0.65` actual) and whether all prereg / profile (`ahraz-arifuddin` ONLY, `mlabs` forbidden) / `0/0` leak / R3B image fixes remain 100% intact.
4. **Tests & Integrity:**
   - Verify `sha256sum -c SHA256SUMS` (17/17 OK), verify `prereg_sgq4_v1.json` / `sgq4_common.py` / `sgq4_dataset.py` / `data/*` are untouched, and inspect `R5_29` & `R5_30` in `test_sgq4_stage0.py` + `artifacts/stage0_test_report.json` (`30/30` R5 controls).

## Required Output Format (Concise, Objective, Exact File:Line Citations)
1. Short checklist of Fix 1, Fix 2, Fix 3, and preserved R2/R3B security/prereg invariants with exact `file:line` citations.
2. Any findings classified strictly as `P0` (blocker: RCE, fake pass, crash, budget/profile breach, guaranteed timeout), `P1` (high-risk live-spend failure/integrity defect), `P2` (moderate/edge), or `P3` (minor/polish).
3. Final verdict line (EXACT format):
   `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
   OR
   `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
