# Blinded Read-Only Pre-Spend Re-Audit (R4B): `EXP-SGQ4-V1` Warm-Cache Stage-0 H200 Retry (`<= $1.50` Cap)

You are performing a strictly **READ-ONLY** blinded pre-spend re-audit on an isolated read-only snapshot of `studies/siligoedel-qwen4/` (DO NOT write, edit, create files, run Modal, or make network calls).

## Live Spend Command Under Review (Funded 2-Shot Retry + Resume Architecture)
- **Shot 1 (Primary Warm-Cache Run — `$1.00` conservative worst-case, `720s` wall cap, reserves `$0.504` / `360s` inside the `$1.50` retry cap for funded checkpoint resume!):**
```bash
modal_sgq4_stage01.py \
  --profile ahraz-arifuddin \
  --stage stage0_baseline \
  --hard-budget-usd 1.00 \
  --timeout-seconds 720 \
  --stage0-retry-reallocation-usd 1.50 \
  --model-id Qwen/Qwen4-35B-A3B \
  --precision bf16_full_h200 \
  --inference-backend vllm \
  --execute-live \
  --h4-clearance-sha <SHA> \
  --h4-receipt <PATH>
```
- **Shot 2 (ONLY if Shot 1 hits `612s` internal deadline & commits partial chunks to `/checkpoints/stage0_progress_checkpoint.json`):**
```bash
modal_sgq4_stage01.py \
  --profile ahraz-arifuddin \
  --stage stage0_baseline \
  --hard-budget-usd 0.50 \
  --timeout-seconds 360 \
  --stage0-retry-reallocation-usd 1.50 \
  --model-id Qwen/Qwen4-35B-A3B \
  --precision bf16_full_h200 \
  --inference-backend vllm \
  --execute-live \
  --h4-clearance-sha <SHA> \
  --h4-receipt <PATH>
```

## Verify Closure of Prior R4 Findings (`HOLD 0|2|4|3`) & Check for Any Regressions
1. **`R4 P1-1` (Funded Resume Path inside `$1.50` Cap):**
   - Check `enforce_stage_budget_guard` (`modal_sgq4_stage01.py`), `artifacts/modal_spend_ledger.json` (`$3.996`), and `R5_30` in `test_sgq4_stage0.py`:
     - Shot 1 (`$1.00`, `720s`, realloc `$1.50`) leaves `remaining_stage_cap_after_run_usd = $0.504` (`360s`) funded inside `$5.50` effective Stage-0 cap (`$107.00` global cap conserved via Stage-1 deduction).
     - Shot 2 (`$0.50`, `360s`, realloc `$1.50`, `prior=$4.996`) passes (`$5.496 <= $5.50`), while a 3rd overshoot (`$0.05`) fails closed (`ERR_STAGE_CUMULATIVE_CAP_EXCEEDED`).
2. **`R4 P1-2` (Empirical Measured Warm-Path Benchmark):**
   - Inspect `artifacts/stage0_warm_path_benchmark.json` (real local 2-worker CPU measurements on all `264` stratified `test200 + train64` prefixes + `2 x 256 = 512` real candidate proofs with live `lean` + batched `leanchecker --fresh`) and `STAGE0_REMOTE_VERIFY_WORKERS = 14` (`sgq4_lean_verifier.py` worker cap `16`, matching `16` H200 vCPUs).
   - Assess whether Shot-1 (`720s` / `612s` deadline) + funded Shot-2 resume hedge (`360s` / `$0.50`) makes the `<= $1.50` warm-cache retry empirically sound and well-hedged.
3. **`R4 P2-2` (Verifier/Runner SHA Binding), `R4 P2-3` (Resume Skips Completed Prefixes), `R4 P3-3` (`PARTIAL_TRUNCATED` Spend Receipt Status):**
   - Check `compute_stage0_checkpoint_fingerprint` (`verifier_sha256` + `runner_sha256`), `execute_stage0_eval_with_checkpoints` (`rem_test_recs + rem_train_recs + rem_repair_recs`), and `execute_live_modal_stage` (`status="PARTIAL_TRUNCATED"`).
4. **Integrity & Zero Regression on R2/R3B/R4 Security Invariants:**
   - Verify `sha256sum -c SHA256SUMS` (`18/18 OK`), frozen `prereg_sgq4_v1.json`/`sgq4_common.py`/`sgq4_dataset.py`/`data/*` unchanged, `artifacts/stage0_test_report.json` (`30/30` R5 controls `all_passed: true`), `0` RCE loopholes, `0` skipped `leanchecker --fresh`, `ahraz-arifuddin` ONLY (`mlabs` RC=2).

## Required Output Format (Concise, Objective, Exact File:Line Citations)
1. Short closure table for `R4 P1-1`, `R4 P1-2`, `R4 P2-2`, `R4 P2-3`, `R4 P3-3`, and preserved invariants.
2. Any remaining `P0`/`P1`/`P2`/`P3` findings.
3. Final verdict line (EXACT format):
   `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
   OR
   `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
