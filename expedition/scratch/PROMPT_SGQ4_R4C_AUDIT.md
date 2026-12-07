# Blinded Read-Only Pre-Spend Re-Audit (R4C): `EXP-SGQ4-V1` Warm-Cache Stage-0 H200 Retry (`<= $1.50` Cap)

You are performing a strictly **READ-ONLY** blinded pre-spend re-audit on an isolated read-only snapshot of `studies/siligoedel-qwen4/` (DO NOT write, edit, create files, run Modal, or make network calls).

## Live Spend Command Under Review
Single-container warm-cache H200 retry under `PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json` (`$1.40` single-run cap inside `$1.50` Stage-1->Stage-0 reallocation; `$1.25` conservative GPU worst-case at `900s` + `$0.15` client-wall spinup buffer; `765s` internal eval deadline; `$107.00` global ladder cap strictly conserved):
```bash
modal_sgq4_stage01.py \
  --profile ahraz-arifuddin \
  --stage stage0_baseline \
  --hard-budget-usd 1.40 \
  --timeout-seconds 900 \
  --stage0-retry-reallocation-usd 1.50 \
  --model-id Qwen/Qwen4-35B-A3B \
  --precision bf16_full_h200 \
  --inference-backend vllm \
  --execute-live \
  --h4-clearance-sha <SHA> \
  --h4-receipt <PATH>
```

## Verify Closure of R4B Findings (`HOLD 0|2|2|3`) & Zero Regressions
1. **`R4B P1-A` (Truncated repair/train MUST NOT emit a validated Stage-0 receipt):**
   - Check `execute_stage0_eval_with_checkpoints` (`any_truncated` checks `test_pass8.deadline_truncated`, `train_pass8.deadline_truncated`, `stage_repair.deadline_truncated`, `len(test_pass8["records"]) < len(test_records)`, `len(train_pass8["records"]) < len(train_rollout_records)` -> forces `s0_rcpt = None`, `rcpt_validated = False`, `ERR_STAGE0_DEADLINE_TRUNCATED`), `execute_live_modal_stage` (writes `artifacts/stage0_verified_pass8_rollouts.json` ONLY when `stage0_rollout_receipt_validated is True`), and `R5_30` in `test_sgq4_stage0.py`.
2. **`R4B P1-B` (Timestamped PI Prereg Amendment Cryptographically Bound in Snapshot & Enforced in Code):**
   - Check `PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json` (in `SHA256SUMS` & mounted into Modal image via `.add_local_file`), binding `parent_prereg_sha256 == sha256(prereg_sgq4_v1.json)`, `prior_stage0_receipt_sha256`, `max_reallocation_usd = 1.50`, `total_ladder_hard_cap_usd = 107.0`, and enforced fail-closed inside `enforce_stage_budget_guard` whenever `stage0_retry_reallocation_usd > 0.0`!
   - Confirm frozen `prereg_sgq4_v1.json`, `sgq4_common.py`, `sgq4_dataset.py`, and all `data/*` remain byte-identical!
3. **`R4B P2-A / P2-B` (Single `900s` Container Plan + Measured Provenance + Client-Wall Buffer):**
   - Inspect `artifacts/stage0_warm_path_benchmark.json` (v2): exact Attempt-2 warm-load provenance (`21.83s` disk + `149.22s` engine init = `171.05s` from `SGQ4_STAGE0_LIVE_H200_RECEIPT.md` `61cf9450`), real 2-worker CPU measurements (`264` prefixes in `50.91s`, `2x256` candidate chunks), single-container `900s` (`765s` internal deadline, ONE `171s` load instead of two!), `$1.40` budget cap (`$1.25` GPU + `$0.15` spinup buffer `<= $1.50`), and fail-closed truncation policy (commits `/checkpoints` + `status=PARTIAL_TRUNCATED` + withholds receipt if `765s` ever fires).
4. **`R4B P3-A / P3-B` (Zero Unverified First-Chunk or Non-Prefix Rows on Deadline):**
   - Check `run_pass_at_k_eval_loop` (breaks immediately on first `ERR_BATCH_DEADLINE_EXCEEDED` problem, never appends `solved_count=0` or non-prefix rows) + `R5_30` test (`trunc_p8["evaluated_count"] == 0`).
5. **Integrity & Preserved Invariants:**
   - Verify `sha256sum -c SHA256SUMS` (`19/19 OK`), `artifacts/stage0_test_report.json` (`30/30` R5 controls `all_passed: true`), `0` RCE loopholes, `0` skipped `leanchecker --fresh`, `ahraz-arifuddin` ONLY (`mlabs` RC=2).

## Required Output Format (Concise, Objective, Exact File:Line Citations)
1. Short closure table for `R4B P1-A`, `R4B P1-B`, `R4B P2-A/P2-B`, `R4B P3-A/P3-B`, and preserved invariants.
2. Any remaining `P0`/`P1`/`P2`/`P3` findings.
3. Final verdict line (EXACT format):
   `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
   OR
   `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
