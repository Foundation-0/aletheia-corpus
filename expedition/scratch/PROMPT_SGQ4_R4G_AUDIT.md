# Blinded Read-Only Pre-Spend Delta Audit (R4G): `EXP-SGQ4-V1` Stage-0 Warm-Checkpoint Resume Shot-2B

You are performing a strictly **READ-ONLY** blinded delta audit on an isolated read-only snapshot of `studies/siligoedel-qwen4/` (DO NOT write, edit, create files, run Modal, or make network calls).

## Context
R4F returned `HOLD (P0: 1 | P1: 1 | P2: 3 | P3: 5)` catching two genuine blockers that have now been closed cleanly:
1. **R4F `P0-1` + `P3-1` CLOSED:** ALL four `/checkpoints/...` reads inside `_remote_sgq4_h200_entrypoint` (vLLM Stage-0 rollout receipt SHA, transformers Stage-0 rollout receipt SHA, Stage-1 volume rollout receipt read, Stage-1 adapter SHA) now use `_read_checkpoint_bytes_mount_safe` (strict leaf `lstat` `S_ISREG`, `O_NOFOLLOW | O_NONBLOCK`, pre/post `fstat(S_ISREG)`).
2. **R4F `P1-1` CLOSED:** `test_sgq4_stage0.py` now writes `--write-report` directly AND self-binds `runner_sha256` and `verifier_sha256` into `artifacts/stage0_test_report.json`, freshly regenerated for R4G (`warm_retry_max_usd: 2.35`, `shot2b_guard_ok: true`, `symlink_mount_checkpoint_and_receipt_read_ok: true`, `symlink_leaf_rejected: true`, `30/30` R5 controls `all_passed: true`).
3. **R4F `P2-1`, `P3-3`, `P3-4`, `P3-5` CLOSED:**
   - Pre-vLLM checkpoint preflight now fails fast (`ERR_CHECKPOINT_FINGERPRINT_MISMATCH`, `<1s`) if an existing `/checkpoints/stage0_progress_checkpoint.json` does not match expected or Shot-1 compatible fingerprint.
   - `enforce_stage_budget_guard` now cross-checks `effective_stage0_cap_usd`, `effective_stage1_cap_usd_min`, and `total_ladder_hard_cap_usd` in `PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json`.
   - `LLM(**llm_kwargs)` `TypeError` fallback narrowed strictly to `"kernel_config" in str(_llm_te)`.
4. **Empirical Shot-2B Timing Note (re R4F `P2-2`):** Shot-1 evaluated `2,048+` candidates (`200*8` test + `4*8` train in `379s` = `~95s` per 512 cands) AFTER `215s` vLLM init (with 56s autotune ON) and `23s` `.olean` cache. Shot-2B skips all `200/200` `test_pass8` via checkpoint and has ONLY `~940` remaining candidates (`60*8=480` train + `200+~140+~120=460` across 3-turn `stage_repair`, since `base_turns_per_problem=3 -> max_alloc=3` at `modal:1756`). Projected GPU work = `153–209s` vLLM + `23s` `.olean` + `~213s` eval = **`389–445s`** vs `612s` internal deadline (`+167s` to `+223s` margin!).

## Exact Shot-2B Command Under Review
```bash
modal_sgq4_stage01.py \
  --profile ahraz-arifuddin \
  --stage stage0_baseline \
  --hard-budget-usd 1.00 \
  --timeout-seconds 720 \
  --stage0-retry-reallocation-usd 2.35 \
  --model-id Qwen/Qwen4-35B-A3B \
  --precision bf16_full_h200 \
  --inference-backend vllm \
  --execute-live \
  --h4-clearance-sha <SHA> \
  --h4-receipt <PATH>
```

## Verify Every R4F Closure & Preserved Invariant
1. **Unchanged Core Files:** `sgq4_lean_verifier.py` (`b30040ab...`), `sgq4_common.py` (`d07677b5...`), `sgq4_dataset.py` (`024733ec...`), `prereg_sgq4_v1.json` (`a1fd84f3...`), and all `data/*` remain byte-identical.
2. **ZERO `_rbytes` on `/checkpoints`:** Confirm ZERO remaining `read_regular_bytes` / `_rbytes` calls anywhere on `/checkpoints/...` inside `modal_sgq4_stage01.py`; all 4 volume reads use `_read_checkpoint_bytes_mount_safe`.
3. **Fresh Provenance-Bound Test Report:** Confirm `artifacts/stage0_test_report.json` has `all_passed: true`, `r5_controls_passed_count: 30`, `runner_sha256 == sha256(modal_sgq4_stage01.py)`, `verifier_sha256 == sha256(sgq4_lean_verifier.py)`, `warm_retry_max_usd: 2.35`, `shot2b_guard_ok: true`, `symlink_mount_checkpoint_and_receipt_read_ok: true`, `symlink_leaf_rejected: true`.
4. **Preflight Fail-Fast & Amendment Cross-Check:** Confirm `ERR_CHECKPOINT_FINGERPRINT_MISMATCH` pre-vLLM abort, full amendment field cross-check, narrowed `kernel_config` `TypeError` fallback, `sha256sum -c SHA256SUMS`, `modal_spend_ledger.json` (`$5.3397 + $1.00 = $6.3397 <= $6.35`), and `ahraz-arifuddin` ONLY (`mlabs` RC=2).

## Required Output Format (Concise, Objective)
1. Short R4F closure checklist with exact `file:line` citations.
2. Any remaining `P0`/`P1`/`P2`/`P3` findings.
3. Final verdict line (EXACT format):
   `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
   OR
   `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
