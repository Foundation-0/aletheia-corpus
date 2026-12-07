# Blinded Read-Only Pre-Spend Delta Audit (R4H): `EXP-SGQ4-V1` Stage-0 Warm-Checkpoint Resume Shot-2B

You are performing a strictly **READ-ONLY** blinded delta audit on an isolated read-only snapshot of `studies/siligoedel-qwen4/` (DO NOT write, edit, create files, run Modal, or make network calls).

## Context
R4G (`hermes_sgq4_r4g.log`) verified ALL Stage-0 Shot-2B gates (budget, profile, H4, preflight, deadline, report provenance) and held ONLY on a single 1-line finding (`P1-1`: `modal_sgq4_stage01.py:4000` still called `_rbytes(lift_path)` on `/checkpoints/stage1_lift_receipt.json`).

## Exact 2-Line R4G -> R4H Delta
1. `modal_sgq4_stage01.py`: replaced `_rbytes(lift_path, allow_private_0600=True)` with `_read_ckpt_bytes(lift_path)` and removed the unused `_rbytes` import from `_remote_sgq4_h200_entrypoint` (now literally ZERO `_rbytes` occurrences anywhere in `modal_sgq4_stage01.py`).
2. Re-emitted `artifacts/stage0_test_report.json` (`30/30` R5 controls `all_passed: true`, freshly bound to the new `runner_sha256` and unchanged `verifier_sha256`) and refreshed `SHA256SUMS` (`20/20 OK`).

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

## Fast Verification Checklist
1. Confirm ZERO occurrences of `_rbytes` in `modal_sgq4_stage01.py` and `lift_path` uses `_read_ckpt_bytes(lift_path)`.
2. Confirm `artifacts/stage0_test_report.json` `runner_sha256 == sha256(modal_sgq4_stage01.py)`, `verifier_sha256 == sha256(sgq4_lean_verifier.py)` (`b30040ab...`), `all_passed: true`, `r5_controls_passed_count: 30`.
3. Confirm `sha256sum -c SHA256SUMS` (`20/20 OK`), `modal_spend_ledger.json` (`$5.3397 + $1.00 = $6.3397 <= $6.35`), and `ahraz-arifuddin` ONLY (`mlabs` RC=2).

## Required Output Format (Concise)
1. Short checklist with exact `file:line` citations.
2. Any remaining `P0`/`P1`/`P2`/`P3` findings.
3. Final verdict line (EXACT format):
   `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
   OR
   `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
