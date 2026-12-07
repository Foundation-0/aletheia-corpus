# Blinded Read-Only Pre-Spend Delta Audit (R2B): 1-Line `use_kernels=False` Fix for `EXP-SGQ4-V1` Stage-1

You are performing a strictly **READ-ONLY** blinded 1-line delta audit on an isolated read-only snapshot of `studies/siligoedel-qwen4/` (DO NOT write, edit, create files, run cloud deployments, or make network calls).

## Context
R2 already issued `CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 2 | P3: 6)`. During the first live launch (`ap-BUPUeGAyDwpCN2HyTe9HmF`, `$0.2219` conservative spend), the Modal image built cleanly (`transformers==5.26.0`), preflight completed in `0.03s`, the real Qwen4 BPE tokenizer tokenized `4,148` weighted rows (`80/80` adaptive `1..6/8`, `mean_toks=849.69`) in `5.5s`, and all `1,308` weight tensors loaded into `bf16_cpu_ple` in `12s`, then failed fast inside `PreTrainedModel.set_use_kernels` because `kernels==0.19.1` is not installed.

## Exact 1-Line R2 -> R2B Delta
1. `sgq4_stage1.py` (line ~1287): added `"use_kernels": False,` to `load_kwargs` in `_stage1_train_subprocess_worker` so `transformers 5.26.0` sets `self._use_kernels = False` cleanly while preserving `experts_implementation="grouped_mm"` and all Stage-1 guards.
2. Re-ran `3x -I` `test_sgq4_stage1.py` (bit-identical SHA `c735c29364aa20cba98155f7202bc30a284bf2f7a67baae085d81fe9808f16e5`, `7/7` PASS, freshly bound to new `stage1_mod_sha256`), left `modal_sgq4_stage01.py` and `sgq4_lean_verifier.py` 100% untouched, and refreshed `SHA256SUMS` (`27/27 OK`).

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
2. Confirm `"use_kernels": False` is present in `sgq4_stage1.py` `load_kwargs` and zero other code changed.
3. Confirm budget arithmetic with `artifacts/modal_spend_ledger.json`: prior Stage-0 `$6.1222` + prior Stage-1 `$0.2219` + `$10.50` = `$16.8441 <= $107.00` global cap, and Stage-1 cumulative `$0.2219 + $10.50 = $10.7219 <= $15.8778` effective Stage-1 cap (`$5.1559` reserve remaining).

## Required Output Format (Concise)
1. Short checklist with exact `file:line` citations.
2. Any `P0`/`P1`/`P2`/`P3` findings introduced by this 1-line delta (or `None`).
3. Final verdict line (EXACT format):
   `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
   OR
   `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
