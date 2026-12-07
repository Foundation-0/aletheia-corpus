# Blinded Read-Only Pre-Spend Re-Audit (R4D): `EXP-SGQ4-V1` Warm-Cache Stage-0 H200 Retry (`<= $1.50` Cap)

You are performing a strictly **READ-ONLY** blinded pre-spend re-audit on an isolated read-only snapshot of `studies/siligoedel-qwen4/` (DO NOT write, edit, create files, run Modal, or make network calls).

## Live Spend Command Under Review
Single-container warm-cache H200 retry under `PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json`:
```bash
modal_sgq4_stage01.py \
  --profile ahraz-arifuddin \
  --stage stage0_baseline \
  --hard-budget-usd 1.45 \
  --timeout-seconds 780 \
  --stage0-retry-reallocation-usd 1.50 \
  --model-id Qwen/Qwen4-35B-A3B \
  --precision bf16_full_h200 \
  --inference-backend vllm \
  --execute-live \
  --h4-clearance-sha <SHA> \
  --h4-receipt <PATH>
```

## Verify Closure of R4C Findings (`HOLD 0|1|1|3`) & Security of New Isolated-Namespace Single-Umbrella Packing
1. **`R4C P1` (Core-Second & Wall-Clock Feasibility Inside `663s` Internal Deadline / `780s` Timeout):**
   - Inspect the diamond-safe isolated-namespace single-umbrella optimization in `sgq4_lean_verifier.py` (`_scope_footer_to_opens`, `chain_root` tracking in `SharedOleanPrefixCache`, `isolate_namespace=f"_SGQ4Fresh_{uid}"` in `_verify_proof_compile_stage` + lossless fallback for `protected` symbols + diamond-safe Phase-2 layer packing in `verify_proofs_batch`) and `STAGE0_CHECKPOINT_CHUNK_PROBLEMS = 64` in `modal_sgq4_stage01.py`.
   - Adversarially audit the isolated-namespace wrapper for ANY soundness/RCE/escape loophole:
     - Can `proof_body` close `namespace _SGQ4Fresh_<uid>` (`end` / `namespace` / `axiom` / `#eval` are unanchored-banned in `_PROOF_ONLY_BANS` across 4 variants)?
     - Does `open <ns>` expose ONLY a strict subset of `namespace <ns>` (never extra symbols or axioms)?
     - Does `#print axioms _SGQ4Fresh_<uid>.<theorem_name>` verify the exact single-match theorem & Pure-Init axiom allowlist?
     - Does `leanchecker --fresh SGQ4Umb_<L>` verify every accepted `.olean` (with fail-closed individual isolation fallback on any failure)?
     - Check `R5_29` in `test_sgq4_stage0.py` (tests same-theorem isolated-namespace single-umbrella pass + `end _SGQ4Fresh_0; axiom cheat : False` escape rejection + RCE/sorry/tamper).
   - Inspect `artifacts/stage0_warm_path_benchmark.json` (v3) — ALL 3 Stage-0 phases are now empirically measured on 2 local CPU workers:
     - `264` prefixes: `33.692s` (`67.4` core-s)
     - `TEST_CHUNK32` (`256` cands, `33` verified, `batched_lc=33/33`): **`67.45s`** (`134.9` core-s — **`7.03x` faster** than R4C's `474.13s`!)
     - `TRAIN_CHUNK32` (`256` cands, `29` verified, `batched_lc=29/29`): **`77.68s`** (`155.4` core-s — **`2.41x` faster**!)
     - `REPAIR_TURN200` (`200` cands, `63` verified, `batched_lc=63/63`): **`61.16s`** (`122.3` core-s — all `63` proofs in ONE `leanchecker --fresh` pass!)
     - Verify whether `~1,365` total verification core-seconds + `8` single-umbrella `leanchecker --fresh` waves + `171.05s` warm vLLM load fits cleanly inside `663s` internal deadline (`780s` container timeout).
2. **`R4C P2` (Client-Wall Spinup Overhead Buffer):**
   - Check `$1.45` cap at `timeout_seconds=780` (`$1.0833` GPU conservative worst-case + `$0.3667` = **`264.0s`** client-wall spinup buffer `> 235.55s` observed Attempt-2 overhead; `780 + 235.55 = 1015.55s = $1.4105 <= $1.45 <= $1.50`; cumulative `$3.996 + $1.4105 = $5.4065 <= $5.50`).
3. **`R4C P3` Status Polish & Preserved Invariants:**
   - Check `VALIDATION_FAILED` status in `execute_live_modal_stage` (`modal_sgq4_stage01.py`), `sha256sum -c SHA256SUMS` (`19/19 OK`), frozen `prereg_sgq4_v1.json`/`sgq4_common.py`/`sgq4_dataset.py`/`data/*` unchanged, `PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json` bound, `30/30` R5 controls `all_passed: true`, `ahraz-arifuddin` ONLY (`mlabs` RC=2).

## Required Output Format (Concise, Objective, Exact File:Line Citations)
1. Short closure table for `R4C P1` (soundness + measured feasibility), `R4C P2` (spinup buffer), and preserved invariants.
2. Any remaining `P0`/`P1`/`P2`/`P3` findings.
3. Final verdict line (EXACT format):
   `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
   OR
   `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
