# Blinded Read-Only Pre-Spend Delta Audit (R4F): `EXP-SGQ4-V1` Stage-0 Warm-Checkpoint Resume Shot-2B

You are performing a strictly **READ-ONLY** blinded delta audit on an isolated read-only snapshot of `studies/siligoedel-qwen4/` (DO NOT write, edit, create files, run Modal, or make network calls).

## Context
R4E cleared `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 2 | P3: 3)`.
Live Shot-2 (`ap-ETrs4PycljBPo8sLOanMC8`, `267.072s` wall, `$0.3368` actual / `$0.3709` conservative) failed cleanly (`active_apps=0`, `containers=[]`) when `load_stage0_progress_checkpoint` called `read_regular_bytes(Path("/checkpoints/stage0_progress_checkpoint.json"))` because Modal mounts `/checkpoints` as a FUSE/symlink, causing `os.open('checkpoints', O_DIRECTORY | O_NOFOLLOW)` to throw `ENOTDIR` AFTER `235s` vLLM init. Shot-1's `552.6 KiB` checkpoint (`200/200` `test_pass8`, `4/64` `train_pass8`) remains 100% intact on `sgq4-v1-checkpoints`.
Coordinator `#7223` (`[GO-MODAL OPTION A APPROVED]`) authorized `+$0.35` conservative timeout headroom reallocation (`$2.00 -> $2.35` from Stage-1 headroom, `$107.00` global ladder cap intact; effective Stage-0 cap `$6.35`, Stage-1 `<= $15.65`) for Shot-2B (`--hard-budget-usd 1.00 --timeout-seconds 720 --stage0-retry-reallocation-usd 2.35`; `$5.3397 + $1.00 = $6.3397 <= $6.35`).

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

## Verify Only the Tiny R4E -> R4F Delta & Preserved Invariants
1. **Unchanged Core Files:** `sgq4_lean_verifier.py` (`b30040ab...`), `sgq4_common.py` (`d07677b5...`), `sgq4_dataset.py` (`024733ec...`), `prereg_sgq4_v1.json` (`a1fd84f3...`), and all `data/*` are **100% BYTE-IDENTICAL** to R4D/R4E!
2. **`PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json`:** Updated to `max_reallocation_usd = 2.35`, `effective_stage0_cap_usd = 6.35`, `effective_stage1_cap_usd_min = 15.65`, `total_ladder_hard_cap_usd = 107.0`, `coordinator_option_a_shot2b_approval_seq = 7223`, preserving `prior_shot1_runner_sha256` (`bf6397c5...`) and `prior_shot1_verifier_sha256` (`b30040ab...`).
3. **`modal_sgq4_stage01.py` R4E -> R4F delta:**
   - `STAGE0_WARM_RETRY_MAX_USD = 2.35` + updated CLI help string (`<= $2.35`).
   - `_read_checkpoint_bytes_mount_safe`: strictly checks `os.lstat` `S_ISREG` on leaf file FIRST, tries `read_regular_bytes` first, and ONLY if parent mount fails `O_DIRECTORY|O_NOFOLLOW` resolves the parent mount dir while STILL strictly enforcing `O_NOFOLLOW | O_NONBLOCK` + pre/post `fstat(S_ISREG)` on the leaf file AND cryptographic `payload_sha256` + fingerprint validation. Verify symlinked leaf files STILL fail closed (`ERR_SYMLINK_OR_OPEN`).
   - Shared `resolve_stage0_checkpoint_fingerprints` + fail-fast pre-vLLM checkpoint load & `_validate_resumed_passk_rows` check BEFORE `LLM(...)` init (`~1s` fail-fast vs `235s`).
   - Optional `KernelConfig(enable_flashinfer_autotune=False)` guarded by `EngineArgs` introspection + `TypeError` fallback to drop `kernel_config` safely.
4. **`test_sgq4_stage0.py` R4E -> R4F delta:** `R5_30` asserts `2.35` cap + positive Shot-2B guard (`5.3397 + 1.00 = 6.3397 <= 6.35`) + symlinked volume mount resume PASS + symlinked leaf file STILL fails closed (`ERR_SYMLINK_OR_OPEN`).
5. Verify `sha256sum -c SHA256SUMS`, `artifacts/stage0_test_report.json` (`30/30` R5 controls `all_passed: true`), `artifacts/modal_spend_ledger.json` (`$5.3397 + $1.00 = $6.3397 <= $6.35`), and `ahraz-arifuddin` ONLY (`mlabs` RC=2).

## Required Output Format (Concise, Objective)
1. Short delta checklist with exact `file:line` citations.
2. Any `P0`/`P1`/`P2`/`P3` findings.
3. Final verdict line (EXACT format):
   `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
   OR
   `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)`
