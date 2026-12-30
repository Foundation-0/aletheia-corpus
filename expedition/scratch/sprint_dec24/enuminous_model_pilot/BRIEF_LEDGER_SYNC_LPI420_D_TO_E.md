# SOP-7 Disk-Backed Ledger Sync: LPI-420 Blueprint D v1.0 Closure + Why-Peel + Chat Coherence Curve -> Blueprint E Pivot

Update our disk-backed ledgers cleanly (CPU-only, zero GPU, zero edits to any blueprint artifacts):

## Source Receipts to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/ASTRA_LPI420_STAGE1_D_REPORT.md` (top 40 lines + key tables)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/SOP27_WHY_PEEL_LPI420_D_V1_0.md` (top 40 lines + Section 6)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/why_peel_d_v1_0/CHAT_COHERENCE_DIAG.md` (full 50 lines)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/LEDGER_SYNC_LPI420_RECEIPT.md` (for formatting consistency)

## Edits Required
1. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`:**
   - Update **`LPI-420`** (stays `ALIVE`):
     - Record **Blueprint D v1.0** (`Qwen2.5-1.5B-Instruct`, vanilla `28 -> 22` layers): `# VERDICT: KILLED_STAGE1` solely on 5-seed random-start `rsi_full_22l` (`1.7430`) vs `l2_norm_22l` (`1.6858`), while deterministic `rsi_det_22l` (`1.6376`) beat ShortGPT (`2.0552`, `-0.4176`), Uniform (`2.1897`, `-0.5521`), L2-norm (`1.6858`, `-0.0482`), and Greedy (`1.6747`, `-0.0371`; `-0.0671` GSM8K) on 3/3 held-out studies (`36,576` tokens), passed 13/13 operational gates (`1.2512x` prefill, `1.2271x` decode, `-18.19%` params, `-21.43%` KV, `-19.1%/-21.5%` NVML J/tok, `0.0` cold reload), and passed 4/4 Post156 Zoo replays (`TURTLE = 1.0000`).
     - Record cross-family `tencent/hy4.1-flash` Why-Peel (`SOP27_WHY_PEEL_LPI420_D_V1_0.md`): proved T1/T2 budget starvation (mean `15.0/44` gain coords unprobed per seed; 2nd `±0.1` pass on `D_cal` found 10 more edits `-0.007424`), rejected global 2-param illusion (`48.13%` global vs `51.87%` genuine per-layer), and confirmed exact folded scoring (`0.0` diff).
     - Record `apply_chat_template` coherence curve (`CHAT_COHERENCE_DIAG.md`): `teacher_28l` `8/12` (3/6 strict) -> `25L` `5/12` (2/6 strict) -> `24L` `5/12` (2/6 strict, rambling) -> `model_rsi_det_22l` `3/12` (0/6 strict, repetition/arithmetic collapse) -> `shortgpt_22l` `2/12`. Proved zero-recovery layer pruning on 1.5B breaks chat usability even at 25L.
     - Record live pivot to **Blueprint E (`Qwen2.5-1.5B-Instruct-RSI-Zoo`)**: intact 28-layer vanilla HF model improved via 3 disjoint verifiable specialist LoRAs (`GSM8K`, `AI2-ARC`, `MBPP` executable Python) + `enuminous/Rotation` subspace orthogonalization + `enuminous/RSI` & Post156 Zoo (`CAT`/`TURTLE`/zero-veto `C4+WikiText` KL guard) 42-coord depth×branch composition (CPU scaffold running on `codex gpt-6.2-sol`).
2. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`:**
   - Update Row 148 (`Blueprint D v1.0`) to `KILLED_STAGE1` (concise verified metrics + Why-Peel + Chat Coherence pointer).
   - Add Row 149 (`Blueprint E — Intact 28L Qwen2.5-1.5B-Instruct-RSI-Zoo`) as `IN_PROGRESS` (CPU scaffold active).
   - Verify active open WIP count remains strictly `<= 25` (if opening Row 149 would exceed 25, close the oldest already-completed/stale row 1-for-1 and log it in the receipt!).
3. Write concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/LEDGER_SYNC_LPI420_D_TO_E_RECEIPT.md` with exact updated line numbers, SHA-256s of `PI_IDEAS_LEDGER.md` and `EXPERIMENTATION_QUEUE.md`, and exact WIP count `<= 25`.
