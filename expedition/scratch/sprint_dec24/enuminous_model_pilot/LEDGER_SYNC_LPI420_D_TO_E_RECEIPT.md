# STATUS: SYNCED

SOP-7 Disk-Backed Ledger Sync — `LPI-420` Blueprint D v1.0 Closure + Why-Peel + Chat Coherence Curve -> Blueprint E Pivot, 2026-12-29. CPU-only, zero GPU, zero edits to any blueprint artifacts.

## Updated ledger files (SHA-256)
- `cartography/PI_IDEAS_LEDGER.md`: `8c5acd8d372c5867ae1bd822cedb1a68857509c15e0fb0feb586ea2e9adb13a9`
- `cartography/EXPERIMENTATION_QUEUE.md`: `f870cfbee04795c479e08aaabcebb8388076ac248c55b8d06a2349c9bd2c1a7e`

## Exact updated line numbers
- `PI_IDEAS_LEDGER.md` (5301 lines): L5286 heading; L5296 Blueprint D v1.0 `KILLED_STAGE1`; L5297 cross-family Why-Peel; L5298 `apply_chat_template` coherence curve; L5299 Blueprint E ACTIVE; L5300 `LPI-420 stays ALIVE`; L5301 links. All other lines (including `LPI-418` L5280) untouched.
- `EXPERIMENTATION_QUEUE.md` (611 lines): L18 Active Ranked Queue header; L21 new D→E sync note; L165 row 148 `KILLED_STAGE1`; L166 new row 149 `IN_PROGRESS`. All other rows untouched.

## Exact WIP count
`24/25 <= 25` = **22** K-09-counted open rows (`QUEUED`/`IN_PROGRESS`/`READY`; `22 -> 22`, row 148 closed 1-for-1 and row 149 added) + **1** `RUNNING` frontier row (row 125, unchanged) + **1** reserved `LPI-347` program slot. Verified by exact end-of-line status match over the active ranked queue: 26 file-wide matches = 3 archived `QUEUED` rows in the historical code block (L244–L246) + 23 active open rows (6 active `QUEUED`, 15 `IN_PROGRESS`, 1 `READY`, 1 `RUNNING`). No extra stale-row closure was needed.

## Changes
- `PI_IDEAS_LEDGER.md`: only the `LPI-420` section updated (stays `ALIVE`). Recorded Blueprint D v1.0 `KILLED_STAGE1` solely on 5-seed random-start `rsi_full_22l` (`1.7430`) vs `l2_norm_22l` (`1.6858`), while deterministic `rsi_det_22l` (`1.6376`) beat ShortGPT (`2.0552`), Uniform (`2.1897`), L2 (`1.6858`), and Greedy (`1.6747`; `-0.0671` GSM8K) on 3/3 held-out studies (`36,576` targets), passed 13/13 operational gates (`1.2512x` prefill, `1.2271x` decode, `-18.19%` params, `-21.43%` KV, `-19.1%/-21.5%` NVML J/tok, `0.0` cold reload) and 4/4 Post156 Zoo (`TURTLE = 1.0000`); cross-family `tencent/hy4.1-flash` Why-Peel (`T1/T2` budget starvation, `15.0/44` unprobed gain coords, 2nd `±0.1` pass `-0.007424`, `48.13%` global vs `51.87%` genuine per-layer, exact folded scoring `0.0` diff); `apply_chat_template` coherence curve (`8/12 -> 5/12 (25L) -> 5/12 (24L) -> 3/12 (22L) -> 2/12`, zero strict passes at 22L); live pivot to Blueprint E (`Qwen2.5-1.5B-Instruct-RSI-Zoo`: intact 28L + 3 disjoint verifiable specialist LoRAs + `enuminous/Rotation` + `enuminous/RSI` & Post156 Zoo 42-coord depth×branch composition; CPU scaffold on `codex gpt-6.2-sol`).
- `EXPERIMENTATION_QUEUE.md`: header + wave sync note + row 148 closed `KILLED_STAGE1` (concise verified metrics with Why-Peel and Chat Coherence pointers) + row 149 opened `IN_PROGRESS` for Blueprint E.
- All values taken exclusively from the verified primary receipts (`ASTRA_LPI420_STAGE1_D_REPORT.md`, `SOP27_WHY_PEEL_LPI420_D_V1_0.md`, `CHAT_COHERENCE_DIAG.md`, `LEDGER_SYNC_LPI420_RECEIPT.md`, `blueprint_e/BRIEF_SCAFFOLD_LPI420_BLUEPRINT_E.md`). `verification/AUDIT_LOG.md`, frozen blueprint files, and `[REDACTED_SECRET:unix_home_path]/hf-releases/` untouched.
