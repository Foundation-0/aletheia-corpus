You are finishing the held-out evaluation and `SOP-25` throughput autopsy for **Tidepool v2.6** (`LPI-239`), using the ALREADY-TRAINED checkpoints saved under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26_pilot/` and the ALREADY-FROZEN binary `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` (SHA-256 `11f2da128132481d4f688598c7087f32e2d1baccd7ce8996013381727171ed75`).

STRICT HYGIENE & SCIENTIFIC DISCIPLINE:
- Do NOT recompile `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool`! Verify `sha256sum [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` equals `11f2da128132481d4f688598c7087f32e2d1baccd7ce8996013381727171ed75` before and after running evaluations.
- Run ALL evaluations **SEQUENTIALLY** (NEVER in parallel!) inside a SINGLE `host_resource_guard.py --exec --min-mem-gib 10 --timeout-seconds 240 -- bash -c '...'` invocation so there are ZERO lock rejections.
- ZERO em dashes (`-`) anywhere in reports or receipts.
- ZERO model weights written inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition` (`WEIGHTS=0`). Keep ALL outputs/logs under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26_pilot/`.
- Honest Law 4 accounting: report exact numbers for every gate (`G1..G6`, matched `Eq. 10 R_ret`, `No-OrthBypass` delta), zero exaggeration.

EXACT STEPS:
1. Inspect `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26_pilot/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W26_LPI239_TIDEPOOL_V26_PILOT.md` to see the exact saved checkpoints for the 3 interleaved arms (`v2.6`, `AR`, `No-OrthBypass`) and the exact eval CLI flags in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`.
2. Run held-out evaluations **SEQUENTIALLY** under ONE `host_resource_guard.py` wrapper for ALL 3 saved checkpoints (`v2.6`, `AR`, `No-OrthBypass`) - measuring:
   - `G2` FP32 mixture BPB & deterministic Val BPB,
   - `G3` generation (`distinct2`, invalid UTF-8 count, accuracy),
   - `G4` full-coverage W4 KL, W4 BPB, and parity,
   - `G5` certificate accuracy, ratio, and flips,
   - `G6` visual MSE (`random` & `central`),
   - **Matched `Eq. 10 R_ret`** across `v2.6`, `No-OrthBypass`, `AR` (and `v2.5-ref` if its saved checkpoint is present under `stage3b_v25_pilot/` and compatible, otherwise note honestly why and compare all 3 matched `v2.6`-binary arms on identical held-out sites!).
3. **`SOP-25` Expectation-Mismatch Throughput Autopsy (CRITICAL!):**
   - Look at `G1`: `v2.6` ran at `3,413 sites/s` and `No-OrthBypass` ran at `3,550 sites/s`, while `AR` ran at `13,517 sites/s` (compared to `v2.5`'s `25,450` vs `AR 22,337 sites/s`!).
   - Inspect the exact C++20 source diffs in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` (`git diff` or inspect `v26` headers/loops) and isolate in 1-2 exact formulas / file:line pointers **WHY `v2.6` and `No-OrthBypass` BOTH dropped `~7x` in sites/s** (and why `AR` also changed from `22,337` to `13,517` - e.g., slice checkpoint save/load overhead inside timed window? Per-step OBD diagonal Hessian scan? Geometric gate update on full table every step? Debug `-O` flag? Thread contention?).
   - Prescribe the exact minimal `v2.6b` hot-loop fix (with exact expected speedup calculation) WITHOUT editing or recompiling the frozen binary yet.
4. Write/update these THREE files (`0` em dashes):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W26_LPI239_TIDEPOOL_V26_PILOT.md` (complete frozen-binary G1-G6 table across `v2.6`, `No-OrthBypass`, `AR`, exact causal delta of `LPI-261` orthogonal bypass `B in ker(W^T)` on identical binary & interleaved slices, matched `Eq. 10 R_ret`, full `SOP-25` `7x` slowdown root-cause table, and exact verdict `GO_TO_220S` vs `FIX_HOTLOOP_V26B_FIRST`!).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W26_TIDEPOOL_V26.md` (concise 4-layer `SOP-27` Why-Peel + T1-T4 sieve on both the BPB delta of `B in ker(W^T)` / OBD / geometric gate AND the `7x` throughput regression!).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W26_LPI239_TIDEPOOL_V26_PILOT.md` (`<=18` lines: verdict, frozen binary SHA-256, `self-test-v2 276/276`, exact G1-G6 numbers for all 3 arms, exact `OrthBypass` BPB delta, matched `R_ret`, 1-line `SOP-25` throughput root cause + `file:line`, `WEIGHTS=0`).
