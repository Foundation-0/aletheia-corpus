# Mission: Tidepool v2.6b Contention-Free Finisher, Matched-Update LPI-261 Ablation & 4-Arm 30s Pilot (LPI-239 / W27)

You are finishing W27 inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool` (100% pure CPU C++20 + AVX-512; ZERO GPU needed).

## Exact Starting State (Already Completed on Disk!)
- Prior worker (`task-74935`) added `--profile-steps`, ran 64-step micro-profiles in `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/profile_{v25_ref,v26,no_orth,ar}.json`, and implemented `v2.6b` optimizations (`self-test-v26b.json` + `self-test-bisect1..4.json`).
- **HUGE `SOP-25` DISCOVERY ALREADY PROVED BY THOSE PROFILES:** On an idle CPU, `v2.5_ref` = `27,978 sites/s`, `v2.6` = `23,154 sites/s`, `no_orth` = `31,749 sites/s`, `AR` = `57,561 sites/s`! W26's apparent `7.45x` slowdown (`3,413 sites/s`) was host CPU contention from concurrent quantizing, NOT a `7.45x` algorithmic regression! The only real extra v2.6 overhead was `refresh_ns = 45.2 ms` (rebuilding `B` 64 times) and ~`0.65s` in gradient/bypass.
- Check `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/self-test-bisect4.json` and current source in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool` first to see whether `self-test-v2` already passes 100% or if 1 remaining test needs a tiny fix.

## Strict Rules
- **100% CPU ONLY** (do NOT pass `--require-gpu-idle`; GPU is in reset state and unused by Tidepool).
- **ONE SEQUENTIAL `host_resource_guard.py` RUN:** Wrap the entire benchmark + pilot + held-out eval script inside ONE call:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --timeout-seconds 320 -- bash [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/run_v26b_all.sh`
  NEVER run parallel Tidepool processes!
- **WEIGHTS=0 inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool`:** All checkpoints/JSON outputs stay strictly under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/`.
- **ZERO em dashes (`U+2014`), ZERO en dashes (`U+2013`), ZERO bare `assert`** in any Python helper.

## Exact 3-Step Execution Plan
1. **Verify Build & 100% `self-test-v2` Pass:**
   - Inspect current source diff/status in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool`, check if any test in `self-test-v2` failed in `self-test-bisect4.json`, fix cleanly if needed (keeping `||W^T B||_F < 1e-6`, `0` compiler warnings), rebuild ONE frozen release binary, verify 100% `self-test-v2` PASS (plus interleaved driver tests if present), and record its exact SHA-256 BEFORE running Step 2.
2. **Run ONE Sequential Contention-Free Script (`run_v26b_all.sh` under `host_resource_guard.py`):**
   - **(a) 64-step micro-profile** on the frozen `v2.6b` binary for `v2.5_ref`, `v2.6b_full`, `v2.6b_no_orth`, `ar_ref` (confirming contention-free throughput `>= 22,000 sites/s`!).
   - **(b) Matched-Update Causal Ablation (`LPI-261` exact control):** Run `v2.6b_full` vs `v2.6b_no_orth` for the EXACT SAME fixed step count (e.g., `400` steps, identical seed & data stream) and evaluate both on the held-out slice (`G2 mixture`, `G2 deterministic`, `G4 W4 BPB`, matched `Eq. 10 R_ret`, `||W^T B||_F`). This closes W26's `T3` equal-update confound completely!
   - **(c) Equal-Wall-Clock 30s/arm Interleaved Pilot (4 arms, identical frozen binary):** `v2.5_ref`, `v2.6b_full`, `v2.6b_no_orth`, `ar_ref`, followed SEQUENTIALLY by held-out evaluation (`G1..G6` + `Eq. 10 R_ret` + `G4` W4 parity/KL + `G5` if supported).
   - Confirm frozen binary SHA-256 AFTER Step 2 matches BEFORE Step 2 bit-for-bit!
3. **Deliverables (ZERO em/en dashes, under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`):**
   - `REPORT_W27_LPI239_TIDEPOOL_V26B_HOTLOOP.md`: Exact W26 contention autopsy (`3,413 -> 23,154+ sites/s`), before/after `v2.6b` 64-step profile table, matched-update `LPI-261` causal table, 4-arm 30s contention-free interleaved `G1..G6` + `R_ret` table, frozen binary SHA-256, `self-test-v2` count, and verdict (`GO_TO_220S_STAGE3B` vs `ITERATE_V26C`).
   - `SOP27_WHY_PEEL_W27_TIDEPOOL_V26B.md`: 4-layer `SOP-27` Why-Peel with explicit T1-T4 sieve on (a) the W26 contention illusion vs true `v2.6` overhead, and (b) the matched-update causal mechanism of `B in ker(W^T)` on held-out BPB and `Eq. 10 R_ret`.
   - `RECEIPT_W27_LPI239_TIDEPOOL_V26B.md` (`<= 22` lines): Verdict, frozen binary SHA-256 before/after, `self-test-v2` pass count, idle-host throughput table (`v2.5`, `v2.6b`, `no_orth`, `AR`), matched-update `LPI-261` delta (`G2`, `G4`, `R_ret`), 4-arm 30s `G1..G6` + `R_ret` summary, `||W^T B||_F`, `WEIGHTS=0`, `0` em/en dashes.
