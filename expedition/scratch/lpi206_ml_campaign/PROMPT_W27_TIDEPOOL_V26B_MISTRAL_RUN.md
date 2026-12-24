# Mission: Finish Tidepool v2.6b Contention-Free Matched-Update Ablation & 30s Pilot (LPI-239 / W27)

You are finishing W27 inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool` (100% pure CPU C++20 + AVX-512; ZERO GPU needed).

## Exact Current State
- Current binary ALREADY builds with ZERO warnings and passes **`276/276` `self-test-v2`** (`SHA-256 e0e6f67c1464...`).
- Prior idle 64-step micro-profiles in `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/profile_{v25_ref,v26,no_orth,ar}.json` ALREADY proved `v2.5_ref = 27,978 sites/s`, `v2.6 = 23,154 sites/s`, `no_orth = 31,749 sites/s`, `AR = 57,561 sites/s` (W26's `3,413 sites/s` was host CPU contention during quantizing, NOT a `7.45x` algorithmic slowdown!).
- The ONLY missing piece is two tiny driver hooks + running ONE sequential contention-free benchmark script:
  1. Add an optional `--save-ckpt <path>` flag to `--profile-steps` (tiny ~10-line C++ change!) so running `400` fixed steps of `v2.6b_full` vs `v2.6b_no_orth` on identical seed + data stream saves both checkpoints for exact matched-update held-out evaluation!
  2. Use the existing 3-arm interleaved pilot driver (`v2.6b_full`, `v2.6b_no_orth`, `ar_ref`, 30s/arm) PLUS one clean sequential 30s `v2.5_ref` control run (no need to rewrite the 3-arm interleaved driver into 4 arms!).

## Strict Rules
- **100% CPU ONLY** (do NOT pass `--require-gpu-idle`).
- **ONE SEQUENTIAL `host_resource_guard.py` RUN:** Write `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/run_v26b_all.sh` and run it ONCE inside:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --timeout-seconds 340 -- bash [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/run_v26b_all.sh`
  NEVER run parallel Tidepool processes!
- **WEIGHTS=0 inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool`:** All checkpoints/JSON outputs stay under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/`.
- **ZERO em dashes (`U+2014`), ZERO en dashes (`U+2013`), ZERO bare `assert`** in any Python helper.

## Exact Steps
1. Add `--save-ckpt <path>` to `--profile-steps` cleanly, rebuild ONE frozen release binary (`0` compiler warnings), run `self-test-v2` (confirm `276+/276+` PASS) + `15/15` interleaved driver tests, and record frozen binary SHA-256 BEFORE running Step 2.
2. Execute `run_v26b_all.sh` ONCE under `host_resource_guard.py` doing strictly sequentially:
   - **(a) 64-step idle micro-profile** on the frozen `v2.6b` binary for `v2.5_ref`, `v2.6b_full`, `v2.6b_no_orth`, `ar_ref`.
   - **(b) Matched-update `LPI-261` causal ablation:** Run `400` identical steps (`--profile-steps 400 --save-ckpt ...`, identical seed & stream) for `v2.6b_full` and `v2.6b_no_orth`, then evaluate BOTH checkpoints on held-out `G2` (mixture & deterministic), `G4` W4 BPB, matched-1024 `Eq. 10 R_ret`, and `||W^T B||_F`!
   - **(c) Equal-wall-clock 30s/arm interleaved pilot:** Run the 3-arm interleaved pilot (`v2.6b_full`, `v2.6b_no_orth`, `ar_ref`, 30s/arm) + sequential 30s `v2.5_ref` control, then evaluate ALL 4 checkpoints sequentially on `G1..G6` + `Eq. 10 R_ret` + `G4` W4 parity/KL + `G5` if supported!
   - Confirm frozen binary SHA-256 AFTER Step 2 matches BEFORE Step 2 bit-for-bit!
3. Write the three clean deliverables (ZERO em/en dashes!) under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`:
   - `REPORT_W27_LPI239_TIDEPOOL_V26B_HOTLOOP.md`
   - `SOP27_WHY_PEEL_W27_TIDEPOOL_V26B.md` (4-layer `SOP-27` Why-Peel + explicit T1-T4 sieve on W26 contention vs true `v2.6b` overhead AND matched-update causal effect of `B in ker(W^T)` on BPB & `R_ret`)
   - `RECEIPT_W27_LPI239_TIDEPOOL_V26B.md` (`<= 22` lines: verdict `GO_TO_220S_STAGE3B` vs `ITERATE_V26C`, frozen SHA-256 before/after, `self-test-v2` count, idle `sites/s` table, matched-update `LPI-261` delta `G2/G4/R_ret`, 30s pilot `G1..G6` + `R_ret` summary, `||W^T B||_F`, `WEIGHTS=0`, `0` em/en dashes).
