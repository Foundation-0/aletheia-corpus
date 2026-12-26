# Mission: Tidepool v2.6b Hot-Loop Profiling, Optimization, and Controlled Interleaved Pilot (LPI-239 / W27)

You are working inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool` on our pure C++20 + AVX-512 bare-metal spherical diffusion engine (`Tidepool`).

## Context from W26 (`REPORT_W26_LPI239_TIDEPOOL_V26_PILOT.md` & `RECEIPT_W26_LPI239_TIDEPOOL_V26_PILOT.md`)
- Frozen binary `11f2da128132481d4f688598c7087f32e2d1baccd7ce8996013381727171ed75` passed `276/276` `self-test-v2`, `15/15` interleaved driver tests, `16/16` W4 parity, and `||W^T B||_F < 1e-6`.
- Even in the 30s pilot, `LPI-261` orthogonal bypass (`B in ker(W^T)`) ALREADY beat `No-OrthBypass` on every held-out metric:
  - `G2 mixture BPB`: `3.9957` vs `4.0158` (`-0.0200 BPB`)
  - `G4 W4 BPB`: `3.9962` vs `4.0160` (`-0.0198 BPB`)
  - `Eq. 10 R_ret` (matched 1024 sites): `0.3606` vs `0.2489` (`+0.1117`, `+44.9%` relative retention jump)
  - `G3 invalid of 128`: `0/128` for both diffusion arms vs `6/128` for AR; `G6` MSE `0.0089/0.0160` vs AR `0.0264/0.0351`.
- HOWEVER, `v2.6` ran at `3,413 sites/s` and `No-OrthBypass` at `3,550 sites/s` vs `v2.5`'s `25,450 sites/s` (`~7.45x` slowdown) and AR's `13,517 sites/s`!
- W26 flagged a primary suspect (`src/optimizer.hpp:58` full-table update every step; OBD did not even fire, `prune_count=0`), PLUS noted two scientific gaps to close:
  1. No per-component step profiler yet proved which exact `file:line` causes the `7.45x` drop.
  2. Equal-time pilot had slightly different update counts (`3,413` vs `3,550 sites/s`), so we also want a matched-update (identical step count + identical batch stream) causal test of `LPI-261` (`B in ker(W^T)`) alongside the equal-wall-clock interleaved pilot!

## Mandatory Rules & Host Hygiene
- **STRICTLY SEQUENTIAL HEAVY RUNS:** NEVER launch parallel training or eval commands under `host_resource_guard.py`! Wrap each benchmark or the entire sequential pilot+eval script inside ONE `host_resource_guard.py --exec --min-mem-gib 10 --timeout-seconds 360 -- ...` call at a time.
- **WEIGHTS=0 inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool`:** Store ALL checkpoints, logs, and JSON artifacts under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/`. Verify `git status` shows zero binary/weight files inside the repo.
- **ZERO em dashes** (`—`) in all prose/reports/comments. Use hyphens, colons, or parentheses.
- **ZERO bare `assert`** in any Python helper; run any Python verification with `python3 -I -B`.
- Preserve every mathematical invariant: exact `||W^T B||_F < 1e-6`, exact spherical manifold invariants, zero compiler warnings (`-Wall -Wextra -Werror` or repo default strict flags), all existing `self-test-v2` tests + new tests passing 100%.

## Exact 4-Phase Execution Plan

### Phase 1: Exact `SOP-25` Per-Component Micro-Profiler (Before Editing!)
1. Inspect `src/optimizer.hpp`, `src/v26_pilot.hpp`, `src/engram.hpp` (or wherever v2.6 forward/backward/optimizer/bypass/geogate/OBD live) and compare against `v2.5` hot path.
2. Add a lightweight compile-time or CLI `--profile-steps 64` breakdown timer (using `std::chrono::steady_clock`, zero overhead when disabled) measuring exact microseconds/step for:
   - forward backbone
   - Engram lookup + geometric gate forward
   - OrthBypass `B` forward + backward
   - backward backbone
   - Engram + geometric gate backward
   - optimizer update (split: dense backbone params vs Engram/hash table params!)
   - orthogonal projection `B <- B - W (W^T W)^{-1} W^T B` (or Gram-Schmidt)
   - OBD/Hessian stats (if any)
3. Run the profiler sequentially (under `host_resource_guard.py`) on `v2.5` config vs `v2.6` config (`64` steps) and record the EXACT microsecond and percentage breakdown with `file:line` citations.

### Phase 2: Implement `Tidepool v2.6b` Surgical Hot-Loop Fix
1. Fix the exact profiled bottleneck(s) cleanly without sacrificing mathematical fidelity:
   - If `src/optimizer.hpp` is sweeping the full Engram table every step, replace it with exact **sparse touched-row / lazy AdamW update** (tracking exact `step - last_step[row]` weight decay + momentum correction, OR exact touched-index deduplicated sparse update verified bit-close against dense update on touched rows!) so per-step optimizer work scales with `O(touched_rows * D)` instead of `O(table_size * D)`!
   - If `B in ker(W^T)` re-projection, geometric gate, or Engram hashing has redundant allocations, scalar loops, or unvectorized AVX-512 paths, optimize them cleanly while keeping `||W^T B||_F < 1e-6` strictly certified at every step and after every optimizer update.
   - Verify OBD prune threshold/cadence is sane (if OBD was meant to trigger during 30s/220s runs, note its exact schedule cleanly without distorting the controlled comparison).
2. Add deterministic unit tests in `self-test-v2` verifying:
   - Sparse touched-row optimizer matches dense update on touched rows (and leaves untouched rows strictly unchanged or applies exact closed-form lazy decay within `1e-6`),
   - `||W^T B||_F < 1e-6` holds after repeated optimizer updates,
   - Zero regression on all existing `276` tests (`self-test-v2` 100% PASS) + `15/15` interleaved driver tests PASS.
3. Build ONE frozen release binary and record its exact SHA-256 BEFORE running Phase 3 and confirm the SAME SHA-256 AFTER Phase 3.

### Phase 3: Controlled Benchmark (ONE Sequential Script Under `host_resource_guard.py`)
Write one bash script `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/run_v26b_all.sh` and execute it ONCE inside:
`python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --timeout-seconds 360 -- bash [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/run_v26b_all.sh`

Inside that single sequential script:
1. **Before/After Profiler (`64` steps):** Confirm `v2.6b` step breakdown and exact `sites/s` speedup over `v2.6` (`3,413 sites/s`). Target: `>= 18,000 sites/s` (ideally matching/exceeding `v2.5` `~25,000 sites/s` and beating AR `~13,500 sites/s`).
2. **Matched-Update Causal Ablation (`LPI-261` exact control):** Run `v2.6b` vs `v2.6b No-OrthBypass` for the EXACT SAME fixed step count (e.g., `400` steps, identical seed & data stream) and evaluate both on the held-out slice (`G2 mixture`, `G2 deterministic`, `G4 W4 BPB`, matched `Eq. 10 R_ret`, `||W^T B||_F`). This eliminates the W26 `T3` update-count confound completely!
3. **Interleaved Equal-Wall-Clock 30s/arm Pilot (4 arms, identical frozen binary):**
   - `v2.5_ref` (Engram + TwinHead baseline, no v2.6 features)
   - `v2.6b_full` (Engram + TwinHead + Geometric Gate + `LPI-261` OrthBypass `B in ker(W^T)`)
   - `v2.6b_no_orth` (identical to `v2.6b_full` with `OrthBypass` disabled)
   - `ar_ref` (AR baseline)
4. **Sequential Held-Out Evaluation (`G1..G6` + `Eq. 10 R_ret` + `G4` held-out W4 parity/KL + `G5` certificate accuracy/flips if supported):**
   Evaluate ALL 4 interleaved pilot checkpoints + the 2 matched-update checkpoints sequentially and save structured JSON results to `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/`.

### Phase 4: Outputs & Verdict
Write three clean, em-dash-free files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`:
1. `REPORT_W27_LPI239_TIDEPOOL_V26B_HOTLOOP.md`: Exact before/after micro-profiler table (`file:line`), code diff summary, `self-test-v2` count, frozen binary SHA-256, matched-update `LPI-261` causal table, 4-arm interleaved 30s/arm `G1..G6` + `Eq. 10 R_ret` table, and clear recommendation (`GO_TO_220S_STAGE3B` vs `ITERATE_V26C`).
2. `SOP27_WHY_PEEL_W27_TIDEPOOL_V26B.md`: 4-layer `SOP-27` Why-Peel with explicit T1-T4 false-bedrock sieve on (a) why the `7.45x` slowdown occurred and what the fix unlocks, and (b) why `B in ker(W^T)` changes both held-out BPB and `Eq. 10 R_ret` at matched updates AND matched wall-clock time!
3. `RECEIPT_W27_LPI239_TIDEPOOL_V26B.md` (`<= 22` lines): Verdict (`GO_TO_220S_STAGE3B` / `ITERATE_V26C`), frozen binary SHA-256 before/after, `self-test-v2` pass count, exact `file:line` bottleneck + speedup factor (`3,413 -> X sites/s`), matched-update `LPI-261` delta (`G2`, `G4`, `R_ret`), 4-arm equal-time 30s table (`G1`, `G2`, `G3`, `G4`, `G6`, `R_ret`), `||W^T B||_F`, `WEIGHTS=0`, `0` em dashes.

Do NOT `git push` yet; leave the working tree clean, built, and tested in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool` ready for Stage-3B 220s/arm lock!
