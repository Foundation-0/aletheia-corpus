# Tidepool v2.4 Final Diagnosis, SOP-25 x SOP-27 Peel & Report Finisher

## Context
The `v2.4` build + controlled 30s/arm interleaved pilot ALREADY COMPLETED inside `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v24_pilot/` and `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`:
- Binary `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` compiled cleanly; `self-test` PASSED **`171/171` checks** (`0` failures).
- `V4-1` AVX-512 site-major pressure solver achieved **`194.02 us -> 71.18 us` (`2.73x` speedup)**, flipping `G1` throughput from `0.790x` (`v2.3`) to **`1.276x` FASTER than AR (`33,683` vs `26,398 sites/s`; `992` vs `778` updates)** on a quiet host (`loadavg 1.50`, `MemAvailable 17.2 GiB`)!
- `arXiv:2603.10145v2` Eq. 10 `R_ret = 0.381105` (**`61.89%` cross-entropy gradient annihilated** by the fixed `GF(16)` readout!).
- **Expectation-Mismatch Surprise (`SOP-25`):** `v2.4` `Final_95` val BPB regressed from `4.777844` (`v2.3`) to **`5.059035`** (helpful residual delta dropped from `+0.542` to `+0.272`), and the previous run hit its deadline while writing a small debug test (`dbg_v24g.cpp`) to isolate why.

## Your Exact, Bounded Mission (Fast & Surgical — Do NOT re-run full 30s multi-arm sweeps unless needed for a single targeted 5s ablation!)
1. Inspect ALL JSON outputs in `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v24_pilot/` and read the exact metrics for every gate `G1..G6` (including `V4-2` SIMD cert overhead `C` ms, `G3`, `G4` W4 parity/KL, `G5` cert overhead ratio, `G6` ablation, `Eq. 10 R_ret = 0.381105`, host `loadavg`).
2. Clean up any stray temp file (`dbg_v24g.cpp` or temp binaries) in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` or `stage3b_v24_pilot/`.
3. **Isolate the Exact Root Cause of the `4.7778 -> 5.0590` BPB Regression (`SOP-25 x SOP-27` Why-Peel):**
   - Inspect the exact `v2.3 -> v2.4` diffs/changes in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` (`V4-3` revealed-prefix lanes, `V4-4` `K=4` eval draw averaging, `V4-5` learned per-site pressure weights / `pressure_multiplier`, and `optimizer.hpp` / `model.hpp` / `experiment.hpp`).
   - Run a tiny, deterministic (<10s) diagnostic/unit check verifying the EXACT mechanism (whether `V4-3`, `V4-4` eval variance/mask mismatch, `V4-5` gradient/init bug, or a bug in `pressure.hpp` AVX-512 backward pass caused the `+0.281 BPB` regression!). Prove it with exact numbers, ZERO guesswork!
4. **Design the Concrete `Tidepool v2.5` Structural Unlock:**
   - Keep the winning `V4-1` (`2.73x` AVX-512 pressure solver -> `1.276x` vs AR!) and `V4-2` SIMD cert gains, fix the exact `v2.4` BPB bug identified in step 3, AND specify the minimal C++20 architectural upgrade directly answering `R_ret = 0.3811` (`61.89%` gradient loss in `ker(W^T)`): combining **`arXiv:2611.10556v2` `onóna` post-softmax twin-table rank escape** + **`arXiv:2601.07372v2` `Engram` hashed n-gram memory** + **`chorus-grad` Sigsoftmax (`LPI-257B`)** with exact falsifiable Stage-1 kill gates (`G1..G6`).
5. **Write Required Artifacts (ZERO Em Dashes `\u2014`, `WEIGHTS=0` in `expedition/` and `tidepool/`):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W24_LPI239_TIDEPOOL_V24_PILOT.md` (complete `G1..G6` table, exact root cause of `4.7778 -> 5.0590`, `R_ret = 0.3811` analysis, `SOP-27` T1-T4 Why-Peel, exact `v2.5` design, verdict `GO_SPEED_CERT_G2_STRUCTURAL_PIVOT` or `NO_GO_WITH_NEXT_PEEL`, `0` em dashes!).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_TIDEPOOL_V24_PILOT.md` (`<=20L`, `0` em dashes, exact `G1..G6` metrics, `R_ret`, root cause in 1 line, verdict, report SHA-256).
