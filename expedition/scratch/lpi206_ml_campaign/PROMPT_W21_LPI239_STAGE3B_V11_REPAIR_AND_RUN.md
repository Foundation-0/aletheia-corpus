# LPI-239 Stage-3B v1.1: Fix Two T1 Prototype Defects & Run Full Guarded 720-Second `G1-G6` Benchmark

**Context:** Stage-3B v1.0 (`REPORT_W21_LPI239_STAGE3B_BENCHMARK_RESULTS.md`) passed **117/117** Stage-3A preflight checks and all 16 pilot runs, then hit two cleanly diagnosed **T1 prototype bugs** (logged in `SOP27_WHY_PEEL_LPI239_STAGE3B_T1_PROTOTYPE.md` and `verification/AUDIT_LOG.md`):
1. `src/experiment.hpp:178-179`: Per-step in-memory full FP32 weight snapshots hit the `3 GiB` RAM cap at update `8,161` (`3,221,571,072 > 3,221,225,472 B`).
2. `src/main.cpp:44` & `src/experiment.hpp:151-160,195`: Unfinished `all`-mode evaluator stub (`abort_invalid("primary ledger and gate diagnostics incomplete")`) and dense-only FLOP ledger.

**Goal:** Repair ONLY these two T1 engineering defects in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` while keeping the **exact locked Round-3 scientific contract** (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md` + `SPEC_LPI239_R1_ASTRA_ARCHITECTURE.md` + `SPEC_LPI239_R2_MISTRAL_CRITIQUE_AND_LOCK.md` + `asin(eps)` amendment), verify 100% preflight + replay bit-identity, and immediately run the full guarded 720-second head-to-head benchmark (`Tidepool` vs `AR` vs `MDLM`) producing complete, scored `G1-G6` results!

## Strict Engineering Specification for the T1 Repair
1. **Sparse Stride-256 RAM Snapshots + Exact Deterministic Tail Replay (Zero Approximation, Zero Timed Disk I/O):**
   - Replace per-step weight copying in `src/experiment.hpp` with:
     - **Per-step lightweight ledger row** (`step`, `charged_sec`, `cum_flops`, `cum_bytes`, `train_loss`, `max_act_ratio`, `eff_rank`, RNG/batch index — `< 96 B/step`, trivial RAM even at 200k steps!).
     - **Sparse full-state snapshots** (weights + optimizer moments + step index) stored in RAM ONLY every `K_snap = 256` updates (plus step `0` and final step), capped safely well under `512 MiB` total across all 3 arms! (If an arm ever exceeds `100,000` steps, double `K_snap` adaptively by thinning odd snapshots so resident snapshot RAM stays strictly `<= 256 MiB` forever!)
     - **Offline Exact Tail Replay:** After timed training finishes, to materialize the exact `compute`-matched checkpoint (`step_C`, largest step with `cum_flops <= C_min`) and exact `bytes`-matched checkpoint (`step_B`, largest step with `cum_bytes <= B_min`), load the nearest preceding stored snapshot `<= target_step` and replay the remaining `< K_snap` training steps deterministically (exact same batch schedule, RNG state, and thread count `T_common`)!
   - **Mandatory Unit Test (`--mode replay-check` or inside `--mode scalar-check`):** Run 300 steps directly vs stride-256 snapshot + tail replay to step 299 on ALL 3 arms (`Tidepool`, `AR`, `MDLM`) and verify **`max_abs_diff == 0.0` (exact bitwise identity!)**!

2. **Complete Full Ledger & `G1-G6` Evaluator in `src/experiment.hpp` and `src/main.cpp`:**
   - Remove the placeholder `abort_invalid("primary ledger and gate diagnostics incomplete")` ONLY AFTER implementing EVERY single required metric & gate from `SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md`:
     - **Full arithmetic + memory-traffic ledger** (`cum_flops`, `cum_bytes` covering dense GEMMs, Thomson-Schur `32x32` solve, RoPE, codecs, norms, optimizer updates — exact analytical count verified against operations actually executed!).
     - **`G1` (Co-Primary Quality):** Frozen 512-window val evaluation at `wall`, `compute`, and `bytes` checkpoints for all 3 arms (`Tidepool`, `AR`, `MDLM`): exact val BPB (`bits/byte`) on the locked 1/4-hole panel (and standard autoregressive/masked panels as specified in the contract), plus **paired bootstrap** (`B = 1000` deterministic seed resamples across the 512 val windows) reporting mean delta and 95% CI!
     - **`G2` (Causal Mechanism Ablations on Trained Tidepool Checkpoint):** Exact `lambda = 0` (pressure-solve off) and `mu = 0` (signed first-moment transport off) evaluation deltas + paired bootstrap CIs on the val set!
     - **`G3` (Activation Bound & Spectral Health):** Track `max_act_ratio` (confirming proven `<= 9.0` spherical bound vs Euclidean baselines) and effective rank across training and val!
     - **`G4` (Native W4 G32 Quantization Parity):** Quantize trained FP32 checkpoints (`Tidepool`, `AR`, `MDLM`) to W4 G32 and measure exact delta BPB on the 512 val windows!
     - **`G5` (`D1 = Option B` Certified Early-Exit Relaminarization):** Measure fraction of certified early-exit windows under the locked label-free margin check (`gap > 32 * R_k * kappa_fp`), exact number of certified decode flips (`0` target), and actual wall speedup vs full `K` PLC scan steps!
     - **`G6` (Continuous `8x8` Visual Modality Codec & Denoising):** Evaluate `Tidepool`'s continuous `8x8` circle visual codec + core denoising MSE on the frozen 512 visual val tiles (`vis2d_val.f32`, easy/hard split)!
     - Write all trained checkpoints cleanly to `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_run_s23901_v11/` (`WEIGHTS=0` strictly enforced inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` and `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`!).
   - **Honesty Guard:** Do NOT relax, hide, or fudge ANY gate threshold from `SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md`. Report exact PASS or FAIL for every single gate `G1-G6` with raw numbers!

## Execution Steps
1. Inspect `SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md` (especially the exact `G1-G6` formulas & pilot/ledger rules) and `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/{experiment.hpp,main.cpp}` to ensure 100% fidelity.
2. Implement the two T1 fixes cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/`, compile with exact GCC flags (`-std=c++20 -O3 -fopenmp -fno-fast-math -ffp-contract=off` + AVX-512 dispatch; `0` warnings, `0` bare `assert`s).
3. Run ALL preflight verification suites (`--mode scalar-check`, `--mode simd-check`, `--mode data-audit`, plus the new exact stride-256 tail-replay bit-identity check) and verify **100% PASS (`0` failures)** before touching the main benchmark!
4. Run the full guarded Stage-3B v1.1 benchmark under `host_resource_guard.py`:
   ```bash
   python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
     --exec --min-mem-gib 12 --timeout-seconds 1440 -- \
     [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool \
     --mode all --arm all --seed 23901 --threads auto \
     --data [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json \
     --out [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_run_s23901_v11 \
     --receipt [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/STAGE3B_TIDEPOOL_RECEIPT_S23901_V11.json
   ```
5. Verify `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition` and `[REDACTED_SECRET:unix_home_path]/Projects/tidepool`, verify SHA-256 of binary, manifest, receipt JSON, and all checkpoints under `stage3b_run_s23901_v11/`.
6. Write the complete report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_STAGE3B_V11_BENCHMARK_RESULTS.md`:
   - Put a **compact `<=25`-line Executive Summary & G1-G6 Gate Table right at the top** (lines 1-25) with exact numbers (`Wall`/`Compute`/`Bytes` val BPB for Tidepool, AR, MDLM, bootstrap CIs, `G1-G6` PASS/FAIL verdicts, speed in sites/s, W4 delta BPB, early-exit % & flips, visual MSE, binary & receipt SHA-256) so `@coordinator` can read the full verdict cleanly!
   - Zero em dashes (`—`), zero fabricated numbers, 100% Law-4 honest verdicts (`VERIFIED`, `PARTIAL/FRAGILE`, or `FALSIFIED` per gate).
