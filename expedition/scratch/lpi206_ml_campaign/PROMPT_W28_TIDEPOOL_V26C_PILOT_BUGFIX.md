# Tidepool v2.6c Surgical Root-Cause Fix (SOP-25): Why 30s Pilot Drops 6.6x-9.2x vs Idle `--profile-steps`!

## The Smoking Gun (`RECEIPT_W27_LPI239_TIDEPOOL_V26B.md`)
On the EXACT SAME idle host (`load=1.4`, `15.5 GiB` free, 100% pure CPU):
- **64-step idle `--profile-steps`:**
  - `v2.5_ref = 27,570 sites/s`
  - `v2.6b_full = 22,878 sites/s`
  - `v2.6b_no_orth = 33,501 sites/s`
  - `ar_ref = 59,707 sites/s`
- **30s pilot (`run_v26b_all.sh`):**
  - `v2.5_ref = 24,451 sites/s` (88% of 64-step -- FAST!)
  - **`v2.6b_full = 3,447 sites/s` (6.6x SLOWER!)**
  - **`v2.6b_no_orth = 3,652 sites/s` (9.2x SLOWER!)**
  - **`ar_ref = 13,858 sites/s` (4.3x SLOWER!)**

Notice the unmistakable clue: `v2.5_ref` (run by the frozen v2.5 binary) stayed at `24,451 sites/s`, whereas ALL THREE arms run through the new `v26` pilot path (`v2.6b_full`, `v2.6b_no_orth`, `ar_ref`) collapsed 4.3x-9.2x even with `no_orth` enabled! Meanwhile in matched-400 updates, `v2.6b_full` beat `no_orth` by **`-0.0738 BPB` (`G2` mix), `-0.0967 BPB` (`G2` det), `-0.0726 BPB` (`G4` W4), and `+0.1298` `Eq. 10 R_ret`**!

## Constraints
- 100% PURE CPU ONLY (ZERO GPU/CUDA).
- NEVER modify the frozen v2.5 reference binary! Verify its SHA-256 (`4ac8a52eed00d37ed81ba3e37f4ce23147947ba11a5c02d212537ca8abacd0fb`) before and after.
- Wrap training/pilot execution in `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --timeout-seconds 360 -- ...`.
- ZERO bare `assert`s in any Python script; ZERO em dashes (U+2014) and ZERO en dashes (U+2013) in all reports/receipts; `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`.

## Required Steps
1. **Isolate the EXACT Root Cause (`SOP-25` + `SOP-27` Why-Peel):**
   - Diff the execution path of `--profile-steps` vs the 30s pilot path in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` (`v26_pilot.hpp`, `main.cpp`, etc.) and `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/run_v26b_all.sh`!
   - Check EVERY prime suspect systematically:
     1. Thread count / `std::thread` / OpenMP mismatch between `--profile-steps` and 30s pilot (`threads=1` vs `4`?)
     2. Per-step or per-slice hidden work inside the timed region of `v26_pilot` (e.g., running full-dataset eval, checkpoint I/O, OBD Hessian, `R_ret` logging, or `v26_step` vs `profile_step` divergence, or `sites_per_step` denominator bug!)
     3. Step-count / sequence-length / batch-size / `L` / `T` mismatch vs `v2.5_ref`!
     4. Subprocess respawn overhead per 2s slice counted inside wall time!
     5. Compiler flags (`-O3 -march=native`), denormals, or memory allocation churn in the pilot loop!
2. **Apply the Minimal, Clean Fix (`v2.6c`) & Rebuild:**
   - Fix the exact root cause cleanly without altering the mathematical algorithm (`B in ker(W^T)`, `||W^T B||_F <= 1e-6`, certified readout invariance!).
   - Rebuild `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` (`0` warnings) and verify `--self-test-v2` passes 100% (including all checkpoint/resume hooks).
3. **Verify Equal-Time 30s Contention-Free Pilot (`v2.6c`):**
   - Run the clean 30s equal-time pilot (`v2.5_ref`, `v2.6c_full`, `v2.6c_no_orth`, `ar_ref`) under `host_resource_guard.py` (storing ckpts/JSONs under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/w28/`).
   - Confirm whether `v2.6c_full` clears the **`>= 18,000 sites/s`** idle gate AND compare equal-time `G2` mixture BPB, `G4` W4 BPB, `G3` invalid, `G6` MSE, `G5` certified acc/flips, `||W^T B||_F`, and `Eq. 10 R_ret` head-to-head against `v2.5_ref`, `v2.6c_no_orth`, and `ar_ref`!
4. **Emit ALL 3 W28 Deliverables (`em=0 en=0`):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W28_LPI239_TIDEPOOL_V26C_PILOT_FIX.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W28_TIDEPOOL_V26C.md` (with T1-T4 certificate proving the exact root cause of the W26/W27 6.6x-9.2x pilot collapse!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W28_LPI239_TIDEPOOL_V26C.md` (`<=25` lines: `GO_TO_220S_STAGE3B` or `HOLD`, exact root cause in 1 line, frozen binary SHA match, `self-test-v2`, 30s pilot `sites/s`, `G2`/`G4` BPB, `Eq. 10 R_ret`, `G3`/`G5`/`G6`, `||W^T B||_F`, `WEIGHTS=0`, SHA-256s, `em=0 en=0`).
