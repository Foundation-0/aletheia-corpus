# W31B: Clean Single-Factor Tidepool v2.6d Staging + v25.fd.ngram4 Deterministic Replay

## Hard Rules
- **DO NOT** run any multi-minute or 220s training benchmark in this task.
- **Compiler budget:** `g++ -O3` AVX-512 compilation may take `30-90s`! Do **NOT** kill `make`/`g++` with a 15-second timeout (`timeout 15`). Allow up to `180s` for compilation. Keep **runtime smoke tests** (`--self-test-v2` 3x + 16-step smoke) under `30s` total.
- **DO NOT** modify `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` in place! Copy `Makefile` and `src/` to `/tmp/tidepool_v26d_stage/` and edit/build ONLY inside `/tmp/tidepool_v26d_stage/`.
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`)**, **WEIGHTS=0** inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
- **ZERO em/en dashes (`U+2014`/`U+2013`)** in all markdown reports, receipts, and comments.

## Exact Mission (Building on W29 + W30 SOP-25 Diagnosis)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W30_SOP25_TIDEPOOL_V26C_REVERSAL.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W29_LPI239_TIDEPOOL_V26C_STAGE3B_LOCK.md`.

1. **Isolated Staging Copy:** Refresh `/tmp/tidepool_v26d_stage/` cleanly from `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/{Makefile,src}`.
2. **Reproduce & Diagnose `v25.fd.ngram4` Deterministically:**
   - Inspect `src/self_test_v2.hpp:695-718` and run `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool --self-test-v2` (or targeted build in `/tmp/tidepool_v26d_stage/`) 5 times, plus inspect whether `v25.fd.ngram4` has nondeterministic RNG/OpenMP/uninitialized state vs a deterministic finite-difference / analytic gradient bug.
   - If a genuine bug exists, fix it cleanly in `/tmp/tidepool_v26d_stage/src/` (NEVER a blind tolerance bump!). If 5/5 runs pass deterministically and the W29 one-off failure traces to a specific root cause (e.g., floating-point reduction order / OpenMP threads / uninitialized buffer), document the exact mechanism and fix it.
3. **Implement Clean Single-Factor `v2.6d` Ablation Mode (Zero Confounds!):**
   - Implement a clean `--v26d-clean` mode in `/tmp/tidepool_v26d_stage/src/` where ALL THREE arms share the **EXACT same base architecture and optimizer** as frozen `v2.5_ref` (`TwinHead ON`, full n-gram step, `OBD OFF`):
     - `v25_clean`: baseline (`TwinHead ON`, full n-gram, `OBD OFF`, `B OFF`, `64`-col readout)
     - `v26d_orth`: **identical** + trainable orthogonal bypass `B = N C in ker(W^T)` (`||W^T B||_F <= 1e-6`, configurable rank `r_B = 8` or `16`, keeping AVX-512 fast path)
     - `v26d_rand_null`: **identical** + **frozen random orthogonal `B_rand in ker(W^T)`** (`||W^T B_rand||_F <= 1e-6`) of identical rank `r_B`, so `Eq. 10 R_ret` reports **true excess gradient alignment** over the matched `(64 + r_B)`-dimensional isotropic null (eliminating the `80/64 = 1.25x` inflation confound from W30!).
   - Support matched-step evaluation (`--max-steps` or matched-step checkpoints at `2,000` and `6,000` steps) in addition to equal-wall-clock slices (`--slice-seconds`), so representation gain and per-site compute cost are cleanly decoupled.
4. **Compile & Smoke-Verify (Full Build, `0` Warnings):**
   - Build `/tmp/tidepool_v26d_stage/tidepool_v26d` with `make` (allow full compile time, verify `0` warnings).
   - Run `--self-test-v2` **3 consecutive times** and confirm `100% PASS` on all 3 runs, including new unit checks verifying `||W^T B||_F <= 1e-6`, `||W^T B_rand||_F <= 1e-6`, and matched-dimension `R_ret` reporting.
   - Run a tiny `16`-step smoke test of all 3 arms (`v25_clean`, `v26d_orth`, `v26d_rand_null`) outputting to `/tmp/tidepool_v26d_stage/smoke_out/` (NOT inside `expedition/`!) to verify zero NaNs, clean JSON/metrics, and exact throughput ratio.
   - Generate clean unified diff `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/tidepool_v26d_clean.patch` (`diff -ruN [REDACTED_SECRET:unix_home_path]/Projects/tidepool/src /tmp/tidepool_v26d_stage/src`).
   - Also write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W31_TIDEPOOL_V26D_STAGING.md` applying the T1-T4 false-bedrock sieve cleanly to any surprise (`v25.fd.ngram4`, `B` vs `B_rand` null alignment, and per-site `B` matmul overhead).

## Required Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`)
1. `tidepool_v26d_clean.patch` (full clean unified diff implementing `v2.6d` clean mode + any `v25.fd.ngram4` fix)
2. `REPORT_W31_DEVIN_TIDEPOOL_V26D_STAGING.md` (exact `v25.fd.ngram4` diagnosis, `v2.6d` design, build `0W` log, 3x self-test PASS logs, 16-step smoke numbers for all 3 arms, ready-to-run 220s/arm contention-free command)
3. `SOP27_WHY_PEEL_W31_TIDEPOOL_V26D_STAGING.md` (T1-T4 peel certificate)
4. `RECEIPT_W31_DEVIN_TIDEPOOL_V26D_STAGING.md` (`<=18L`: build `0W`, 3x self-test PASS, `v25.fd.ngram4` verdict, `||W^T B||_F` & `||W^T B_rand||_F`, 16-step smoke sites/s & R_ret, patch SHA-256, `tidepool` untouched SHA-256).
