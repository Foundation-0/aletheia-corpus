# W31 (`devin` Parallel Track): Clean Single-Factor Tidepool v2.6d Staging & `v25.fd.ngram4` Replay (`LPI-239`)

## Strict Constraints & Hygiene
- **DO NOT touch or modify `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` or its binaries** (`v2.6c` SHA `01acba059cf8...` and frozen `v2.5_ref` SHA `4ac8a52eed00...` stay 100% immutable!).
- **DO NOT run multi-minute CPU training benchmarks** (`@definition-root` is running Lean concurrently on CPU; compile + `<5s` unit self-test + 10-step smoke check ONLY!).
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`)**, **WEIGHTS=0** inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
- **ZERO em/en dashes (`U+2014`/`U+2013`)** in all markdown reports, receipts, and comments.

## Exact Mission (Building on W29 + W30 `SOP-25` Diagnosis)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W30_SOP25_TIDEPOOL_V26C_REVERSAL.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W30_TIDEPOOL_V26C_REVERSAL.md`.

1. **Create Isolated Build Copy:** Copy `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/{Makefile,src}` into `/tmp/tidepool_v26d_stage/` (outside `expedition/` so `WEIGHTS=0` guard is satisfied cleanly!).
2. **Reproduce & Diagnose `v25.fd.ngram4` Flake Deterministically:**
   - Inspect `src/self_test_v2.hpp:695-718` and run `--self-test-v2` (or targeted `v25.fd.ngram4` check) 5x with full logging of finite-difference vs analytic gradient values, tolerance margin, and any uninitialized memory / thread race / precision edge.
   - If a genuine deterministic bug (not a blind tolerance bump!) exists, fix it cleanly in `/tmp/tidepool_v26d_stage/src/`.
3. **Implement Clean Single-Factor `v2.6d` Ablation Mode (Zero Confounds!):**
   - Add a clean `--v26d-clean` mode (or labeled arm config) where ALL THREE arms share the **EXACT same base architecture and optimizer** as `v2.5_ref` (`TwinHead ON`, full n-gram step, `OBD OFF`, identical LR/warmup/EMA/seed/data stream!):
     - `v25_clean`: baseline (`TwinHead ON`, full n-gram, `OBD OFF`, `B OFF`, `64`-col readout)
     - `v26d_orth`: **identical** + trainable orthogonal bypass `B = N C in ker(W^T)` (`||W^T B||_F <= 1e-6`, rank `r_B = 8` or `16` configurable, keeping AVX-512 `g_use_simd = true` and optimizing per-site `B` matmul where clean & exact!)
     - `v26d_rand_null`: **identical** + **frozen random orthogonal `B_rand in ker(W^T)`** of identical rank `r_B`, so `Eq. 10 R_ret` reports **true excess gradient retention above matched subspace dimension (`64 + r_B` vs `64 + r_B`)**!
   - Support matched-update checkpoints (`e.g. 2,000` and `6,000` steps) in addition to equal-wall-clock slices so representation gain and compute cost are cleanly separated!
4. **Compile & Smoke-Verify (`<15s` CPU total!):**
   - Build `/tmp/tidepool_v26d_stage/tidepool_v26d` with `0` warnings.
   - Run `--self-test-v2` (confirm `100% PASS` across 3 consecutive runs, including new `v26d` orthogonality + matched-null unit checks!) and a tiny `16`-step smoke test verifying `||W^T B||_F <= 1e-6`, `||W^T B_rand||_F <= 1e-6`, `g_use_simd = true`, and matched-dimension `R_ret` reporting.
   - Generate a clean unified diff `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/tidepool_v26d_clean.patch`.

## Required Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`)
1. `tidepool_v26d_clean.patch` (clean unified diff vs `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src`)
2. `REPORT_W31_DEVIN_TIDEPOOL_V26D_STAGING.md` (exact `v25.fd.ngram4` finding, `v2.6d` design, 16-step smoke numbers, build/test logs, ready-to-run 220s/arm command for when CPU is idle)
3. `RECEIPT_W31_DEVIN_TIDEPOOL_V26D_STAGING.md` (`<=18L`: build `0W`, 3x self-test PASS, `v25.fd.ngram4` verdict, `||W^T B||_F` & `||W^T B_rand||_F`, patch SHA-256, `[REDACTED_SECRET:unix_home_path]/Projects/tidepool` untouched, `em=0 en=0`).
