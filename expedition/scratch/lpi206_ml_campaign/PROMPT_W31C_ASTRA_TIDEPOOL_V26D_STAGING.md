# W31C: Clean Single-Factor Tidepool v2.6d Staging (Non-Aliasing TwinHead + Orthogonal Bypass B & Matched-Null B_rand)

## Critical Architectural Finding Already Isolated by W31B
- Original `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool --self-test-v2` passed **5/5 consecutive runs (279 checks each)** cleanly with `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=4`.
- **CRITICAL DISCOVERY:** In `v2.6c`, `v26_c_index` aliased the orthogonal bypass coefficients `C` into `V25_OFF_E0` (the `TwinHead` parameter slice!), which is why `v2.6c` disabled `TwinHead`.
- **YOUR CLEAN DESIGN:** Give the `v2.6d` orthogonal bypass coefficients `C` (and frozen `B_rand` / `C_rand`) their **OWN dedicated, non-overlapping storage** (e.g., separate struct fields or appended parameter slice AFTER `V25_NPARAMS`, with zero aliasing of `V25_OFF_E0` or any `TwinHead` / `v2.5` parameters!) so `v25_clean`, `v26d_orth`, and `v26d_rand_null` share the **EXACT same `v2.5_ref` base architecture & optimizer (`TwinHead ON`, full n-gram step, `OBD OFF`)**!

## Hard Rules
- **DO NOT** run any multi-minute or 220s training benchmark in this task.
- **Compiler budget:** Allow full `g++ -O3` AVX-512 compilation time (`<=180s`, NEVER wrap `make` in a 15s timeout). Keep runtime verification (`--self-test-v2` 3x + 16-step 3-arm smoke) fast (`<30s` total).
- **DO NOT** modify `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` in place! Refresh `/tmp/tidepool_v26d_stage/` cleanly from `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/{Makefile,src}` and edit/build ONLY inside `/tmp/tidepool_v26d_stage/`.
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`)**, **WEIGHTS=0** inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
- **ZERO em/en dashes (`U+2014`/`U+2013`)** in all markdown reports, receipts, and code comments.

## Exact Mission
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W30_SOP25_TIDEPOOL_V26C_REVERSAL.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W29_LPI239_TIDEPOOL_V26C_STAGE3B_LOCK.md`.

1. **Isolated Staging Tree:** Copy `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/{Makefile,src}` cleanly into `/tmp/tidepool_v26d_stage/`.
2. **Audit `v25.fd.ngram4` (`src/self_test_v2.hpp:695-718`):** Inspect why a rare one-off failure occurred once on W29 while 5/5 passed on W31B (check RNG seeding, OpenMP reduction nondeterminism, or finite-difference sensitivity at `h = 1e-5`). Fix only if a genuine deterministic bug or unseeded state exists (NEVER a blind tolerance bump).
3. **Implement Clean Single-Factor `v2.6d` Mode (`--v26d-clean`):**
   - Zero aliasing with `V25_OFF_E0`! Keep `TwinHead ON`, full n-gram step (`alpha = 1.0`, NOT `0.5`), `OBD OFF` across ALL THREE arms:
     - `v25_clean`: exact `v2.5_ref` baseline (`B OFF`, `64`-col readout)
     - `v26d_orth`: **identical `v2.5_ref`** + trainable orthogonal bypass `B = N C in ker(W^T)` (`||W^T B||_F <= 1e-6`, configurable rank `r_B`, default `16`, keeping AVX-512 fast path)
     - `v26d_rand_null`: **identical `v2.5_ref`** + **frozen random orthogonal `B_rand in ker(W^T)`** (`||W^T B_rand||_F <= 1e-6`, identical rank `r_B`), so `Eq. 10 R_ret` reports **true excess gradient alignment** over the matched `(64 + r_B)`-dimensional isotropic null (eliminating the `80/64 = 1.25x` inflation confound from W30!).
   - Also report both:
     - `R_ret_raw` on the full `(64 + r_B)` subspace AND `R_ret_excess = R_ret_orth - R_ret_rand_null` (matched dimension!).
     - Support both equal-wall-clock slices (`--slice-seconds`) and matched-step stop/eval (`--max-steps` or checkpoints at `2000` and `6000` steps) so representation gain and per-site compute cost are cleanly decoupled.
4. **Full Build (`0` Warnings), 3x Self-Test PASS, & 16-Step Smoke:**
   - Build `/tmp/tidepool_v26d_stage/tidepool_v26d` with `0` compiler warnings.
   - Add unit tests in `--self-test-v2` verifying:
     (a) zero parameter aliasing between `TwinHead` (`V25_OFF_E0`) and `v26d` bypass `C` (finite-difference gradient check passes with both `TwinHead` and `B` active!),
     (b) `||W^T B||_F <= 1e-6` and `||W^T B_rand||_F <= 1e-6`,
     (c) matched-dimension `R_ret` reporting on `v26d_orth` vs `v26d_rand_null`.
   - Run `/tmp/tidepool_v26d_stage/tidepool_v26d --self-test-v2` **3 consecutive times** and verify `100% PASS` on all 3 runs.
   - Run a fast `16`-step smoke test across all 3 arms (`v25_clean`, `v26d_orth`, `v26d_rand_null`) outputting to `/tmp/tidepool_v26d_stage/smoke_out/` (NEVER inside `expedition/`!), verifying zero NaNs, exact throughput (`sites/s`), `R_ret`, and `||W^T B||_F`.
   - Generate clean unified diff `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/tidepool_v26d_clean.patch` (`diff -ruN [REDACTED_SECRET:unix_home_path]/Projects/tidepool/src /tmp/tidepool_v26d_stage/src`).
   - Verify `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` SHA-256 is unchanged (`01acba059cf8...`).

## Required Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`)
1. `tidepool_v26d_clean.patch` (complete clean unified diff implementing `v2.6d` clean mode with zero `V25_OFF_E0` aliasing)
2. `REPORT_W31C_ASTRA_TIDEPOOL_V26D_STAGING.md` (exact architecture & non-aliasing layout, `v25.fd.ngram4` audit, build `0W` log, 3x self-test PASS + new unit test results, 16-step 3-arm smoke table, exact ready-to-run 220s/arm contention-free command)
3. `SOP27_WHY_PEEL_W31_TIDEPOOL_V26D_STAGING.md` (updated T1-T4 peel certificate covering the `V25_OFF_E0` aliasing discovery, `v25.fd.ngram4`, and matched-dimension `B_rand` null)
4. `RECEIPT_W31C_ASTRA_TIDEPOOL_V26D_STAGING.md` (`<=18L`: build `0W`, 3x self-test PASS count, `TwinHead+B` FD grad check PASS, `||W^T B||_F` & `||W^T B_rand||_F`, 16-step smoke `sites/s` & `R_ret`, patch SHA-256, `tidepool` untouched SHA-256).
