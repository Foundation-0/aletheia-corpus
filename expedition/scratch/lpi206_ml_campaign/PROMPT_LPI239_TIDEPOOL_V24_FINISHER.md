# Tidepool v2.4 Finisher (Compile, Self-Test, 30s Interleaved Pilot & Report)

## Context
The prior `v2.4` run (`PROMPT_LPI239_TIDEPOOL_V24_PILOT.md`) ALREADY implemented all 11 updated C++20 headers in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` (`config.hpp`, `certificate.hpp`, `model.hpp`, `optimizer.hpp`, `ablation.hpp`, `codecs.hpp`, `diagnostics_v21.hpp`, `checks.hpp`, `experiment.hpp`, `self_test_v2.hpp`, `pressure.hpp`), stopping right before final compile/test/pilot on a final check of `pressure_multiplier` vs `variant.v24` / `Model<double>`.

## Original Spec Reference
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/PROMPT_LPI239_TIDEPOOL_V24_PILOT.md` for all exact acceptance gates (`G1..G6`), `V4-1..V4-5` requirements, and `arXiv:2603.10145v2` Eq. 10 `R_ret` gradient-retention measurement.

## Your Fast Finisher Steps (Do NOT rewrite files from scratch; inspect, fix any compile/logic bug, compile, run, and report!)
1. Inspect the recent `v2.4` edits in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/pressure.hpp`, `model.hpp`, `experiment.hpp`, and `self_test_v2.hpp` (especially the `pressure_multiplier` / `variant.v24` check noted at interrupt). Fix any compile errors or subtle bugs cleanly.
2. Compile `[REDACTED_SECRET:unix_home_path]/Projects/tidepool` (`make -B` or existing `Makefile` target with AVX-512 flags) cleanly with zero warnings/errors.
3. Run the full `v2.4` self-test suite + W4 parity checks + micro-benchmarks (`pressure.hpp` AVX-512 speedup and `certificate.hpp` SIMD cert overhead `C` ms).
4. Run the controlled 30s/arm interleaved `v2.4` pilot wrapped under `host_resource_guard.py` (check `MemAvailable >= 12 GiB`; record host `loadavg` before/after) AND compute the `arXiv:2603.10145v2` Eq. 10 `R_ret` gradient-retention fraction on the fixed `GF(16)` readout vs unconstrained readout.
5. Verify any Python post-check scripts under 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts). Keep `WEIGHTS=0` in `expedition/` and `tidepool/`.
6. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W24_LPI239_TIDEPOOL_V24_PILOT.md` (ZERO em dashes `\u2014`, exact numbers for `G1..G6`, AVX-512 pressure speedup, cert `C` ms, `R_ret`, and explicit verdict: `GO_TO_220S`, `GO_SPEED_CERT_G2_STRUCTURAL_PIVOT`, or `NO_GO_WITH_NEXT_PEEL`).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_TIDEPOOL_V24_PILOT.md` (`<=20L`, ZERO em dashes `\u2014`, exact gate table, verdict, report SHA-256, host loadavg, and next recommended action).
