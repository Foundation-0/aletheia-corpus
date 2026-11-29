# Track S205 R1 Adversarial Audit Closure (`s205-r1-fixer-cpu`) — CPU-Only

## Mission
Close ALL `3 HIGH` + `9 MEDIUM` findings from `$HOME/Projects/expedition/verification/reports/AUDIT-S205-SILISENSE-CLOCK-R1.md` (`9f70e9f1...`) inside `$HOME/Projects/expedition/track-s205-silisense-clock/`, strictly read-only NVML (`0` host clock mutations, `0` CUDA ctx, `0` PyTorch, `0` Claude, `0` edits to `AUDIT_LOG.md` or upstream repos).

## Required Closures (Read `AUDIT-S205-SILISENSE-CLOCK-R1.md` in Bounded `<=120L` Slices)
1. **Close ALL `3H` & `9M` faithfully (fail-closed telemetry, zero silent `NOMINAL_UNCLAMPED`):**
   - `H1`: Whenever required/optional NVML clock/P-state/throttle getters fail or return unavailable/error, NEVER fall open to `NOMINAL_UNCLAMPED` — emit explicit `TELEMETRY_INCOMPLETE` / `INDETERMINATE` regime and flag missing fields!
   - `H2`: Handle ALL NVML 64-bit `CurrentClocksThrottleReasons` bits (`0x10`, `0x100`, `0x200`, `0x400`, `1<<63`, and ANY unknown/future nonzero bit outside benign `GPU_IDLE`) fail-closed — NEVER mark unrecognized throttle bits as valid/unthrottled!
   - `H3`: Fix `[135, 1900]` with `mask=0` suppressing `P0` clamp detection (detect sub-boost `P0` / sustained clock ceiling anomalies across heterogeneous sample sequences without masking by a single peak sample!).
   - Close ALL `M1..M9` findings documented in `AUDIT-S205-SILISENSE-CLOCK-R1.md` (including `bool == int`, `HiLoHiJitterMeter` edge cases, Xid-79 / UUID normalization, and report/verdict sync).
2. **Add Explicit R5 Must-Fail Regression Tests** for EVERY `H1..H3` and `M1..M9` closure in `test_clock_regime_telemetry.py` and `run_s205_check.py`.
3. **Re-verify:**
   - Live read-only NVML snapshot (strictly `0` CUDA ctx, `0` VRAM touched, `0` clock mutations).
   - `aletheia mutate --max-mutants 0` (high/100% kill rate) + `unittest` all PASS.
   - `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` bit-identical (`rederived == STAGE1_VERDICT.json`, `report == rendered`).
   - `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s205-silisense-clock" --safety-scan --include-host-hygiene` PASS (`0` leaks/CRLF/asserts/findings).
   - Sync `STAGE1_REPORT.md` & `PATCH_READINESS_REPORT.md`.

## Handoff
Keep context `< 300K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`3/3 H + 9/9 M` closed, new R5/mutation counts, `3x -I` SHA-256, `audit-check` PASS, updated SHA-256s) AND call `swarm_wait` in the same final turn!
