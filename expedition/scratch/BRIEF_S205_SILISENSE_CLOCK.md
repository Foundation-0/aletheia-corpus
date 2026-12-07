# Track S205 (`EXP-Q102b` + `P242c` Jitter Meter) — Strictly Read-Only `SiliSense` & `host_resource_guard` Clock/Throttle Telemetry (CPU-Only)

## Mission
Execute the `#4` CPU-lane Wave-23 telemetry upgrade (`EXP-Q102b`, Smith `5.9400`) in `$HOME/Projects/expedition/track-s205-silisense-clock/` unifying:
- `P244b` (`kuraneko1/nvidia-idle-clock` + `sasha0552/nvidia-pstated` — read `$HOME/Projects/expedition/scratch/PORTALS_P244_DEMOLAB_NVCLOCK.md` `<=120L` slices),
- `P242c` (`FBR-RAM-Downloader` `36-bit` `hi-lo-hi` `<=50 us` jitter-filtered monotonicity/timing meter + `NO_READ` safety — read `$HOME/Projects/expedition/scratch/PORTALS_P242_SILICON_MOE.md` lines 65–132),
- Read-only inspection of `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py` and `$HOME/Projects/expedition/publish/` (`silisense` repo copy if present, or local `silisense` files — DO NOT mutate live plugin scripts or upstream repos yet; stage cleanly in `track-s205-silisense-clock/` for external audit first!).
- **HARD RULES:** **STRICTLY READ-ONLY NVML / TELEMETRY — ZERO host GPU clock mutations, ZERO `nvidia-smi -lgc`, ZERO `sudo`, ZERO GPU compute allocations, ZERO PyTorch, ZERO Claude!** Pure Python stdlib (`ctypes` read-only NVML queries + deterministic mock/offline unit suite + live read-only 1-second RTX 3080 probe that NEVER allocates CUDA context or changes clocks!).

## Exact Scope (`track-s205-silisense-clock/`)
1. `clock_regime_telemetry.py` (pure stdlib + optional read-only `libnvidia-ml.so.1` via `ctypes`):
   - Extends `NvmlSample` schema with `pstate` (`nvmlDeviceGetPerformanceState`), `graphics_clock_mhz`, `mem_clock_mhz`, `max_sm_clock_mhz`, `throttle_reasons_mask` (64-bit `nvmlDeviceGetCurrentClocksThrottleReasons`), and decoded `throttle_reasons_names` (distinguishing `SW_POWER_CAP`, `HW_THERMAL_SLOWDOWN`, `APPLICATIONS_CLOCKS_SETTING`, `GPU_IDLE`, `SYNC_BOOST`, etc.).
   - Implements `classify_benchmark_clock_regime(samples)`: mathematically separates genuine silicon energy efficiency from dynamic boost collapse, thermal throttling, or hidden external `-lgc` clamps (directly implementing the `P244b` `P0`-hides-`-lgc` detection via `graphics_clock_mhz < max_sm_clock_mhz` while `pstate == 0` and `APPLICATIONS_CLOCKS_SETTING` / sustained sub-boost ceiling!).
   - Implements `probe_gpu_clock_stability(settle_s=0.3)` (`SETTLE_S=0.3s` pre/post stability check + `UUID`/`pci.bus_id` Xid-79 fallback + `10#` decimal normalization).
   - Implements `HiLoHiJitterMeter` (`P242c` bridge): monotonic `clock_gettime` / `perf_counter_ns` bracketed `hi-lo-hi` sample acceptance (`<= 50 us` jitter filter rejecting OS preemption spikes from high-rate telemetry loops).
2. `test_clock_regime_telemetry.py` + `run_s205_check.py`:
   - Full R1–R5 test suite with **explicit R5 must-fail adversarial controls**: (a) synthetic `P0 + hidden -lgc clamp` -> MUST flag `EXTERNAL_CLOCK_CLAMP`, (b) synthetic `HW_THERMAL_SLOWDOWN` -> MUST flag `THERMAL_THROTTLED`, (c) synthetic `>50 us` preempted jitter spike -> MUST be rejected by `HiLoHiJitterMeter`, (d) simulated Xid-79 missing index -> MUST fall back cleanly to `pci.bus_id`/`UUID` or fail closed, (e) clean unthrottled run -> MUST classify `NOMINAL_UNCLAMPED`.
   - Live read-only NVML smoke snapshot on the host GPU (strictly `ctypes` read-only, `0` CUDA context, `0` VRAM touched, saved as `live_nvml_snapshot.json`!).
   - Offline `--check` verifying `rederived == STAGE1_VERDICT.json`, `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical stdout/verdict SHA-256!

## Verification & Handoff
- Write `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `PATCH_READINESS_REPORT.md` (exact diff plan for `Moissanite-Labs/silisense` & `host_resource_guard.py`, `N0/N1/N2`, oracle class `sampled`/`anchor`).
- Verify `aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` PASS (`0` leaks, `0` bare asserts, `0` CRLF).
- Post a `<= 12`-line `@coordinator [done]` summary with verdict, live read-only NVML P-state/clock/throttle readout, R5 must-fail counts, `3x -I` & `audit-check` PASS, and SHA-256s, AND call `swarm_wait` in the same final turn!
