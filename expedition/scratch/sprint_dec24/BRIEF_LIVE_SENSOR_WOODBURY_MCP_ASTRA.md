# Live Machine Sensors x Woodbury-Schur (`SchurEig`) x Hardware-MCP Context Prototype (`LPI-324`)

## Raz's Goal
Build and experimentally test a **live, real-sensor prototype on THIS Linux machine** combining:
1. This machine's real hardware sensors (read-only: NVML `nvidia-smi` power/temp/SM clock/mem clock/util/VRAM/throttle, `/sys/class/thermal`, `/sys/class/hwmon`, `/sys/class/powercap/intel-rapl` if readable, `/proc/pressure/{cpu,memory,io}`, `/proc/meminfo`, and `CLOCK_MONOTONIC_RAW` micro-probe timing — ZERO privileged writes, ZERO system config edits!).
2. The **Woodbury-Schur determinant product rule (`SchurEig`)** for optimal next-sensor selection (`1 + a^T Sigma a / s`) AND exact $O(p^2)$ online state updates — paired with the **Direction-5 minimax guard (`SEIG-5`)** for worst-case thermal/VRAM/power spikes where `det`-volume alone fails (Part A T4c!).
3. A **Hardware-MCP Context Controller** that uses the live inferred physical state (thermal/power headroom, L1/L2/SRAM/VRAM cache regime, memory-bus pressure) to actively select the execution path & tile/rank budget for a real local micro-benchmark (e.g., frozen ternary/2-bit bulk + active rank-`r` residual across working-set sizes spanning the L1d `48 KiB`, L2, LLC, and optional CUDA `sm_86` `99 KiB` shared-memory boundaries — remember `HWI-473.1`!).

## Strict Host & Verification Rules
- Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/live_sensor_woodbury_mcp/`.
- **Host safety (`K-06`):** Keep memory `< 2 GiB`. If running any CUDA/PyTorch check, use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` wrapped in `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 180` AND verify `memory_allocated() == 0` / GPU `< 50 MiB` on exit! Keep the core `sensor_woodbury_mcp.py` verifier **pure stdlib Python** (`CUDA_VISIBLE_DEVICES=""`) so it replays identically in 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts)!
- **Zero fake telemetry:** Clearly distinguish **real measured sensor traces collected from THIS host** (save raw timestamped trace JSON with SHA-256!) from offline replay of that saved trace for deterministic 3-mode R4 verification!

## Deliverables inside `scratch/sprint_dec24/live_sensor_woodbury_mcp/`
1. **`probe_host_sensors.py`**: Safely enumerates all live readable sensors on this machine, measures each sensor's actual **read latency (us)** and **idle vs loaded variance** across a short controlled CPU/GPU workload sweep (spanning L1d/L2/L3/DRAM + optional short GPU matmul/ternary-tile pulse), and saves `host_sensor_trace.json`.
2. **`sensor_woodbury_mcp.py`**:
   - Implements exact **Woodbury-Schur (`SchurEig`)** sequential sensor selection & rank-1 state downdate + **`SEIG-5` minimax safety guard** + **Hardware-MCP Context Controller** (maps inferred latent state `theta_hat` -> active context config `(tile_size, active_rank_r, cache_tier, polling_cadence)`).
   - Evaluates on the REAL recorded `host_sensor_trace.json` (train/cal split vs held-out out-of-sample windows) against **4 matched baselines/nulls**:
     1. `static_blind` (fixed default tile/rank, zero sensor adaptation),
     2. `random_poll` (same sensor-latency budget, random sensor order),
     3. `all_sensors_poll` (polls every sensor every step — measures the **polling overhead tax**!),
     4. `shuffled_sensor_null` (permuted readings breaking physical correlation — must NOT falsely beat `static_blind`!).
   - Also tests **`>= 6` planted faults** (1. `SEIG-4` 10,000x noise underestimate on fixed sensor list; 2. `T4a` collinear zero-noise sensor; 3. `T4c` `det` vs `lambda_max` thermal-spike trap showing `SEIG-5` catches what pure `det` misses; 4. stale/frozen sensor stuck-at fault; 5. batch vs sequential Woodbury mismatch injection; 6. shuffled-null gate failure check).
   - Must pass all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout SHA-256 on replay of `host_sensor_trace.json`.
3. **`LIVE_SENSOR_WOODBURY_MCP_REPORT.md`** (`<=90` lines, zero em dashes, zero hype):
   - **Plain-English Intuition (<=12L):** What sensors on this exact laptop actually carry useful signal, how much polling them costs, and where Woodbury-Schur + Hardware-MCP genuinely helps vs where it is overkill.
   - **Real Host Sensor Atlas Table:** Sensor path/source, real read latency (us), idle noise std, load sensitivity, cost-normalized EIG rank.
   - **Out-of-Sample Benchmark Table:** `woodbury_mcp` (+ `SEIG-5`) vs `static_blind`, `random_poll`, `all_sensors_poll`, `shuffled_null` on held-out prediction RMSE, spike-detection recall, polling overhead (%), and measured workload latency / energy-delay product (EDP).
   - **Honest Verdict (`PASS` / `PARTIAL` / `FAIL`) & Kill Gates:** Call out honestly if sensor polling latency (e.g. `nvidia-smi` subprocess ~15–40 ms vs `/sys` sysfs ~50 us vs `libnvidia-ml.so` ctypes ~100 us!) is a real T1/T2 wall — and test `ctypes` direct `libnvidia-ml.so` vs `nvidia-smi` subprocess if `libnvidia-ml.so` is present!
