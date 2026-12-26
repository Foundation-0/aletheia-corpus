# Brief: LPI-324b + LPI-325b — Live RTX 3080 (`sm_86`) GPU Passive-Bulk + Active Hardware-MCP + Async Zero-Wait Telemetry Prototype

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp`

## Context & Verified Prior Findings
- `LPI-324` (`scratch/sprint_dec24/live_sensor_woodbury_mcp/SOP27_WHY_PEEL_LIVE_SENSOR_MCP.md`) proved why synchronous OS polling (`1,040 us`) lost on short `3.3 ms` CPU jobs (`48 us` win -> `32.0%` tax), and derived two exact unlocks: (1) moving host telemetry to an **asynchronous 20 Hz (`50 ms`) lock-free / shared-memory background loop** cuts hot-path read tax from `32.0%` to **`< 0.1%`** (`N* = 1`), and (2) on real **RTX 3080 (`sm_86`) GPU workloads** (`20-200 ms` steps with real power/thermal/VRAM regimes), direct `ctypes` NVML (`130.9 us`, `188x` faster than `nvidia-smi`) + async telemetry delivers large net wall-clock and energy gains.
- `LPI-325` (`scratch/sprint_dec24/ankhdjet_mcp_prototype/ANKHDJET_PORTAL_AND_MCP_REPORT.md`, now `9/9` faults PASS, `8.88e-16` RoPE drift) verified the Passive Ternary Bulk (`Ankhdjet` 2-bit/ternary) + Active Tile-Gated Mask (`<=21.9%` active) + Rank-8 Residual + True `U(1)`-Invariant Paired-RoPE Hermitian XOR Gate (`verify_paired_rope_hermitian.py`: `hermitian_group8_64_rope`, `100%` live `8x8` XOR with RoPE ON).

## Strict Host & GPU Safety Discipline (NON-NEGOTIABLE)
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for ALL PyTorch/CUDA runs (`0` `/usr/bin/python3`).
- Wrap EVERY GPU execution with `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300 -- ...`.
- Initialize `cuda:0` before `reset_peak_memory_stats`, keep peak VRAM `< 4.0 GiB` (well inside 8 GiB RTX 3080 Laptop), stop immediately if GPU temperature `>= 82 C` or throttle indicates hardware fault, release CUDA cache before exit so `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB`.
- Keep GPU execution tight (1-pass measurement budget, `< 90 s` total GPU time, save complete raw JSON trace with SHA-256 provenance so offline replay runs 100% CPU-only!).

## Deliverables
1. **`async_telemetry_daemon.py`**:
   - Real asynchronous `20 Hz` (`50 ms`) background thread/process reading direct `ctypes` NVML (`libnvidia-ml.so.1`: GPU temp °C, GPU power W, VRAM MiB, SM/Mem MHz, throttle bitmask) + `/sys/class/powercap/intel-rapl-mmio:0/energy_uj` + `hwmon` CPU temp into an atomic snapshot / shared-memory ring buffer.
   - Runs `SEIG-5` minimax safety guard + Woodbury-Schur state update **off the critical path** so the GPU inference loop reads a single precomputed steering decision (`tile_budget`, `active_rank`, `precision_mode`) in **`< 5 us`** (`< 0.1%` hot-path tax)!
2. **`sm86_passive_mcp_bench.py`**:
   - Real RTX 3080 (`sm_86`) GPU benchmark using PyTorch (and Triton/CUDA if clean & fast, or packed `uint8` 2-bit ternary bulk decoded in tiles + sparse tile gather + FP16/FP32 rank-8 residual + **`hermitian_group8_64_rope` U(1)-invariant Paired-RoPE XOR gate**).
   - Measure realistic transformer-scale hidden dimensions (`d = 4096`, `K = 64` tiles, active tile fraction `14/64 = 21.875%`, rank `r = 8`, batch sizes `1, 8, 32`) on LIVE RTX 3080 silicon comparing **5 policies**:
     1. `dense_fp16_blind` (full dense FP16 matmul, no context gating)
     2. `ungated_ternary_bulk` (full passive ternary bulk unpacked, no tile mask)
     3. `async_hardware_mcp` (our Passive Ternary Bulk + `14/64` active-tile gating + rank-8 residual + true `U(1)` Paired-RoPE Hermitian gate + async `20 Hz` `SEIG-5` telemetry steering)
     4. `sync_nvidia_smi_poll` (control proving naive sync subprocess telemetry tax)
     5. `shuffled_telemetry_null` (matched-budget control with permuted telemetry / random tile mask)
   - Measure real CUDA Event wall latency (`ms`), real NVML average power (`nvml_avg_power_w`), real energy per token/step (`energy_j_per_step`, `EDP`), peak VRAM (`MiB`), hot-path telemetry overhead (`us` and `%` of step time), live `4x4`/`8x8` XOR accuracy WITH RoPE ON (`t=4095` & `t=1_000_000`) on GPU tensors, and save full raw trace (`gpu_live_trace.json`) with SHA-256!
   - Be 100% HONEST: if Python/PyTorch unpack overhead for 2-bit ternary on `sm_86` is slower than `cuBLAS` FP16 dense GEMM unless fused into a custom Triton/CUDA kernel, MEASURE BOTH honestly (write a fast Triton or CUDA C++ `load_inline` fused 2-bit tile kernel if Triton/nvcc is available on this machine — check `triton` and `nvcc` first — and report exact measured numbers without hiding any overhead!).
3. **`verify_gpu_async_mcp_offline.py`** (pure stdlib CPU-only offline oracle, `CUDA_VISIBLE_DEVICES=""`):
   - Replays `gpu_live_trace.json` deterministically, checks `>= 8` planted faults (e.g., RoPE rotation invariance break `F01`, additive-only XOR wall `F02`, stale async ring buffer `F03`, `SEIG-5` thermal/VRAM spike bypass `F04`, tile-cap breach `F05`, shuffled-null failure `F06`, rank-16 SRAM spill `F07`, ternary unpack bit-flip `F08`).
   - Passes 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts, empty stderr, byte-identical stdout SHA-256).
4. **`GPU_ASYNC_HARDWARE_MCP_REPORT.md`** (`<= 65L`, plain-English first, `0` em dashes, `0` `/home/` paths, honest PASS/PARTIAL/FAIL verdict, exact measured GPU numbers, NVML energy disclaimer, and SHA-256 receipts).
