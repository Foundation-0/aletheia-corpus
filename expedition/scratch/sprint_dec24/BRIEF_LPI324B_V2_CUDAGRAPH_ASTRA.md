# Brief: LPI-324b/325b V2 — Fused CUDA-Graph RTX 3080 (`sm_86`) Passive-Bulk + Active Hardware-MCP Strike

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp`

## Preregistered Hypothesis (from `SOP27_WHY_PEEL_GPU_ASYNC_MCP.md`, sha256 `3bc5e1a8c745`)
In V1 (`GPU_ASYNC_HARDWARE_MCP_REPORT.md`), `MCP Triton` (`14/64 = 21.875%` tiles, `37.75 MB` traffic vs `134.2 MB` `Full Triton`) ran `2.16x` slower (`3.702 ms` vs `1.712 ms`) ONLY because of `T1` CPython launch starvation (`242` eager ops/step = `~3.27 ms` = `89%` dispatch gap, starving the RTX 3080 to `10.3 GB/s` = `3.6%` of `cuBLAS` bandwidth!). In addition, `SEIG-5` never switched regimes (`0/858`) because `async_telemetry_daemon.py` normalized GPU power to `180 W` (laptop RTX 3080 peaks at `80 W`) and `bench` paused at `75 C` making `79 C` unreachable.

**Preregistered V2 Targets (Eliminating the 3 `T1` Bugs):**
1. **Kill `242 -> 1` host launches + `7 -> 1` kernels/layer:**
   - Pre-allocate static buffers and capture the entire 32-layer stack (plus `Dense cuBLAS` and `Full Triton` controls under identical CUDA Graph capture for a 100% fair comparison!) in **`torch.cuda.CUDAGraph`** (one graph per discrete regime `(tile_budget, active_rank)`, e.g., `(14, 8)` normal and `(10, 4)` thermal-throttled!).
   - Fuse the active-tile ternary gather/decode/dot **AND** the rank-`r` residual update (or minimize to `<=2` fused Triton kernels/layer with zero temporary allocations and `FP32` Hermitian routing — zero `FP64` complex ops!), and tune `num_warps=4` (or `autotune`/explicit `B>=16` config) so `B=32` maintains high SM occupancy.
   - **Exact Preregistered Wall-Time Target:**
     - `B = 1`: **`0.50 – 0.65 ms`** (`>5x` faster than `cuBLAS` FP16, `>2.5x` faster than `Full Triton`!)
     - `B = 8`: **`0.52 – 0.67 ms`** (`>5x` faster than `cuBLAS` FP16, `>2.5x` faster than `Full Triton`!)
     - `B = 32`: **`0.86 – 1.01 ms`** (`>3x` faster than `cuBLAS` FP16, `>3x` faster than `Full Triton`!)
2. **Eliminate Window-Order / Thermal Confounds:**
   - Run **interleaved short ABAB blocks** (e.g., `4` paired blocks x `300 ms` per policy) instead of single sequential `1 s` windows so thermal drift cancels across `Dense cuBLAS (graphed)`, `Full Triton (graphed)`, `Async MCP V2 (graphed)`, and `Shuffled Null V2 (graphed)`.
3. **Fix Laptop RTX 3080 `SEIG-5` Calibration + Verify Live Adaptive Regime Switching:**
   - Calibrate `async_telemetry_daemon_v2.py` to THIS laptop's actual physical envelope (`80 W` GPU power norm, `72 C` soft thermal regime threshold / `78 C` hard pause, `7.7 GiB` VRAM), so `SEIG-5` genuinely switches between `(14, 8)` full-context graph and `(10, 4)` cool-down graph under real GPU load (log exact regime transitions `count > 0` AND verify offline with deterministic synthetic-step injection if thermal inertia stays below `72 C` during the `<60 s` run — be 100% honest about natural vs injected transitions!).
   - Keep hot-path async read tax `< 0.1%` (using a lock-free/pre-packed integer snapshot read per graph replay!).
4. **Preserve Exact Numerical & XOR Correctness:**
   - Verify all 32-layer fused V2 outputs against FP32 reference (`rel L2 < 1e-3`).
   - Verify live GPU `hermitian_group8_64_rope` `4x4` and `8x8` XOR (`160/160`, `100.00%`) at `t = 4,095` and `t = 1,000,000` with RoPE ON (`drift <= 1e-14`, using FP32/FP64 verified accuracy).

## Strict Host & GPU Safety Discipline (NON-NEGOTIABLE)
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
- Wrap EVERY GPU execution with `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300 -- ...`.
- Keep GPU execution `< 60 s`, peak VRAM `< 4.0 GiB`, pause if GPU `>= 78 C`, release all CUDA Graphs & tensors before exit (`torch.cuda.memory_allocated() == 0`, post-exit `nvidia-smi < 50 MiB`).

## Verification & Deliverables
1. `sm86_passive_mcp_v2_cudagraph.py` + `gpu_live_trace_v2.json` (with SHA-256).
2. `verify_gpu_async_mcp_v2_offline.py` (pure stdlib CPU-only, `CUDA_VISIBLE_DEVICES=""`, `>=10` planted faults, 3-mode R4 `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical stdout, 0 bare asserts, empty stderr).
3. `GPU_ASYNC_HARDWARE_MCP_V2_REPORT.md` (`<= 65L`, plain-English first, `0` em dashes, `0` `/home/` paths, exact side-by-side table comparing V1 vs V2 across `Dense cuBLAS (graphed)`, `Full Triton (graphed)`, `Async MCP V2 (graphed)`, and `Null V2 (graphed)` on `Wall ms`, `Event ms`, `Board W`, `J/step`, `EDP`, `GB/s`, `Read us`, `Tax %`, plus NVML disclaimer and honest PASS/PARTIAL/FAIL verdict against preregistered targets!).
