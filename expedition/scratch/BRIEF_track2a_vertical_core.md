# Worker Brief: `track2a-vertical-core` — Track 2A Anti-Conway Fused C11/CUDA Vertical Engine + 3-Pass Cold/Warm/Soaked Laptop-8GB Telemetry

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
Follow **The Aletheia Method** (`Laws 1-5`, `SOP-11b`, `SOP-12`, `SOP-20`, `SOP-22b`, `K-06` Single-Loader Guard, **`H4` STRICT ZERO CLAUDE**, `WEIGHTS=0` in git repos, **DO NOT touch `siliqwen/` checkout** while `council-b2pro-r2` audits `siliqwen#5`!).

## Mission (Anti-Conway Vertical Co-Design FIRST — `#6456` + Reddit 8GB Cold/Warm/Soaked Diagnostic)
Build a clean, cohesive, un-compartmentalized standalone vertical engine repository at **`$HOME/Projects/expedition/repos/sili-vertical/`** (zero artificial SiliStack layer tax; ready to promote to `Moissanite-Labs` per `SOP-14`/`SOP-11b`) that fuses ALL surviving Track 2A primitives into ONE high-speed C11/CUDA + Lean-verified vertical architecture:

## 0. Mandatory `SOP-12` Preregistration First
- Append **`EXP-TRACK2A-SILI-VERTICAL-C11CUDA`** (incorporating the Reddit 8GB laptop 3-pass Cold-vs-Warm-vs-Soaked `majflt`/clock/power/TTFT/tok-s telemetry protocol + exact parity/speedup kill gates) to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and timestamped Preregistration Amendment + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.

## 1. Core Vertical Architecture (`$HOME/Projects/expedition/repos/sili-vertical/`)
Inspect `siliqwen` `.slqw v4` binary layout & `E8`/`D4_SHIFT256`/`GL(128)`/`packed_q5` formats READ-ONLY (`rg -n` + `<=120L` slices — NEVER modify `siliqwen/`!). Build in `repos/sili-vertical/`:
1. **Native C11 AVX2 + CUDA (`sm_86`) Fused Quantized Kernels (`csrc/`):**
   - `slqw_mmap.c / .h`: Safe `O_RDONLY|O_NOFOLLOW|O_NONBLOCK` + `fstat` + overflow-checked `.slqw v4` mmap reader + explicit `madvise(MADV_WILLNEED)` async page-cache prefetch + `posix_fadvise(POSIX_FADV_DONTNEED)` cold-cache benchmark hook!
   - `quant_kernels.c` (C11 AVX2/FMA) & `quant_kernels.cu` (CUDA Ampere `sm_86`, check `nvcc --version` first; graceful C11-only fallback if `nvcc` unavailable, but compile & benchmark CUDA if `nvcc` is present!):
     - Fused **`E₈` + `D₄_SHIFT256` + `GL(128)`** dequant-GEMV (`y = W_quant @ x`) directly from packed byte streams (zero full-matrix BF16/FP64 materialization!).
     - Fused **`packed_q5` (`5,845 B/tok`) sparse KV** pack/unpack/attention kernel (matching `siliqwen#5`'s exact `P1-2` format!).
   - Build BOTH:
     - Optimized shared library `libsili_vertical.so` (`-O3 -march=native -fPIC` + `nvcc -O3 -arch=sm_86` if CUDA present), AND
     - Sanitizer test binary (`-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`, verifying `UBSAN_OPTIONS`/`ASAN_OPTIONS` **`stderr == ""`**!).
2. **Fused Split-Wire Center-2 Homeostatic & Proprioceptive Controller (`src/sili_vertical/center2_runtime.py` + C11 hook):**
   - **Live Hardware Proprioception (Reddit Diagnostic → Live Center-2 Sensors!):** Reads real Linux `ru_majflt`/`ru_minflt`, `/proc/self/status` `VmRSS`/`VmHWM`, and NVML (`SM MHz`, `Mem MHz`, `Power W`, `Temp C`, `throttle_mask`, `VRAM MiB`, using `Lock` + `not thread.is_alive()` pre-`nvmlShutdown()`).
   - **Somatic Homeostasis (`A3_SomaticCenter2`):**
     - Rising `majflt` → adaptively raises async `MADV_WILLNEED` / cold-expert prefetch horizon (`Tonic+Phasic-D³`, `-51.9%` cold PCIe misses!).
     - Dropping SM clocks / active thermal/power throttle mask (`0x448` / `SW_THERMAL` / `SW_POWER_CAP`) → smoothly scales down speculative prefetch / optional loops BEFORE thermal cliffs (0 chatter!).
   - **Async `5.5 MiB` Double-Buffered `ΔW_ctx` Weight-Space Slot (`W3` from `#6463`):** Implements the `CausalEndocrineGate` (`17/17 []` Lean spec) + exact-integer `DetReduce` `OrthTriad` (`Pre-Quench D³` + **Cumulative Anchor Rollback** closing `ker(Δ³) = deg ≤ 2` solo ramp!) — and **HONESTLY KEEPS EMA/Simplex routing (NOT QSI!) for MoE** per `#6468` kill!
   - **Tensor-Tile Interaction Combinator (IC) Graph Runtime (`src/sili_vertical/tensor_tile_ic.py`):** Compiles Center-1 parallel branches (attention/MoE/tiled `lm_head`) + Center-2 causal endocrine/somatic tokens into deterministic dependency-ordered C11/CUDA tile kernel launches (zero vanilla-Bend scalar overhead; Apache-2.0 clean-room, ZERO `Bend2` code!).
3. **Canonical 3-Pass Cold / Warm / Thermally-Soaked Laptop-8GB Telemetry Harness (`bench/bench_cold_warm_laptop.py`):**
   - Exact protocol inspired by the Reddit feedback: identical prompt & fixed output length across:
     - **Pass 1 (Cold File-Backed):** Drops target weight file from Linux page cache cleanly via `os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)` (no root/reboot needed!) and logs exact `majflt_delta`, `minflt_delta`, `process_rss_mib`, `peak_vram_mib`, `gpu_sm_mhz`, `gpu_mem_mhz`, `nvml_avg_power_w`, `gpu_temp_c`, `throttle_mask`, `ttft_ms`, `decode_tok_s`.
     - **Pass 2 (Warm Page-Cache, Cool GPU):** Immediately re-runs identical prompt/length with resident page cache.
     - **Pass 3 (Thermally-Soaked Warm GPU):** Runs after bounded controlled GPU soak (e.g., `<= 15s` compute soak, strictly `< 85°C` abort safety!) to measure thermal/power clock drop vs Pass 2!
   - Emits deterministic structured JSON + Markdown diagnostic table classifying exact bottleneck regime (`FILE_BACKED_WARMUP` vs `THERMAL_POWER_THROTTLE` vs `PYTHON_DISPATCH_BOUND` vs `COMPUTE_BW_BOUND`) AND benchmarks **Pure-Python Reference vs. Native C11 AVX2 vs. Native CUDA (`sm_86`)** on real `Qwen4-35B-A3B` tensor dimensions (`E8`, `D4_SHIFT256`, `GL(128)`, `packed_q5` KV, `8192`-row tiled `lm_head`)!

## 2. Strict Verification, Guardrails & Kill Gates (`K-06`)
- **CPU-first, 1-Pass GPU (`K-06`):**
  1. Build & run ALL C11 UBSAN/ASAN tests (`stderr == ""`), `3x -I` Python tests (`-I -B`, `-I -O -B`, `-I -B -W error`), exact numerical parity against pure-Python reference (`max_abs_err <= 1e-4`), `R5` domain-valid negative controls (`>= 8`), and synthetic 3-pass cold/warm/soaked telemetry tests FIRST on CPU (`$0.00`).
  2. For the `<30s` live CUDA kernel + 3-pass cold/warm/soaked RTX 3080 silicon micro-benchmark (using synthetic real-shape packed mmap test file — **DO NOT load the full `14.67 GiB` model concurrently if `MemAvailable < 12 GiB`!** Check `MemAvailable` and use `host_resource_guard.py --exec --min-mem-gib 4 --require-gpu-idle --timeout-seconds 60` for lightweight `<1 GiB` CUDA kernel benchmark, verifying `memory_allocated()==0` & `nvidia-smi < 50 MiB` on teardown!).
- Run `aletheia audit-check --safety-scan --include-host-hygiene` on ALL code/docs (`0` bare `assert`s, `0` leaks, `0` host paths, `WEIGHTS=0`, `0` `.pyc`).
- Initialize clean git repo in `$HOME/Projects/expedition/repos/sili-vertical/` with initial verified commit (`0` binaries/weights tracked — `.gitignore` `.so`, `.o`, `.bin`, `.slqw`).
- Write receipt `$HOME/Projects/expedition/scratch/TRACK2A_SILI_VERTICAL_RECEIPT.md` (with exact C11/CUDA vs pure-Python speedup numbers, parity error, cold/warm/soaked telemetry table, and UBSAN/ASAN + `3x -I` + `R5` receipts) and log in `verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, speedup vs pure-Py, parity err, cold/warm/soaked telemetry summary, UBSAN/3x-I/audit-check verdict, receipt SHA) + `swarm_wait`.
