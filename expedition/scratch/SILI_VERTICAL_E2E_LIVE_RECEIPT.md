# Receipt: `sili-vertical` End-to-End `.slqw v4` Native Runtime & Live RTX 3080 3-Pass Benchmark

- **Date (UTC):** `2026-12-05T06:38Z`
- **Worker:** `sili-vertical-e2e-wire` (`#6485`)
- **Repository:** `https://github.com/Moissanite-Labs/sili-vertical` (private, **`[PRE-AUDIT / TEAM-OPEN]`** / **`[PRE-AUDIT / LIVE-PREVIEW]`**, issue `#1`: `https://github.com/Moissanite-Labs/sili-vertical/issues/1`)
- **Commit SHA (`main`):** `534f36e5a0596d94d32423fccb624e38a87c0d3f` (parent: `e8ffa1be`)
- **Policy Compliance:** `H4` (`0` Claude), `0` edits to `siliqwen/`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `CRLF=0`, `0` host-path/internal-ID leaks (`aletheia audit-check --safety-scan --include-host-hygiene PASS`).

## 1. End-to-End Native C11/CUDA `sm_86` Architecture & Phase-1 Verification

Added complete end-to-end `.slqw v4` native transformer execution (`src/sili_vertical/slqw4_native_runtime.py`, `bench/bench_e2e_slqw4_3pass.py`) backed by zero-copy device-pointer CUDA `sm_86` kernels (`csrc/quant_kernels.cu`) and AVX2/FMA+OpenMP C11 CPU kernels (`csrc/quant_kernels.c`):

- **18/18 CUDA `sm_86` kernels verified:** `<= 48` registers (`11..48`), `0` stack frame, `0` spill stores, `0` spill loads (`nvcc -O3 -arch=sm_86 -maxrregcount=48 -Xptxas -v`), and **`LDL=0` / `STL=0`** (`cuobjdump --dump-sass`).
  - Zero-copy device-pointer batched quantized GEMV/GEMM (`E8+H64`, `E8_PLE_OFFLINE`, `D4_SHIFT256+H64`, `MXFP8_G32` with fail-closed `0xFF` UE8M0 NaN scale rejection, `8192`-row tiled `lm_head`).
  - Fused transformer glue kernels: `k_rms_norm`, `k_silu_mul`, `k_silu_mul_chunked`, `k_rope_apply_bh`, `k_gdn_recurrent_step`, by-value batched `k_moe_hot_gate_up_d4` + deterministic `k_moe_hot_down_accum_d4` (zero `atomicAdd`), half-warp `k_nvfp4_pack_dev`, and fused dense+sparse+tail `k_nvfp4_gqa_decode_dev`.
  - Heterogeneous overlap: GPU hot MoE experts + shared expert enqueued asynchronously on PyTorch's active CUDA stream while 16-thread AVX2+OpenMP `sv_moe_cold_experts_d4_cpu` executes cold experts zero-copy directly on `sv_slqw_mmap_t`, guided by `SomaticCenter2Controller` (`Tonic+Phasic-D3`) `MADV_WILLNEED` async prefetch.
- **ASan + UBSan (`make test-cpu`):** `PASS`, `stderr == ""` (`0` bytes).
- **Phase-1 Synthetic Multi-Layer `.slqw v4` Full-Forward Parity (PLE + GDN + QSA `packed_q5` sparse Block-4 `budget=4` + MoE hot/cold + HC + tiled `lm_head` vs independent pure-Python reference):**
  - C11 CPU: `100.0%` greedy token match, `max_abs_err = 8.965e-05` (`<= 5e-4`), `2x` bit-exact deterministic.
  - CUDA `sm_86`: `100.0%` greedy token match, `max_abs_err = 8.297e-05` (`<= 5e-4`), `20` hot GPU hits + `16` cold CPU mmap fetches, `2x` bit-exact deterministic, `0 B` post-teardown VRAM (`sha256: acd962c03d35f6cc5a5289b7752121b6d753325cba909ec207faef71759c0c1d`).
- **`3x -I` Bit-Exact (`-I -B`, `-I -O -B`, `-I -B -W error`):** `PASS` (`sha256: 34b6cd5e97e8a3753d868180c31cb038da0ab5d7095a0c966e4661dbd6e7a0f5`).
- **`R5` Negative Controls:** `16/16` distinct named fail-closed error codes (`>= 12`).

## 2. Phase-2 Live RTX 3080 Laptop (`8 GiB`) 3-Pass End-to-End Benchmark on Real `14.67 GiB` `siliqwen4_b2.slqw`

- **Guard:** `host_resource_guard.py --exec --min-mem-gib 7 --require-gpu-idle --timeout-seconds 300` (`HOST_GUARD_PASS mem_available_gib=7.02 competing=0 gpu_used_mib=2.0`, single clean GPU run, `40.14s` total wall time).
- **Real Archive (read-only under `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/`):**
  - `siliqwen4_b2.slqw`: `15,750,568,344 B` (`14.6689 GiB`), verified on-disk SHA-256 `94ee72a88fee96c6acc78d8b9915fb4783a2f9e20012de7c7f1735f2e0b97f27` (header payload SHA-256 `b678149140b84385c7c58efda7ce8b22e4cd2307bce13c29823f788677f942fc`).
  - Sidecar: `lora_k1_recovery.safetensors` (`80` targets attached), `kv_cache_mode=packed_q5`, `lm_head_tile_rows=8192`, `184/256` VRAM hot + `72/256` CPU cold experts, load time `13.008 s`.
- **Prompt & Decode:** Fixed `34`-token Qwen4 chat prompt (`D4` lattice 3-bullet explanation), greedy `temp=0`, `max_new_tokens=32`.
- **Report JSON SHA-256:** `32f99b8ca8f41a50783bc64d1edc146c48dc8c03fadbc99e63ef41cfcff64bfe` (`scratch/sili_vertical_live_3pass.json`).

> **Honest NVML Laptop Hardware / Energy Disclaimer:**
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits). (`energy_power_status: UNCONTROLLED_LAPTOP_NOT_CLAIMED`)

| Pass | `majflt` | `minflt` | `VmRSS (MiB)` | `Peak VRAM (GiB)` | `SM MHz` | `Mem MHz` | `Power (W)` | `Temp (C)` | `Throttle` | `TTFT (ms)` | `Decode tok/s` | vs `0.15 tok/s` Py |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: |
| Pass 1 — Cold (`FADV_DONTNEED`) | 161,236 | 98,258 | 2,287.9 | 6.9890 | 1,506.7 | 6,001.0 | 42.87 | 68 (max 68) | `0x404` | 2,933.43 | **10.806** | **72.04x** |
| Pass 2 — Warm Page-Cache | 0 | 3,377 | 2,288.2 | 6.9890 | 1,656.9 | 6,001.0 | 63.37 | 70 (max 70) | `0x404` | 1,352.33 | **11.278** | **75.19x** |
| Pass 3 — Soaked (`10.0s`, `<85C`) | 0 | 2,274 | 2,288.3 | 6.9890 | 1,687.3 | 6,001.0 | 70.44 | 76 (max 78) | `0x404` | 1,339.36 | **11.952** | **79.68x** |

- **3-Pass Determinism:** `all_3_passes_exact_tokens=True`, `all_3_passes_exact_logit_sha256=True` across all 32 decode steps.
- **Bottleneck Regime:** `FILE_BACKED_WARMUP` (`2.169x` cold TTFT penalty; `161,236 -> 0` major faults; Pass 3 dynamic boost stayed below `85 C` thermal cap at `76-78 C`, `1,957` soak bursts, `0x404` power-cap bit only).
- **Center-2 Proprioception:** `8,656` `MADV_WILLNEED` prefetch hints (`3,448.88 MiB`), `68.80%` hot VRAM expert hit rate (`14,311` hot / `6,489` cold), `nvml_telemetry_complete=True` on all 3 passes (`283 / 201 / 194` samples, `thr_fail_cnt=0`).
- **Memory & Clean Teardown:** Peak PyTorch VRAM `6.9890 GiB` (reserved `7.002 GiB`, NVML peak `7,675.2 MiB`), `VmRSS = 2.23 GiB` (`4.15x` lower than `9.50 GiB` pure-Python baseline), `packed_q5` KV `384,960 B` for `65` tokens across `10` QSA layers, post-teardown `torch.cuda.memory_allocated() == 0 B` & `torch.cuda.memory_reserved() == 0 B`, post-exit `nvidia-smi = 2 MiB / 8192 MiB` (`< 50 MiB`).
- **Generated Text (32 greedy tokens, exact across all 3 passes):**
  `<think>The user asks about the D4 lattice as an effective 4-dimensional vector quantizer for neural network weights. Let me think carefully.\n\nD4 lattice`
