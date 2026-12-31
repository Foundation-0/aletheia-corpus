<p align="center">
  <img src="docs/spinorflow_logo.svg" width="220" height="220" alt="SpinorFlow Logo">
</p>

# SpinorFlow v3

**Cross-Platform (Windows + Linux) Zero-Overhead Geometric Neural Compiler, Persistent-SMEM PTX / Blackwell `sm_120a` / AVX-512 & AVX-VNNI Codegen, and Multi-Scale Runtime**

[![C++20](https://img.shields.io/badge/C%2B%2B-20-blue.svg)](#quickstart)
[![Platforms](https://img.shields.io/badge/Platforms-Windows%20MSVC%20%7C%20Linux%20GCC%2FClang-brightgreen.svg)](#quickstart)
[![CUDA](https://img.shields.io/badge/CUDA-sm__80%20..%20sm__120a%20%28Blackwell%29-76B900.svg)](#key-capabilities)
[![License](https://img.shields.io/badge/License-MITNC--1.0-lightgrey.svg)](LICENSE)

SpinorFlow v3 compiles compact-to-large geometric neural checkpoints (`LLGLAB01` v2 byte-level LLG-LLMs, `PDEC1` v4, `B128` v1, `.ctrl1` v2, and `.mgv3`/`.mgv4` v1) into zero-spill NVIDIA Tensor-Core PTX kernels (`sm_80` through Blackwell `sm_120`/`sm_120a`), L1/L2-resident x86-64 AVX2/AVX-512/VNNI C++20 headers with `extern "C"` C ABI boundaries, and multi-scale `(MC, NC, KC)` cache-blocked CPU runtimes—with native support for both **Windows (MSVC 2022 + CUDA 13.x + Bazel)** and **Linux (GCC/Clang + Make/Bazel)**.

> **Honest Engineering & Scale Audit:** Read [docs/COMPILER_SCALE_REVIEW.md](docs/COMPILER_SCALE_REVIEW.md) for a quantitative, layer-by-layer breakdown of where SpinorFlow excels (`16 KiB – 512 KiB` single-CTA persistence), where hard hardware walls occur (`99 KiB` opt-in SMEM cliff on `sm_86`/`sm_89`/`sm_120`, `L > 1` untied layers, `N >= 256` attention), and how our unified three-regime planner handles scales from `16 KiB` through `multi-MB` and onto `10 GB`-class architectures.

---

## Key Capabilities

### 1. Standalone Zero-Python C++20 SpinorFlow v3 Compiler & Schedule Autotuner
For production deployment with **zero Python, zero PyTorch, and zero runtime exceptions/RTTI**, `tools/spinor_ir_compiler.cpp` compiles cleanly into a standalone native C++20 binary (`//tools:spinor_v3_compiler_standalone`, `-DSPINORFLOW_V3_STANDALONE -fno-exceptions -fno-rtti` on GCC/Clang and `/EHs-c- /GR- /D_HAS_EXCEPTIONS=0` on MSVC):
- **Native Binary Importers (`include/spinorflow/fusion_ir.h`):** Zero-exception `ImportLlgLabBinaryToFusionIR` (`LLGLAB01` v2 10M & 40M byte-level LLG-LLMs across all 7 arms `E0`–`E6` + naive GQA ablation), `ImportPdec1BinaryToFusionIR` (`PDEC1` v4 dual-stage spinor PDE + coupled catcher, mixed `NF3_G16_U8` / `NF4_G32` / `NVFP4_G16` / `ROW_I8` / `VEC_I8` / `FP16`), and `ImportB128BinaryToFusionIR` (`B128` v1 ResNet + Global Pool).
- **Wired Multi-Objective Combinatorial Schedule Autotuner (`include/spinorflow/schedule_autotuner.h`):** Sweeps codegen-wired parameters `(tile_k, smem_swizzle, cmem_split_bytes, in_reg_dequant, l1_k_blk, vnni_mask)` across `sm_80/86/89/90/120/120a` and `avx2_fma`/`avx2_fma_vnni`/`avx512_vnni`, enforcing hard zero-spill bounds (`SMEM <= optin`, `cmem <= 64 KiB`, `regs <= 128`, `YMMs <= 16`) and extracting a 3D Pareto frontier. Every autotuned knob directly controls emitted codegen (`kSmemSwizzle`, `kCmemSplitBytes`, `kInRegDequant`, `kL1KBlk`, `kVnniMask`).
- **Pure C++20 Dual Backends (`codegen_avx2_cpp.h` + `codegen_llglab_cpu.h` + `codegen_ptx_cpp.h` + `codegen_llglab_ptx.h`):**
  - Emits `-fno-exceptions -fno-rtti` portable Windows+Linux AVX2/AVX-512/FMA/VNNI headers (`Alloc64`/`Free64` via `_aligned_malloc` on MSVC and `std::aligned_alloc` on POSIX, `kL1KBlk`-blocked `GemmPacked32Core`, real `_mm256_dpbusd_epi32` W8A24 VNNI stem GEMM, and `extern "C"` C ABI wrappers).
  - Emits multi-arch CUDA/PTX headers (`sm_80`..`sm_120a`) with bit-exact warp-shuffle C++ fallbacks (zero silent no-ops), Ada/Hopper/Blackwell FP8 E4M3 `mma.sync.aligned.m16n8k32`, and **Blackwell `sm_120a` block-scaled NVFP4 (`E2M1` + `UE4M3` g=16) `mma.sync.aligned.kind::mxf4nvf4.block_scale.scale_vec::4X.m16n8k64`** + branchless `LoadMmaB_NVFP4_G16` in-register unpacker (`--ptx-deq-mode nvfp4`).
  - **L2-Resident Blackwell `sm_120a` LLG-LLM Inference (`codegen_llglab_ptx.h`):** Supports prefill, CUDA-Graph-captured streaming KV-cache autoregressive decode (`ResetKvCache`/`EvalCurrentByteLogits`/`CommitByte`/`AdvanceCellDeviceOnly`), hot-reloadable weights (`HotReloadWeights`), adjustable Floquet loop depth `R`, and four precision modes (`fp32` exact golden, `fp16` lossless L2-resident, `int8` per-row symmetric `ROW_I8`, and `nvfp4` 4.5-bit `NVFP4_G16`), with `0/0 B` register spills across every emitted kernel (`SO(64)^H` cycle bridges & manifold physics scalars remain strict FP32).

### 2. Unified Multi-Scale IR (`include/spinorflow/ir.h`) & Blackwell `sm_120`/`sm_120a` Planner
Unifies `.ctrl1` v2 (`types 7/12/13/14/15`) and `.mgv3`/`.mgv4` v1 behind one `nvcc`-safe C++20 IR supporting arbitrary depth `L >= 1`, zero-shot board transfer (`Hex 9x9 -> Hex 11x11`), and hardware profiles for `sm_80`, `sm_86`, `sm_89`, `sm_90`, and **Blackwell `sm_120` / `sm_120a` (`170` SMs, `101,376 B` opt-in SMEM / `128 KiB` unified SRAM, `96 MiB` L2 cache, `1,792 GB/s` GDDR7)** plus **Zen 5 AVX-512 + VNNI**:

| Format | Type ID | Architecture | Geometry / Dynamics |
|---|---|---|---|
| `LLGLAB01` v2 | `v3` | `llg_10m_e0..e6` / `llg_40m_e0..e6` | Stride-4 UV Byte LLG-LLMs ($S^{D-1}$, $(S^{63})^H$, True LLB $(\mathbb{B}^{64}_{c_h})^H$, 32-plane Gilbert Loxo-Rel + Chiral $\mathrm{SU}(2)$ POVM + 2:1 Chiral GQA, `SO(64)^H` bridge, KV-cache CUDA Graph decode) |
| `PDEC1` v4 | `v3` | `S7_xaxb_128k` / `S8_spinorflow_128k` | Dual-stage Chiral $S^2$-LLG PDE + Coupled 2A/2B Catcher (`NF3_G16_U8` / `NF4_G32` / `NVFP4`, auto-DCE aux heads) |
| `B128` v1 | `v3` | `KataHex-128k` | 10-block hexagonal bottleneck ResNet + Global Pool (`NF4_G32` / `NVFP4`) |
| `.mgv3` / `.mgv4` | `v1` | `llg_spinor_v1` | $S^2$ $\mathrm{PSL}(2,\mathbb{C})$ Cayley-LLG + Kadanoff V-Cycle + F0 crystal stems |
| `.ctrl1` | `7` | `hybrid_conv_vit` | Euclidean Pre-RMSNorm + 5×5 DW/PW + Bottleneck RelPos MHA + SE + SwiGLU |
| `.ctrl1` | `12` | `mobius_s2` | Pure hyperbolic $\mathrm{SO}^+(3,1)$ Möbius boost on $(S^2)^{D/3}$ + diagonal tether + signed Floquet |
| `.ctrl1` | `13` | `poincare_h3` | Exact 3D Hyperbolic Poincaré Ball $\mathbb{B}^3_{c_h}$ gyrovector spinors (zero `tanh`, zero RMSNorm) |
| `.ctrl1` | `14` | `poincare_wcycle` | Open-Front 8-Step Macro-Poincaré W-Cycle (`K/2 -> K_m/2 -> Feedback -> K/2 -> Restrict2 -> K_m/2`) |
| `.ctrl1` | `15` | `poincare_wcycle_l2` | **Flagship Layer-2 W-Cycle**: RG weight-shared macro `W_qkv`/`W_o` + `g_mqkv` + analytical orthonormal DW5 stencil bank |

### 3. Multi-Scale CPU Compiler & Cache-Blocked Runtime (`cpu_tiled_engine.h`)
- **Regime 1 (`spinor_ir_compiler` + `spinor_codegen_avx2.py`):** Zero-heap AOT C++20 headers with compile-time pre-expanded DW5 stencils and folded `g_mqkv`.
- **Regime 2 (`include/spinorflow/cpu_tiled_engine.h`):** Automatically selected when `L > 1` or INT8 weights exceed `512 KiB`. Reuses pre-allocated aligned `ThreadArena` scratch buffers across calls (zero per-call heap churn), executes `(MC, NC, KC)` L1/L2 cache-blocked **AVX-512 16-wide FP32**, **AVX2+FMA 8-wide FP32**, real hardware **AVX-VNNI / AVX512-VNNI W8A24 (`_mm256_dpbusd_epi32`)**, and portable scalar C++20 fallback (`-mno-avx`).

### 4. Portable Zero-Spill GPU PTX / CUDA Backend (`mobius_fused_ptx.cuh`)
- Compiles with **`0 B` stack frame and `0/0 B` spills** on Ada (`sm_89`) and Blackwell (`sm_120`/`sm_120a`), with runtime `cudaDevAttrMaxSharedMemoryPerBlockOptin` and architecture-aware L1/SMEM carveouts across `sm_80 / sm_86 / sm_89 / sm_90 / sm_120`.
- Pure CUDA C++ warp-shuffle HMMA emulation under `SPINOR_PTX_PORTABLE_FALLBACK` (no silent no-ops).

---

## Agentic & Expert Interactive Optimization Workflow

`tools/spinor_autotune.py` exposes a unified, deterministic JSON CLI across v3 (`PDEC1`/`B128`), v2 (`.ctrl1`), and v1 (`.mgv3`/`.mgv4`) checkpoints on both Windows (auto-detects MSVC `cl.exe`) and Linux (`g++`/`clang++`):

```text
  inspect ──▶ plan ──▶ propose ──▶ [optional hand-edit .cuh / .h] ──▶ verify ──▶ bench ──▶ commit
```

```bash
# Inspect, plan for Blackwell sm_120a, propose, verify, bench, and commit
python tools/spinor_autotune.py --mode inspect --ckpt model.ctrl1 --json
python tools/spinor_autotune.py --mode plan --ckpt model.ctrl1 --gpu-arch sm_120a --json
python tools/spinor_autotune.py --mode propose --ckpt model.ctrl1 --cpu-only --json
python tools/spinor_autotune.py --mode verify --cpu-only --ckpt model.ctrl1 \
  --candidate '{"engine":"CpuTiledEngine","precision":"int8_exact","threads":4}' \
  --out build/verify_report.json --json
python tools/spinor_autotune.py --mode commit --ckpt model.ctrl1 \
  --verify-report build/verify_report.json --out build/schedule_lock.json --json
```

---

## Quickstart

### Native Windows (MSVC 2022 + Optional CUDA 13.x Blackwell `sm_120a`)

```powershell
# Full native Windows C++20 + Python + hygiene verification suite (Zen 5 AVX-512 + VNNI)
.\build_win.ps1 -Simd AVX512

# Include live Blackwell RTX 5090 (sm_120a) CUDA/PTX + NVFP4 Tensor-Core verification
.\build_win.ps1 -Simd AVX512 -RunGpu -CudaArch sm_120a

# Standalone zero-Python v3 compiler (autotune + emit AVX2 & Blackwell NVFP4 PTX)
.\build\spinor_v3_compiler_standalone.exe `
  --preset s8_spinorflow_128k --name v3_s8_spinorflow_128k `
  --gpu-arch sm_120a --cpu-isa avx512_vnni --autotune --ptx-deq-mode nvfp4 `
  --emit-avx2 build\v3_s8_avx2.h --emit-ptx build\v3_s8_ptx.cuh

# Compile an LLGLAB01 v2 10M/40M checkpoint into an L2-resident Blackwell sm_120a header
.\build\spinor_v3_compiler_standalone.exe `
  --llglab path\to\ckpt_E2.bin --name llg_e2_i8 `
  --gpu-arch sm_120a --ptx-deq-mode int8 --emit-ptx build\llg_e2_i8.cuh
```

### Linux / POSIX (Make or Bazel)

```bash
# Bazel (works on both Linux and Windows via platform-specific .bazelrc configs)
bazel test //...
bazel test --config=portable //tests:test_unified_ir_and_scale //tests:test_turbo_mcts

# Zero-Bazel Make workflow (Linux)
make cpu                                # Build native C++20 compilers
make test                               # Full CPU verification suite + hygiene gate
make portable-test                      # Verify -mno-avx portable scalar path
make gpu CUDA_ARCH=sm_120a              # Compile-check CUDA/PTX headers with ptxas stats
make check-clean                        # Strict zero-PII & repository hygiene audit
```

---

## Repository Layout

```text
spinorflow/
├── MODULE.bazel / BUILD.bazel / .bazelrc   # Cross-platform Bazel 9 build (Linux/macOS/Windows)
├── Makefile                                # Zero-Bazel Linux/POSIX CPU + CUDA Makefile
├── build_win.ps1                           # Native Windows MSVC 2022 + CUDA 13.x build & test runner
├── README.md                               # Project overview & workflows
├── LICENSE                                 # MIT + NO CLAUDE License (MITNC-1.0)
├── docs/
│   ├── COMPILER_SCALE_REVIEW.md            # Quantitative 16 KiB -> 10 GB compiler & genericity audit
│   └── spinorflow_logo.svg                 # SpinorFlow pure-vector geometric emblem (3.0 KiB)
├── include/spinorflow/
│   ├── platform_compat.h                   # Cross-platform MSVC/GCC/Clang SIMD, aligned alloc, & temp-path shim
│   ├── fusion_ir.h                         # SpinorFlow v3 FusionGraphIR, LLGLAB01/PDEC1/B128 importers, NVFP4/NF3/NF4 LUTs
│   ├── schedule_autotuner.h                # Wired combinatorial schedule autotuner & 3D Pareto extractor
│   ├── codegen_avx2_cpp.h                  # Zero-Python C++20 v3 AVX2/FMA/VNNI emitter + extern "C" ABI
│   ├── codegen_llglab_cpu.h                # Zero-Python C++20 LLGLAB01 v2 AVX-512/AVX2/Scalar inference emitter
│   ├── codegen_llglab_ptx.h                # Zero-Python C++20 LLGLAB01 v2 Blackwell sm_120a L2-resident CUDA/PTX emitter
│   ├── codegen_ptx_cpp.h                   # Zero-Python C++20 v3 sm_80..sm_120a PTX/NVFP4/FP8 emitter
│   ├── ir.h                                # Unified v1+v2+v3 Multi-Scale IR, generic W-Cycle, Scale-Regime Planner
│   ├── cpu_tiled_engine.h                  # (MC, NC, KC) AVX-512 / AVX2 / VNNI W8A24 / portable scalar runtime
│   ├── spinor_ir.h / mobius_ir.h           # Canonical v1 (.mgv3/.mgv4) & v2 (.ctrl1) IR loaders & golden oracles
│   ├── ctrl_spec.h / eval_interface.h      # .ctrl1 architecture spec & zero-overhead IEvaluator contract
│   ├── mobius_fused_ptx.cuh                # Regime A single-CTA persistent-SMEM PTX runtime (0/0 B spills)
│   ├── ctrl_gpu_evaluator.cuh              # Regime B multi-CTA cuBLAS + CUDA Graph evaluator
│   ├── spinor_gpu_runtime.cuh              # Zero-copy pinned ring-buffer + CUDA Graph runtime
│   ├── turbo_mcts.h                        # Lock-free batched MCTS (LCB, sharded Zobrist/Sym TT, WU-UCT)
│   └── {chess,go9,hex9,hex11}_{bitboard,solver}.h  # Portable C++20 bitboards & exact tactical/endgame solvers
├── tools/
│   ├── spinor_ir_compiler.cpp              # Native C++20 v2/v3 compiler (+ standalone -fno-exceptions -fno-rtti)
│   ├── spinor_v3_fusion.py                 # Python v3 general fusion planner (sm_80..sm_120a)
│   ├── spinor_codegen_ptx.py               # Multi-arch (.mgv3 / v3 plan -> PTX .cuh) code generator
│   ├── spinor_codegen_avx2.py              # v1 (.mgv3 -> AVX2/VNNI .h) code generator
│   ├── spinor_v2_planner.py                # Unified v1+v2+v3 inspector, regime planner, & 6-step agentic engine
│   ├── spinor_autotune.py                  # Unified CLI (inspect/plan/propose/verify/bench/commit + autotune)
│   ├── autotune_cpu_backend.py             # Cross-platform CPU AVX2/AVX-512/VNNI sweep & evaluator
│   ├── make_synthetic_{ctrl1,mgv3}.py      # Deterministic synthetic checkpoint generators
│   └── check_clean_release.sh              # Strict zero-PII, relocatability, & repository hygiene gate
└── tests/
    ├── test_blackwell_sm120_cuda.cu        # Live Blackwell sm_120a NVFP4/FP8 MMA, v3 PTX, & v2 GPU parity test
    ├── test_llglab_blackwell_sm120_cuda.cu # Live Blackwell sm_120a LLGLAB01 v2 prefill + CUDA Graph decode parity test
    ├── test_llglab_v3_compiler.cpp         # Standalone LLGLAB01 v2 importer, CPU/PTX emitter, & golden parity tests
    ├── test_v3_standalone_compiler.cpp     # Standalone v3 autotuner, KataHex scalar golden parity, S7/S8 sym+VNNI
    ├── test_v3_general_fusion.cpp          # v3 Fusion IR, Blackwell sm_120a planner, & negative safety gates
    ├── test_unified_ir_and_scale.cpp       # Types 7/12/13/14/15, VNNI parity, 16K->10GB planner, 1MB/4MB L>1
    ├── test_v2_avx2_compiler.cpp           # Regime 1 AOT AVX2/VNNI + Regime 2 auto-lowered header parity
    ├── test_autotune_v2_cli.py             # 6-step agentic CLI end-to-end test (v1 + v2 + .cuh static audit)
    ├── test_avx2_codegen.cpp               # v1 AVX2/VNNI parity tests
    ├── test_codegen_smoke.py               # v1 AVX2 + PTX + FP8/4-fusion smoke tests
    ├── test_autotune_cpu.py                # Mode 2 CPU autotuner regression test
    ├── test_v3_fusion_planner.py           # Python v3 fusion planner schema & byte-parity test
    ├── test_clean_release.py               # Cross-platform release hygiene test
    └── test_{turbo_mcts,chess_bitboard,go9_solver,hex9_solver}.cpp
```

## Release Hygiene
Every release passes `tools/check_clean_release.sh` (and cross-platform `tests/test_clean_release.py` / Bazel target `//tests:test_clean_release`), enforcing zero personal paths/PII, zero hardcoded temporary directories, and zero IPv4 addresses.
