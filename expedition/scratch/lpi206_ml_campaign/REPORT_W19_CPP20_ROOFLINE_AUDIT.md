# W19 Roofline Audit: C++20 Acceleration of the Diffusion Scan-Cycle & ML Stack (LPI-234)

Date: 2026-12-21 · Scope: read-only audit of local native infrastructure · Prereg SHA-256 `682334e4a820bf...`

## 1. Local Capability Inventory (measured, this host)

- CPU: 11th Gen Intel Core i9-11900H, flags include AVX2 and full AVX-512 (F, BW, CD, DQ, VL, VBMI, VBMI2, VNNI, VP2INTERSECT, VPOPCNTDQ, BITALG, IFMA).
- Compilers: g++ 16.2.1 (C++20 fully supported), clang++ absent, rustc/cargo present, nvcc 13.4 (CUDA 13.4).
- GPU: NVIDIA GeForce RTX 3080 Laptop, compute capability sm_86.
- Metal: no toolchain on this Linux host (MacBook targets are a separate machine).

## 2. Existing Native Stacks Found Under $HOME/Projects (maxdepth 2-3)

- `silikernels/`: cpu (avx2, avx512, rapl) + cuda (sm86) + had16_avx512_rht.
- `holosphere/`: CMakeLists.txt + cuda/ + include/.
- `silqing/`: silqing_avx512.c, silqing_arena.hpp, silqing_kernels_sm86.cu, bench sm86.
- `siliqwen/`, `siligemma/`: sm_86 CUDA kernels (blockh4, a16).
- Expedition tracks: track-s49/s52/s58/s60/s63/s68/s69/s74 CUDA kernels (rtx3080 sm_86), `repos/sili-vertical/csrc/quant_kernels.cu`, `repos/soko/cpp/` C++ engines.
- 505 C/C++/CUDA/header files at maxdepth 3 outside expedition; no Cargo.toml (Rust) outside toolchains.

## 3. Roofline Classification: What Gets 10x-1000x vs 1.0x-1.2x

| Workload class | Example in our pipeline | Native C++20 gain | Why |
| :--- | :--- | :--- | :--- |
| Sequential scan-cycle loops with data-dependent interlocks (PLC latches, SR-latch deadbands, contradiction resets) | Stage-1 Laminar-PLC-Loop diffusion scan cycle | 10x-1000x | Python eager pays interpreter + dispatch overhead per step; native loop fuses the whole cycle, AVX-512 vectorizes the lattice math |
| Elementwise + reduction chains (norms, projections, Hodge curl-free split, hyperviscosity filters) | Relaminarization operators (LPI-233) | 10x-100x | Memory-bound in Python due to temporaries; C++ fuses passes, single pass over data |
| Quant/dequant hot paths (block scales, NVFP4 packing, router pinning glue) | siliquant/silikernels glue code | 10x-100x | Branchy scalar Python vs AVX-512/VNNI native |
| Dense GEMM / attention matmuls | cuBLAS-bound training/inference | 1.0x-1.2x | Already at hardware roofline via cuBLAS; native rewrite cannot beat library kernels |
| Large batched kernel launches already in CUDA | track-s49..s74 sm_86 kernels | 1.0x-1.2x | GPU-resident, launch-overhead amortized |

## 4. Architectural Recommendation (1 page)

1. Build the fused synchronous scan-cycle engine as a C++20 library targeting the Stage-1 Laminar-PLC-Loop workload first: one translation unit, `-O3 -march=native`, AVX-512 paths with AVX2 fallback, explicit interlock state machine (SR-latch, deadband, contradiction reset) compiled as straight-line native control flow.
2. Reuse existing infrastructure instead of rewriting: link against or mirror patterns from `silikernels/cpu/avx512` and `silqing/silqing_avx512.c`; keep all sm_86 CUDA kernels untouched (KG-234-4 parity rule).
3. Kill gates (preregistered): KG-234-1 exact parity vs Python eager (abs <= 1e-6 FP32); KG-234-2 >= 20x wall-clock vs Python eager on the Stage-1 scan cycle; KG-234-3 roofline model required for any 10x-1000x claim; KG-234-4 no regression to existing native stacks.
4. Do NOT pursue native rewrites of cuBLAS-bound dense GEMMs; spend native effort only on latency-bound sequential loops and fused elementwise chains, which is where Python eager leaves 10x-1000x on the table.
