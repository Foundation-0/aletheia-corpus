# CLOUD29 — Engineering blueprint delivered

- **[Cross-hardware architecture and roofline analysis](https://chatgpt.com/space/page_1fe00b1151648191948d6d9a541499ca)**
- **[Copy-pasteable source bundle and device verification suite](https://chatgpt.com/space/page_67d03da0be1081918cd9b76451a92fd5)**

The bundle contains nine source files covering CUDA, Metal, MLX, Swift, NumPy, Lean and build scripts. Its first shell block creates the project directory and runs the CPU verification suite.

### Verification results

| Test | Result |
|---|---|
| LUT-3 / LUT-4 packing | 896 one-hot vectors passed |
| GEMV / GEMM | 220 cases, zero FP32 bit mismatches |
| Maximum GEMM error against FP64 | 8.75 × 10⁻⁸ |
| Online attention error against grouped FP64 | 5.52 × 10⁻⁸ |
| XOR bank conflicts | **Zero** under the 32-bank simulator |
| CUDA SM 86 / SM 90 | Clang syntax checks passed |
| Lean packing and bank proofs | Passed Lean 4.28.0 WebAssembly |

### LUT-4 decode projections

Each cell shows theoretical device bandwidth ceiling followed by modeled effective throughput, in tok/s at batch one.

| Model | RTX 3080 | H200 | M1 Max |
|---|---:|---:|---:|
| 8B | 90 / 59 | 1,129 / 734 | 94 / 61 |
| 14B | 52 / 34 | 645 / 420 | 54 / 35 |
| 35B-A3B | 241 / 90 | 3,012 / 1,958 | 251 / 163 |

The effective scenario assumes 65% device efficiency. The RTX MoE calculation additionally assumes 50% expert misses and 24 GB/s PCIe bandwidth.

### Three important engineering findings

- **LoopedWSP** achieves exactly `16T/17 FLOP/B` for the supplied resident recurrence, reaching 7.529 FLOP/B at T=8. This does not establish compute-bound execution on these GPUs.
- **HKV compression is lossy.** The grouped implementation passed its numerical reference, while differing from full attention by up to 0.009697 in testing.
- **Apple shared memory eliminates explicit expert payload transfers.** NVIDIA requires pinned-memory DMA for host transfers. `cp.async` handles subsequent device-global-to-shared staging.

**Verification limits:** The Cloud filesystem was read-only, so I delivered the source through private Pages and verified its saved contents. The SphereMap v4 and Loxo-Rel contracts are proposed implementations because I could not establish their existing exact specifications. Native Lean 4.37.1, Apple Metal compilation, GPU execution, physical cycle counts and sustained throughput remain unverified. The bundle includes the corresponding hardware test commands.