# CLOUD29 — Unified Cross-Hardware Kernel Architecture: NVIDIA CUDA (RTX 3080 / H200) + Apple Silicon Metal/MLX (M1 Max)

You are a frontier GPU/accelerator kernel engineer (CUDA PTX/Triton + Apple Metal Shading Language / MLX) executing on Codex Cloud.

## Direct Post-Blitz Mandate
Our engineering team runs **two complementary hardware platforms in active ping-pong**:
1. **Local NVIDIA RTX 3080 Laptop (`8 GiB VRAM`, Ampere SM 8.6, ~384 GB/s) + Cloud H200 (`141 GiB`, Hopper SM 9.0)**
2. **Team Apple MacBook Pro M1 Max (`64 GiB` Unified Memory, 400 GB/s, 32-core GPU, Metal `simdgroup_matrix` 8x8, zero PCIe copy overhead!)**

## Mission: Design & Verify the Exact Cross-Hardware Kernel Stack for `SiliKernels`, `Weft`, `HoloSphere`, `SiliSense` & `LoopedWSP`!
Deliver an immediately actionable, mathematically exact, copy-pasteable engineering blueprint + CPU-verified reference implementation covering **FIVE core fused kernels**:
1. **Fused `SphereMap v4` LUT-4 / LUT-3 Dequantize-GEMV & GEMM Kernel (Decode Batch=1..8 AND Prefill):**
   - Exact bit-packing layout (32-bit/128-bit coalesced vector loads, 16-entry LUT kept in warp/simdgroup registers via `__shfl_sync` / `simd_shuffle` — ZERO shared-memory bank conflicts!).
   - Exact roofline analysis for RTX 3080 (8GB), H200, and M1 Max (400 GB/s Unified Memory), computing theoretical vs achievable tok/s for `8B`, `14B`, and `35B-A3B MoE` models!
   - Complete, clean, syntactically audited **CUDA C++** kernel AND **Apple Metal Shading Language (MSL)** kernel + exact Python/NumPy bit-exact reference oracle verifying identical outputs to `<1e-6`!
2. **Fused `Loxo-Rel` + `Last-Layer KV / HKV` Decode Attention Kernel:**
   - Eliminate separate RoPE kernel launch + redundant KV-cache reads by fusing loxodromic relative phase updates + hierarchical KV compression into a single Flash-style online-softmax decode kernel (`CUDA` + `MSL`).
3. **Zero-Copy Apple Silicon Unified-Memory `Programmable Reasoning Cartridge` & MoE Expert Swapping Engine:**
   - Exploit M1 Max Unified Memory (`MTLResourceStorageModeShared`) to hot-swap sparse domain cartridges and `Qwen4-35B-A3B` routed experts with **zero host-device copies**, paired with pinned-memory async prefetch (`cp.async` + Bronze Dial double-buffering) on 8 GiB RTX 3080!
4. **Fused `LoopedWSP` Weight-Space Iteration Kernel:**
   - Keep looped block weights pinned in L2 / threadgroup memory across `T` recurrent weight-space iterations (`T = 2..8`), converting memory-bound decode (`AI ~ 1 FLOP/B`) into compute-bound arithmetic intensity (`AI ~ T FLOP/B`)! Prove exact arithmetic-intensity gain and register/SRAM budget on SM 8.6 and M1 Max!
5. **Exact Cycle / Bank-Conflict / Bit-Exact CPU Simulator & Lean 4.37.1 Invariants:**
   - Run a complete Python/C++ bit-exact simulator in your Cloud container verifying LUT-4/LUT-3 packing/unpacking, swizzle bank-conflict count (= 0!), online-softmax numerical stability, and roofline numbers.
   - Include ready-to-compile `Init`-only Lean 4.37.1 proofs certifying bit-pack bijectivity (`unpack(pack(x)) = x`) and 32-bank swizzle conflict-freedom!
