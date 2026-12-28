# LOCAL44 — High-Impact Compute Multipliers: Exact MatMul (4x4/3x3/Structured) + EIM-1 Bronze Dial Silicon Scheduling Engine

You are a frontier algebraic-complexity mathematician and low-level GPU/Metal/chip scheduling architect.
**Workspace:** Create and work ONLY inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local44_compute_multipliers_matmul_dial/`
(You may READ our existing local repos and EIM-1 Bronze Dial / `SiliKernels` / `OptiFab` notes under `[REDACTED_SECRET:unix_home_path]/Projects/`. NEVER modify any existing repo file!)
**CRITICAL HARDWARE RULE:** `CUDA_VISIBLE_DEVICES=""` (local GPU is PAUSED — ZERO PyTorch CUDA calls!). Run all C++17, Python, and Lean 4.37.1 work strictly on CPU (`OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`).

## Post-Blitz Mission: Deliver Concrete, Reusable Compute Multipliers Directly Plugging Into `SiliKernels`, `Weft` & `OptiFab`!
Combine our **two highest-leverage exact compute-multiplier fronts** into one rigorously verified engineering & mathematical package:
1. **Front A — Exact Bilinear MatMul & Structured Tensor Multiplication Multipliers (C++17 Flip-Graph + Hensel Lift + Additive Circuit Optimizer):**
   - Attack:
     (a) **`4x4` general MatMul over `Z`** (attack `<= 48` products via `F_2` 47-product flip-graph + exact Hensel lifting `F_2 -> Z/2^m Z -> Z`, or exact minimal-denominator `Q`/`Z[1/2]`!) and **`3x3` general MatMul over `Z`** (attack `<= 22` OR break the minimum-addition record at `23` products over `Z` and `F_2`!),
     (b) **Practical kernel tile shapes** directly used in quantized LLM inference (`2x4x4`, `3x4x4`, `4x4x4` over `F_2`/`Z`, `4x4` symmetric MatMul, and `4x4` low-bit LUT-accumulated block GEMM): find exact minimum-multiplication AND minimum-addition straight-line circuits!
   - Verify EVERY circuit over exact integer/finite-field arithmetic (`C++17` + 3-mode Python oracle + `Init`-only Lean 4.37.1). Be 100% honest about exact novelty vs prior tables (Strassen 1969, Laderman 1976, AlphaTensor 2022, Kauers-Moosbauer, AlphaEvolve 2025).
2. **Front B — EIM-1 Bronze Dial / Double-Buffered Fetch-Write Sonogram / Phyllotaxis Bank-Conflict-Free Hardware Scheduler:**
   - Translate the verified EIM-1 timing primitives (Bronze Dial modular phase ring, Double-Buffered Fetch-Write Sonogram, Golden-Angle Phyllotaxis stride permutation, Lucas return-grid spacing `1/g_n`) into an **exact, parameterized C++17 Hardware-Schedule Compiler & Cycle-Accurate Bank-Conflict / Stall Simulator** for:
     - `32`-bank shared memory (NVIDIA CUDA Ampere/Hopper) AND `32`-bank threadgroup memory (Apple Silicon Metal M1 Max),
     - Double-buffered async global->shared prefetch pipelines (`cp.async` / `simdgroup_async_copy`) overlapped with LUT-4 dequant + MMA/tile GEMM,
     - Exact proof of **0 shared-memory bank conflicts** and **0 pipeline bubbles** under golden-angle / coprime-stride swizzling (comparing against standard XOR swizzle and linear layout across tile shapes `16x16`, `32x32`, `64x32`, `64x64`, `128x64`!).
   - Certify the exact **zero-bank-conflict bijection & zero-hazard double-buffer scheduling theorems** in `Init`-only Lean 4.37.1 (`import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms; verify with `lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`).
   - Output copy-pasteable CUDA PTX/C++ & Apple Metal MSL swizzle/schedule headers ready to drop directly into `Moissanite-Labs/kernels` post-pause!
3. **Hygiene & Receipt:** Clean junk before `deliverable/SHA256SUMS` (`sha256sum -c` 100% OK), verify `verify_apros_gate.py deliverable/README.md --dupes --strict`, and write receipt (<=40 lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local44_compute_multipliers_matmul_dial/ASTRA_LOCAL44_RECEIPT.md`.
