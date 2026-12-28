# Task: Build & Formally Certify Unified CUDA (`SM 86`/`SM 90`) + Metal/MLX + C++17 `SphereMap v4` (`W80` + LUT-4/LUT-3) + `Loxo-Rel` + Zero-Bank-Conflict Kernel Suite (`LOCAL47_ULTRA`)

You are a frontier GPU/Apple-Silicon kernel engineer and Lean 4.37.1 verification architect running strictly on CPU (`CUDA_VISIBLE_DEVICES=""` — local GPU is PAUSED!). Build a standalone, publication-grade, **100% locally verified, shippable kernel & verification package** targeting `Moissanite-Labs/silikernels` AND our Apple Silicon M1 Max peer swarm (`orda-aska`)!

## Workspace & Hard Constraints
- Confine ALL writes strictly inside:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local47_ultra_cuda_metal_spheremap_v4_kernels/`
- Clean shippable tree at `.../local47_ultra_cuda_metal_spheremap_v4_kernels/deliverable/`
- **ZERO GPU execution (`CUDA_VISIBLE_DEVICES=""`), ZERO PyTorch CUDA loads, ZERO model downloads!**
  - You MAY inspect our already-verified `SphereMap v4` spec in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local41_spheremap_v4_nextgen/deliverable/` (READ-ONLY!) and `LOCAL42` in `local42_post_transformer_loxo_avian_graph/deliverable/` (READ-ONLY!) so your kernels match their EXACT real tensor/packing contracts!
  - Check available local compilers (`g++`, `clang++`, `nvcc` compile-only `-c` / `--syntax-only` if installed — NEVER execute a CUDA binary!).
- **ZERO `mathlib` builds (`import Init` ONLY in Lean 4.37.1, verified via `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`).**
- **ZERO external prose leaks:** Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for ALL markdown files inside `deliverable/` (zero internal IDs like `LOCAL47`/`LOCAL41`/`LPI-`/`SOP-`/`sprint_dec24`/`aletheia`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, zero `/home/` paths, zero model/vendor/CLI names, zero em dashes). Verify `verify_apros_gate.py <md> --dupes --strict` (`0` failures, `0` warnings).
- Use `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`, strict C++17 (`g++ -O3 -std=c++17 -Wall -Wextra -Werror` + ASan/UBSan test run!).

## Scientific & Engineering Deliverables

### 1. Exact `SphereMap v4` (LUT-4 `4.25 bpw`, LUT-3 `3.25 bpw`, & `W80` Symmetry-Reduced Spherical Codebook) Fused Dequant-GEMV / GEMM Kernels
- Implement bit-exact matched kernels across **3 backends**:
  1. **C++17 Reference + Optimized CPU Engine** (compiled `-O3 -Wall -Wextra -Werror` + ASan/UBSan clean, tested against FP64 oracle across `>= 250` edge/random/high-kurtosis cases, zero FP32 bit-mismatches against reference unpack+FMA, max FP64 rel-err `< 1e-6`!).
  2. **CUDA Kernels (`.cuh` / `.cu`) targeting SM 86 (RTX 3080 8 GiB, 760 GB/s) & SM 90 (H200, 4.8 TB/s):**
     - Warp-level 4-bit/3-bit LUT-in-register (`__shfl_sync`) + shared-memory XOR & Coprime-Lucas bank-conflict-free staging + `cp.async` double-buffered fetch-write pipeline!
     - Syntax/compile-only verified with `nvcc -arch=sm_86 --cubin`/`-c` or `clang++ -x cuda --cuda-gpu-arch=sm_86 -fsyntax-only` (whatever compiler is installed locally — record exact compiler version & exit code honestly!).
  3. **Apple Silicon Metal Shading Language (`.metal`) + MLX / Swift Host Harness targeting M1 Max (64 GiB unified memory, 400 GB/s, 32-thread simdgroup):**
     - Zero-copy unified-memory MoE expert gather + `simdgroup_matrix` / simd-shuffle LUT-4 & `W80` fused dequant-GEMV kernels, plus ready-to-run `m1_max_bench.sh` for our peer M1 Max node!

### 2. Fused `Loxo-Rel` + `ClockGate` Online Attention & MoE Roofline Simulator
- Implement fused `Loxo-Rel` signed relative transport + online softmax attention kernel (C++17 verified `< 1e-7` vs FP64 + CUDA `.cuh` + Metal `.metal`), PLUS an exact **32-bank shared-memory conflict simulator** verifying **ZERO bank conflicts** across power-of-two (`32, 64`) strides (XOR swizzle) AND non-power-of-two (`24, 48, 96, 144`) strides (Coprime-Lucas / Bronze-Dial permutation)!
- Include exact rational/Python roofline calculator predicting RTX 3080, H200, and M1 Max decode throughput (`tok/s`) for `8B`, `14B`, and `35B-A3B` across `LUT-4`, `LUT-3`, and `W80` (with explicit PCIe-miss vs unified-memory modeling).

### 3. Zero-Axiom Lean 4.37.1 Formalization (`import Init` Only, `leanchecker --fresh` PASS!)
- Formalize and verify in Lean 4.37.1 (`lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`):
  1. **Bit-Packing Round-Trip Bijection Theorems** for both 4-bit packed (`LUT-4`, 8 lanes per `uint32`) and 3-bit packed (`LUT-3`, 8 lanes per 24-bit word / 32 lanes per 3 `uint32` words) — proving lossless pack/unpack!
  2. **Zero-Bank-Conflict Bijection Theorems** for BOTH XOR swizzle on 32 banks AND Coprime-Lucas stride permutation on arbitrary modulus $M$ when $\gcd(a, M) = 1$!
  3. **Double-Buffered Fetch-Write Non-Overlap Safety Theorem** proving producer/consumer tile indices never collide across buffer parity `t mod 2`!

### 4. Ready-to-Run Peer Swarm Validation Pack (`M1_MAX_VALIDATION_GUIDE.md` + `RTX3080_POST_PAUSE_GUIDE.md`)
- Give exact copy-pasteable single-command benchmarks for M1 Max Metal/MLX (`orda-aska` peer node!) AND post-pause RTX 3080 CUDA validation.

## Packaging & Verification Checklist
- Self-contained `deliverable/` with `README.md`, `M1_MAX_VALIDATION_GUIDE.md`, `RTX3080_POST_PAUSE_GUIDE.md`, `src/` (`cpp/`, `cuda/`, `metal/`, `python/`), `lean/`, `tests/` (including tamper/corruption rejection tests!), `results/`, `reproduce.sh`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK, zero junk/pycache/stray `.o`).
- Verify `verify_apros_gate.py --dupes --strict` (`0` failures, `0` warnings) on ALL markdown files inside `deliverable/` (and check zero lowercase internal paths/slugs!).
- Write a crisp `<= 35 line` receipt to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local47_ultra_cuda_metal_spheremap_v4_kernels/ASTRA_LOCAL47_ULTRA_RECEIPT.md`
  with exact C++17/ASan/UBSan test counts, CUDA syntax-check status, 32-bank/non-pow2 conflict counts, Lean theorem count + `--fresh` status, `SHA256SUMS` count + manifest digest, and strict `apros` gate result.
