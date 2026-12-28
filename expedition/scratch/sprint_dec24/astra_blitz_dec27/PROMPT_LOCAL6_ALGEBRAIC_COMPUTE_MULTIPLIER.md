# Local Codex Astra Blitz #6: Exact Algebraic Compute-Multiplier Hunt — Structured Bilinear Tensor Rank & Exact Rational Coding/Packing Duals (CPU-Only C++ + Standalone `Lean 4.37.1`)

## Mission
Execute a **CPU-ONLY, PURE MATHEMATICAL / ALGORITHMIC COMPUTE-MULTIPLIER STRIKE** (ZERO GPU, ZERO ML training!) attacking the exact algebraic complexity of core linear-algebraic and coding primitives directly powering our `Moissanite-Labs` kernels (`SiliKernels` / `HoloSphere` / `SphereMap` / `Weft`):
- **Track 1 (Exact Structured Bilinear Rank via Local `g++ -O3` Flip-Graph Search):**
  Hunt for a **STRICT NEW EXACT RANK OR ADDITIVE-COMPLEXITY RECORD** (over $\mathbb{F}_2$ AND lifted to exact $\mathbb{Z}$ / $\mathbb{Z}[\frac12]$!) for one of the following high-leverage structured tensors (explicitly checking exact literature baselines so ZERO fake claims!):
  - **Symmetric / Gram product $A A^\top$** (e.g., $4\times 4$ by $4\times 4$ symmetric Gram tile, or $3\times 4 \times 3$ / $4\times 3 \times 4$ rectangular Gram — directly governs attention $Q K^\top$ / covariance / Hessian blocks!), OR
  - **Quaternion $2\times 2$ / $3\times 3$ GEMM** or **Complex $3\times 3$ / $4\times 4$ GEMM** (exact real-multiplication rank beating the naive / Karatsuba / Gauss-3-mul tensor-product bound!), OR
  - **Exact $4\times 4$ or $8\times 8$ Walsh-Hadamard-Fused Bilinear / Ternary-Weight $\{-1, 0, +1\}$ Matrix-Vector & Tile-GEMM CSE Decomposition** (proving exact minimum-addition & multiplication-free schedules for our `H16`/`H64` `SphereMap` kernels!).
- **Track 2 (Exact Rational Delsarte / Schrijver LP Dual Bounds for Low-Bit Spherical & Constant-Weight Quantization Codebooks):**
  Prove exact `fractions.Fraction` lower bounds on worst-case quantization/packing distortion for exact integer/binary/ternary/4-bit codebooks on $S^{d-1}$ (dimensions $d \in \{4, 8, 16, 24\}$), comparing our `H16`/`H64` signed-Hadamard LUT4 construction against the exact information-theoretic & lattice ($D_4, E_8, \Lambda_{24}$) optimum!

## Strict Host & Hygiene Rules
- **CPU ONLY, ZERO GPU / ZERO ML TESTING** (`CUDA_VISIBLE_DEVICES=""`).
- Cap threads to **2 threads max** (`OMP_NUM_THREADS=2`, max 2 C++ threads).
- **NO Mathlib `lake build`!** Standalone `Init`-only Lean 4.37.1 (`<500 MiB` RAM), verified with `lake build --wfail`, `#print axioms`, AND `$HOME/.local/bin/leanchecker --fresh` (`RC=0`).
- Work strictly inside `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local6_algebraic_compute_multiplier/`.

## Step 1: Fast Local C++ (`g++ -O3`) Flip-Graph & CSE Engine
1. Build a fast bit-packed C++ (`g++ -O3`, max 2 threads) flip-graph + reduction + plus-transition engine over $\mathbb{F}_2$ AND an exact Hensel / rational lifter to $\mathbb{Z}$ / $\mathbb{Z}[\frac12]$ (plus exact symbolic polynomial verification over $\mathbb{Z}$!).
2. Benchmark exact multiplication count, exact addition count (after exact greedy/exact CSE optimization!), AND exact `g++ -O3` integer/FP64 tile throughput vs textbook / Strassen / Gauss baselines.
3. Also verify EVERY tensor entry $\sum_{r=1}^R u_{ir} v_{jr} w_{kr} = T_{ijk}$ using **TWO zero-shared-code exact Python oracles** (`int` / `fractions.Fraction`, 0 mismatches!).

## Step 2: Standalone `Lean 4.37.1` (`import Init`) Formal Proof + `leanchecker --fresh`
Build a clean standalone `Init`-only Lean 4.37.1 package inside `local6_algebraic_compute_multiplier/deliverable/lean/` proving:
- The **EXACT algebraic bilinear identity** for your winning structured matrix/Gram/quaternion/Hadamard tile scheme over arbitrary commutative rings / integers (`forall A B : ...`, NOT merely one numeric instance!), AND
- Exact rank / addition-count certificate + any exact rational quantization/packing lower bound!
Verify with `lake build --wfail`, `#print axioms` (0 `sorry`, 0 custom axioms), AND `$HOME/.local/bin/leanchecker --fresh` (`RC=0`)!

## Step 3: Deliverable & Receipt
Stage a PR-ready `deliverable/` directory (`README.md`, `FINDINGS.md`, `SHA256SUMS` 100% OK, verbatim factor matrices $(U,V,W)$, C++ engine, dual Python oracles, Lean 4.37.1 proofs) and write a crisp receipt at:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local6_algebraic_compute_multiplier/ASTRA_LOCAL6_RECEIPT.md`
(Include: exact tensor & prior art baseline, exact rank & addition count, exact dual-oracle counts, Lean + `leanchecker` RC=0 receipts, `SOP-27` Why-Peel, and honest `N0/N1/N2` verdict!).
