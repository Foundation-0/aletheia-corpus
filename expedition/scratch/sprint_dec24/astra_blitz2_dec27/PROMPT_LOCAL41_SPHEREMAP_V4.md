# LOCAL41 — SphereMap v4 & Next-Gen Quantization Engine (Vertical-Collapse Smoothing + Cross-Industry Spherical/Manufacturing Geometry)

You are a frontier ML quantization mathematician, numerical linear algebraist, and kernel architect.
**Workspace:** Create and work ONLY inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local41_spheremap_v4_nextgen/`
(You may READ our existing local repos under `[REDACTED_SECRET:unix_home_path]/Projects/` to inspect our existing `SphereMap v3` / `SiliQuant` / `Weft` / `SiliKernels` conventions — NEVER modify any existing repo file! Write all new code, proofs, tests, and specs into your workspace and clean `deliverable/`.)
**CRITICAL HARDWARE RULE:** `CUDA_VISIBLE_DEVICES=""` (local GPU is PAUSED — ZERO PyTorch CUDA calls, ZERO multi-GB model downloads/loads!). Run all mathematical, numerical, synthetic-Hessian, and exact-arithmetic tests purely on CPU (`OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`).

## Post-Blitz Mission: Engineer `SphereMap v4` Ready to Deploy on Dory, Qwen4-MoE, Gemma-4, Nemotron-3.5, Inkling-2-Mini, Glimmer-1.5 & Mistral-5-Nano!
Design, prove, and CPU-verify the next-generation quantization & smoothing engine combining:
1. **Demolition Vertical-Collapse Smoothing (PI Insight #13):**
   - Formalize controlled building demolition (collapsing a multi-story structure strictly vertically with ZERO lateral displacement/shear) as an exact algebraic pre-quantization operator: given coupled transformer layer weights `(W_1, ..., W_L)` and Hessian/activation covariances `(H_1, ..., H_L)`, derive exact **orthogonal-shear-free / block-Schur-preserving layer-collapse transforms** (`P_l W_l Q_l`) that compress dynamic range vertically inside each channel/block with provably **zero cross-channel / cross-layer lateral error amplification** (comparing explicitly against SmoothQuant / QuaRot / SpinQuant / Hadamard rotations!).
2. **Cross-Industry Spherical & Manufacturing Geometry for LUT-4 / LUT-3 / LUT-2 Codebooks (PI Insights #13–#15):**
   - Strip labels (exact operators only!) from:
     (a) **Sports-ball geodesic/panel/dimple spherical packings** (optimal equal-area / minimal-energy spherical Voronoi cells on $S^{d-1}$),
     (b) **Precision ball-bearing / gyroscopic contact-stress & equal-load manifolds** (minimax contact-error spherical codes),
     (c) **Additive manufacturing (triply periodic minimal surfaces / gyroid / anisotropic layer-by-layer error diffusion)** and **Reductive manufacturing (CNC curvature-adaptive toolpath error bounds & exact subtractive residual quantization)**.
   - Synthesize these into **`SphereMap v4`**: an exact, closed-form/low-cost spherical-shell + radial-codebook quantizer (`LUT-4`, `LUT-3`, and mixed-precision `3.25-bit` / `4.25-bit`) strictly beating uniform `INT4`, `NF4`, `FP4`, and `SphereMap v3` on realistic heavy-tailed + outlier + MoE-expert synthetic weight distributions (calibrated to real transformer spectral/kurtosis statistics!).
3. **Exact Mathematical Guarantees + Ready-to-Run Post-Pause Code:**
   - Prove exact quantization-distortion upper bounds, vertical-collapse error-cancellation identities, and zero-lateral-drift invariants in `Init`-only Lean 4.37.1 (`import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms; verify with `lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`).
   - Write clean, vectorized, production-ready Python/NumPy + C++17 (`g++ -O3 -std=c++17 -Wall -Wextra -Werror`) reference implementation of `SphereMap v4` (quantizer, dequantizer, vertical-collapse smoother, LUT-4/LUT-3 packer) + rigorous matched-null / out-of-sample CPU benchmark comparing `SphereMap v4` vs `RTN-INT4`, `NF4`, `Hadamard+INT4`, and `SphereMap v3` across outlier regimes (`kurtosis 3..300`, MoE routed vs shared experts, GQA Q/K/V/O).
   - Write an exact **post-pause GPU/Metal drop-in benchmark & export spec** (`POST_PAUSE_GPU_BENCH_SPEC.md`) listing exact CLI commands to run immediately once GPU pause lifts on our RTX 3080 and M1 Max!
4. **Hygiene & Receipt:** Clean junk before `deliverable/SHA256SUMS` (`sha256sum -c` 100% OK), run `verify_apros_gate.py deliverable/README.md --dupes --strict`, and write receipt (<=40 lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local41_spheremap_v4_nextgen/ASTRA_LOCAL41_RECEIPT.md`.
