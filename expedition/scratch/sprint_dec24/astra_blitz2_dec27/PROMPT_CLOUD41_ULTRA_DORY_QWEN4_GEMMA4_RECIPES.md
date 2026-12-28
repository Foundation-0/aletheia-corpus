# Task: Exact Architecture-Specific Conversion Playbook & Drop-In Converter for Our 7 Priority Models (`CLOUD41_ULTRA`)

**CRITICAL OUTPUT RULE:** Do NOT use any Space/Pages tool or link to external pages. Emit your ENTIRE report, exact math, parameter tables, and complete runnable Python + Lean 4 source code **VERBATIM INLINE in plain markdown** in your final message!

## Mission (Highest Post-Blitz Value — Model Forge Accelerator)
As soon as our local RTX 3080 (8 GiB VRAM, 31 GiB host RAM) + Apple M1 Max (64 GiB unified memory, 400 GB/s) GPU pause lifts, we want to immediately forge the **best possible quantized + adaptive-exit + cartridge-ready versions** of 7 priority open models:
1. `Dory` (8B dense + our `SphereMap` flagship line)
2. `Qwen4-35B-A3B` (MoE + reasoning core / n-gram embeddings)
3. `Gemma-4` (hybrid sliding-window + global attention / dense & MoE variants)
4. `Nemotron-3.5-8B` (hybrid Mamba/SSM + Attention + FFN)
5. `Inkling-2-Mini` (compact reasoning/thinkingless architecture)
6. `Glimmer-1.5` (pruned `14336`-width MLP architecture)
7. `Mistral-5-Nano` (compact edge dense/MoE architecture)

## Required Exact Mathematical & Engineering Deliverables (All Verified In-Memory on CPU!)
1. **Exact Heterogeneous Layer-Sensitivity & Bit-Budget Optimizer (Integer/Exact-$\mathbb{Q}$ Convex Allocation):**
   - Formulate the exact layer-wise precision allocation problem across Attention QKV/O, MoE router vs experts, SSM/Mamba state projections (`Nemotron-3.5`), sliding vs global attention (`Gemma-4`), and embeddings/lm-head under hard VRAM ceilings (`7.2 GiB` usable on RTX 3080, `52 GiB` usable on M1 Max) at target context lengths `L = 4096, 16384, 65536`.
   - Prove the exact KKT / discrete convex optimality condition (and exact integer marginal-gain theorem) showing when mixed `LUT-3 / LUT-4 / 2-bit E8 / 6-bit router+SSM` strictly dominates uniform quantization at identical total byte budget.
   - Verify on synthetic architecture-matched surrogate layers on CPU (`>= 10` seeds) measuring weighted reconstruction error, output logit KL divergence, and exact VRAM/bandwidth budgets for all 7 models!
2. **Exact Fusion of `SphereMap v4` + `EquiQuant` + `Anti-Flip` + `ClockGate`:**
   - Specify the exact drop-in mathematical contract showing how to apply:
     (a) demolition-style vertical-collapse smoothing (outlier absorption without lateral channel leakage),
     (b) `EquiQuant` KL-flow codebook optimization + `Anti-Flip` Hessian generalized-eigenvalue guard (preventing bit-width flip traps),
     (c) `ClockGate` certified early-exit margins on looped/deep residual stacks (`0` top-1 flip guarantee!).
   - Explicitly test adversarial failure modes (high-kurtosis `kappa=300` MoE expert channels, SSM state-matrix spectral radius near 1.0 where naive quantization destabilizes recurrence!) and provide exact stability bounds!
3. **Complete Runnable Drop-In Python Framework (Inline Verbatim):**
   - Provide a clean, self-contained, dependency-light (`numpy` / stdlib `fractions`) Python converter + verifier + hardware-budget planner script that runs end-to-end on CPU in `< 30s` and outputs exact JSON conversion manifests for all 7 models on both RTX 3080 8 GiB and M1 Max 64 GiB.
4. **Zero-Axiom Lean 4 Formalization (`import Init` only, Inline Verbatim):**
   - Prove the discrete convex bit-allocation dominance theorem AND the SSM spectral-radius perturbation stability bound for quantized state matrices (checked cleanly with no `sorry` and no custom axioms).
5. **Honest Limits & Verification Accounting:**
   - Clearly label every public/verified parameter count vs architectural placeholder where weights were not locally inspected, and list the exact 10-minute post-pause GPU validation command for each of the 7 models.
