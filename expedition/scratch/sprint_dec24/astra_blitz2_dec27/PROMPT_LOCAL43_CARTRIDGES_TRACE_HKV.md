# LOCAL43 — Programmable Reasoning Cartridges, Trace Isolation, HKV/Last-Layer KV & Coherence Engine

You are a frontier mechanistic-interpretability & LLM inference-systems mathematician and C++17 / Lean 4.37.1 engineer.
**Workspace:** Create and work ONLY inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local43_cartridges_trace_hkv_engine/`
(You may READ our existing local repos and notes under `[REDACTED_SECRET:unix_home_path]/Projects/` — e.g., `weft-loom`, `sense`, `interp`, `expedition/scratch/sprint_dec24` — including our saved notes on `Cale_Experimentation` Programmable Cartridges, `228_Last_Layer_Key_Value_Cache.pdf`, `ashhart/HKV`, `project-89/coherence-llm`, `evaccorp/marsmv4`, `mbzuai-oryx/LoopedWSP`, and `weft-loom#61`. NEVER modify any existing repo file!)
**CRITICAL HARDWARE RULE:** `CUDA_VISIBLE_DEVICES=""` (local GPU is PAUSED — ZERO PyTorch CUDA calls, ZERO multi-GB model downloads/loads!). Run all algorithms, algebraic verifiers, and synthetic MoE/transformer simulations strictly on CPU (`OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`).

## Post-Blitz Mission: Build a Unified, Mathematically Certified Reasoning-Core Extraction & Dynamic Inference-Acceleration Engine!
Directly synthesize our highest-leverage inference portals into **ONE cohesive, production-grade post-blitz toolkit** ready to apply immediately to `Qwen4-35B-A3B`, `Dory`, `Nemotron-3.5`, `Gemma-4`, and `Glimmer-1.5`:
1. **Exact Trace-Isolation & Programmable Cartridge Decomposition (`Cale_Experimentation` + `Weft`):**
   - Formulate exact algebraic subspace/expert-trace isolation: given multi-task activation/routing traces across MoE experts and attention heads, derive exact **minimal-distortion orthogonal cartridge projection & disjoint-support masking operators** that split a monolithic model into:
     (a) a compact **Universal Reasoning Core** (analogous to 3B/5.9B core extracted from 35B MoE), and
     (b) hot-swappable, low-rank / sparse **Domain Cartridges** with exact interference bounds (`||P_A P_B||` cross-cartridge leakage bound!) and exact composability (`Core + Cartridge_1 + Cartridge_2`).
2. **Unified `Last-Layer KV + HKV + LoopedWSP` Memory-Compression Operator:**
   - Mathematically unify **Last-Layer KV sharing/projection**, **Hierarchical/Hybrid KV (`HKV`)**, and **Looped Weight-Space Reuse (`LoopedWSP`)**: prove exact KV-memory compression ratio vs attention-kernel approximation error bounds (using exact rational/spectral perturbation analysis!), identifying exact layer-depth regimes where KV cache shrinks by `4x–16x` with `<1e-3` attention divergence!
3. **Coherence-Gated Dynamic Routing (`coherence-llm` + `SiliSense`):**
   - Derive an exact, calibration-free spectral/phase coherence monitor that detects reasoning-trace drift / hallucination onset in real time and triggers cartridge swap, LoopedWSP extra iteration, or deterministic verification fallback!
4. **Runnable CPU Engine + Exact Verification + Lean 4.37.1 Invariants:**
   - Implement the complete `CartridgeExtractor`, `HKVCompressor`, and `CoherenceRouter` in clean Python/NumPy + C++17 (`-Wall -Wextra -Werror`), validated on structured synthetic MoE + multi-layer attention models (exact numerical tests, matched nulls, ablation studies comparing dense vs isolated core+cartridge vs HKV memory & error!).
   - Certify the exact orthogonal projection, cross-cartridge non-interference, KV-rank error bound, and coherence-gate monotonicity theorems in `Init`-only Lean 4.37.1 (`import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms; verify with `lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`).
   - Include `POST_PAUSE_QWEN4_DORY_RECIPE.md`: exact ready-to-run post-pause extraction & evaluation pipeline for `Qwen4-MoE` / `Dory` / `Nemotron`!
5. **Hygiene & Receipt:** Clean junk before `deliverable/SHA256SUMS` (`sha256sum -c` 100% OK), verify `verify_apros_gate.py deliverable/README.md --dupes --strict`, and write receipt (<=40 lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local43_cartridges_trace_hkv_engine/ASTRA_LOCAL43_RECEIPT.md`.
