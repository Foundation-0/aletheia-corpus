# Task: Build & Formally Certify `SiliForge v1` — Unified 7-Model Forge Planner & SOP-22b 5-Pillar Braided Inference Engine (`LOCAL48_ULTRA`)

You are a frontier ML-systems, quantization, and formal-verification architect running strictly on CPU (`CUDA_VISIBLE_DEVICES=""` — local GPU is PAUSED!). Build a standalone, publication-grade, **100% locally runnable, CPU-verified, Lean 4.37.1 (`--fresh`) certified** deliverables package that unifies our Blitz-2 breakthroughs into ONE drop-in post-pause Model Forge + 5-Pillar Braided Inference Runtime!

## Workspace & Hard Constraints
- Confine ALL writes strictly inside:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local48_ultra_siliforge_7model_braid/`
- Clean shippable tree at `.../local48_ultra_siliforge_7model_braid/deliverable/`
- **ZERO GPU execution (`CUDA_VISIBLE_DEVICES=""`), ZERO PyTorch CUDA loads, ZERO model downloads!**
  - You MAY inspect (READ-ONLY!) our already-verified Blitz-2 deliverables in:
    - `local41_spheremap_v4_nextgen/deliverable/` (`SphereMap v4`)
    - `local42_post_transformer_loxo_avian_graph/deliverable/` (`Loxo-Rel` + Avian + Graph Co-Layer)
    - `local43_cartridges_trace_hkv_engine/deliverable/` (Cartridges + Trace + HKV)
    so your unified engine aligns cleanly with their exact contracts!
- **ZERO `mathlib` builds (`import Init` ONLY in Lean 4.37.1, verified via `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`).**
- **ZERO external prose leaks:** Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for ALL markdown files inside `deliverable/` (zero internal IDs like `LOCAL48`/`LOCAL41`/`LPI-`/`SOP-`/`sprint_dec24`/`aletheia`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, zero `/home/` paths, zero model/vendor/CLI names, zero em dashes, zero lowercase internal workspace paths!). Verify `verify_apros_gate.py <md> --dupes --strict` (`0` failures, `0` warnings).
- Use `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`, strict C++17 (`g++ -O3 -std=c++17 -Wall -Wextra -Werror` + ASan/UBSan test run!) + Python (`fractions.Fraction` + NumPy).

## Scientific & Engineering Deliverables

### 1. Exact Heterogeneous 7-Model Forge Planner (RTX 3080 8 GiB + Apple M1 Max 64 GiB)
- Implement an exact integer/rational (`fractions.Fraction`) discrete-convex layer bit-budget optimizer targeting our 7 priority open models:
  `Dory-8B`, `Qwen4-35B-A3B`, `Gemma-4`, `Nemotron-3.5-8B` (hybrid SSM/Mamba + Attention), `Inkling-2-Mini`, `Glimmer-1.5` (`14336`-width MLP), and `Mistral-5-Nano`.
- Enforce exact memory accounting (weights + scales + metadata + KV cache + runtime scratch) under `7.2 GiB` usable RTX 3080 VRAM (with hot/cold MoE expert split over PCIe) and `52.0 GiB` usable M1 Max unified memory at `L = 4096, 16384, 65536`.
- Include exact **Kurtosis-Gated `W80` Spherical / VQ Router** (selecting `W80` symmetry-reduced spherical product codebook on moderate-kurtosis layers `kappa <= 40` and K-means/residual VQ on extreme-kurtosis layers `kappa >= 80`, plus Demolition vertical-collapse Schur smoothing + `EquiQuant`/`Anti-Flip` monotonicity guard + SSM spectral-radius stability guard!).

### 2. SOP-22b Full 5-Pillar Braided Inference Engine & 16-Configuration Interference Audit
- Implement in strict C++17 + Python/NumPy a unified multi-pillar inference benchmark braiding:
  - **A:** Kurtosis-Gated `SphereMap v4` (`W80`/LUT-4/LUT-3) + `EquiQuant`/`Anti-Flip`
  - **B:** `ClockGate` certified quotient-clock early-exit adaptive depth
  - **C:** `Meridian` (`Loxo-Rel` + Deterministic Graph-Algebraic Co-Layer)
  - **D:** Programmable Cartridges + `HKV` compressed KV + `LoopedWSP` resident recurrence
- Run the **complete 16-configuration ablation matrix** across `>= 10` seeds on realistic synthetic multi-hop + dense-MLP + looped-attention workloads (`L = 64..2048`):
  - Explicitly demonstrate **destructive interference (clashes!)** when naive unguarded pillars are combined (e.g., quantization noise + `HKV` error shrinking `ClockGate` margin causing premature top-1 flips; naive quantization breaking `Meridian`'s discrete router; naive expert reassignment disrupting routes).
  - Explicitly demonstrate **exact guarded braiding & failure-mode cancellation** (tightening `ClockGate` margin by the exact compositional Lipschitz/contraction error bound $E = \frac{1-\rho^T}{1-\rho}(L_Q \varepsilon_Q + L_{KV} \varepsilon_{KV})$ + isolating the tiny router slice!) achieving **0 top-1 flips, 100% OOD graph accuracy, AND strictly multiplicative modeled speedup**!

### 3. Zero-Axiom Lean 4.37.1 Formalization (`import Init` Only, `leanchecker --fresh` PASS!)
- Formalize and verify in Lean 4.37.1 (`lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`):
  1. **Compositional Braided Soundness Theorem:** Under bounded quantization + KV perturbation $E$, if the guarded `ClockGate` margin satisfies $\Delta > 2E$ and the router margin satisfies $\gamma > 2\varepsilon_R$, then the braided engine preserves BOTH exact unhalted top-1 predictions AND exact deterministic graph routing!
  2. **Discrete Convex Bit-Allocation Optimality / Dominance Theorem** for heterogeneous mixed-precision budgets.
  3. **Exact Finite Clash Counterexample Theorem** proving that omitting the compositional $2E$ guard permits an adversarial flip under valid individual pillar tolerances!

### 4. Ready-to-Run Post-Pause Conversion Manifests (`FORGE_RUNBOOK.md`)
- Emit deterministic JSON forge manifests for all 7 models on both RTX 3080 and M1 Max + single-command post-pause conversion checklist (`FORGE_RUNBOOK.md`, honestly distinguishing verified synthetic/exact proofs from post-pause real checkpoint evaluation!).

## Packaging & Verification Checklist
- Self-contained `deliverable/` with `README.md`, `FORGE_RUNBOOK.md`, `BRAID_INTERFERENCE_REPORT.md`, `src/` (`cpp/`, `python/`), `lean/`, `tests/` (including tamper/corruption & clash rejection tests!), `results/` (16-config CSV/JSON + 7-model JSON manifests), `reproduce.sh`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK, zero junk/pycache/stray `.o`).
- Verify `verify_apros_gate.py --dupes --strict` (`0` failures, `0` warnings) on ALL markdown files inside `deliverable/`.
- Write a crisp `<= 35 line` receipt to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local48_ultra_siliforge_7model_braid/ASTRA_LOCAL48_ULTRA_RECEIPT.md`
  with exact 16-config braid summary (naive clash rate vs guarded 0-flip multiplier!), 7-model memory budgets, C++17/ASan/UBSan test status, Lean theorem count + `--fresh` status, `SHA256SUMS` count + manifest digest, and strict `apros` gate result.
