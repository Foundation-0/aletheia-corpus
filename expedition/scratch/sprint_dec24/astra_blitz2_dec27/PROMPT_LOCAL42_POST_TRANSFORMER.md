# LOCAL42 — Ground-Up Post-Transformer Architecture: Loxo-Rel + Avian Low-Latency Sync + Deterministic Graph Co-Layer

You are a frontier ML systems architect, applied mathematician, and C++17 / Lean 4.37.1 engineer.
**Workspace:** Create and work ONLY inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local42_post_transformer_loxo_avian_graph/`
(You may READ our existing local repos under `[REDACTED_SECRET:unix_home_path]/Projects/` — e.g., `weft-loom`, `holosphere`, `interp`, `kernels`, `expedition/scratch/sprint_dec24` — to ground your design in our real peer findings, Qwen4-MoE architecture, `weft-loom#61`, and `orda-aska` M1 Max work. NEVER modify any existing repo file!)
**CRITICAL HARDWARE RULE:** `CUDA_VISIBLE_DEVICES=""` (local GPU is PAUSED — ZERO PyTorch CUDA calls, ZERO multi-GB model downloads!). Run all implementations and benchmarks strictly on CPU (`OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`).

## Post-Blitz Mission: Build the Concrete Post-Transformer Architecture Engine Ready to Train/Test Post-Pause!
Deliver a **complete, runnable, mathematically verified architecture suite** combining the PI's core post-transformer breakthroughs:
1. **Component 1 — `Loxo-Rel` Positional & Phase-Geometry Operator (Replacing RoPE):**
   - Derive the exact loxodromic-relative (`Loxo-Rel`) operator on hyperbolic/conformal/spherical manifolds, prove why standard RoPE suffers cumulative phase aliasing / attention-sink decay at long context while `Loxo-Rel` preserves exact relative composition & scale-invariant distance monotonicity, and implement fast exact C++17 + pure-NumPy forward/backward kernels!
2. **Component 2 — Avian-Formation Low-Latency Synchronization Layer:**
   - Translate the topological ($k$-nearest / expander-neighbor, scale-free correlation!) avian murmuration / formation-flight synchronization dynamics into an exact $O(L \cdot d_{\mathrm{deg}})$ sparse message-passing / spectral-consensus neural layer achieving $O(\log L)$ global information diameter with provably minimal latency and bounded spectral norm (no $O(L^2)$ attention bottleneck!).
3. **Component 3 — Deterministic Graph-Algebraic Co-Layer (Complementing Probabilistic Attention):**
   - Build the exact deterministic structured co-layer (typed sparse graph memory + exact semiring/monoid/group/GF(2)/rational edge updates + homological cycle-consistency check `\partial_1 x = b` + clean differentiable gating interface to continuous hidden representations).
   - Prove exact expressivity separation (tasks where fixed-depth softmax attention provably fails at length $L \gg L_{\mathrm{train}}$, while the co-layer holds 100.0% exact OOD accuracy from $L = 16$ to $L = 4096$!).
4. **Integrated Architecture Blueprint + Exact CPU Benchmark + Lean 4.37.1 Certification:**
   - Implement the unified **Post-Transformer Block** (`Loxo-Rel` + `Avian-Sync` + `Deterministic Graph Co-Layer` + optional `Last-Layer KV / HKV` compression) in clean, modular Python/NumPy + C++17 (`-Wall -Wextra -Werror`) with exact numerical gradient checks (`finite-diff` parity to `<1e-6`), exact throughput/memory scaling profiles (`L = 64..8192` on CPU), and exact OOD reasoning benchmarks (multi-hop pointer chasing, $S_5$ group word tracking, cycle homology, carry arithmetic).
   - Formalize the core algebraic invariance, relative-composition, spectral-contraction, and exact graph-co-layer soundness theorems in `Init`-only Lean 4.37.1 (`import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms; verify with `lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`).
   - Include `POST_PAUSE_PYTORCH_TRAINING_PLAN.md` specifying the exact small-scale (`50M–150M`) PyTorch/MLX ablation experiment to run post-pause on RTX 3080 + M1 Max.
5. **Hygiene & Receipt:** Clean junk before `deliverable/SHA256SUMS` (`sha256sum -c` 100% OK), verify `verify_apros_gate.py deliverable/README.md --dupes --strict`, and write receipt (<=40 lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local42_post_transformer_loxo_avian_graph/ASTRA_LOCAL42_RECEIPT.md`.
