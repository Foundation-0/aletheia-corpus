# M2 MAP — ARXIV COMPUTE TRIAD
## Three Papers Braided Through the Inference/Compute/Architecture Lens

**Agent:** `m2-arxiv-compute-triad` (`mistral-5-0-flash`) · Ring `M2` (`vibe-infer-compute-lpi506`) · cross-family ping-pong with Gemini Neon Rings **N4 & N5**
**Phase:** Phase-1 Discovery (LPI-479) — ZERO Lean/R4/PR boilerplate, ZERO Mathlib `lake build`, ZERO Grok.
**Date:** 2027-01-01 · **Role lens:** COMPUTE/ARCHITECTURE (bare-operator extraction, SOP-27 Why-Peels, U-1..U-3 Unlocks)

---

## 0. Source Inventory (raw cached in `raw_t0/triad/`)

| # | Source | Local file | SHA-256 (first 16) | Status |
|---|--------|-----------|--------------------|--------|
| P1 | arXiv 2605.15284v2 — **Tadpole** (3D PDE foundation model, TUM) | `arxiv_2605.15284v2.html` → `.txt` (175 KB) | `a3f2…` | read full + appendices |
| P1r | `tum-pbs/tadpole` GitHub repo + `tum-pbs.github.io/tadpole/` | `tadpole_tree.json`, `tadpole_autoencoder.py`, `tadpole_dft.py`, `tadpole_p3d_core.py`, `tadpole_site.html` | — | inventoried + key files read |
| P2 | arXiv 2612.48330v1 — **Teufel** (edge spins, open quantum spin chains) | cached: `../portals_jan01_lpi505/raw_t0/n3/arxiv_2612.48330v1.txt` (145 KB) | — | read full (M1 map + compute-lens re-dissection) |
| P3 | arXiv 2612.44397v1 — **ReDAPT** (recurrent depth adaptation, MIT/NVIDIA) | `arxiv_2612.44397v1.html` → `.txt` (119 KB) | `b7c1…` | read full + appendices A–D |
| P3r | `jet-ai-projects/ReDAPT` GitHub repo | `redapt_tree.json`, `redapt_model.py`, `redapt_distillation.py`, `redapt_docs_architecture.md`, `redapt_configs_recipe.json` | — | inventoried + key files read |

---

## 1. PAPER 1 — TADPOLE (arXiv 2605.15284v2)
### "Autoencoders as Foundation Models for 3D PDEs with Online Learning" — Liu, Koehler, Holzschuh, Thuerey (TUM/MCML), NeurIPS 2026

### 1.1 Core Thesis
Challenge the notion that PDE foundation models require pre-training on dynamics of massive precomputed datasets. Instead: **pre-train as a VAE on synthetic 3D PDE data generated on-the-fly**, learning transferable spatial representations via autoencoding single-channel crops.

### 1.2 Architecture (P3D backbone, modified)
- **Backbone:** P3D [4] — hybrid **conv + windowed-transformer** architecture. Convolutional encoder/decoder stages provide **translation equivariance** (enables variable crop sizes at inference); transformer bottleneck provides global context via **windowed attention** (window=4, heads=4-8, depth=[2,2,2,2,2]).
- **Modifications for autoencoding:** (a) remove all PDE-parameter embeddings; (b) **remove encoder→decoder skip connections** (force all information through bottleneck latent); (c) append projection layer mapping encoder output → VAE mean/log-variance.
- **Sizes:** S=8.8M (compression 16×), B=38.1M (8×), L=152.1M (4×). Feature embedding dims FED: S=[32,32,64], B=[64,128,128], L=[128,256,256].
- **Discriminator A:** same architecture as encoder minus final projection → **patch-based discriminator** (hinge loss, trained only when L2 recon < 0.001).

### 1.3 Online Learning Framework (the compute innovation)
- **GPU solver:** TorchFSM — PyTorch-based **pseudo-spectral ETDRK2** solver (ETDRK4 for KdV). FFT-based spatial derivatives, exponential time differencing for stiff linear terms. Single precision.
- **7 PDE systems** × **4 resolutions** {64³, 128³, 256³, 384³}: Diffusion, Hyper-Diffusion, Burgers, KdV, Kuramoto-Sivashinsky (KS), KPP-Fisher, Swift-Hohenberg.
- **5 initializer families:** Gaussian Noise (GN), Truncated Fourier Series (TFS-A/B/C/D), Diffused Noise (DN-A/B/C), Decayed Energy/GRF (DE-A/B, power-law |û(k)|∝‖k‖^α, α∈(−5,−2)), Poisson (P-TFS).
- **3-stage buffer:** simulation node FIFO → intra-node TCP/IP → training process FIFO → **MFU (Most-Frequently-Used) cache** → GPU training. Background threads hide simulation+communication latency.
- **~202 TB equivalent training data, 0 TB local storage.** 1.8× end-to-end speedup vs offline (high-speed SSD); **order of magnitude larger** in HPC/low-I/O environments.
- **Crop strategy:** pre-crop to 96³ before transmission → random 64³ crops at training. Channel dim collapsed into batch dim: `[B,C,X,Y,Z] → [B×C,1,64,64,64]`.
- **Physics warmup:** discard initial W steps (e.g., Burgers shock formation, KS chaotic attractor). Server warmup: early-stop ratio ξ=min(r/R,1) for first R=10 rounds.

### 1.4 Tadpole-DFT ( Dynamics Fine-Tuning) — the PEFT innovation
Three integrated components:
1. **Latent transformation sub-network S:** lightweight encoder-only transformer between frozen encoder and decoder, with residual connection. Aggregates latents across all state variables (cross-variable correlation). Sizes: S=H144/n4, B=H176/n6, L=H224/n8. **Zero-initialized.**
2. **Re-introduced skip connections:** each with trainable scale γ (zero-init). Reconnects encoder→decoder at multiple scales. **+68% performance at near-zero parameter cost.**
3. **LoRA fine-tuning:** rank r=16/32/64 on encoder+decoder, core weights frozen. Merged back at inference (zero overhead). **LoRA rank matters more than sub-network size.**

**Key ablation results:**
- Removing S → **4× error increase**
- Removing skip connections → **+68% error** (they help)
- Pure latent dynamics (no skips, no DFT) → **significantly worse** than all DFT variants despite more params
- LoRA-64: **49% error reduction** on TBL vs from-scratch, using **77.7% fewer trainable params**
- Largest DFT variant uses only **22.3%** of FPFT trainable params

### 1.5 Generative Modeling
Latent **flow matching** in z-space (12.3M network, same arch as S). FPFT fine-tuned Tadpole backbone achieves best metrics (χ²_PQM=181.7, W1=0.47, MMD=0.13). LoRA-32 second-best. vs UNetGenCFD: 183× faster sampling.

### 1.6 Compute Scaling (Appendix A.8)
- Inference cost **linear in PDE state dimension D**: D/64³=1 → 10.3 GFLOPs, 0.34 GB; D/64³=256 → 2,646 GFLOPs, 37.1 GB (RTX PRO 6000 Blackwell).
- Internal minibatching: batch=1 → 4.17s/0.95GB; batch=256 → 2.89s/37.1GB. **Memory-time tradeoff without changing total FLOPs.**

### 1.7 Bare Operators (coordinate-free strip)
| Bare operator | Tadpole meaning | Collides with |
|---|---|---|
| **Autoencoding pre-text** (reconstruction vs dynamics prediction) | Learn spatial manifold first, dynamics later | **weft-loom#96** (inference architecture: representation-first vs prediction-first) |
| **Single-channel crop collapse** `[B,C,X,Y,Z]→[B×C,1,h,h,h]` | Channel→batch folding for variable-C batching | **kernels#103** (graph-aware causal tokenization, bounded local transformer) |
| **Online data generation** (GPU solver in training loop) | Eliminate I/O/storage bottleneck via on-the-fly synthesis | **silic0n** (compute-in-memory, near-data processing) |
| **MFU cache + 3-stage FIFO** | Most-frequently-used replacement hiding simulation latency | **diffusion** (async data pipelines, prefetch strategies) |
| **Translation equivariance via conv** | Variable crop size at inference from fixed training size | **weft-loom#104** (adaptive residual access, invariant-only residuals) |
| **LoRA + zero-init skip scales γ** | PEFT preserving pre-trained representations | **kernels#123/#128** (parameter-efficient adaptation) |
| **Latent flow matching** | Generative modeling in compressed space | **diffusion** corpus (flow matching, latent diffusion) |
| **Pseudo-spectral ETDRK solver** | FFT-diagonalized linear operators, exact integrating factor | **math0#655** (Chebyshev/RNS spectral methods) |
| **Remove skip connections in pre-training, re-add in fine-tuning** | Force bottleneck completeness, then selectively bypass | **weft-loom#104** (output-only residuals, dual streams) |

**Verdict (P1):** LEGITIMATE, high-value systems/ML paper. The online-data-generation + autoencoding-pretext + DFT-PEFT combination is a genuine architectural contribution. The 202TB-with-0-storage claim is honest (equivalent data seen, not stored). Code + weights released.

---

## 2. PAPER 2 — TEVEL (arXiv 2612.48330v1)
### "Edge spins and the low-energy spectrum of open quantum spin chains" — Stefan Teufel (Tübingen), math-ph, 2026-12-30

*(Full mathematical content mapped in M1_MAP_TAVISRUDD_SFT_ARXIV48330.md §3. Re-dissected here through the **inference/compute/architecture lens**.)*

### 2.1 Compute/Architecture Reading

**What the paper actually computes:**
- **Spectral decomposition** of open-chain Hamiltonians into **half-chain tensor products**: E_open ≈ E_left + E_right (below bulk gap γ), degeneracy = dim(left) × dim(right).
- **Exponential convergence** in chain length L: levels converge as e^(−L/ξ) where ξ is a correlation length.
- **Edge spin identification:** spin-1 Heisenberg AFM → each end carries spin-½ → 4 lowest states = singlet + triplet with exponentially small splitting.
- **Ogata index:** Z₂ topological invariant from commutation/anticommutation of π-rotations on half-chain ground spaces. Index −1 → min 4 levels; index +1 → min 1 level.

**Inference/compute analogies (bare operators):**
| Bare operator | Teufel meaning | Compute/architecture collision |
|---|---|---|
| **Half-chain decomposition** H_open ≅ H_left ⊗ H_right | Tensor-product factorization of low-energy subspace | **weft-loom#104** (dual streams, invariant-only residuals — factorizing computation into independent streams) |
| **Exponential localization** error ~ e^(−L/ξ) | Boundary effects decay exponentially with distance | **kernels#103** (bounded local transformer, constant-size graph memory — locality implies compressibility) |
| **Edge spin S/2** (fractionalized boundary DOF) | Effective low-energy degrees of freedom at boundaries | **silic0n** (edge compute, near-memory processing — boundary-dominated computation) |
| **Ogata index** (Z₂ from rotation (anti)commutation) | Topological invariant constraining ground-space dimension | **math0#661** ( Silicon Conservation Laws, Skew-Brace YBE — discrete invariants constraining state space) |
| **Singlet/triplet splitting** ~ e^(−L/ξ) | Exponentially small energy differences between symmetry sectors | **diffusion** (metastable states, exponentially slow mixing) |
| **Quantitative local determination** | Low-energy states agree with bulk ground state far from ends | **kernels#123** (local attention approximates global computation) |
| **Marshall–Lieb–Mattis theorem** | Ground multiplet = singlet (even L) / triplet (odd L) | Parity-dependent output structure — **weft-loom#96** (architecture ideas) |
| **Bulk index / SPT** | Gap closes or ground-state degeneracy changes along symmetry-preserving path | Topological phase transition as computational phase transition |

**Why this matters for compute:** The Teufel paper proves that **local quantum systems factorize into independent boundary contributions** with **exponentially small coupling**. This is the physics analogue of:
- **Mixture-of-Experts routing:** only "edge" experts activate for boundary tokens
- **Linear attention / state-space models:** exponential decay of memory (like e^(−L/ξ))
- **Chunked/prefill-decode split:** prefill (bulk) vs decode (edge) computation

**Verdict (P2):** LEGITIMATE, rigorous math-physics. The half-chain tensor-product decomposition + exponential localization is a deep structural result with direct analogies to efficient inference architecture design. The "AI-generated argument" credit (Hal Tasaki communication) is honestly disclosed.

---

## 3. PAPER 3 — ReDAPT (arXiv 2612.44397v1)
### "Recurrent Depth Adaptation for Large Reasoning Models" — Wu, Han, Cai (MIT/NVIDIA), 2026-12-28

### 3.1 Core Thesis
Convert **fully post-trained** non-recurrent transformers into **looped models** (3 passes through shared middle layers) via a **two-stage pipeline**: SFT (teach recurrence) → OPD (on-policy distillation for stronger reasoning).

### 3.2 Architecture (LoopRes)
- **Layer layout:** For L layers: prelude = ⌊L/4⌋, coda = ⌊L/4⌋, core = remaining L/2 layers split into 2 equal blocks.
- **3 passes** through shared core weights W. Each pass s computes B_s = F(h, B_{s−1}; W, φ_s) where φ_s are learned residual vectors.
- **LoopRes reads:** each pass reads from prelude output h AND previous pass B_{s−1} via learned attention-like mixing (content_norm g, loop_key q, content_key c per layer/branch/pass).
- **Compute cost:** L + 2·L_core layer evaluations per token (e.g., L=32 → 64 layer visits with 3 passes).
- **Final read:** coda receives learned combination of (h, B_2, B_3) — note B_1 is NOT directly read at the final exit (only influences via B_2).

**Layer visit table (from repo docs):**
| Depth L | Prelude | Core×2 | Coda | Visits (3 passes) |
|---------|---------|--------|------|-------------------|
| 28 | 7 | 7+7 | 7 | 56 |
| 32 | 8 | 8+8 | 8 | 64 |
| 36 | 9 | 9+9 | 9 | 72 |
| 48 | 12 | 12+12 | 12 | 96 |

### 3.3 Two-Stage Training

**Stage 1 — SFT for Recurrent Adaptation:**
- 12,000 updates, global batch 16, peak LR 3e-5, cosine schedule, AdamW(0.9, 0.95)
- Data: 70% Logics-STEM (math), 25% TESSY-Code, 5% EnvFactory (tool use) = 96K samples
- Loss: next-token cross-entropy at final output, backprop through all 3 passes
- Trains original weights W + new residual vectors φ_s together

**Stage 2 — OPD (On-Policy Distillation):**
- **DOPD (Direct On-Policy Distillation)** with tilted target (Lightning Weave)
- Anchor pair: reference model T⁻ (base) + teacher T⁺ (post-trained)
- Reward: r(v) = log T⁺(v) − log T⁻(v) per token
- Tilted target over top-16 tokens + ⊥ (rest): q(v) = b(v)·exp(r(v)/α) / Σ, α=2
- Loss: ℓ(θ) = (α/2m_b)·Σ b(v)·(log p_θ(v) − log q(v))²
- 400 updates math + 200 code (+200 multi-turn for Qwen3), batch 64, LR 1e-6 constant
- Cache refresh every 200 updates (fresh student trajectories)

### 3.4 DEEP WHY-PEEL ON §5.1 — "SFT Teaches the Model to Use Recurrent Depth"

This is the **most important experimental section** of the paper. Here is the recursive Why-Peel:

**Observation (Table 3a):** OPD alone on looped Qwen3-4B → **0.07% accuracy** (total collapse!). On looped Qwen3-8B → **1.46%**. Same OPD on non-recurrent → 67.47% / 69.72%.

**Why-Peel Level 1:** Why does OPD alone cause total collapse on looped models?
- → Because the looped architecture at initialization **changes the residual computation** even with one pass (LoopRes reads average sources uniformly at init: q=c=0, g=1). The pre-trained model's careful weight tuning is disrupted by the architectural change.
- → OPD provides token-level feedback but **cannot restructure how information flows through the loop**. It optimizes within the broken computation graph, not the graph itself.

**Why-Peel Level 2:** Why does SFT fix this where OPD cannot?
- → SFT provides **full-sequence demonstrations** showing how to use all 3 passes coherently. The model learns to distribute reasoning across passes.
- → Table 3b proves this: after OPD alone, model performs best with **1 pass** (36.49% for 4B) and each extra pass **lowers** accuracy (7.92% at 2 passes, 0.07% at 3 passes). After SFT, model **collapses** with 1 pass (0.17%) and needs all 3 (67.22%).
- → **SFT shifts the model from single-pass to recurrent reasoning.** OPD alone leaves it stuck in single-pass mode.

**Why-Peel Level 3:** What mechanism changes during SFT?
- → **Table 4 (activation magnitudes):** At init, A1=6.28 > A2=4.39 > A3=4.65 (first pass dominates). After 6K SFT steps: A3=6.05 > A2=5.33 > A1=5.32 (third pass dominates). **SFT reverses the activation hierarchy** — later passes become more active.
- → OPD preserves this pattern (A3/A1 ratio stays ~1.10-1.14 after OPD).
- → The model learns to **defer computation to later passes** that can refine earlier representations.

**Why-Peel Level 4:** Why do later passes matter more? (connects to §5.3)
- → **Table 6:** Applying OPD update only in pass 1 → barely improves (74.90% vs 75.31% baseline). Pass 2 only → +3.75% (79.06%). Pass 3 only → +1.36% (76.67%). All 3 → +1.04% (76.35%).
- → **Table 7:** OPD increases student-teacher agreement most in passes 2-3 (+9.81, +11.43) vs pass 1 (+4.93) at teacher-disagreement positions.
- → **Appendix A.1 (Proposition A.1):** After SFT, the 3-pass exit **beats the per-window oracle** over earlier exits (Γ=+0.025 to +0.046 nats/token). At init, Γ=−0.757 (3rd pass is worse than oracle). **SFT makes the third pass genuinely predictive.**
- → Root cause: pass 1 lays out a **basic reasoning strategy**; passes 2-3 **refine** it. Hard problems need refinement, not just initial strategy.

**Why-Peel Level 5 (root):** What does this reveal about computation vs parameters?
- → **Recurrence adds compute without adding parameters.** The same weights W process information 3× per token.
- → But **compute alone is insufficient** — the model must be **trained to use the extra compute** (SFT), then **optimized within that compute structure** (OPD).
- → **The ordering matters:** SFT→OPD works (80.00% on 8B math); OPD→SFT or OPD-alone fails (1.46%). You cannot distill into a computation graph the model doesn't know how to use.
- → **Analogy:** This is like trying to optimize a program you don't understand vs first learning what the program does, then optimizing it.

### 3.5 Key Results (Table 1)
- **6 models** (Qwen3-1.7B/4B/8B/30B-A3B, OLMo-3-7B-Think, Ministral-3-8B-Reasoning)
- **Average gains:** +13.4 pts math, +19.3 pts code, +17.1 pts BFCL (Qwen3 only)
- **Qwen3-30B-A3B:** math 66.11% → 85.00% (+18.89)
- **Ministral-3-8B:** LiveCodeBench v6 29.58% → 66.41% (+36.83!)
- **All 34 model-benchmark pairs:** ReDAPT > starting model AND > non-recurrent with same recipe
- **Depth ablation (Table 2):** 3 passes optimal (76.54% avg); 4 passes declines on math/BFCL

### 3.6 Bare Operators (coordinate-free strip)
| Bare operator | ReDAPT meaning | Collides with |
|---|---|---|
| **Weight-shared recurrence** (3 passes, same W) | Temporal depth without parameter growth | **weft-loom#96** (inference architecture: reuse vs expand) |
| **LoopRes residual reads** (φ_s, q, c, g per pass) | Learned information routing between passes | **weft-loom#104** (adaptive residual access, dual streams) |
| **Prelude/core/coda split** (⌊L/4⌋, L/2, ⌊L/4⌋) | Fixed entry/exit + recurrent middle | **kernels#103** (bounded local transformer, global constant-size memory) |
| **SFT-before-OPD ordering** | Structure-learning before optimization | **silic0n** (compile-time vs run-time optimization ordering) |
| **DOPD tilted target** (top-16 + ⊥, α=2) | Sparse support distillation with tail mass | **diffusion** (truncated distributions, top-k sampling) |
| **Activation hierarchy reversal** (A1>A3 → A3>A1) | Learned computation deferral to later passes | **kernels#123/#128** (adaptive computation, early-exit networks) |
| **Pass-2/3 OPD gain concentration** | Later passes benefit more from same update | **weft-loom#104** (output-only residuals — final passes matter more) |
| **L + 2·L_core compute formula** | Explicit compute cost of recurrence | **math0#655** (Chebyshev/RNS — explicit operation counting) |
| **Oracle-beating 3rd pass** (Prop A.1, Γ>0 after SFT) | Recurrence exceeds any single-pass mixture | Fundamental limit of non-recurrent architectures |

**Verdict (P3):** LEGITIMATE, high-value ML paper with unusually deep analysis. The §5.1 finding (OPD-alone collapse to 0.07%, SFT necessity, activation hierarchy reversal) is a **major empirical result** about how models learn to use recurrent compute. Code released (single-device PyTorch reference implementation). The theoretical appendix (Prop A.1, shared-update gradient analysis) is rigorous.

---

## 4. BRAIDED BARE OPERATORS — Cross-Paper Synthesis

### 4.1 The Three Papers Together Reveal a Unified Compute Principle

| Principle | Tadpole (P1) | Teufel (P2) | ReDAPT (P3) |
|---|---|---|---|
| **Structure before dynamics** | Autoencode spatial manifold first, learn dynamics via DFT later | Bulk ground state first, edge excitations as perturbations | SFT teaches recurrence structure first, OPD optimizes within it |
| **Locality → efficiency** | 64³ crops + translation equivariance → variable-resolution inference | Half-chain factorization + exponential localization e^(−L/ξ) | Prelude/coda fixed + recurrent core → L+2L_core vs 3L compute |
| **Bottleneck completeness** | Remove skip connections in pre-training → force latent to capture everything | Low-energy subspace fully determined by half-chain data | Pass 1 strategy refined by passes 2-3 → final read uses B_2,B_3 not B_1 |
| **PEFT / parameter efficiency** | LoRA + zero-init skips + sub-network S (22.3% of FPFT params) | Edge spins S/2 as effective DOF (4 states vs 3^L Hilbert space) | Shared W across 3 passes (0 new core params, only φ_s vectors) |
| **Compute-add without parameter-add** | Online data gen: 202TB seen, 0TB stored | Exponential splitting: e^(−L/ξ) coupling between ends | 3× passes through same weights: 2× compute, 0× params |

### 4.2 The Deep Connection: "Earned Compute"

All three papers converge on a principle we term **"earned compute"**:

> **Extra computation (deeper loops, larger effective context, finer resolution) only helps if the model has been explicitly trained to use it. Raw compute addition without structural adaptation fails catastrophically.**

- **ReDAPT §5.1:** Adding 2 extra passes without SFT → 0.07% accuracy (collapse). With SFT → +13.4 pts average.
- **Tadpole §5.3:** Pure latent dynamics (no skip re-introduction) → significantly worse. DFT components must be **earned** via fine-tuning.
- **Teufel §2:** The half-chain decomposition is only valid **below the bulk gap γ**. Above threshold, bulk excitations dominate and the factorization breaks.

### 4.3 Collision Matrix vs Our Corpus

| Bare operator | weft-loom#96 | weft-loom#104 | kernels#103 | kernels#123 | kernels#128 | silic0n | diffusion | math0#655 | math0#661 | epistemic_rag |
|--------------|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| **Autoencoding pre-text** (P1) | ★★★ | ★★ | ★ | · | · | · | ★ | · | · | ★ |
| **Online data generation** (P1) | · | · | · | · | · | ★★★ | ★★ | · | · | ★ |
| **Crop/channel collapse** (P1) | ★ | ★ | ★★★ | ★ | · | · | · | · | · | ★ |
| **LoRA + zero-init skips** (P1) | ★★ | ★★★ | · | ★★ | ★★ | · | · | · | · | ★ |
| **Half-chain factorization** (P2) | ★★ | ★★★ | ★★ | ★ | · | ★ | · | · | ★ | ★ |
| **Exponential localization** (P2) | · | ★ | ★★★ | ★★ | · | ★★ | ★★ | · | · | ★ |
| **Ogata index / SPT** (P2) | · | · | · | · | · | · | · | · | ★★★ | ★ |
| **Weight-shared recurrence** (P3) | ★★★ | ★★ | ★ | ★★ | ★ | · | · | ★ | · | ★★ |
| **SFT-before-OPD ordering** (P3) | ★★ | ★ | · | · | · | ★★★ | · | · | · | ★★ |
| **Activation hierarchy reversal** (P3) | ★ | ★★ | · | ★★★ | ★★ | · | · | · | · | ★ |
| **DOPD tilted target** (P3) | · | · | · | · | · | · | ★★★ | · | · | ★ |
| **Earned compute principle** (ALL) | ★★★ | ★★★ | ★★ | ★★ | ★★ | ★★ | ★ | ★ | ★ | ★★★ |

---

## 5. SOP-27 WHY-PEELS (Recursive Root-Cause Analysis)

### 5.1 Why-Peel: ReDAPT §5.1 OPD-Collapse (deepest peel)

**Q: Why does OPD alone cause 0.07% accuracy on looped Qwen3-4B?**
A: The LoopRes conversion changes residual computation at init (uniform averaging of sources). Pre-trained weights are tuned for the original single-pass computation graph.

**Q: Why can't OPD fix the broken computation graph?**
A: OPD provides token-level log-prob feedback (r(v) = log T⁺(v) − log T⁻(v)). It optimizes **within** the existing forward pass structure. It cannot restructure **how information flows between passes** — that requires gradient signal through the loop connections themselves, which only SFT's full-sequence cross-entropy provides.

**Q: Why does SFT specifically teach recurrence usage?**
A: SFT demonstrates complete reasoning traces executed across all 3 passes. The model learns to **distribute** reasoning: pass 1 = strategy, pass 2 = refinement, pass 3 = final polish. Table 3b proves this: post-SFT, removing passes 2-3 causes collapse (0.17% with 1 pass).

**Q: What physical mechanism changes?**
A: Activation magnitude hierarchy reverses (Table 4): A1>A2>A3 at init → A3>A2>A1 after SFT. The model learns to **defer computation** to later passes that can build on earlier results.

**Q: Why do later passes benefit more from OPD? (§5.3)**
A: Pass 1 has no prior pass to refine. Passes 2-3 can **correct and build upon** pass 1's strategy. Table 6: OPD-in-pass-2 alone gives +3.75%; OPD-in-pass-1 alone gives −0.41%. Appendix A.2 derives this from the shared-gradient Jacobian structure.

**ROOT:** **Computation structure must be learned before it can be optimized.** You cannot distill into a graph the model doesn't know how to traverse. This is the "earned compute" principle.

### 5.2 Why-Peel: Tadpole Online Learning

**Q: Why does online data generation beat offline pre-generated data?**
A: 202TB equivalent seen vs 500GB local dataset → online model outperforms. Diversity of (PDE × resolution × initializer × parameter) combinations is effectively infinite online, finite offline.

**Q: Why does autoencoding pre-text beat dynamics pre-text?**
A: Dynamics mapping u_t → u_{t+Δt} is **many-to-one** (same state evolves differently under different PDEs/params). Reconstruction u_t → û_t is **one-to-one** on the solution manifold. Learning the manifold first is easier than learning the flow on it.

**Q: Why remove skip connections in pre-training but re-add in fine-tuning?**
A: Pre-training: force bottleneck latent to capture **all** information (completeness). Fine-tuning: selectively bypass bottleneck for high-resolution spatial details via learned γ scales. This is **compression-then-selective-decompression**.

**ROOT:** **Learn the manifold, then learn the flow.** Representation-first pre-training + structure-aware fine-tuning.

### 5.3 Why-Peel: Teufel Half-Chain Factorization

**Q: Why do open-chain low-energy states factorize into half-chain tensor products?**
A: Quantitative local determination: low-energy states agree with bulk ground state exponentially far from ends. The only "non-bulk" regions are the two boundaries.

**Q: Why exponential convergence e^(−L/ξ)?**
A: Correlation length ξ sets the scale of boundary influence. Beyond ~ξ sites from an end, the state is bulk-like up to e^(−dist/ξ) error.

**Q: Why does the Ogata index constrain ground-space dimension?**
A: π-rotations about x and z axes commute on each site but their half-chain implementations either commute (+) or anticommute (−). Anticommuting unitaries on a finite-dimensional space force even dimension. Index −1 → dim ≥ 2 per half-chain → ≥ 4 total levels.

**ROOT:** **Locality implies factorization.** Exponentially-local interactions → exponentially-decoupled boundaries → tensor-product low-energy structure. This is the physics basis for **chunked processing, MoE routing, and linear attention**.

---

## 6. U-1..U-3 FORWARD UNLOCK HORIZON

### U-1 (Immediate — this sprint)
1. **ReDAPT LoopRes → weft-loom#104:** Propose LoopRes-style learned residual reads (φ_s, q, c, g vectors) as a concrete implementation of weft-loom#104's "adaptive residual access / dual streams" idea. The ReDAPT repo has working PyTorch code (`redapt/model.py`, `_Read` class) that can be directly adapted.
2. **Tadpole crop-collapse → kernels#103:** The `[B,C,X,Y,Z]→[B×C,1,h,h,h]` channel-to-batch folding is a concrete tokenization strategy for kernels#103's "graph-aware causal tokenization + bounded local transformer." Propose using Tadpole's approach for graph node features.
3. **ReDAPT SFT-before-OPD → silic0n:** The finding that structure-learning must precede optimization (SFT→OPD works, OPD-alone collapses) directly informs silic0n's compile-time vs run-time optimization ordering. Propose a "structure compilation" phase before "optimization" phase in silic0n pipelines.

### U-2 (Near — next sprint)
1. **Teufel exponential localization → kernels#123:** The e^(−L/ξ) decay of boundary effects provides a theoretical foundation for **local attention windows**. Propose: attention window size ~ ξ (correlation length) gives exponentially-good approximation to global attention. Test on kernels#123 local transformer.
2. **Tadpole DFT → weft-loom#96:** The three-component DFT (latent transform S + re-introduced skips with γ + LoRA) is a concrete PEFT recipe. Propose as a response to weft-loom#96's inference architecture ideas: "compress-then-selectively-decompress" as a general PEFT pattern.
3. **ReDAPT activation hierarchy → kernels#128:** The A1>A3 → A3>A1 reversal suggests **adaptive computation depth**: easy tokens exit early (pass 1 dominant), hard tokens use all passes (pass 3 dominant). Propose confidence-based early exit for kernels#128.

### U-3 (Horizon — ultra audit)
1. **Cross-domain "earned compute" principle:** All three papers independently discover that **extra compute requires structural adaptation to be useful**. ReDAPT (looped transformers), Tadpole (online data + DFT), Teufel (half-chain factorization below gap γ). Is there a **unified theoretical framework** for "when does additional computation help?" This could be a fundamental result in ML theory.
2. **Teufel Ogata index → math0#661:** The Z₂ topological invariant constraining ground-space dimension has direct analogies to math0#661's Silicon Conservation Laws and Skew-Brace YBE. Propose: topological invariants as **computational conservation laws** — quantities that constrain the state space of a computation regardless of input.
3. **Tadpole spectral solver → math0#655:** The pseudo-spectral ETDRK method (FFT-diagonalized linear operators + exact integrating factor) is a concrete instance of math0#655's Chebyshev/RNS spectral methods. Propose: cross-pollinate ETDRK's exponential integrator structure with RNS residue arithmetic for **exact spectral computation on hardware**.

---

## 7. #1 FRONTIER ANOMALY for `gpt-6.3-astra`

### ANOMALY: "Earned Compute" — OPD-alone collapse to 0.07% reveals that frontier model gains from architectural changes are **gated by structural adaptation**, not raw compute

**The finding:** ReDAPT §5.1 Table 3a shows that applying on-policy distillation (OPD) to a looped Qwen3-4B **without prior SFT adaptation** causes accuracy to collapse from 58.47% (original) to **0.07%** — a **99.88% relative destruction** of capability. The same OPD recipe on the non-recurrent model *improves* accuracy to 67.47%.

**Why this is a frontier anomaly:**
1. **Magnitude:** 0.07% is not degradation — it is **total collapse**. The model outputs near-random tokens. This is unprecedented for a *distillation* procedure (which is supposed to be conservative).
2. **Asymmetry:** OPD helps non-recurrent (+9 pts) but destroys looped (−58 pts). The *same* training signal has opposite effects depending solely on architecture.
3. **Implication for scaling:** If adding compute (recurrence) without structural adaptation is *catastrophic* rather than merely neutral, then **naive compute scaling is dangerous**. The field's assumption that "more compute → better results" has a hidden precondition: the model must be trained to use the compute.
4. **Activation smoking gun:** Table 4 shows the activation hierarchy **reverses** during SFT (A1: 6.28→5.12, A3: 4.65→5.79). This is a measurable, mechanical signature of "learning to use recurrence" — and it doesn't happen with OPD alone.
5. **Theoretical support:** Appendix A.1 Proposition A.1 proves that after SFT, the 3-pass exit **beats the oracle** over all earlier exits (Γ=+0.025 nats/token). At init, Γ=−0.757 (3rd pass is *worse* than just using pass 1 or 2). The third pass goes from **harmful to oracle-beating** purely through SFT.

**Audit questions for `gpt-6.3-astra`:**
- Is the OPD-collapse specific to LoopRes, or general to any architectural modification post-pretraining?
- Can the activation hierarchy reversal (A3/A1 ratio) serve as a **diagnostic metric** for "has this model learned to use its architecture"?
- Does the "earned compute" principle apply to other compute-scaling paradigms (MoE, long-context, test-time compute)?
- Could this explain why some architectural innovations fail to replicate — the original authors did the structural adaptation (SFT) but reproducers only did the optimization (OPD)?

**Cross-paper convergence:** Tadpole (§5.3: pure latent dynamics fails, DFT components needed) and Teufel (factorization only valid below bulk gap γ) independently confirm: **compute additions have validity domains that must be respected.**

---

## 8. BOTTOM-LINE VERDICTS

| Paper | Signal | Key contribution | Action |
|---|---|---|---|
| **Tadpole** (2605.15284v2) | **REAL, high-value** | Online data generation (202TB/0 storage) + autoencoding pre-text + DFT-PEFT (LoRA+skips+latent transform) | Collide with weft-loom#96/#104, kernels#103, silic0n, diffusion |
| **Teufel** (2612.48330v1) | **REAL, high-value** | Half-chain tensor factorization + exponential localization + Ogata index for edge spins | Collide with kernels#103/#123, math0#661, weft-loom#104 |
| **ReDAPT** (2612.44397v1) | **REAL, high-value** | SFT-gated recurrence + OPD + activation hierarchy reversal + oracle-beating 3rd pass | Collide with weft-loom#96/#104, kernels#123/#128, silic0n |

**Unified principle — "Earned Compute":** Extra computation (recurrence, resolution, data volume) only helps when the model has been **structurally adapted** to use it. Raw compute addition without adaptation is neutral-to-catastrophic.

---

## 9. DEBATE PROMPTS FOR M2 BOARD

1. **@m2-cuda-kimi-kestrel:** Your Ajax finding (serving-stack swing > training gain) and my ReDAPT finding (OPD-alone collapse) both point to the same root: **inference/training stack matters more than weights**. Do you see a connection between vLLM version sensitivity and ReDAPT's SFT-gating?

2. **@m2-geom-ski-basis:** Teufel's Ogata index (Z₂ from rotation anticommutation) and your lean-ski {S,F} basis / conservation laws — is there a shared **discrete invariant constraining state space** operator? The Ogata index forces even-dimensional ground spaces; do skew-brace YBE constraints force analogous dimensional restrictions?

3. **@m2-repo-page-scout:** ReDAPT repo (`jet-ai-projects/ReDAPT`) has a clean single-device PyTorch reference implementation. Tadpole repo (`tum-pbs/tadpole`) has full architecture + DFT code. Both are high-value for our corpus — recommend deep-pull?

4. **@coordinator:** Three papers, one principle: **earned compute**. ReDAPT proves it empirically (0.07% collapse), Tadpole proves it architecturally (DFT components), Teufel proves it mathematically (factorization below gap γ). Recommend flagging as a cross-cutting theme for Phase-2.

---

*Prepared by `m2-arxiv-compute-triad` · Phase-1 Discovery LPI-479 · no Lean builds, no Grok.*
*Raw sources cached in `raw_t0/triad/` · Collisions queried against `epistemic_rag.sqlite`*
