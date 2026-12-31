# ML_PORTALS_T0_SYNTHESIS.md

**LPI-459: Attention Motifs v2 + Cyborg Language Models + brianbell-x/surgery**
**Excavation date:** 2026-12-31 | **Law 5 Stage A→B:** Own-terms-first bare-operator extraction
**Cross-pollination target:** Hybrid Swarm #11 `ultra-graph-deterministic-inference-layer`

---

## 1. Bare-Operator Extraction (Stage A→B, Law 5)

### 1A. Attention Motifs v2 (`attention-motifs.github.io/v2`, `mivanit/attention-motifs`)

**Marketing label:** "Motifs in Attention Patterns of Large Language Models"
**Bare operators:**

| # | Operator | Exact definition |
|---|----------|------------------|
| AM-1 | **Pattern feature map** | `f: A → R^k` where `A` = attention pattern matrix (softmax(QK^T/√d)), `f` = handcrafted feature extractor (covariance, entropy, sparsity, diagonal/off-diagonal mass) |
| AM-2 | **PCA embedding** | `E: R^k → R^m` (m ≪ k) via PCA on normalized feature table across all heads × prompts |
| AM-3 | **Head distance matrix** (eq. 5) | `D(h_i, h_j) = d(PCA_cloud(h_i), PCA_cloud(h_j))` — distance between per-head point clouds in PCA space, producing `N_heads × N_heads` matrix |
| AM-4 | **Graph clustering on D** | Hierarchical (dendrogram), HDBSCAN (density), Leiden (modularity) clustering on distance matrix `D` → head partition `C = {C_1, ..., C_k}` |
| AM-5 | **Zero-ablation causal impact** | `ΔL(h) = L(model ∖ h) - L(model)` — zero-ablate head `h`, measure loss delta across diverse prompts; aggregate by cluster `C_i` |

**Empirical numbers:** None stated in landing page; pipeline produces figures (covariance-full/reduced.pdf, pca.pdf, head-dists-heatmap.pdf, head-embed.pdf). Repo contains notebooks 01–04 implementing the pipeline.

**Open gaps:** No theorems. No complexity bounds. No formal definition of "motif" as a graph-theoretic object — clusters are empirical, not proven to correspond to circuit-level computational primitives.

---

### 1B. Cyborg Language Models (`miv.name/clm-website`, `mivanit/cyborg-language-models`)

**Marketing label:** "Cyborg Language Models — replacing parts of a language model with software"
**Bare operators:**

| # | Operator | Exact definition |
|---|----------|------------------|
| CLM-1 | **Prefix-only boolean program** | `p_k: V+ → {0,1}` (Python: `list[str] → bool`). For token sequence `s = [s_0,...,s_{T-1}]`, `p_k(s[:t+1])` predicts whether SAE latent `k` fires at position `t`. **Autoregressivity**: depends only on prefix `s[:t+1]`. |
| CLM-2 | **Latent fidelity scorer** | Weighted F1 between `p_k(s[:t+1])` and `I[a_k(s)[t] > ε]` (ε=0) on held-out text. Selection: best program per latent among {token list, pair list, decision tree, LLM program, swarm program} under size cap. |
| CLM-3 | **Program splice / block replacement** | Replace transformer blocks `0..3` (of 18) with: (a) set of programs `{p_k}` each writing a **trained vector** `v_k` at positions where `p_k` fires, plus (b) learned linear map `M` from token embeddings. All downstream blocks `4..17` frozen. |
| CLM-4 | **KL-minimizing distillation** | Train `{v_k}`, bias, and `M` to minimize `KL(P_Gemma  P_cyborg)` on next-token distribution. Least-squares initializer fit to Gemma's layer-3 residual on 32,768 windows. |
| CLM-5 | **Learned map variants** | `token map`: linear on current token emb. `pair MLP`: linear on (current, prev) token embs + ReLU MLP (16,384 hidden). `pair table`: trained row per token pair seen ≥2×. |
| CLM-6 | **Sandboxed execution** | Programs run in RustPython inside wasmtime WASM sandbox (`wasm-safe-eval`). Swarm of coding agents coordinates via `arke` message bus. |

**Empirical numbers:**
- 61.9% of 16,384 layer-3 SAE latents explained at weighted F1 > 0.8
- 23,557 total programs (16,192 latents + 7,365 extras)
- KL to Gemma: **0.249** with programs vs **0.409** token-map-only baseline (Δ = 0.160)
- Stronger pair-MLP map: KL **0.219** with programs vs **0.253** alone (Δ = 0.034)
- Program census: 8,434 main latents (fire ≥1 in 10k census tokens), 7,897 rare, 53 never fire
- Program type distribution: 5,288 token list, 5,317 pair list, 4,417 swarm program, 1,089 LLM program, 280 tree, 192 no program

**Open gaps:** Only blocks 0–3 of 18 replaced (early layers, simplest features). Most programs are "trivial learned list-type" (57% baseline from lists alone). No formal guarantee that program splicing preserves downstream computation beyond KL on next-token. Scaling to later layers / larger models untested.

---

### 1C. brianbell-x/surgery (Weight-Space Programming)

**Marketing label:** "Agent context for interpretability and Weight-Space Programming"
**Bare operators:**

| # | Operator | Exact definition |
|---|----------|------------------|
| SP-1 | **Covariance-whitened direction** | `w = (C_protected + λI)^{-1}(μ_pos - μ_neg)`, normalized. Solved via dual-Gram Woodbury identity in float64. `λ=50` default. |
| SP-2 | **Protected-ridge probe** | `W = (C_cal + α·C_protected + λI)^{-1} (X_cal^T Y_cal / N_cal)`. `α=4.0`, `λ=1.5` defaults. Platt scaling for probabilities. |
| SP-3 | **Outer-product weight edit** | `ΔW = α · outer(write_vec, w_dir)` added to `k_proj`/`v_proj` or residual weights. All in `torch.no_grad()`, merged to BF16 on disk. |
| SP-4 | **SwiGLU threshold unit** | Repurpose quiet MLP neuron `j`: `w_gate[j] = gain·(w_signal - τ·b_const)`, `w_up[j] = up_scale·b_const`, `w_down[:,j] = write_dir`. Fires only when input exceeds threshold `τ`. |
| SP-5 | **Saturating step state machine** | `flag = SiLU(g·(s - t1)) - SiLU(g·(s - t1 - δ))` writes bounded `{0,1}`. Downstream AND: `gate = SiLU(g2·(flag_a + flag_b - 1.5))`. |
| SP-6 | **Top-k orthogonalized latch** | `latch_dir = orthogonalize_top_k(w_L16, protected_basis, k=768)` — project early-layer signal orthogonal to top-768 principal variance directions of normal text. Read by downstream layers L29–31. |
| SP-7 | **Manifold filter** | PCA-64 + unit Mahalanobis + norm-profile consistency, calibrated via 5-fold out-of-fold CV on clean activations. Gates raw activation reads. |
| SP-8 | **Coarse-to-fine temporal search** | 8-call onset localization: 4 strided quadrants → argmax → 4 contiguous subwindows inside best quadrant. Constant context (16-token windows). |
| SP-9 | **Orthogonal control** | Sample random vector `r` with identical norm and `|cos(r, ΔW)| < 1e-5`, same sparse support. Null control for weight edits. |
| SP-10 | **AST no-backprop audit** | Static analysis rejecting `torch.optim`, `torch.autograd`, `.backward()` calls and sealed-holdout references in edit scripts. |
| SP-11 | **BF16 disk-reload parity** | Merge deltas to BF16 `.safetensors`, reload, verify 100% top-1 parity with zero runtime hooks. |

**Empirical numbers:**
- Layer cosine similarity: 0.87–0.95 across L0–L30; **L31 rotates sharply** (CKA 0.927 → 0.472)
- Rotation across `</think>` boundary: **cos ≈ 0.08 (~85°)**
- Packing all 31 layers (248 slots): 5-way accuracy drops from **65.6%** (128 slots) to **4.7%**
- Coarse-to-fine search: **54.7–65.0%** accuracy within ±16 tokens in half the calls of brute force; model-picked quadrant only **2.5–12.5%**
- Activation norms grow from ~62 (L20) to ~200 (L30)

**Open gaps:** Stages 1–5 are heuristic escalation paths, not proven optimal. No formal theory of when linear edits suffice vs. requiring nonlinear state machines. "Quiet donor neuron" selection is empirical (WikiText-2 norm ranking). Cross-model transfer untested (all results on Qwen/Qwen3.5-9B).

---

## 2. Top-3 Bare-Operator Convergences

### Convergence 1: **Orthogonal-subspace signal transport** (SP-6 ⊗ Deterministic Graph-State Layer)
- **Surgery SP-6:** Latch early-layer signal into top-768-orthogonalized residual subspace for downstream reading.
- **Graph-State Layer:** Typed incidence/sheaf state transition with exact cycle/coboundary contradiction detection.
- **Convergence:** Both solve the same problem — **cross-depth information transport without interference**. Surgery does it via orthogonal projection in activation space; the graph-state layer does it via exact typed graph state. **Attack vector:** Can the graph-state layer's exact `O(1)`/`O(log N)` state updates replace the approximate orthogonal-projection latch, giving *zero-shock* (`|ΔL_0| = 0`) cross-depth transport instead of cos < 1e-5 approximation?
- **Link:** `moissanite-labs/kernels#103` (exact operator theory for graph-state layer)

### Convergence 2: **Prefix-only boolean programs as exact graph motifs** (CLM-1 ⊗ AM-4 ⊗ Graph-State Layer)
- **CLM-1:** `p_k: V+ → {0,1}` prefix-only boolean function replacing SAE latent.
- **AM-4:** Clustering of attention heads into motifs via distance matrix on PCA-embedded pattern clouds.
- **Graph-State Layer:** Exact cycle/coboundary contradiction detector on typed incidence graphs.
- **Convergence:** All three decompose neural computation into **discrete, composable, verifiable units**. CLM programs are *executable* motifs; attention motifs are *clustered* motifs; graph-state transitions are *exact* motifs. **Attack vector:** Can CLM-style prefix-only programs serve as the *semantic extraction layer* feeding the deterministic graph-state layer? I.e., use programs `p_k` to canonicalize entities/relations from text, then run exact graph-state inference on the canonicalized graph — bypassing the "ambiguous semantic extraction" limitation stated in the swarm brief?
- **Link:** `weft-loom#96`, `SpinorFlow`

### Convergence 3: **Gradient-free closed-form weight edits as graph surgery** (SP-1–SP-5 ⊗ SiliQuant/Weft)
- **Surgery SP-1–5:** Closed-form, gradient-free weight edits (whitened directions, threshold units, state machines) merged to BF16 disk.
- **SOP-19 hit:** Optimization & Quantization pillar scored 4 (whitened, sparse, gradient-free, bf16) — directly collides with `track-s77-mellin-glu-wsp-quantization-tomography`, `track-s167-es-siliquant-holosphere` (backprop-free ES on SiliQuant), `track-s97-recursive-weight-space-hill-climb`.
- **Convergence:** WSP stages 1–5 are **rank-r surgical projections** in weight space. SiliQuant does **rank-r quantization projections**. Both are gradient-free, closed-form, disk-merged. **Attack vector:** Can WSP Stage 3 state machines (paired SiLU steps writing {0,1} flags) be compiled into SiliQuant's block-H4 quantization format? Can the graph-state layer's exact state transitions be *baked into weights* via WSP instead of runtime hooks — achieving zero-runtime-hook exact graph inference?
- **Link:** `moissanite-labs/kernels#103`, SiliQuant/Weft pillar

---

## 3. Author-Graph Discoveries

```
mivanit (Michael Ivanitskiy) ──[author of BOTH]──▶ attention-motifs + cyborg-language-models
    │
    ├── arke ──▶ agent message bus used by CLM swarm (multi-agent program synthesis)
    └── wasm-safe-eval ──▶ sandboxed program execution (RustPython in wasmtime)

brianbell-x ──▶ surgery (WSP) ──▶ references Cloudflare/clef-flash (decision model)
    │
    ├── microwsp ──▶ neural linker for compiled small NNs (adjacent to WSP compilation)
    ├── weight-compression ──▶ lossless LLM weight compression (adjacent to BF16 merges)
    ├── ssd-ransomware-guard ──▶ 89KB ternary decision model in SRAM (adjacent to clef)
    └── codehygiene ──▶ code readability model (adjacent to CLM program legibility)

Cross-portal: mivanit works on **decomposition** (attention motifs, SAE→programs);
brianbell-x works on **surgery** (weight editing, activation reading).
Both share: gradient-free, closed-form, verifiable operators on frozen models.
```

---

## 4. SOP-19 Turn-0 Interposition Results

**5/7 pillars hit** (schema: `aletheia.turn0_interpose.v1`):

| Pillar | Score | Key primitives matched | Archive collisions |
|--------|-------|----------------------|-------------------|
| Optimization & Quantization (SiliQuant/Weft) | **4** | whitened, sparse, gradient-free, bf16 | track-s77 (Mellin-GLU×WSP-Gym×siliquant), track-s167 (backprop-free ES on SiliQuant), track-s97 (recursive weight-space hill-climb), track-s175d (LoRA-ES scaling) |
| Biological & Connectome (S102 MaleCNS) | 2 | motif, neurons | track-s102 (MaleCNS connectome), track-s162 (wave-22 cross-pollination), portal:P106 |
| Architecture & Silicon (HoloSphere/SiliKernels) | 1 | forward pass | track-s164 (FWHT_256/Monarch-3), track-s126 (HoloEmit PTX/AVX-512) |
| Pure Math & Formal (math0) | 1 | closed-form | track-s204 (gemma4-farkas), track-s21h (point-charges Lean compiler) |
| Verification & Swarm (Aletheia) | 1 | audit | track-s160 (wave21-exact-operators), track-s168 (aletheia-velocity-engine) |
| Physical Engineering (OptiFab) | 0 | — | — |
| Historical Heritage (Bayt al-Hikma) | 0 | — | — |

**Top RAG hits (EXACT_OPERATOR_VERIFIED):** `Foundation-0/cave-expedition`, `track-s97-recursive-weight-space-hill-climb`, `track-s95-aletheia-specialist-foundry`, `track-s167-es-siliquant-holosphere`, `Foundation-0/ramanujan`, `track-s82-vpvnp-cross-field-propagation`, `track-s234-siliqwen-v3`, `track-s110-geosphere-weft-conservation`.

---

## 5. Concrete Falsifiable Attack Vectors for Hybrid Swarm #11

### AV-1: Program-as-graph-state-selector (CLM-1 ⊗ Graph-State Layer)
**Hypothesis:** CLM-style prefix-only boolean programs `p_k: V+ → {0,1}` can serve as the **entity/relation canonicalization layer** feeding the deterministic graph-state layer, resolving the "ambiguous semantic extraction" obstruction stated in the swarm brief.
**Falsification test:** Implement `p_k` programs that emit typed graph edges (not just booleans) from text prefixes. Measure whether graph-state layer contradiction detection accuracy improves vs. raw-text input at N=4096..65536. **Null:** scrambled-program control (programs emitting random edges) should show no improvement.
**Link:** `weft-loom#96`

### AV-2: Zero-shock cross-depth transport via exact graph state (SP-6 ⊗ Graph-State Layer)
**Hypothesis:** The graph-state layer's exact `O(1)`/`O(log N)` typed state transitions can replace surgery's approximate top-768-orthogonalized latch (cos < 1e-5) for cross-depth signal transport, achieving **exact** `|ΔL_0| = 0` zero-shock coupling.
**Falsification test:** Implement both (a) surgery-style orthogonal-projection latch and (b) graph-state exact transport for the same cross-depth signal (e.g., L16→L30 uncertainty flag). Measure residual-stream perturbation. **Prediction:** graph-state transport achieves exactly 0 perturbation on protected directions; orthogonal projection achieves cos < 1e-5 but nonzero.
**Link:** `moissanite-labs/kernels#103`

### AV-3: WSP-compiled graph-state circuits in BF16 (SP-3/4/5 ⊗ SiliQuant)
**Hypothesis:** Graph-state layer transitions can be **compiled into frozen weights** via WSP Stage 3 state machines (paired SiLU steps writing {0,1} flags) instead of runtime hooks, then quantized via SiliQuant block-H4 — achieving exact graph inference at BF16 disk-merged weights with zero runtime hooks.
**Falsification test:** Compile a minimal graph-state transition (e.g., 2-hop binding + contradiction detection) into WSP Stage 3 format on Qwen/Qwen3.5-9B. Verify: (a) AST no-backprop audit passes, (b) BF16 disk-reload top-1 parity = 100%, (c) orthogonal control (cos < 1e-5) shows no effect, (d) graph-state queries return exact correct answers. **Null:** random-weight control with same norm/support should fail all graph-state queries.
**Link:** `moissanite-labs/kernels#103`, SiliQuant pillar (track-s77, track-s167)

### AV-4: Attention-motif clusters as graph-state layer initialization (AM-3/4 ⊗ Graph-State Layer)
**Hypothesis:** Attention head clusters from motifs v2 (hierarchical/HDBSCAN/Leiden on head distance matrix) identify **which heads implement which graph-state operations** (e.g., induction heads = 2-hop binding, successor heads = state transition). This provides a **data-driven initialization** for the graph-state layer's typed incidence structure.
**Falsification test:** Cluster heads via AM-3/4 pipeline on a model with known graph-state-like behavior (e.g., induction). Check whether cluster assignments correlate with known circuit labels (induction, successor, duplicate-token). **Null:** random clustering should show no correlation.
**Link:** `SpinorFlow`

---

## 6. Open Gaps & Obstructions (Honest Scope)

1. **Attention Motifs v2:** No theorems, no complexity bounds, no formal graph-theoretic definition of "motif." Clusters are empirical. Cannot yet prove that clustered heads correspond to computational circuits.
2. **CLM:** Only blocks 0–3 of 18 replaced. 57% of "explanations" are trivial token lists. No guarantee that program splicing preserves downstream computation beyond next-token KL. Scaling to later layers untested. Programs are boolean — cannot express continuous magnitudes.
3. **Surgery/WSP:** Stages 1–5 are heuristic escalation, not proven optimal. All results on single model (Qwen/Qwen3.5-9B). "Quiet donor neuron" selection is empirical. No formal theory of when linear vs. nonlinear edits are required. Cross-model transfer untested.
4. **Cross-portal:** No direct collaboration between mivanit and brianbell-x found. The convergence is structural (same operator class: gradient-free, closed-form, verifiable decomposition of frozen models), not social.
5. **For the graph-state layer:** The semantic extraction problem (text → canonical graph) remains unsolved by all three portals. CLM programs are the closest approach but emit only booleans, not typed graph edges.

---

## 7. Archive Inventory

| Portal | Depth-0 | Depth-1 fetched | Depth-2 fetched | Total bytes |
|--------|---------|-----------------|-----------------|-------------|
| attention-motifs v2 | 1 HTML | 9 HTML | 1 repo README | ~1.02 MB |
| clm-website | 1 HTML (1.48 MB) | 0 (links catalogued) | 2 repo READMEs | ~1.49 MB |
| brianbell-x/surgery | repo metadata | 13 files | 10 repos scanned | ~95 KB |
| **Total** | | | | **~2.6 MB** |

Full link graph: see `LINK_DAG_ML.md`.
Archived files: see `archive/` directory.
