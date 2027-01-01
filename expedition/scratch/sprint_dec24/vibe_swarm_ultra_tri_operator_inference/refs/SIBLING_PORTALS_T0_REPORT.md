# SIBLING_PORTALS_T0_REPORT.md

**LPI-459: Sibling Portal Excavation — `brianbell-x/{microwsp,weight-compression}` + `mivanit/{cyborg-language-models,attention-motifs}`**
**Excavation date:** 2026-12-31 | **Law 5 Stage A→B:** Own-terms-first bare-operator extraction
**SOP:** SOP-9 (branches+PRs via `gh api`) / SOP-10 (sibling repo scan) / SOP-19 (Turn-0 interposition)
**Cross-pollination target:** Hybrid Swarm #11 `ultra-graph-deterministic-inference-layer`

---

## 0. Repo Inventory (SOP-9/10)

| Repo | Private | Lang | License | Stars | Branches | Open PRs | Total PRs | Default HEAD SHA |
|------|---------|------|---------|-------|----------|----------|-----------|------------------|
| `brianbell-x/microwsp` | false | Python | MIT | 0 | 1 (`main`) | 0 | 0 | `083a1e4c7fcdd75c4049106a117eceb90afed146` |
| `brianbell-x/weight-compression` | false | HTML | Apache-2.0 | 0 | 3 (`main`, `fix/restore-public-site`, `claude/mobile-optimization-2ynx4g`) | 0 | 1 | `ca370901d0a83d7830266a1c408e615c09d726cc` |
| `mivanit/cyborg-language-models` | false | Python | GPL-3.0 | 6 | 1 (`main`) | 0 | 0 | `7228fff942788148da6064c39a54459b390f84f4` |
| `mivanit/attention-motifs` | false | Jupyter | GPL-3.0 | 5 | 4 (`main`, `dev-ablations`, `dev/server-idk`, `dependabot/uv/uv-c6c07269b9`) | 2 (#1 dev-ablations, #2 dependabot) | 2 | `25714a356a2ca40033003dd0d7536016dcd2bb65` |

**Branch notes:**
- `weight-compression`: `fix/restore-public-site` is byte-identical to `main` (ahead=0, behind=0). `claude/mobile-optimization-2ynx4g` is a separate site layout (mobile-optimized landing page, no Split12 content).
- `attention-motifs`: `dev-ablations` is **453 commits ahead** of `main` — adds `clustering.py` (HDBSCAN + Leiden), `pattern_types.py`, `s4c_clustering.py`, `s6_clustered_embed.py`, `s7_ablation.py`, full ablation pipeline. This is the active development branch. `dev/server-idk` shares no common ancestor with `main`.

---

## 1. Bare-Operator Extraction (Stage A→B, Law 5)

### 1A. `brianbell-x/microwsp` — Portable 4-Primitive Neural ABI (`microwsp-1.0`)

**Marketing label:** "Tiny file format, dual Python/JS runtime, and neural linker for compiled small neural networks"
**Bare operators:**

| # | Operator | Exact definition |
|---|----------|------------------|
| MW-1 | **Byte-grid encoder** | `encode_byte_grid(text, cols=128, tab_width=2) → (L, C) uint8`. UTF-8 bytes split on `\n`/`\r\n`/`\r`, tabs expanded, NUL→space, truncate/pad to `C`. Sole input boundary. |
| MW-2 | **5-trit ternary packing** | Weights in `{-1,0,+1}`. Map `t → d = t mod 3` (`0→0, +1→1, -1→2`). Pack 5 digits/byte: `byte = d0 + 3·d1 + 9·d2 + 27·d3 + 81·d4` (3⁵=243 ≤ 256). Unpack: `d_k = floor(byte/3^k) mod 3`, `t_k = ((d_k+1) mod 3) - 1`. Optional per-column float32 scale. |
| MW-3 | **`byte_conv_prefix`** | Token emb `(V,D_e)` + optional positional `col_emb` + 1D column conv (`pre_conv_w (K,D_e,D_pre)`, causal or same padding) + left-to-right **cumulative prefix sums** (`cumsum_col`, exclusive/inclusive) + gating (`gate1_w`). Exports per-character cell masks to `cell_bus`. Line pooling: `col_sum`/`col_max`/conv_banks → optional 2-layer MLP → write to registers `R`. |
| MW-4 | **`sparse_assoc`** | Deterministic **uint32 FNV-1a** hash (`h = ((h ^ b) * 0x01000193) mod 2^32`, offset `0x811C9DC5`) + binary search over sorted `uint32` CSR tables (`sp_keys`/`sp_indptr`/`sp_cols`/`sp_vals int8 [-127,+127]` × float32 scale). 4 modes: `token_hash` (1/2/3-grams via `hash_combine`, skip-bigram window, SimHash `simhash_dim ∈ 0..64`), `byte_ngram`, `key_hash` (exact float32 bucket IDs `1..2^24`), `feature_assoc` (gated: `Y = (H@val_w) * gate_act(X@gate_w)`). |
| MW-5 | **`looped_state`** | Bounded recurrent sweep over lines (forward/backward, 1..8 passes). Vector state: `s = clamp(g_keep * s + u_t, state_min, state_max)`. Keyed slot memory `M (S, D_v)`: slot key rounding **`k = floor(float64(x) + 0.5)`**, `idx = (k-1) mod S`. Write modes: `accumulate` (`M[idx] += gv`), `overwrite` (`M[idx] = M[idx]*(1-w_gate) + gv`), `max`. Slot keep gate: `M *= sk`. |
| MW-6 | **`banded_attn_readout`** | Banded relative-offset **sink attention** `[-R_win..+R_win]`: logit = `b_rel[h, off+R_win] + (q[i]·k[j])/√D_k`, skip if `b_rel ≤ -1000`. Extra sink slot with logit `b_sink[h]`, value 0. Softmax over active offsets + sink → weighted `v` sum → `wo` projection. Optional FFN residual. Readout: per-line heads (`sigmoid(Z@line_w)`) + doc heads (`mean_max` or `line_probs_mlp` pooling). |
| MW-7 | **Neural linker** | `link(wsp_paths) → flat .wsp`: (a) disjoint register columns (`reg_shift_m = Σ_{j<m} num_regs_j`, add to all offsets), (b) recursive name dedup + prefixing (`<pfx>__`), (c) bit-for-bit array concatenation with shifted manifest offsets. **Zero cross-module interference: `max_abs_diff = 0.000000`** vs standalone. |
| MW-8 | **8 activations** | `linear`, `relu`, `sigmoid` (clip ±30), `tanh` (clip ±15), `clamp01`, `step`, `abs`, `hard_tanh` (clip ±1). All float32. |
| MW-9 | **Binary format** | 8-entry flat `.npz` ZIP (method 0 stored or 8 DEFLATE): `manifest.npy` (JSON), `trits.npy` (packed), `vecs.npy` (float32), `luts.npy` (256-byte norm tables), `sp_keys.npy` (uint32), `sp_indptr.npy` (int32), `sp_cols.npy` (uint16), `sp_vals.npy` (int8). |
| MW-10 | **Cross-runtime parity** | Py (NumPy) ↔ JS (`Float32Array`) max diff **`5.96e-08`** (1 float32 ULP). Target `< 1e-6`. Critical: slot-key rounding `floor(float64(x)+0.5)` on both sides (not `np.rint`/`Math.round`); JS uses `Math.imul` + `>>> 0` for uint32. |

**Empirical receipts (zero SGD, zero runtime regex/AST/eval):**

| Artifact | Size | Sparsity | Accuracy | Parity |
|----------|------|----------|----------|--------|
| `code_friction.wsp` | 7.47 KiB | 1,925 nz trits (91.46%), 309 CSR keys | 19/19 (100%) unseen obfuscated recall across 7+ langs, 0/19 clean-trap FP, bit-identical renaming invariance | Py↔JS 5.96e-08 |
| `agent_reflex.wsp` | 9.36 KiB | 453 nz trits, 792 CSR keys | 28/28 (100%) recall (prompt injection, multi-hop shell exfil, retry stalls), 0/27 benign FP (incl. 0/8 OWASP docs) | 1.68 ms Node @ 10L |
| `system0_bundle.wsp` (linked) | 14.48 KiB | — | 82-input linked interference = **0.000000** | 2.35 KiB smaller than 16.83 KiB sum (shared DEFLATE) |
| Raw-weight surgery (Track 4) | +23 B | **96/448,498 trits (0.0214%)** + 7/4,814 scalars | 3 infeasibility proofs (DPI pre-image collision, dead embedding row, harness truncation) + 3 feasible families closed, **0 Tier-1 regressions** | Node parity 3.7e-07 |

**Disproved literature claims (from WSP skill):**
1. Multi-circuit linking collapses via interference → **Solved**: disjoint registers + name prefixing → `0.000000` diff
2. Raw-byte zero-AST code analysis ≤32 KiB impossible → **Solved** at 7.47 KiB
3. System-0 agent reflexes need >KB → **Solved** at 9.36 KiB
4. Raw-weight surgery without compiler source fails zero-regression → **Solved** at 0.0214% trit edits
5. Exact Py↔JS parity requires integer-only arithmetic → **Disproved**: float32 achieves <1e-6

**Hard physics walls (honest scope):**
1. **Moravec Wall**: Fixed FNV-1a hash tables cannot generalize to OOV paraphrases or shell quote-splitting obfuscation
2. **DPI Wall**: Lossy pre-encoder transforms (byte-127 collision, `expandtabs` erasure, 128-col truncation) destroy information irreversibly — no weight tensor can separate identical byte grids
3. **Dense Superposition Wall**: Dense multi-thousand edits on 7B+ SGD weights degrade past ~3–5K edits (AlphaEdit)
4. **Sequential Slot-Loop Latency**: Keyed 256/512-slot `looped_state` sweeps execute line-by-line, cannot batch into one matmul (~196 ms Py / ~70 ms JS at 1000L)

---

### 1B. `brianbell-x/weight-compression` — Split12 Lossless BF16 Codec

**Marketing label:** "Research of losslessly compressing LLM weights — not quantize, not prune, shrink the exact bits"
**Bare operators:**

| # | Operator | Exact definition |
|---|----------|------------------|
| WC-1 | **Byte-split decompose** | BF16 word `w` (16 bits) → high byte `h = w[15:8]` (sign+exponent+top mantissa), low byte `l = w[7:0]` (raw mantissa). |
| WC-2 | **Top-K codebook (K=15)** | Histogram of high bytes across tensor → top-15 most frequent → `code_map[256]→uint8`. Non-top-K bytes are escapes. |
| WC-3 | **Byte-split encode** | Per weight: 4-bit codebook index (if high byte in top-K) or 4-bit escape flag + 8-bit raw high byte + 8-bit raw low byte. Per row: `R * ceil(log2(n_esc+1))` bits for escape positions. Codebook: `K*8` bits. |
| WC-4 | **Bit accounting** | `bits = n*4 + n_esc*8 + R*max(1,ceil(log2(n_esc+1))) + K*8 + n*8` where `n` = number of BF16 words. |
| WC-5 | **Regroup variant (K15 charged)** | `sym = ((w >> 15) << 8) \| ((w >> 7) & 0xFF)` → 512-symbol histogram (sign+exponent concatenated) → top-K. `bits = n*4 + n_esc*9 + R*ceil(log2(n_esc+1)) + K*9 + n*7`. |
| WC-6 | **Stream validator** | SHA-256 run-contract binding (repo+revision+evaluator+env-lock), checkpoint resume with per-shard stats-part SHA-256 verification, one-shard-at-a-time disk bound, per-tensor bit accounting JSONL. |
| WC-7 | **Tensor-core fragment kernel** | Decode packed planes directly into `mma.sync` operands (fragment-register decode), bypassing smem round-trip. Grouped MoE expert kernel. |

**Empirical numbers:**

| Metric | Value |
|--------|-------|
| Compression (byte-split, verified) | **24.967%** smaller, 12.005 bits/weight, 59,509 BF16 tensors bit-for-bit round-trip on GLM-5.2 753B |
| Compression (K15 regroup, estimate) | **30.168%**, 11.173 bits/weight (not yet a codec) |
| Serving @ 9B dev (A6000) | **9.32 vs 7.75 tok/s (+20.1%)** vs BF16 |
| Serving @ 9B dev (RTX 6000 Ada) | **21.3 vs 20.6 tok/s (+3.4%)** |
| Serving @ 753B (8× B300) | **14.93 vs 11.75 tok/s (+27.1%)**, resident weights −24.8% |
| Production SGLang retest (8× B300) | **73.6 vs 208 tok/s (64.6% slower)** — earlier baseline was harness artifact |
| MoE expert_w2 kernel (B300) | **0.80× BF16** (first sub-1.0× result, 13 tensor-core iterations) |
| Dense shapes | BF16 still wins everywhere (best 1.21–1.86× slower) — ~10–12 µs launch floor |

**Open gaps:** Dense-shape kernel parity unsolved. EAGLE verification-cycle 1.285× numerics/reduction-order factor unresolved. 4.442 GiB SGLang compatibility fallback remains. Raw kernel artifacts lost (reconstructed from ledgers only).

---

### 1C. `mivanit/cyborg-language-models` — Prefix-Program Canonicalization + Replacement

**Marketing label:** "Replacing parts of a language model with software"
**Bare operators:**

| # | Operator | Exact definition |
|---|----------|------------------|
| CL-1 | **Prefix-only boolean program** | `p_k: V+ → {0,1}`. Python signature: `feature(prefix: list[str]) → bool`. Autoregressive: depends only on tokens up to and including current position. Two kinds: `lists` (token set + (prev,cur) pair membership via `np.isin` on integer string codes) and `python` (arbitrary source, executed in RustPython inside wasmtime WASM sandbox). |
| CL-2 | **Weighted F1 scorer** | `wf1`: recall weighted by SAE latent activation strength (not just binary firing). Computed on held-out `val` fold never shown to program writers. |
| CL-3 | **Size-capped selection** | Size = gzipped bytes after AST docstring/comment removal (`ast.parse` → strip docstrings → `ast.unparse` → `gzip.compress(level=9)`). Among candidates under cap: best wf1 wins; tie (Δ<1e-12) → smaller; near-tie → prefer `lists` (most legible). |
| CL-4 | **Replacement model** | At one transformer layer, residual stream replaced by: `Σ_{firing p_k} W[latent_k] * on_value[latent_k] + bias + readout(token_emb)`. `W` initialized from SAE decoder, refit by least-squares against true residual, then KL-trained for 1 epoch. `on_value[latent]` = latent's mean activation. |
| CL-5 | **Readout variants** | `none`: programs alone. `embed1`: linear `x @ A + c` on current token embedding. `mlp2`: linear on `[current, prev]` token embs + `relu(x @ W1) @ W2` (one hidden layer). |
| CL-6 | **CSR mask storage** | Program firings stored as sparse CSR: `ptr (tokens+1)`, `idx (entries)`, `crashed (programs)`. BOS never fires. Block-wise build + join for memory-bounded construction. |
| CL-7 | **SHA-256 program verification** | Published programs fetched by URL, SHA-256 checked against recorded hash. Rendered lists parsed back via AST (`# renderer: list-membership-v1` header). |
| CL-8 | **Extras mechanism** | Secondary programs for a latent that already has a member program. Each extra names one part of what the latent fires on. Gets its own free vector `V` in the replacement. |

**Empirical numbers (from paper, confirmed by prior T0 synthesis):**
- 61.9% of 16,384 layer-3 SAE latents explained at wF1 > 0.8
- 23,557 total programs (16,192 latents + 7,365 extras)
- KL to Gemma: **0.249** with programs vs **0.409** token-map-only baseline (Δ=0.160)
- Stronger pair-MLP map: KL **0.219** with programs vs **0.253** alone (Δ=0.034)
- Program type distribution: 5,288 token list, 5,317 pair list, 4,417 swarm, 1,089 LLM, 280 tree, 192 none
- Only blocks 0–3 of 18 replaced (early layers)

**Open gaps:** Only early layers replaced. 57% of explanations are trivial token lists. Programs are boolean — cannot express continuous magnitudes. No formal guarantee that splicing preserves downstream computation beyond next-token KL. Scaling to later layers untested.

---

### 1D. `mivanit/attention-motifs` — Motif Graph Decomposition

**Marketing label:** "Motifs in Attention Patterns of Large Language Models"
**Bare operators:**

| # | Operator | Exact definition |
|---|----------|------------------|
| AM-1 | **17-dim pattern feature vector** | `vec_features(arr) → R^17`: mean, median, variance (ddof=1), std, skewness, kurtosis (excess), entropy (base-2, 10-bin histogram), L1 norm, L2 norm, RMS, energy, zero-crossing rate, lag-1 autocorrelation, linreg slope, linreg intercept, linreg r². Numba `@njit(fastmath=True)` compiled. |
| AM-2 | **Multi-view feature extraction** | `compute_scalar_features(A)` applies `vec_features` to: diagonal `A.diag()`, first-token column `A[:,0]`, Gram matrices `A@A.T`, `A.T@A`, `skew_lt(A).T @ skew_lt(A)`, log-cosine-similarity matrices `cos_sim(log(A))` (row/col/skew). |
| AM-3 | **Skew operation** | `skew_lt(L)`: shift rows of lower-triangular matrix so diagonal becomes rightmost column. `S[i, j+(n-i-1)] = L[i,j]` for `i≥j`. Converts causal attention pattern to aligned form. |
| AM-4 | **Transition tensor** | `X[t,i,j] = A^t[i,j]` — matrix powers of row-stochastic attention matrix as Markov chain transition probabilities. Residuals: `res[t,i] = ‖X[t,i,:] - X[t-1,i,:]‖₂`. Log-scale resampling: first `exact=10` powers + 20 log-spaced points up to 10³. |
| AM-5 | **Head distance matrix (eq. 5)** | `D(h_i, h_j) = d(PCA_cloud(h_i), PCA_cloud(h_j))` — distance between per-head point clouds in PCA-embedded feature space across prompts. Produces `N_heads × N_heads` symmetric matrix. |
| AM-6 | **Hierarchical clustering** | `scipy.linkage(squareform(D), method={ward,average,complete,single})` → linkage matrix `Z (n-1, 4)` → `fcluster(Z, n_clusters, criterion='maxclust')` or `fcluster(Z, cut_height, criterion='distance')`. |
| AM-7 | **HDBSCAN clustering** | `HDBSCAN(min_cluster_size=mcs, metric='precomputed').fit_predict(D)` at multiple `mcs` values. Density-based; outliers labeled -1. |
| AM-8 | **Leiden community detection** | Build mutual k-NN graph from `D` (k=10): edge `(i,j)` iff `j ∈ kNN(i)` and `i ∈ kNN(j)`. Gaussian kernel weights: `w = exp(-d²/(2σ²))`, `σ = median(k-NN distances)`. Fallback to non-mutual k-NN if too sparse. `igraph.community_leiden(objective='modularity', weights, resolution=r)` at multiple resolutions. |
| AM-9 | **Pattern type labeling** | Assign human-readable `{id, name, description}` to clusters at specific cut heights. Small clusters (< `min_cluster_size`) merged into `misc` (id=-1). Serialized as JSON with meta (cut_height, n_clusters, linkage_method) + stats (cluster_sizes) + assignments (head_id → cluster_id). |
| AM-10 | **Zero-ablation causal impact** | `ΔL(h) = L(model ∖ h) - L(model)` — zero-ablate head `h`, measure loss delta. Aggregate by cluster. |

**Dev-ablations branch (453 commits ahead of main):** Adds `clustering.py` (AM-6/7/8 implementions), `pattern_types.py` (AM-9), `s4c_clustering.py`, `s6_clustered_embed.py`, `s6b_cluster_trends.py`, `s7_ablation.py`, `s7b_write_ablation_frontend.py`, full test suite (`test_clustering.py`, `test_ablation.py`, `test_pattern_types.py`), and frontend visualizations (clustering dendrogram, cluster trends, ablation results).

**Open gaps:** No theorems. No complexity bounds. No formal graph-theoretic definition of "motif" — clusters are empirical. Cannot yet prove clustered heads correspond to computational circuits. Transition tensor `tt_features` commented out in `compute_scalar_features` (Markov transition «not that important?»).

---

## 2. Top-3 Falsifiable Exact-Operator Convergences

### Convergence 1: **Disjoint-register linking ⊗ SiliQuant block-H4 / kernels#103** (MW-7 ⊗ SiliQuant)
- **microwsp MW-7:** Neural linker assigns each module disjoint working-register columns (`+reg_shift_m`), prefixes all names, concatenates arrays bit-for-bit → **zero cross-module interference** (`0.000000` diff, verified across 82 inputs in both Py and JS). Linked binary is *smaller* than the sum (shared DEFLATE: 14.48 KiB vs 16.83 KiB).
- **SiliQuant/kernels#103:** Block-H4 quantization partitions weight space into disjoint blocks with per-block codebooks.
- **Convergence:** Both solve **composable, interference-free weight-space partitioning**. microwsp proves it at the *activation/register* level for hand-compiled ternary circuits; SiliQuant does it at the *weight* level for quantized LLM layers.
- **Falsifiable attack:** Can the microwsp disjoint-register linking discipline be applied to SiliQuant block-H4 layout — i.e., compile multiple quantized sub-networks into one weight file with provably zero cross-block interference, where each block's dequantization is structurally isolated? Test: link two BlockH4-quantized modules, measure cross-block activation leakage. **Null:** dense superposition (no register isolation) should show nonzero leakage.
- **Link:** `moissanite-labs/kernels#103`, `track-s77-mellin-glu-wsp-quantization-tomography`, `track-s67-blockh4-and-reentrant-flip-ceer`

### Convergence 2: **Prefix-only programs as exact graph-state canonicalizers** (CL-1 ⊗ AM-8 ⊗ Graph-State Layer)
- **CLM CL-1:** `p_k: V+ → {0,1}` prefix-only boolean programs replacing SAE latents — executable, sandboxed, SHA-256-verified discrete units.
- **AM-8 (Leiden):** Mutual k-NN graph + Gaussian kernel + modularity community detection decomposes attention heads into motif clusters.
- **Graph-State Layer:** Exact typed incidence/sheaf state transitions with cycle/coboundary contradiction detection.
- **Convergence:** All three decompose neural computation into **discrete, composable, verifiable units**. CLM programs are *executable* prefix-canonicalizers; Leiden motifs are *clustered* graph communities; graph-state transitions are *exact* typed operations.
- **Falsifiable attack:** Can CLM-style prefix-only programs `p_k` be extended from boolean outputs to **typed graph-edge emissions** (e.g., `p_k(prefix) → (head_entity, relation, tail_entity)`), serving as the semantic extraction layer that feeds the deterministic graph-state layer? This directly addresses the "ambiguous semantic extraction" obstruction in the Swarm #11 brief. Test: implement edge-emitting programs on a known-graph domain (e.g., Wikidata triples from text), measure graph-state contradiction-detection accuracy vs raw-text input. **Null:** scrambled-program control (random edge emissions) should show no improvement.
- **Link:** `weft-loom#96`, `SpinorFlow`, Hybrid Swarm #11

### Convergence 3: **Lossless byte-split codec ⊗ SiliQuant/HoloSphere quantization bounds** (WC-3/4/5 ⊗ SiliQuant)
- **Split12 WC-3/4/5:** Lossless BF16 byte-split — high byte from top-K=15 codebook (4-bit index + 8-bit escape), low byte raw. Verified **24.967%** reduction (12.005 bits/weight) bit-for-bit on 59,509 tensors. Regroup variant: 512-symbol sign+exponent histogram → **30.168%** estimate (11.173 bpw). The entropy floor of BF16 sign+exponent concentration is the fundamental limit.
- **SiliQuant/HoloSphere:** Lossy block-H4 quantization with Hadamard-transformed block bounds. Trades precision for compression ratio.
- **Convergence:** Both exploit **non-uniform entropy distribution in trained weight matrices**. Split12 proves the *lossless* floor (12.0 bpw verified, 11.17 bpw estimated); SiliQuant operates *below* that floor with controlled loss. The gap between 16 bpw (BF16) → 12.0 bpw (Split12 lossless) → ~4 bpw (BlockH4 lossy) maps the exact rate-distortion frontier.
- **Falsifiable attack:** Can Split12's byte-split codebook structure (top-K high-byte concentration + raw low byte) be composed with SiliQuant's BlockH4 — i.e., losslessly compress the *residual* between BlockH4-dequantized and original BF16 weights using Split12's sign+exponent concentration? This would give a **layered codec**: BlockH4 base layer (lossy, ~4 bpw) + Split12 residual layer (lossless correction, ~8 bpw) → net ~12 bpw with *exact* BF16 reconstruction. Test: apply BlockH4 to GLM-5.2, compute residual, run Split12 verify.py on residual. **Prediction:** residual has *higher* entropy than raw BF16 (BlockH4 removes low-entropy structure), so Split12 on residual should give *less* than 24.967% reduction — falsifying the layered-codec hypothesis. If reduction > 0%, the hypothesis survives.
- **Link:** `moissanite-labs/siliquant`, `track-s167-es-siliquant-holosphere`, `track-s232-silqing-v2`

---

## 3. SOP-19 Turn-0 Interposition Results

**2/7 pillars hit** (schema: `aletheia.turn0_interpose.v1`):

| Pillar | Score | Matched primitives | Archive collisions |
|--------|-------|-------------------|-------------------|
| **Optimization & Quantization (SiliQuant/Weft)** | **9** | `convex_covering_packing` (3: codebook, packing, quantized), `discrete_sign_pruning_mask` (4: masks, sparse, sparse_assoc, ternary), `asymptotic_crossover_finite_regime` (2: bf16, ulp) | track-s77 (Mellin-GLU×WSP-Gym×siliquant), track-s67 (BlockH4/CEER), track-s31 (Aletheia WSP misfolding), track-s175d (LoRA-ES scaling) |
| **Architecture & Silicon (HoloSphere/SiliKernels)** | **5** | `fast_transform_fourier_hadamard` (2: convolution, kernel), `recurrent_loop_state_transport` (2: loop, recurrent), `matrix_sort_hardware_crossover` (1: pipeline) | track-s164 (FWHT_256/Monarch-3), track-s156b (Monarch-16x16), track-s126 (HoloEmit PTX/AVX-512), track-s189 (SiliSphere-V5) |
| Biological & Connectome | 0 | — | — |
| Historical & Foundational | 0 | — | — |
| Physical & Manufacturing | 0 | — | — |
| Pure Math & Formal | 0 | — | — |
| Verification & Swarm | 0 | — | — |

**Top RAG hits (EXACT_OPERATOR_VERIFIED):**
1. `track-s97-recursive-weight-space-hill-climb` (PPR: 2423/1M) — recursive weight-space editing
2. `Foundation-0/cave-expedition` (PPR: 67/31K)
3. `Moissanite-Labs/silisense` (PPR: 2001/1M)
4. `track-s82-vpvnp-cross-field-propagation` (PPR: 949/500K)
5. `track-s95-aletheia-specialist-foundry` (PPR: 1873/1M)
6. `track-s232-silqing-v2` (PPR: 1869/1M) — bare-metal sm_86 + AVX-512
7. `track-s167-es-siliquant-holosphere` (PPR: 929/500K) — backprop-free ES on SiliQuant
8. `track-s257-resistance-model-opt` (PPR: 1797/1M)

Full JSON: `archive/portal_ingest_result.json`

---

## 4. Author-Graph Discoveries

```
brianbell-x ──▶ surgery (WSP on frozen LLM weights, prior T0)
    │
    ├── microwsp ──▶ 4-primitive portable neural ABI + linker (zero-SGD ternary micro-binaries)
    │       └── .agents/skills/weight-space-programming/ ──▶ WSP skill: disproved limits,
    │           feasibility-first surgery protocol, 6 failure classes, 16 breakage cases
    │
    └── weight-compression ──▶ Split12 lossless BF16 codec (24.967% verified @ 753B)
            ├── Split12/inference/ ──▶ serving/kernel campaign record (0.80× BF16 MoE expert_w2)
            └── references: ZipNN, NeuZip, Huff-LLM, DFloat11, NyoomFloat12, LEXI, Unweight, etc.

mivanit (Michael Ivanitskiy) ──▶ attention-motifs + cyborg-language-models (BOTH)
    │
    ├── attention-motifs ──▶ motif decomposition pipeline
    │       ├── main ──▶ feature extraction + transition tensor + head distances
    │       └── dev-ablations (453 ahead) ──▶ + HDBSCAN/Leiden clustering + pattern types + ablation
    │
    ├── cyborg-language-models ──▶ prefix-program replacement of SAE latents
    │       ├── core ──▶ programs, sandbox, selection, replacement model, CSR masks
    │       └── clm ──▶ reproduction: published programs (SHA-256), benchmarks, controls
    │
    ├── arke ──▶ agent message bus (CLM swarm coordination)
    └── wasm-safe-eval ──▶ RustPython in wasmtime WASM sandbox

Cross-portal structural convergence (not social):
  mivanit: decomposition (attention → motifs, SAE latents → programs)
  brianbell-x: compilation (text → ternary circuits, BF16 → lossless codec)
  Shared: gradient-free, closed-form, verifiable operators on frozen models.
  microwsp linker (0.000000 interference) ≈ SiliQuant block isolation.
  CLM prefix programs (p_k: V+→{0,1}) ≈ graph-state canonicalization layer.
  Split12 lossless floor (12.0 bpw) bounds SiliQuant lossy operating point (~4 bpw).
```

---

## 5. Swarm #11 Unlock Assessment

**Direct unlock candidate:** **Convergence 2** (CL-1 prefix-only programs as graph-state canonicalizers).

The Swarm #11 brief (`ultra-graph-deterministic-inference-layer`) identifies "ambiguous semantic extraction" (text → canonical graph) as a primary obstruction. CLM's prefix-only boolean programs `p_k: V+ → {0,1}` are the closest existing approach to solving this — they are executable, sandboxed, prefix-autoregressive, and SHA-256-verified. Extending them from boolean outputs to typed graph-edge emissions directly addresses the obstruction.

**Additional supporting primitive:** microwsp's `looped_state` keyed slot memory (MW-5) provides a compiled, zero-SGD mechanism for cross-line state transport with exact float32 parity — directly relevant to the graph-state layer's cross-depth transport problem (prior T0 Convergence 1 / AV-2).

**Recommendation:** Post a bare-operator addendum to Swarm #11 highlighting (a) CLM prefix-program → typed-edge extension as the semantic extraction unlock, and (b) microwsp disjoint-register linking + looped_state slot memory as compiled cross-depth transport primitives.

---

## 6. Archive Inventory

| Portal | Files fetched | Total bytes |
|--------|--------------|-------------|
| microwsp | 9 (README, SPEC, SKILL.md, empirical-receipts, linker.py, runtime.py, engine.mjs, cli.py, hello_link.py) | ~246 KB |
| weight-compression | 6 (README, Split12/README, inference/README, verify.py, reproduce.py, stream_validate.py) | ~47 KB |
| cyborg-language-models | 8 (README, core/README, clm/README, program.py, published.py, selection.py, replacement/model.py, replacement/masks.py) | ~65 KB |
| attention-motifs | 10 (README, math.py, transition_tensor.py, matrix_powers.py, cos_sim.py, features.py, vec_features.py, clustering.py@dev-ablations, s4c_clustering.py@dev-ablations, pattern_types.py@dev-ablations, full_tree.txt) | ~62 KB |
| **Total** | **33 files** | **~420 KB** |

All archived in `archive/`. Portal ingest JSON: `archive/portal_ingest_result.json`.
