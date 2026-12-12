# Build & Self-Publish `Moissanite-Labs/grouped-query-mqa-kv-bandwidth-certs` (Exact MHA vs GQA vs MQA Arithmetic-Intensity Roofline, KV-Bandwidth Reduction Factor, Rank-Collapse Head-Sharing Obstruction & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Moissanite-Labs/grouped-query-mqa-kv-bandwidth-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/grouped-query-mqa-kv-bandwidth-certs`.

## Mathematical & LLM-Inference Architecture Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and inference-efficiency obstructions for **Multi-Head Attention (MHA), Grouped-Query Attention (GQA), and Multi-Query Attention (MQA)**:
1. **Exact KV-Cache Memory, Bandwidth Compression & Arithmetic-Intensity Roofline Certificates:**
   - For $H$ query heads, $G \mid H$ KV groups (group size $g = H/G$; $G = H$ is MHA, $G = 1$ is MQA), head dimension $d_h$, sequence length $S$, batch size $B$, and byte width $b \in \{1, 2, 4\}$:
     - Certify **exact KV-cache byte footprint & compression identity**:
       $$\text{KVBytes}(B, S, G, d_h, b) = 2 B S G d_h b, \qquad \frac{\text{KVBytes}_{\text{MHA}}}{\text{KVBytes}_{\text{GQA}}} = \frac{H}{G} = g, \qquad \frac{\text{KVBytes}_{\text{MHA}}}{\text{KVBytes}_{\text{MQA}}} = H$$
       with `0` residual in exact $\mathbb{Q}$!
     - Certify **exact single-token decode arithmetic intensity** (FLOPs per byte of KV read across $Q K^\top$ and $P V$ with $2$ multiply-add FLOPs per MAC):
       $$\text{FLOPs}_{\text{attn}}(B, S, H, d_h) = 4 B S H d_h, \qquad \text{AI}_{\text{decode}}(H, G, b) = \frac{4 B S H d_h}{2 B S G d_h b} = \frac{2 H}{G b} = \frac{2 g}{b}$$
       proving constructively that **decode attention arithmetic intensity is strictly invariant to batch size $B$, context length $S$, and head dimension $d_h$**, and scales **linearly** with the query-to-KV sharing ratio $g = H / G$!
     - Certify **exact compute-bound vs memory-bandwidth-bound ridge crossover** for hardware peak throughput $F_{\text{peak}}$ and memory bandwidth $B_{\text{mem}}$ (ridge intensity $I^* = F_{\text{peak}} / B_{\text{mem}}$): prove exact rational transition threshold $g^* = \frac{b \cdot I^*}{2}$ below which decode attention is strictly memory-wall bound (latency proportional to $G$, so GQA gives exact $H/G\times$ KV-read speedup!) and above which it flips to compute-wall bound!
2. **Exact GQA Head-Replication Equivalence & Exact Averaged-Key Conversion Certificates:**
   - Certify **exact broadcast-equivalence identity**: for any GQA projection $K^{(g)}, V^{(g)} \in \mathbb{Q}^{S \times d_h}$ broadcast across all $g = H/G$ query heads in group $g$, prove in exact $\mathbb{Q}$ that the flattened MHA expansion $(K_{\text{rep}}, V_{\text{rep}})$ yields **bitwise/rationally identical** attention logits $Q^{(h)} (K^{(g)})^\top$, outputs, and total attention Frobenius norms (`0` residual!).
   - Certify **exact mean-pooled MHA-to-GQA uptraining projection identity**: when projecting an MHA group $\{K^{(1)}, \dots, K^{(g)}\}$ to its exact centroid $\bar{K} = \frac{1}{g}\sum_{i=1}^g K^{(i)}$, certify the exact bias-variance / Frobenius orthogonal decomposition
     $$\sum_{i=1}^g \|K^{(i)} - \hat{K}\|_F^2 = \sum_{i=1}^g \|K^{(i)} - \bar{K}\|_F^2 + g \|\bar{K} - \hat{K}\|_F^2$$
     proving constructively in exact $\mathbb{Q}$ that the group mean $\bar{K}$ is the **unique global Frobenius-optimal constant KV approximation** (strictly beating any single-head selection or random convex combination with exact nonzero rational gap whenever heads are distinct!).
3. **Exact Head-Sharing Rank-Collapse & Orthogonal-Query Representation Obstructions + Binary32 Accumulator Drift:**
   - **Shared-KV Subspace Rank-Collapse Obstruction:** Construct an explicit exact-rational MHA instance with $g \ge 2$ heads in a group attending to mutually orthogonal target patterns $V^{(1)}, \dots, V^{(g)}$ whose outputs span a rank-$r_{\text{MHA}}$ subspace exceeding $d_h$ (or requiring distinct head-specific attention distributions from identical queries $Q^{(1)} = Q^{(2)}$): prove constructively in exact $\mathbb{Q}$ that **NO MQA / single-KV-group projection $(K, V)$ can reproduce the MHA output map** — proving a sharp nonzero rational lower bound on the reconstruction error $\min_{K,V} \|Y_{\text{MHA}} - Y_{\text{MQA}}(K,V)\|_F^2 > 0$!
   - **Zero-Sum Mean-Pooling Annihilation Obstruction:** Construct antipodal MHA head pairs $K^{(2)} = -K^{(1)} \neq 0$ where naive mean-pooling uptraining produces $\bar{K} = 0$, wiping out `100%` of the attention signal (`SNR -> 0`) while exact sign-aligned pooling retains `100%` of the norm!
   - **Prefill vs Decode Wall Asymmetry Certificate:** Prove that for prefill length $L \gg 1$, KV-weight/projection reuse raises prefill arithmetic intensity linearly in $L$, whereas decode remains trapped at $\text{AI} = 2g/b$ independent of $L$.
   - Exhibit explicit **binary32 grouped-query broadcast accumulation drift witnesses** (where fused group-tiled float32 accumulation differs from per-head scalar float32 accumulation while exact $\mathbb{Q}$ preserves `0` discrepancy!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` batched GQA shared-KV broadcast dot-product ($g$ query heads sharing 1 KV head) vs explicit MHA-replicated dot-product equivalence (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched decode roofline arithmetic-intensity & Frobenius centroid-optimality gap verification (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/grouped-query-mqa-kv-bandwidth-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Moissanite-Labs/grouped-query-mqa-kv-bandwidth-certs` (`gh repo create Moissanite-Labs/grouped-query-mqa-kv-bandwidth-certs --public --description "Exact rational MHA/GQA/MQA arithmetic-intensity roofline, KV-bandwidth scaling, centroid uptraining optimality, rank-collapse obstructions, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W10D_GROUPED_QUERY_MQA_KV_BANDWIDTH_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
