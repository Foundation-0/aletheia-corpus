# LPI-331: Graph Representations of ML Inference Optimization — Law-5 Stage A→B Evaluation (Mistral Vibe)

**Date:** 2026-12-24 · **Role:** independent adversarial evaluator · **Discipline:** Law-5 Stage A→B, zero graph-washing
**Inputs (SHA-256 verified):**
- `LPI331_GRAPH_INFERENCE_BRIEF.md` — `d598559612948507bed3ed339a467a9b74bb52be0964ee9cd11b5817d0b4254c`
- `MASTER_INFERENCE_CEILING_BLUEPRINT_DEC24.md` — `80e35866f45071b2272c742fc0e9a92dc18d7d39f037ce0b66abf8f5d1dbeefb`
- `BLUEPRINT_L1_NEON.md` — `b907ca7008543825af10ab6dad25b8a263afb9596a5b67f2148feb64c5da75cb` (matches MASTER's recorded `b907ca700854`)
- `BLUEPRINT_L2_ASTRA.md` — `2e6d43e3eaf741dcb604c36c563bf5f1af4ca336fe78d5612dc92322728944c3` (matches `2e6d43e3eaf7`)
- `BLUEPRINT_L3_MISTRAL.md` — `70026b53f1b6863718db9fcdec38365a8059b260f68e60cd9b51c01995a53301` (matches `70026b53f1b6`)

**Grounding numbers reused (verified in sources):** Qwen3-4B: 36 layers, d=2560, GQA 32/8 (head_dim 128), mlp=9728, V=151,936 tied; W2-target active decode read 1.24 GB incl. W4 `lm_head` 201 MB (16.2%); draft 83.8 MB/step; RTX 3080 Laptop V5-measured 179.9 GB/s; H200 realistic 3.4 TB/s; CrystalSpec claim 433 tok/s RTX 3080 / 2,128 tok/s H200 at B=1.

---

## 0. Executive Verdict (up front)

| Graph | Verdict | Honest N-score | Decisive reason |
|---|---|---|---|
| **G5** CS cone-pruned vocab `lm_head` | **KILLED as stated** (75%+ lossless skip is mathematically vacuous at d=2560); thin N0 shell survives behind a $0 gate | N0 (shell) | Covering number 10^2599 vs V=1.5×10^5; radius bound 10.36× too loose; gather break-even η > 1−f |
| **G3** HBM dataflow hypergraph contraction | **KILLED as speed candidate** (fusion headroom ≤ 0.48%, below noise); survives only as the G6 min-cut *certificate* | N0/N1 (methodology) | Min-cut lower bound = unique weight bytes + mandatory KV; the one real hyperedge (Shared-`E_0`) is already contracted |
| **G1** Signed epistasis QPBO/min-cut/Schur | **Graph-algorithm layer KILLED** (non-submodular signed terms → min-cut inexact; ≥3 labels → not QPBO; Schur needs unproven Gaussian assumption); epistasis *measurement* survives as LPI-330 N1 | N0 (graph layer) / N1 (measurement) | HAWQ owns sensitivity-based allocation; latency constraint is non-pairwise |
| **G2** Speculative DAG vs tree | **KILLED** — the obstruction is real and is a kill, not an unlock: exact causal attention makes KV prefix-dependent, so verifiable structures are forests of trees | N0 | Prefix-dependence theorem (§4); batch sharing = prefix caching (prior art) |
| **G4** Effective-resistance / Schur KV absorption | **KILLED for this attack** — spectral guarantees don't transfer to softmax attention (graph-washing); Nyströmformer is prior art; ctx≤2K roofline caps gain at ≤24% even if KV were free | N0 | §5 |
| **G6** wildcard | **Offered: HBM min-cut lower-bound certificate** ($0 discipline artifact that formally closes the fusion question and redirects effort to the binding edges) | N0/N1 | §6 |

**Bottom line:** of the five mandatory candidates, **zero survive as N2 unlocks**. Two survive as $0 Phase-0 measurement/certificate tasks (G5-shell norm-certificate audit; G6/G3 min-cut audit). Everything else is killed on exact math or T4 physics, before spending a dollar.

---

## 1. G5 — Exact Lossless Cauchy-Schwarz Cone-Pruned Vocab-Community `lm_head`: THE CENTERPIECE KILL

### 1.1 Exact graph object
- Vertices: V = 151,936 vocab rows of tied `E_0` ∈ ℝ^(V×d), d = 2560. FP16 read = **777,912,320 B (741.9 MiB)** — the brief's "778 MB" ✓. W4+g128 scales = **200,555,520 B ≈ 201 MB = 16.2% of the 1.24 GB W2 decode stream** (L1 ✓).
- Offline partition into K communities C with centroid μ_C, radius R_C = max_{v∈C} ‖e_v − μ_C‖.
- Per-token bound: max_{v∈C} hᵀe_v ≤ hᵀμ_C + ‖h‖·R_C. **Prune C (skip its HBM rows) iff hᵀμ_C + ‖h‖R_C < z_best**, where z_best is an exactly-computed lower bound on the true max logit.

### 1.2 The exact math at d=2560, V=151936 (isotropic Gaussian model e_v ~ N(0, σ²I_d), generic h with ‖h‖=H)
Logits z_v = hᵀe_v are i.i.d. N(0, H²σ²), so:
- **Max-logit scale:** z_max ≈ Hσ·√(2 ln V) = Hσ·**4.8849** (ln V = 11.9312).
- **Cloud radius:** ‖e_v‖ ≈ σ√d = **50.5964σ**. The CS radius term overestimates the achievable max logit by **50.5964/4.8849 = 10.358×**.
- **Prune condition:** R_C < (z_best − hᵀμ_C)/H ≈ **4.885σ** (hᵀμ_C ~ N(0, H²σ²/n_C) is negligible for n_C ≥ 2).
- **Any random partition fails:** cluster radius ≈ σ√(d(1−1/n)) = **50.6σ for every K ≤ 4096**; even K = V/2 (pairs) gives 35.78σ; even *optimal offline nearest-neighbor pairing* gives 35.61σ because V^(−1/d) = e^(−11.93/2560) = **0.99535** — with only e^11.93 points in 2560 dims, nearest neighbors are barely closer than random (curse of dimensionality). Every case is **7.3–10.4× above the 4.885σ threshold → prunable fraction = 0**.
- **Covering-number kill (partition-independent):** to make any constant fraction of rows prunable, clusters of radius ≤ 4.885σ must cover a constant fraction of a cloud of radius 50.6σ, requiring ≥ (√d/√(2 ln V))^d = 10.358^2560 = **10^2599.1 clusters** — versus V = 1.5×10^5 rows available. **Excess: 2,593.9 orders of magnitude.** No offline partitioning of 151,936 rows can fix this.
- **R_C is a max-statistic, which makes it worse, not better:** R_C = max over n_C members inflates beyond the typical radius by ~√(2 ln n_C). Monte Carlo validation of the exact bound (isotropic Gaussian, random partitions): prunable fraction = **70.5% at d=2, 36.5% at d=4, 0.0% at d=16 and d=64** (V=2000, K=32). The mechanism only exists in tiny effective dimension.
- **Anisotropy escape hatch, closed quantitatively:** real tables are anisotropic; write e_v = μ + r_v with residual effective dimension d_eff. Constant-fraction pruning requires covering number (√d_eff/4.885)^d_eff ≤ 0.75V, which holds only for **d_eff ≤ 41**. At d_eff = 100 the covering number is 10^31.1 (26 orders over V); at d_eff = 256, 10^131.9. Real LLM embedding tables have centered-spectrum effective rank in the hundreds → **dead by ≥26 orders of magnitude even after anisotropy**. This is falsifiable at $0 (Gram matrix E_0ᵀE_0 is only 2560×2560 — see §8 gate).

### 1.3 The surviving shell: exact per-row norm-certificate pruning (N0, $0-gated)
Skip row v iff ‖h‖·‖e_v‖ < z_best (per-row Cauchy-Schwarz; row norms precomputed offline, 304 KB fp16, L2-resident). This is **exact** (KL = 0 preserved for greedy argmax) and does not suffer the covering curse — but: (a) under isotropic Gaussian embeddings the threshold z_best/H ≈ 4.885σ sits **35.4 standard deviations below** the norm mean (‖e_v‖²/σ² ~ χ²_2560, mean 2560, std 71.6) → prunable fraction ≈ 0; (b) real-table norm distributions are heavy-tailed and frequency-correlated — **measurable at $0, unknown a priori**; (c) it is **prior art** (norm bounds in tree-based MIPS, Ram & Gray 2012; norm-range pruning classic) → N0 regardless of outcome.

### 1.4 T4 physics: scattered gathers eat the win
Skipping rows turns a coalesced sequential GEMV stream into scattered 2.5–5 KB row gathers. Net win iff gather efficiency η > 1 − f (f = skipped fraction): skip 40% needs η > 0.60; skip 75% needs η > 0.25. Worked example: f = 0.40 at η = 0.55 → effective head cost 201×0.6/0.55 = 219 MB > 201 MB → **E2E 0.9855×, a net loss**. At B ≥ 4 the head is a tiled tensor-core GEMM and row-skipping breaks tiling → regime-dispatch off at B ≥ 4 regardless.

### 1.5 E2E ceiling (even if the $0 gate passes)
Perfect 4× head cut saves 150.8 MB → verify-pass gain 1.138× → **E2E ≤ ~1.10× at B=1 only** (speculation amortization included), i.e. ≤ +43 tok/s on the 433 tok/s RTX 3080 claim. Realistic norm-prune outcomes are ≤ +2.4% or negative. **G5 can never be a headline; it is at best a single-digit percent B=1 refinement.**

**Verdict: KILL the 75%-lossless CS-cone claim (high-dimensional concentration + max-statistic radius + covering number kill it by 7–10× in radius, 10^2594 in covering). Keep only the $0 norm-certificate measurement as an N0 shell with a pre-registered kill gate (§8).**

---

## 2. G3 — Exact HBM Dataflow Hypergraph Contraction on Qwen3-4B decode+verify

### 2.1 Exact byte ledger (B=1, W2 target, per decode token)
| Edge | Bytes | Share |
|---|---:|---:|
| Unique weight reads (36 layers + tied `lm_head` W4) | 1.24 GB | 100% (of weight stream) |
| — of which `lm_head` (multi-consumer hyperedge) | 201 MB | 16.2% |
| Activations, **fully unfused** round-trip (write+read every op) | 82,944 B/layer × 2 × 36 = **5,971,968 B** | **0.482%** |
| KV read @ ctx=512 / 2048 / 8192 (147,456 B/pos) | 0.075 / 0.302 / 1.208 GB | 5.7% / 19.6% / 49.3% of total |

### 2.2 Min-cut analysis
The byte-weighted dataflow hypergraph's min-cut separating HBM from compute is **Σ unique weight bytes + mandatory activation/KV bytes not absorbable in SRAM/L2**. Contraction (fusion) cannot read a weight less than once, and per-token live activations (~83 KB/layer, ~3 MB whole-model) are L2-resident (4 MB L2) — so **total fusion headroom ≤ 0.48%, realistically ≤ 0.1%** since V5 kernels already fuse RMSNorm+QKV and Gate+Up+SwiGLU. On 433 tok/s that is **≤ +2.2 tok/s — below measurement noise. KILL as a speed candidate.**

### 2.3 What the hypergraph genuinely finds
1. **The one real multi-consumer hyperedge is `E_0`** (verify logits + Astra's 4 rank-4 draft bases Z_r = E_0 b_ir): uncontracted = 2×201 MB, contracted (Shared-`E_0`, one M=5 stream) = 201 MB → **201 MB saved, already in the blueprint**. No second ≥1% hyperedge exists: input embedding gather is one 5 KB row; the W4-16K draft head is separate (34 MB); RoPE/norm shares are KB-scale.
2. **The dominant uncontractable edge at ctx ≥ 2K is the KV read** (302 MB @ 2K = 19.6%; 1.21 GB @ 8K = 49.3%). Fusion cannot touch it; only KV quantization or sparsification can. KV4 (INT4/FP8, **non-graph**) gains: **+4.6% E2E @ ctx512, +18.3% @ ctx2048, +73.1% @ ctx8192**. The hypergraph's correct output is a *routing decision*: stop fusing, go to KV4 — which L1 already identified as the honest B=32 unlock.

**Verdict: KILL as an N2 speed candidate (headroom ≤ 0.48%). The formulation survives only as the G6 certificate (§6) — a $0 artifact that formally closes the fusion question.**

---

## 3. G1 — Signed Epistasis QPBO / Min-Cut / Schur vs Verge-Bees

**Exact object:** V = 252 linear matrices (36 layers × 7: q,k,v,o,gate,up,down); labels = bit-widths (≥3: Q2/W4/W8); pairwise I(u,v) = KL(do(u,v)) − δ_u − δ_v, signed; 31,626 matrix pairs (630 layer pairs); 3^252 ≈ 10^120.2 configurations.

**Kills, one by one:**
1. **Min-cut exactness requires submodularity** E(0,0)+E(1,1) ≤ E(0,1)+E(1,0) on every pair. Signed I(u,v) means destructive *and* compensating pairs coexist → a substantial fraction of pairs violate submodularity → s-t min-cut is **inexact**; QPBO persistency then labels only a subset of nodes. "Exact weighted cut" is false for signed epistasis.
2. **≥3 bit-width labels → not QPBO at all.** Multi-label energy minimization with arbitrary pairwise terms is NP-hard; α-expansion is approximate. The brief's "QPBO" framing only covers the binary sub-case.
3. **The latency constraint is non-pairwise.** "Subject to exact measured GPU latency" cannot be expressed as node+pairwise terms: kernel selection, tile quantization, and launch overhead make latency a global function of the assignment. Each constraint evaluation needs a benchmark run — greedy/Verge-Bees with direct measurement handles this natively; a QPBO relaxation cannot.
4. **Schur-complement "boundary island exposure" is metaphor-smuggling unless proven.** Schur complements give exact marginal structure for *Gaussian graphical models* with a known precision matrix. The empirical I-matrix is a KL-difference matrix, not a Gaussian precision; no theorem transfers. The actual boundary-island finding ({L0, L34, L35}, 10–55× error amplification) came from LPI-325d/e **Jacobian audits**, not from any Schur computation. Redrawing it as Schur adds zero exactness.
5. **Prior art owns the region:** HAWQ v1–v3 (Hessian-trace sensitivity + MILP-based bit-width allocation) is exactly "sensitivity graph + discrete optimizer" — N0 for the graph-algorithm layer.
6. **Noise floor:** if measurement noise σ_I on I(u,v) is comparable to typical |I|, any "exact" optimizer optimizes noise. Gate 0A's decoy-collapse test (real ≥ 0.05 nats, decoy ≤ 0.5×real) is the right gate — and it gates the *signal*, not the graph algorithm.

**Verdict: KILL the QPBO/min-cut/Schur algorithm layer (inexact, mis-modeled constraint, unproven Schur, HAWQ prior art → N0). The LPI-330 counterfactual epistasis *measurement* survives unchanged as N1, already gated at $0 by Gate 0A. Zero decode tax either way.**

---

## 4. G2 — Speculative Verification DAG vs Tree: the Obstruction Is the Answer

**Theorem (exact causal attention):** for full causal self-attention, the K/V vectors at position i are functions of the entire prefix x_1..x_i through all layers. Let two draft paths diverge at position t and re-converge to an identical token suffix at positions t+k..t+k+m. The hidden states — hence K/V — at the shared suffix positions **differ between the paths** (computed under different prefixes), unless the model's receptive field is bounded by < k. Therefore a merged DAG node cannot reuse either path's KV; exact verification requires re-running from the divergence point. **The exactly-verifiable candidate structure is a forest of trees rooted at divergence points — i.e., trees.** Single-sequence DAG recombination is T4-impossible for exact full-causal attention. **KILL.**
- *Exception that proves the rule:* sliding-window attention with window W makes merges exact for prefix differences older than W. Qwen3-4B uses full attention (RoPE, no window) → inapplicable.
- *Batch prefix-sharing forest:* identical prefix tokens at identical positions give identical KV → shareable. This is **prefix caching** (vLLM/SGLang) — N0.
- *Min-cost-flow mask packing across B>1:* batched tree verify with block-diagonal causal masks is what Medusa/EAGLE/Sequoia already do — N0. Sequoia already solves hardware-aware tree-shape optimization.
- *Token-transition Markov graph / suffix automaton draft cache:* Prompt Lookup Decoding / SuffixDecoding / n-gram speculative — N0 prior art. Astra's rank-4 late conditioning is already the learned version of this idea, inside the blueprint.

**Verdict: KILL. The DAG obstruction is real but it obstructs — it unlocks nothing. No spend.**

---

## 5. G4 — Effective-Resistance / Schur KV Absorption

1. **Effective resistance is defined for undirected weighted graphs via the Laplacian.** Causal attention is directed, query-row-dependent, and row-stochastic (softmax). Spielman–Srivastava spectral sparsification guarantees (1±ε) preservation of *Laplacian quadratic forms*; no theorem transfers that to softmax attention outputs. Using it here is graph-washing without a proof obligation discharged.
2. **"Schur/Woodbury landmark absorption" is Nyströmformer (2021) prior art** — landmark points + pseudoinverse approximation of the softmax matrix. It is exact only if dropped value vectors lie in the span of kept landmark values with known coefficients — generally false; documented quality loss.
3. **Empirical direction is wrong for our tasks:** H2O/SnapKV/StreamingLLM dominate needle/RULER because retrieval signal is attention-mass/recency, not spectral centrality; heavy-hitter eviction already fails needles, and spectral centrality has no mechanism to protect retrieval-critical low-mass tokens.
4. **Roofline kill for our attack:** CrystalSpec targets ctx ≤ 2048. Even *free* KV elimination caps E2E at **+24.4% (ctx 2048) / +6.1% (ctx 512)**, with real quality risk on GSM8K-style reasoning inside a $129 budget that L1/L3 already deprioritized long context. The honest KV unlock is **KV4 quantization (non-graph)**, already in L1.

**Verdict: KILL for this attack (N0 prior art + non-transferable guarantees + roofline). Revival would require a ≤$0.50 gate: beat H2O at equal KV budget on 32K needle AND show ≥5% E2E at our operating ctx — recommended: never spend.**

---

## 6. G6 — Wildcard: The HBM Min-Cut Lower-Bound Certificate (survives as $0 methodology)

**Exact object:** byte-weighted HBM dataflow hypergraph H = (ops, tensor-hyperedges), hyperedge weight = bytes moved per decode token, under explicit SRAM/L2 capacities (99–228 KB/SM shared, 4 MB L2 laptop class).
**Exact theorem:** any schedule/fusion/contraction reads ≥ min-cut(H) = Σ unique weight bytes + Σ activation/KV bytes not absorbable in on-chip memory. Contraction cannot go below it; the certificate is *schedule-independent*.
**Quantitative use (computed in §2):** proves fusion headroom ≤ 0.48% at B=1 ctx≤2K, identifies the binding edges (weights → already W2; `E_0` multi-consumer → already Shared-`E_0`; KV @ ctx≥2K → KV4), and **formally closes the fusion question** — the anti-graph-washing deliverable this sprint needs.
**Honest N-score:** N0/N1 — the non-graph ancestor is the roofline model (Williams et al. 2009); the hypergraph/min-cut framing is a repackaging. Its value is discipline, not speed.
**Other G6 candidates considered and killed:** split-K/wave-quantization SM-scheduling graph (cuBLAS/cutlass split-K prior art, N0; plus KL=0 already forces fixed reduction order — a hygiene constraint, not a graph algorithm); cross-layer residual transport / activation-checkpointing flow (Griewank DP prior art, N0); draft tree-shape DP (Sequoia, N0); suffix-automaton draft (PLD, N0).

---

## 7. Brutal Scorecard

| Graph | Exact theorem/algorithm | Prior art | Exact HBM / tok-s delta (B=1, W2 target, RTX 3080 @179.9 GB/s) | Verdict |
|---|---|---|---|---|
| G5 CS cone | Bound hᵀμ_C+‖h‖R_C; prune iff < z_best | MIPS trees (Ram&Gray 2012), ScaNN | Claimed −75% of 201 MB; **actual: 0% prunable** (covering 10^2599 vs V); shell ceiling ≤ +43 tok/s (≤1.10×), realistic ≤ +2.4% or net loss (0.9855× @ f=0.4, η=0.55) | **KILL** (shell: N0, $0-gated) |
| G3 hypergraph contraction | Min-cut = unique weights + non-absorbable bytes | Roofline (Williams 2009), Inductor/Triton fusion | Fusion headroom ≤ 5.97 MB = 0.48% → **≤ +2.2 tok/s**; KV edge 302 MB @ ctx2K → KV4 +18.3% (non-graph) | **KILL as speed; survive as certificate** |
| G1 QPBO/min-cut/Schur | Min-cut exact only if submodular; signed I violates; ≥3 labels NP-hard | HAWQ v1–v3 | 0 decode tax (offline); quality-per-bit only | **KILL graph layer (N0); measurement N1 survives via Gate 0A** |
| G2 DAG vs tree | KV prefix-dependence → verifiable structure = forest of trees | Medusa/EAGLE/Sequoia/PLD/prefix-caching | No unlock; tree verify already amortizes weight read over M=16 nodes | **KILL** |
| G4 eff.-resistance/Schur KV | Spectral guarantees don't transfer to softmax; Nyströmformer prior | H2O/SnapKV/StreamingLLM/Nyströmformer | Even free KV: ≤ +24.4% @ ctx2K, ≤ +6.1% @ ctx512, with quality risk | **KILL** |
| G6 min-cut certificate | Schedule-independent lower bound on HBM bytes | Roofline model | $0; proves ≤0.48% fusion headroom; redirects to KV4 | **SURVIVE as $0 discipline artifact (N0/N1)** |

Reference points: AR W2 pass = 1.24 GB → 6.89 ms → **145 tok/s** @179.9 GB/s (H200 @3.4 TB/s roofline **2,742 tok/s**); CrystalSpec K=5 cycle = 1.659 GB, τ=4.2 → **455 tok/s** (L1 claims 433, consistent).

---

## 8. Top-2 Immediately Actionable Graph Upgrades (both $0 Phase-0, zero budget derailment)

**A1 — G6/G3 min-cut certificate audit (local RTX 3080, ~1–2 days, $0).**
Build the byte-weighted decode+verify hypergraph for Qwen2.5-1.5B (local) + analytic Qwen3-4B ledger (§2 numbers), at B∈{1,4,8,32}, ctx∈{512,2048}. Compute min-cut; enumerate every hyperedge with ≥2 consumers not already contracted.
- **Pass:** any uncontracted edge ≥ 1% of per-token bytes → contract it (candidate: none expected beyond Shared-`E_0`).
- **Kill:** headroom < 1% → permanently close the fusion question in writing; redirect all ctx≥2K effort to KV4 (+18.3% @ ctx2K).

**A2 — G5-shell exact norm-certificate measurement (local, ~half day, $0).**
On the real tied `E_0` (Qwen2.5-1.5B local; 4B analytically): (i) Gram spectrum E_0ᵀE_0 (2560×2560 — trivial) → effective rank d_eff (falsifies the d_eff ≤ 41 requirement directly); (ii) row-norm distribution; (iii) exact prunable fraction ‖h‖‖e_v‖ < z_best over ≥1,000 real hidden states from greedy rollouts; (iv) gather-efficiency-corrected E2E projection (must use η > 1−f break-even).
- **Kill:** prunable fraction < 50% **or** projected E2E < 1.03× → G5 dead permanently. **Expected outcome: kill** (isotropic z-score −35.4σ; d_eff expected ≥ 100 → covering ≥ 10^31).
- **Pass (unexpected):** plugs into the W4 `lm_head` read (201 MB → ~100 MB), ≤ 1.10× E2E at B=1 only, regime-dispatch off at B≥4, KL=0 preserved (greedy contract).

---

## 9. Falsifiable Kill Gates (all $0 local except one recommended-never-spend)

| Graph | Gate | Cost | Pass / Kill threshold |
|---|---|---:|---|
| G1 | Submodularity violation count on measured I-matrix + Gate 0A decoy-collapse (already planned) | $0 | Kill min-cut-exact claim if any significant fraction of pairs violate E(0,0)+E(1,1) ≤ E(0,1)+E(1,0) (expected: most do); Gate 0A unchanged |
| G2 | Analytic proof (§4) + optional 10-min local check: two prefixes sharing an 8-token suffix → KV cosine < 0.99 at merged positions | $0 | Already killed; check only documents the obstruction |
| G3/G6 | Min-cut audit (A1) | $0 | Kill fusion program if headroom < 1% of per-token bytes |
| G4 | Roofline (§5) | $0 | Killed; revival gate (never recommended): ≤ $0.50 Modal, must beat H2O at equal KV budget on 32K needle AND ≥5% E2E at ctx≤2K |
| G5 | Norm-certificate measurement (A2) | $0 | Kill if prunable < 50% or E2E < 1.03× (η-corrected); expected kill |

**Total incremental spend authorized by this evaluation: $0.00.**

---

## 10. Summary (≤12 lines)

1. LPI-331 Law-5 Stage A→B complete; inputs SHA-256: brief `d5985596…4c`, MASTER `80e35866…fb`, L1 `b907ca70…cb`, L2 `2e6d43e3…c3`, L3 `70026b53…01` (L1/L2/L3 match MASTER's recorded prefixes).
2. **Killed:** G5 CS-cone 75% lossless skip (covering number 10^2599 vs V=1.5×10^5; radius bound 10.36× too loose at d=2560; MC: 0% prunable at d≥16), G3 as speed candidate (fusion headroom ≤0.48% = ≤+2.2 tok/s), G1 graph-algorithm layer (non-submodular signed terms, ≥3 labels, non-pairwise latency, unproven Schur, HAWQ prior art), G2 DAG (KV prefix-dependence theorem → trees only), G4 (spectral guarantees don't transfer; Nyströmformer prior; ≤+24.4% even if KV free).
3. **Surviving:** G6/G3 min-cut lower-bound certificate (N0/N1, $0) and G5-shell exact norm-certificate pruning (N0, $0-gated, ceiling ≤1.10× B=1); G1's epistasis *measurement* (N1) continues under existing Gate 0A.
4. Exact ledger (B=1, W2, ctx2048): weights 1.24 GB (lm_head W4 201 MB = 16.2%) + KV 0.302 GB (19.6%) + activations ≤5.97 MB (0.48%); AR 145 tok/s @179.9 GB/s, CrystalSpec cycle 1.659 GB → 455 tok/s (τ=4.2); H200 roofline 2,742 tok/s.
5. Best-case graph deltas: G5 ≤ +43 tok/s (≤1.10×, realistic ≤+2.4% or net loss 0.9855× at f=0.4/η=0.55, break-even η>1−f); G3 ≤ +2.2 tok/s; KV4 (non-graph) +18.3% @ ctx2K is the real unused edge.
6. **Kill gate: $0.00 total** — A1 min-cut audit (kill fusion if <1% headroom) and A2 norm-certificate measurement (kill G5 if prunable <50% or E2E <1.03×) both run locally on RTX 3080; no Modal/Nebius spend, $129.19 war chest untouched.
