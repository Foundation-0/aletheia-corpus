# LPI-331: Graph Representations of ML Inference Optimization

## PI Directive (2026-12-24, LPI-331)
Explore the general idea of representing diverse aspects of ML inference optimization as **explicit mathematical graphs / hypergraphs** — and determine rigorously where graph-theoretic structure & algorithms (min-cut / s-t cut, Schur complements, effective resistance, spectral sparsification, hyperedge contraction, DAG/lattice scheduling, community detection, minimum-cost flow, quotient-LP) unlock **genuinely new `N1/N2` inference solutions** that plug directly into our `CrystalSpec` (`Qwen3-4B` / `Qwen2.5-1.5B` + fused Triton `BK=128` + speculative decoding) attack!

## Primary Grounding Files
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/MASTER_INFERENCE_CEILING_BLUEPRINT_DEC24.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/BLUEPRINT_L1_NEON.md` (`CrystalSpec-Q2`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/BLUEPRINT_L2_ASTRA.md` (Shared-`E_0` Rank-4 hyperedge contraction!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/LPI330_TRANSFER_NEON.md` & `LPI330_TRANSFER_QWEN4MAX.md`

## Strict Law-5 Discipline (Stage A -> Stage B — ZERO Graph-Washing / Metaphor Smuggling!)
Do NOT take an existing heuristic and redraw it with circles and arrows. For EVERY graph representation below (plus any **6th novel graph representation** you discover!), prove:
1. **Exact Graph Object `G = (V, E, w)` (or Hypergraph `H = (V, E_H)`):** exact vertices, edges, weights, constraints, and hardware-physics cost model.
2. **Exact Graph Theorem / Algorithm:** what exact polynomial-time, spectral, min-cut, Schur-complement, or flow/LP algorithm solves it (AND whether prior art like `TVM/XLA/Inductor`, `FlashInfer`, `H2O`, `Sequoia`, `HAWQ`, `Q-Sparse` already does it — honest `N0/N1/N2` score!).
3. **Why Non-Graph Methods Miss It:** concrete quantitative gap vs naive greedy / uniform / tree / standard compiler fusion.
4. **Ruthless Kill Test:** if causal attention, SRAM capacity, kernel launch latency, or `LPI-329`'s expander isotropy kills the graph formulation, **KILL IT ON T4 PHYSICS** (do not hand-wave!).

## Five Mandatory Graph Candidates (+ Open 6th Wildcard Slot)
1. **G1 — Signed Cross-Layer Quantization Epistasis Graph (`V = 252` linear mats, `w(u,v) = I(u,v) = KL(do(u,v)) - delta_u - delta_v`):**
   - When `I(u,v)` is signed (destructive compounding vs cross-layer compensation!), bit-width allocation (`Q2` vs `W4`) subject to exact measured GPU latency is Quadratic Pseudo-Boolean Optimization / Weighted Cut / Signed-Graph Spectral/LP relaxation (and its Schur complement eliminates interior layers to expose exact boundary islands!). Does QPBO / s-t min-cut / semidefinite or Quotient-LP relaxation beat greedy & Verge-Bees?
2. **G2 — Speculative Verification DAG / Lattice vs Tree (and Multi-Sequence Batch-Verification Prefix-Sharing Forest):**
   - Every speculative decoder (`Medusa`, `EAGLE-3`, `Sequoia`) restricts candidates to a **tree**. Can causal attention EVER verify a **recombining DAG** (merging identical suffixes or shared intermediate states across branches), OR is single-sequence DAG recombination T4-impossible for exact causal self-attention? What about **Bipartite / Min-Cost Flow Verification-Mask Packing** across batch `B > 1` or **Token-Transition Markov Graph** (n-gram / suffix automaton / multi-path draft cache fused with `E_0` shared-read)?
3. **G3 — Transformer Decode/Verify HBM Dataflow Hypergraph (Bounded-SRAM Hyperedge Contraction / Min-Cut):**
   - Notice Astra's Shared-`E_0` trick (`BLUEPRINT_L2_ASTRA.md`) is literally a **hyperedge contraction** cutting a `778 MB` HBM edge! Build the exact byte-weighted HBM dataflow hypergraph of our `Qwen3-4B` (`Q2/W4` + `FWHT` + `SwiGLU` + `RoPE` + `GQA` + `Shared-E_0` + `Draft`) decode+verify step under real `L40S`/`H200`/`RTX 3080` SRAM limits (`99–228 KB/SM`), and run exact hypergraph min-cut / contraction analysis to find ANY uncontracted high-byte edges (`RMSNorm+FWHT+QKV`? `Gate+Up+SwiGLU+FWHT`? `Draft-verify shared residual read`?!) that standard `torch.compile`/Triton misses!
4. **G4 — Long-Context KV-Cache Effective-Resistance / Schur-Complement Attention Graph:**
   - Represent the causal attention matrix as a directed/bipartite token-dependency graph; does **Effective-Resistance Spectral Sparsification** or **Schur-Complement Landmark Elimination** (absorbing dropped tokens' key/value mass into surviving landmarks via exact Woodbury-Schur!) strictly beat `H2O` / `SnapKV` / `StreamingLLM` on `32K–128K` needle/RULER at fixed KV budget?
5. **G5 — Vocabulary / `lm_head` Co-Occurrence Community Graph (`151,936` tokens):**
   - Partitioning the `151,936`-token vocabulary using its empirical next-token transition / embedding-similarity graph into communities or a **2-level Graph-Clustered `lm_head`** (only reading the active top-$k$ vocab clusters' rows of `E_0` — cutting the `778 MB` `lm_head` HBM read by `4×–8×` for exact or certified-upper-bound top-1 / speculative verification!!). WAIT: check exact branch-and-bound / upper-bound pruning (`max_{v in C} h^T e_v <= ||h|| * R_C + h^T mu_C` — exact geometric Cauchy-Schwarz cone pruning on the vocab graph!!): can **exact lossless `argmax` / top-p verification** skip `75%+` of `E_0` HBM reads with **ZERO accuracy loss (`KL = 0.0000`)**?! Stress-test this ruthlessly!
6. **G6 — Wildcard Graph Discovery (Open Slot):**
   - Any other exact graph formulation of inference (e.g., **Split-K / Wave-Quantization SM-Scheduling Dependency Graph**, **Block-Sparse Attention Cayley/Expander Graph**, **Cross-Layer Residual Transport Flow Graph**) that beats G1–G5!

## Required Output
1. Brutal `G1..G6` Scorecard (`N0/N1/N2`, exact graph theorem, exact HBM/tok-s/PPL delta, survive vs T4 kill).
2. Top 1–2 **immediately actionable** graph upgrades that plug cleanly into our **Phase 0 (`$0` local RTX 3080)** or **Phase 1 (`<= $2.50` Modal H200)** `CrystalSpec` run WITHOUT derailing our `<= $129.19` budget.
3. Exact `<= $0.50` (or `$0` local) falsifiable kill gate for each surviving graph upgrade (matched non-graph null + exact pass/kill threshold).
