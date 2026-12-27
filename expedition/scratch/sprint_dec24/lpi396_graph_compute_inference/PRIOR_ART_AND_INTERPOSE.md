# LPI396 — Turn-0 Interposition & Honest Prior-Art Landscape
## Graph-theoretic alternatives to (1) 1D string tokenizers and (2) dense complete-graph softmax Transformers

**Law-4 mode: N0.** All prior-art entries below were fetched live from the arXiv API
(`https://export.arxiv.org/api/query`, bounded `timeout 20`/`30` per call, zero CAPTCHA bypass)
during this session; raw XML preserved in `prior_art/`. No priority claim is made anywhere.
Local theorem bridges were read only via bounded `rg`/`ls`/`head`.

---

## (a) SOP-19 Turn-0 Interposition — pillar hits & local theorem bridges

Command: `portal_ingest_interpose.py --title "Graph-theoretic alternatives to tokenizers and transformers" --text "<domain-stripped bare operators>" --json`
Full output: `interpose_lpi396.json` (schema `aletheia.turn0_interpose.v1`, RAG available, guard `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`).

**Result: 4 / 7 pillars hit.**

| Pillar | Hit | Score | Matched primitives (bare terms) | Archive anchors surfaced |
|---|---|---|---|---|
| architecture_silicon | yes | 4 | `fast_transform_fourier_hadamard` ("spectral"); `recurrent_loop_state_transport` ("cayley", "contraction", "holonomy") | Track S164 (FWHT/Monarch HoloSphere-V5), S156b, S126 (HoloEmit Lean PTX), S189 (SiliSphere) |
| bio_connectome | yes | 2 | `neural_belief_message_passing` ("belief propagation", "message passing") | Track S102/S162 (MaleCNS Drosophila connectome), Portals P106/P221 |
| pure_math_formal | yes | 2 | `spectral_inertia_duality` ("laplacian"); `collective_sheaf_game_topology` ("sheaf") | Track S204 (Farkas peeling), S21h, S105, S21d |
| optimization_quantization | yes | 1 | `discrete_sign_pruning_mask` ("sparse") | Tracks S77, S67, S31, S175d |
| historical_heritage / physical_engineering / verification_swarm | no | 0 | — | — |

### Verified local workspace theorem bridges (all read in bounded form)

1. **weft-loom#61 (issue, ahrazzle, 2026-12-27) — the exact "reconfigurable typed hypergraph over frozen operator banks" proposal.**
   Graph-conditioned intelligence: task graph as reconfigurable interconnect over a frozen, hashed bank of typed operators. Local proofs in `weft_loom_pr61/closure_causal_capacity.md`: network capacity = min cut (Menger, [K]); **Fact 10 [P]**: outputs depend on inputs only through a cut; **Jacobian rank ≤ capacity**; **Fact 11 [P]**: bound exact for generic linear weights. Adjacent issue #62 same author. This is the single strongest local bridge — it is our own prior statement of pillar 6.
2. **braid_schur_eig** — SOP-22b exact-rational Schur-complement suite: **SEIG-1 Woodbury–Schur commutation & telescoping chain rule** (`prod(1+S_t) = det ratio`, exact `2648306/8281`), SEIG-2..5; `verify_schur_eig_braid.py` stdlib `Fraction`, 24/24 + 7/7 planted faults, bit-identical 3-mode replay. Direct bridge to **Kron reduction / Schur-complement multiscale coarsening**.
3. **lpi393_avian_continuum_latency** — wave/Green's-function propagation vs attention path on graphs: exact Green functions `G1, G3` (max sample error `1.11e-16`); sparse-hybrid projection matched dense mean to `4.45e-16`; calibrated accuracy `.7537` vs `.5007`; attention path missed 128-step deadline. Bridge to **Green's-function-preserving coarsening** and **sparse message passing**.
4. **lpi392_loxo_rel_vs_rope** — projective SL(2,ℂ) loxodromic (Cayley-transform) relative positional encoding + U(1)-covariant complex phase-coherent attention vs RoPE. Bridge to **Cayley expanders** and **complex connection Laplacians**.
5. **new_math_why_peel_braid** — Lean-verified pure math: triangle vertex gauges, **sign obstruction is an actual coboundary**, nearest integral Walsh image; digit-rectangle cutoffs, line-parity involutions, spectral lifting. Bridge to **sheaf/holonomy coboundary obstructions** (Stage-1 S4).
6. **lpi391/lpi392 interpose.json deliverables** in each study dir confirm the same SOP-19 gate was applied previously (consistency of method).

---

## (b) Honest Law-4 N0 prior-art landscape

### Track A — Graph-based / structural / compression-based tokenization & non-BPE front-ends

| Prior art (arXiv, fetched live) | Status |
|---|---|
| Byte Latent Transformer, `2412.09871`; Fast BLT `2605.08044` | **SOLVED**: byte-level input with learned latent patches — the dominant non-BPE front-end |
| SpaceByte `2404.14408`; MEGABYTE `2305.07185` | **SOLVED**: tokenization-free byte/megabyte transformers |
| Re-Pair / SLP / Sequitur grammar compression `1704.08558`, `1908.04933`, `1611.01479`, `1711.03205` | **SOLVED** as classical compression; never adopted as neural front-end |
| "Byte Pair Encoding is Suboptimal for LM Pretraining" `2004.03720`; "Theoretical Analysis of BPE" `2411.08671` | BPE/Unigram pathologies **documented** |
| E-graph rewriting `2305.19203`, `2312.06004`, `2111.12116`, `2205.14989` | **SOLVED** in compilers/verification; **zero hits** for e-graph × tokenizer (`A5`, `A5b`) |
| "Straight-line program" × tokenizer query (`A7`) | **0 results — confirmed gap** |
| Kron reduction / effective resistance `1102.2950`, `2202.12560`, `2403.00400`, `2603.29675` | **SOLVED** in electrical-network/graph theory; not yet inside ML inference |

**Track A genuine open gap:** a *canonical graph/grammar tokenizer* — quotient-DAG / e-graph / WL-color-refinement compression used as a drop-in neural LM front-end with proved compression/redundancy bounds. Every component exists in the literature separately; the combination has no published presence (two zero-hit queries support this).

### Track B — Graph-theoretic Transformer replacements & operators

| Prior art (arXiv, fetched live) | Status |
|---|---|
| Exphormer `2303.06147`; "Even Sparser Graph Transformers" `2411.16278`; GEN `2401.01233` | **SOLVED** for graph data; expander attention as LM topology at language scale **open** |
| BigBird `2007.14062`, LittleBird `2210.11870` | **SOLVED**: sparse attention generally |
| Neural Sheaf Diffusion `2202.04579` (Bodnar et al.); Sheaf NN + Connection Laplacians `2206.08702`; Deep `2605.19021`, Polynomial `2512.00242`, Hypergraph `2505.05702`, Clifford `2610.01322`, Bayesian `2410.09590` sheaf variants | **SOLVED** as GNN/diffusion variants; **not** as dense-softmax transformer replacements at language scale |
| Simplicial message passing `2305.07100`, `2402.10011`, `2307.05392`, `2312.11862` | **SOLVED** (MPSN/CWN family); triangle-holonomy attention term open |
| Tensor-network language model `1710.10248` | **SOLVED** at small scale |
| BP Neural Networks `2007.00295`; Neural Enhanced BP `2003.01998`; Differentiable Nonparametric BP `2101.05948`, `2303.04616` | **SOLVED** |
| Algorithmic Alignment `2008.03229` (Xu et al.); Saturated Transformers = TC0 `2106.16213`; Log-precision limits `2207.00729`; Average-hard attention TC0 `2308.03212` | **Obstructions SOLVED**: constant-depth/saturated/log-precision transformers provably fail parity/cycle-type tasks |
| Graphormer `2203.04810`, Mesh Graphormer `2104.00272`, GraphGPS `2505.21421` | **SOLVED** for graph learning |

**Track B genuine open gaps:** (i) Cayley/Ramanujan **expander-sparse attention for language modeling** with spectral-gap and O(log N)-diameter guarantees — Exphormer covers graphs, not LM sequences; (ii) **sheaf/connection-Laplacian attention with simplicial 2-cell holonomy** `T = Σ Re tr(C* B A*)` replacing scalar nonnegative Perron–Frobenius softmax weights; (iii) **Kron-reduction multiscale coarsening** preserving effective resistance/Green's functions *inside* inference. The TC0/algorithmic-alignment obstructions are the honest reason dense softmax transformers are the wrong substrate for several task classes — sparse/graph operators are candidate escapes, not yet demonstrated.

---

## (c) Stage separation

### Stage-1 — Pure math questions (zero ML framing; formalizer-suitable)

- **S1. Canonical compression vs prefix-free partitioning.** Do canonical Weisfeiler–Lehman color-refinement quotients of path graphs yield prefix-free codes with bounded redundancy? Relation to the smallest-grammar (SLP) problem; quotient-DAG vs 1D string partitioning.
- **S2. Kron/Schur coarsening chain identities.** Exact rational Schur-complement coarsening preserves effective resistance and Green's functions; telescoping determinant identities (local bridge: SEIG-1).
- **S3. Expander certificates over frozen operator banks.** Explicit Cayley/Ramanujan constructions with exact `λ2 ≤ 2√(d−1)` certificates and O(log N)-diameter routing tables, exactly verifiable in rational arithmetic.
- **S4. Sheaf connection Laplacians & holonomy coboundaries.** Spectra of O(d) connection Laplacians vs scalar Laplacians; triangle holonomy `T = Σ Re tr(C* B A*)` as a coboundary obstruction (local bridge: new_math sign-obstruction-as-coboundary); classification of holonomy-invariant subspaces.
- **S5. Treewidth of network-induced factor graphs.** Exact treewidth/junction-tree bounds for factor graphs induced by k-layer networks (local bridge: closure-by-capacity min-cut, Menger).

### Stage-2 — Compute & inference experiments (matched-budget, explicit kill gates)

| # | Experiment | Kill gate |
|---|---|---|
| E1 | Graph-canonical (WL/e-graph/SLP) tokenizer vs BPE, matched params/steps | Kill if >5% perplexity regression at equal budget, or no compression gain over a Re-Pair baseline |
| E2 | Cayley/expander-sparse attention vs dense softmax, matched FLOPs | Kill if it fails associative-recall/parity tasks where dense succeeds, or <2× speedup at N≥4096 |
| E3 | Sheaf/connection-Laplacian attention + holonomy term vs scalar softmax | Kill if holonomy term gives <3pp gain on heterophilic/signed tasks |
| E4 | Kron-coarsened multiscale inference vs dense | Kill on any exact-replay parity failure or Green's-function error >1e-8 |
| E5 | Reconfigurable typed hypergraph over frozen operator bank (weft-loom#61 arms A–D) | Follow pr61 preregistration: 9 matched arms, ≥5 seeds, Pareto curves, no composite score |

---

*Raw arXiv responses: `prior_art/*.xml`. Interposition output: `interpose_lpi396.json`. No shell command exceeded `timeout 45`; no `pkill`/`killall` used.*
