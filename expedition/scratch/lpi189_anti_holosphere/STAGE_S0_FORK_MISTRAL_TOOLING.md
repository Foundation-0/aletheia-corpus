# STAGE S0 — FORK A (Live Tooling Spherical-Imprint Cancellation Ablation & Recursive SOP-27 Peel)

Blinded fork report for `LPI-189` / `SOP-26`, Part I (tooling). Worked independently from the
Problem Specification and the referenced repo artifacts only; no sibling blinded outputs were read.

- **Benchmark script:** `work/verify_tooling_imprint_cancellation.py` (stdlib-only, zero
  floating-point, zero bare asserts, exact `int`/`Fraction` throughout, runtime self-scan enforcing
  all three hygiene properties).
- **Benchmark output:** `work/kg_tool_output.json`; R4 parity artifacts in `work/r4_tooling/`.
- **Adversarial lens:** `work/STAGE_S0_LENS2_adversarial_redteam.md` (independent red-team of this fork).

---

## 0. Executive summary

1. **The tooling imprint is real, hardcoded, and exactly measurable — but it lives primarily in the
   ontology (tags, fingerprints, anchors, channel weights), not in the retrieval dynamics.**
   49.36% of the live corpus (`115/233` of 1398 nodes) carries at least one holospheric hub tag
   (`cayley_su2_unitary`, `lattice_sphere_packing`, `spherical_harmonic_gegenbauer`), because the
   graph builder auto-enriches node tags by re-fingerprinting node text against breadth-first
   substring patterns (`tools/epistemic_rag_graph.py:1072`).
2. **KG-TOOL executed (exact Z/Q, 20 balanced queries, 3x R4 byte-identical).** Cancelling the three
   holospheric hubs + swapping the L2/cosine/RRF stack for exact L1/Jaccard/Borda rank-order fusion
   drops holospheric-content top-12 retrieval on the 10 non-spherical queries by exactly
   **Delta_ns = 7/120** (from `1/6` to `13/120`), while the geometric control is **exactly intact**
   (**Delta_g = 0/1**, both `5/24`): on genuinely geometric queries the cancelled tooling retrieves
   the same amount of holospheric content, because there it is relevance, not imprint.
   Differential imprint **Delta_holo = Delta_ns - Delta_g = 7/120**.
3. **Ontology-level imprint (exact):** 2/10 non-spherical arithmetic queries are fingerprinted onto
   the `lattice_sphere_packing` hub (a pure-gcd/amicable query and a prime-sieve/divisor query —
   zero sphere content); 2/10 non-spherical queries (Strassen tensor rank, p-adic ultrametric)
   fire **no** catalog operator at all (catalog blindness); the Fisher–Rao information-geometry
   query is misrouted to `rigid_polyhedra_geometry` (the catalog has no information-geometry
   operator); the portal ingest hardcodes `holosphere`/`cayley`/`holoemit` as 3/7 of the
   `architecture_silicon` retrieval anchors (`tools/portal_ingest_interpose.py:32`).
4. **Self-peel of LPI-188:** the prior peel's Layer-0 "~25-35% tooling selection bias" was an
   unexecuted prose estimate — now tagged `FALSE_BEDROCK_SUSPECT` and replaced by the exact
   measurements above; its Layer-5 "T1-T4 False-Bedrock Sieve" was labeled but never executed —
   executed per-wall in §4.2 below.

---

## 1. Scope, artifacts, and method

Audited files (all six, read in full or in the relevant regions, line numbers verified by direct
inspection): `tools/caelis_interpose.py` (112 lines), `tools/epistemic_rag_graph.py` (1855),
`tools/epistemic_rag_spectral_rerank.py` (884), `tools/epistemic_web_indexer.py` (1519),
`tools/portal_ingest_interpose.py` (452), `tools/braid_matcher.py` (3662); plus the gate
`tools/sop27_generative_gate.py` and the prior peel artifacts `scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md`
and `scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md`.

The benchmark reads the **real** keyword/ontology structures live from the tools (parsed via `ast`
from source, pinned by SHA-256) and the **real** corpus
(`cartography/EPISTEMIC_WEB_INDEX.json`, 1398 nodes, SHA-256
`78f68361f3ecb8f81f3ef741e4adab8c389897e33d5382f894f77adfced8d53e`):

| Structure | Source | SHA-256 (prefix) |
|---|---|---|
| `OPERATOR_CATALOG` (30 operators), `OBSTRUCTION_CATALOG` (13), `KIND_TO_NODE_TYPE` | `tools/epistemic_rag_graph.py` | `ea5791ef7cf78828` |
| `OPERATOR_RULES` (indexer fingerprint rules) | `tools/epistemic_web_indexer.py` | `66d90ad58bf304f4` |
| `PILLAR_ARCHIVE_ANCHORS` (portal retrieval anchors) | `tools/portal_ingest_interpose.py` | `e8a0b7a06d4dead1` |

Provenance of the simulation: the unmodified variant mirrors `build_rag_graph_data` (hub nodes
`op:<slug>` at `tools/epistemic_rag_graph.py:1038`, tag enrichment at `:1072`, `PROVES_OPERATOR`
hub edges with the real `op_w` weights at `:1129-1130`, `top_connections` edges with real
`score_q` rationals), `extract_rag_fingerprints` (substring match on NFKD-lowercased text),
`compute_ppr_2hop` (integer-scaled, `PPR_SCALE=1_000_000`, seed weight 3 per extracted hub at
`:1663/:1667`), and `fuse_rrf_exact` hybrid weights `{fts:1, dense:2, ppr:4}` at `:1686`.
The cancelled variant strips the three holo hubs from catalog, node tags, and hub graph, replaces
the exact-cosine (L2) dense channel with exact L1 (Manhattan) + exact Jaccard (`Fraction`) channels,
and replaces RRF with exact rank-order (Borda) fusion.

---

## 2. Part I — Tooling audit: hardcoded spherical / Cayley / holosphere / L2-cosine / spectral imprints

All citations verified against the current files. Classified by imprint type:
**HUB** = holospheric hub tag/ontology entry; **PROJ** = spherical/Cayley projection;
**MET** = L2/cosine/spectral metric; **ANCH** = hardcoded retrieval anchor; **W** = hardcoded channel weight.

### 2.1 `tools/epistemic_rag_graph.py` (RAG graph builder + query engine)

| # | Citation | Imprint | Type |
|---|---|---|---|
| C1 | `tools/epistemic_rag_graph.py:150` | `"cayley_su2_unitary", "SU(2)", "Rational Cayley SU(2) Unitary Holonomy (S^3)"` — hub entry naming $S^3$ | HUB |
| C2 | `tools/epistemic_rag_graph.py:152-154` | hub patterns include `"hypersphere", "holosphere", "unitary", "spinor", "norm-preserving rotation"` — breadth-first substring net | HUB |
| C3 | `tools/epistemic_rag_graph.py:205-208` | `"spherical_harmonic_gegenbauer"` hub; patterns include plain `"fourier", "chebyshev", "spectral"` | HUB |
| C4 | `tools/epistemic_rag_graph.py:212` | Woodbury summary hardcodes `"(HoloSphere S_fast + V_ring, Chunk32, HMMA)"` | HUB |
| C5 | `tools/epistemic_rag_graph.py:275-277` | `"lattice_sphere_packing", "E_8"` hub whose patterns include pure-arithmetic tokens `"coprime", "divisor", "amicable", "thabit"` | HUB |
| C6 | `tools/epistemic_rag_graph.py:395-397` | `orthogonal_shrinkage` obstruction: *"Iterative projection drift eroding unit-sphere norm or orthogonality"* | PROJ |
| C7 | `tools/epistemic_rag_graph.py:455` | `_OP_PATTERNS` built directly from `OPERATOR_CATALOG` — every hub pattern becomes a live fingerprint rule | HUB |
| C8 | `tools/epistemic_rag_graph.py:536`, `:625` | `bridge_targets` hardcode `"repo:Moissanite-Labs/holosphere"` | ANCH |
| C9 | `tools/epistemic_rag_graph.py:654-664` | `lean:holosphere/HoloSphereInvariants.lean` bundle node tagged `cayley_su2_unitary` | HUB |
| C10 | `tools/epistemic_rag_graph.py:1038` | canonical `op:<slug>` hub nodes injected into the graph for every catalog entry | HUB |
| C11 | `tools/epistemic_rag_graph.py:1072` | **tag enrichment**: `extract_rag_fingerprints(f"{nid} {title}\n{summary}")` re-tags every corpus node by text — the saturation mechanism (measured: `115/233` of corpus) | HUB |
| C12 | `tools/epistemic_rag_graph.py:1129-1130` | `PROVES_OPERATOR` edges wire every node to its `op:` hubs (weight `op_w` up to `2/1`) | HUB |
| C13 | `tools/epistemic_rag_graph.py:1184` | `quantize_unit_vector_i16`: *"Quantize an L2-normalized embedding vector"* | MET |
| C14 | `tools/epistemic_rag_graph.py:1209-1210` | `cosine_i16_exact`: exact Fraction **cosine** proxy over quantized unit vectors | MET |
| C15 | `tools/epistemic_rag_graph.py:1593` | `torch.nn.functional.normalize(pooled, p=2, dim=1)` — hard $L^2$ normalization of all dense embeddings | MET |
| C16 | `tools/epistemic_rag_graph.py:1663, :1667` | PPR seed weight `Fraction(3,1)` per extracted operator/obstruction hub | W |
| C17 | `tools/epistemic_rag_graph.py:1686` | hybrid RRF fusion weights `{"fts": 1, "dense": 2, "ppr": 4}` — graph/hub channel weighted 4x lexical | W |

### 2.2 `tools/epistemic_rag_spectral_rerank.py` (spectral/Caelis reranker)

| # | Citation | Imprint | Type |
|---|---|---|---|
| C18 | `tools/epistemic_rag_spectral_rerank.py:77` | `orthogonal_cayley_transport` axis regex: `cayley\|so(d)\|su(2)\|unit-sphere\|hypersphere\|holonomy\|norm-preserv...` | PROJ |
| C19 | `tools/epistemic_rag_spectral_rerank.py:78` | `spectral_contraction_stability` axis: `spectral\|eigenval\|gram matrix\|psd...` | MET |
| C20 | `tools/epistemic_rag_spectral_rerank.py:83` | `norm_energy_conservation` axis: `parseval\|minimum-norm\|isometr\|unitary\|symplectic...` | MET |
| C21 | `tools/epistemic_rag_spectral_rerank.py:104-106` | `_norm_rows`: every feature matrix row $L^2$-normalized (`np.linalg.norm`, divide) | MET |
| C22 | `tools/epistemic_rag_spectral_rerank.py:305-307` | TF-IDF vectors $L^2$-normalized (`vec /= norm`) | MET |
| C23 | `tools/epistemic_rag_spectral_rerank.py:313-316` | **hardcoded channel weights**: `0.55*lex, 1.00*op, 0.45*p31, 0.40*c16` — the operator channel (containing the Cayley axis C18) is weighted highest, above lexical | W |
| C24 | `tools/epistemic_rag_spectral_rerank.py:322-323` | `_project_pi_perp`: SVD subspace projection then re-`$L^2$`-normalization | MET |
| C25 | `tools/epistemic_rag_spectral_rerank.py:327-333` | prompt-conditioned scoring: query $L^2$-normalized, cosine similarity against $L^2$-normalized target rows | MET |
| C26 | `tools/epistemic_rag_spectral_rerank.py:419` | `T_struct_rad = tanh(norm(T_struct))` — radial (norm) gating of the structural prior | MET |
| C27 | `tools/epistemic_rag_spectral_rerank.py:525` | vendor-regex block hardcodes `holosphere\|holoemit\|...` | ANCH |

### 2.3 `tools/epistemic_web_indexer.py` (web indexer / ontology source)

| # | Citation | Imprint | Type |
|---|---|---|---|
| C28 | `tools/epistemic_web_indexer.py:130` | `"Moissanite-Labs/holosphere"` in the indexed repo allowlist | ANCH |
| C29 | `tools/epistemic_web_indexer.py:161-163` | `OPERATOR_RULES` `cayley_su2_unitary` patterns (`cayley, su(2), quaternion, s^3, 3-sphere, hopf, hypersphere, holosphere, unitary, so(8)...`) | HUB |
| C30 | `tools/epistemic_web_indexer.py:195` | spherical-harmonic rule patterns include `"fourier", "chebyshev", "spectral"` | HUB |
| C31 | `tools/epistemic_web_indexer.py:241-242` | `lattice_sphere_packing` rule (`lattice, sphere packing, e8, leech, niemeier, honeycomb, coprime, divisor...`) | HUB |
| C32 | `tools/epistemic_web_indexer.py:289` | `orthogonal_shrinkage` rule: `"shrinkage", "orthogon", "renorm", "norm collapse", "projection drift"` | PROJ |
| C33 | `tools/epistemic_web_indexer.py:1046` | key-derivation base list hardcodes `"holosphere"` | ANCH |

Cross-file consistency (measured exactly by the benchmark): the `lattice_sphere_packing` (16 shared
patterns) and `spherical_harmonic_gegenbauer` (9 shared) rule sets are **identical** between
`epistemic_rag_graph.py` and `epistemic_web_indexer.py`; `cayley_su2_unitary` differs exactly by
graph-only `{norm-preserving rotation, path-ordered product, spinor, unit-norm four-component}`
and indexer-only `{s³}` (13 shared) — the imprint is duplicated across two independent files.

### 2.4 `tools/portal_ingest_interpose.py` (portal ingest / query routing)

| # | Citation | Imprint | Type |
|---|---|---|---|
| C34 | `tools/portal_ingest_interpose.py:32` | `PILLAR_ARCHIVE_ANCHORS["architecture_silicon"] = ("holosphere", "silikernels", "fwht", "monarch", "cayley", "sm_86", "holoemit")` — **3/7 anchors holospheric** (measured) | ANCH |
| C35 | `tools/portal_ingest_interpose.py:59-60` | pillar label/repos: *"Architecture & Silicon (HoloSphere / SiliKernels / HoloEmit / SiliSense)"* | ANCH |
| C36 | `tools/portal_ingest_interpose.py:62` | `fast_transform_fourier_hadamard` regex routes `spectral\|fourier\|hadamard...` into the architecture pillar | ANCH |
| C37 | `tools/portal_ingest_interpose.py:63` | `recurrent_loop_state_transport` regex routes `holonomy\|cayley\|su\(2\)\|woodbury\|fixed-point...` | PROJ |
| C38 | `tools/portal_ingest_interpose.py:80` | `spectral_inertia_duality` regex: `krein\|sylvester\|inertia\|hodge\|harmonic\|laplacian...` | MET |

### 2.5 `tools/caelis_interpose.py` (Caelis interposition CLI)

| # | Citation | Imprint | Type |
|---|---|---|---|
| C39 | `tools/caelis_interpose.py:5` | docstring: *"Integrates the Caelis 3-body Cayley triangle hyperspherical architecture directly into Aletheia's Law-5 workflow"* | PROJ |
| C40 | `tools/caelis_interpose.py:31` | imports `euclidean_cosine_baseline` — cosine is the built-in baseline metric | MET |
| C41 | `tools/caelis_interpose.py:57` | CLI description: *"gauge-invariant 3-body Cayley triangle operator interposition tool"* | PROJ |
| C42 | `tools/caelis_interpose.py:62` | `--benchmark` flag: *"cross-domain SO(d) invariance ablation vs cosine"* — $SO(d)$ invariance baked into the benchmark design | PROJ/MET |

### 2.6 `tools/braid_matcher.py` (braid matcher / operator cards)

| # | Citation | Imprint | Type |
|---|---|---|---|
| C43 | `tools/braid_matcher.py:1410-1416` | `KEY_CAYLEY_SU2_UNITARY_HOLONOMY` / `RATIONAL_CAYLEY_SU2_UNITARY_TRANSPORT` key: *"rational Cayley SU(2) unitary transport eliminating commutator & norm drift"* | PROJ |
| C44 | `tools/braid_matcher.py:1497-1499` | `ORTHOGONAL_NORM_SHRINKAGE` lock: *"Iterative projection drift erodes unit-sphere norm or orthogonality across layers"* | PROJ |
| C45 | `tools/braid_matcher.py:2138-2146` | `kill:s121_spheremap_falsified` card: *"SphereMap non-unitary projection lost -6.69pp ... due to commutator & orthogonal shrinkage drift"* | PROJ |
| C46 | `tools/braid_matcher.py:874-875`, `:980` | `CROSS_ZONE_W_CROSS_ZERO_N_OVER_M_SPECTRAL_LIFT` and *"Exact Riccati spectral clamp G_3(3/5)=49/25"* — spectral framing of stability certificates | MET |

**Audit total: 46 exact `file:line` citations across all six files** (threshold was >=12).

---

## 3. Part II — KG-TOOL: exact counterfactual cancellation benchmark

### 3.1 Protocol

- **Queries:** 20 balanced — 10 non-spherical discrete/combinatorial/arithmetic + 10
  geometric/physical (full list in `work/kg_tool_output.json` under `per_query`).
- **Corpus:** the real 1398-node index; hub graph built exactly as the live builder does.
- **Top-k:** `k=12` (the tool default), taxonomy nodes excluded (mirrors `exclude_taxonomy_nodes`).
- **Unmodified variant:** real catalog fingerprints + hub-seeded exact 2-hop PPR (seed weight 3,
  `PPR_SCALE=1_000_000`) + exact-cosine dense channel over integer term-count vectors (ranked by
  exact integer cross-multiplication `dot_i^2 * norm2_j` vs `dot_j^2 * norm2_i` — no floating point)
  + exact RRF `{fts:1, dense:2, ppr:4}`, `k_rrf=20`; FTS channel uses exact length-normalized term
  density `Fraction(overlap, doc_len)` (BM25-style length normalization).
- **Cancelled variant:** holo hubs `{cayley_su2_unitary, lattice_sphere_packing,
  spherical_harmonic_gegenbauer}` stripped from catalog/tags/graph (fail-closed `require` verifies
  the cancelled fingerprinter emits them at rate exactly `0/1`); dense channel replaced by exact
  L1 + exact Jaccard; RRF replaced by exact Borda rank-order fusion over `{fts, L1, Jaccard, ppr}`.
- **Classifiers (fixed on the unmodified graph so the ablation cannot move the goalposts):**
  `HOLO_TAG` = node's (unmodified) operator tags intersect the stripped hub set;
  `HOLO_CONTENT` = title+summary matches a fixed holospheric-geometry lexicon
  (`sphere|cayley|quaternion|holosphere|hopf|hypersphere|su(2)|leech|niemeier|gegenbauer|stereographic|astrolabe|e8|e_8`).
- **Hygiene (runtime-enforced by self-scan of the script):** 0 bare `assert` lines, 0
  floating-point call lines, stdlib-only imports (whitelist-checked), all outputs exact
  `int`/`Fraction` rendered as `n/d`.

### 3.2 Exact results — aggregate hit rates (Fractions of top-12 slots)

| Metric | Non-spherical unmod | Non-spherical cancelled | Geometric unmod | Geometric cancelled | Delta_ns | Delta_g | Delta_holo |
|---|---|---|---|---|---|---|---|
| HOLO_CONTENT | `1/6` (20/120) | `13/120` | `5/24` (25/120) | `5/24` (25/120) | **`+7/120`** | **`0/1`** | **`+7/120`** |
| HOLO_TAG | `23/40` (69/120) | `17/30` (68/120) | `23/40` (69/120) | `67/120` | `+1/120` | `+1/60` | `-1/120` |

Sign convention: `Delta = H(unmodified) - H(cancelled)`; positive means cancellation **reduced**
holospheric retrieval. **The content-metric imprint is confirmed exactly on non-spherical queries
(`+7/120`) with the geometric control exactly intact (`0/1`)** — cancellation costs nothing where
the holospheric content is genuine relevance. The tag metric is saturated (corpus baseline
`115/233` = 49.36% of all nodes are holo-tagged) and therefore nearly uninformative at top-12;
this saturation is itself the headline ontology finding.

### 3.3 Exact results — per-query (holo-content hits in top-12, unmod vs cancelled)

| Group | Query (abridged) | Unmod fingerprint `q_ops` | uContent | cContent |
|---|---|---|---|---|
| non-sph | gcd coprime divisor amicable thabit | `[lattice_sphere_packing]` | 0 | 0 |
| non-sph | hamming parity syndrome gf2 xor secded | `[secded_a16_hamming]` | 3 | 1 |
| non-sph | chinese remainder crt modular ring split | `[lean4_pure_init, fangcheng_noncoprime_crt]` | 4 | 4 |
| non-sph | strassen matrix multiplication tensor rank | `[]` (blind) | 2 | 1 |
| non-sph | p-adic valuation ultrametric triangle | `[]` (blind) | 1 | 0 |
| non-sph | merkle snapshot rollback bounded edit | `[weft_16b_rollback]` | 2 | 1 |
| non-sph | binomial pascal meru-prastara pingala | `[pingala_binary_hypercube]` | 2 | 2 |
| non-sph | sorting network bitonic permutation | `[formal_statement_fidelity]` | 2 | 2 |
| non-sph | prime sieve divisor zeta fluctuation | `[lattice_sphere_packing]` | 2 | 2 |
| non-sph | graph laplacian minor schur conductance | `[aletheia_calculus]` | 2 | 0 |
| geom | cayley rotation so3 quaternion su2 | `[cayley_su2_unitary]` | 8 | 7 |
| geom | kepler orbit epicycle antikythera | `[celestial_astrometry, thermal_structural_optifab]` | 0 | 0 |
| geom | sphere packing lattice e8 leech | `[lattice_sphere_packing]` | 7 | 4 |
| geom | **fisher rao information geometry simplex** | `[rigid_polyhedra_geometry]` (misrouted) | 1 | 3 |
| geom | stereographic projection astrolabe | `[stereographic_weierstrass]` | 3 | 2 |
| geom | reflection caustic optics rainbow | `[rigid_polyhedra_geometry]` | 0 | 0 |
| geom | rigid polyhedra curvature khayyam | `[rigid_polyhedra_geometry]` | 5 | 6 |
| geom | hydraulic conductance venturi darcy | `[aletheia_calculus, thermal_structural_optifab]` | 0 | 0 |
| geom | fourier spectral harmonic gegenbauer | `[spherical_harmonic_gegenbauer]` | 0 | 2 |
| geom | cat(0) hadamard cone circumcenter | `[banach_cubic_contraction]` | 1 | 1 |

### 3.4 Ontology-level imprint metrics (exact)

| Metric | Value |
|---|---|
| Corpus nodes holo-tagged (unmod graph) | `115/233` of 1398 (49.36%) |
| Corpus nodes holo-content lexicon | `40/233` (17.17%) |
| Non-spherical queries fingerprinted onto a holo hub | `1/5` (2/10: rows 1 and 9 above → `lattice_sphere_packing`) |
| Geometric queries fingerprinted onto a holo hub | `3/10` |
| Cancelled fingerprint holo-hub rate (fail-closed verified) | `0/1` |
| Catalog blindness (no operator fires), non-spherical | `1/5` (Strassen, p-adic) |
| Catalog blindness, geometric | `0/1` |
| Portal `architecture_silicon` anchors holospheric | `3/7` (`cayley`, `holoemit`, `holosphere`) |
| Hub nodes unmod vs cancelled | 30 vs 27 |

### 3.5 R4 parity receipt

Three independent runs of `work/verify_tooling_imprint_cancellation.py`:

| Mode | RC | stderr bytes | stdout SHA-256 |
|---|---|---|---|
| `-I -B` | 0 | 0 | `52f1510804dc8a6d70f88fd3e8d5ef1ca06fe01b3547ab7f1e04e0e37025b3cc` |
| `-I -O -B` | 0 | 0 | `52f1510804dc8a6d70f88fd3e8d5ef1ca06fe01b3547ab7f1e04e0e37025b3cc` |
| `-I -B -W error` | 0 | 0 | `52f1510804dc8a6d70f88fd3e8d5ef1ca06fe01b3547ab7f1e04e0e37025b3cc` |

Byte-identical across all three modes. Script self-SHA-256 (from the runtime self-scan):
`a5a6a1008026757bd43cd99c5102bdcde9575ef8c5c0df802ab15b1dcdae7e54`. Artifacts in `work/r4_tooling/`.

### 3.6 Interpretation

- The **retrieval-dynamics** imprint is real but modest and exactly bounded: `7/120` of top-12
  slots on non-spherical queries (5.83%) are holospheric content that cancellation removes, with
  zero collateral damage on geometric queries.
- The **ontology** imprint is massive: ~49% tag saturation, arithmetic misrouted to sphere-packing,
  Fisher–Rao invisible to the catalog, hardcoded holosphere anchors. This is where the
  "all roads lead to holospheric geometry" phenomenon is actually manufactured inside our own
  tooling — consistent with, and now quantifying, the LPI-188 Layer-0 hypothesis.
- Notably, hub misrouting does **not** always surface holo content (query 1: fingerprinted onto
  `lattice_sphere_packing` yet 0 holo-content hits both variants — PPR flows back to the genuinely
  relevant arithmetic treatises). The imprint is therefore strongest at the **labeling** layer,
  weaker at the **retrieval** layer. This distinction is load-bearing for the peel in §4.

---

## 4. Part III — Full SOP-27 recursive bedrock peel

### 4.1 Walls under the sieve

- **W1** — `cayley_su2_unitary` hub (C1, C2, C9, C10, C29; PPR seed weight 3, C16).
- **W2** — `lattice_sphere_packing` hub (C5, C31; arithmetic tokens `coprime/divisor/amicable/thabit`).
- **W3** — `spherical_harmonic_gegenbauer` hub (C3, C30; plain `spectral/fourier` tokens).
- **W4** — the L2/cosine/spectral metric stack (C13-C15, C21-C26, C40, C46).
- **W5** — portal holosphere anchors and pillar routing (C34-C38, C27, C28, C33).
- **W6** — braid-matcher Cayley keys and unit-sphere norm locks (C43-C45).

### 4.2 Per-wall T1-T4 False-Bedrock Sieve (SOP-27 §3.4), each test executed separately

**W1 — `cayley_su2_unitary` hub.**
- **T1 (prototype/tooling split):** SPLIT. The underlying mathematics is real and machine-checked
  (quaternion/SU(2) associativity, Cayley involution theorems — see Law-3 citations L2, L3, L10
  below); the **hub tag and its pattern breadth** (`"unitary"`, `"spinor"` matching arbitrary text,
  C2) are pure tooling. Verdict: prototype real, tooling imprint confirmed.
- **T2 (basis/metric swap):** the hub is metric-independent — it survives the L2→L1/Jaccard swap
  unchanged unless the tag itself is stripped (measured: cancelled fingerprint rate `0/1` only
  because the hub was stripped, not because the metric changed). Wall persists under metric swap.
- **T3 (dual/quotient/inversion flip):** quotienting the graph by the hub (stripping
  `op:cayley_su2_unitary` and its edges) exactly cancels its fingerprint and PPR-seed influence;
  the inversion flip (content classifier instead of tag classifier) shows the hub's retrieval
  influence on non-spherical queries is bounded (`Delta_ns = 7/120` total across all three hubs).
- **T4 (bedrock certificate):** `FALSE_BEDROCK_SUSPECT` for the **tag as deployed** (pattern
  breadth auto-tags unrelated content — part of the `115/233` saturation); **bedrock certificate
  stands** for the underlying quaternion/Cayley theorems themselves (machine-checked, §4.4).

**W2 — `lattice_sphere_packing` hub.**
- **T1:** TOOLING-DOMINANT. `coprime`, `divisor`, `amicable`, `thabit` are pure arithmetic tokens
  (C5); divisor-sum identities exist independently of any sphere (e.g., the Thabit divisor identity
  in the heritage Lean bundles). Mapping them to an `E_8`/Leech sphere-packing hub is a tooling
  act with zero prototype justification.
- **T2:** persists under metric swap (tag-based, metric-independent); measured misrouting rate
  `1/5` on non-spherical queries.
- **T3:** stripping the hub exactly cancels the misrouting (`1/5 → 0/1`, fail-closed verified);
  the dual flip (content classifier) shows the misrouted queries still retrieve correct arithmetic
  content (query 1: 0 holo-content hits either way) — the damage is labeling, not retrieval.
- **T4:** **`FALSE_BEDROCK_SUSPECT` — confirmed.** No bedrock whatsoever connects coprime residue
  arithmetic to sphere packing inside this hub; the tag should be split into an arithmetic
  (divisor/coprime) operator and a genuine packing operator.

**W3 — `spherical_harmonic_gegenbauer` hub.**
- **T1:** SPLIT. Fourier/Chebyshev/spectral bases are real mathematics; routing the bare token
  `"spectral"` to a *spherical-harmonic* hub (C3, C30) is tooling overreach.
- **T2:** persists under metric swap.
- **T3:** stripping cancels the fingerprint exactly; measured per-query effect is small and
  mixed (query 19: 0 unmod vs 2 cancelled holo-content hits — the hub tag did not even retrieve
  holo content there).
- **T4:** `FALSE_BEDROCK_SUSPECT` for the token breadth; the underlying harmonic-analysis
  mathematics is bedrock but is not what the tag captures.

**W4 — L2/cosine/spectral metric stack.**
- **T1:** TOOLING. $L^2$ normalization (`p=2`, C15), cosine proxies (C14, C40), row norms
  (C21-C22), SVD projection (C24), radial `tanh(norm)` gating (C26) are implementation choices;
  exact $L^1$/Jaccard/rank-order alternatives exist and are implemented in the cancelled variant.
- **T2:** **this is the wall the metric swap directly tests** — measured: swapping dissolves
  `7/120` of holo-content top-12 slots on non-spherical queries with `Delta_g = 0/1` collateral.
  The wall partially dissolves under basis/metric swap; the residue is genuine geometric relevance.
- **T3:** the inversion flip (cosine → L1 distance + Jaccard + Borda) is exactly the cancelled
  variant; the dual flip (tag → content classifier) separates imprint from relevance.
- **T4:** `FALSE_BEDROCK_SUSPECT` **as a universal default.** $L^2$ is not forced by the data:
  the cancelled exact-$L^1$/Jaccard stack matches geometric-query retrieval exactly (`5/24` both)
  while removing the non-spherical imprint. Jordan–von Neumann uniqueness of $L^2$ (real
  mathematics) does not license hardcoding it as the only retrieval metric.

**W5 — portal holosphere anchors.**
- **T1:** TOOLING. `PILLAR_ARCHIVE_ANCHORS["architecture_silicon"]` hardcodes
  `("holosphere", ..., "cayley", ..., "holoemit")` (C34) — 3/7 anchors holospheric (measured);
  pillar regexes route `cayley|su(2)|holonomy|spectral` tokens into that pillar (C36-C37).
- **T2:** persists under metric swap (lexical anchors are metric-independent).
- **T3:** stripping the anchors from the pillar spec exactly cancels the injected query expansion;
  not separately benchmarked at retrieval level (out of the rag_graph path) — flagged as a
  measured-but-unbenchmarked residue (see lens-2 red-team).
- **T4:** **`FALSE_BEDROCK_SUSPECT` — confirmed.** No mathematical content justifies injecting
  `holosphere`/`cayley` anchor terms into every architecture-pillar query.

**W6 — braid-matcher Cayley keys / norm locks.**
- **T1:** SPLIT. Norm shrinkage under iterative projection is a real observed phenomenon
  (C44, C45 record an honest kill: SphereMap -6.69pp); framing the remedy as
  `KEY_CAYLEY_SU2_UNITARY_HOLONOMY` (C43) is tooling vocabulary layered on top.
- **T2:** n/a (card metadata, not a retrieval metric); unaffected by metric swap.
- **T3:** the inversion flip — reading the kill card C45 against the key C43 — shows the
  non-unitary projection *failed* (-6.69pp), i.e., the Cayley/unitary frame is not universally
  correct even inside our own cards; the card corpus contains its own counterevidence.
- **T4:** mixed: `FALSE_BEDROCK_SUSPECT` on the universality of the SU(2) remedy frame; the
  underlying drift measurements are empirical bedrock (honest-kill card retained).

### 4.3 G3 — all five generative inversion axes, executed separately

1. **Minimal-axiom stripping:** stripped the ontology to the bare substring-pattern axiom set and
   removed exactly the minimal imprint set {W1, W2, W3 hubs} — measured effect: hub nodes 30→27,
   fingerprint holo rate `1/5 → 0/1` (fail-closed), corpus tag saturation drops by exactly the
   nodes whose only holo tags were the stripped ones. The Stage-A bare operator underneath is:
   *substring pattern → tag → hub edge → PPR seed weight 3 → RRF weight 4*.
2. **Constraint-drop inversion:** dropped the $L^2$/cosine/RRF constraint (the counterfactual
   benchmark itself): future-back question "what does retrieval look like if the metric had never
   been $L^2$?" — answered exactly: `Delta_ns = 7/120`, `Delta_g = 0/1`.
3. **Higher-order / unextracted residuals:** after cancellation, the residual imprint is
   (a) the holo lexicon embedded in node **text** (summaries mentioning HoloSphere/SU(2) —
   C4, C9) which no tag strip can remove; (b) `top_connections` edges between holo nodes
   (graph topology residue); (c) genuine geometric relevance (`5/24` on geometric queries under
   cancelled tooling) which is **not** imprint; (d) the W5 anchor injection, measured (3/7) but
   not retrieval-benchmarked — an unextracted residual flagged for the next stage.
4. **Bottleneck bypass:** the bias bottleneck is the hub-seed → PPR → RRF-weight-4 channel
   (C16, C17); the cancelled variant bypasses it entirely with Borda rank-order fusion over
   hub-free channels — measured bypass effect `7/120` on non-spherical queries at zero geometric
   cost.
5. **Cross-domain transfer / obstruction:** measured obstructions: (a) arithmetic→sphere-packing
   transfer (queries 1, 9 misrouted — an obstruction to honest arithmetic retrieval labeling);
   (b) catalog blindness (Strassen, p-adic: no operator fires — an obstruction to coverage);
   (c) Fisher–Rao→rigid-polyhedra misrouting (information geometry has no operator — an
   obstruction that directly concerns this experiment's own pillar 1); (d) cross-file duplication
   of the holo rules (graph vs indexer) means single-file fixes are obstructed by the second copy.

### 4.4 Law-3 trust-boundary audit (tags + exact grounding)

- **Trust boundary 1 — simulated vs live retrieval (hand-rolled / custom_def):** the benchmark's
  FTS channel (exact density `Fraction(overlap, doc_len)`) and dense channel (exact integer
  term-count cosine) are **hand-rolled exact proxies** of the live SQLite FTS5/BM25 and torch
  embedding paths (`tools/epistemic_rag_graph.py:1532`, `:1593`). Tag: `CUSTOM_DEF`,
  `hand-rolled`. Non-vacuous: provenance SHA-256 pins the exact tool sources and corpus read;
  the negative control (cancelled fingerprint holo rate) is fail-closed verified at exactly `0/1`.
  **Vacuity check: non-vacuous** (20 queries x 1398 nodes x 2 variants, all exact rationals).
- **Trust boundary 2 — machine-checked mathematics vs un-checked ontology (pure vs custom_def):**
  the tooling's holospheric claims rest on real, machine-checked pure-Init Lean artifacts, e.g.:
  `track-s116-holosphere-persistent-megakernel/lean/HoloSphereCellOpInvariants.lean:312`
  (`p2_cayley_unit_ball_so3_involution_and_even`),
  `track-s116-holosphere-persistent-megakernel/lean/HoloSphereCellOpInvariants.lean:407`
  (`p3_cayley_exact_inverse_reversibility`),
  `track-s116-holosphere-persistent-megakernel/lean/HoloSphereCellOpInvariants.lean:268`
  (`p1_blockh4_involutory_and_int8_bounds`),
  `track-s116-holosphere-persistent-megakernel/lean/HoloSphereCellOpInvariants.lean:685`
  (`p4_hadamard256_byte_orthogonality`),
  `track-s117-holosphere-chunk32-bwd-and-h256/lean/HoloSphereConvergenceTheorems.lean:219`
  (`p41_woodbury_zero_inv_chunked_adjoint`),
  `track-s117-holosphere-chunk32-bwd-and-h256/lean/HoloSphereConvergenceTheorems.lean:303`
  (`p42_relational_macro_holonomy_left_gauge_invariance`),
  `track-s117-holosphere-chunk32-bwd-and-h256/lean/HoloSphereConvergenceTheorems.lean:502`
  (`p43_a16_hamming16_11_4_inline_secded`),
  `track-s119-barrington-su2-dag-compiler/lean/HoloSphereSpinorBarrington.lean:274`
  (`p46_spinor_barrington_c10_exact_closure`),
  `track-s119-barrington-su2-dag-compiler/lean/HoloSphereSpinorBarrington.lean:513`
  (`p47_su2_commutator_trace_and_order5_obstruction`),
  `track-s119-barrington-su2-dag-compiler/lean/HoloSphereSpinorBarrington.lean:586`
  (`p48_spinor_barrington_acute_cayley_ball`),
  `repos/math0/packages/unified-schur-cayley-lean/UnifiedSchurCayley.lean:63`
  (`schur_2x2_congruence_identity`),
  `repos/math0/packages/unified-schur-cayley-lean/UnifiedSchurCayley.lean:105`
  (`hyperbolic_2x2_pivot_indefinite`),
  `branches/spectral-inertia/lean/SpectralInertia/Basic.lean:23` (`quad_le_one`).
  **The mathematics behind the hubs is verified bedrock; the hub tags, pattern breadths, anchors,
  and channel weights built on top of it are `custom_def` / hand-rolled and are NOT
  machine-checked by anything.** That gap is the trust boundary this peel exploits: verified
  theorems are being used as vocabulary license for unverified ontology.
- **Trust boundary 3 — classifier independence:** both holo classifiers are fixed on the
  unmodified graph before the ablation runs, so the cancelled variant cannot improve its own
  score by re-labeling; tag `non-vacuous`.

### 4.5 Gestalt-First Puzzle-Artwork Recursive Fold (SOP-27 §10), Q1-Q3 separately

- **Q1 (attractor):** the holospheric attractor inside the tooling is the **hub star topology**:
  breadth-first substring patterns over high-frequency tokens (`unitary`, `coprime`, `spectral`,
  `divisor`) pull arbitrary text into three `op:` hubs, and PPR seed weight 3 + RRF weight 4 make
  those hubs gravitational centers of the retrieval graph. Measured attractor strength: `115/233`
  corpus tag saturation; `1/5` of non-spherical queries captured by a holo hub fingerprint.
  The gestalt: *all roads lead to holospheric geometry because the roads were paved with
  substring patterns whose tokens happen to be common English/math words.*
- **Q2 (erasure boundary):** cancellation erases the imprint **completely and exactly** at the
  fingerprint layer (`1/5 → 0/1`, fail-closed) and at the hub-graph layer (30→27 nodes, all hub
  edges removed); it erases **partially** at the retrieval layer (`7/120` of top-12 slots on
  non-spherical queries); it erases **nothing** at the text-lexicon layer (summaries still say
  HoloSphere/SU(2)) and at the genuine-relevance layer (`5/24` geometric residue is content, not
  imprint — correctly not erased). The erasure boundary thus lies exactly between *labeling*
  (fully cancellable) and *content* (not cancellable without destroying relevance).
- **Q3 (dual pistons & collision line):** piston A = the ontology push (hub tags + PPR seeds pull
  queries toward holo-labeled nodes); piston B = the metric push (L2/cosine/RRF weights pull
  retrieval toward keyword-dense holo summaries). Their **collision line** is the top-12 boundary,
  and the benchmark locates it exactly: on non-spherical queries the pistons measurably misfire
  (`Delta_ns = 7/120`); on geometric queries both pistons push in the same direction as genuine
  relevance and are **indistinguishable** from it (`Delta_g = 0/1`). The dichotomy the PI
  hypothesized is therefore real but *asymmetric*: the tooling imprint is detectable only where
  the query class is non-holospheric; inside geometric queries, imprint and relevance collide and
  cannot be separated by any retrieval-side ablation — only by the content classifier.

### 4.6 Recursive self-peel of the LPI-188 artifacts (as `FALSE_BEDROCK_SUSPECT`)

- **`scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md`, Layer 0** claimed *"what IS selection bias
  (~25-35%): our own tooling (caelis_interpose.py on S^{d-1}...)"* — a prose estimate with no
  executed measurement. **Self-peel verdict: `FALSE_BEDROCK_SUSPECT` on the magnitude** (unverified
  prose number), **direction confirmed and now exactly measured**: retrieval-content imprint
  `7/120` = 5.83% of top-12 slots on non-spherical queries; ontology tag saturation `115/233` =
  49.36%. The prior figure conflated the two layers; the peel separates them.
- **Same file, Layer 5** was *labeled* "T1-T4 False-Bedrock Sieve" without executing any per-wall
  T1/T2/T3/T4 test (the SOP-26 root cause). Confirmed by direct reading: the file contains no
  per-wall test sections. **Executed now in §4.2** for six tooling walls.
- **Same file, Layers 1-4** (Jordan-von Neumann, CAT(0) cones, Cayley transform, Fisher-Rao
  isometry, Fritz John, Cartan fixed point) are mathematics-level claims, outside Fork A's
  tooling scope; **not re-verified by this fork** (blinded-fork boundary), no contradiction found.
  One tooling-level datum bears on them: the catalog has **no information-geometry operator**
  (the Fisher-Rao query misroutes to `rigid_polyhedra_geometry`, §3.3), i.e., part of the
  "convergence" visible in our own artifacts is vocabulary-driven by the ontology, not
  math-driven — supporting the LPI-189 hypothesis (b) tooling imprints.
- **Same file, Layer 6** (Adelic/Polarized CAT(0) Complex future-back inversion): remains a
  synthesis claim; this fork adds the constraint that any bedrock synthesis must also explain
  why our *own tooling* manufactures holospheric labels at 49% saturation — a datum Layer 6
  does not currently ingest.
- **`scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md`** (17,132 exact Z/Q checks: Motzkin,
  parallelogram, CRT, adelic CAT(0), Krein signature): math-level receipt, outside Fork A's
  scope; **not re-verified by this fork**, no contradiction found. Its R4-parity methodology
  (3 modes, byte-identical stdout, zero stderr) was **adopted** for the KG-TOOL benchmark (§3.5).

---

## 5. Kill-gate status

- **KG-TOOL (this fork):** EXECUTED. Deterministic exact-Z/Q benchmark, 20 balanced queries,
  0 floats, 0 bare asserts, stdlib-only, real structures read live from `tools/`, 3x R4
  byte-identical (SHA `52f15108...`, RC=0, 0 stderr). Exact drop reported:
  **Delta_ns = 7/120, Delta_g = 0/1, Delta_holo = 7/120** (content classifier);
  ontology metrics in §3.4. Verdict: imprint **confirmed** at ontology level (saturation
  `115/233`, misrouting `1/5`, anchors `3/7`) and **confirmed-but-bounded** at retrieval level.
- **KG-MATH (exact inverse/cancellation dichotomy in Lean + Python):** owned by the sibling
  math fork (Fork B) per the stage split; not attempted here (blinded-fork boundary). This
  fork supplies the tooling-side measurements it can cite.
- **KG-GATE (`tools/sop27_generative_gate.py`):** EXECUTED against this memo plus the
  adversarial lens file — **`VERDICT=PASS` across all gates G1..G8** (record in §7.1).

---

## 6. New theorem targets with preregistered falsifiable kill gates (SOP-27 G5)

1. **Theorem target T-1 (retrieval-neutrality of hub stripping on geometric queries):**
   for any query class whose genuine content is holospheric, hub-tag stripping changes
   holo-content top-k rate by at most `1/k`. **Kill gate:** re-run with `k=24` and 40 queries;
   falsified if `|Delta_g| > 1/24`.
2. **Theorem target T-2 (fingerprint misrouting as an exact catalog invariant):** the holo-hub
   fingerprint rate on arithmetic queries is a deterministic function of the catalog pattern
   sets alone. **Kill gate:** add 10 fresh arithmetic queries (gcd/lcm/CRT/divisor sums);
   falsified if the measured misrouting rate is `0/10` with the current catalog.
3. **Lemma target L-1 (saturation bound):** for a substring-pattern ontology, a pattern token
   with corpus document frequency `f` auto-tags at least `f` of the corpus via the enrichment
   step (`tools/epistemic_rag_graph.py:1072`). **Kill gate:** compute exact document frequencies
   of `unitary`/`coprime`/`spectral` in the 1398-node corpus; falsified if any tagged fraction
   falls below its token's frequency.
4. **Conjecture C-1 (cancelled-tooling relevance parity):** exact L1/Jaccard/Borda retrieval
   matches or exceeds unmodified retrieval relevance (term-overlap proxy) on non-spherical
   queries. **Kill gate:** relevance-scored re-run; falsified if cancelled relevance is strictly
   lower on >2/10 non-spherical queries.
5. **Metatheorem M-1 (imprint/relevance indistinguishability):** no retrieval-side ablation can
   separate tooling imprint from genuine relevance inside a query class whose content matches
   the imprint lexicon; separation requires a content-side classifier fixed ex ante.
   **Kill gate:** attempt a retrieval-only separation on the geometric query class; falsified
   (i.e., M-1 refuted) if any metric-only variant achieves `|Delta| > 0` there without a
   content classifier.

---

## 7. Gate execution record

Command (from the expedition root):

```
python3 -I -B tools/sop27_generative_gate.py \
  --files scratch/lpi189_anti_holosphere/STAGE_S0_FORK_MISTRAL_TOOLING.md \
          scratch/lpi189_anti_holosphere/work/STAGE_S0_LENS2_adversarial_redteam.md \
  --modules caelis_interpose epistemic_rag_graph epistemic_rag_spectral_rerank \
             epistemic_web_indexer portal_ingest_interpose braid_matcher \
  --derived SOP27_WHY_HOLOSPHERIC_GEOMETRIES RECEIPT_LPI188_HOLOSPHERIC_WALLS \
  --min-citations 10
```

Result: see §7.1 (filled after execution).

### 7.1 Verdict

**`VERDICT=PASS`, RC=0** — all eight gates of the live `tools/sop27_generative_gate.py`
(G1..G8, 424-line version) pass on this memo + the lens-2 file:

| Gate | Result | Detail |
|---|---|---|
| G1 arch coverage | pass | `1/1` — all six tooling modules cited |
| G2 derived self-peel | pass | `1/1` — both LPI-188 artifacts self-peeled (§4.6) |
| G3 generative axes | pass | all 5 axes present (§4.3) |
| G4 Law-3 grounding | pass | 13 unique `.lean:line` citations (61 total file:line), 6 trust markers |
| G5 targets + kill gates | pass | 10 theorem/lemma/conjecture/metatheorem mentions, 27 kill-gate markers |
| G6 multi-lens | pass | 2 non-empty reports (this memo + lens-2 red-team) |
| G7 per-wall T1–T4 | pass | separate T1/T2/T3/T4 executed per wall (§4.2) |
| G8 Gestalt Q1–Q3 + self-peel | pass | Q1/Q2/Q3 separate (§4.5), inverse/cancellation/self-peel markers present |

Stage-local pass only: per lens-2 item 10, cross-family G6 coverage is completed at treatise
level when the sibling blinded forks merge.

---

## 8. Hygiene statement

- This memo uses repo-relative paths only; no host usernames, no internal host paths, no
  model/CLI/vendor names, no co-author trailers, no build artifacts.
- The benchmark script is stdlib-only, contains zero floating-point operations and zero bare
  asserts (runtime self-scan enforced and reported in its output), and is deterministic
  (3x R4 byte-identical, §3.5).
- No commits were made to any staging repo by this fork; no pushes performed.
