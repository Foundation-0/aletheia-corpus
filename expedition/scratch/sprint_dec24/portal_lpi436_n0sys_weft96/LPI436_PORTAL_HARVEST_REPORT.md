# LPI436 Portal Harvest Report — `Foundation-0/n0sys` (#1) & `weft-loom` (#96)

**Mode:** Lossless T0-verbatim harvest + Turn-0 bare-operator analysis (SOP-9 / SOP-18 / SOP-19)
**Scope:** Read-only. No external writes, PRs, or comments were made.
**Raw artifacts:** all JSON saved in this directory (`raw_*.json`, `raw_depth1/`, `interpose_*.json`).

---

## 1. Exact Metadata

### Portal 1 — `Foundation-0/n0sys`

| Field | Value |
|---|---|
| Repo | `Foundation-0/n0sys` (public) |
| Description | "a persistent research graph that doesn't just store knowledge, but actively identifies where knowledge is incomplete and directs proof and counterexample searches towards those boundaries…" |
| Created | 2026-12-31T03:04:07Z |
| Default branch | `main` — sole branch, commit `dfc3816d49306239d66a83cec4d0ba5dcd89562a` ("Initialize n0sys research architecture and experiment design", author ahraz <38987266+ahrazzle@users.noreply.github.com>, 2026-12-31T03:05:46Z) |
| File tree | **Single file:** `README.md` (6,140 bytes, blob `303ed51a…`). No code. Repo size 0 KB. |
| PRs | 0 (none, any state) |
| Issues | 1 total — issue **#1**, open, author `ahrazzle` (MEMBER), created 2026-12-31T03:05:57Z, status: Backlog, **0 comments** |
| License / topics / language | none / none / none |

**Issue #1 — "Experiment 001 — cross-study mathematical discovery on a frozen corpus"** (full verbatim body preserved in `raw_n0sys_issue1.json`; comments file `raw_n0sys_issue1_comments.json` = `[]`):

> **Question:** Does typed evidence structure and explicit frontier tracking improve the rate of valid, nontrivial transfer conjectures over ordinary retrieval with the same neural model and budget?

- **Phase 0 — deterministic controls:** immutable claim/evidence IDs with source revision+locator, subject/statement, assumptions, status, supporting/refuting edges, dependency closure; contradictions preserved; reject unsupported promotion or inference with incompatible assumptions. Fixtures with known answers: conditional vs unconditional proof, a withdrawn numerical claim, unrelated results sharing vocabulary, and the exact Verge Schur threshold **9/2**. Read-only local graph queries + pure adapter interface to the existing Verge exact-rational verifier; check certificates independently; never run downloaded code or corpus instructions.
- **Phase 1 — discovery benchmark:** record a Math0 commit and freeze 30–50 public studies by source path/hash; seal held-out related pairs and misleading controls; avoid leakage into retrieval/prompt/model-selection/tuning. Four arms under identical model, time/token/compute budget, corpus and verification access: (1) retrieval-only, (2) typed graph, (3) typed graph + query-time conflict handling, (4) typed graph + Verge adapter. Offline/CPU-only to begin. Each proposed connection returns two source claims, their common mathematical structure, exact assumptions, a falsifiable proposed result, and a small independent test or certificate. Scoring: valid/nontrivial proposals, unsupported claim promotion, assumption correctness, provenance precision, time/compute per accepted connection, certified interval refinement where relevant. Blind review; rejections preserved. Reproducible receipts and limitations; no discovery claim until checked.
- **Bounds stated explicitly:** no web automation, credential use, live publication actions, or open-ended agent deployment. Team reviews fixtures and gates before further model calls.
- **References cited:** Verge #42, Verge #38, Kernels #110 (Moissanite-Labs/kernels PR), Kernels #112 (PR).

**README.md (research brief, verbatim in `raw_n0sys_README.md`)** — the full architecture behind issue #1:

1. **Append-only evidence graph** — typed, content-addressed artifacts ingested from pinned public Math0 studies; distinguish claimed statement / proven-under-assumptions / numerical observation / refutation; every edge carries source, exact scope, time, dependency IDs; conflicts and corrections preserved, never overwritten.
2. **Query-time adjudication** — retrieve claim neighborhoods plus conflicting evidence; resolve applicability per question; abstain when evidence/scope insufficient; a conjecture never becomes fact because a model says so; proof status independent of semantic classification.
3. **Cross-study inference** — propose connections via shared structures (symmetry quotient, polynomial identity, extremal bound, certificate format), not topical similarity; output = candidate conjecture + exact assumptions + falsifier + measurable next step; typed proof dependencies explicit and acyclic (broader hypothesis graph need not be).
4. **Verge adapter** — for suitable optimization problems, maintain certified lower/upper bounds and allocate proof/counterexample search by expected information gain per unit compute; otherwise scoped proof/counterexample/experiment tasks; a narrow interval or repeated numerical agreement is not a proof.
5. **Bounded research coordinator** — math/research tasks only, isolated allowlisted workspace, fixed time/compute/concurrency budgets; workers return proposals and artifacts, never execute corpus-extracted instructions; no autonomous public posting, credential access, external actions, or recursive agent spawning; independent verification + researcher review gate promotion.

Pipeline (mermaid in README): Pinned studies → Typed evidence graph → Retrieve and adjudicate claims → Propose connection → Scoped proof/counterexample task → Verge or independent checker → Evidence and uncertainty update → (back to graph).

Status: **research proposal, not implemented or validated.** First experiment is a matched-budget comparison on a frozen Math0 corpus with deterministic known-answer and misleading-connection controls before unseen problems.

Dependencies & starting points cited in README: `Foundation-0/verge` (exact rational boundary loop + certificate audit — use an adapter, don't copy proof machinery); Kernels #110 (append-only candidate graph + delayed adjudication: clean synthetic retrieval improves **0/72 → 62/72 at 512K**, but discourse scope fails); Kernels #112 (isolated competing-edge decisions improve to **72/72**, end-to-end **50/72**); `Foundation-0/math0` (first corpus + known-answer controls); Verge #38 (allocation by certified information refinement). Initial deliverables: versioned graph schema + deterministic fixtures, bounded research runner with pluggable retrieval/Verge interfaces, preregistered matched-budget experiment, reproducible receipts. CPU-only, no external credentials. Project origin: discussion with Ahraz Arifuddin; initial brief at Verge #42.

### Portal 2 — `weft-loom` #96

| Field | Value |
|---|---|
| Canonical repo | **`Moissanite-Labs/weft-loom`** (the other three orgs — siliconcordat, aska-physical, Foundation-0 — return 404) |
| Description | "experimentation hub for the weft" |
| Created / pushed | 2026-11-13T10:32:28Z / 2026-12-30T09:11:47Z |
| Size / stars | 54,466 KB / 0 |
| Default branch | `main`; 29 branches (notable: `experiments/typed-graph-depth-2026-12`, `feat/rtx3080-inference-arch-spheremap-v4-study`, `feat/holograph-router-lfm3-live`, `feat/typed-order-router-difflr-deconv`, many `feat/*` study branches) |
| Tracker volume | 96 issues + 76 PRs (all states) |
| **#96** | **Issue** (not a PR — `pulls/96` = 404), open, author `ahrazzle`, created/updated 2026-12-31T03:08:15Z, no labels, **0 comments** (`raw_weft96_comments.json` = `[]`). Raw: `raw_weft96.json`. |

**#96 — "Graph-structured inference: tokenization, attention and executable weight topology"** (full verbatim body in `raw_weft96.json`):

Framing: follow-up to **#61** and **#65**, extending the FPGA analogy into tokenization, attention, and the actual topology of neural computation. Explicitly kept separate from `n0sys` (graph memory for math research) and coordinated with **kernels #103** (language-to-graph).

> **Question:** Can a model learn both the transformations encoded in its weights and the structure in which those transformations compose? Can this improve compositional generalization and intelligence per compute, rather than simply retrieving more information or selecting a better fixed schedule?

- **A. Graph-aware tokenization** — preserve the causal token stream alongside a learned graph of spans, entities, compositional units, relations. Granularities to test: byte/subword, span pooling, learned typed lexical/relational tokens, overlapping multiscale spans, compositional hyperedges. Structure inferred from text, not externally supplied. A tokenizer proposes candidate structure but cannot determine truth/scope/entailment alone; keep provenance and ambiguity, permit resegmentation and multiple hypotheses, charge construction cost. Compare vs ordinary tokenization with identical training data and effective context, accounting for both text bytes and total model/graph state.
- **B. Graph-conditioned attention** — latent relation graph determines who attends to whom and which interaction types. Start: causal sparse relational attention + ordinary sequential/local fallback. Then: multiple learned edge types, edge-conditioned attention bias, graph-conditioned cross-attention, hierarchical/hypergraph neighborhoods, graph updates between layers. Keep node/edge features and routing differentiable or specify the discrete estimator explicitly. Separate static input graph / inferred-once / layer-dependent evolving / dense-with-same-features. Reject graphs that cap useful communication or lose multi-hop info; test cut bottlenecks, long-distance dependencies, adversarial distractors, graph perturbations. Sparse edges alone do not establish lower end-to-end cost.
- **C. Graph as executable topology of learned weights** (extends #61) — learned modules as reusable computational primitives; the task-conditioned typed graph is the interconnect. Distinguish semantic graph from execution graph. A bank of jointly trained compatible transformations instantiated in different orders, reused, composed in parallel, joined, or invoked through bounded recurrent paths. **The graph specifies which operations actually execute**, rather than serving as extra context for a fixed transformer. Tests: fixed shared operator bank + static graph; graph-conditioned masking/operator selection only; learned compositional execution graph with typed fan-in/fan-out and frozen operator weights; controlled graph rewrites during inference with fixed step/compute cap; joint learning of graph policies + shared parameters vs matched parameter-only adaptation; reusable subgraphs as learned operators (hierarchical compositional circuits). Fast timescale = wiring; slow timescale = weight learning/consolidation. Open questions: can a reusable circuit improve novel tasks without changing weights; does later consolidation transfer the skill without drift. Do not arbitrarily reorder incompatible pretrained transformer blocks.
- **D. A common falsifiable experiment** — #65 negative control: learned rewiring, matched fixed tape, and nearest-example retrieval each solved **512/512** expressions; left fold 241/512; random reductions 164/512. A better route alone did not establish an advantage from reconfiguration. Next test must require learning composition rules and generalization outside the training template family. Plan: CPU-scale synthetic compositional tasks → small LM experiment with frozen held-out composition splits (unseen operator combinations, depth, relation types, layouts, distractors, negation). Basic ablation: **2×2×2 factorial** over {ordinary/graph-aware tokenization} × {dense/graph-conditioned attention} × {fixed/reconfigurable weights topology}. Controls: equal-information retrieval, fixed learned routing, random graph, oracle graph (labeled ceiling), matched transformer/MoE baselines. Match parameter count (incl. graph controllers), training tokens, train+inference FLOPs, operator calls, memory, context bytes, evaluation access. Report setup-inclusive runtime and resource cost. Pre-register held-out accuracy at matched cost, generalization by composition depth, perturbation resistance, sample efficiency, calibration, retention. ≥5 paired seeds; publish effect sizes and uncertainty, including negatives. Separate graph-topology contribution from extra information and extra compute. **Win criterion:** improved unseen compositional accuracy at equal budget, or equal accuracy at lower total compute, surviving matched fixed routes/retrieval with no answer leakage. A win only against a weak left-fold baseline or oracle wiring does not count.
- **E. Theory** — expressivity and resource bounds of the execution graph: separator/cut rank, fan-in, dependency depth, operator synergy, routing entropy, stability of recurrent state, cost of learning graph topology. Exact small-graph examples including counterexamples to pairwise/marginal rank heuristics. Tools for analysis, not proxies for intelligence. Relate to #61's rank/energy hypotheses and #65's capacity results. Check primary prior work before claiming novelty: graph transformers, graph-based tokenization, sparse attention, neural module networks, MoE routing, neural algorithmic reasoning, learned program composition. The research distinction to test: **jointly learned graph structure across tokenization, attention and execution** with controlled evidence of compositional gain.
- **Handoff checklist:** record design + preregistration in Weft-Loom before the next controlled experiment (link #65 as baseline); prototype the simplest bounded CPU model with deterministic fixtures and independent checks before training runs; coordinate tokenizer/local-attention experiments with Kernels #103; keep records in weft-loom, earned runtime interfaces in `Moissanite-Labs/weft`, optimized hardware in `Moissanite-Labs/kernels`.

**Immediate context #90–#100 (SOP-9):** #90 typed-order router/equal-clock expansion race/blind deconvolution; #91 spinor-loop LLG exact-operator audit; #92 signed preconditioning + spinor alignment GPU; #93 signed-eq-graph-observer-braid (three sealed GPU experiments); #94 dilated operator/adaptive gamma/mixed graph routing; #95 live LFM3-1.7B + HoloGraph-Router certified deterministic routing; **#96** as above. #97–#100 do not exist (404).

---

## 2. Lossless Breakdown of Proposals

### n0sys #1 + README (research tooling portal)

Every concrete mechanism, preserved:

| # | Mechanism / proposal | Source |
|---|---|---|
| N1 | Append-only, typed, content-addressed evidence graph; node types: claimed / proven-under-assumptions / numerical observation / refutation; edges carry source, exact scope, time, dependency IDs; contradictions and corrections preserved | README §1 |
| N2 | Immutable claim/evidence IDs with source revision + locator, assumptions, status, supporting/refuting edges, dependency closure; rejection of unsupported promotion and assumption-incompatible inference | Issue #1 Phase 0 |
| N3 | Query-time adjudication with abstention; proof status decoupled from semantic classification | README §2 |
| N4 | Cross-study connection proposals via shared mathematical structure (symmetry quotient, polynomial identity, extremal bound, certificate format) — not topical similarity; output includes falsifier + next step; proof dependencies acyclic | README §3 |
| N5 | Pure adapter interface to Verge exact-rational verifier; certified lower/upper bounds; search allocation by expected information gain per compute; independent certificate checking; no downloaded code execution | README §4, Issue #1 Phase 0 |
| N6 | Bounded research coordinator: isolated allowlisted workspace, fixed budgets, no external actions, no recursive spawning, no corpus-instruction execution; independent verification gates promotion | README §5, Issue #1 |
| N7 | Matched-budget 4-arm experiment (retrieval-only / typed graph / +conflict adjudication / +Verge adapter) on frozen 30–50-study Math0 corpus at a recorded commit | Issue #1 Phase 1, README |
| N8 | Known-answer fixtures: conditional vs unconditional proof, withdrawn numerical claim, vocabulary-sharing unrelated results, exact Verge Schur threshold 9/2 | Issue #1 Phase 0, README |
| N9 | Held-out related pairs + misleading controls; leakage prevention across retrieval/prompt/model-selection/tuning | Issue #1 Phase 1 |
| N10 | Per-connection output schema: two source claims, common structure, exact assumptions, falsifiable result, small independent test/certificate | Issue #1 Phase 1 |
| N11 | Scoring suite: valid/nontrivial rate, false promotions, assumption correctness, provenance precision, cost per accepted connection, certified interval refinement; blind review; rejections preserved; negative outcomes reported | Issue #1 Phase 1 |
| N12 | Explicit bounds: no web automation, credentials, live publication, open-ended deployment | Issue #1 |
| N13 | Deliverables: versioned graph schema, deterministic fixtures, bounded runner with pluggable retrieval/Verge interfaces, preregistration, reproducible receipts | README |

Open questions in n0sys #1: the central matched-budget question (typed evidence + frontier tracking vs ordinary retrieval at equal model and budget); whether the mechanism generalises beyond research (repo description).

### weft-loom #96 (inference architecture portal)

Every concrete proposal, preserved:

| # | Mechanism / proposal | Source |
|---|---|---|
| W1 | Graph-aware tokenization: causal stream + learned span/entity/relation graph at 5 granularities; inferred from text; provenance/ambiguity preserved; resegmentation; construction cost charged; equal-data/equal-context comparison | #96 §A |
| W2 | Graph-conditioned attention: sparse relational attention + local fallback, then learned edge types, edge-conditioned bias, graph-conditioned cross-attention, hypergraph neighborhoods, inter-layer graph updates; differentiability or explicit discrete estimator | #96 §B |
| W3 | Attention ablations: static / inferred-once / evolving / dense-same-features; cut bottlenecks, long-range deps, adversarial distractors, perturbations; end-to-end cost must be measured, not assumed | #96 §B |
| W4 | Executable weight topology: reusable operator bank + task-conditioned typed interconnect; semantic vs execution graph distinction; modules composed in different orders, parallel, joined, bounded recurrent paths; graph determines which ops execute | #96 §C |
| W5 | Six execution-graph ablations: fixed bank+static graph; masking/selection only; learned compositional execution graph (typed fan-in/out, frozen weights); controlled inference-time rewrites with step cap; joint graph-policy/parameter learning vs matched parameter-only; reusable subgraphs as hierarchical circuits | #96 §C |
| W6 | Two-timescale hypothesis: fast = wiring, slow = weight consolidation; open questions on novel-task improvement without weight change and drift-free consolidation transfer | #96 §C |
| W7 | Common falsifiable experiment: 2×2×2 factorial (tokenization × attention × topology) with retrieval/fixed-route/random-graph/oracle-ceiling/transformer/MoE controls; matched params/tokens/FLOPs/operator-calls/memory/context; ≥5 paired seeds; pre-registered held-out metrics | #96 §D |
| W8 | Win criterion: unseen compositional accuracy at equal budget OR equal accuracy at lower total compute, surviving matched fixed routes/retrieval, no leakage | #96 §D |
| W9 | Theory program: separator/cut rank, fan-in, dependency depth, operator synergy, routing entropy, recurrent-state stability, topology-learning cost; exact small-graph counterexamples to pairwise/marginal rank heuristics | #96 §E |
| W10 | Novelty check obligation: graph transformers, graph tokenization, sparse attention, neural module networks, MoE routing, neural algorithmic reasoning, learned program composition | #96 §E |
| W11 | Negative control #65 must be linked as baseline: rewiring = fixed tape = retrieval at 512/512; left fold 241/512; random 164/512 | #96 §D |
| W12 | Coordination constraint: tokenizer/local-attention work coordinated with kernels #103 to avoid duplicating the live graph-memory chain | #96 Handoff |

Open questions in #96: can structure-in-weights + structure-of-composition be learned jointly; does graph topology contribute beyond information access and compute; can reusable circuits transfer without drift.

---

## 3. Depth-1 Outbound Links Followed (SOP-18, public-only, cycle-safe)

Raw JSON in `raw_depth1/`. All authored by `ahrazzle`.

| Link | Title | State | Comments | Key content |
|---|---|---|---|---|
| `Foundation-0/verge#42` | Noesis — research graph and frontier allocation (new repository handoff) | closed | 1 | Origin brief: Noesis = research system; persistent graph of claims/hypotheses/definitions/experiments/evidence/proofs/counterexamples/dependencies/unresolved questions; neural inference proposes, exact tools verify; Verge narrows individual frontiers, Noesis operates across a domain. **This is the direct parent of n0sys.** |
| `Foundation-0/verge#38` | Streaming certified proof/refutation bounds with temporal ABIOS packets | open | 1 | Hume-style progressive interval refinement + Linnaeus temporal event notation combined with Verge's proof/refutation loop; independent workers exchange certified partial progress; test vs ordinary timestamped messages at equal information. |
| `Moissanite-Labs/kernels#110` (PR) | Append-only provenance graph and lazy adjudication study | open | 0 | `studies/kernels103-prov-graph-lazy-adjudication/`; 7 arms × 3 seeds × 5 context lengths (16K–512K); clean synthetic retrieval **0/72 → 62/72 at 512K**; verdict **DO_NOT_PROMOTE** (discourse scope fails). |
| `Moissanite-Labs/kernels#112` (PR) | Symmetry-cancellation provenance-graph adjudication | open | 0 | `studies/symcancel-prov-graph`; verdict **partial fail** (3/4 gates passed; short-task accuracy gate failed). Pairwise operator K4: **72/72 isolated**, zero order flips under reversal; end-to-end **50/72**; 22 misses trace to upstream edges misclassified by the cyclic operator. |
| `Moissanite-Labs/kernels#103` (issue) | Graph-aware tokenization and local transformer for global graph memory | open | 7 | In #102, 215/216 first misses came from the learned pointer failing to bind the fact; pretrained gate recovers **533/576** stressed 256KiB answers, independently learned reader only **15/72** at 256K BPE. Proposes moving language→graph translation into tokenization/small transformer. |
| `weft-loom#61` | Graph-conditioned intelligence and reconfigurable neural inference | open | 2 | Origin proposal (Ahraz's Dec 27 discussion of OpenAI BSD Paper 7; FPGA logic-block/interconnect analogy): can intelligence be partly in inference-graph topology rather than entirely in parameters? |
| `weft-loom#65` | Graph-conditioned reconfigurable inference CPU pilot study | open | 0 | Audited CPU pilot: 8 paired seeds, 512 held-out expressions, 33,344 traces, preregistration frozen. **Headline negative/tie: learned rewiring = matched fixed tape = nearest-example retrieval, all 512/512**; left fold 241/512; random reductions 164/512. Removes the case for attributing gain to changing the graph (in that template family). |

No arXiv or external doc links were cited inside #1 or #96 beyond the GitHub items above (the README mermaid diagram and Math0/Verge/Kernels repo links are all GitHub).

---

## 4. SOP-19 Turn-0 Domain-Stripped Interposition

Domain-stripped bare-operator summaries were written (`summary_n0sys_stripped.txt`, `summary_weft96_stripped.txt`) and run through `$HOME/Projects/expedition/tools/portal_ingest_interpose.py --json`. Full outputs: `interpose_n0sys.json`, `interpose_weft96.json`. Law-5 guard: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.

### n0sys #1 — 2/7 pillars hit

| Pillar | Hit | Score | Matched primitives |
|---|---|---|---|
| Pure Math & Formal Proofs (math0 / quotient-lp) | yes | 1 | `formal_lean_certificate` ("certificate") |
| Verification, Governance & Swarm (Aletheia / CS-01..28) | yes | 1 | `eval_governance_efficiency` ("verifier") |
| Architecture & Silicon, Bio/Connectome, Historical, Optimization/Quantization, Physical | no | 0 | — |

Top RAG hits (EXACT_OPERATOR_VERIFIED): Track S204 (`quotient-lp-bounds PR#5` Farkas Peeling on gemma-4-E4B-it), Track S21h (exact-rational witness → pure-`Init` Lean 4.36.0 certificate compiler), Track S21d (Krawczyk & Bareiss Sylvester-Inertia certification), Track S105 (dual Chow matroid tomography), Track S168 (Aletheia Velocity Engine), Track S201 (aletheia research-DAG readiness).

### weft-loom #96 — 5/7 pillars hit

| Pillar | Hit | Score | Matched primitives |
|---|---|---|---|
| Optimization & Quantization (SiliQuant / Weft) | yes | 2 | `discrete_sign_pruning_mask` ("masking", "sparse") |
| Verification, Governance & Swarm | yes | 2 | `multi_agent_collective_ladder` ("equal budget"), `asymptotic_mirage_mutation_gate` ("counterexamples") |
| Architecture & Silicon (HoloSphere/SiliKernels/HoloEmit/SiliSense) | yes | 1 | `recurrent_loop_state_transport` ("recurrent") |
| Biological & Connectome Systems | yes | 1 | `signed_connectome_topology` ("topology") |
| Pure Math & Formal Proofs | yes | 1 | `collective_sheaf_game_topology` ("equal budget") |
| Historical, Physical | no | 0 | — |

Top RAG hit: Wave-16 Tracks S133 & S134 (FNS v4.0 §7.3 adaptive search + procedural transport). Note: several #96 matches are **term-level** ("topology", "recurrent", "equal budget") rather than exact-operator — per the law-5 guard these are audit candidates, not confirmed transfers.

---

## 5. Falsifiable Steelman Hypotheses + Exact-Operator Comparison

### H1 (from n0sys #1) — Typed evidence structure beats retrieval at matched budget
**Steelman:** On a frozen cross-study corpus, arms with typed claim/evidence structure (with conflict preservation and query-time adjudication) will produce strictly more valid, nontrivial, falsifiable transfer conjectures per unit compute than retrieval-only with the same neural model — because retrieval loses assumption/scope/provenance information that the typed graph preserves.
**Falsifier:** arm 2/3/4 ≤ arm 1 on valid/nontrivial proposals at equal budget, or gains vanish when controls (misleading vocabulary pairs, withdrawn claims) are included.
**Exact-operator comparison:** This is the same operator family as kernels #110 (append-only provenance graph, lazy adjudication: 0/72→62/72 clean synthetic at 512K but DO_NOT_PROMOTE on discourse scope) and kernels #112 `SYMCANCEL-PROV-GRAPH` (K4 pairwise operator 72/72 isolated, 50/72 end-to-end; failures traced to upstream cyclic-operator edge misclassification). **Shared obstruction:** upstream edge classification errors break multi-hop chains — n0sys must solve typed-edge adjudication *before* scaling to open corpus, exactly as #112 showed. Overlap with `kernels#103` (graph memory; pointer-binding failures dominate: 215/216). ASTRA-75/76 `kernels#103` chain is the direct predecessor; n0sys generalizes it from retrieval to proof-search allocation (Verge adapter, cf. verge#38 certified information refinement).

### H2 (from weft-loom #96) — Jointly learned graph structure across tokenization/attention/execution yields compositional gain at equal budget
**Steelman:** A 2×2×2 factorial arm with graph-aware tokenization + graph-conditioned attention + reconfigurable executable weight topology will beat matched dense/fixed baselines on *unseen* composition splits (unseen operator combinations, depths, relation types) at equal parameter/token/FLOP budget — because composition rules live in the wiring, not only in weights.
**Falsifier:** #65 already falsified the weak version (rewiring = fixed tape = retrieval at 512/512 in-template). H2 survives only if gains appear **outside the training template family** and survive random-graph and fixed-route controls; oracle-graph ceiling must not be the only arm that wins.
**Exact-operator comparison:** Direct successor of `weft-loom#61` (rank/energy hypotheses) and #65 (capacity results). Overlaps our active line: `kernels#103` (language→graph via tokenization — #96 §A/B explicitly coordinates there), `kernels#111` DAWG and `kernels#112` SYMCANCEL-PROV-GRAPH (typed edge operators; #112's cyclic-operator obstruction is a live risk for #96 §B edge-type learning). The `discrete_sign_pruning_mask` interposition hit maps to #96's graph-conditioned masking ablation (W5) — audit for exact-operator transfer into `siliquant`/`weft` quantization work. `recurrent_loop_state_transport` maps to #96 §C bounded recurrent invocation paths.

### H3 (cross-portal) — Fast wiring / slow weights two-timescale consolidation
**Steelman:** #96 §C's claim that a reusable circuit can improve novel tasks without weight changes, with later consolidation transferring without drift, is testable with a fixed-step-cap rewrite scheduler against matched parameter-only adaptation.
**Falsifier:** no novel-task gain without weight change, or consolidation drift erases the gain.
**Comparison:** ties to ASTRA-75/76 live graph-memory chain and `mistral-vibe-swarm` orchestration primitives (bounded recurrent paths, typed fan-in/fan-out as swarm edge types).

---

## 6. Recommended Highest-EV Next Strikes

1. **Research tooling → `n0sys` / `mistral-vibe-swarm` (highest EV, lowest risk).** n0sys is a README + one issue with zero implementation. The highest-EV strike is building the **Phase 0 deterministic fixtures + versioned graph schema** (N2, N8) as a bounded runner in `mistral-vibe-swarm` (isolated allowlisted workspace, fixed budgets — exactly N6's coordinator pattern), reusing the kernels #110/#112 study harnesses. This converts the portal into executable receipts without touching live model training.
2. **Inference architecture → `ASTRA-77` / `weft-loom` / `kernels#103` (high EV, higher risk).** #96's 2×2×2 factorial is the right next experiment but must first absorb the #65 negative control (in-template ties) and #112's upstream-edge obstruction. Strike: a CPU-scale synthetic compositional pilot (W7 simplest arm) registered in weft-loom, coordinated with kernels #103 to avoid duplicating the live graph-memory chain — as #96's own handoff demands.
3. **Verifier adapter path (medium EV).** verge#38's certified-partial-progress exchange + n0sys's Verge adapter (N5) can reuse the exact-rational boundary loop via adapter (README explicitly says adapt, don't copy). Low compute, high reuse of ASTRA-75/76 verification tooling and `aletheia` trust_core/preflight patterns (interposition verification_swarm hits).
4. **Defer:** bio/connectome and physical-engineering interposition hits on #96 are term-level only ("topology", "recurrent") — no exact-operator transfer confirmed; do not strike there until an exact operator is named.

---

## 7. Artifact Index

```
raw_n0sys_repo.json            repo metadata
raw_n0sys_branches.json        branches (main @ dfc3816d…)
raw_n0sys_pulls.json           [] (no PRs)
raw_n0sys_issues.json          issues list (#1 only)
raw_n0sys_issue1.json          issue #1 full verbatim
raw_n0sys_issue1_comments.json [] (zero comments)
raw_n0sys_tree.json            file tree (README.md only)
raw_n0sys_README.md            README verbatim (6,140 B)
raw_weft96.json                weft-loom #96 full verbatim
raw_weft96_comments.json       [] (zero comments)
raw_weft_repo.json             weft-loom repo metadata
raw_weft_branches.txt          29 branch names
raw_weft_issues_all.json       all 96 issues
raw_weft_pulls_all.json        all 76 PRs
raw_depth1/                    verge#42, verge#38, kernels#110, kernels#112, kernels#103, weft-loom#61, #65
summary_n0sys_stripped.txt     SOP-19 bare-operator summary (n0sys)
summary_weft96_stripped.txt    SOP-19 bare-operator summary (weft96)
interpose_n0sys.json           SOP-19 interposition output (n0sys)
interpose_weft96.json          SOP-19 interposition output (weft96)
```
