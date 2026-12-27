# PR #61 Excavation — Moissanite-Labs/weft-loom

## CRITICAL CORRECTION: #61 IS AN ISSUE, NOT A PULL REQUEST

- `gh pr view 61` → "Could not resolve to a PullRequest with the number of 61"
- `gh api repos/Moissanite-Labs/weft-loom/pulls/61` → **404 Not Found**
- `gh api repos/Moissanite-Labs/weft-loom/issues/61` → **200 OK** (it is an issue)
- PR list skips from #60 to #62. There is no PR #61: no commits, no diff, no files changed, no reviews, no review comments.
- Issue #61: **0 comments, 0 events, 0 labels**. The entire peer input is the issue body below, plus one note the author explicitly designates as required prior reading (fully read, captured in `closure_causal_capacity.md`).

## Metadata (issue #61)

| Field | Value |
|---|---|
| Number | 61 (issue) |
| Title | Research proposal: graph-conditioned intelligence and reconfigurable neural inference |
| Author | **ahrazzle** (not a new peer author — active in this repo: PRs #62, #60, #58, #57, #56, #55, #53, #52, #34, #33, #29, #28, #27) |
| State | open |
| Created | 2026-12-27T11:34:14Z |
| Comments / events | 0 / 0 |

Adjacent context: PR #60 "Add blind-primitive 1-bit local update-rule discovery study" (ahrazzle, open, 2026-12-27T10:50Z) and PR #62 "Add avian minimal-latency continuum and compute operator study" (ahrazzle, open, 2026-12-27T11:42Z) — same author, same day, all three part of one burst of research proposals.

Raw captures in this directory: `issue61.json`, `issue61_comments.json` (empty), `issue61_events.json` (empty), `pr_list.json`, `closure_causal_capacity.md`, `interpose_pr61.json`, `stripped_primitives.txt`.

## Origin statement (verbatim from body)

> "Origin: Ahraz's December 27 discussion of the graph and rank machinery in OpenAI's BSD Paper 7, particularly his analogy with FPGA logic blocks and reconfigurable interconnect. Captured with AI assistance."

Status: research proposal, explicitly "not an architecture commitment or measured result."

## Core question (verbatim)

> "Can intelligence be represented partly in the topology of its inference graph, rather than entirely in neural parameters? Can a graph supply the operational context in which a shared bank of weights executes, such that changing the connections changes the computation without changing the weights?"

FPGA analogy is computational, not hardware fabrication: reusable operators = logic blocks; task-conditioned graph = interconnect. Four arms, explicitly to be isolated, not collapsed:

- **A. Graph-native inference, no neural model** — typed vertices, directed hyperedges mapping premise-sets to conclusions (exact rule, proof, counterexample, executable transformation); inference as composition of transformations, not traversal; forward saturation / backward goal decomposition / bidirectional / AND-OR search / equality saturation / graph grammars / constraint propagation; record failed branches and impossibility certificates; rule discovery from successful deductions; link to Foundation-0/verge#38 (ordered lower/upper certificates, bidirectional stop on certified closure).
- **B. Neural intuition + explicit graph knowledge** — neural policy scores candidate deductions / predicts premises / allocates search; an independent exact checker accepts only valid deductions; "neural confidence is not proof"; new certified rules expand the graph at inference time without editing weights; compare vs retrieval-only memory and weight-only adaptation; later test Weft continual adaptation/consolidation under kept-capability and drift gates; credit signals from success/failure; avoid scoring a model for restating retrieved solutions.
- **C. Graph as context and wiring of neural computation** (the "more architectural FPGA hypothesis") — bank of typed operators f_i(·;θ_i) with common interface; task-conditioned execution graph G_x; same operator instantiated several times. Five sub-arms: (1) static topology per problem (frozen operator circuit, no new training); (2) dynamic topology during inference (graph rewrites on intermediate states, bounded recurrence, verified halting; compare vs fixed-depth recurrence at equal compute); (3) graph-conditioned neural context (attention masks, operator selection, latent read/write permissions, small adapter — adapter arm is distinct, not evidence of frozen-weight reconfiguration); (4) two timescales (fast wiring, slow weight learning; transient vs persisted circuits; reusable circuits as explicit skill memory); (5) graph of graphs (compositional hyperedges/hierarchical circuits reused as operators; test transfer to unseen combinations/depths). Require explicit typed ports and shape checks; start from a small bank of jointly trained compatible modules, not permutation of pretrained transformer layers; operator transfer between checkpoints only later, via Moissanite-Labs/interp causal tests — "numerical alignment alone is not functional compatibility."
- **D. Mathematical structure of the graph** — inspiration: Foundation-0/math0 Paper 7 follow-up (joint rank of selected maps, not neural weights). Testable selection laws:
  - Linear: marginal rank gain **Δr = rank([A_S ; A_e]) − rank(A_S)**; derive exact cut bounds and matching witnesses on small graphs. Must first read `notes/closure-causal-capacity.md` (captured here): "it already connects vertex cuts to Jacobian rank and documents where capacity did not predict task performance. Extend rather than repeat it."
  - Nonlinear: distinguish local Jacobian rank, effective rank, semantic information; "none is by itself an intelligence metric"; compare rank-guided search/pruning to actual task utility, including synergistic operators with low independent scores.
  - Adversarial cases: every predetermined cut looks good on average but a data-dependent cut destroys information; evaluate adaptive policies on worst-case and held-out inputs, not only mean fixed-route accuracy.
  - Paper 2 triangle result (Foundation-0/math0): equal individual edge energies can hide different three-way terms → test order sensitivity, interaction effects, joint ablation in neural circuits; "do not assert the arithmetic identity transfers to arbitrary networks."
  - Graph topology optimisation with certified bottlenecks; recurrent circuits must specify state, time unrolling, termination, stability; Moissanite-Labs/loop guarded recurrence as candidate baseline, not guarantee.

## First experiment design (verbatim key points)

CPU-first, small reproducible finite tasks; exact arithmetic, rule composition/term rewriting, held-out compositional suite (new operator combinations, longer chains, different graph shapes, irrelevant and misleading premises). Train/specify a small shared operator bank on primitives; **freeze the bank and hash it**. Graph controller sees only task inputs, permitted primitives, previously acquired training info — never held-out solution circuits.

Matched ablations (9 arms): fixed graph + frozen bank; random graph + same bank; oracle graph + same bank (upper reference only, not learned performance); learned task-conditioned graph + frozen bank; graph-only exact rules/search; neural policy + graph search and verification; retrieval-only baseline with equivalent prior facts; fixed topology with matched additional parameter/training budget; topology + controlled Weft weight adaptation as subsequent 2×2 topology/weight comparison.

Match operator calls, FLOPs where possible, learned parameter count, training examples, controller search budget, tool access. Count graph metadata, controller cost, memory, latency, verification costs. Metrics: exact-answer accuracy, valid-certificate rate, generalisation to unseen compositions, sample efficiency, retention after sequential tasks, accuracy per unit compute. **Report Pareto curves, no composite score.** ≥5 seeds, paired uncertainty intervals for learned comparisons; deterministic exact enumerations need no statistical framing.

**Primary falsifier (verbatim):** "if graph rewiring with identical frozen weights cannot improve held-out compositional accuracy or resource efficiency over matched fixed or random structures, the routing hypothesis fails in that setting. If improvements vanish when retrieval/context is matched, do not attribute them to a new inference mechanism. A gain under oracle wiring alone establishes only feasibility. No claims of general intelligence or broad weight-free learning from a synthetic pilot."

## Prior art acknowledged (verbatim list)

Neural Module Networks (1511.02799), Routing Networks (1711.01239), PathNet (1701.08734), Neural Execution of Graph Algorithms (1910.10593), Transformers meet Neural Algorithmic Reasoners (2406.09308), Learning to Execute Programs with Instruction Pointer Attention GNNs (2010.12621). Stated distinction: "whether task-driven, verifiable reconfiguration of the execution graph, explicit compositional skill accumulation, and controlled neural adaptation together yield independently measurable gains."

## Handoff checklist (all unchecked)

Capture as design note under `notes/`, index, freeze preregistration before pilot; minimal CPU reference interpreter (typed graph schema, deterministic execution log, independent exact checker, positive/negative fixtures); run matched controls, seal outputs, publish failures as readily as successes; records under `weft-loom/experiments/`; runtime changes only in Weft/architecture repos once interface is earned by evidence; only then real-model adaptation, HoloSphere integration, device-level optimisations. No new hardware, external training services, or production integration implied.

## Required prior reading: notes/closure-causal-capacity.md (2026-11-15, fully read)

Key proved facts: capacity = min cut = max vertex-disjoint paths (Menger); outputs depend on inputs only through a cut → Jacobian rank ≤ capacity (fact 10); for generic weights rank = capacity except measure zero (fact 11); demand = max rank of target Jacobian over open input set, capacity ≥ demand necessary for exact computation, closing a whole structure at once (fact 12); averaging over task-irrelevant inputs does not raise MSE under the same law (fact 13).

Key measured outcomes: generator demand = 5 (4 projections + gate; median 5th singular value 0.02–0.03 of first). Width test (1120 steps, 1 skill): mean score at widths 1,2,3,4,5,6,8 = 0.35, 0.49, 0.69, 0.89, 0.85, 0.94, 0.98; dense = 1.00. Prediction C3 FAILED: smallest width within bar is 8 on all 3 seeds, not 4–6. Two skills need width 12–16 (demand still 5). Magnitude pruning breaks the bar while capacity is still 8. Closing weights out of 3 nuisance inputs: native score ROSE on 12/12 hosts (+0.0025–0.0046) but RMS output change 0.052–0.067 exceeds the 0.05 tolerance. Readings: "Nothing in the scores marks the demand"; "The cut sees neither strength nor switching." Open questions include: certificate for strength (cut-like bound with gain threshold); demand measured from data without a formula; what sets the bar-meeting width.

## Concrete testable hypotheses & kill gates

| # | Hypothesis | Kill gate |
|---|---|---|
| H1 | Task-conditioned rewiring of a frozen, hashed operator bank improves held-out compositional accuracy or resource efficiency vs fixed and random graphs | No improvement over matched fixed/random → routing hypothesis fails in that setting |
| H2 | Any gain is a new inference mechanism, not retrieval | Gains vanish when retrieval/context is matched → do not attribute to new mechanism |
| H3 | Oracle wiring shows feasibility only | Oracle-only gain ≠ learned performance (by design) |
| H4 | Marginal rank gain Δr = rank([A_S;A_e]) − rank(A_S) yields exact cut bounds with matching witnesses on small graphs | No exact bounds/witnesses derivable → rank-selection law fails |
| H5 | Capacity/demand certificate predicts task performance | Extend closure-causal-capacity: its own tests showed bar met at width 8 vs demand 5, C3 failed → rank-only certificate insufficient; need strength-aware certificate |
| H6 | Equal individual edge energies hide three-way interaction terms (triangle result) | In neural circuits, joint ablation shows no interaction beyond pairwise → no transfer of arithmetic identity |
| H7 | Reusable persisted circuits form explicit skill memory (two timescales) | Transient vs persisted circuits show no retention benefit after sequential tasks |

## Turn-0 interposition (SOP-19) results — interpose_pr61.json

Input: 9 domain-stripped primitives (rank-gain equation, Menger/cut-duality, demand-capacity closure, frozen-bank graph rewiring, matched ablation falsifier, triangle interaction, graph-of-graphs, two timescales, FPGA analogy). Law5 guard: TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION.

**Pillar matrix: 1 of 7 hit.**
- `pure_math_formal`: HIT, score 1 — matched primitive `formal_lean_certificate` on the single term "certificate" (weak lexical hit; archive nodes are S204 quotient-lp Farkas peeling, S21h Lean certificate compiler, S105 dual Chow matroid, S21d Krawczyk/Bareiss point-charges).
- All other 6 pillars (architecture_silicon, bio_connectome, historical_heritage, optimization_quantization, physical_engineering, verification_swarm): no hit.

**Top RAG hits (all gate_status EXACT_OPERATOR_VERIFIED):**
1. Track S175e (EXP-Q55e) — Multi-Step Horizon Scaling + GSM8K OOD Transfer of Zero-Backprop B2_MidStack_P216 (ppr 943/200000)
2. repo:siliconcordat/weft (ppr 4193/1000000)
3. Track S163 — EXP-Q42a Ternary A_16 Switch × Model Carving g=0 Lockout Duality (ppr 1993/500000)
4. repo:Moissanite-Labs/weft (ppr 99/25000)
5. hf:ahrazzle/SiliInkling-2-Mini-FormA (ppr 3801/1000000)
6. Track S222 — SOP-22 Near-Lossless KV Frontier (ppr 829/250000)
7. repo:Foundation-0/cave-expedition (ppr 29/10000)
8. Track S95 — Local Aletheia Specialist Foundry & Live RTX 3080 Beyond-LoRA Matched-Budget Showdown (ppr 77/31250)

## ML/RL routing determination

**Yes, this touches ML/RL.** Arms B and C are explicitly neural (neural policy + exact checker, frozen operator bank, attention masks, adapters, weight adaptation vs topology 2×2). Route via H4 (ML/RL) rather than Opus 5.6 pure-math Stage 1. The pure-math component (Arm D rank/cut laws) is narrow and explicitly subordinate: "extend rather than repeat" the existing closure-causal-capacity note.
