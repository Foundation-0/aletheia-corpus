# n0sys

A persistent research graph that identifies where knowledge is incomplete and directs proof and counterexample searches towards those boundaries.

`n0sys` works across a research domain; [Verge](https://github.com/Foundation-0/verge) works on individual mathematical frontiers. The graph is the durable research state, neural weights supply interpretation and propose connections, and exact checkers decide which claims survive. The objective is to discover new, falsifiable mathematical statements and accumulate reusable evidence rather than repeatedly reconstruct context from an ever-growing transcript.

```mermaid
flowchart LR
    A["Pinned mathematical studies"] --> B["Typed evidence graph"]
    B --> C["Retrieve and adjudicate claims"]
    C --> D["Propose a mathematical connection"]
    D --> E["Scoped proof / counterexample task"]
    E --> F["Verge or independent checker"]
    F --> G["Evidence and uncertainty update"]
    G --> B
```

## Status

Research proposal, not implemented or validated yet. The first experiment is a matched-budget comparison on a frozen Math0 corpus, with deterministic known-answer and misleading-connection controls before unseen problems. See [experiment design](#first-experiment-can-it-discover-a-connection-we-did-not-explicitly-give-it).

## Research architecture

1. **Append-only evidence graph.** Ingest pinned public Math0 studies into typed, content-addressed artifacts. Distinguish a claimed statement, a proven statement under assumptions, a numerical observation and a refutation. Every edge carries source, exact scope, time and dependency identifiers. Preserve conflicting claims and corrections rather than overwriting them.
2. **Query-time adjudication.** Retrieve claim neighborhoods and relevant conflicting evidence, then resolve applicability for a particular question; abstain when evidence or scope is insufficient. A conjecture, draft or quote never becomes an established fact merely because a model says so. Keep proof status independent from semantic classification.
3. **Cross-study inference.** Propose connections using shared structures (e.g. a symmetry quotient, polynomial identity, extremal bound or certificate format), not just topical similarity. Produce a candidate conjecture, exact assumptions, a falsifier and a measurable next step. Typed proof dependencies are explicit and acyclic; the broader hypothesis graph need not be.
4. **Verge adapter.** For suitable candidate optimization problems, maintain certified lower and upper bounds and allocate proof or counterexample search according to expected information gain per unit compute. For other problems use scoped proof, counterexample or experiment tasks. A narrow interval or repeated numerical agreement is not a proof.
5. **Bounded research coordinator.** Run only math/research tasks in an isolated, allowlisted workspace with fixed time, compute and concurrency budgets; workers return proposals and artifacts, never execute instructions extracted from corpus material. No autonomous public posting, credential access, external actions or recursive agent spawning. Independent verification and researcher review gate promotion; failed experiments remain informative.

## First experiment: Can it discover a connection we did not explicitly give it?

Freeze Math0 at a recorded commit. Curate a small, cross-domain corpus of 30–50 studies with exact source references, known related pairs and a held-out set of later connections/results. Include deliberately misleading pairs that share vocabulary but not assumptions.

Compare under identical model, token and compute budgets:
- ordinary embedding retrieval + neural reasoning;
- typed research graph + same neural model;
- evidence graph with competing claims and query-time adjudication;
- graph + bounded Verge proof/counterexample adapters.

The task is to generate a small number of precise, falsifiable transfer conjectures with supporting references and a first runnable verification or counterexample test. Keep held-out answers outside the search corpus and evaluate with blind human/expert review plus a separate checker. Measure valid new connections, exact scope, nontriviality, evidence precision, false promotions, cost per accepted connection, time to first independently reproduced result and uncertainty reduction on the Verge-eligible subset. Report negative outcomes. Start with deterministic fixtures (Verge Schur optimum 9/2; conflicting conditional/unconditional claims; two studies sharing an invalid inference); advance to unseen studies only once source attribution and falsification gates pass.

## Dependencies & starting points

- [Verge](https://github.com/Foundation-0/verge), particularly the exact rational boundary loop and certificate audit; use an adapter rather than copying the proof machinery.
- [Kernels #110](https://github.com/Moissanite-Labs/kernels/pull/110): append-only candidate graph and delayed adjudication. Clean synthetic retrieval improves 0/72 to 62/72 at 512K, but discourse scope fails.
- [Kernels #112](https://github.com/Moissanite-Labs/kernels/pull/112): isolated competing-edge decisions improve to 72/72, end-to-end 50/72. This argues for explicit typed evidence and careful upstream dependency handling.
- [Math0](https://github.com/Foundation-0/math0): first corpus and source of known-answer controls.
- [Verge #38](https://github.com/Foundation-0/verge/issues/38): allocation by certified information refinement.

## Initial deliverables

README with the above scope, a versioned graph schema and deterministic fixtures, a bounded research runner with pluggable retrieval/Verge interfaces, a preregistered matched-budget experiment, and reproducible receipts. Start CPU-only with no external service credentials. No claim of general intelligence or discovery until evidence supports it.

## Project origin

Developed in discussion with Ahraz Arifuddin; initial research brief at [Verge #42](https://github.com/Foundation-0/verge/issues/42). The graph-memory results motivate this application but do not establish general inference or autonomous discovery capability.

