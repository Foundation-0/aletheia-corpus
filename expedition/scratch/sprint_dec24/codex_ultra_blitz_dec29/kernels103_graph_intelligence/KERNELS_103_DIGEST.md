# KERNELS_103_DIGEST — Moissanite-Labs/kernels#103 Graph Intelligence Brainstorming

## Harvest Identity (raw $T^0$)
- Issue: Moissanite-Labs/kernels#103 — "Research: graph-aware tokenization and local transformer for global graph memory"
- Author: `ahrazzle` | State: open | Created/Updated: 2026-12-30T19:37:23Z | Labels: none
- URL: https://github.com/Moissanite-Labs/kernels/issues/103
- **RAW_KERNELS_103.md SHA-256: `6b4ce7ecdea8c6359e3187acc8afb9eaafc287607ded5b36509c8db2b5276198`**
- Comments: **0** (raw_comments_103.json = `[]`; all content is in the issue body)
- Raw files: `raw_issue_103.json`, `raw_comments_103.json`, `RAW_KERNELS_103.md`, `INTERPOSE_HITS.json`

## Linked issues / URLs (all fetched, all open)
- kernels#95 Complex spinor graph memory @ T=8,192 | #96 multiscale equilibrium router | #97 fused single-kernel CUDA NL5 router | #98 ComplexSpinor pre-cast BF16 + 64K retrieval | #99 priority-eviction 128K streaming | #100 span-confidence 256K eviction | #101 epistemic-polarity 256K falsification | #102 pretrained-backbone graph epistemic-gate 256K study release
- weft-loom#61 "Research proposal: graph-conditioned intelligence and reconfigurable neural inference" (https://github.com/Moissanite-Labs/weft-loom/issues/61)
- No commits, PRs, gists, or Foundation-0 file links in the body.

## Complete Inventory of Distinct Proposals / Mechanisms / Invariants / Trade-offs / Failure Modes / Design Choices
**Baseline failure analysis (from #102):**
1. Graph memory is no longer the dominant failure in controlled long-context tests.
2. 215/216 first misses along required clean retrieval chains came from the learned pointer failing to bind the fact; 1 from write authorization.
3. With historical extractor fixed, the pretrained gate recovers 533/576 stressed 256 KiB answers; the independently learned reader gets only 15/72 at 256K BPE tokens.

**Core research question:**
4. Move part of the language→graph-structure translation into tokenization and/or a small transformer, instead of asking a recurrent backbone + shallow pointer to reconstruct entities/relations from fragmented tokens.

**Proposal A — Graph-aware tokenization:**
5. Keep original text stream; produce a parallel stream of typed spans (candidate entity boundaries, entity IDs, relation candidates, source offsets).
6. Tokenization variants to compare: ordinary byte/subword vs whole-word/span pooling vs learned entity/relation tokens vs dual text/graph representation.
7. Candidate-edge semantics: "Maya is Ali's mentor" → candidate edge (Ali, mentor, Maya); "Maya is not Ali's mentor" yields same candidate operands but must NOT commit the edge.
8. Invariant: tokenization only proposes structure; assertion status, coreference, temporal validity, ambiguity still require contextual inference.
9. Constraint: any candidate parser/tagger must be causal and counted in the resource budget.
10. Constraint: no gold offsets, no lookup of test entity names, no supplied relations in the deployed arm.

**Proposal B — Local transformer + recurrent state + global graph memory:**
11. Small clause/window transformer specializes in binding entities/relationships, resolving linguistic scope, deciding write / retract / reject / abstain.
12. Division of labor: recurrent mixer carries sequential state; graph stores persistent relational facts; attention need not maintain the full conversation KV cache.
13. Three variants to explore: (a) transformer as standalone local encoder, (b) learned pointer replacing the current head, (c) transformer over the graph-aware token stream.
14. Bounded window is an initial control only, not a claim all dependencies are local; cross-clause references tested as a separate extension with graph/state feedback.
15. Preserve ordinary text for cases not captured by the graph.

**First experiment design:**
16. Use #102 frozen fixtures/checkpoints at short context (4–16 Ki tokens), 1–4 required links, fixed 32-slot ledger.
17. Diagnostic 2×2 replay: actual vs annotated operands × locked vs annotated write/retract decisions; annotated arms measure ceilings only, never count as learned inference.
18. Comparison arms: existing pointer/head; span-aware tokenizer + matched lightweight head; local transformer + ordinary tokens; local transformer + span-aware tokens.
19. Control invariant: match train/test splits, training budget, parameter/compute budget where feasible; keep same ledger and authorization decisions when ablating binding.
20. Metrics: exact entity/relation/destination extraction, first broken link, conditional + unconditional write correctness, retrieval by hop count, real corrections accepted, false updates rejected, retractions, abstention.
21. Robustness pairing: affirmative vs negated/hypothetical/quoted versions with held-out names and syntax, incl. ambiguous and cross-clause references.
22. Anti-gaming invariant: system cannot pass simply by refusing all writes.
23. Scale-up gate: only advance to 64–256 KiB and larger models if short-context result improves actual end-to-end retrieval under the fixed budget.
24. Baselines: attention with same extractor and graph access; recurrence alone.
25. Cost measurement: parser/encoder + prefill + decode latency, peak allocation, system energy per correct answer; GPU-board numbers reported separately.
26. Generalization: replay on fresh held-out data, not only the archived grammar.

**Hypothesis & epistemic framing:**
27. Hypothesis: local neural attention resolves linguistic relationships while the graph handles global persistence and traversal, with tokenization bridging the two representations.
28. Open question: which part is necessary, and whether accuracy gains survive without forfeiting the constant-size memory and serving advantages demonstrated in #97–100.
29. Architecture and tokenizer are explicitly hypotheses, not established improvements.

## Top 8 SOP-19 Interposition Hits (INTERPOSE_HITS.json; 4/7 pillars hit, RAG available)
1. Pillar "Architecture & Silicon" (score 3, HIT) — primitives: recurrent_loop_state_transport, hardware_memory_sparsity; repos holosphere/silikernels/holoemit/silisense; nodes track-s164, track-s156b, track-s126, track-s189.
2. RAG hit: repo Moissanite-Labs/weft-corpus (EXACT_OPERATOR_VERIFIED, PPR 3611/1e6).
3. RAG hit: repo Moissanite-Labs/holosphere (EXACT_OPERATOR_VERIFIED, PPR 129/40000).
4. RAG hit: repo Moissanite-Labs/silisense (EXACT_OPERATOR_VERIFIED, PPR 3001/1e6).
5. Pillar "Historical & Foundational Corpora" (score 1, HIT) — primitive classical_exact_operators; Foundation-0/bayt-al-hikma, tracks S89–S92/S150/S162.
6. Pillar "Pure Math & Formal Proofs" (score 1, HIT) — primitive formal_Lean_certificate; math0, quotient-lp-bounds, point-charges, incentre-lattices.
7. Pillar "Verification, Governance & Swarm Efficiency" (score 1, HIT) — primitive eval_governance_efficiency; aletheia, CS-08/09/12/26/27/28.
8. RAG hit: track-s155 Zero-dGPU HoloSphere-V3 GatedDeltaNet-isomorphic Woodbury lowering (EXACT_OPERATOR_VERIFIED).
- Missed pillars (score 0): Biological & Connectome, Optimization & Quantization, Physical & Manufacturing.

## Ledger State (read-only; nothing edited)
- PI_IDEAS_LEDGER.md max ID: **LPI-430** (LPI-428/429/430 ALIVE) → next available: **LPI-431**
- PI_INBOX.jsonl: 463 entries, last entry **LPI-427** → next inbox ID: **LPI-428** (but LPI-428/429/430 already taken in ledger; safe shared next ID: **LPI-431**)
- EXPERIMENTATION_QUEUE.md open rows (QUEUED/IN_PROGRESS/READY/RUNNING status cells): **22 measured** (file's own latest sync note claims recount 20; both <= 25 SOP-12 cap)
