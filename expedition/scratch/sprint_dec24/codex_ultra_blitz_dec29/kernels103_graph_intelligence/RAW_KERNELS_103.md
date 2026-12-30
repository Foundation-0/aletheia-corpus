# RAW HARVEST: Moissanite-Labs/kernels#103 (verbatim, lossless)

- Title: Research: graph-aware tokenization and local transformer for global graph memory
- Author: ahrazzle
- State: open
- Created: 2026-12-30T19:37:23Z
- Updated: 2026-12-30T19:37:23Z
- Issue number: 103
- Comment count: 0
- URL: https://github.com/Moissanite-Labs/kernels/issues/103

## Issue body (verbatim)

The graph memory is no longer the dominant failure in the controlled long-context tests. In #102, 215 of 216 first misses along the required clean retrieval chains came from the learned pointer failing to bind the fact; one came from write authorization. Holding the historical extractor fixed, the pretrained gate recovers 533/576 stressed 256 KiB answers, but the independently learned reader gets only 15/72 at 256K BPE tokens.

Can we move part of the work of translating language into graph structure into tokenization and/or a small transformer, rather than asking a recurrent backbone and a shallow pointer to reconstruct entities and relations from fragmented tokens?

### 1. Graph-aware tokenization

Keep the original text stream, but produce a parallel stream of typed spans: candidate entity boundaries, entity IDs, relation candidates and source offsets. Compare ordinary byte/subword tokenization with whole-word/span pooling, learned entity/relation tokens, and a dual text/graph representation.

For “Maya is Ali's mentor”, the candidate edge is (Ali, mentor, Maya). “Maya is not Ali's mentor” may produce the same candidate operands; it must not commit that edge. Tokenization proposes structure; assertion status, coreference, temporal validity and ambiguity still require contextual inference. Any candidate parser or tagger must be causal and counted in the resource budget. No gold offsets, lookup of test entity names, or supplied relations in the deployed arm.

### 2. Local transformer, recurrent state, global graph memory

A small clause/window transformer could specialize in binding entities and relationships, resolving linguistic scope and deciding whether to write, retract, reject or abstain. The recurrent mixer continues carrying sequential state; the graph stores persistent relational facts. Attention need not maintain the entire conversation's KV cache.

Explore a transformer as a standalone local encoder, a learned pointer replacing the current head, and a transformer over the graph-aware token stream. A bounded window is an initial control, not a claim that all dependencies are local: test cross-clause references as a separate extension, with graph/state feedback. Preserve ordinary text for cases not captured by the graph.

### First experiment

Use the #102 frozen fixtures and checkpoints at short context (4–16 Ki tokens), with one to four required links and a fixed 32-slot ledger.

- First do a diagnostic 2×2 replay: actual vs annotated operands crossed with locked vs annotated write/retract decisions. Annotated arms measure ceilings only, never count as learned inference.
- Then compare the existing pointer/head, span-aware tokenizer + matched lightweight head, local transformer + ordinary tokens, and local transformer + span-aware tokens. Match train/test splits, training budget, parameter/compute budget where feasible; keep the same ledger and authorization decisions when ablating binding.
- Score exact entity/relation/destination extraction, first broken link, conditional and unconditional write correctness, retrieval by hop count, real corrections accepted, false updates rejected, retractions and abstention. Pair affirmative and negated/hypothetical/quoted versions with held-out names and syntax, including ambiguous and cross-clause references. Ensure the system cannot pass simply by refusing all writes.
- Only advance to 64–256 KiB and larger models if the short-context result improves actual end-to-end retrieval under the fixed budget. Compare against attention with the same extractor and graph access, as well as recurrence alone. Measure parser/encoder+prefill+decode latency, peak allocation and system energy per correct answer; report GPU-board numbers separately. Replay on fresh held-out data, not only the archived grammar.

The hypothesis is that local neural attention resolves linguistic relationships while the graph handles global persistence and traversal, with tokenization bridging the two representations. We want to find which part is necessary, and whether the accuracy gains survive without forfeiting the constant-size memory and serving advantages demonstrated in #97–100. Treat the architecture and tokenizer as hypotheses, not established improvements.

Related: #95–102; [Weft Loom #61](https://github.com/Moissanite-Labs/weft-loom/issues/61) (graph-conditioned inference).

## Comments (verbatim)

_(none — issue has 0 comments)_