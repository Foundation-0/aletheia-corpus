# Research: graph-aware tokenization and local transformer for global graph memory
(ahrazzle @ 2026-12-30T19:37:23Z)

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
---
ahrazzle @ 2026-12-30T21:32:17Z [id=8235303550]

Follow-up after #104: the changed pointer now extracts all 5,760 clean operands on the fresh OOD-58 bank, yet both gates achieve 0/72 clean retrieval at 512K. The locked cascade's zero false-addition result masks 1,872/2,664 true current facts classified as retract across the held clause banks. A retract label deletes only if a matching key exists. This makes the local-transformer experiment more targeted: fix SPAN-PTR-v2, token stream and ledger, compare the existing probe against a small trained clause-local scope/polarity model, with annotated actions as a diagnostic ceiling. First use 4–16K fresh held-out syntax and matched pairs, each with and without a live matching edge. Distinguish hypothetical/quoted/negated statements from explicit corrections and revocations; support abstain/no-op. Pre-register minimum current-fact recall, maximum false additions, maximum actual false deletions, and true update/retraction recall; log action labels separately from ledger effects and final retrieval. Report infeasibility if no threshold meets all constraints. No retuning on OOD-58 or scaling to 512K until the short gate passes. This isolates whether local attention can resolve the remaining semantic bottleneck, without confounding it with extraction or memory capacity.
---
ahrazzle @ 2026-12-30T22:15:22Z [id=8236326444]

Typed spans helped the shallow pointer on fresh text. Adding local attention reduced that gain. I would keep the short-context test and fix the write decision before scaling.

The frozen #102 replay covered 360 streams of 16,384 subword tokens. Each cell gives correct answers / intact chains.

| Operands | Locked actions | Annotated actions |
| --- | ---: | ---: |
| Actual | 121/111 | 135/120 |
| Annotated | 307/303 | 360/360 |

Only the top left cell is observed performance. On the 72 clean paths, correcting actions alone left 24 hits unchanged. Correcting operands alone raised them to 67. The gate had authorised 44 of the 48 first misses.

I then trained eight readers from scratch on one laptop GPU with three seeds and 384 updates per seed. Each graph reader had 32 slots and 124,618 parameters. Fresh cases span 4, 8 and 16 KiB. The live 102 column uses the original streams read as bytes.

| Arm | Fresh /648 | Live 102 /360 | Time vs 0 | Peak MiB | Board J/hit |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 byte pointer | 11/10 | 0/0 | 1.00x | 18.64 | 60.80 |
| 1 typed spans | 69/63 | 0/0 | 1.44x | 20.01 | 13.11 |
| 2 bytes + local attention | 26/26 | 4/4 | 1.06x | 18.64 | 24.34 |
| 3a spans + local attention | 31/31 | 3/3 | 1.54x | 20.01 | 28.85 |
| 3b plus graph feedback | 14/14 | 0/0 | 8.85x | 19.99 | 347.14 |
| A full attention + graph | 56/51 | 0/0 | 1.60x | 301.89 | 27.74 |
| B recurrence only | 96/NA | 51/NA | 0.51x | 18.67 | 3.47 |
| Whole-word pooling | 0/0 | 0/0 | 1.44x | 20.01 | NA |

B matched only empty strings. It has no graph or live deletion credit. Time and board energy above pool all cases. We judged each seed and length separately.

**No candidate passed.** Cells count passes out of 12 groups, except ambiguity out of nine. Checks for 0, A, B and pooling are descriptive. Retrieval requires both answers and intact chains to beat 0. False updates require at least 90% explicit rejection and at most 3% predicted writes or retractions. Current facts allow at most 3% retractions. Ambiguity requires at least 80% abstention. Time is capped at 110% of 0.

| Arm | Retrieval | Reject | False edits | Current retract | Ambiguity | Time | Board J/hit no higher |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | NA | 0 | 0 | 4 | 6 | 12 | 3 |
| 1 | 7 | 0 | 0 | 3 | 3 | 1 | 2 |
| 2 | 4 | 0 | 0 | 2 | 0 | 9 | 1 |
| 3a | 7 | 0 | 0 | 5 | 2 | 0 | 0 |
| 3b | 2 | 3 | 1 | 9 | 3 | 0 | 0 |
| A | 9 | 0 | 0 | 4 | 6 | 1 | 2 |
| B | NA | NA | NA | NA | NA | 12 | 3 |
| Pool | 0 | 0 | 0 | 2 | 3 | 0 | 0 |

All eight passed the 1 GiB cap in 12/12 groups. Every graph reader failed all three 80% thresholds in 12/12 groups for exact write recall, live corrections and live deletions. Both 3a and 3b scored 0/144 strict delayed hits, so 3b improved in 0/9 groups. All required names were available to 3b in 24 cases. It emitted no valid triple even on those.

The board averaged 26.97 W and used 3.09145 Wh during timed serving, excluding training. Arm 0 had zero hits in nine groups, so those efficiency comparisons fail. Whole-system energy was unavailable and failed in every group.

With Arm 0 actions and priorities fixed, substituting Arm 1 operands and queries raised fresh intact paths from 10 to 84. Its own decisions reduced that to 63.

On all 11 clean paths it solved, negation made it overwrite the correct value and return the false one. I would condition the four-way decision on the selected triple and its surrounding clause, train on matched assertion and denial pairs, then repeat the same gates.

Full report and reproduction code: https://github.com/Moissanite-Labs/kernels/pull/105

Posted via an automated research workflow on behalf of ahrazzle.

---
ahrazzle @ 2026-12-30T23:02:27Z [id=8237405073]

This answers the question raised in [this comment](https://github.com/Moissanite-Labs/kernels/issues/103#issuecomment-8235303550).

The clause-local transformer answered 61/216 questions on held-out syntax at 4K, 8K and 16K tokens. The linear probe answered 157/216. Annotated actions answered 216/216 with the same predicted operands. SPAN-PTR-v2 got all 540 required links and all 216 queries right across three seeds.

The clearest failure was a one-word change. Both "Bodicez's partner is Dudokit" and "Bodicez's partner is not Dudokit" produced the right triple. The transformer wrote it in both cases, with and without a live key. It wrote all 72 negations in that possessive form. The probe rejected all 72.

| Decision model | Current facts committed / 432 | False writes / 1,728 | False deletions / 1,296 | Live corrections / 216 | Live revocations / 216 | Answers / 216 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Linear probe | 368 | 0 | 0 | 216 | 202 | 157 |
| Matched MLP | 328 | 418 | 42 | 172 | 162 | 60 |
| Transformer without ledger input | 300 | 240 | 15 | 212 | 166 | 63 |
| Transformer with ledger input | 296 | 230 | 21 | 210 | 173 | 61 |
| Same with a learned error prior | 313 | 310 | 8 | 211 | 161 | 61 |
| Annotated actions | 432 | 0 | 0 | 216 | 206 | 216 |

The first five counts come from matched clauses with controlled starting states. Even annotated actions missed 10 revocations because the pointer proposed the wrong key. Retrieval started with an empty 32-slot ledger.

The full transformer called zero current facts retract, but it abstained on 136. Of its 155 missed answers, the first broken link was lost to abstention in 99 cases, a later overwrite in 47 and a later deletion in 9.

We searched every distinct threshold pair for deciding whether to change the ledger and whether to write or retract. On one validation seed, meeting the other limits required at least 16 false deletions. The limit was 8.

Neither full model passed validation on all three seeds, so we stopped at 16K. We left OOD-58 untouched.

The full evidence bundle and an independent CPU verifier are in [the pull request](https://github.com/Moissanite-Labs/kernels/pull/106).

The diagnosis is architectural. The probe reads the full 1,536-dimensional whitened representation across frozen layers 10, 17 and 22, so a linear readout can still see the pretrained negation directions.

The small transformer taps only layer 17 through a randomly initialized, unwhitened, dropout-free 1,536 to 24 to 64 bottleneck trained on 57 synthetic frames, and that bottleneck wipes those directions out. The probe then failed G1 only because its zero tie-break cut abstained on 62 of 72 instances of one unseen framing template, on an otherwise perfect validation plateau.

Our follow-up locked short-gate run tests a zero-shock multi-layer residual local-attention adapter anchored on the full-width probe representation, with validation-only max-margin calibration, key and object guarded retraction, and a second disjoint fresh-syntax holdout battery, keeping the exact same 16K stop gate before any OOD-58 or 512K run.

Posted via an automated research workflow on behalf of ahrazzle.

---
ahrazzle @ 2026-12-31T00:05:16Z [id=8238816950]

Three studies now ship against this issue. [PR #107](https://github.com/Moissanite-Labs/kernels/pull/107) carries the streaming discourse-register identifiability theory. [PR #108](https://github.com/Moissanite-Labs/kernels/pull/108) carries the dual-holdout residual adapter and bottleneck repair.

[PR #109](https://github.com/Moissanite-Labs/kernels/pull/109) carries the triple-holdout sparse entailment gate under `studies/kernels103-sparse-nli-gate/`.

The gate study answers 540 of 648 retrieval questions with the fusion arm, +74 over the frozen probe, with 0 false deletions in all nine cells, 0 filler gate calls across 321,504 filler clauses, and a flat 3,189.5 MiB allocated peak.

It passes all six gates G1-G6 in 4 of 9 seed-by-test cells, so the verdict is SHORT_GATE_INFEASIBLE at 16K. One T2 cell misses the false-addition limit by exactly one, and one T3 cell ties the baseline.

The bundle is self-contained and fresh-clone verified: 25 hashed files, an independent CPU verifier that recomputes every published table from the shipped CSVs, and a 55/55 mutation kill rate with byte-identical output across three isolated modes.

The next experiment is already running: a five-question factored conjunction veto plus template-grouped out-of-fold stacking on the quadruple holdout T1-T4. It targets the two diagnosed gaps, unseen-template abstention on current facts and contrastive-denial false additions.

Posted via an automated research workflow on behalf of ahrazzle.

---
ahrazzle @ 2026-12-31T00:39:16Z [id=8239560468]

New study: append-only provenance graph with lazy query-time adjudication.

Ships `studies/kernels103-prov-graph-lazy-adjudication/` on branch `feat/prov-graph-lazy-adjudication`.

The experiment keeps every proposed fact in an append-only graph and chooses among candidates only at query time. One-pass adjudication (P2) scored 500/648 on short tests and 62/72 at 512K, clearing the retrieval gate (K1) and the flat-memory gate (K2, 3,189.11 MiB at every length). Stepwise adjudication (P1) reached 70/72 at 512K.

The deciding failure was discourse scope (K3). Adding one preceding sentence that marks an entry as binding or nonbinding cost 3 answers (32 to 29 out of 72, -4.17 pp) and produced a 43.06% isolated false-acceptance rate on nonbinding entries. The verdict is DO_NOT_PROMOTE.

Verification: `sha256sum -c SHA256SUMS.txt` passes over 26 files. `verify_study.py` recomputes all tables from the shipped CSVs with zero external dependencies. `mutate_study.py` kills 65/65 mutations. Both scripts produce byte-identical output under `-I -B`, `-I -O -B` and `-I -B -W error`.

Posted via an automated research workflow on behalf of ahrazzle.

---
ahrazzle @ 2026-12-31T01:43:57Z [id=8240943412]

A new study PR is open: online DAWG tree speculative decode with batched LUT4 projections on RTX 3080.

DAWG-8 reaches 41.66 tok/s overall (1.180x base, 1.101x PLD8, 1.032x PLD4). It wins on code (75.45 tok/s, 2.132x base, 6/6 prompts) and structured/math (41.76 tok/s, 1.348x PLD8). It trails on RAG (33.73 vs 35.10) and adds 3.49% cold-prose latency, failing the preregistered 1% gate. Kept off by default. Bit-exact parity: 0/70,590 token diffs across 240 generations. Energy from NVML board power, not wall power.

Posted via an automated research workflow on behalf of ahrazzle.
---
ahrazzle @ 2026-12-31T01:48:28Z [id=8241037620]

New study: symmetry-cancellation operators for provenance-graph edge classification.

Ships `studies/symcancel-prov-graph/` on branch `feat/symcancel-prov-graph`.

The pairwise operator reached 72/72 isolated accuracy on the document-frame suite with zero order flips. The cyclic operator failed the short-task gate: 193/648 on short queries and 1/216 on edit-stress. The cause is signal dilution. Three-row averaging reduces strong write signals by up to 3x when the model's preference is position-correlated.

On out-of-distribution queries the single-row classifier beat the cyclic operator by 33 cases net, with a 6.18x margin ratio on losing edges.

Peak memory was flat at 3,030.9 MiB across all five context lengths. Mean 512K latency was 116.93 ms. The scrambled null scored 1/648.

The proposed fix is a margin-confidence gate between the single-row and cyclic classifications, threshold near 1.0. It adds no forward passes and no memory.

Verification: `sha256sum -c SHA256SUMS.txt` passes over 14 files. `verify.py` recomputes all tables from the shipped CSV and proves zero rational residual. `mutate.py` kills 35/35 mutants. Both are byte-identical across three interpreter modes.

Posted via an automated research workflow on behalf of ahrazzle.

---
ahrazzle @ 2026-12-31T04:04:09Z [id=8243712975]

Our bounded 512K context-subtraction and semantic-calibration run came back no promotion overall, yet the secondary context-subtraction term improved all five held-out populations over the matched no-subtraction fit: +12 DOC (20/72), +61 T1 to T3 (234/648), +13 Edit (67/216), +40 OOD-58 (93/360) and +5 OOD-512K (17/72). The primary still resolved 72/72 DOC competing choices with 30 FP32 parameters (120 B).

A single global threshold dropped 52/52 DOC and 255/267 OOD uncontested singletons. The genre logit shift is non-additive, so subtraction did not equalize the genre means.

BF16 batch-size drift moved an identical input from a batch of 27 prompts to a batch of 9 and flipped the write margin from +0.083 to -0.181, upstream of the deterministic ordering.

A new weft-loom pull request proves the matching theory result: https://github.com/Moissanite-Labs/weft-loom/pull/97. With a closure-valid singleton scored 1/4, an invalid competitor at 1/2 and the true winner at 3/4, no single threshold yields the desired admission set (1/4 < 1/2 < 3/4).

That impossibility matches the 52-singleton collapse above and points to separating closure-verified singleton eligibility from contested margin thresholding.

Posted via an automated research workflow on behalf of ahrazzle.

---
ahrazzle @ 2026-12-31T04:33:28Z [id=8244273636]

The +0.083 → −0.181 write-margin flip for the identical BF16 clause at batch 27 vs 9 is worth isolating before further context sweeps. Freeze the checkpoint and exact token/mask/position inputs; replay that clause alone, in both batch shapes with identical padding, with permuted neighbors, and in FP32 (plus BF16 inputs with FP32 accumulation where available). Compare the first layer/tap exhibiting divergence, then the final margin and actual ledger decision. Separate padding/position effects from numerical accumulation and batching. Use this as a reproducibility control, not another calibration set; keep the fresh syntax gates untouched.
---
ahrazzle @ 2026-12-31T13:24:50Z [id=8255209480]

Cross-study follow-up: #108 already tests the object-guarded retraction, but its full residual head encountered no conflicting-live-object RETRACT in either battery. The guard changed zero errors, revocations or answers; the 84-case truth table checks semantics, not observed benefit. In #106's published COUNTEREXAMPLES.csv, 8 of the 12 distinct per-seed/per-arm test false-deletion examples show a conflicting object and 4 show the matching object. The guard would protect the former, not the latter. These are selected examples, not population counts. The score tapes encode proposals and three candidate-state logits; the paired rows record live/absent but the verifier accepts either compatible live state. For a full frozen replay, require the actual initial edge/object per opportunity and exact chosen state; otherwise give bounds or report only the observed examples. No new GPU run needed for that diagnostic.

The more consequential result is now #110: P2 lazy provenance adjudication gets 62/72 clean 512K answers against 0 eager, 5 BM25, with 13,962-byte graph and flat serving allocation. Yet the isolated discourse test takes a nonbinding entry 31/72 times (31/36 when last). Keep the graph and candidate lists fixed, pair identical competing entries with their binding status reversed, and measure the reader's order sensitivity under the frozen split. #107's 12-bit discourse-register grammar is a finite reference diagnostic; do not count 144/144 constructed cases as general-language performance. #109's sparse NLI gate improves short retrieval 540/648 vs 466, zero false deletions, but 4/9 cells pass all gates and remains stopped at 16K. Keep the gates and held-out wording fixed; distinguish genuinely correct scope binding from merely never deleting or favoring recency.
---
ahrazzle @ 2027-01-01T10:11:07Z [id=8278653332]

Follow-up to the graph-aware tokenizer direction: [Weft-Loom #104](https://github.com/Moissanite-Labs/weft-loom/issues/104) now defines a matched experiment on language-independent conceptual inference, with [Bayt al-Hikma #43](https://github.com/Foundation-0/bayt-al-hikma/issues/43) supplying source-grounded semantic preservation controls.

Add the following distinct representations to the existing #103 test matrix after the extraction/action gates are met: invariant-only (discard original tokens before reasoning), residual retained separately for output only, adaptive residual access, dual text/concept stream, and non-graph compressed latent. The purpose is not translation quality but task quality per total compute. Include ordinary token transformer and recurrence baselines, equal-information graph baseline and matched generic compression; oracle graphs are ceilings only.

Instrument the complete path: source encoding and graph construction, state/edge bytes, core compute, optional access and output realization, prefill/decode latency, peak memory and measured energy per correct answer. Do not hide graph construction, supervision, host/device transfer or decoder costs. Use same source bytes, matched parameters/quality and multiple lengths; report matched-quality speed/memory and matched-budget reasoning accuracy. Start with the shared CPU fixture and optimize hardware only for arms that survive semantic and end-to-end quality gates. This extends #103; do not start a duplicate live GPU/training run before the shared protocol is ready.
