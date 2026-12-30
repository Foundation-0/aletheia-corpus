# ASTRA-32-GPU · Five-word equilibrium routing on a frozen byte core

**4/6 gates passed.** The release target was missed on G2 and G4. C+G-NL4 answered **7,267/7,680** held-out prompts correctly (94.62%). The original three-word equilibrium router scored 7,111 (92.59%). The difference was **+156 answers, +2.031 percentage points**.

The five-word router adds 22,825 external FP32 parameters and **0 bytes to C**. All results use three fixed seeds. Accuracy gates apply to pooled cells. Training and serving comparisons must hold on individual seeds.

The 4,096-byte three-hop cell reached **690/768**, two answers below the cutoff. The four two-hop and three-hop cells together gained 125 answers over the original router. The two passive cells together lost 25. All 17 serving discrepancies occurred at batch 128 after copying ended.

| Gate | Result | Evidence |
|---|---|---|
| G1 · Scan checkpointing | PASS | 3/3 seeds won all three metrics with exact training parity |
| G2 · Retrieval | **FAIL** | 9/10 cells met all count thresholds, 240/240 exact cuts |
| G3 · Unified checkpoint | PASS | 3/3 seeds passed, 0 false overrides, 768/768 exact phases |
| G4 · Serving | **FAIL** | 12/12 required performance wins, 17 online versus bulk discrepancies |
| G5 · Ablations | PASS | 20/20 registered comparisons passed |
| G6 · Evidence | PASS | 4,089 mutations rejected, 0 survivors, both tools identical in three modes |

The [preregistration](PREREGISTRATION.json) was sealed before the first GPU check. Its [SHA-256](PREREGISTRATION.sha256) is `d9908db4025340380d6cc7d6673b337b51688bae71b37d49dc458796a059f273`. [Gate decisions](VERDICTS.json) use unrounded measurements and counts.

## G2 · Exact answers to held-out questions

Each row contains 384 pairs. The second prompt replaces the decisive destination with an equal-length whole word. The gate requires **692 or more** correct, **576 or more** additional hits against each of A and C, and **76 or fewer** hits after scrambling occupied destinations. Fixed points are allowed in the shuffle. “Both” counts pairs with two correct answers.

| Bytes | Suite | NL4 / 768 | Accuracy | Both / 384 | A | C | Shuffled | Hits above 692 | Gate |
|---|---|---|---|---|---|---|---|---|---|
| 4096 | one | 737 | 95.96% | 360 | 0 | 0 | 43 | +45 | PASS |
| 4096 | two | 708 | 92.19% | 345 | 0 | 0 | 3 | +16 | PASS |
| 4096 | three | 690 | 89.84% | 337 | 0 | 0 | 0 | -2 | **FAIL** |
| 4096 | overwrite | 741 | 96.48% | 361 | 0 | 0 | 54 | +49 | PASS |
| 4096 | passive | 735 | 95.70% | 361 | 0 | 0 | 23 | +43 | PASS |
| 8192 | one | 747 | 97.27% | 368 | 0 | 0 | 45 | +55 | PASS |
| 8192 | two | 726 | 94.53% | 357 | 0 | 0 | 5 | +34 | PASS |
| 8192 | three | 701 | 91.28% | 343 | 0 | 0 | 0 | +9 | PASS |
| 8192 | overwrite | 742 | 96.61% | 363 | 0 | 0 | 45 | +50 | PASS |
| 8192 | passive | 740 | 96.35% | 364 | 0 | 0 | 22 | +48 | PASS |

At 4,096 bytes, the three-hop cell scored 89.84%. Its gain over the original window was +27 answers. All ten cells cleared both baseline margins and the shuffled-null limit.

The scorer compares the target-length prefix of seven greedy bytes with feedback. Originals scored 3,640/3,840 and edits scored 3,627/3,840. Both answers were correct on 3,559/3,840 pairs. The full copied span equaled the target on 7,267 prompts.

Each prompt contains 16 facts, including a competing relation from the same source, and a final question embedded in test-split filler. The first required fact ends 4,000 or 8,000 bytes before the question mark. Overwrites replace that first value. The passive suite alternates one reversed hop with two hops containing at least one reversed fact. These are controlled English paraphrases with familiar relation nouns. The experiment does not establish unrestricted prose comprehension.

The [generator](prose.py) reproduced all 7,680 prompts from ASTRA-30 and ASTRA-31. The concatenated input SHA-256 was `21ff36974fc98b48f4dd40bc29849bc2935d48d8cb90013c4b001a0c653a5bb1`. The [preflight](test_words.py) tested both word boundaries, including Bria inside Briar, and all 3,840 matched edits. There are 48 training and 48 held-out names, mutually disjoint and absent as whole ASCII words in the training text.

**Causal cuts.** Each test changed every byte after a fixed cut and compared all FP32 logits through that cut for C and NL4. The maximum absolute differences were 0.0 and 0.0. Equal digests and zero differences held for 240/240 tests. Of 120 cuts at the final question mark, 112 exercised a copy. [Cuts](CAUSAL.csv) · [Greedy predictions](PREDICTIONS.csv) · [Per-seed retrieval](NL_RETRIEVAL.csv)

## G5 · What changed with the wider window

All entries below count exact answers out of 768. The original radius-one router is the registered comparator. The matched radius-one control uses NL4 training and masks only the two outer offsets. The isolated control masks all neighbors. Mixed uses 12 projected channels per feature family to keep the parameter count fixed. Deltas are NL4 minus the original three-word router.

| Bytes | Suite | NL4 | Original r=1 | Δ hits | Δ pp | Matched r=1 | r=0 | Bare | Mixed |
|---|---|---|---|---|---|---|---|---|---|
| 4096 | one | 737 | 714 | +23 | +2.995 | 642 | 407 | 586 | 720 |
| 4096 | two | 708 | 675 | +33 | +4.297 | 583 | 327 | 518 | 683 |
| 4096 | three | 690 | 663 | +27 | +3.516 | 528 | 223 | 393 | 635 |
| 4096 | overwrite | 741 | 728 | +13 | +1.693 | 661 | 396 | 605 | 729 |
| 4096 | passive | 735 | 749 | -14 | -1.823 | 693 | 329 | 424 | 731 |
| 8192 | one | 747 | 743 | +4 | +0.521 | 692 | 424 | 594 | 727 |
| 8192 | two | 726 | 700 | +26 | +3.385 | 607 | 318 | 512 | 675 |
| 8192 | three | 701 | 662 | +39 | +5.078 | 558 | 260 | 464 | 653 |
| 8192 | overwrite | 742 | 726 | +16 | +2.083 | 669 | 440 | 598 | 724 |
| 8192 | passive | 740 | 751 | -11 | -1.432 | 694 | 381 | 383 | 730 |

Each seed contributed 2,560 prompts. The final column compares NL4 with the original radius-one router in percentage points.

| Seed | NL4 | Original r=1 | Matched r=1 | r=0 | Bare | Mixed | Δ pp |
|---|---|---|---|---|---|---|---|
| 24017 | 2,457 (95.98%) | 2271 | 1984 | 806 | 1612 | 2376 | +7.266 |
| 24043 | 2,381 (93.01%) | 2430 | 2114 | 1096 | 1774 | 2304 | -1.914 |
| 24089 | 2,429 (94.88%) | 2410 | 2229 | 1603 | 1691 | 2327 | +0.742 |
| All | 7,267 (94.62%) | 7111 | 6327 | 3505 | 5077 | 7007 | +2.031 |

Most of the improvement came from seed 24017. It gained 186 answers over the original window, while 24043 lost 49 and 24089 gained 19. The range across seed accuracies narrowed from 6.21 to 2.97 percentage points. With three seeds, the range is descriptive.

**Context.** The gains over isolation ranged from +359 to +467 answers (+46.745 to +60.807 pp). The required gain was at least 77 answers in each of six two-hop, three-hop and passive cells. NL4 beat matched radius one in 10/10 cells by +940 answers overall.

**Historical comparison.** NL4 beat the original radius-one router in 8/10 cells. On the four two-hop and three-hop cells it scored 2,825/3,072 against 2,700/3,072 (+4.069 pp). The gate accepts a tie or win overall, or a strict pooled multi-hop win. On paired prompts, only NL4 succeeded 403 times and only the original succeeded 247 times.

**Features.** NL4 beat bare features in 10/10 cells and mixed features in 10/10. The smallest advantage over mixed features was 4 answers. The registered mixed comparison requires a strict overall win. The observed difference was +260 hits (+3.385 pp). The mixed control gives each feature type half the projection width, so its performance also reflects that capacity allocation.

**Overwrite.** The first-write control freezes the earliest value for each key. It must give at most 115 correct answers and at least 653 stale answers at each length, using all 768 prompts as the denominator.

| Bytes | Latest correct | Latest stale | First correct | First stale | Gate |
|---|---|---|---|---|---|
| 4096 | 741 | 25 | 28 (3.65%) | 736 (95.83%) | PASS |
| 8192 | 742 | 25 | 27 (3.52%) | 740 (96.35%) | PASS |

[Full paired deltas](DELTAS.csv) · [Controls by seed](ABLATIONS.csv) · [Pooled controls](ABLATIONS_POOLED.csv) · [First-write outcomes](FIRST_WRITE.csv)

## Which facts did the router recover?

NL4 stored 118,675/122,880 planted facts exactly (96.58%), with 0 subject–object swaps. It parsed 7,680/7,680 final questions exactly. Across all text, including filler, it emitted 127,053 writes and 7,904 queries. This descriptive breakdown uses held-out annotations after scoring.

| Order | Held-out wording | Planted | NL4 exact | Original exact | Δ exact | Swaps |
|---|---|---|---|---|---|---|
| active | For {x}, {y} now serves as a {r}. | 36,630 | 35,634 | 34,992 | +642 | 0 |
| active | The new {r} assigned to {x} is {y}. | 36,680 | 35,089 | 33,037 | +2,052 | 0 |
| active | {x} now counts {y} as a trusted {r}. | 36,538 | 35,320 | 36,118 | -798 | 0 |
| reversed | As a {r}, {y} was chosen by {x}. | 3,262 | 3,222 | 3,262 | -40 | 0 |
| reversed | {y} is the new {r} picked by {x}. | 3,316 | 3,252 | 3,241 | +11 | 0 |
| reversed | {y} now works as a {r} for {x}. | 3,222 | 2,952 | 3,205 | -253 | 0 |
| reversed | {y} was selected as a trusted {r} by {x}. | 3,232 | 3,206 | 3,215 | -9 | 0 |

The largest gain in exact writes was on “The new {r} assigned to {x} is {y}.” (+2,052). In “For {x}, {y} now serves as a {r}.” the second right neighbor of {x} is “now”. The word “serves” lies three positions away. The wider window alone cannot expose both words directly to {x}.

Among inexact planted facts, 4,168 failed the structural checks for a write, 10 received no action and 27 committed incorrect content. Of 413 wrong answers, 50 copied the stale value. The remaining errors first lacked an exact required write at hop one (213), two (101) or three (49).

**The cell that missed G2.** All 768 questions at 4,096 bytes and three hops were parsed correctly. The 78 errors break down by the first missing or incorrect fact along the required path. Hop one accounted for 28, hop two for 26 and hop three for 24. Seed 24043 contributed 39 of the 78 errors.

[Fact templates](PHRASINGS.csv) · [Question templates](QUESTIONS.csv) · [Role counts](ARITY.csv) · [Failure counts](FAILURES.csv)

## Frozen weights and inference

The six read-only FP32 checkpoints matched ASTRA-28 and ASTRA-30 by parameter digest. Each core has 2,240,256 parameters. All three C digests were unchanged after fitting, with no gradients on C. Each seed reused one C and one NL4 head across retrieval, text, phase and serving. The table shows SHA-256 prefixes. Full digests are in the [plan](PREREGISTRATION.json) and [training table](TRAIN.csv).

| Seed | A | C | NL4 |
|---|---|---|---|
| 24017 | `41648e3c83819979` | `e7d6996298cbc6c9` | `c564267571ed3760` |
| 24043 | `3181084ec0615c46` | `27a671cac21e0725` | `8672280f4a94fdd5` |
| 24089 | `ac41f0421be18c5e` | `87e97e6316c7ebae` | `8084a54542755d7e` |

The independently refitted original three-word router matched 3/3 archived FP32 digests. In a supplementary [archive comparison](REPLICATION.csv), 2/3 ordered columns matched both prior studies. Prompt hashes and copied spans were identical. Seven-byte continuations differed on 55 rows compared with the [archived outputs](reference/WINDOW.hex), including 2 within the target-length prefix. These differences changed **0** scored outcomes. The extra control changed the batched dense rollout from 128 to 144 rows. The comparison cannot isolate why individual unforced bytes changed.

**Feature path.** Subtract the inclusive trailing eight-byte mean from C’s final normalized state, with zero past. At a period, question mark, exclamation point or line feed, retain up to 24 complete ASCII words after the previous boundary within the last 96 bytes. Omit a word clipped on the left. Sum each word’s first seven letter states with weights 3, 1, 1, 1, 1, 1, 1. A shared bias-free 256 → 24 projection and per-word L2 normalization feed a zero-padded five-word window. The same 120 → 128 → 6 network is applied at every position. Its input has no static embedding or recurrent router state. Future neighbors within that clause become available only at the terminator.

**Decisions.** The six tags are other, subject, object and three relations. With exactly two entity positions the larger subject-minus-object logit wins the subject role. Ties are rejected. A 9 → 32 → 3 network uses tag counts and punctuation to select no action, write or query. These layers contribute 6,144 + 15,488 + 774 + 419 = **22,825 parameters** (91,300 bytes, 1.019% of C). Every control fits within 25,000. The original comparator has 16,729.

**Memory.** A write needs one subject, one object and one relation. A query needs one subject, no object and one to three relations in nested order, traversed inside out. Operands are at most seven letters. A 32-slot table holds observed operands and predicted relation codes, replaces existing values in place and evicts the oldest insertion. Hits set the selected byte logit to 32 and all others to zero. Misses retain dense logits. Inference receives no name list, relation dictionary, template matcher or reference offsets.

**Training.** The archived generator emits 4,096 examples per seed. Each contains four shuffled clauses, giving 16,384 clauses per seed. Every fit used the same 1,024 draws of 128 clauses within a seed, with replacement. Each fit retained the final iterate and optimized word and action cross-entropy plus a 0.25-weighted subject–object ranking loss. NL4 and matched controls used AdamW with 0.01 decay, a cosine learning rate from 0.006 to 0.0003 and independent 0.10 dropout of each whole neighbor during fitting. The original comparator retained affine layer normalization, constant 0.003 and no neighbor dropout. All 18 fits ended before held-out evaluation. The original comparison changes several factors. The matched controls isolate the accessible offsets more closely.

## G1 · Fresh training at 8,192 bytes

Each arm discarded six warm-ups on separate weights and timed 128 fresh updates at batch one. Arm order was randomized per seed. A used fused causal attention. C used the dilated complex scan. C-selckpt recomputed the normalized scan branch through its output projection while retaining feed-forward activations. All arms used the same windows, BF16 computation, FP32 master weights, AdamW at 0.002 and gradient norm clipping at one. These fresh fits supplied no evaluation weights.

| Seed | Arm in timed order | ms/step | Peak MiB | tok/J | Mean W | Wh |
|---|---|---|---|---|---|---|
| 24017 | C-selckpt | 24.452 | 285.370 | 5008.107 | 66.895 | 0.05816 |
| 24017 | A | 32.535 | 347.496 | 3295.656 | 76.400 | 0.08838 |
| 24017 | C | 19.903 | 554.992 | 5546.310 | 74.209 | 0.05252 |
| 24043 | A | 32.738 | 347.496 | 3577.765 | 69.941 | 0.08141 |
| 24043 | C | 19.955 | 554.992 | 6068.808 | 67.645 | 0.04799 |
| 24043 | C-selckpt | 24.667 | 285.370 | 4384.802 | 75.740 | 0.06643 |
| 24089 | C | 19.953 | 554.992 | 6578.631 | 62.407 | 0.04428 |
| 24089 | A | 32.875 | 347.496 | 3222.656 | 77.324 | 0.09038 |
| 24089 | C-selckpt | 24.684 | 285.370 | 4408.897 | 75.273 | 0.06606 |

The gate requires strict wins for C-selckpt over A on time, memory and tokens per joule at every seed. The maximum absolute loss difference between the two C arms across all 384 updates was **0.0**. Final FP32 digests matched on 3/3 seeds. [Parity evidence](PARITY.csv)

## G3 · Text and phase retention

Each seed used 64 pinned WikiText-2 test windows of 8,192 next-byte positions. Mean negative log likelihood in nats per byte must be lower than A and within 0.005 of C. Every byte override on this test counts against the gate.

| Seed | A | C | NL4 | Δ from C | Overrides | A exact / 256 | NL4 exact / 256 |
|---|---|---|---|---|---|---|---|
| 24017 | 3.288232 | 1.614330 | 1.614330 | 0.000000 | 0 | 0 | 256 |
| 24043 | 3.180230 | 1.615850 | 1.615850 | 0.000000 | 0 | 0 | 256 |
| 24089 | 2.870898 | 1.619835 | 1.619835 | 0.000000 | 0 | 0 | 256 |

The router emitted 422 incidental writes, 17 queries and 0 hits, with **0 overridden bytes across 1,572,864 positions**. Phase generation used two starting bytes per trajectory, 32 starts and eight odd strides through index 4,096. Exact prefixes contain only bytes 0–31, so no alphabetic operand can form. The dense rollout determines augmented exactness on this domain. Generation can stop once every row has erred. [Text results](WIKITEXT.csv) · [Phase results](PHASE.csv)

## G4 · Captured serving after 8,191 bytes of prefill

The timed graph starts with the question mark at byte 8,192. Each replay includes 32 cached greedy steps with routing, graph updates, copying and feedback on device. Capture, prefill, state restoration and bulk reference passes are outside timing. Each arm accumulated at least one second of synchronized replay. The peak covers live allocations during capture and replay. Each sequence carries 105,744 bytes of additional online state.

Each triple gives **A / C / NL4**. Rates divide total tokens by total time or board energy. Peaks are seed means. Added time is the mean paired difference between NL4 and C per batched step. A win requires higher throughput, lower peak allocation and higher tokens per joule than A on the same seed. Batch one is descriptive for performance and included for parity.

| Batch | Tokens/s | Peak MiB | Tokens/J | Added µs | Wins |
|---|---|---|---|---|---|
| 1 | 2,584 / 3,762 / 1,502 | 44.13 / 12.10 / 19.31 | 64.7 / 94.4 / 50.9 | 399.55 | 0/3 |
| 8 | 7,225 / 24,888 / 10,373 | 269.46 / 13.16 / 22.71 | 131.8 / 491.1 / 293.8 | 450.42 | 3/3 |
| 32 | 5,550 / 101,119 / 37,043 | 1041.99 / 16.80 / 35.94 | 79.4 / 2,139.3 / 915.8 | 547.39 | 3/3 |
| 64 | 5,654 / 197,073 / 64,035 | 2072.04 / 21.66 / 61.18 | 73.7 / 3,347.0 / 1,381.1 | 674.69 | 3/3 |
| 128 | 5,921 / 344,204 / 100,710 | 4132.27 / 31.52 / 111.71 | 75.4 / 5,286.2 / 2,033.5 | 898.95 | 3/3 |

At batch one, A led NL4 on throughput and energy efficiency. Bare C had the highest pooled throughput and energy efficiency at every batch size. The serving gate compares NL4 against A at batches 8 through 128.

![Captured serving throughput, peak memory and efficiency](SERVING_NL4.svg)

**Online versus bulk.** Eager, warm and timed graph outputs agreed for completed comparisons. The bulk check appended the first 31 generated bytes to the prompt and recomputed all 32 decisions with the same feedback. Across 22,368 positions, there were **17 greedy-byte differences, 0 copy-byte differences and 0 action differences**. Initial copy spans disagreed with retrieval on 0 sequences. Separate probes checked 7,680 positions with 83 writes, 48 queries and 229 copied bytes. They produced 0 discrepancies.

**Parity failed.** All 17 differences occurred at batch 128 after the initial copy ended. Each was a dense greedy byte with no action or copy on either path at that position. The [position log](SERVING_DIFFERENCES.csv) gives the prompt digest, seed, row and step.

| Seed | Greedy | Copy | Action | Same discrepancy in ASTRA-31 |
|---|---|---|---|---|
| 24017 | 5 | 0 | 0 | 3 |
| 24043 | 10 | 0 | 0 | 6 |
| 24089 | 2 | 0 | 0 | 2 |

**Supplementary diagnosis.** The [ASTRA-31 records](reference/ASTRA31_DIFFERENCES.csv) also show 11 dense greedy differences at batch 128 without an active copy or action. 11 current discrepancies match that archive on prompt, seed, batch, row, step, field and both byte values. Across adjacent batch sizes, 9 of 315 shared rows produced different online continuations. At the first different byte, where feedback prefixes were still identical, bulk predictions agreed in 9 cases. All nine divergences were between batches 64 and 128. This [batch comparison](BATCH_STABILITY.csv) points to batch-sensitive dense decoding. It provides no evidence of a router truncation error. Cached and bulk execution differ in arithmetic order and batch shape. These observations cannot identify a particular operation as the cause.

[Per-seed serving](DECODE.csv) · [Pooled serving](DECODE_POOLED.csv) · [Online probes](ONLINE.csv) · [Added latency](OVERHEAD.csv)

## G6 · Reproduction and limits

All 15 workers ran sequentially on one 8 GiB laptop GPU. The host guard required 8 GiB available and less than 50 MiB in use on the device before each launch. Minimum available host memory at launch was 8.158 GiB. The largest sampled board allocation was 5061.19 MiB against the 6,656 MiB ceiling. Every worker returned to zero live allocated bytes before exit. Maximum board use after exit was 2 MiB.

The [worker traces](WORKERS.csv) cover 6.9357 Wh, of which [measured intervals](TELEMETRY.csv) account for 5.0453 Wh. Power was polled on a five-millisecond schedule with synchronized endpoints. Integration uses trapezoids on monotonic nanoseconds without idle subtraction. The meter excludes host energy and is subject to sensor smoothing. Tokens are bytes in the training and serving comparisons. Router training counts sampled word labels. Retrieval intervals count unique prompt bytes across the shared workload.

The [standard-library audit](verify_audit.py) uses integers and decimal arithmetic, with exact integer cross-products for performance decisions. It checks checkpoint payloads, the seal, training draws, spans, cleanup and worker order. It regenerates prompts, reconstructs events from sparse detector pointers, replays the graph policies, scores phase trajectories and compares derived tables and decisions. Logit equality uses the recorded digests and maxima. The audit checks internal consistency. It cannot independently attest the hardware or regenerate neural outputs.

The [mutation suite](mutations.py) rejected **4,089/4,089** targeted changes with zero survivors. The [case log](MUTATIONS.json) includes individual loss changes, threshold ties, timing, provenance, pointer and graph faults. Both programs produced byte-identical output across the three [execution modes](R4.json) `-I -B`, `-I -O -B` and `-I -B -W error`.

Run [run_r4.py](run_r4.py) with an isolated 3.12 interpreter and bytecode disabled to verify the package. It needs no network, accelerator or external checkpoints. [SHA256SUMS](SHA256SUMS) covers the release except the manifest itself, the incoming brief and the live transcript.
