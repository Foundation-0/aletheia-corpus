# ASTRA-31-GPU · Binding roles at clause boundaries

**3/6 gates passed.** G2, G4 and G5 failed. C+G-NL3 answered **5,919/7,680** held-out questions correctly (77.07%). The equilibrium three-word window scored **7,111/7,680** (92.59%) and won all ten cells. Removing bare embeddings helped within the bidirectional architecture. The clause GRU trailed the window by 15.521 percentage points.

The router stored 108,300/122,880 planted edges exactly (88.13%), with **0 subject–object swaps**. Its 21,353 external parameters add **0 bytes** to the frozen core. The main errors came from missing or extra entity tags. The three-word equilibrium head remains the strongest of the tested retrieval systems.

| Gate | Result | Decisive observations |
|---|---|---|
| G1 · Training | PASS | 3/3 seeds met speed, memory, efficiency and parity requirements |
| G2 · Retrieval | **FAIL** | 0/10 cells passed and 240/240 cuts were exact |
| G3 · Shared checkpoint | PASS | 3/3 seeds passed, 0 false overrides, 768/768 exact trajectories |
| G4 · Serving | **FAIL** | 12/12 required performance wins, 11 mismatches across the parity checks |
| G5 · Controls | **FAIL** | 17/23 registered contrasts passed |
| G6 · Audit | PASS | 3,314 mutations killed, zero survivors, two programs each identical in three modes |

The [preregistration](PREREGISTRATION.json) was sealed before GPU execution with SHA-256 `1a04f5737c3f23d702d3a34c2c94a3052539d037500878b6fc6190a48e65dc0a`. All three seeds used the same registered architecture, budget and thresholds. [Machine-readable verdicts](VERDICTS.json) include every contrast.

## G2 · Held-out retrieval

The [generator](prose.py) reproduced all 7,680 prompts from ASTRA-30 byte for byte. Every cell pools 128 matched pairs from each of three seeds. Only the decisive destination changes, as a whole word of equal length. The gate requires at least 692 correct, at least 576 more than each baseline and at most 76 scrambled-target hits in every cell. The null shuffles occupied values at query time and permits fixed points. “Both” counts pairs with two successes.

| Bytes | Suite | NL3 / 768 | Accuracy | Both / 384 | A | C | Null | Gate |
|---|---|---|---|---|---|---|---|---|
| 4096 | one | 622 | 80.99% | 292 | 0 | 0 | 40 | **FAIL** |
| 4096 | two | 553 | 72.01% | 259 | 0 | 0 | 3 | **FAIL** |
| 4096 | three | 504 | 65.62% | 232 | 0 | 0 | 1 | **FAIL** |
| 4096 | overwrite | 630 | 82.03% | 296 | 0 | 0 | 55 | **FAIL** |
| 4096 | passive | 639 | 83.20% | 305 | 0 | 0 | 22 | **FAIL** |
| 8192 | one | 646 | 84.11% | 305 | 0 | 0 | 57 | **FAIL** |
| 8192 | two | 546 | 71.09% | 254 | 0 | 0 | 4 | **FAIL** |
| 8192 | three | 513 | 66.80% | 240 | 0 | 0 | 0 | **FAIL** |
| 8192 | overwrite | 640 | 83.33% | 300 | 0 | 0 | 41 | **FAIL** |
| 8192 | passive | 626 | 81.51% | 296 | 0 | 0 | 21 | **FAIL** |

Every cell missed the accuracy threshold. The closest was one hop at 8,192 bytes, short by 46 hits. Both two-hop and both three-hop cells also missed the 576-hit margin against each baseline. Every scrambled null stayed within the limit.

Base prompts scored 2,964/3,840 and their paired edits scored 2,955/3,840. Both succeeded on 2,779/3,840 pairs. The scorer compares the reference-length prefix of seven greedy bytes with feedback. The copied span itself matched the full target on 5,919 prompts.

Every prompt contains 16 facts, a competing relation from the same source, normalized WikiText-2 test filler and a final question. The first required fact ends 4,000 or 8,000 bytes before the question mark. For overwrite, this first fact is stale and the replacement comes later. Passive pairs alternate one reversed hop and two hops with one or both reversed. The subject owns the relation. In “Lola was selected as a trusted mentor by Opal.” the stored edge runs from Opal to Lola.

### Where errors entered

The detector parsed 7,158/7,680 planted questions exactly and emitted 7,165 queries including distractors. It emitted 114,003 writes in total. Exact planted edges account for 95.00% of these.

| Order | Held-out template | Exact / planted | Recall | Swaps | Window exact |
|---|---|---|---|---|---|
| active | For {x}, {y} now serves as a {r}. | 32,800 / 36,630 | 89.54% | 0 | 34,992 |
| active | The new {r} assigned to {x} is {y}. | 29,858 / 36,680 | 81.40% | 0 | 33,037 |
| active | {x} now counts {y} as a trusted {r}. | 33,731 / 36,538 | 92.32% | 0 | 36,118 |
| reversed | As a {r}, {y} was chosen by {x}. | 3,071 / 3,262 | 94.14% | 0 | 3,262 |
| reversed | {y} is the new {r} picked by {x}. | 3,064 / 3,316 | 92.40% | 0 | 3,241 |
| reversed | {y} now works as a {r} for {x}. | 2,746 / 3,222 | 85.23% | 0 | 3,205 |
| reversed | {y} was selected as a trusted {r} by {x}. | 3,030 / 3,232 | 93.75% | 0 | 3,215 |

Of 14,580 inexact writes, 1,911 received no action, 0 received a query action without a commit, 12,105 failed structural checks after a predicted write, and 564 committed incorrect content. Among structural failures, 7,980 kept one relation and just one operand (1,830 missing subjects and 6,150 missing objects).

The three-word window stored 117,070 edges exactly and parsed 7,680 questions exactly. It missed exactly one operand while keeping one relation on 2,759 writes. The largest drop in exact writes was on “The new … assigned to …”, where NL3 lost 3,179 edges. NL3 also produced 3,955 predicted writes with three entities and one relation. Among non-abstaining decisions on planted writes, “The” received an entity tag 2,677 times and “For” received one 1,549 times.

The 522 inexact questions comprised 436 query actions with extra entities, 76 abstentions, 8 queries without an entity and 2 write actions. The “Could you …” form accounted for 386 misses and the “Do you …” form for 136. The detector assigned an entity role to “Could” 344 times. The [question breakdown](QUESTIONS.csv) groups clauses, while [spurious tags](SPURIOUS.csv) lists individual words.

There were **1,761 wrong answers**. In priority order, 522 lacked an exact query, 144 copied a stale value, and 637, 307 and 151 first lacked a required exact write at hops one, two and three. These groups account for all errors. A missing write at more than one hop counts only at the earliest failed hop.

[Individual predictions](PREDICTIONS.csv) · [Scores by seed](NL_RETRIEVAL.csv) · [Failure counts](FAILURES.csv) · [Role counts](ARITY.csv) · [Template controls](PHRASINGS.csv)

## G5 · What changed with context and features

All entries are correct answers out of 768. The first three columns of scores use equilibrium features. “Bare” and “Both” keep the bidirectional architecture while changing its input to centered embeddings or the concatenation of the two features. Differences are percentage points relative to the named control.

| Bytes | Suite | NL3 | Isolated | Window | Bare | Both | Δ isolated | Δ window | Δ bare | Δ both |
|---|---|---|---|---|---|---|---|---|---|---|
| 4096 | one | 622 | 507 | 714 | 558 | 587 | +14.974 | -11.979 | +8.333 | +4.557 |
| 4096 | two | 553 | 406 | 675 | 477 | 498 | +19.141 | -15.885 | +9.896 | +7.161 |
| 4096 | three | 504 | 324 | 663 | 375 | 376 | +23.438 | -20.703 | +16.797 | +16.667 |
| 4096 | overwrite | 630 | 507 | 728 | 560 | 595 | +16.016 | -12.760 | +9.115 | +4.557 |
| 4096 | passive | 639 | 410 | 749 | 539 | 584 | +29.818 | -14.323 | +13.021 | +7.161 |
| 8192 | one | 646 | 525 | 743 | 578 | 584 | +15.755 | -12.630 | +8.854 | +8.073 |
| 8192 | two | 546 | 436 | 700 | 473 | 491 | +14.323 | -20.052 | +9.505 | +7.161 |
| 8192 | three | 513 | 370 | 662 | 442 | 410 | +18.620 | -19.401 | +9.245 | +13.411 |
| 8192 | overwrite | 640 | 501 | 726 | 570 | 602 | +18.099 | -11.198 | +9.115 | +4.948 |
| 8192 | passive | 626 | 417 | 751 | 543 | 582 | +27.214 | -16.276 | +10.807 | +5.729 |

**Context.** NL3 and the window both succeeded on 5,685 prompts. The window alone succeeded on 1,426, NL3 alone on 234, and neither on 335. NL3 gained at least 10 percentage points over isolated tagging in 6/6 two-hop, three-hop and passive cells. It strictly beat the three-word window in 0/4 two-hop and three-hop cells. The window and isolated heads share a 24-channel projection and a 72 → 128 → 6 network. The latter zeroes both neighbors throughout fitting and inference. Their 16,729 parameters differ from NL3's 21,353, so the comparison also changes capacity and the form of the classifier.

**Features.** NL3 beat the bare-only and combined inputs in all ten cells. Overall it scored 5,919 against 5,115 for bare and 5,309 for both features. Its advantage over the combined input was **+610 hits (+7.943 pp)**. The registered tolerance was −0.5 pp, equivalent to at most 38 fewer hits. This comparison tests held-out performance. It cannot by itself identify memorization as the mechanism.

The window led on each seed. Each entry below counts exact answers out of 2,560.

| Seed | NL3 | Window | Both | Bare | Isolated |
|---|---|---|---|---|---|
| 24017 | 1707 | 2271 | 1613 | 1366 | 1090 |
| 24043 | 1951 | 2430 | 1771 | 1694 | 1519 |
| 24089 | 2261 | 2410 | 1925 | 2055 | 1794 |

**Failed controls**

- At 4,096 bytes, two-hop retrieval scored 553 for NL3 against 675 for the window, 123 hits short of the required difference.
- At 4,096 bytes, three-hop retrieval scored 504 for NL3 against 663 for the window, 160 hits short of the required difference.
- At 4,096 bytes the first-write policy returned the stale answer 636 times, 17 short of the required 653.
- At 8,192 bytes, two-hop retrieval scored 546 for NL3 against 700 for the window, 155 hits short of the required difference.
- At 8,192 bytes, three-hop retrieval scored 513 for NL3 against 662 for the window, 150 hits short of the required difference.
- At 8,192 bytes the first-write policy returned the stale answer 636 times, 17 short of the required 653.

**Overwrite.** The first-write policy must answer correctly on at most 115 prompts and return the stale value on at least 653. Each denominator is 768.

| Bytes | Latest correct | First correct | First stale | Gate |
|---|---|---|---|---|
| 4096 | 630 | 67 (8.72%) | 636 (82.81%) | **FAIL** |
| 8192 | 640 | 74 (9.64%) | 636 (82.81%) | **FAIL** |

In each length group, 132 first-write outputs missed the stale value. At 4,096 bytes, 44 lacked an exact query and the other 88 lacked the original write. At 8,192 bytes those counts were 42 and 90. This control depends on recognizing the stale fact and the question in the first place. [First-write breakdown](FIRST_WRITE.csv)

[Pooled controls](ABLATIONS_POOLED.csv) · [Per-seed controls](ABLATIONS.csv) · [Paired disagreements](PAIRED.csv)

## Frozen cores and byte causality

The six read-only A and C arrays matched the final FP32 digests from ASTRA-28 and ASTRA-30. Each core has 2,240,256 parameters. Only the external router was fitted for retrieval, text evaluation, phase rollouts and serving. Each seed used one C array and one deployed router throughout. All C gradients remained absent and the post-fit core digests were unchanged.

| Seed | A digest prefix | C digest prefix | NL3 digest prefix |
|---|---|---|---|
| 24017 | 41648e3c83819979 | e7d6996298cbc6c9 | 2378b3dc39b24efd |
| 24043 | 3181084ec0615c46 | 27a671cac21e0725 | e611fe592cb2f300 |
| 24089 | ac41f0421be18c5e | 87e97e6316c7ebae | eacd3a4b1695f815 |

The external router has **21,353 FP32 parameters** (85,412 bytes, 0.953% of C). Its projection, affine normalization, bias-free one-layer bidirectional GRU, role classifier and action classifier contribute 8,192 + 64 + 12,288 + 390 + 419. The combined and bare controls have 29,545 and 21,353 parameters. All are below 32,768.

Each byte contributes the final normalized state minus its trailing eight-position mean, including the current byte with zero past. At a period, exclamation point, question mark or line feed, the router takes up to 24 complete ASCII words since the preceding boundary within 96 bytes including the terminator. A word spanning the left edge is excluded. It pools the first seven letters with first-letter weight three and remaining weights one, projects 256 → 32 and applies layer normalization. The two recurrent directions each have 32 channels. The 64 → 6 head predicts other, subject, object and three relations. For two entity predictions the larger subject-minus-object logit wins the subject role. Ties are rejected. Five role counts and four punctuation flags feed a 9 → 32 → 3 action head. Inference has no name list, relation dictionary or sentence matcher.

One subject, one object and one relation permit a write. A query needs one subject, no object and one to three relations, traversed inside out. Operands are limited to seven letters. The 32-slot graph replaces existing keys in place and evicts in insertion order. A hit assigns logit 32 to the copied byte and zero to all others. A miss retains dense logits.

The GRU sees later words only within an already completed clause. Graph changes first affect next-byte logits at its boundary. Each [causal test](CAUSAL.csv) changed every subsequent byte and compared all FP32 logits through the cut for dense and augmented C. **240/240** had equal hash pairs and zero maximum absolute difference in both streams. Of 120 query cuts, 97 had an active copy.

Within each seed, all five fits used the same 4,096 short annotated examples, 1,024 AdamW updates of 128 clauses, learning rate 0.003, decay 0.01 scaled by 256/input width on the projection, and the final iterate. The loss adds word and action cross-entropies and a 0.25-weighted pair ranking term. Training and held-out lists each have 48 names, disjoint from one another and from case-insensitive whole ASCII words in WikiText-2 train. [Preflight tests](test_words.py) cover Bria inside Briar, exact equal-length edits and all 3,840 pairs. These controlled English paraphrases reuse relation nouns and nested question syntax. Generalization to unrestricted prose remains untested.

## G1 · Fresh training comparison

With batch size one and 8,192 bytes, each arm discarded six warm-ups on separate fresh weights and timed 128 updates. Arm order was randomized per seed. All used BF16 computation, FP32 master parameters, AdamW at 0.002, norm clipping at one and the same pinned windows. A used fused causal attention. Selective checkpointing recomputed the normalized scan branch through the output projection and retained feed-forward activations. These separate training runs never supplied evaluation weights.

| Seed | Arm | ms/step | Peak MiB | tok/J | Board W | Wh |
|---|---|---|---|---|---|---|
| 24017 | C-selckpt | 24.621 | 285.370 | 5033.936 | 66.096 | 0.05786 |
| 24017 | A | 32.664 | 347.496 | 3359.096 | 74.662 | 0.08671 |
| 24017 | C | 19.952 | 554.992 | 5785.417 | 70.968 | 0.05035 |
| 24043 | A | 32.731 | 347.496 | 3524.463 | 71.013 | 0.08264 |
| 24043 | C | 19.994 | 554.992 | 6190.821 | 66.183 | 0.04705 |
| 24043 | C-selckpt | 25.231 | 285.370 | 4430.771 | 73.280 | 0.06574 |
| 24089 | C | 20.812 | 554.992 | 6094.431 | 64.587 | 0.04779 |
| 24089 | A | 32.838 | 347.496 | 3317.544 | 75.195 | 0.08780 |
| 24089 | C-selckpt | 24.735 | 285.370 | 4551.493 | 72.765 | 0.06399 |

The maximum absolute difference across 384 paired losses was 0.0. Final FP32 parameter digests matched for 3/3 seeds. [Per-fit measurements](TRAIN.csv) · [Parity](PARITY.csv)

## G3 · Text and phase retention

Each seed used 64 pinned WikiText-2 test windows of 8,192 bytes. Mean negative log likelihood is in nats per byte. The augmented loss must beat A and differ from C by at most 0.005. Every graph override on this test counts against the gate.

| Seed | A | C | NL3 | Δ from C | Overrides | A exact / 256 | NL3 exact / 256 |
|---|---|---|---|---|---|---|---|
| 24017 | 3.288232 | 1.614330 | 1.614330 | 0.000000 | 0 | 0 | 256 |
| 24043 | 3.180230 | 1.615850 | 1.615850 | 0.000000 | 0 | 0 | 256 |
| 24089 | 2.870898 | 1.619835 | 1.619835 | 0.000000 | 0 | 0 | 256 |

Across 1,572,864 positions there were 274 incidental writes, 2 queries, 0 graph hits and **0 overridden bytes**. The phase test rolls out 32 starts and eight odd strides from two supplied bytes at length 4,096. A still-exact prefix contains only values 0 through 31, so no alphabetic operand can exist. The dense trajectory therefore determines exactness for the augmented system. Generation can stop once all rows are wrong. [Text results](WIKITEXT.csv) · [Phase results](PHASE.csv)

## G4 · Captured serving at 8,192 bytes

The measured path starts at the question mark, after 8,191 bytes of prefill. Each captured replay includes 32 cached greedy steps with routing, graph updates, copying and feedback on device. Prefill, capture, state restoration and bulk reference checks are outside timing. Each arm accumulated at least one second of synchronized active replay. Peak live allocation covers capture and replay. The router carries 105,744 extra state bytes per sequence.

Rates below divide pooled tokens by pooled seconds or board joules. Peaks are seed means. Added time is the mean paired difference between NL3 and bare C per batched step. Strict wins require all three metrics to beat A on an individual seed. Batch one is descriptive.

| Batch | tok/s A / C / NL3 | Peak MiB A / C / NL3 | tok/J A / C / NL3 | Added µs | Wins |
|---|---|---|---|---|---|
| 1 | 2,584 / 3,881 / 1,572 | 44.13 / 12.10 / 19.32 | 64.5 / 92.3 / 49.6 | 378.34 | 0/3 |
| 8 | 7,238 / 24,937 / 11,021 | 269.46 / 13.16 / 22.83 | 129.9 / 513.2 / 290.2 | 404.96 | 3/3 |
| 32 | 5,534 / 102,322 / 40,941 | 1041.99 / 16.80 / 34.88 | 76.4 / 1,909.2 / 923.3 | 468.89 | 3/3 |
| 64 | 5,653 / 196,497 / 75,399 | 2072.04 / 21.66 / 50.95 | 73.9 / 3,333.1 / 1,532.6 | 523.11 | 3/3 |
| 128 | 5,918 / 347,268 / 128,343 | 4132.27 / 31.52 / 83.13 | 75.7 / 5,262.6 / 2,419.2 | 628.73 | 3/3 |

Eager, warm and timed streams agreed. The independent bulk pass appended the first 31 generated bytes to each prompt and recomputed all 32 decisions. Over 22,368 positions there were **11 greedy byte, 0 copy byte and 0 action mismatches**. Initial copy spans differed from retrieval on 0 sequences. Separate online probes checked 7,680 positions, including 77 writes, 48 queries and 235 copied bytes, with 0 discrepancies.

**Serving parity failed.** All 11 differences occurred at batch 128 after the answer copy had ended. Seeds 24017, 24043 and 24089 contributed 3, 6 and 2 respectively. The differences were dense predictions, with no copy or graph action on either path at the affected positions. The cached recurrence and parallel scan use different arithmetic orders and batch shapes. The recorded outputs cannot isolate the responsible operation. [Every differing position](SERVING_DIFFERENCES.csv) includes the prompt digest, zero-based step and both paths' actions and bytes.


![Batched serving throughput, peak allocation and energy efficiency](SERVING_NL3.svg)

[Serving rows](DECODE.csv) · [Online probes](ONLINE.csv) · [Incremental latency](OVERHEAD.csv)

## G6 · Measurement limits and reproduction

The 15 completed workers ran sequentially on one 8 GiB laptop GPU. Before each launch, the guard required at least 8 GiB available host memory and less than 50 MiB of device use. The queue paused before retrieval until host memory recovered. The lowest prelaunch reading was 8.189 GiB available. The largest sampled board allocation was 5061.19 MiB, below the 6,656 MiB ceiling. Every worker recorded zero live allocated bytes after cleanup and at most 2 MiB of board use after exit.

Board power was polled at roughly 5 ms intervals plus synchronized endpoints. Trapezoidal integration used monotonic nanoseconds with no idle subtraction. Whole-worker traces total 6.2134 Wh, including setup inside those traces. Energy estimates exclude the host and are subject to sensor smoothing and system activity. Training and serving tokens are bytes. Router fitting counts sampled word tags. Retrieval counts unique prompt bytes across the shared workload. [Worker traces](WORKERS.csv) · [Active intervals](TELEMETRY.csv)

The standard-library [verifier](verify_audit.py) uses integers and decimal arithmetic. It checks the seal, weights, training draws, input pins and receipts, regenerates the prompts, reconstructs events from sparse role pointers, replays graph policies, scores trajectories, integrates power and recomputes the gates. It checks recorded logits by paired digest and maximum difference. This consistency audit cannot independently recreate neural logits or attest the hardware.

The [mutation suite](mutations.py) rejected 3,314 of 3,314 targeted changes with zero survivors. An initial check found duplicate test labels. Adding row identifiers made the labels unique without changing the faults or scientific gates. [Mutation results](MUTATIONS.json) and [execution receipts](R4.json) record the tested faults and execution modes.

From this directory, run `verify_audit.py`, `mutations.py` and `run_r4.py` with an isolated 3.12 interpreter and bytecode output disabled. Verification needs no GPU, network, outside checkpoints or third-party packages. [Checksums](SHA256SUMS) cover the release except the manifest itself, the incoming brief and the live transcript.
