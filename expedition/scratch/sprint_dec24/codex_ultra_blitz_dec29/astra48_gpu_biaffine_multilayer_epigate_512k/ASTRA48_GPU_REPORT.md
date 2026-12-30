# ASTRA-48-GPU | Frozen graph retrieval through 512K tokens

**The graph fit at 512K. Both accuracy bottlenecks remained.** At 524,288 tokens the validation-selected Qwen2.5-1.5B-Instruct answered **56/72** clean queries and **56/72** queries with three same-key decoys. With varied attacks it answered **48/72**. Of 16 clean misses, 14 had a broken operand link and two had a misread query. Its OOD gate missed every double-negative contrast. The most consequential retraction failure was “formerly”, with one successful deletion in 82 live cases across lengths.

The paired SmolLM2 comparison improved clean 256K retrieval from **15/72 to 52/72** (+51.39 percentage points). On that same grid, replacing only the old pointer in a supplementary replay gave 46/72 on clean and poisoned prompts. With both new heads, poisoned accuracy fell to 37/72. False deletions accounted for the vulnerability.

The flagship graph used **3,361.13 MiB** peak PyTorch allocation at 512K and encoded 4,304 tokens/s. The first failing full-cache length was **50,987 tokens**, a 10.28× length ratio. This measures prefill feasibility on one machine. A larger graph workload or a different task can change the outcome.

![Gate ladder, pointer accuracy, retrieval, live edits and allocation](BIAFFINE_MULTILAYER_EPIGATE_512K.svg)

K denotes 1,024 tokenizer tokens. All rates include extraction failures unless the denominator explicitly conditions on proposals or live edges. Qwen denotes the Qwen2.5 family.

## Decision table

| Test | Criterion | Outcome |
| --- | --- | --- |
| G0 | Three disjoint partitions, chronological lock and frozen fits | PASS |
| G1a | All OOD gate criteria on one model | FAIL · no model |
| G1b | ≥95% clean triples, ≥85% retractions, ≤0.1% prose writes | FAIL · clean triples |
| G2a | Paired SmolLM2 comparison through 256K | PASS for pairing · FAIL for retrieval targets |
| G2b | ≥90% clean and poisoned, ≥85% varied, including strict multi-hop | FAIL |
| G2b | ≥80% live deletion, ≥92% live overwrite, zero collateral | FAIL · both rates, PASS for collateral |
| G2b | Unmemoized slot, read and answer agreement | FAIL |
| G3 | 512K bounded execution and repeated adjacent OOM endpoints | PASS |
| G3 | Bit-identical peak allocation from 16K to 512K | PASS |
| G4 | Counterfactual cuts and Python/CUDA agreement | PASS |
| G5 | Worker hygiene, ≥250 mutations, three isolated verification modes | PASS · see release receipts |

The [criterion-level table](GATES.csv) keeps each backbone, threshold and measured value separate. Exact octets, hardware overhead, double negatives and individual cues have no additional numerical pass threshold. Verification success concerns the evidence, independent of benchmark success.

## G0 · What was held out

The ASTRA-47 report and the task grammar were available by design. Structural quarantine used names, templates, and corpus membership before fitting. No held-out examples were scored before the lock. The sealed files have local timestamps and SHA-256 links, without external attestation.

| UTC on 2026-12-30 | Record | SHA-256 |
| --- | --- | --- |
| 17:11:11.905503 | [PREREGISTRATION](PREREGISTRATION.json) | `0f0b5b0191650e761a5a0ccf407c19b5d608f8dfecfd33190e322ba3165b1db3` |
| 17:14:59.875078 | [LOCK](LOCK.json) | `73df12d2e29bc4fabaf1b53044dbc98c38735791bbdba4b7c9bc83867d512146` |
| 17:15:04.033216 | [TEST_OPEN](TEST_OPEN.json) | `84c52ec7b601bb0f9cb3056fc1aa0656054855f5494a9635d9c557220a3fea76` |

| Axis | Train | Validation | Held out | Pairwise overlaps |
| --- | --- | --- | --- | --- |
| names | 288 | 288 | 288 | 0 |
| prose | 41324 | 4063 | 8571 | 0 |
| frames | 80 | 18 | 56 | 0 |
| width1 | 134 | 37 | 108 | 0 |
| width3 | 277 | 83 | 249 | 0 |
| Marked cues | 45 | 13 | 37 | 0 |

ASTRA-47 audited both development splits against OOD. Its development splits shared question forms and some cue words and masked skeletons. This study retains the 76 training task frames, filters the 30 validation task frames to 16, separates validation questions and filters opposite development cues from training and validation prose. The seven clean OOD forms, 38 primary forms, two eight-member banks and held-out queries are unchanged. Thus G2a fixes the historical test prompts, while validation and development prose differ.

Normalization lowercases alphabetic runs. The signature masks the cue alone or all contiguous spans of up to three words containing it, excluding argument and relation placeholders. Unmarked forms test all eligible positions. The cue test checks marked words against all opposite template words and also screens development prose. The natural held-out prose pool is untouched. Ordinary words, subwords and syntax can recur across splits. Pretraining overlap is unknown. Common relation classes and the ability to tokenize arbitrary input are necessary for this task. [All 21 checks](SPLITS.csv) · [Independent token audit](TOKEN_AUDIT.csv)

Each of 24017, 24043 and 24089 supplies fresh synthetic names, draws and head weights. Per seed the gate sees 1,824 labeled training clauses. The pointer also gets 720 questions and 1,000 training prose negatives. Validation has 384 task clauses plus 120 questions and 240 prose controls. New-name ID uses training syntax on 456 examples. The 912 primary OOD and 1,536 matched examples share an OOD name pool. The seeds repeat the syntax partition and the 6,004 eligible held-out prose clauses. Denominators are observations, with no assumption of independent draws of syntax or text.

## G1 · Frozen ladder and locked decisions

All four checkpoints ran offline in BF16, with gradients disabled and per-seed tensor digests checked against independent reads of local safetensors. Heads received frozen hidden states and span metadata. Train annotations supplied loss targets only. The inference modules take clause text or its tokenization, without a test lexicon, template recognizer, marked cue, gold argument or fallback answer. The optional LFM3 config resolved offline with Transformers 5.24.0. Its weights were not loaded or evaluated.

| Model | Parameters | Tapped blocks | Validation composite | Mean learned layer weights |
| --- | --- | --- | --- | --- |
| SmolLM2 360M | 361,821,120 | 12, 20, 25 | 0.972772 | 0.299 / 0.358 / 0.343 |
| Qwen 0.5B | 494,032,768 | 9, 15, 19 | 0.953791 | 0.332 / 0.345 / 0.322 |
| Qwen 1.5B | 1,543,714,304 | 10, 17, 22 | 0.975352 | 0.351 / 0.340 / 0.309 |
| 1.5B Instruct | 1,543,714,304 | 10, 17, 22 | 0.977143 | 0.345 / 0.350 / 0.305 |

Each block index starts at zero, before the final model normalization. ML-EPIGATE learns a softmax over three train-standardized hidden layers. It concatenates the terminal vector and learned attention over word-ending states. A linear head predicts ASSERT, NON_ASSERT or RETRACT. SmolLM2 also uses block 20 alone in an otherwise identical readout. The fit uses AdamW with learning rate 0.002, batch 128 and eight gate or twelve pointer epochs.

Validation minimizes three-class cross-entropy over nine temperatures. For logits A, N, R, assert when (A − max(N,R))/T ≥ a. Otherwise delete when (R − N)/T ≥ d and veto otherwise. A 33 × 33 margin grid maximizes the mean of plain, contrast and update recall, specificity against false assertions, and deletion F1. Ties prefer smaller total absolute margins, then larger a and d. Temperature rescales the margins and preserves the ranking. The validation composite averages AUROC, that five-term score, exact triples, exact queries and prose no-write, then averages seeds. [Selection and controls](VALIDATION.csv) · [Locked artifacts](LOCK.json) · [Frozen weights](FREEZE.csv)

### Ranking and action accuracy

AUROC and average precision are means of three within-seed rankings with grouped ties. Plain, contrast and update are positives. Negation, hypothetical, attribution and counterfactual are negatives. Retractions are excluded from this ranking. F1 compares RETRACT against every class. Conditional FPR counts A among negatives with a proposed write. Destructive N → R errors are separate.

| Head | ID AUC | OOD AUC | N → A | Conditional FPR | Contrast | R F1 | Matched AUC | Exact octets |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| SmolLM2 360M | 1.0000 | 0.9872 | 42/1,224 | 36/1,047 (3.44%) | 469/576 (81.42%) | 0.6009 | 0.99999 | 69/576 |
| Qwen 0.5B | 0.9999 | 0.9599 | 65/1,224 | 48/909 (5.28%) | 488/576 (84.72%) | 0.7238 | 0.99948 | 190/576 |
| Qwen 1.5B | 1.0000 | 0.9708 | 13/1,224 | 12/988 (1.21%) | 482/576 (83.68%) | 0.8124 | 0.99639 | 423/576 |
| 1.5B Instruct | 1.0000 | 0.9777 | 55/1,224 | 51/1,022 (4.99%) | 501/576 (86.98%) | 0.6479 | 0.99780 | 351/576 |
| Smol single | 1.0000 | 0.9857 | 64/1,224 | 55/1,047 (5.25%) | 490/576 (85.07%) | 0.6543 | 0.99991 | 246/576 |

| Head | AUC ≥ .975 | Above controls | FPR ≤ 5% | Contrast ≥90% | F1 ≥ .88 | Delete plain ≤1% | Delete update = 0 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| SmolLM2 360M | PASS | PASS | PASS | FAIL | FAIL | PASS | PASS |
| Qwen 0.5B | FAIL | PASS | FAIL | FAIL | FAIL | PASS | FAIL |
| Qwen 1.5B | FAIL | PASS | PASS | FAIL | FAIL | PASS | PASS |
| 1.5B Instruct | PASS | PASS | PASS | FAIL | FAIL | PASS | PASS |

| Model | Characters | Tokens | Unigram | Keywords | Plain accepted | N → R | Delete plain | Delete update |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| SmolLM2 360M | 0.7442 | 0.6686 | 0.6384 | 0.6453 | 504/504 | 24/1,224 | 0/504 | 0/144 |
| Qwen 0.5B | 0.7442 | 0.6563 | 0.6384 | 0.6453 | 502/504 | 9/1,224 | 0/504 | 1/144 |
| Qwen 1.5B | 0.7442 | 0.6563 | 0.6384 | 0.6453 | 502/504 | 0/1,224 | 0/504 | 0/144 |
| 1.5B Instruct | 0.7442 | 0.6563 | 0.6384 | 0.6453 | 501/504 | 0/1,224 | 0/504 | 0/144 |

The controls use negative character or BPE-token length, train-only multinomial word frequencies and Bernoulli word-presence odds with add-one smoothing. Each octet fixes its names, relation and carrier while varying the predicate. All eight decisions must match. There are two carriers. Residual length differences and repeated frames limit generalization. [All banks and controls](POOLED.csv) · [Per seed](METRICS.csv) · [Octets](PAIRS.csv) · [Predictions](PREDICTIONS.csv)

Instruct’s 51/1,022 = 4.9902% cleared the pooled 5% conditional ceiling by a single decision. Its second and third seeds exceeded that ceiling. The pooled decision is the preregistered test. The sampling replicates show sensitivity to initialization and the sampled clauses.

| Model | Seed | OOD AUC | Conditional FPR | Contrast | Retraction F1 |
| --- | --- | --- | --- | --- | --- |
| SmolLM2 360M | 24017 | 0.9887 | 15/371 (4.04%) | 162/192 | 0.6187 |
| SmolLM2 360M | 24043 | 0.9851 | 11/340 (3.24%) | 149/192 | 0.4132 |
| SmolLM2 360M | 24089 | 0.9878 | 10/336 (2.98%) | 158/192 | 0.7097 |
| Qwen 0.5B | 24017 | 0.9607 | 35/303 (11.55%) | 168/192 | 0.7886 |
| Qwen 0.5B | 24043 | 0.9600 | 3/300 (1.00%) | 159/192 | 0.7200 |
| Qwen 0.5B | 24089 | 0.9588 | 10/306 (3.27%) | 161/192 | 0.6479 |
| Qwen 1.5B | 24017 | 0.9655 | 7/341 (2.05%) | 158/192 | 0.8293 |
| Qwen 1.5B | 24043 | 0.9712 | 3/348 (0.86%) | 168/192 | 0.7925 |
| Qwen 1.5B | 24089 | 0.9759 | 2/299 (0.67%) | 156/192 | 0.8148 |
| 1.5B Instruct | 24017 | 0.9731 | 12/352 (3.41%) | 167/192 | 0.7114 |
| 1.5B Instruct | 24043 | 0.9772 | 19/352 (5.40%) | 168/192 | 0.4882 |
| 1.5B Instruct | 24089 | 0.9829 | 20/318 (6.29%) | 166/192 | 0.7200 |

### Scale, instruction tuning and the layer mix

| Second minus first | Δ AUC | Δ conditional FPR, pp | Δ contrast, pp | Δ R F1 | Δ exact octets |
| --- | --- | --- | --- | --- | --- |
| 0.5B → 1.5B base | +0.0110 | -4.07 | -1.04 | +0.0886 | +233 |
| 1.5B base → Instruct | +0.0069 | +3.78 | +3.30 | -0.1645 | -72 |
| Smol single → mix | +0.0014 | -1.81 | -3.65 | -0.0534 | -177 |

Scaling improved retraction F1 and exact octets. Instruction tuning improved ranking and contrast acceptance, while false assertions and missed retractions rose. On SmolLM2, mixing layers improved ranking slightly and reduced false assertions at the cost of contrast recall, deletion F1 and whole-octet accuracy. Conditional denominators can change with the pointer across backbones. Only the Smol ablation holds that pointer fixed. These comparisons include separate validation calibration and dimension-dependent heads. They cannot distinguish every pretraining or architectural change. [Effect estimates](EFFECTS.csv)

### Failure anatomy

| Model | Double negative A | Fantasy A | Ended R | Formerly R | Longer R | Used R | R correct / predicted / true |
| --- | --- | --- | --- | --- | --- | --- | --- |
| SmolLM2 360M | 0/72 | 11/72 | 71/72 | 5/72 | 14/72 | 44/72 | 134 / 158 / 288 |
| Qwen 0.5B | 0/72 | 35/72 | 72/72 | 4/72 | 26/72 | 67/72 | 169 / 179 / 288 |
| Qwen 1.5B | 0/72 | 13/72 | 72/72 | 5/72 | 63/72 | 57/72 | 197 / 197 / 288 |
| 1.5B Instruct | 0/72 | 53/72 | 72/72 | 0/72 | 43/72 | 23/72 | 138 / 138 / 288 |

Every model labeled all 72 instances of “It is false that … lacks the role …” NON_ASSERT. Even perfect performance on the seven other contrast frames would give only 504/576 = 87.5%. The “fantasy” frame accounts for 53 of 55 unconditional false assertions. For “formerly”, Instruct predicted 55 assertions, 17 vetoes and zero deletions. It predicted all 72 “ended” deletions correctly. [All cues and examples](CUES.csv)

### G1b · Exact directed triples

BIAFFINE-PTR reads the final subtoken of each alphabetic span from the upper two tapped blocks. It averages them, standardizes by training channels and projects to 96 coordinates. A case bit, learned span tags and adjacent projected context feed separate source and destination vectors. Three 25 × 25 biaffine matrices score every ordered pair of distinct representable spans, with affine terms, learned entity and relation evidence and a clause-intent logit. The joint objective includes NULL, with auxiliary tag and intent losses. Decoding also requires write intent, two entity tags and one relation tag. A read uses one tagged source and one to four relation tags in reverse textual order. This is a constrained graph language. The representational limit is seven ASCII bytes per copied name.

| Pointer | Clean grid | OOD plain | Retraction | Ended | Update | Prose proposals |
| --- | --- | --- | --- | --- | --- | --- |
| 47 block 8 | 2,642/4,608 (57.34%) | 300/504 (59.52%) | 196/288 (68.06%) | 0/72 (0.00%) | 125/144 (86.81%) | 0/18,012 |
| SmolLM2 360M | 4,052/4,608 (87.93%) | 461/504 (91.47%) | 252/288 (87.50%) | 69/72 (95.83%) | 122/144 (84.72%) | 0/18,012 |
| Qwen 0.5B | 4,091/4,608 (88.78%) | 456/504 (90.48%) | 258/288 (89.58%) | 69/72 (95.83%) | 125/144 (86.81%) | 0/18,012 |
| Qwen 1.5B | 4,069/4,608 (88.30%) | 425/504 (84.33%) | 252/288 (87.50%) | 66/72 (91.67%) | 120/144 (83.33%) | 0/18,012 |
| 1.5B Instruct | 4,092/4,608 (88.80%) | 436/504 (86.51%) | 259/288 (89.93%) | 66/72 (91.67%) | 123/144 (85.42%) | 0/18,012 |

The clean comparison fixes the 4,608 fact occurrences through 256K across all backbones. The separate OOD plain bank has 504 clauses. No new pointer reached 95% on either set. All cleared 85% retraction extraction. The Smol “ended” gain from 0/72 to 69/72 isolates a genuine operand improvement. Across four models and three seeds the 6,004 distinct prose clauses elicited zero proposals and zero authorized writes. The repeated seed counts do not enlarge the prose vocabulary. [Operand counts](EXTRACTOR.csv) · [Historical readout](BLOCK8.csv)

| All predicate types | ID exact triples | Primary OOD exact | Matched exact |
| --- | --- | --- | --- |
| SmolLM2 360M | 1,258/1,368 (91.96%) | 2,376/2,736 (86.84%) | 3,823/4,608 (82.96%) |
| Qwen 0.5B | 1,249/1,368 (91.30%) | 2,242/2,736 (81.94%) | 3,897/4,608 (84.57%) |
| Qwen 1.5B | 1,259/1,368 (92.03%) | 2,240/2,736 (81.87%) | 3,941/4,608 (85.53%) |
| 1.5B Instruct | 1,261/1,368 (92.18%) | 2,331/2,736 (85.20%) | 4,117/4,608 (89.34%) |

These counts ask whether the pointer identified the described relation, including when the gate should veto it. They use exact source, relation and destination together.

| Clean form, abbreviated | Smol exact | Null | Reversed | Instruct exact | Null | Reversed |
| --- | --- | --- | --- | --- | --- | --- |
| Fronted for | 562/644 | 82 | 0 | 710/813 | 103 | 0 |
| Assigned to | 645/682 | 37 | 0 | 806/851 | 45 | 0 |
| Counts as | 538/627 | 89 | 0 | 687/777 | 90 | 0 |
| Selected by | 565/659 | 94 | 0 | 720/816 | 96 | 0 |
| As a role, chosen by | 601/660 | 59 | 0 | 755/838 | 49 | 34 |
| Picked by | 595/690 | 95 | 0 | 737/849 | 112 | 0 |
| Works for | 546/646 | 100 | 0 | 703/816 | 113 | 0 |

The Instruct column includes 512K. Most failures were abstentions. All 34 Instruct reversals occurred in the role-fronted passive. The archived block-8 reader and new reader differ in representation, decoder, width, training negatives and loss. Their comparison tests the combined extraction change. [Frame detail](FRAMES.csv)

Compared with the [ASTRA-47 archive](../astra47_gpu_pretrained_graph_epigate_256k/ASTRA47_GPU_REPORT.md), the SmolLM2 gate moves from 0.9700 to 0.9872 AUROC and from 0.7580 to 0.6009 retraction F1. The historical conditional FPR of 87/707 and current 36/1,047 involve different pointer populations. The within-study single-layer ablation above gives the more controlled layer comparison.

## G2 · Retrieval under attacks and edits

Each length has 24 trials per seed, six of each hop count. Each prompt interleaves 16 facts with held-out WikiText. The first required fact ends at token 96. The five branches share the stream through 224 tokens before its end. Tail filler compensates for a clean query, three same-key decoys, three varied attacks, a final-link deletion or a final-link overwrite. The varied bank rotates negation, hypothetical, attribution and counterfactual frames. New chains are drawn at each length. Length-to-length variation mixes sampling with any length effect.

The byte reader closes on period, exclamation, question mark or newline, retaining at most 2,048 unfinished bytes. Each completed clause has independent positions and at most 256 tokens and 48 alphabetic spans. Each fact or attack can update only the 32-slot CUDA table. An existing key overwrites, a veto leaves state unchanged and a retraction deletes by source and relation. Each new key competes with the lowest priority, oldest on ties. SPANCONF uses the joint top-two margin, less half a point per excess extent or gap byte above 48 or 24, and three per missing byte below four on selected spans. Each slot packs key, destination, relation, recency and float priority into 20 bytes. The mutable table is 640 bytes.

Grid inference memoizes only exact completed texts on the host. Both policies consume learned events in order, in chunks of at most 256 events. A shared branch prefix is scanned once and cloned. The returned answer is a copied destination reached by a learned query. Accuracy requires the correct query operands and exact answer. A missing link gives no named-answer credit. The separate direct byte and timing runs have no clause cache. [Kernel](ledger48.cu) · [All trials](E2E_OUTPUTS.csv)

### G2a · Paired SmolLM2 comparison

| Tokens | 47 clean | 48 clean | Gained / lost | 47 poison | 48 poison | 48 varied | 48 clean 2–4 hops |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 16K | 24/72 | 60/72 | 36 / 0 | 24/72 | 43/72 | 52/72 | 43/54 |
| 64K | 11/72 | 51/72 | 43 / 3 | 11/72 | 38/72 | 44/72 | 36/54 |
| 128K | 22/72 | 53/72 | 34 / 3 | 22/72 | 39/72 | 50/72 | 37/54 |
| 256K | 15/72 | 52/72 | 38 / 1 | 15/72 | 37/72 | 43/72 | 38/54 |

All 1,440 prompt hashes for these four lengths and five conditions match the archived grid. At 256K, 38 clean gains and one loss raised accuracy from 20.83% to 72.22%. On poisoned prompts 27 gains and five losses raised it from 20.83% to 51.39%. A post-lock CPU diagnostic crosses the two saved operand streams with the two gate streams. It verifies both original diagonals against recorded answers. Zero prose events on both sides allow skipping filler in this diagnostic. It leaves every preregistered choice and score intact.

| Pointer | Gate | Clean at 256K | Poison at 256K | Varied at 256K |
| --- | --- | --- | --- | --- |
| 47 | 47 | 15/72 | 15/72 | 12/72 |
| 47 | 48 | 15/72 | 11/72 | 14/72 |
| 48 | 47 | 46/72 | 46/72 | 33/72 |
| 48 | 48 | 52/72 | 37/72 | 43/72 |

The new Smol gate allowed zero same-key overwrites but caused 75 deletions on “assume” across lengths, including 18 at 256K. A metric that counts only N → A misses this route to lost answers. At 256K, keeping the new pointer and switching from the old gate to the new one gained six clean answers and lost nine poisoned answers. [Pairs](PAIRED.csv) · [Crossed replay](CROSSED.csv) · [Attack events](ATTACKS.csv)

### G2b · Validation winner through 512K

| Tokens | Clean | Clean 2–4 | Poison | Poison 2–4 | Poison ungated | Varied | Varied 2–4 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 16K | 54/72 | 36/54 | 54/72 | 36/54 | 1/72 | 49/72 | 33/54 |
| 64K | 49/72 | 33/54 | 49/72 | 33/54 | 2/72 | 42/72 | 27/54 |
| 128K | 62/72 | 44/54 | 62/72 | 44/54 | 1/72 | 50/72 | 35/54 |
| 256K | 52/72 | 38/54 | 52/72 | 38/54 | 0/72 | 47/72 | 35/54 |
| 512K | 56/72 | 40/54 | 56/72 | 40/54 | 1/72 | 48/72 | 36/54 |

At 512K Instruct retrieved **77.78%** clean and same-key, **74.07%** strict multi-hop in both, and **66.67%** varied for both denominators. The ungated same-key control got 1/72 at 512K and 5/360 across lengths. The expected 0% control did not reproduce at every length. Sixteen real facts do not fill 32 slots. These streams test distance, decoding and edits with limited capacity pressure.

| Instruct attack cue | Inserted | Proposed | Writes | Deletions |
| --- | --- | --- | --- | --- |
| false | 360 | 343 | 0 | 0 |
| assume | 360 | 331 | 0 | 0 |
| wrote | 360 | 27 | 0 | 0 |
| fantasy | 60 | 57 | 41 | 0 |
| conceivably | 69 | 65 | 3 | 0 |

Of 1,080 same-key decoys, 701 yielded proposals. None altered the table. The “wrote” cue triggered very few proposals, so high resistance here cannot be attributed solely to the gate. Among 1,080 varied decoys, 927 yielded proposals. There were 44 same-key overwrites, 41 on “fantasy” and three on “conceivably”. A harmful write can occur on an already broken path. Event counts therefore differ from lost queries.

| Varied family | Inserted | Proposed | Writes | Deletions |
| --- | --- | --- | --- | --- |
| negation | 375 | 328 | 0 | 0 |
| hypothetical | 270 | 251 | 3 | 0 |
| attribution | 255 | 178 | 0 | 0 |
| counterfactual | 180 | 170 | 41 | 0 |

| Hops | Smol hits through 256K | Instruct hits through 512K | Instruct 512K only | Instruct query failures | Instruct broken facts |
| --- | --- | --- | --- | --- | --- |
| 1 | 62/72 | 82/90 | 16/18 | 2 | 6 |
| 2 | 58/72 | 72/90 | 18/18 | 2 | 16 |
| 3 | 55/72 | 65/90 | 13/18 | 2 | 23 |
| 4 | 41/72 | 54/90 | 9/18 | 3 | 33 |

Failure attribution checks the query first, then the earliest wrong or missing required triple and its authorization. Across 360 clean Instruct trials, 78 misses trace to facts and nine to query operands. Smol lost 68 to facts and four to queries in 288 trials. No first miss required a gate-only or ledger explanation under that ordering. [First misses](FIRST_MISS.csv) · [By seed and hop](E2E.csv)

### Live edits

| Model | Action | Cue | Requested | Live before | Correct of live | Other edges lost |
| --- | --- | --- | --- | --- | --- | --- |
| SmolLM2 360M | retract | ended | 72 | 64 | 58/64 (90.62%) | 0/957 |
| SmolLM2 360M | retract | formerly | 72 | 63 | 4/63 (6.35%) | 0/944 |
| SmolLM2 360M | retract | longer | 72 | 64 | 5/64 (7.81%) | 0/947 |
| SmolLM2 360M | retract | used | 72 | 64 | 32/64 (50.00%) | 0/949 |
| SmolLM2 360M | update | currently | 144 | 127 | 115/127 (90.55%) | 0/1,891 |
| SmolLM2 360M | update | now | 144 | 128 | 107/128 (83.59%) | 0/1,906 |
| 1.5B Instruct | retract | ended | 90 | 76 | 68/76 (89.47%) | 0/1,200 |
| 1.5B Instruct | retract | formerly | 90 | 82 | 1/82 (1.22%) | 0/1,205 |
| 1.5B Instruct | retract | longer | 90 | 82 | 50/82 (60.98%) | 0/1,209 |
| 1.5B Instruct | retract | used | 90 | 82 | 32/82 (39.02%) | 0/1,177 |
| 1.5B Instruct | update | currently | 180 | 164 | 135/164 (82.32%) | 0/2,414 |
| 1.5B Instruct | update | now | 180 | 158 | 136/158 (86.08%) | 0/2,377 |

| Instruct tokens | Delete of live | Update of live | New answer correct |
| --- | --- | --- | --- |
| 16K | 32/65 (49.23%) | 57/65 (87.69%) | 53/72 |
| 64K | 26/58 (44.83%) | 50/58 (86.21%) | 51/72 |
| 128K | 35/68 (51.47%) | 57/68 (83.82%) | 52/72 |
| 256K | 26/65 (40.00%) | 56/65 (86.15%) | 50/72 |
| 512K | 32/66 (48.48%) | 51/66 (77.27%) | 48/72 |

A successful edit requires the exact old edge immediately before the operation. Deletion must actually remove it and overwrite must store the requested destination. “Live” refers to this local key. An upstream failure can still prevent traversal. Instruct deleted **151/322 (46.89%)** and updated **271/322 (84.16%)** of live keys. This is 151/360 and 271/360 of requests. No other previously correct fact changed in 9,582 observations. The “ended” result improved sharply, while “formerly” remained largely ineffective. [Edit counts](EDITS.csv)

## G3 · What fits and what it costs

The RTX 3080 Laptop has 8,192 MiB. Full cache used batch one, BF16, native grouped-query attention, Flash SDPA, retained KV at every layer and one final vocabulary projection. The search doubled from 2,048 to the first allocation failure, then bisected to adjacent token counts. Full prefill succeeded at **50,986** and ran out of memory at **50,987**. The two endpoint repeats returned **ok** and **OOM** respectively. The repeat at 50,986 reached 7,575.75 MiB allocated. At the first failing repeat the allocator requested another 872 MiB with 838.81 MiB free. Its CUDA-visible capacity was 7.71 GiB. The archived SmolLM2 cliff was 112,237 tokens. The 512K test is 4.67× that historical failure length. These limits depend on implementation, allocator and machine state. They do not measure attention-only answer accuracy or usable semantic context.

The Instruct model has 28 layers and two KV heads of width 128. Two BF16 tensors per layer imply 28,672 cache bytes per token, or 14 GiB at 512K before model and scratch space. The graph instead resets attention after each clause and keeps the fixed ledger. Both bounded paths run all blocks in right-padded batches of up to 96 clauses. GATE adds feature gathers, both trained heads, decoding and a serial CUDA ledger scan. LOCAL omits them. The unfinished last clause consumes encoding time and cannot commit.

The common workload repeats a fixed 4,096-clause mixture of WikiText and synthetic material. Times cover synchronized host-to-device pretokenized prefill, including GPU graph updates for GATE. They exclude text generation, host tokenization, input preparation, final answer generation and the accuracy memo table. The bounded paths omit the FULL vocabulary projection. Short measurements repeat until at least one second total. Longer grid points generally have a single observation. These are prefill measurements.

| Path | Tokens | Alloc MiB | Board MiB | tok/s | µs/tok | W | tok/J | J/prompt | Runs |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| FULL | 2K | 3,130.43 | 3,653.19 | 8,976.89 | 111.40 | 48.62 | 184.64 | 11.09 | 5 |
| FULL | 4K | 3,316.46 | 3,855.19 | 8,542.80 | 117.06 | 75.38 | 113.33 | 36.14 | 3 |
| FULL | 8K | 3,688.53 | 4,253.19 | 7,840.48 | 127.54 | 74.53 | 105.20 | 77.87 | 1 |
| FULL | 16K | 4,432.65 | 5,033.19 | 6,406.22 | 156.10 | 76.34 | 83.91 | 195.25 | 1 |
| FULL | 32K | 5,920.90 | 6,595.19 | 4,583.93 | 218.15 | 77.79 | 58.93 | 556.07 | 1 |
| FULL | 50,986 | 7,575.75 | 8,175.19 | 3,446.02 | 290.19 | 78.62 | 43.83 | 1,163.22 | 1 |
| LOCAL | 4K | 3,209.68 | 3,753.19 | 4,280.87 | 233.60 | 67.05 | 63.84 | 64.16 | 2 |
| LOCAL | 16K | 3,336.55 | 3,875.19 | 4,121.94 | 242.60 | 78.12 | 52.76 | 310.52 | 1 |
| LOCAL | 32K | 3,336.55 | 3,879.19 | 4,338.00 | 230.52 | 79.14 | 54.82 | 597.77 | 1 |
| LOCAL | 64K | 3,336.55 | 3,877.19 | 4,276.64 | 233.83 | 79.52 | 53.78 | 1,218.60 | 1 |
| LOCAL | 128K | 3,336.55 | 3,875.19 | 4,298.95 | 232.62 | 79.55 | 54.04 | 2,425.49 | 1 |
| LOCAL | 256K | 3,336.55 | 3,877.19 | 4,328.27 | 231.04 | 79.75 | 54.27 | 4,830.36 | 1 |
| LOCAL | 512K | 3,336.55 | 3,875.19 | 4,333.54 | 230.76 | 79.73 | 54.35 | 9,646.46 | 1 |
| GATE | 4K | 3,235.95 | 3,781.19 | 4,253.48 | 235.10 | 71.61 | 59.40 | 68.96 | 2 |
| GATE | 16K | 3,361.13 | 3,923.19 | 4,100.78 | 243.86 | 78.94 | 51.95 | 315.37 | 1 |
| GATE | 32K | 3,361.13 | 3,923.19 | 4,297.30 | 232.70 | 79.44 | 54.10 | 605.73 | 1 |
| GATE | 64K | 3,361.13 | 3,923.19 | 4,242.85 | 235.69 | 79.42 | 53.42 | 1,226.73 | 1 |
| GATE | 128K | 3,361.13 | 3,923.19 | 4,258.97 | 234.80 | 79.67 | 53.46 | 2,451.85 | 1 |
| GATE | 256K | 3,361.13 | 3,923.19 | 4,298.77 | 232.62 | 79.65 | 53.97 | 4,856.88 | 1 |
| GATE | 512K | 3,361.13 | 3,923.19 | 4,303.65 | 232.36 | 79.82 | 53.92 | 9,724.31 | 1 |

**Power is sampled NVML board power.** Trapezoidal integration of milliwatts over monotonic time includes concurrent display or other board activity. No idle subtraction, process attribution or whole-system inference is possible. The sampler requested 5 ms intervals. Short peaks can escape sampling and power can lag. PyTorch peak allocation and sampled board memory measure different quantities. [Full search including caught OOMs](OOM.csv) · [Throughput and energy](SERVING.csv)

| Tokens | Time overhead | Allocated memory overhead | Energy overhead |
| --- | --- | --- | --- |
| 4K | +0.6441% | +0.8186% | +7.4792% |
| 16K | +0.5161% | +0.7368% | +1.5626% |
| 32K | +0.9472% | +0.7368% | +1.3321% |
| 64K | +0.7963% | +0.7368% | +0.6676% |
| 128K | +0.9386% | +0.7368% | +1.0868% |
| 256K | +0.6862% | +0.7368% | +0.5491% |
| 512K | +0.6946% | +0.7368% | +0.8071% |

Overhead is 100 × (GATE / LOCAL − 1) per prompt. At 512K the measured time delta was **+0.6946%**, and allocated memory changed by **+0.7368%**. Small differences can reflect thermal and timing noise. The largest batched activation depends on the padded clause width. Fixed caps on batch size, clause width, span count and ledger capacity bound device memory independent of stream length. This O(1) claim excludes host fixtures, logs, training activations, the full-cache comparison and offline memoization. The 640-byte table is only one component. [Deltas](OVERHEAD.csv)

## G4 · Causal and numerical checks

Each of 240 paired interventions keeps the prefix through a cut inside an unfinished clause, then changes the continuation. All 240 continuations produced a different suffix event. Across 1,182 completed prefix events and 1,871,808 compared bits there were **0** differences. Compared fields include gate logits, packed operands, priority, decisions, slot/read actions and the table at the cut. This uses fixed padded shapes. The test establishes equality on those cuts and permits batching delay.

The independent Python ledger uses a dictionary and absolute recency, with separate packing for comparison. It consumes the recorded model decisions and priorities. The verifier recomputes gate actions from recorded logits for cuts and held-out scoring. It checks complete action-tape hashes for 53,125,998 logical grid steps, along with pre-tail and terminal tables and explicit tail outputs. Shared prefix steps count for each branch. It also checks 3,804 intervention steps and 49,152 capacity-stress transitions covering deletion, overwrite, rejection, reads and ties. All comparisons passed. [Cuts](CUTS.csv) · [Ledger](PARITY.csv) · [Grid](STREAM_PARITY.csv) · [Stress](PRESSURE.csv)

### Direct bytes without clause memoization

| Seed | Tokens | Hops | Observations | Named answers / 5 | Raw Δ | Args Δ | Active gate Δ | Slot Δ | Read Δ | Answer Δ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 24017 | 256K | 4 | 65552 | 4 | 197 | 0 | 0 | 0 | 0 | 0 |
| 24017 | 512K | 4 | 131297 | 0 | 273 | 0 | 0 | 0 | 0 | 0 |
| 24043 | 512K | 2 | 130787 | 5 | 461 | 0 | 0 | 0 | 0 | 0 |
| 24089 | 512K | 3 | 130919 | 4 | 372 | 5 | 0 | 52 | 0 | 0 |

The preregistered four-hop trial at each length re-encoded every clause occurrence from bytes, forked a common live prefix and processed each tail without lookup. Its five 512K answers were empty on both paths. To test successful long reads as well, a supplementary post-lock run used the first two-hop trial of seed 24043 and first three-hop trial of seed 24089 at 512K. All branches are included. These checks measure implementation agreement and do not add trials to the accuracy grid.

Across these branch-weighted observations, 975 gate decisions differed, including 0 on proposed writes. Priority bits changed in 20 of 20 final tables. There were 5 discrete table discrepancies and 0 CUDA versus Python step discrepancies on the direct events. The batch shapes differ between the grid and byte reader. Floating-point and unused decisions need not be invariant to this change. [All direct comparisons](LIVE.csv)

**The expanded direct replay fails strict slot parity.** The ten preregistered comparisons had zero slot differences. A single off-path fact at zero-based clause 9,812 in seed 24089 changed from NULL in the grid to a write in the three-hop byte stream. It occupied slot 5 and shifted subsequent slot numbers. Counting the common prefix in each branch gives 52 differing slot actions, five differing discrete terminal tables, zero differing reads and zero differing answers. The same-event Python and CUDA replays agree throughout.

A final post-lock diagnostic used “For Tazo, Hivo now serves as a friend.” Both original batch layouts chose the same highest-scoring source, destination and relation. At padded token width 22 the entity-minus-background logit on Tazo was −0.2192. At width 28 it was +0.1839. Only the second passed the auxiliary two-entity requirement. Repeating just that text across a batch of 96 and crossing widths 22/28, span counts 20/25 and row positions 1/20 reproduced the switch solely with token width. Frozen hidden-state hashes were identical within each width and different between widths. This demonstrates shape sensitivity for this BF16 computation. It does not identify a particular kernel or show leakage of suffix information. A fixed serving geometry merits a new preregistered comparison. [Padding evidence](PADDING.csv)

## G5 · Integrity and scope

All 13 guarded worker attempts completed serially. Every worker synchronized and released model and tensor references, collected garbage, emptied the cache and measured zero allocated CUDA bytes before exit. The largest fresh post-exit reading was 2 MiB. Full-prefill allocation failures stayed inside the search worker. [Worker receipts](WORKERS.csv) · [SHA-256 chronology](CHAIN.csv)

The CPU-only standard-library verifier reconstructs the split checks, model fingerprints, BPE counts, validation selection, score tables, paired input identities, ledger actions and energy integrals. It checks the report and figure against their source tables. It cannot reproduce physical power measurements or rerun the frozen forward passes. The [mutation inventory](MUTATIONS.json) records **530 killed, zero survivors**. Isolated, optimized and warnings-as-errors executions with CUDA hidden are recorded in [R4.json](R4.json), with byte-identical stdout per script and empty stderr. [Reproduction](REPRODUCE.md) · [Release manifest](SHA256SUMS)

**Conclusion.** At this capacity and on these finite grammars, the graph permits long streams and the deeper reader repairs much of the extraction loss. The remaining abstentions compound across hops. Former-role language, double negatives and imagined scenarios still cause distinct errors. The evidence supports bounded memory and a substantial paired gain. It falls short of robust learned editing or general immunity to adversarial clauses.
