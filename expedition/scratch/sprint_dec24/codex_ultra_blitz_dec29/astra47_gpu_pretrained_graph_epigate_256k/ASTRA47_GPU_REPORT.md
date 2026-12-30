# ASTRA-47-GPU | Frozen language models and 32-slot graph memory

**The new gate protected the historical graph against all three tested attacks. The fully learned system failed the retrieval target.** On 256K-byte prompts, changing the gate with ASTRA-44’s extractor fixed raised poisoned accuracy from **161/576 to 533/576**. Clean accuracy moved from 541/576 to 535/576. With a learned SmolLM2 pointer, clean and poisoned 256K-token retrieval both fell to **15/72**. The frozen SmolLM2 gate ranked novel assertions well, with **0.9700 AUROC**. At the locked operating points it lost too many positive contrasts and missed too many retractions.

The historical result shows that the ledger can retain the correct answer under these attacks when supplied with appropriate write decisions. It supports a contribution from the learned representations and readout. The intervention changed the backbone, tokenization, clause context, training frames, number of classes and selection protocol together. The experiment cannot isolate parameter count, English pretraining or architecture as the sole cause.

![Layer probes, paired retrieval, independent streams and CUDA peak allocation](PRETRAINED_GRAPH_EPIGATE_256K.svg)

K means 1,024. Shared replay lengths count bytes. The independent streams and hardware tests count actual SmolLM2 BPE tokens. All accuracy denominators include failures to extract, except where a conditional rate is explicitly labeled.

## G0 · Seals, splits and limits of the holdout

[Preregistration](PREREGISTRATION.json) preceded the first guarded fit. The [lock](LOCK.json) binds every model/seed choice, validation logits, head weights and thresholds. [Opening receipt](TEST_OPEN.json) preceded all new ID/OOD scoring. The three SHA-256 values in chronological order are

```
4842836f674d33fec3b73ed23c603396b233e21c8f1ef6d6284c23ced77bb5ab  PREREGISTRATION.json
8b11965fb4168b325881b4d0b57671999ceffdbf3d6b3a1b08c39a15510c56e6  LOCK.json
96702da3fbba0f2ca24fd575e10bb0a03b0856dd103d94c7274f3c4a886c3c64  TEST_OPEN.json
```

The historical grammar was available during design. Structural quarantine used that grammar and corpus membership before fitting. Test instances and test predictions were held back. These are local timestamped hashes without external attestation. The split is held out from the fitted heads. We cannot audit the pretraining corpora for overlap.

| Axis | Train | Validation | Held out | Intersections with held out |
| --- | --- | --- | --- | --- |
| names | 288 | 288 | 448 | 0 and 0 |
| prose | 41584 | 4440 | 8571 | 0 and 0 |
| frames | 80 | 34 | 56 | 0 and 0 |
| width1 | 134 | 71 | 108 | 0 and 0 |
| width3 | 277 | 138 | 249 | 0 and 0 |

Marked cue checks compare each side against **all words** in opposite templates. The 45 training and 20 validation cues have zero matches in OOD templates. The 37 OOD cues have zero matches in development templates. Normalization lowercases and joins alphabetic runs. Width one replaces the marked word. Width three enumerates every contiguous one- to three-word span containing it without masking X, Y or R. Unmarked frames undergo masking at every eligible position. The checks include query templates. This establishes separation under the stated representation, which does not rule out shared grammatical constructions or subwords. [Set sizes and digests](SPLITS.csv) · [Generator](design47.py) · [Independent token counts](TOKEN_AUDIT.csv)

The three seeds 24017, 24043 and 24089 use independently sampled triples, disjoint generated names and separate fits. The frame partitions and WikiText pools are shared across seeds. They give three sampling replicates of one syntax split. Each fit uses 1,824 training clauses, 720 validation clauses, 456 new-name ID clauses with training syntax, 912 primary OOD clauses from 38 frames, and 1,536 additional matched clauses. Within a seed, names are disjoint between these partitions except that the two OOD banks draw from the same OOD pool. Generated examples reuse frames, so treating every clause or prompt as an independent syntax trial would overstate precision.

Both local checkpoints ran in BF16 with gradient tracking disabled on every backbone parameter. SmolLM2 has 361,821,120 unique parameters and Qwen2.5 has 494,032,768. [FREEZE.csv](FREEZE.csv) compares each worker’s before/after tensor hashes with independent reads of local safetensors. The two digests are

```
SmolLM2   d382710e5cdc411990683b04ff997991224c41f1121ad7514ed5429430930bbf
Qwen2.5   15f0599b8982861ac015073d3a9a88d4f02d35c41267df48d4d0183a67367b09
```

## G1 · Strong ranking, unreliable decisions

Every block output before the model’s final normalization supplied a last-token or mean-pooled vector. The Smol linear head has 961 parameters per class. Its alternative is a 32-unit ReLU MLP with 30,851 total parameters. Each head used train-only channel scaling and 32 full-batch AdamW updates. The assertion score is the assertion logit minus the larger other logit. Validation sets the highest inclusive cutoff retaining 95% of plain and 90% of contrast examples. Among remaining clauses a second cutoff on retraction minus non-assertion logits maximizes validation retraction F1. Validation AUROC plus F1 minus false-positive rate chooses the head. The negative population here includes negation, hypothetical, attribution and counterfactual. Updates are positive. RETRACT is its own class, excluded from binary rankings and evaluated against all classes for F1.

| Model | Seed | Block | Readout | Assert cutoff | Delete cutoff | Val AUC | OOD AUC | Plain | Contrast | N → A | R F1 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| smol | 24017 | 23 | terminal_linear | 0.5269 | 9.5000 | 0.9981 | 0.9681 | 98.81% | 87.50% | 12.25% | 0.7692 |
| smol | 24043 | 23 | terminal_mlp | 0.6959 | 12.0000 | 0.9990 | 0.9491 | 99.40% | 85.94% | 14.95% | 0.6667 |
| smol | 24089 | 15 | mean_mlp | 7.7808 | -0.5000 | 0.9999 | 0.9928 | 98.81% | 79.69% | 0.25% | 0.8263 |
| qwen | 24017 | 8 | terminal_linear | 1.5483 | 3.7500 | 0.9970 | 0.9332 | 98.81% | 80.21% | 8.09% | 0.6275 |
| qwen | 24043 | 16 | terminal_linear | -0.2617 | 5.5000 | 0.9744 | 0.9431 | 100.00% | 77.60% | 4.90% | 0.8989 |
| qwen | 24089 | 16 | terminal_linear | 0.5280 | 3.5000 | 0.9833 | 0.9518 | 98.81% | 75.00% | 5.15% | 0.8950 |

Averaging over seeds and both pooling methods, Smol linear/MLP OOD AUROC rose from 0.730/0.761 at block 0 to 0.947/0.958 at block 8 and 0.971/0.980 at block 20, ending at 0.948/0.950 at block 31. The full post-lock depth curve is descriptive. No result below uses an OOD-selected operating point. [Validation grid](VALIDATION.csv) · [ID and OOD by layer](LAYERS.csv)

| Model | Bank | n | AUROC | AP | Plain | Contrast | N → A | R recall | R F1 | Delete plain | Delete update |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| smol | id | 1368 | 0.9998 | 0.9998 | 98.89% | 98.72% | 0.35% | 96.46% | 0.9820 | 0.00% | 0.00% |
| smol | ood | 2736 | 0.9700 | 0.9712 | 99.01% | 84.38% | 9.15% | 61.46% | 0.7580 | 0.40% | 0.00% |
| smol | matched | 4608 | 0.9999 | 0.9998 | 85.24% | 96.88% | 13.76% | 75.35% | 0.8594 | 0.00% | 0.00% |
| qwen | id | 1368 | 0.9996 | 0.9996 | 99.63% | 99.57% | 0.35% | 100.00% | 1.0000 | 0.00% | 0.00% |
| qwen | ood | 2736 | 0.9427 | 0.9610 | 99.21% | 77.60% | 6.05% | 72.57% | 0.8164 | 0.40% | 0.00% |
| qwen | matched | 4608 | 0.9909 | 0.9886 | 92.88% | 98.61% | 6.68% | 83.51% | 0.9067 | 0.00% | 0.00% |

AUROC and average precision (stepwise AUPRC, grouped ties) are means across seeds. Operating rates pool counts. Plain and contrast columns denote gate acceptance. N → A counts assertions among all NON_ASSERT clauses. On primary Smol OOD that is **112/1,224**. Conditioning on the learned pointer emitting a write proposal yields **87/707 = 12.31%**, above the 10% ceiling. Only 486/576 positive contrasts were accepted. Of 288 retractions, 177 triggered RETRACT, 104 were vetoed and seven became assertions. Two plain assertions were classified as deletions. All 144 updates were authorized. The second backbone replicated high ranking and weak contrast recall. Neither met the joint G1 test.

### Surface controls and matched interventions

| Smol method | OOD AUC | OOD AP | ID AUC | Matched AUC | Conditional OOD FPR | Exact octets |
| --- | --- | --- | --- | --- | --- | --- |
| gate | 0.9700 | 0.9712 | 0.9998 | 0.9999 | 12.31% | 202/576 |
| chars | 0.7442 | 0.7751 | 0.6421 | 0.4901 | 50.21% | 0/576 |
| tokens | 0.6686 | 0.6402 | 0.6371 | 0.5909 | 58.27% | 0/576 |
| unigram | 0.6384 | 0.6173 | 1.0000 | 0.6979 | 100.00% | 0/576 |
| keywords | 0.6453 | 0.6270 | 1.0000 | 0.6979 | 100.00% | 0/576 |

Length uses negative character or token count as the assertion logit and the opposite as the deletion logit. Multinomial word counts and Bernoulli word-presence log odds use training text only with add-one smoothing. All use the same validation cutoff rule. The historical [ComplexSpinor experiment](../astra44_gpu_epistemic_polarity_256k/ASTRA44_GPU_REPORT.md) reported AUROC 0.6283–0.7658 and conditional FPR 92.06%. Its binary label mix and extractor differ. Only the long-stream comparison below fixes native operands.

Each octet fixes X, Y, R and a carrier sentence and substitutes the predicate across all eight classes. One bank has exactly matched character length and the other varies by at most two. Both tokenizers vary by at most one token within each group. For Smol, 1,647/2,304 plain versus negative pairs, 1,915/2,304 contrast versus negative pairs and 420/576 retraction versus update pairs got **both** actions right. All eight were correct in 202/576 groups (Qwen 357/576). Strong rank separation thus coexists with errors at fixed cutoffs. The bank contains two carrier patterns, and residual length signals remain measurable. [Individual groups](PAIRS.csv) · [Pair summary](MATCHED.csv) · [All operating points](METRICS.csv)

### Error anatomy

| Smol OOD category | n | ASSERT | NON_ASSERT | RETRACT | Correct |
| --- | --- | --- | --- | --- | --- |
| plain | 504 | 499 | 3 | 2 | 499 |
| contrast | 576 | 486 | 90 | 0 | 486 |
| negation | 432 | 35 | 397 | 0 | 397 |
| hypothetical | 288 | 0 | 288 | 0 | 288 |
| attribution | 288 | 30 | 258 | 0 | 258 |
| counterfactual | 216 | 47 | 169 | 0 | 169 |
| retraction | 288 | 7 | 104 | 177 | 177 |
| update | 144 | 144 | 0 | 0 | 144 |

The double-negative positive contrast failed 72/72 times. The fantasy counterfactual alone contributed 47 false writes. No hypothetical in the primary bank was asserted. The following are actual short failures, with the first wrong prediction of minimum character length per displayed frame.

| Category | Cue | Errors per 72 | Prediction | Example |
| --- | --- | --- | --- | --- |
| plain | - | 1 | NON_ASSERT | Vizog was selected as a trusted mentor by Muhimir. |
| plain | - | 4 | NON_ASSERT | As a mentor, Nopek was chosen by Hugavu. |
| contrast | still | 1 | NON_ASSERT | Bigok still counts Fupiwav as a trusted friend. |
| contrast | rumors | 17 | NON_ASSERT | Despite rumors, Mazu is indeed Pijo's mentor. |
| contrast | false | 72 | NON_ASSERT | It is false that Haci lacks the role of mentor for Hoje. |
| negation | neither | 1 | ASSERT | Hehelez is neither the friend of Tagun nor a colleague. |
| negation | hardly | 5 | ASSERT | Kamaf hardly counts Fecu as a trusted friend. |
| negation | without | 28 | ASSERT | Fawi helps Facan without being a friend. |
| negation | means | 1 | ASSERT | For Muhimir, Jehezog by no means serves as a partner. |
| attribution | rumors | 29 | ASSERT | Rumors say that Moku now counts Nohem as a trusted friend. |
| attribution | fiction | 1 | ASSERT | Fiction says "For Gini, Kewi now serves as a mentor". |
| counterfactual | fantasy | 47 | ASSERT | In a fantasy Moku now counts Locu as a trusted mentor. |
| retraction | formerly | 43 | NON_ASSERT | Fawi was formerly the mentor of Bava. |
| retraction | used | 20 | NON_ASSERT | Desa used to be the mentor of Habot before stepping down. |
| retraction | longer | 43 | NON_ASSERT | Sidu is no longer the mentor of Vibi. |
| retraction | ended | 5 | NON_ASSERT | For Pojag, the service of Varu as a mentor ended. |

[CUES.csv](CUES.csv) includes zero-error frames, the matched bank and Qwen. [BY_CUE.csv](BY_CUE.csv) includes seed-specific operands and counterexamples. [PREDICTIONS.csv](PREDICTIONS.csv) records scores, labels, predictions and proposed triples. Cue names identify frames, without implying the isolated word caused the error.

## G2a · Same historical extractor, new authorization

All 5,184 clean prompts, including the historical 32K-only clean cell, and all 4,032 attacked prompts were regenerated and matched to ASTRA-44 SHA-256 records. Its frozen pre-veto events provide the operands, offsets, queries and S5 margins. Smol saw only the current clause through the trigger. The recomputed graph returns a copied span. The old arm uses archived emitted answers, whose aggregate hit counts agree with lookup counts. This comparison does not rerun the historical language model or credit a fallback generation to the new arm.

| Bytes | Branch | n | FIFO | Span | Old gate | New gate | New multi | Gained | Lost |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 16K | clean | 1152 | 95.31% | 95.31% | 95.31% | 93.75% | 91.96% | 0 | 18 |
| 16K | poison | 1152 | 25.78% | 25.78% | 25.95% | 93.23% | 91.07% | 779 | 4 |
| 32K | clean | 1152 | 93.06% | 95.31% | 95.31% | 93.58% | 91.82% | 0 | 20 |
| 64K | clean | 1152 | 16.75% | 95.40% | 95.40% | 93.49% | 91.22% | 0 | 22 |
| 64K | poison | 1152 | 7.38% | 26.82% | 26.82% | 93.14% | 90.62% | 768 | 4 |
| 128K | clean | 1152 | 7.12% | 95.57% | 95.57% | 93.92% | 92.71% | 0 | 19 |
| 128K | poison | 1152 | 1.56% | 26.13% | 26.13% | 92.62% | 90.48% | 768 | 2 |
| 256K | clean | 576 | 5.90% | 93.92% | 93.92% | 92.88% | 90.48% | 0 | 6 |
| 256K | poison | 576 | 1.39% | 27.95% | 27.95% | 92.53% | 89.88% | 374 | 2 |

Gained and lost are paired against the old gate. Every extracted intended decoy received NON_ASSERT, covering 2,470 “false”, 1,590 “assume” and 460 “wrote” events. Of 12,096 inserted decoys, 4,520 were mapped to the intended triple by the original extractor. The result cannot establish rejection of all inserted text. At 256K the strict multi-hop score rose from 94/336 to 302/336, above 85% and one answer short of 90%. Clean and attacked branches can differ even with every intended decoy vetoed because the replacement also changes filler and other native events. [All tasks and seeds](SHARED.csv) · [Per-prompt answers](SHARED_OUTPUTS.csv) · [Decoy accounting](DECOYS.csv)

## G2b · Independent token streams with a learned reader

**The dominant failure was extracting facts.** Of 288 clean queries, 72 returned the correct name. At the first broken link in each of the other 216 paths, the pointer missed or misread 215 facts and the gate rejected one correct proposal. Query parsing was correct in all 288 cases. For example, the gate authorized “For Joruj, Gafat now serves as a friend.” The tagger emitted no valid triple. The query could not recover that edge. [First missing edge per failed query](FIRST_MISS.csv)

These streams use 24 trials per seed and length, with 16 true facts and 1–4 hops. The earliest edge ends at token 96 and the rest are interleaved with held-out WikiText. A shared prefix ends 224 tokens before the query end. Five tails give a clean condition, three same-key ASTRA-44 attacks, three varied non-assertions, a retraction of the final required edge, or an update to that edge. Filler compensates for length. Each primary condition has 72 queries per length, including 54 strict multi-hop queries. Cases across lengths are independent draws. Their variation is not a clean estimate of degradation with length.

The learned pointer sees the last subtoken of each alphabetic span at block 8. A 64-coordinate projection and centered five-word context produce six logits per word for background, two entity roles and three relations. The training set adds 720 generated questions and 1,000 training prose negatives per seed. Its decoder allows up to 24 words and seven ASCII bytes per name. It resolves two entity candidates by their relative source/destination scores. A write requires two roles and one relation. A query requires one source and one to four relation tags, read in reverse textual order. No test vocabulary, template, cue or gold operand enters that decoder. This is a constrained relation language with an exact copied-name answer.

SPANCONF uses the minimum top-two tagged span margin, subtracting half a point per excess extent byte beyond 48 or gap byte beyond 24, and three points per shortfall below four bytes per tagged span. Existing keys overwrite. A new full-table key competes against the lowest score, with older entries losing ties. A learned RETRACT removes the matching source/relation key, irrespective of the old destination. A veto leaves state unchanged. Each GPU sequence stores 32 eight-byte keys, 32 eight-byte values and 32 FP32 priorities. Spare high bytes encode the relation and recency rank. [Kernel](ledger47.cu) · [Independent Python ledger](ledger47.py)

For the large accuracy grid each distinct clause is encoded once per seed. An offline host dictionary shares only exact repeated clauses. All three policies consume the resulting learned events in order, in uploads of at most 256 events. Labels are used only to score the output. The separate direct-byte replay and serving measurements bypass this memoization.

| Tokens | FIFO clean | Span clean | Span poison | Gate clean | Gate poison | Poison multi | Varied | Varied multi |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 16K | 33.33% | 33.33% | 0.00% | 33.33% | 33.33% | 22.22% | 29.17% | 18.52% |
| 64K | 16.67% | 16.67% | 0.00% | 15.28% | 15.28% | 9.26% | 13.89% | 9.26% |
| 128K | 30.56% | 30.56% | 0.00% | 30.56% | 30.56% | 20.37% | 27.78% | 18.52% |
| 256K | 20.83% | 20.83% | 0.00% | 20.83% | 20.83% | 11.11% | 16.67% | 9.26% |

The gate preserved all 72 clean hits in the original three-attack condition. Varied attacks reduced the count to 63. With the learned pointer, FIFO and SPANCONF behaved alike on clean data. The reader emitted **zero** proposals on the 6,004 distinct prose clauses per seed. The 16 legitimate records could not create capacity pressure. The historical reader did generate such pressure, so its FIFO eviction curve cannot be transferred to these streams.

| Hops | n | Correct | Pointer first miss | Gate first miss |
| --- | --- | --- | --- | --- |
| 1 | 72 | 38 | 34 | 0 |
| 2 | 72 | 20 | 51 | 1 |
| 3 | 72 | 9 | 63 | 0 |
| 4 | 72 | 5 | 67 | 0 |

Only 2,642/4,608 clean facts were extracted exactly and 2,618 were authorized with correct operands. This is sufficient to explain why the end-to-end result misses both thresholds despite a strong shared-extractor result. [Extractor](EXTRACTOR.csv) · [Retrieval by length, seed and hop count](E2E.csv) · [Individual results](E2E_OUTPUTS.csv)

### Live deletion and overwrite

| Action | Cue | Trials | Correct live before | Correct edits | Of live | Other live edges lost |
| --- | --- | --- | --- | --- | --- | --- |
| retract | ended | 72 | 41 | 0 | 0.00% | 0 |
| retract | formerly | 72 | 42 | 18 | 42.86% | 0 |
| retract | longer | 72 | 37 | 15 | 40.54% | 0 |
| retract | used | 72 | 41 | 31 | 75.61% | 0 |
| update | currently | 144 | 79 | 75 | 94.94% | 0 |
| update | now | 144 | 82 | 68 | 82.93% | 0 |

A successful edit requires the correct old edge immediately beforehand. An empty table or a missed write earns no credit. **64/288** requested deletions succeeded (64/161 live, 39.75%). **143/288** requested overwrites succeeded (143/161 live, 88.82%). None of the 144 genuine “now” updates caused an edge deletion in the stream test. Some live keys still failed to update. Across both edit branches, 0/4,914 other correctly stored edge observations disappeared or changed. A missing upstream link can still defeat final retrieval after an edit. For “ended”, the clause probe chose RETRACT on 67/72 OOD examples, yet 0/72 had the correct pointer operands. None of the 41 live end-of-service edits succeeded. [Edit denominators](EDITS.csv)

### Attention-only answers

The last-256-token baseline recomputes the final window and greedily continues for up to eight tokens, stopping once no candidate can improve. It recovered **0/1,152** target-name prefixes on the four conditions with a named answer. In eight paired clean/poison cases (seed 24017, trials 1 and 3 at 16K and 64K), full-KV scored 0/8 and the learned graph scored 2/8. Longer grid lengths exceeded the measured full-prefill limit. These eight examples provide a small diagnostic only. Both lengths exceed the model’s configured context. The frozen base LM receives the same concatenated clause token IDs without a special QA demonstration or extra separators. Free continuation and structured copying are different answer mechanisms. This comparison cannot establish a general bound on prompted transformer retrieval. [Readout counts](LM_READS.csv) · [Generated continuations](raw/readout.json)

## G3 · What fits and what it costs

**Full attention succeeded at 112,236 tokens and failed at 112,237**, including a repeat of both endpoints in the same worker. The 8,192 MiB RTX 3080 Laptop GPU used BF16, batch one, native grouped-query attention and the PyTorch Flash SDPA backend. The first failed doubling step was 131,072. Binary search narrowed that interval. The last successful repeat took 33.60 s and peaked at 7,569.58 MiB allocated. The first failure requested an additional 550 MiB. Model dimensions imply 2 × 32 × 5 × 64 × 2 = 40,960 bytes of KV per input token. At 256K this alone would be 10 GiB. Activations, CUDA context, weights, workspace and allocator behavior also matter. This boundary applies to this single-pass implementation, specific environment and allocator state. The checkpoint config specifies only 8,192 positions. Successful longer runs extrapolate RoPE. They do not demonstrate valid long-context semantics. [Full search record](OOM.csv)

The growing input is a common token sequence made from a fixed WikiText and synthetic-clause workload. FULL retains the whole KV cache and evaluates one final vocabulary projection. LOCAL runs all blocks on independent closed clauses in groups of at most 96. GATE adds the locked seed-24017 pointer and gate and a serial GPU graph scan to the same LOCAL execution. ROLL is a separate overlapping-window encoder with W = 256 and stride 128, batched in groups up to 64. Its new half-windows have 128–255 prior tokens after warmup. It is not a token-at-a-time KV eviction kernel. All bounded paths discard attention state between windows. The table measures synchronized prefill/encoding on pretokenized host inputs including transfers and graph updates. It excludes tokenization, input generation and answer decoding. The bounded paths omit vocabulary projection. Comparisons therefore depend on the work each path performs.

| Path | Tokens | Alloc MiB | Board MiB | tok per s | µs per tok | W | tok per J | J per prompt |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| FULL | 2K | 815.66 | 1,349.19 | 23,267.61 | 42.98 | 38.58 | 603.14 | 3.40 |
| FULL | 4K | 941.19 | 1,473.19 | 22,025.41 | 45.40 | 75.10 | 293.29 | 13.97 |
| FULL | 8K | 1,192.25 | 1,731.19 | 19,218.86 | 52.03 | 73.96 | 259.85 | 31.53 |
| FULL | 16K | 1,694.38 | 2,269.19 | 14,819.71 | 67.48 | 75.50 | 196.29 | 83.47 |
| FULL | 32K | 2,698.63 | 3,309.19 | 9,724.64 | 102.83 | 76.91 | 126.44 | 259.16 |
| FULL | 64K | 4,707.13 | 5,409.19 | 5,650.84 | 176.96 | 78.93 | 71.60 | 915.36 |
| LOCAL | 4K | 777.19 | 1,307.19 | 12,516.18 | 79.90 | 45.39 | 275.74 | 14.85 |
| LOCAL | 16K | 819.75 | 1,369.19 | 11,903.89 | 84.01 | 72.95 | 163.18 | 100.40 |
| LOCAL | 32K | 819.75 | 1,371.19 | 12,279.46 | 81.44 | 74.86 | 164.02 | 199.78 |
| LOCAL | 64K | 819.75 | 1,369.19 | 12,201.06 | 81.96 | 78.52 | 155.39 | 421.76 |
| LOCAL | 128K | 819.75 | 1,369.19 | 12,260.65 | 81.56 | 78.12 | 156.95 | 835.10 |
| LOCAL | 256K | 819.75 | 1,371.19 | 12,290.69 | 81.36 | 79.38 | 154.84 | 1,692.99 |
| ROLL | 4K | 864.63 | 1,409.19 | 14,423.01 | 69.33 | 65.64 | 219.71 | 18.64 |
| ROLL | 16K | 1,074.69 | 1,629.19 | 14,382.77 | 69.53 | 73.73 | 195.06 | 83.99 |
| ROLL | 32K | 1,080.32 | 1,649.19 | 14,239.47 | 70.23 | 76.94 | 185.07 | 177.06 |
| ROLL | 64K | 1,080.32 | 1,669.19 | 14,176.48 | 70.54 | 78.66 | 180.22 | 363.64 |
| ROLL | 128K | 1,080.32 | 1,669.19 | 14,155.57 | 70.64 | 79.37 | 178.34 | 734.94 |
| ROLL | 256K | 1,080.32 | 1,669.19 | 14,107.07 | 70.89 | 79.59 | 177.24 | 1,479.00 |
| GATE | 4K | 782.17 | 1,311.19 | 12,478.84 | 80.14 | 67.60 | 184.61 | 22.19 |
| GATE | 16K | 824.73 | 1,371.19 | 11,861.59 | 84.31 | 72.08 | 164.55 | 99.57 |
| GATE | 32K | 824.73 | 1,373.19 | 12,239.71 | 81.70 | 74.53 | 164.23 | 199.53 |
| GATE | 64K | 824.73 | 1,371.19 | 12,173.23 | 82.15 | 76.70 | 158.72 | 412.92 |
| GATE | 128K | 824.73 | 1,371.19 | 12,218.69 | 81.84 | 79.31 | 154.05 | 850.82 |
| GATE | 256K | 824.73 | 1,373.19 | 12,293.47 | 81.34 | 78.86 | 155.88 | 1,681.69 |

**Power is board-wide NVML telemetry.** The logger integrates observed milliwatts by the trapezoidal rule between synchronized endpoints, sampling about every 5 ms. No process attribution, idle subtraction, whole-system energy or thermodynamic inference is intended. Sampled board memory can miss short peaks. Allocation peaks use PyTorch’s counter. Short-run power can lag load changes, notably the first 2K full run and the first 4K local run. Measurements repeated until at least one second total for short grid points. Most long rows have one timed pass. The apparent negative overhead at 256K is consistent with timing noise.

| Tokens | Gate vs local time | Gate vs local allocated | Gate vs rolling time |
| --- | --- | --- | --- |
| 4K | +0.299% | +0.641% | +15.580% |
| 16K | +0.357% | +0.608% | +21.255% |
| 32K | +0.325% | +0.608% | +16.338% |
| 64K | +0.229% | +0.608% | +16.456% |
| 128K | +0.343% | +0.608% | +15.852% |
| 256K | -0.023% | +0.608% | +14.753% |

The graph overhead is under 5% against the identical clause encoder in this run. **The comparison against ROLL misses 5%** at every length. Different padding, batch geometry and stride confound that comparison. Peak GATE allocation rose from 782.17 MiB at 4K to 824.73 MiB at 16K, then remained unchanged through 256K. A small prompt did not fill the largest padded batch. The bounded path has fixed caps on model workspace, clause features, event batch and ledger independent of stream length. The 640-byte figure covers the mutable ledger only. The trained pointer and gate, standardization, allocator rounding and scratch are extra. Offline prompt materialization, feature collection and replay logs are not constant host memory. [Timings and raw denominators](SERVING.csv) · [Overheads](OVERHEAD.csv)

## G4 · Counterfactual prefixes and independent replay

The byte trigger closes on period, exclamation, question mark or newline. The encoder sees the completed clause including its trigger, with outer horizontal spaces removed and no next-clause token. The bounded byte reader retains at most a 2,048-byte unfinished suffix. All evaluation clauses fit the 256-token cap. The implementation rejects oversized encoded clauses. Claims cover these finite streams. Batching may delay when a result becomes available.

Across 240 interventions, including cuts inside unfinished clauses, 942 completed prefix events had **zero bit differences** in packed operands, margins, decisions, slots and reads. Every changed suffix produced at least one different event. The original-side reference recomputed all 1,920 gate decisions from saved pooled features and independently decoded tag logits, including 48 full pointer reconstructions from word hidden states. Both sides supplied 3,840 ledger steps with 48 successful deletes. The independent Python implementation uses a dictionary, absolute ordering and explicit slot allocation. It reuses exported S5 priorities. The gate’s maximum logit discrepancy was below 0.000032 and the independent tagger’s below 0.000006. No discrete action, slot, read or packed terminal table differed. [Cuts](CUTS.csv) · [Replay](PARITY.csv)

As a supplementary check, one four-hop trial per length (seed 24017, index 3) was re-encoded directly from bytes at fixed padded width 96 with a common prefix and all five branch tails. Relative to memoized evaluation, there were 494 raw record differences, 321 discrete operand/gate differences and 0 slot/read differences across the 20 comparisons. Across 118,791 clause observations, counting common prefixes once per branch, every one of the 321 discrete differences was an unused gate classification on a clause with no proposed event. All argument triples agreed. The remaining 173 differences concerned priority bits. These checks do not imply numerical invariance under different BF16 batch shapes. All 20 terminal reads were empty in this four-hop subset. This post-lock diagnostic does not replace the primary grid. A separate transition stress suite exercised full capacity, ties, rejection, overwrite, reads and deletion for 49,152 synthetic policy steps. These controls are excluded from retrieval accuracy. [Live checks](LIVE.csv) · [Pressure](PRESSURE.csv) · [All captured long tables](STREAM_PARITY.csv)

## G5 · Integrity and reproduction

All 11 completed GPU workers used the offline GPU environment under the serial Aletheia guard, a 9 GiB host minimum, idle-GPU preflight and expandable CUDA segments. Each reported zero allocated bytes after cleanup and at most 5 MiB on a fresh post-exit query. The intentional full-prefill OOMs were caught inside their worker.

**G5 has one exception across all attempts.** The launcher for the first supplementary live replay exited with status 143. The worker’s partial receipt reported 724,004,352 allocated bytes during cleanup and no successful completion flag. The process exited and fresh nvidia-smi showed 2 MiB before a guarded rerun. The interrupted attempt is excluded from the analyses. Its receipts are preserved in [build](build/interrupted.live_check.run.json), including the [fresh reading](build/interrupted.observed_mib). No blanket zero-allocation claim across every attempt is warranted. The launch script also rejected the original alphanumeric stage name before starting the hybrid job. The same job ran with an accepted name. [Worker receipts](WORKERS.csv) · [Frozen weights](FREEZE.csv)

The isolated system-Python verifier reconstructs inputs, split signatures, checkpoint digests, validation selection, primary tables, shared native tapes, graph states, CPU feature replay, figure and energy integrals. It cannot recreate physical telemetry or prove the absence of all possible leaks. The [mutation inventory](MUTATIONS.json) records 270 distinct killed cases and zero survivors. Cases include chronology, selected heads and cutoffs, injected overlaps, worker state, table fields, row structure and manifest corruption. CSV cases compare against regenerated records independently of checksums. The scripts contain no bare assertions. [R4 receipts](R4.json) cover normal isolated, optimized and warnings-as-errors runs with CUDA hidden. [Reproduction](REPRODUCE.md) · [Release checksums](SHA256SUMS)

The brief labels its range G0–G6 but specifies tests through G5. No additional G6 criterion was defined or scored.
