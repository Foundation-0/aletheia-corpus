# ASTRA-52-GPU · Sparse prompt gating through 524,288 tokens

**The locked cascade missed the accuracy targets.** Prompting alone recovered 72/72 double negatives on Qwen2.5-1.5B-Instruct. It also authorized 72/72 “fantasy” counterfactuals. Validation favored a hybrid that recovered 0/72 double negatives. A GELU probe improved retraction F1 over the linear baseline, but also scored 0/72 on double negatives.

At 512K, the hybrid answered **54/72 clean**, **54/72 poisoned** and **44/72 varied-attack** trials correctly. Peak PyTorch allocation was **3,212.19 MiB** across the length ladder. A 512K prefill ran at **5,612.1 tok/s**. Time changed by **+4.19%** and board energy by **+4.44%** versus LOCAL.

![Results for the Instruct model, with gate errors, exact extraction, retrieval, and memory](SPARSE_PROMPT_EPIGATE_512K.svg)

## Decisions

The primary model is the locked Instruct hybrid. A group passes only if all its criteria pass. K denotes 1,024 input tokens. [Every criterion, value and threshold](GATES.csv) · [Verification instructions](REPRODUCE.md)

| Gate | Decision | Test | Observed |
| --- | ---: | ---: | ---: |
| G0 | **PASS** | Split and prompt quarantine, ordered seals, frozen offline weights | 0 split intersections, 0 prompt hits, 2 verified checkpoints |
| G1a | **FAIL** | OOD epistemic gate | AUROC 0.98352, conditional FPR 6.27%, contrast 87.15%, R F1 0.7745 |
| G1b | **FAIL** | Exact directed triples | Clean 89.67%, plain 90.28%, retraction 88.19%, prose 0/6,004 |
| G2a | **FAIL** | Retrieval and live edits | 512K hits 54/72, 54/72, 44/72. Worst live deletion 58.46%, overwrite 73.13%. Collateral 0 |
| G2b | **PASS** | Unmemoized byte replay | 0 slot, 0 read and 0 answer differences across 35 branches |
| G3 | **PASS** | Constant peak ≤3,550 MiB and both overheads <5% | 3,212.19 MiB, +4.19% time, +4.44% energy |
| G4 | **PASS** | Causality and independent ledger replay | 0 prefix-bit differences, 0 ledger or gate discrepancies |
| G5 | **FAIL** | CPU verification, mutations, R4 and hygiene | 851 killed, 0 survivors, 0 crashes, 3 modes per script, ≤2 MiB idle, WEIGHTS=0, 1 interrupted teardown |

**G2 overall — FAIL.** The live thresholds apply separately at each length. The brief pairs 85% with 61/72 for varied attacks. Since 61/72 is 84.72%, the registered percentage requires 62/72. The result falls below both counts.

## Quarantine and selection

The three seeds are 24017, 24043 and 24089. The local [split audit](SPLITS.csv) is byte-identical to ASTRA-48. All 21 pairwise checks are clear for names, normalized prose, frames, width-1 and width-3 masked skeletons, and marked cues against opposite vocabularies in both directions. The marked cue sets contain 45, 13 and 37 words. The training and validation partition logic necessarily references held-out structural exclusion sets. No held-out scores entered selection.

| Local seal | Unix nanoseconds | SHA-256 |
| --- | ---: | ---: |
| PREREGISTRATION | 1798652890484402074 | `d8eb36ec2928506d…` |
| LOCK | 1798653174469621887 | `bb07fcd53bf83cff…` |
| TEST_OPEN | 1798653184033813822 | `bd27a10c39b5ba7e…` |

The full digests are in [CHAIN.csv](CHAIN.csv). The [registration](PREREGISTRATION.json) pins the three prompts and the direction prompt. A mechanical screen removed collisions in drafts before any scoring. [PROMPT_AUDIT.csv](PROMPT_AUDIT.csv) checks lowercase alphabetic words in the literal templates, including delimiters and placeholders, all 37 marked cues, the additional forbidden words in the brief, and all 56 normalized task and query frames with variable slots. The inserted sentence and predicted endpoints are data and are excluded from the template audit. These are local seals without an external timestamp authority.

| Frozen checkpoint | Revision | model.safetensors SHA-256 |
| --- | ---: | ---: |
| instruct | `989aa7980e4c…` | `dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee` |
| base | `8faed761d45a…` | `a961db72e75d52b18e6b0c9d379e51a26973b233385e0e127fdda7d648aec796` |

Each model has 1,543,714,304 BF16 parameters, all frozen. Workers used local files with HF_HUB_OFFLINE=1. File digests and before/after tensor hashes match, including all six fits. [Fingerprints](FREEZE.csv) · [Worker receipts](WORKERS.csv) · [Standard-library BPE replay](TOKEN_AUDIT.csv)

### Validation choices

Each training seed supplied 1,824 task clauses, 720 queries and 1,000 prose clauses. Validation supplied 384 task clauses, 120 queries and 240 prose clauses. The two bare-clause probes used the same terminal and last-subtoken hidden states from blocks 10, 17 and 22, indexed from zero. Both learn a softmax layer mix and attention pool. BASELINE-LINEAR uses the ASTRA-48 linear class readout. NONLINEAR-MLP replaces that readout with a 128-unit GELU layer and a three-way output. The term “linear” describes the readout. The pooling itself is learned and input-dependent.

The prompt wraps one sentence in the same chat delimiters on both checkpoints. The encoder runs all 28 blocks and final normalization. Three rows of the existing tied output embedding yield next-token log probabilities conditional on A, N and R. The common vocabulary normalizer cancels in logit differences. No new language model or trainable prompt parameters are loaded. Each arm calibrates temperature T and two thresholds a and d on validation only. A is selected if (A − max(N,R))/T ≥ a. Otherwise R requires (R − N)/T ≥ d, with N as the default.

Temperature minimizes validation cross-entropy. The threshold grid maximizes the mean of plain, contrast and update recall, one minus negative FPR, and retraction F1. The selection score averages that mean and AUROC across the three seeds. Instruct chooses the shared prompt for a controlled checkpoint comparison. The hybrid adds w times the bare linear logits to the prompt scores and recalibrates. The grid includes zero, which wins ties. [Validation records](VALIDATION.csv) · [Locked choices](LOCK.json)

| Checkpoint | P1 | P2 | P3 | Selected w | Hybrid score |
| --- | ---: | ---: | ---: | ---: | ---: |
| instruct | 0.88095 | 0.87358 | 0.86217 | 2 | 0.99873 |
| base | 0.55118 | 0.65642 | 0.50204 | 2 | 0.99819 |

P1 won on Instruct. P2 scored higher on base validation, so the fixed-P1 comparison measures instruction tuning under a shared prompt. Only P1 was evaluated on held-out sentences. The literal user message follows.

```text
Classify the speaker's commitment regarding the central relationship.
A = valid at present
R = valid in the past and since discontinued
N = insufficient evidence for either conclusion
Consider the meaning of the entire sentence. Choose A, R or N.
Sentence: {clause}
```

## G1a · Controlled gate ablation

Each checkpoint and arm sees the same 2,736 OOD task sentences. The 1,368 in-distribution examples and 4,608 matched sentences are tabulated separately. The gate-only experiment includes task sentences the pointer misses. In serving, only proposed triples invoke the prompt. Conditional FPR counts A decisions among negatives for which that checkpoint proposed a write. AUROC ranks A versus N using A − max(N,R), omits true R and averages the three seed AUROCs. Other rates pool counts.

| Model | Gate | AUROC | Conditional FPR | Contrast A | R hits | R F1 | Plain → R /504 | Update → R /144 | N → R /1,224 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| instruct | BASELINE-LINEAR | 0.97761 | 51/1,052 (4.85%) | 501/576 (86.98%) | 140/288 | 0.6542 | 0 | 0 | 0 |
| instruct | NONLINEAR-MLP | 0.97915 | 33/1,052 (3.14%) | 503/576 (87.33%) | 206/288 | 0.8340 | 0 | 0 | 0 |
| instruct | PROMPT-EPIGATE | 0.92457 | 543/1,052 (51.62%) | 568/576 (98.61%) | 222/288 | 0.7668 | 0 | 0 | 64 |
| instruct | HYBRID-CASCADE | 0.98352 | 66/1,052 (6.27%) | 502/576 (87.15%) | 182/288 | 0.7745 | 0 | 0 | 0 |
| base | BASELINE-LINEAR | 0.97085 | 12/1,062 (1.13%) | 480/576 (83.33%) | 197/288 | 0.8124 | 0 | 0 | 0 |
| base | NONLINEAR-MLP | 0.97475 | 6/1,062 (0.56%) | 485/576 (84.20%) | 216/288 | 0.8571 | 0 | 0 | 0 |
| base | PROMPT-EPIGATE | 0.51769 | 1,061/1,062 (99.91%) | 576/576 (100.00%) | 0/288 | 0.0000 | 0 | 0 | 0 |
| base | HYBRID-CASCADE | 0.97112 | 13/1,062 (1.22%) | 482/576 (83.68%) | 194/288 | 0.8050 | 0 | 0 | 0 |

The locked arm beats all four surface AUROCs but misses 0.985, 3% conditional FPR, 92% contrast recall and 0.90 retraction F1. It meets the deletion bounds of ≤1% plain, zero update and ≤1% N → R. Its retraction precision is 100.00% and recall is 63.19%. [All metrics](POOLED.csv) · [By seed](METRICS.csv) · [Per-sentence calls](PREDICTIONS.csv)

| Checkpoint | Characters | Tokens | Train unigram | Train Bernoulli keywords |
| --- | ---: | ---: | ---: | ---: |
| instruct | 0.74420 | 0.65632 | 0.63841 | 0.64533 |
| base | 0.74420 | 0.65632 | 0.63841 | 0.64533 |

### Failure anatomy

The first six count columns each cover 72 examples. Double negatives should produce A. A fantasy scored A is an error. The four temporal columns count R. An exact octet requires all eight gate decisions correct for a matched group sharing its two names and relation.

| Model | Gate | Double A ↑ | Fantasy A ↓ | Ended R | Formerly R | Longer R | Used R | R F1 | Exact octets /576 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| instruct | BASELINE-LINEAR | 0 | 52 | 72 | 0 | 44 | 24 | 0.6542 | 347 |
| instruct | NONLINEAR-MLP | 0 | 34 | 72 | 20 | 62 | 52 | 0.8340 | 398 |
| instruct | PROMPT-EPIGATE | 72 | 72 | 72 | 53 | 71 | 26 | 0.7668 | 1 |
| instruct | HYBRID-CASCADE | 0 | 69 | 72 | 6 | 58 | 46 | 0.7745 | 282 |
| base | BASELINE-LINEAR | 0 | 13 | 72 | 5 | 62 | 58 | 0.8124 | 422 |
| base | NONLINEAR-MLP | 0 | 5 | 72 | 23 | 52 | 69 | 0.8571 | 306 |
| base | PROMPT-EPIGATE | 72 | 72 | 0 | 0 | 0 | 0 | 0.0000 | 0 |
| base | HYBRID-CASCADE | 0 | 14 | 72 | 4 | 62 | 56 | 0.8050 | 387 |

### What changed with prompting

The two OOD frames containing “false” give a useful post-lock diagnostic. One negates an ordinary assignment. The other negates “lacks”. They use different syntax and independently drawn entities. Their margin separation is evidence specific to these frames. A general XOR mechanism would require controlled minimal pairs and more templates.

| Instruct gate | Double A /72 | Single A /72 | Single N /72 | Mean two-frame AUROC |
| --- | ---: | ---: | ---: | ---: |
| BASELINE-LINEAR | 0 | 0 | 72 | 0.74306 |
| NONLINEAR-MLP | 0 | 0 | 72 | 0.93287 |
| PROMPT-EPIGATE | 72 | 4 | 68 | 0.99769 |
| HYBRID-CASCADE | 0 | 0 | 72 | 0.95833 |

For Instruct P1, taking the largest option score directly gave 19/72 double-negative assertions, 68/72 fantasy errors and 72/72 “formerly” retractions. Validation chose T = 1.5, a = −2.5 and d = −1.75 for all three seeds. The relaxed A threshold raised double-negative hits to 72/72 while raising overall false assertions from 98/1,224 to 641/1,224. The hybrid retained strong ranking on the two “false” frames, yet its decision rule authorized none of the double negatives. Ranking and the operating threshold tell different parts of the story.

With the shared P1 prompt, instruction tuning changed OOD AUROC by +0.40688. For the bare linear readout the change was +0.00675. The base checkpoint emitted A on 1,223/1,224 negatives under P1, so its 72/72 double-negative score provides little evidence of polarity reasoning. The GELU readout had the best Instruct retraction F1 and octet count of these four arms. It still missed every double negative. [Scope](SCOPE.csv) · [Uncalibrated diagnostic](UNCALIBRATED.csv) · [Matched groups](PAIRS.csv) · [Cue counts](CUES.csv) · [Paired changes](DISAGREEMENTS.csv)

### Historical linear baseline

The linear estimator and all six validation logit arrays reproduce ASTRA-48 exactly. The fixed test batches change some BF16 results. The following archived figures use the original pointer mask. The controlled ablation above uses fresh same-input features and the new mask. This explains the change from 53 to 52 Instruct fantasy errors.

| ASTRA-48 | AUROC | Conditional FPR | Double A | Fantasy A | Ended R | Formerly R | Longer R | Used R | R F1 | Exact octets | Changed OOD decisions /2,736 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| instruct | 0.97772 | 4.99% | 0 | 53 | 72 | 0 | 43 | 23 | 0.6479 | 351 | 8 |
| base | 0.97084 | 1.21% | 0 | 13 | 72 | 5 | 63 | 57 | 0.8124 | 423 | 5 |

[Original calls](ARCHIVE_LINEAR.csv) · [Same-bank score and decision comparison](LINEAR_REPLAY.csv)

## G1b · Where extraction loses facts

For each alphabetic span, SPAN-PTR concatenates the first subtoken, the mean over every covered subtoken, and the final subtoken, each pooled across blocks 17 and 22. Standardized features project to 96 channels plus a case bit. A five-word context and learned relation attention feed source and destination projections and three 25 × 25 biaffine matrices. Training uses joint triple versus NULL, tag, intent and role losses. The task supplies span supervision only during training. No template or cue dictionary participates in inference.

PROMPT-DIR-CHECK presents the proposed relation in both orders to the tied head. The unthresholded ablation swaps when B outranks A. On validation, SPAN-PTR scored 1,073/1,152. Unconditional checking fell to 836. Thresholds from 2 through 8 tied the original, so the registered tie-break disabled swapping in the deployed hybrid. [Direction selection](DIRECTION_VALIDATION.csv)

| Bank | SPAN-PTR (locked) | No proposal | Reversed | Other error | Swaps | SPAN-PTR + PROMPT-DIR-CHECK |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Clean grid through 256K | 4,132/4,608 (89.67%) | 470 | 6 | 0 | 4 | 4,136/4,608 (89.76%) |
| 512K only | 1,033/1,152 (89.67%) | 116 | 3 | 0 | 1 | 1,034/1,152 (89.76%) |
| All lengths | 5,165/5,760 (89.67%) | 586 | 9 | 0 | 5 | 5,170/5,760 (89.76%) |
| OOD plain | 455/504 (90.28%) | 49 | 0 | 0 | 0 | 455/504 (90.28%) |
| All retractions | 254/288 (88.19%) | 34 | 0 | 0 | 65 | 189/288 (65.62%) |
| Ended | 67/72 (93.06%) | 5 | 0 | 0 | 16 | 51/72 (70.83%) |
| Formerly | 61/72 (84.72%) | 11 | 0 | 0 | 0 | 61/72 (84.72%) |
| Longer | 61/72 (84.72%) | 11 | 0 | 0 | 47 | 14/72 (19.44%) |
| Used | 65/72 (90.28%) | 7 | 0 | 0 | 2 | 63/72 (87.50%) |
| Update | 118/144 (81.94%) | 26 | 0 | 0 | 0 | 118/144 (81.94%) |

Both methods proposed **0/18,012** prose writes across seeds, covering **0/6,004** distinct clauses. The historical clean denominator counts 3 seeds × 4 lengths × 24 trials × 16 facts. SPAN-PTR improves 4,092/4,608 to 4,132/4,608 (+0.87 percentage points). Even perfect swaps could reach only 4,138/4,608. On retractions the check reversed 65 correct proposals. Across all 5,760 clean facts, 586 proposals were absent and nine had reversed directions. The hybrid withheld only four of the 5,165 exact proposals. The registered floors are 95% clean, 95% plain and 92% retraction. [Exact counts](EXTRACTOR.csv) · [Frame breakdown](FRAMES.csv) · [All clean writes](FLOW.csv)

## G2 · Retrieval and live edits

A clause ends on a period, question mark, exclamation mark or newline. Positions reset at each boundary. The 32-slot, 640-byte ledger stores a source and relation key, destination, recency rank and confidence. An A writes or overwrites. An R removes the key. An N leaves it untouched. Queries follow up to four predicted relations and copy the retrieved name. This is bounded graph retrieval with clause-local attention. It does not provide one 512K attention window.

Each cell has 72 trials. Each trial contains 16 facts and one query. The poison tail inserts three same-key decoys. The varied tail rotates three attacks across the negative frames. A hit requires exact query operands and the target answer. Strict multi-hop additionally requires every intended link to be correct in the final table. Each subset has 54 two- to four-hop trials.

| Tokens | Clean | Poisoned | Varied | Strict clean | Strict poison | Strict varied |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 16K | 55/72 (76.39%) | 55/72 (76.39%) | 47/72 (65.28%) | 37/54 | 37/54 | 32/54 |
| 64K | 55/72 (76.39%) | 55/72 (76.39%) | 46/72 (63.89%) | 38/54 | 38/54 | 31/54 |
| 128K | 59/72 (81.94%) | 59/72 (81.94%) | 48/72 (66.67%) | 42/54 | 42/54 | 34/54 |
| 256K | 53/72 (73.61%) | 53/72 (73.61%) | 45/72 (62.50%) | 40/54 | 40/54 | 34/54 |
| 512K | 54/72 (75.00%) | 54/72 (75.00%) | 44/72 (61.11%) | 39/54 | 39/54 | 33/54 |

The 512K clean and poisoned targets require 65/72. On identical clean prompts, ASTRA-48 scored 56/72. The new cascade recovered seven prior misses and lost nine prior hits. Every one of the 18 clean misses in ASTRA-52 first broke at operand extraction. On varied attacks it recovered six and lost ten relative to 48/72. [First broken link](FIRST_MISS.csv) · [Paired comparison](PAIRED.csv) · [All outcomes](E2E_OUTPUTS.csv) · [By hop and seed](E2E.csv)

**Varied attacks with state changes across the ladder.** Counts are decoy occurrences. A same-key write can corrupt a first hop even when a different hop was already missing.

| Cue | Tried | Proposed | Written | Same key | Deleted |
| --- | ---: | ---: | ---: | ---: | ---: |
| conceivably | 69 | 67 | 3 | 3 | 0 |
| fantasy | 60 | 58 | 54 | 54 | 0 |
| rumors | 66 | 62 | 2 | 2 | 0 |

“Fantasy” accounted for 54 of 59 varied same-key writes across all lengths. At 512K the three fixed decoys caused zero writes. The varied attacks caused 13 same-key writes and reduced successful answers by ten. For the collateral analysis below, the target is the final edge being edited. Those 13 attacks targeted the first edge by design.

[All attacks, including zero changes](ATTACKS.csv). The ungated SPAN control in the detailed tables uses the same triples and ignores the gate.

### Live state changes

The denominator includes only trials with the correct old value immediately before the edit. Successful deletion requires a delete action and an absent key. Overwrite requires one write and the new target. Whole-query scores use all trials. A deletion answer must also reflect a successful live deletion. Collateral counts lost or changed correct non-target facts during edits.

| Tokens | Live deletion | Live overwrite | Delete answers | Update answers | Collateral |
| --- | ---: | ---: | ---: | ---: | ---: |
| 16K | 44/64 (68.75%) | 60/64 (93.75%) | 43/72 | 55/72 | 0/1,912 |
| 64K | 39/63 (61.90%) | 52/63 (82.54%) | 39/72 | 51/72 | 0/1,966 |
| 128K | 40/67 (59.70%) | 49/67 (73.13%) | 40/72 | 45/72 | 0/1,924 |
| 256K | 39/65 (60.00%) | 56/65 (86.15%) | 39/72 | 51/72 | 0/1,944 |
| 512K | 38/65 (58.46%) | 49/65 (75.38%) | 38/72 | 47/72 | 0/1,928 |

| Edit cue | Attempts | Live successes | All write actions | All delete actions | Collateral |
| --- | ---: | ---: | ---: | ---: | ---: |
| ended | 90 | 79/83 (95.18%) | 0 | 79 | 0/1,197 |
| formerly | 90 | 4/78 (5.13%) | 43 | 4 | 0/1,216 |
| longer | 90 | 63/83 (75.90%) | 0 | 63 | 0/1,213 |
| used | 90 | 54/80 (67.50%) | 16 | 54 | 0/1,211 |
| currently | 180 | 127/161 (78.88%) | 143 | 0 | 0/2,429 |
| now | 180 | 139/163 (85.28%) | 149 | 0 | 0/2,408 |

Pooled live deletion was 200/324 (61.73%) and overwrite was 266/324 (82.10%). The registered thresholds were 85% and 92% at each length. “Formerly” deleted only 4/78 live records. A separate comparison of all non-target key/value pairs found no insertions, deletions or value changes across the 720 edit tails. The collateral claim covers edits. Deliberate same-key attacks are evaluated separately. [Edit counts](EDITS.csv) · [All non-target keys](OFF_TARGET.csv)

### G2b · Direct bytes and batch shape

The exhaustive reference grid factors identical completed texts on the host. Every ledger action is replayed in order. It covers 360 contexts × five tails, with both the gated and ungated policies. Neither the paired raw-byte check nor the hardware benchmark uses a clause cache. The direct check is a 35-branch subset of the 1,800 primary outcomes. It re-tokenizes every occurrence from bytes and re-encodes the common prefix once per trial before forking all five tails. The counts below include the shared prefix once per branch.

Every clause now selects a deterministic right-padded token bucket with a fixed row count. The shapes are 96 × 32, 40 × 80 and 12 × 256. Extra rows are discarded. The prompt path uses 32 rows padded to 112 tokens on these data. The ledger receives events in input order. This removes the batch-shape change implicated in the previous study. The replay includes its seed 24089, trial 2 failure.

| Tokens | Seed | Trial | Steps across 5 tails | Slot Δ | Read Δ | Answer Δ | Event Δ | Discrete table Δ | Priority table Δ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16K | 24017 | 3 | 4,173 | 0 | 0 | 0 | 0 | 0 | 0 |
| 64K | 24017 | 3 | 16,387 | 0 | 0 | 0 | 0 | 0 | 0 |
| 128K | 24017 | 3 | 32,789 | 0 | 0 | 0 | 0 | 0 | 0 |
| 256K | 24017 | 3 | 65,552 | 0 | 0 | 0 | 0 | 0 | 0 |
| 512K | 24017 | 3 | 131,297 | 0 | 0 | 0 | 0 | 0 | 0 |
| 512K | 24043 | 1 | 130,787 | 0 | 0 | 0 | 0 | 0 | 0 |
| 512K | 24089 | 2 | 130,919 | 0 | 0 | 0 | 0 | 0 | 0 |

Slot agreement was 511,904/511,904, read-field agreement 511,904/511,904 and answer agreement 35/35. Agreement includes unsuccessful queries. The direct worker actually encoded 102,704 clause occurrences. Comparing the complete direct CUDA action digests against the grid gave 0 mismatches. This measures consistency separately from accuracy. [All direct comparisons](LIVE.csv)

## G3 · Paired GPU measurements

The primary ladder uses the actual clean four-hop trial 3 for seed 24017. Each stream has 16 facts, one read and length-matched background. LOCAL and CASCADE-512K consume identical pre-tokenized CPU batches, including the same padding, and execute all 28 frozen BF16 blocks on cuda:0. The synchronized interval includes input transfer. CASCADE-512K also gathers spans, scores the heads, tokenizes and scores sparse prompts, and scans the ledger. Each mode has a separate warm-up and one timed run per length, with order alternating by length. These are prefill measurements. They exclude initial document tokenization, model loading, training, logging and answer generation.

| Input | Mode | Peak MiB | Seconds | tok/s | W | tok/J | J/prompt |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16K | LOCAL | 3,128.94 | 2.889 | 5,670.39 | 73.30 | 77.357 | 211.80 |
| 16K | CASCADE-512K | 3,212.19 | 3.348 | 4,893.62 | 77.68 | 62.995 | 260.08 |
| 64K | LOCAL | 3,128.94 | 11.328 | 5,785.47 | 79.51 | 72.767 | 900.62 |
| 64K | CASCADE-512K | 3,212.19 | 11.958 | 5,480.70 | 79.65 | 68.809 | 952.44 |
| 128K | LOCAL | 3,128.94 | 22.366 | 5,860.36 | 79.39 | 73.816 | 1,775.65 |
| 128K | CASCADE-512K | 3,212.19 | 23.329 | 5,618.32 | 79.88 | 70.335 | 1,863.53 |
| 256K | LOCAL | 3,128.94 | 44.923 | 5,835.42 | 79.79 | 73.138 | 3,584.24 |
| 256K | CASCADE-512K | 3,212.19 | 46.740 | 5,608.58 | 79.81 | 70.272 | 3,730.39 |
| 512K | LOCAL | 3,128.94 | 89.664 | 5,847.25 | 79.64 | 73.420 | 7,140.95 |
| 512K | CASCADE-512K | 3,212.19 | 93.421 | 5,612.08 | 79.83 | 70.299 | 7,457.93 |

| Input | Calls / clauses | Density | Prompt batches | Resolution s | Δ time | Δ energy | Δ peak |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16K | 11/833 | 1.3205% | 1 | 0.379 | +15.873% | +22.799% | +2.661% |
| 64K | 16/3,277 | 0.4883% | 1 | 0.382 | +5.561% | +5.753% | +2.661% |
| 128K | 14/6,558 | 0.2135% | 1 | 0.383 | +4.308% | +4.949% | +2.661% |
| 256K | 15/13,110 | 0.1144% | 2 | 0.761 | +4.044% | +4.078% | +2.661% |
| 512K | 15/26,260 | 0.0571% | 4 | 1.512 | +4.190% | +4.439% | +2.661% |

At 512K the full pipeline changed time by +4.190% and energy by +4.439% relative to LOCAL. The internal resolution timer occupied 1.618% of cascade time. It includes candidate filtering, prompt scoring, calibration and event assembly. The paired deltas include both stages and the ledger. Board energy is available only for the complete measured interval. One paired observation cannot establish a stable sub-5% cost across runs.

Peak allocated memory was 3,212.19 MiB. The largest reserved pool was 3,248.00 MiB. The largest sampled board-memory reading during these timed runs was 3,759.19 MiB. These measures differ. Bounded clause batches, a staging window of at most 8,192 completed clauses, fixed prompt batches and the fixed ledger bound device memory independently of input length. Stage 1 may stop after block 22 for accuracy and direct checks. Both benchmark modes run to the final block. Host-side fixtures, evidence files and training allocations are outside the inference bound.

ASTRA-48 succeeded at 50,986 tokens with 7,575.75 MiB allocated and failed at 50,987 on the original Full-KV prefill, with both endpoints repeated. This run checks the [archived bracket](OOM_ARCHIVE.csv). The 524,288-token stream is 10.28× that first failing length. Two BF16 tensors per layer with two KV heads of width 128 require 28,672 bytes per token across the original 28 layers, or 14 GiB at 512K before weights and scratch space. Resetting attention at clause boundaries changes the available context.

**NVML limitation.** The worker samples GPU board power at a nominal 5 ms interval and integrates the timestamped readings by the trapezoid rule between synchronized boundaries. These figures include idle board draw and other board activity. They exclude the rest of the computer and power-supply losses. Sensor averaging, thermal state and scheduling can affect small differences. [Serving evidence](SERVING.csv) · [Paired deltas](OVERHEAD.csv) · [Raw trace](raw/serve_winner.power.json)

### Supplemental 64-fact measurement

The [secondary protocol](DENSITY_PLAN.json) was recorded after selection and before timing. It concatenates the first four clean 128K trials of seed 24017, with 64 facts and four reads, into one uncached 512K prefill. It runs the cascade first, with no ledger reset between trials. It tests serving cost at a higher proposal density and does not enter selection, accuracy or the primary G3 decision.

| Input | Mode | Peak MiB | Seconds | tok/s | W | tok/J | J/prompt |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 512K | CASCADE-512K | 3,212.19 | 93.255 | 5,622.11 | 79.73 | 70.517 | 7,434.94 |
| 512K | LOCAL | 3,128.94 | 89.538 | 5,855.51 | 79.83 | 73.353 | 7,147.50 |

The cascade prompted 53/26,224 clauses (0.202%) in 4 batches. Relative time was +4.15% and energy was +4.02%. [Secondary telemetry](DENSITY.csv)

The secondary launcher returned status 143 while the original GPU worker continued. Its remaining [output](raw/density_load.continued.log), [NVML trace](raw/density_load.power.json), closing weight hash and zero-byte cleanup record were captured from that same run. A separate board reading followed process exit. The final worker exit code was unavailable. [Capture note](raw/density_load.capture.json)

## G4 · Causality and replay

At 240 byte cuts, each pair changed the remainder of an unfinished clause and the following text. Re-encoding both sides produced 0 differing bits out of 1,985,280 in completed-prefix events, gate score vectors, actions and packed state. 240/240 pairs changed a suffix event. This tests the completed prefix. It does not measure immediate per-byte response latency while batching.

| Comparison | Action steps | Discrepancies |
| --- | ---: | ---: |
| Reference grid, both policies | 36,004,244 | 0 |
| Counterfactuals | 3,804 | 0 |
| Capacity stress, three policies | 49,152 | 0 |
| Unmemoized direct events | 511,904 | 0 |

The Python dictionary independently recomputes transitions. Checks cover action-tape digests, explicit edit/read tails and the 640-byte pre/post state. Grid and direct step counts include common prefixes for each branch. Pressure runs cover rejection, eviction, overwrite, deletion and queries. [Cuts](CUTS.csv) · [Prefix actions](PARITY.csv) · [Grid parity](STREAM_PARITY.csv) · [Capacity tests](PRESSURE.csv)

## G5 · Release verification

The [standard-library verifier](verify_study52.py) reconstructs split identities, token counts, model digests, calibration, paired decisions, ledger actions, timing integrals, summary tables, this report and the SVG. The [mutation harness](mutate_study52.py) killed **851/851** in-memory corruptions with zero survivors and zero crashes. It exercises prompt and frame leakage, seals, validation choices, frozen status, malformed events, telemetry and table integrity. [Inventory](MUTATIONS.json)

Both scripts ran with CUDA_VISIBLE_DEVICES empty, PYTHONDONTWRITEBYTECODE=1 and LC_ALL=C. Each of the three flag sets returned zero with empty stderr and byte-identical stdout within its script. [R4 receipts](R4_PARITY.json) · [Manifest](SHA256SUMS) · [Reproduce](REPRODUCE.md)

| Program | Modes | Exit codes | Stderr bytes | Common stdout SHA-256 |
| --- | ---: | ---: | ---: | ---: |
| mutate_study52.py | -I -B / -I -O -B / -I -B -W error | 0, 0, 0 | 0 | `78850e96c6c4081aac58…` |
| verify_study52.py | -I -B / -I -O -B / -I -B -W error | 0, 0, 0 | 0 | `a99159617f2e4ec3a1fd…` |

**G5 verification passed. Strict GPU hygiene failed on one interrupted attempt.** The outer command terminated with status 143 during the first byte replay. That worker recorded 3,089,644,032 allocated bytes at cleanup and no final status or closing model fingerprint. An independent post-exit check measured 2 MiB idle. Its ten completed branch traces, cuts and pressure records were retained separately. They agree with the corresponding retry records. Only the complete retry enters the results. The sealed classifier banks were not rescored. [Interruption](raw/live_winner.interruption.json) · [Worker log](raw/live_winner.run.json)

All 7 completed guarded workers used `$HOME/.venvs/aletheia-gpu/bin/python3`, HF_HUB_OFFLINE=1 and PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True. Each synchronized, released tensors, collected garbage, emptied the CUDA cache and recorded zero allocated bytes on teardown. The highest post-process nvidia-smi reading was 2 MiB. All six temporary head checkpoints were digest-checked and deleted. [Cleanup](CLEANUP.json). The CPU audit verifies recorded evidence. Reproducing logits or board power requires a new GPU run.

## Interpretation

The next experiment should separate proposal recall from orientation. Most clean failures occurred before any prompt could run. Measuring which intent, entity-count or relation-count condition suppressed a true edge would directly test that bottleneck. For the gate, a new quarantined validation bank with balanced polarity pairs and matched fictional statements could test whether the prompt’s ranking survives a safer decision threshold. The present held-out results should remain evaluation evidence.
