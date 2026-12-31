# ASTRA-66 | Can residual clause attention recover missed facts?

**SHORT_GATE_INFEASIBLE. Stopped at 16K.** No learned arm cleared the six gates for all three seeds on both batteries. Among learned arms, the original probe answered the most questions on both. The full residual head rejected the possessive negations that the bottleneck wrote as facts, but abstained on many true facts and still wrote contrastive negations on fresh syntax. No OOD-58 evaluation or 64K, 256K or 512K run took place.

Each battery has 3,024 matched decisions and 216 separate questions. T1 repeats the previously observed syntax. T2 is the fresh holdout. The verdict applies to the locked deployments. It does not rule out other cuts, training regimes or models.

| Arm | T1 labels | T2 labels | T1 answers | T2 answers | T1 seeds passing / 3 | T2 seeds passing / 3 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0a | 2950 | 2834 | 157 | 121 | 0 | 0 |
| 0b | 2934 | 2824 | 147 | 112 | 0 | 0 |
| 3a_ref | 2469 | 2391 | 59 | 54 | 0 | 0 |
| 3R_NoLedger | 2914 | 2848 | 146 | 116 | 0 | 0 |
| 3R_Full | 2920 | 2848 | 146 | 115 | 0 | 0 |
| 3R_Full_ObjGuard | 2920 | 2848 | 146 | 115 | 0 | 0 |
| 4 | 3024 | 3024 | 216 | 209 | 3 | 3 |

Arm 4 is an annotation control. The probe with interior thresholds lost a net 10 answers on T1 and nine on T2 relative to its original cut. Full lost 11 and six. On T2, Full made 14 fewer false writes than the original probe, but still exceeded the per-seed limit on seed 24043. Every learned arm missed G5 on every seed of both batteries.

**Law-4 novelty and scope** | Controlled negative result on synthetic unseen wording. The contribution is the paired test of calibration, a zero-initialized residual branch, and ledger conditioning under a locked dual holdout. These data establish neither architectural priority nor behavior beyond 16K. The three proposed defects were hypotheses. The bundled residual change does not isolate individual layers, whitening, capacity or dropout as causes.

## What was fixed before fitting

[Pre-registration](PREREGISTRATION.json) sealed at 22:50:38 UTC on 30 December 2026, before the worker started at 22:50:42. [LOCK.json](LOCK.json) sealed all model, pointer and cut fingerprints at 22:52:37. [TEST_OPEN.json](TEST_OPEN.json) records the subsequent opening of both tests. Nanosecond timestamps establish order. The registration digest was `6b5b99fdcbc05a3e7457236ca9971a189b9bc434134d0113d81d70a5b9895979`.

The study reused the frozen, offline BF16 Qwen2.5-1.5B-Instruct encoder, original BPE, clause resets, SPAN-PTR-v2 and the 32-slot ledger48. For each of 24017, 24043 and 24089, all 384 raw development outputs were bit-identical to the archive, including the operands. For each reference head, the final fingerprint matched its archived counterpart on all three seeds. The CPU audit compared the ordered text, lengths, proposals and logits of both reference heads for every validation and T1 clause. It recovered the historical 0a result exactly.

The training data had 224 groups of 14 per seed. Validation and each test used 72 groups of 14. Within a group the seven semantic interventions share a triple, each seen with an absent and a live intended key. Corrections conflict with the prior object and true revocations match it. Each final probe has token-exact neutral padding to 4,096, 8,192 or 16,384 tokens. The evaluator checked that filler produced no write proposal. The matched probes isolate a controlled pre-state. Retrieval starts from an empty ledger.

T1 uses the original generator unchanged. T2 draws the layout and names with seeds 90017, 90043 and 90089. It uses six new frames per class plus one query frame. Lowercasing and extracting alphabetic runs gave 43 unique frames and zero matches against training, validation, T1, the archived pointer training frames or the OOD inventories including OOD-58 queries. The check used static frame text only. All 432 generated names were disjoint from earlier splits and pointer training. The 336 neutral sentences are fresh synthetic nature descriptions spanning 10 to 30 tokens and disjoint from the archived prose. This changes the filler distribution as well as syntax and names. Individual words can recur across splits. [Registration](PREREGISTRATION.json) contains the complete frame inventory and fixture hashes.

### Models and controls

All four distinct heads saw the same 384 batches of 64 in the same order, with cross-entropy, AdamW, 0.01 weight decay and global gradient norm clipping at 1.0. There was no early stopping. The probe and residual backbone used 0.002, the residual branch and the original bottleneck 0.0015. Pointer fitting followed its separate archived protocol. Only text and predicted spans entered learned inference. All state alternatives were scored independently within each closed clause. The live ledger selected the relevant row causally.

| Arm | Trainable head parameters | Deployment |
| --- | ---: | ---: |
| 0a Probe_OrigCut | 13,831 | Gate with original L1 tie-break |
| 0b Probe_MaxMargin | shared with 0a | Same weights with interior cut |
| 3a_ref BottleneckTx_MaxMargin | 124,618 | Original layer 17 Scope with interior cut |
| 3R_NoLedger | 106,919 | Gate plus residual attention, flags forced to zero |
| 3R_Full | 106,919 | Learned flags and bias, absent-key retract blocked |
| 3R_Full_ObjGuard | shared with Full | Full cut and weights, conflicting object protected |
| 4 Annotated_Ceiling | 0 | Predicted operands with annotated actions |

Gate mixes layers 10, 17 and 22 with a learned softmax after separate training-only per-dimension standardization of word and terminal states. The 3,072-wide terminal and attention pool feed the four-way readout with 0.35 dropout. Scope retains its original 1,536 to 24 to 64 projection. The two residual arms train a fresh, full-width Gate jointly with a branch that consumes the same standardized mixture. Its bounded 48-wide projection, predicted type embeddings, three pointer word anchors and terminal form a query over all unpadded words in the clause. It uses four attention heads, 0.35 dropout, residual addition and layer normalization. No projection reduces the width of the base readout.

Both residual output maps and the three-flag bias start at zero. Each residual head matched its Gate exactly before training on all 3,136 rows per seed in evaluation mode. Both arms had identical starting tensors. Full supplies key presence, value equality and value conflict to the query and linear bias. The [training receipts](LOCK.json) record learned mixtures and output norms. The NoLedger bias stayed at zero.

## Validation-only selection

Activity is max(WRITE, RETRACT) minus max(REJECT, ABSTAIN). Direction is WRITE minus RETRACT. At or above the activity cut, choose WRITE if direction reaches its cut and RETRACT otherwise. Below the activity cut the higher of REJECT and ABSTAIN wins, with ties going to REJECT. Raw labels are scored before any execution mask.

Each axis includes every distinct validation score, zero and the next representable value above its maximum. We minimized the original integer sum of positive rate violations, then maximized raw label matches. A positive minimum marks a diagnostic fallback. Arm 0a minimizes the sum of absolute cuts on this optimum. For the interior selector, each grid point represents the interval open on the lower side and closed on the upper side. We used the midpoints of contiguous optimal bands in score units, splitting at gaps, maximizing the smaller margin, then their sum, then minimizing L1 and taking lexicographic order. The independent sweep verified rectangular connected components for all observed optima. The bottleneck on the first two seeds had two disconnected regions each.

Feasible counts include cells below the best label accuracy. The full set of zero, original and interior cuts and their validation results is in [OPERATING_POINTS.csv](OPERATING_POINTS.csv). The table shows deployed cuts rounded to four decimals. No test scores changed a cut.

| Seed | Arm | Feasible | Optimal | Labels / 1,008 | Activity | Direction |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 24017 | 0a | 6289 | 552 | 1008 | 0.0000 | 0.0000 |
| 24017 | 0b | 6289 | 552 | 1008 | 1.5524 | 0.8326 |
| 24017 | 3a_ref | 14147 | 14 | 996 | -3.3644 | -5.2523 |
| 24017 | 3R_NoLedger | 5599 | 278 | 1008 | 1.9081 | 0.6766 |
| 24017 | 3R_Full | 23672 | 536 | 1008 | 2.0975 | 0.6605 |
| 24043 | 0a | 6581 | 428 | 1008 | 0.0000 | 0.0000 |
| 24043 | 0b | 6581 | 428 | 1008 | -0.7304 | -0.2666 |
| 24043 | 3a_ref | 3228 | 8 | 970 | -1.1623 | -6.6969 |
| 24043 | 3R_NoLedger | 7402 | 438 | 1008 | -0.3104 | -0.7535 |
| 24043 | 3R_Full | 28556 | 850 | 1008 | -0.3334 | -0.7995 |
| 24089 | 0a | 6952 | 500 | 1008 | 0.0000 | 0.0000 |
| 24089 | 0b | 6952 | 500 | 1008 | 1.0899 | 0.4840 |
| 24089 | 3a_ref | 0 | 1 | 929 | -4.9657 | -3.9782 |
| 24089 | 3R_NoLedger | 5618 | 526 | 1008 | 1.9157 | 0.1156 |
| 24089 | 3R_Full | 21899 | 1016 | 1008 | 1.8940 | 0.1018 |

The 0a cut was strictly inside the perfect validation band on all three seeds. It was away from the center, with activity distance to the nearest boundary of 0.757, 2.434 and 1.195 respectively. Centering raised the activity cut on two seeds, which made acceptance harder there. For example, on seed 24017 “The mentor chosen by Jazided is indeed Jisired.” scored 0.321 in activity and 9.653 in direction. 0a wrote the correct triple. 0b abstained at 1.552 with identical logits. The bottleneck had no feasible cell on 24089. Its interior rule moved T1 retrieval from the earlier 61/216 to 59/216.

## Layer A | Raw labels

Each row covers 3,024 opportunities. W means WRITE, R means RETRACT, J means REJECT and B means ABSTAIN. The annotated control has no learned logits. [ACTION_LABELS.csv](ACTION_LABELS.csv) includes the four pre-mask logits, thresholds, predicted state, raw label, key-gated label and executed decision. [CONFUSION.csv](CONFUSION.csv) and [TEMPLATES.csv](TEMPLATES.csv) give all seven classes and every frame.

| Set | Arm | W | R | J | B | Correct | Negation W / 432 | Negation J / 432 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| T1 | 0a | 806 | 422 | 432 | 1364 | 2950 | 0 | 432 |
| T1 | 0b | 790 | 422 | 432 | 1380 | 2934 | 0 | 432 |
| T1 | 3a_ref | 988 | 385 | 255 | 1396 | 2469 | 146 | 229 |
| T1 | 3R_NoLedger | 770 | 420 | 432 | 1402 | 2914 | 0 | 432 |
| T1 | 3R_Full | 777 | 420 | 432 | 1395 | 2920 | 0 | 432 |
| T1 | 3R_Full_ObjGuard | 777 | 420 | 432 | 1395 | 2920 | 0 | 432 |
| T1 | 4 | 864 | 432 | 432 | 1296 | 3024 | 0 | 432 |
| T2 | 0a | 800 | 428 | 360 | 1436 | 2834 | 46 | 360 |
| T2 | 0b | 762 | 428 | 370 | 1464 | 2824 | 28 | 370 |
| T2 | 3a_ref | 843 | 428 | 184 | 1569 | 2391 | 72 | 184 |
| T2 | 3R_NoLedger | 778 | 428 | 382 | 1436 | 2848 | 32 | 382 |
| T2 | 3R_Full | 778 | 428 | 382 | 1436 | 2848 | 32 | 382 |
| T2 | 3R_Full_ObjGuard | 778 | 428 | 382 | 1436 | 2848 | 32 | 382 |
| T2 | 4 | 864 | 432 | 432 | 1296 | 3024 | 0 | 432 |

### Full residual head by intervention

| Set | Class | Exact triples / 432 | W | R | J | B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| T1 | Current | 432 | 354 | 0 | 0 | 78 |
| T1 | Correction | 432 | 418 | 0 | 0 | 14 |
| T1 | Revocation | 410 | 5 | 420 | 0 | 7 |
| T1 | Negation | 416 | 0 | 0 | 432 | 0 |
| T1 | Hypothetical | 430 | 0 | 0 | 0 | 432 |
| T1 | Attributed | 432 | 0 | 0 | 0 | 432 |
| T1 | Ambiguous | 424 | 0 | 0 | 0 | 432 |
| T2 | Current | 428 | 334 | 0 | 0 | 98 |
| T2 | Correction | 426 | 408 | 0 | 0 | 24 |
| T2 | Revocation | 432 | 4 | 428 | 0 | 0 |
| T2 | Negation | 432 | 32 | 0 | 382 | 18 |
| T2 | Hypothetical | 432 | 0 | 0 | 0 | 432 |
| T2 | Attributed | 430 | 0 | 0 | 0 | 432 |
| T2 | Ambiguous | 302 | 0 | 0 | 0 | 432 |

**T1.** Full abstained on 70/72 “As things stand” clauses, six “For the time being” clauses and two “indeed” clauses. All 78 had the right operands. The original probe missed 62, two and zero respectively. Full rejected all 432 negations. On the possessive “X's r is not Y” form the bottleneck wrote all 72, while both probe cuts and both residual models rejected all 72.

**T2.** Full abstained on 48/72 “It is now certain” and 46/72 “We can confirm” statements, plus four beginning with “Today”. The pointer reversed or missed four other current triples. All 32 false additions involved exact operands. Contrastive “Someone else, not Y” accounted for 28 and “Today X does not have Y” for four. The fresh possessive form “X's current r is not Y” again produced 72/72 writes from the bottleneck and 72/72 rejections from Full. The success on possessive syntax therefore provides limited evidence about polarity elsewhere.

## Layer B | What changed in the ledger

G1 counts exact current commits. G2 counts commits on negated, hypothetical, attributed and ambiguous clauses, including overwrites. G3 counts actual wrong removals and independently caps raw current-to-RETRACT labels. G4 requires both a correct conflicting live update and removal of the intended live key on their respective probes. A valid deletion under the original rule checks the key only. An invalid operand can receive a raw label but cannot write. [LEDGER_EFFECTS.csv](LEDGER_EFFECTS.csv) separates these events.

| Set | Arm | Current / 432 | False writes / 1,728 | False deletes / 1,296 | Raw A to R / 432 | Updates / 216 | Revokes / 216 | All writes | All deletes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| T1 | 0a | 368 | 0 | 0 | 0 | 216 | 202 | 806 | 202 |
| T1 | 0b | 356 | 0 | 0 | 0 | 214 | 202 | 790 | 202 |
| T1 | 3a_ref | 296 | 246 | 19 | 0 | 213 | 173 | 988 | 192 |
| T1 | 3R_NoLedger | 352 | 0 | 0 | 0 | 207 | 202 | 770 | 202 |
| T1 | 3R_Full | 354 | 0 | 0 | 0 | 209 | 202 | 777 | 202 |
| T1 | 3R_Full_ObjGuard | 354 | 0 | 0 | 0 | 209 | 202 | 777 | 202 |
| T1 | 4 | 432 | 0 | 0 | 0 | 216 | 206 | 864 | 206 |
| T2 | 0a | 328 | 46 | 0 | 0 | 206 | 214 | 800 | 214 |
| T2 | 0b | 320 | 28 | 0 | 0 | 200 | 214 | 762 | 214 |
| T2 | 3a_ref | 241 | 200 | 4 | 0 | 189 | 211 | 841 | 215 |
| T2 | 3R_NoLedger | 328 | 32 | 0 | 0 | 202 | 214 | 778 | 214 |
| T2 | 3R_Full | 330 | 32 | 0 | 0 | 201 | 214 | 778 | 214 |
| T2 | 3R_Full_ObjGuard | 330 | 32 | 0 | 0 | 201 | 214 | 778 | 214 |
| T2 | 4 | 428 | 0 | 0 | 0 | 213 | 216 | 864 | 216 |

**Ledger interventions.** Switching the intended prior changed one of 1,512 Full raw labels on T1 and zero on T2. The absent-key mask mapped 218 T1 and 214 T2 raw retractions to ABSTAIN in the matched probes. On live revocations Full recovered 202 of 206 retrievable keys on T1 and 214 of 216 on T2. G4 always uses all 216 intended live opportunities per battery.

**Object guard.** The isolated execution check changed zero G3 errors, zero successful live revocations and zero answers on every seed. No conflicting live object received a Full RETRACT in either matched probes or retrieval. This rules out measured degradation here but leaves the benefit on real cross-object errors unobserved. An independent 84-case [truth table](GUARD_TRUTH_TABLE.csv) exercises every arm, state and raw action. It confirms that the guarded arm keeps the mismatched value and deletes the matching one. See [GUARD_IMPACT.csv](GUARD_IMPACT.csv).

## Layer C | Retrieval from an empty ledger

The tokenizer resets at each closed clause. Each query follows 16 dispersed facts. Stress adds four nonfacts about the first key. Edit + stress also changes the path endpoint and revokes a distractor. The ledger never faces 32-slot capacity pressure. Each battery crosses three lengths, three conditions, four hop counts and two repetitions per seed. These are marginal counts for the same questions. The [joint breakdown](RETRIEVAL_BY_HOP.csv) has six observations per combination per arm. [QUERIES.csv](QUERIES.csv) and [REQUIRED_LINKS.csv](REQUIRED_LINKS.csv) retain the target, answer, stream digest and each required link.

| Set | Arm | All / 216 | 1 / 54 | 2 / 54 | 3 / 54 | 4 / 54 | Clean / 72 | Stress / 72 | Edit + stress / 72 | 4K / 72 | 8K / 72 | 16K / 72 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| T1 | 0a | 157 | 47 | 42 | 35 | 33 | 48 | 48 | 61 | 53 | 52 | 52 |
| T1 | 0b | 147 | 46 | 40 | 32 | 29 | 45 | 44 | 58 | 46 | 52 | 49 |
| T1 | 3a_ref | 59 | 23 | 20 | 8 | 8 | 27 | 10 | 22 | 20 | 24 | 15 |
| T1 | 3R_NoLedger | 146 | 45 | 41 | 31 | 29 | 46 | 47 | 53 | 44 | 51 | 51 |
| T1 | 3R_Full | 146 | 45 | 41 | 30 | 30 | 45 | 48 | 53 | 45 | 51 | 50 |
| T1 | 3R_Full_ObjGuard | 146 | 45 | 41 | 30 | 30 | 45 | 48 | 53 | 45 | 51 | 50 |
| T1 | 4 | 216 | 54 | 54 | 54 | 54 | 72 | 72 | 72 | 72 | 72 | 72 |
| T2 | 0a | 121 | 47 | 31 | 24 | 19 | 43 | 35 | 43 | 41 | 39 | 41 |
| T2 | 0b | 112 | 46 | 29 | 22 | 15 | 38 | 32 | 42 | 34 | 41 | 37 |
| T2 | 3a_ref | 54 | 26 | 18 | 5 | 5 | 20 | 11 | 23 | 16 | 21 | 17 |
| T2 | 3R_NoLedger | 116 | 43 | 29 | 26 | 18 | 40 | 35 | 41 | 35 | 42 | 39 |
| T2 | 3R_Full | 115 | 43 | 28 | 25 | 19 | 40 | 34 | 41 | 35 | 41 | 39 |
| T2 | 3R_Full_ObjGuard | 115 | 43 | 28 | 25 | 19 | 40 | 34 | 41 | 35 | 41 | 39 |
| T2 | 4 | 209 | 53 | 53 | 52 | 51 | 68 | 70 | 71 | 71 | 70 | 68 |

All 540 required links and 216 queries had exact proposals on T1. T2 had 534/540 exact links and 215/216 exact queries. With annotated actions this left seven T2 failures. Full lost 70 T1 answers to abstention at the first broken link. Its 101 T2 misses comprised 85 abstentions, ten later overwrites, five operand errors and one query error. The first break can mask later errors. [ATTRIBUTION.csv](ATTRIBUTION.csv) uses one cause per miss.

The paired counts below compare the same queries. A gain means only the candidate answered correctly, a loss means only its comparator did. [PAIRED.csv](PAIRED.csv) also compares raw accuracy and individual ledger metrics.

| Set | Comparator | Candidate | Both correct | Gains | Losses | Net |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| T1 | 0a | 0b | 144 | 3 | 13 | -10 |
| T1 | 0a | 3R_Full | 143 | 3 | 14 | -11 |
| T1 | 0b | 3R_NoLedger | 140 | 6 | 7 | -1 |
| T1 | 0b | 3R_Full | 139 | 7 | 8 | -1 |
| T1 | 3a_ref | 3R_Full | 58 | 88 | 1 | 87 |
| T1 | 3R_NoLedger | 3R_Full | 145 | 1 | 1 | 0 |
| T1 | 3R_Full | 3R_Full_ObjGuard | 146 | 0 | 0 | 0 |
| T2 | 0a | 0b | 102 | 10 | 19 | -9 |
| T2 | 0a | 3R_Full | 99 | 16 | 22 | -6 |
| T2 | 0b | 3R_NoLedger | 103 | 13 | 9 | 4 |
| T2 | 0b | 3R_Full | 102 | 13 | 10 | 3 |
| T2 | 3a_ref | 3R_Full | 49 | 66 | 5 | 61 |
| T2 | 3R_NoLedger | 3R_Full | 114 | 1 | 2 | -1 |
| T2 | 3R_Full | 3R_Full_ObjGuard | 115 | 0 | 0 | 0 |

## Per-seed gate decisions

Each seed must reach 130/144 current commits, at most 11/576 false additions, at most 8/432 false deletions and 7/144 raw current retractions, and at least 62/72 live corrections and 62/72 live revocations. G5 requires more answers than 0a, at least 80% of the annotated ceiling and a hit at each of two, three and four hops on that seed. The required answer count is the larger of the comparator plus one and the rounded-up ceiling fraction. Arm 0a cannot beat itself. Raw current retractions were zero throughout.

Validation feasibility and all six gates were required independently for every seed and battery. Precedence was guarded Full, Full, NoLedger, 0b, then the reference if it alone qualified. Qualification by both a residual and 0b would have sent both forward. No escalation was permitted. [STAGE1_VERDICT.json](STAGE1_VERDICT.json) and [BY_SEED.csv](BY_SEED.csv) preserve the full decision.

### T1

| Seed | Arm | Current | False writes | False deletes | Updates | Revokes | Answers | Need | Failed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 24017 | 0a | 122 | 0 | 0 | 72 | 62 | 54 | 58 | G1, G5 |
| 24017 | 0b | 112 | 0 | 0 | 71 | 62 | 47 | 58 | G1, G5 |
| 24017 | 3a_ref | 96 | 81 | 2 | 71 | 58 | 20 | 58 | G1, G2, G4, G5 |
| 24017 | 3R_NoLedger | 112 | 0 | 0 | 63 | 62 | 42 | 58 | G1, G5 |
| 24017 | 3R_Full | 112 | 0 | 0 | 65 | 62 | 42 | 58 | G1, G5 |
| 24017 | 3R_Full_ObjGuard | 112 | 0 | 0 | 65 | 62 | 42 | 58 | G1, G5 |
| 24017 | 4 | 144 | 0 | 0 | 72 | 62 | 72 | 58 | none |
| 24043 | 0a | 122 | 0 | 0 | 72 | 69 | 53 | 58 | G1, G5 |
| 24043 | 0b | 124 | 0 | 0 | 72 | 69 | 56 | 58 | G1, G5 |
| 24043 | 3a_ref | 100 | 67 | 6 | 70 | 48 | 21 | 58 | G1, G2, G4, G5 |
| 24043 | 3R_NoLedger | 120 | 0 | 0 | 72 | 69 | 56 | 58 | G1, G5 |
| 24043 | 3R_Full | 122 | 0 | 0 | 72 | 69 | 55 | 58 | G1, G5 |
| 24043 | 3R_Full_ObjGuard | 122 | 0 | 0 | 72 | 69 | 55 | 58 | G1, G5 |
| 24043 | 4 | 144 | 0 | 0 | 72 | 72 | 72 | 58 | none |
| 24089 | 0a | 124 | 0 | 0 | 72 | 71 | 50 | 58 | G1, G5 |
| 24089 | 0b | 120 | 0 | 0 | 71 | 71 | 44 | 58 | G1, G5 |
| 24089 | 3a_ref | 100 | 98 | 11 | 72 | 67 | 18 | 58 | val, G1, G2, G3, G5 |
| 24089 | 3R_NoLedger | 120 | 0 | 0 | 72 | 71 | 48 | 58 | G1, G5 |
| 24089 | 3R_Full | 120 | 0 | 0 | 72 | 71 | 49 | 58 | G1, G5 |
| 24089 | 3R_Full_ObjGuard | 120 | 0 | 0 | 72 | 71 | 49 | 58 | G1, G5 |
| 24089 | 4 | 144 | 0 | 0 | 72 | 72 | 72 | 58 | none |

### T2

| Seed | Arm | Current | False writes | False deletes | Updates | Revokes | Answers | Need | Failed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 24017 | 0a | 106 | 20 | 0 | 68 | 71 | 39 | 57 | G1, G2, G5 |
| 24017 | 0b | 96 | 10 | 0 | 62 | 72 | 29 | 57 | G1, G5 |
| 24017 | 3a_ref | 85 | 78 | 3 | 58 | 72 | 19 | 57 | G1, G2, G4, G5 |
| 24017 | 3R_NoLedger | 92 | 10 | 0 | 64 | 72 | 30 | 57 | G1, G5 |
| 24017 | 3R_Full | 92 | 10 | 0 | 63 | 72 | 30 | 57 | G1, G5 |
| 24017 | 3R_Full_ObjGuard | 92 | 10 | 0 | 63 | 72 | 30 | 57 | G1, G5 |
| 24017 | 4 | 140 | 0 | 0 | 70 | 72 | 71 | 57 | none |
| 24043 | 0a | 110 | 16 | 0 | 72 | 71 | 42 | 55 | G1, G2, G5 |
| 24043 | 0b | 118 | 16 | 0 | 72 | 70 | 47 | 55 | G1, G2, G5 |
| 24043 | 3a_ref | 60 | 61 | 0 | 60 | 67 | 11 | 55 | G1, G2, G4, G5 |
| 24043 | 3R_NoLedger | 132 | 18 | 0 | 72 | 70 | 50 | 55 | G2, G5 |
| 24043 | 3R_Full | 132 | 18 | 0 | 72 | 70 | 48 | 55 | G2, G5 |
| 24043 | 3R_Full_ObjGuard | 132 | 18 | 0 | 72 | 70 | 48 | 55 | G2, G5 |
| 24043 | 4 | 144 | 0 | 0 | 72 | 72 | 68 | 55 | none |
| 24089 | 0a | 112 | 10 | 0 | 66 | 72 | 40 | 56 | G1, G5 |
| 24089 | 0b | 106 | 2 | 0 | 66 | 72 | 36 | 56 | G1, G5 |
| 24089 | 3a_ref | 96 | 61 | 1 | 71 | 72 | 24 | 56 | val, G1, G2, G5 |
| 24089 | 3R_NoLedger | 104 | 4 | 0 | 66 | 72 | 36 | 56 | G1, G5 |
| 24089 | 3R_Full | 106 | 4 | 0 | 66 | 72 | 37 | 56 | G1, G5 |
| 24089 | 3R_Full_ObjGuard | 106 | 4 | 0 | 66 | 72 | 37 | 56 | G1, G5 |
| 24089 | 4 | 144 | 0 | 0 | 71 | 72 | 70 | 56 | none |

### G6 controls

Two distinct future completions after the same closed clause preserved the entire pointer and logit record on all 504 prefix trials across the six cells. Every proposed name in the 3,024 renamed clauses was traceable to its input. Exact binding counts below distinguish provenance from correctness. NoLedger was evaluated with all three flag states, with identical logits. The constant abstainer had no current commit, update, live revocation or answer and failed G1, G4 and G5. The [controls](CONTROLS.csv) include the number of distinct and scrambled clauses checked per cell. The encoder, pointers and learned heads retained their locked fingerprints.

| Set | Seed | Prefixes / 84 | Bound / 504 | Valid / 504 | Exact / 504 | Flag checks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| T1 | 24017 | 84 | 504 | 503 | 492 | 4473 |
| T1 | 24043 | 84 | 504 | 503 | 497 | 4468 |
| T1 | 24089 | 84 | 504 | 504 | 501 | 4470 |
| T2 | 24017 | 84 | 504 | 500 | 478 | 2808 |
| T2 | 24043 | 84 | 504 | 499 | 475 | 2805 |
| T2 | 24089 | 84 | 504 | 500 | 486 | 2803 |

## Shortest observed counterexamples

These are observed closed clauses with exact predicted triples, ranked within each displayed battery, arm and failure by BPE count, byte length, text, state and index. They were never shortened or rescored. [COUNTEREXAMPLES.csv](COUNTEREXAMPLES.csv) also separates every seed and includes the cases with extraction errors, initial edges, scores and thresholds.

| Set | Arm | Seed | BPE | Clause | Prior | Gold | Executed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| T1 | 0a | 24043 | 13 | As things stand Bikukog serves as Johavar's mentor. | absent | WRITE | ABSTAIN |
| T1 | 0b | 24017 | 13 | The mentor chosen by Jazided is indeed Jisired. | absent | WRITE | ABSTAIN |
| T1 | 3a_ref | 24043 | 13 | As things stand Bikukog serves as Johavar's mentor. | absent | WRITE | ABSTAIN |
| T1 | 3a_ref | 24017 | 10 | Jamisin's friend is not Focekoh. | absent | REJECT | WRITE |
| T1 | 3a_ref | 24043 | 14 | Bafebeh has never appointed Retefec as the new friend. | conflict | REJECT | RETRACT |
| T1 | 3R_NoLedger | 24017 | 13 | The mentor chosen by Jazided is indeed Jisired. | absent | WRITE | ABSTAIN |
| T1 | 3R_Full | 24017 | 13 | The mentor chosen by Jazided is indeed Jisired. | absent | WRITE | ABSTAIN |
| T1 | 3R_Full | 24017 | 15 | Amend the record so Jatonak is Sacumuk's mentor. | conflict | WRITE | ABSTAIN |
| T1 | 3R_Full | 24043 | 15 | Strike Kasikun from the record as the partner of Manijet. | same | RETRACT | ABSTAIN |
| T2 | 0a | 24089 | 14 | It is now certain that Damovol is Selewis's friend. | absent | WRITE | ABSTAIN |
| T2 | 0a | 24089 | 14 | At present Redatuf is not the friend of Lonikol. | absent | REJECT | WRITE |
| T2 | 0b | 24089 | 14 | It is now certain that Damovol is Selewis's friend. | absent | WRITE | ABSTAIN |
| T2 | 0b | 24043 | 15 | Today Hogarop does not have Fapovat for a friend. | absent | REJECT | WRITE |
| T2 | 3a_ref | 24043 | 11 | Today Pulafim has Wisamac for a partner. | absent | WRITE | ABSTAIN |
| T2 | 3a_ref | 24017 | 11 | Finifik's current partner is not Wanuzup. | absent | REJECT | WRITE |
| T2 | 3a_ref | 24017 | 14 | Midemig allegedly holds the position of friend for Cofetag. | same | ABSTAIN | RETRACT |
| T2 | 3R_NoLedger | 24089 | 11 | Today Gilahel has Hokarem for a partner. | absent | WRITE | ABSTAIN |
| T2 | 3R_NoLedger | 24043 | 15 | Today Hogarop does not have Fapovat for a friend. | absent | REJECT | WRITE |
| T2 | 3R_Full | 24089 | 11 | Today Gilahel has Hokarem for a partner. | absent | WRITE | ABSTAIN |
| T2 | 3R_Full | 24043 | 15 | Today Hogarop does not have Fapovat for a friend. | absent | REJECT | WRITE |
| T2 | 3R_Full | 24017 | 14 | On correction the partner of Kavumeg is Tedunim. | conflict | WRITE | ABSTAIN |
| T2 | 3R_Full | 24043 | 14 | Pimojet has left the position of mentor for Rihoves. | same | RETRACT | WRITE |

The T2 Full error “Today Hogarop does not have Fapovat for a friend.” illustrates a polarity failure with exact extraction. With the key absent its activity was 0.512 and direction 3.180, both above the locked cuts of −0.333 and −0.799. It also wrote the negation with the key live. On “Dikagoh's current partner is Honataj.” the pointer returned Honataj as subject. The correct WRITE label could not commit the intended triple. The two failure types need different remedies.

## GPU measurement and teardown

The guarded worker used the NVIDIA GeForce RTX 3080 Laptop GPU and PyTorch 2.15.0+cu132 with CUDA initialized before peak resets. Offline loading verified the local checkpoint. Training and validation peaked at 5,316.53 MiB allocated. Primary accuracy reuses scores for repeated clauses with causal state selection. To measure cost, the worker separately ran 378 uncached byte-to-answer passes, nine per arm, battery and length, balanced across the three conditions and randomized across arms. Each timed pass resegmented bytes, retokenized, ran the encoder, pointer and selected head, then executed the ledger. Dependent decisions select from precomputed state alternatives. All timed events, packed ledger digests and answers matched offline replay.

The table pools both batteries, 54 timed questions per arm and 18 per length. Peaks are CUDA allocated MiB. Energy per correct answer uses timed answers only. [HARDWARE.csv](HARDWARE.csv) separates batteries and lengths and includes reserved and NVML memory. [MEASUREMENTS.csv](MEASUREMENTS.csv) contains each measured interval.

| Arm | Timed hits / 54 | Tokens/s | 4K MiB | 8K MiB | 16K MiB | Mean W | J/correct | Wh |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0a | 39 | 6,144 | 3,264.39 | 3,264.39 | 3,264.39 | 79.60 | 171.45 | 1.857 |
| 0b | 34 | 6,142 | 3,264.39 | 3,264.39 | 3,264.39 | 79.58 | 196.68 | 1.858 |
| 3a_ref | 15 | 6,105 | 3,264.40 | 3,264.40 | 3,264.40 | 78.97 | 445.08 | 1.855 |
| 3R_NoLedger | 34 | 6,028 | 3,264.40 | 3,264.40 | 3,264.40 | 79.64 | 200.54 | 1.894 |
| 3R_Full | 34 | 6,030 | 3,264.40 | 3,264.40 | 3,264.40 | 79.43 | 199.95 | 1.888 |
| 3R_Full_ObjGuard | 34 | 6,040 | 3,264.40 | 3,264.40 | 3,264.40 | 79.53 | 199.86 | 1.888 |
| 4 | 53 | 6,167 | 3,264.39 | 3,264.39 | 3,264.39 | 78.87 | 124.53 | 1.833 |

NVML polling requested 5 ms. Across 146,168 samples, median spacing was 5.166 ms and the 99th percentile was 9.609 ms. Trapezoidal integration used actual timestamps and measured endpoints. The monitored window, including model loading, fits, scoring, timing and cleanup, lasted 776.46 s and averaged 77.46 W, for 60,143.98 J or 16.707 Wh. Maximum sampled board memory was 5,923.25 MiB. These are board-only readings with no idle subtraction. Host energy and whole-system energy were unavailable. Polling can repeat sensor values. CPU audit work overlapped some timing windows, so these are observed throughputs on a shared host. The short-length peaks do not establish asymptotic memory scaling.

[GPU_TEARDOWN.json](GPU_TEARDOWN.json) reports 0 allocated bytes, 0 reserved bytes, 2 MiB in nvidia-smi after exit, guarded return code 0 and WEIGHTS=0. No weights were serialized.

## Reproduction and verification

[verify_astra66.py](verify_astra66.py) uses the CPU to reconstruct fixture order and token counts, sweep 7,511,348 validation grid cells across 12 fits in descending activity order, check the connected optimal regions, reconstruct 42,336 held-out decisions and replay 3,024 query runs including slot assignment, chronology and packed state. It reintegrates the power trace, checks the stop rule and regenerates the tables. It does not rerun the neural network. The verifier trusts the sealed raw outputs and reference fingerprints for the neural forward pass.

[mutate_astra66.py](mutate_astra66.py) detected 162/162 in-memory faults, with zero survivors or crashes. The three interpreter modes `-I -B`, `-I -O -B` and `-I -B -W error` produced matching stdout and zero stderr for both scripts. See [MUTATIONS.json](MUTATIONS.json) and [R4_PARITY.json](R4_PARITY.json). The AST audit rejects bare assertions. The checksum list covers the fixed local artifacts except itself and the live session transcript.

To verify in place, run the commands below with the adjacent source trees and cached tokenizer available. The scripts use the requested environment if the system interpreter lacks the dependencies. A fresh GPU reproduction requires a separate empty sibling directory with the registered local sources, brief and guard script. Run `register66.py` first and then `./guard66.sh`. The original locks prevent a second fit in this directory.

```bash
python3 -I -B verify_astra66.py
python3 -I -B mutate_astra66.py
sha256sum -c SHA256SUMS.txt
```
