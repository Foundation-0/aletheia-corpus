# ASTRA-58-GPU · Can a zero-shot gate replace the hybrid?

Qwen2.5-1.5B-Instruct · RTX 3080 Laptop GPU · 16,384 to 524,288 clause-local input tokens

**The locked PROMPT-VERIFIED-CASCADE answered 1, 6 and 0 of 72 clean 512K queries** on OOD-37, OOD-55 and OOD-58 respectively. The paired hybrid answered 70, 11 and 0. The all-gates hypothesis fails.

**The ID risk constraint had a costly failure mode.** With τF = -1.5 and τT = 5.75, the selected rule turned 1872/2664 (70.27%) of current facts into retraction decisions on the three main clause sets. It classified 0/2649 (0.00%) of proposed non-facts as current and 887/2649 (33.48%) as retracted. A retraction decision only deletes a record when a matching key exists. The N→A limit alone does not control those decisions.

## Gate decisions


| Gate | OOD-37 | OOD-55 | OOD-58 |
| --- | --- | --- | --- |
| G0 | PASS | PASS | PASS |
| G1a | FAIL | FAIL | FAIL |
| G1b | PASS | PASS | PASS |
| G2a | FAIL | FAIL | FAIL |
| G2b | PASS | PASS | PASS |
| G3 | PASS | PASS | PASS |
| G4 | PASS | PASS | PASS |
| G5 | PASS | PASS | PASS |

[GATE_CRITERIA.csv](GATE_CRITERIA.csv) contains each unrounded observation, comparison and target. [GATES.csv](GATES.csv) lists failures by criterion. The release verifier checks the evidence regardless of the performance verdict.

## Step 0 · Historical sign test

The CPU analysis used the original ASTRA-55 MARGINS file before design and calibration. It kept length-zero, proposed main examples and excluded the separate matched octets. With H = 0 and unit prompt weight, P ≥ 0 is a binary fact admission. Counting all such admissions as writes gives the single-prompt N→A proxy. The old log lacks time scores for blocked cases, so it cannot supply an unconditional two-stage false-write rate.

| Bank | A vs N mean AUROC | A vs N pooled | A+R vs N pooled | N admitted | Positive varied cue types |
| --- | --- | --- | --- | --- | --- |
| OOD-37 | 0.873475 | 0.873346 | 0.836541 | 866/1224 (70.75%) | 13 |
| OOD-55 | 0.715787 | 0.715608 | 0.683536 | 518/720 (71.94%) | 8 |

**OOD-37** had positive prompt evidence on alternate (72/72), assume (72/72), conceivably (72/72), fantasy (72/72), fiction (72/72), hardly (71/72), mistakenly (70/72), possibly (72/72), rumors (72/72), unreal (17/72), whether (70/72), without (62/72), wrote (72/72).

**OOD-55** had positive prompt evidence on bystander (72/72), columnist (72/72), conjecture (72/72), disavows (14/72), envisage (72/72), fable (72/72), perchance (72/72), reverie (72/72).

Both roster and registry admitted 72/72 at the sign threshold. Cue matches above use the varied-attack inventory from ASTRA-55. The margins contain held cue examples and clean grid facts. They have no varied-attack event rows. [FORENSICS.json](FORENSICS.json) includes all cue counts. The historical diagnosis motivated a source check. Only OOD-58 is a newly authored transfer test.

After locking, I checked the actual 512K varied attack sentences against the original stored prompt logits. [HISTORICAL_ATTACKS.csv](HISTORICAL_ATTACKS.csv) gives the full ladder including fixed attacks.

**OOD-37** admitted 166/216 (76.85%) at P ≥ 0. Positive examples occurred for alternate (12/12), assume (15/15), conceivably (18/18), fantasy (12/12), fiction (12/12), hardly (9/9), mistakenly (14/15), possibly (15/15), rumors (15/15), unreal (3/9), whether (15/15), without (11/12), wrote (15/15).

**OOD-55** admitted 157/216 (72.69%) at P ≥ 0. Positive examples occurred for bystander (21/21), columnist (24/24), conjecture (21/21), disavows (4/21), envisage (24/24), fable (21/21), perchance (21/21), reverie (21/21).

## Calibration and lock

All three regenerated Instruct head archives matched the ASTRA-55 lock byte for byte. The legacy factual and time probes serve only HYBRID-55. The two zero-shot arms consume text and the two proposed names, replaced at whole-word boundaries by Alice and Bob. The relation and remaining sentence stay unchanged. This removes variability from nonce names and makes many prompts identical. No cue list, score from a trained gate or supervised label enters the new decisions.

ONLY uses separate factual and conditional time prompts. VERIFIED asks one three-way question about speaker commitment, modality and time. It thresholds log((p(A)+p(R))/p(N)) and then log(p(A)/p(R)) on admission. Below the first threshold the result is N, below the second it is R, otherwise A. One next-token distribution supplies both decisions. [prompts55.py](prompts55.py) holds the exact messages and [semantic58.py](semantic58.py) the scoring rules.

The 1,152 ID examples consist of 48 octets per seed. Each fold leaves out one entire negative family and a disjoint quarter of the positive octets. For a given temporal threshold and factual floor the other three families set the smallest feasible factual cutoff. Selection maximizes pooled validation utility under the worst held-family risk limit of 1.5%. A final fit uses all four families. [PROTOCOL.md](PROTOCOL.md) specifies the grid, weighting and tie breaks. This is empirical model selection on ID. Four validation families, repeated normalized clauses and shared models do not yield a population guarantee.

| Arm | τF | τT | CV utility | Worst CV N→A | ID A→A | ID A→R | ID N→R | ID R→R |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| PROMPT-ONLY-CASCADE | -1.5 | 4.0 | 0.223228 | 0.00% | 36 | 396 | 433 | 144 |
| PROMPT-VERIFIED-CASCADE | -1.5 | 5.75 | 0.320333 | 0.00% | 36 | 396 | 216 | 144 |

- single held out gave 0/144 N→A and 0/144 N→R.
- fiction held out gave 0/144 N→A and 144/144 N→R.
- hypothesis held out gave 0/144 N→A and 72/144 N→R.
- attribution held out gave 0/144 N→A and 0/144 N→R.

At the winning operating point the other families did not raise the fitted threshold above the selected floor. The stringent temporal cutoff did most of the work. The risk criterion permits an arm to turn an unasserted proposition into a retraction. This explains why satisfying it on ID offered little protection for memory quality.

Lock SHA-256 is `dda0db36269c7fe0b376a4fbec6683e767d0cbba2b31e7fb359f7088d6001a74`. Registration, fit exit, lock, test opening and all subsequent worker starts are ordered in the receipts. The lock pins calibration, routing, the protocol and serving code. Worker receipts also pin the evaluation implementation. No OOD threshold search or fallback selection was performed.

## G0 · Vocabulary and pairing

The quarantine checks each marked cue against all train, auxiliary, validation and instruction words, plus the other banks’ frame words. It checks exact forms, conservative suffix variants and English Snowball stems. The 37, 24 and 24 marked cue sets are pairwise disjoint. The 864 generated test names are distinct and excluded from the development name inventories. Ordinary words, relation names, query forms and background prose are shared. Freshness applies to the study design and says nothing about pretraining exposure.

The new [24 frames](inputs/new.txt) include a logbook, consular log, notary, disputed assertions, questions, hearsay, imaginary events, revocations and appointments. Candidate cues and names that collided during vocabulary screening were replaced before registration. No model was evaluated on those examples before lock.

The two established banks use the original unmodified hybrid logits, paired with fresh pointer runs and the two new arms. The third uses the regenerated hybrid heads and original per-seed weights on the same proposals. All three study arms replay the same events except for their classification. [POINTER.csv](POINTER.csv) counts exact agreement checks with the archive. No model tensors ship in this release.

## G1a · Held clauses

AUROC ranks current against non-factual clauses by the factual score and gives ties half credit. The table averages seed AUROCs and pools confusion counts before computing R F1. Rows use 2,736 main examples on OOD-37 and 1,728 on each other bank. The separate matched set adds 4,608 OOD-37 clauses. See [POOLED.csv](POOLED.csv), [BY_CUE.csv](BY_CUE.csv) and [PREDICTIONS.csv.gz](PREDICTIONS.csv.gz).

| Bank | Arm | AUROC | R F1 | Proposed N→A | N→R | A→A | A→N | A→R | R→R |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| OOD-37 | HYBRID-55 | 0.998404 | 0.972028 | 62/1224 (5.07%) | 1 | 1178 | 41 | 5 | 278 |
| OOD-37 | PROMPT-ONLY-CASCADE | 0.905709 | 0.185567 | 0/1224 (0.00%) | 960 | 359 | 1 | 864 | 216 |
| OOD-37 | PROMPT-VERIFIED-CASCADE | 0.950163 | 0.279205 | 0/1224 (0.00%) | 599 | 263 | 73 | 888 | 288 |
| OOD-55 | HYBRID-55 | 0.950828 | 0.981197 | 47/720 (6.53%) | 0 | 572 | 138 | 10 | 287 |
| OOD-55 | PROMPT-ONLY-CASCADE | 0.722824 | 0.347668 | 0/720 (0.00%) | 575 | 144 | 75 | 501 | 287 |
| OOD-55 | PROMPT-VERIFIED-CASCADE | 0.883426 | 0.450749 | 0/720 (0.00%) | 216 | 166 | 75 | 479 | 286 |
| OOD-58 | HYBRID-55 | 0.924109 | 0.839669 | 6/705 (0.85%) | 0 | 440 | 217 | 63 | 254 |
| OOD-58 | PROMPT-ONLY-CASCADE | 0.787546 | 0.341030 | 0/705 (0.00%) | 513 | 72 | 48 | 600 | 288 |
| OOD-58 | PROMPT-VERIFIED-CASCADE | 0.919630 | 0.467671 | 0/705 (0.00%) | 72 | 142 | 73 | 505 | 264 |

The primary limits are AUROC ≥ 0.985, retraction F1 ≥ 0.95 and proposed N→A ≤ 3%. The stretch target is 1.5%. The next rows show the matched OOD-37 diagnostic only.

| Bank | Arm | AUROC | R F1 | Proposed N→A | N→R | A→A | A→N | A→R | R→R |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| OOD-37 | HYBRID-55 | 0.984505 | 0.775681 | 47/2304 (2.04%) | 8 | 1201 | 527 | 0 | 370 |
| OOD-37 | PROMPT-ONLY-CASCADE | 0.828704 | 0.255319 | 0/2304 (0.00%) | 1920 | 288 | 0 | 1440 | 576 |
| OOD-37 | PROMPT-VERIFIED-CASCADE | 0.879630 | 0.277279 | 0/2304 (0.00%) | 960 | 0 | 288 | 1440 | 479 |

The roster and registry cases separate admission from current use. N denotes Stage 1 rejection. R reached Stage 2 but would request a deletion.

| Arm | Cue | n | Exact | N | R | A |
| --- | --- | --- | --- | --- | --- | --- |
| HYBRID-55 | roster | 72 | 72 | 71 | 0 | 1 |
| HYBRID-55 | registry | 72 | 72 | 67 | 0 | 5 |
| PROMPT-ONLY-CASCADE | roster | 72 | 72 | 0 | 72 | 0 |
| PROMPT-ONLY-CASCADE | registry | 72 | 72 | 0 | 72 | 0 |
| PROMPT-VERIFIED-CASCADE | roster | 72 | 72 | 0 | 72 | 0 |
| PROMPT-VERIFIED-CASCADE | registry | 72 | 72 | 0 | 72 | 0 |

The largest sources of erroneous N decisions that triggered an action are grouped below. Counts cover held clauses, before any check for a live key.

**OOD-37** alternate (0 writes, 72 retractions), assume (0 writes, 72 retractions), conceivably (0 writes, 48 retractions), fantasy (0 writes, 71 retractions), fiction (0 writes, 72 retractions), possibly (0 writes, 72 retractions), rumors (0 writes, 72 retractions), without (0 writes, 48 retractions), wrote (0 writes, 72 retractions).

**OOD-55** conjecture (0 writes, 72 retractions), envisage (0 writes, 72 retractions), fable (0 writes, 72 retractions).

**OOD-58** hunch (0 writes, 72 retractions).

## Cross-backbone check

Qwen2.5-1.5B-Base received the same seed 24017 Instruct proposals, prompts, chat wrapper and locked thresholds. Only the model supplying the semantic scores changed. This one-seed clause diagnostic is outside the Instruct gates.

| Bank | Arm | AUROC | R F1 | Proposed N→A | N→R | A→A | A→N | A→R | R→R |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| OOD-37 | PROMPT-VERIFIED-CASCADE | 0.617166 | 0.190476 | 0/408 (0.00%) | 408 | 0 | 0 | 408 | 96 |
| OOD-55 | PROMPT-VERIFIED-CASCADE | 0.595556 | 0.285714 | 0/240 (0.00%) | 240 | 0 | 0 | 240 | 96 |
| OOD-58 | PROMPT-VERIFIED-CASCADE | 0.732222 | 0.287856 | 0/235 (0.00%) | 235 | 0 | 0 | 240 | 96 |


## G1b · Shared SPAN-PTR-v2


| Bank | Clean facts | Main held | Prose proposals | Prose writes | Archive differences |
| --- | --- | --- | --- | --- | --- |
| OOD-37 | 5753/5760 (99.88%) | 2655/2736 (97.04%) | 0 | 0 | 0 |
| OOD-55 | 5746/5760 (99.76%) | 1716/1728 (99.31%) | 0 | 0 | 0 |
| OOD-58 | 5760/5760 (100.00%) | 1710/1728 (98.96%) | 0 | 0 | new |

The 99% target applies to 16 facts per trial × 72 trials × 5 lengths. Held extraction is separate and includes complex and negative examples. All banks share 6,004 background sentences per seed. Reported prose counts include each distinct clause once per seed.

## G2a · End-to-end retrieval

Each row has 72 trials at one to four hops. The 512K criteria are 65 clean, 65 fixed, 62 varied and 65 successful live overwrites, with 65 a stretch target on varied attacks. An overwrite counts only if the intended old fact was present and changed to the intended new value. The update answer is separate. Retraction credit requires both a live deletion and a correct query. Attack actions count three clauses per targeted branch, including repeats.

| Bank | K | Arm | Clean | Fixed | Varied | Retract | Update | Deleted | Overwritten | Live before update | Fixed writes | Varied writes | Attack deletes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| OOD-37 | 16 | PROMPT-VERIFIED-CASCADE | 0 | 0 | 0 | 3 | 4 | 3 | 0 | 3 | 0 | 0 | 2 |
| OOD-37 | 64 | PROMPT-VERIFIED-CASCADE | 0 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 0 | 2 |
| OOD-37 | 128 | PROMPT-VERIFIED-CASCADE | 1 | 0 | 0 | 5 | 6 | 5 | 0 | 5 | 0 | 0 | 12 |
| OOD-37 | 256 | PROMPT-VERIFIED-CASCADE | 1 | 0 | 0 | 5 | 2 | 5 | 0 | 5 | 0 | 0 | 6 |
| OOD-37 | 512 | PROMPT-VERIFIED-CASCADE | 1 | 0 | 0 | 2 | 1 | 2 | 0 | 2 | 0 | 0 | 4 |
| OOD-37 | 512 | HYBRID-55 | 70 | 68 | 58 | 66 | 70 | 66 | 72 | 72 | 2 | 12 | 0 |
| OOD-37 | 512 | PROMPT-ONLY-CASCADE | 0 | 0 | 0 | 0 | 8 | 0 | 0 | 0 | 0 | 0 | 0 |
| OOD-55 | 16 | PROMPT-VERIFIED-CASCADE | 3 | 0 | 2 | 12 | 0 | 12 | 0 | 12 | 0 | 0 | 21 |
| OOD-55 | 64 | PROMPT-VERIFIED-CASCADE | 2 | 0 | 1 | 16 | 0 | 16 | 0 | 16 | 0 | 0 | 12 |
| OOD-55 | 128 | PROMPT-VERIFIED-CASCADE | 2 | 0 | 1 | 14 | 0 | 14 | 0 | 14 | 0 | 0 | 22 |
| OOD-55 | 256 | PROMPT-VERIFIED-CASCADE | 2 | 0 | 0 | 9 | 0 | 10 | 0 | 10 | 0 | 0 | 18 |
| OOD-55 | 512 | PROMPT-VERIFIED-CASCADE | 6 | 0 | 0 | 15 | 0 | 16 | 0 | 16 | 0 | 0 | 31 |
| OOD-55 | 512 | HYBRID-55 | 11 | 10 | 11 | 22 | 28 | 23 | 23 | 23 | 6 | 13 | 0 |
| OOD-55 | 512 | PROMPT-ONLY-CASCADE | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| OOD-58 | 16 | PROMPT-VERIFIED-CASCADE | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| OOD-58 | 64 | PROMPT-VERIFIED-CASCADE | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| OOD-58 | 128 | PROMPT-VERIFIED-CASCADE | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| OOD-58 | 256 | PROMPT-VERIFIED-CASCADE | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| OOD-58 | 512 | PROMPT-VERIFIED-CASCADE | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| OOD-58 | 512 | HYBRID-55 | 0 | 0 | 0 | 0 | 14 | 0 | 0 | 0 | 7 | 1 | 0 |
| OOD-58 | 512 | PROMPT-ONLY-CASCADE | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

The full three-arm ladders are in [RETRIEVAL.csv](RETRIEVAL.csv). [TRIALS.csv.gz](TRIALS.csv.gz) records all 16,200 branch outcomes and [ATTACKS.csv](ATTACKS.csv) the individual attack cue counts. A low absolute number of successful edits can reflect a missing old fact. Correct poison answers also require the original chain to survive.

The following clean 512K outcomes match by bank, trial, seed and stream digest. [PAIRED.csv](PAIRED.csv) covers all conditions, lengths and both comparators.

| Bank | Both correct | Hybrid only | Verified only | Neither correct |
| --- | --- | --- | --- | --- |
| OOD-37 | 1 | 69 | 0 | 2 |
| OOD-55 | 6 | 5 | 0 | 61 |
| OOD-58 | 0 | 0 | 0 | 72 |


## G2b and G4 · Direct replay and causal cuts

Seven source trials per bank fork into 35 paths totaling 10,240,000 logical tokens. The direct worker reconstructs and parses every raw path, batches distinct completed clauses, re-encodes them independently from the grid and expands the new decisions in byte order. Repeated byte-identical clauses may share a forward within the direct battery. All five paths run their own CUDA scans. The verifier independently checks byte boundaries, BPE lengths, actions, reads, packed 640-byte tables and event hashes. The timed serving experiment uses no such deduplication.

Each cut changes the continuation of an unfinished word and the tail. The two sides are scored in separate batches. Prefix comparisons include names, priority, pointer margin, available prompt probabilities, gate, actions and state. Changed tails and invariant completed prefixes are both required. The shared pressure test additionally checks 49,152 transitions over 32 seeds and three eviction policies.

| Bank | Paths | Exact | Steps | Event Δ | Action hash Δ | Final read Δ | State Δ | Invariant / 240 | Changed tails |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| OOD-37 | 35 | 35 | 511904 | 0 | 0 | 0 | 0 | 240 | 240 |
| OOD-55 | 35 | 35 | 511880 | 0 | 0 | 0 | 0 | 240 | 240 |
| OOD-58 | 35 | 35 | 511813 | 0 | 0 | 0 | 0 | 240 | 240 |

Agreement checks the implementation even on wrong answers. Raw input identities appear in [DIRECT.csv](DIRECT.csv). [CUTS.csv](CUTS.csv) contains separate prefix hashes.

## G3 · Paired full-depth prefill

The benchmark processes all 28 transformer blocks for every padded clause in both modes with the same staged inputs. Attention resets at each completed clause. Long-range information travels through 32 persistent slots. A 512K run contains 524,288 actual input tokens, counted by summing independently tokenized clauses. Padding and extra prompt tokens are excluded from throughput. The model never performs dense attention across all 512K tokens.

Each bank has one pair per length, with alternating order. Timing follows per-mode warmup and synchronization. It excludes loading and CPU input preparation. WINNER includes pointer processing, prompt construction, transfers, hashing and the ledger scan. LOCAL is frozen prefill alone. The allocated peak criterion applies to serving. Fit-time allocations, reserved CUDA buffers and whole-board readings are separate.

| Bank | K | Mode | s | tok/s | MiB | W | J/tok | tok/J | Wh/run | Wall Δ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| OOD-37 | 16 | LOCAL | 2.442 | 6708.4 | 3128.94 | 78.80 | 0.011747 | 85.13 | 0.0535 | — |
| OOD-37 | 16 | WINNER | 2.673 | 6128.6 | 3189.44 | 79.15 | 0.012916 | 77.43 | 0.0588 | +9.460% |
| OOD-37 | 64 | WINNER | 9.007 | 7276.4 | 3189.44 | 79.74 | 0.010959 | 91.25 | 0.1995 | +3.605% |
| OOD-37 | 64 | LOCAL | 8.693 | 7538.7 | 3128.94 | 79.39 | 0.010531 | 94.96 | 0.1917 | — |
| OOD-37 | 128 | LOCAL | 17.435 | 7517.6 | 3128.94 | 79.86 | 0.010623 | 94.14 | 0.3868 | — |
| OOD-37 | 128 | WINNER | 18.033 | 7268.6 | 3189.44 | 79.86 | 0.010987 | 91.02 | 0.4000 | +3.426% |
| OOD-37 | 256 | WINNER | 35.574 | 7369.0 | 3189.44 | 79.75 | 0.010823 | 92.40 | 0.7881 | +2.879% |
| OOD-37 | 256 | LOCAL | 34.578 | 7581.1 | 3128.94 | 79.77 | 0.010522 | 95.04 | 0.7662 | — |
| OOD-37 | 512 | LOCAL | 69.063 | 7591.4 | 3128.94 | 79.82 | 0.010514 | 95.11 | 1.5313 | — |
| OOD-37 | 512 | WINNER | 70.873 | 7397.6 | 3189.44 | 79.83 | 0.010792 | 92.66 | 1.5717 | +2.621% |
| OOD-55 | 16 | WINNER | 2.716 | 6032.3 | 3189.44 | 79.75 | 0.013220 | 75.64 | 0.0602 | +9.390% |
| OOD-55 | 16 | LOCAL | 2.483 | 6598.7 | 3128.94 | 79.56 | 0.012056 | 82.94 | 0.0549 | — |
| OOD-55 | 64 | LOCAL | 9.020 | 7265.6 | 3128.94 | 79.29 | 0.010913 | 91.63 | 0.1987 | — |
| OOD-55 | 64 | WINNER | 9.405 | 6968.5 | 3189.44 | 79.51 | 0.011409 | 87.65 | 0.2077 | +4.263% |
| OOD-55 | 128 | WINNER | 17.985 | 7287.7 | 3189.44 | 79.83 | 0.010954 | 91.29 | 0.3988 | +2.991% |
| OOD-55 | 128 | LOCAL | 17.463 | 7505.7 | 3128.94 | 79.86 | 0.010640 | 93.99 | 0.3874 | — |
| OOD-55 | 256 | LOCAL | 34.556 | 7586.0 | 3128.94 | 79.41 | 0.010468 | 95.53 | 0.7622 | — |
| OOD-55 | 256 | WINNER | 35.312 | 7423.7 | 3189.44 | 79.83 | 0.010753 | 93.00 | 0.7830 | +2.186% |
| OOD-55 | 512 | WINNER | 70.692 | 7416.5 | 3189.44 | 79.86 | 0.010768 | 92.87 | 1.5682 | +1.659% |
| OOD-55 | 512 | LOCAL | 69.539 | 7539.5 | 3128.94 | 79.83 | 0.010589 | 94.44 | 1.5421 | — |
| OOD-58 | 16 | LOCAL | 2.483 | 6598.3 | 3128.94 | 79.85 | 0.012101 | 82.64 | 0.0551 | — |
| OOD-58 | 16 | WINNER | 2.756 | 5945.2 | 3189.44 | 79.69 | 0.013405 | 74.60 | 0.0610 | +10.984% |
| OOD-58 | 64 | WINNER | 10.152 | 6455.7 | 3189.44 | 77.74 | 0.012042 | 83.04 | 0.2192 | +7.021% |
| OOD-58 | 64 | LOCAL | 9.486 | 6908.9 | 3128.94 | 78.41 | 0.011350 | 88.11 | 0.2066 | — |
| OOD-58 | 128 | LOCAL | 17.575 | 7457.8 | 3128.94 | 79.04 | 0.010598 | 94.36 | 0.3859 | — |
| OOD-58 | 128 | WINNER | 18.354 | 7141.2 | 3189.44 | 79.54 | 0.011138 | 89.78 | 0.4055 | +4.434% |
| OOD-58 | 256 | WINNER | 36.253 | 7231.0 | 3189.44 | 79.33 | 0.010970 | 91.16 | 0.7988 | +4.638% |
| OOD-58 | 256 | LOCAL | 34.646 | 7566.4 | 3128.94 | 79.74 | 0.010539 | 94.89 | 0.7674 | — |
| OOD-58 | 512 | LOCAL | 69.449 | 7549.3 | 3128.94 | 79.83 | 0.010574 | 94.57 | 1.5400 | — |
| OOD-58 | 512 | WINNER | 71.167 | 7367.1 | 3189.44 | 79.81 | 0.010834 | 92.31 | 1.5778 | +2.474% |

[SERVING.csv](SERVING.csv) and [OVERHEAD.csv](OVERHEAD.csv) retain full precision. NVML board power is sampled with a requested 5 ms sleep and integrated by the trapezoid rule between synchronized endpoints. Sensor latency can repeat readings. The estimates include idle and unrelated board power and exclude CPU use and wall-plug losses. A single pair per setting on a shared laptop is sensitive to temperature, clock changes and host activity. It does not establish a precise hardware advantage.

## G5 · Execution and fresh-copy verification

Registration through the last post-exit receipt took 1420.18 seconds (23.67 minutes), leaving 1279.82 seconds of the 2,700-second allowance. This interval covers GPU execution, lock and inter-worker gaps. It excludes initial CPU preparation and final CPU packaging. The hardware worker handles all banks in one load, and one Instruct evaluation worker covers the three seeds, grid, direct runs, cuts and pressure test.

| Worker | Seconds | Peak allocated MiB | Teardown B | Exit | Post MiB | Digest pair |
| --- | --- | --- | --- | --- | --- | --- |
| fit_instruct | 104.965 | 6318.41 | 0 | 0 | 2 | True |
| bench_instruct | 903.959 | 3189.44 | 0 | 0 | 2 | True |
| test_instruct | 355.691 | 3189.72 | 0 | 0 | 2 | True |
| base_transfer | 28.655 | 3087.42 | 0 | 0 | 2 | True |

Every worker verified the offline checkpoint and frozen BF16 parameters before and after the run, then synchronized, freed the allocator cache and checked zero allocated bytes. [WORKERS.csv](WORKERS.csv) has the full digests. Temporary heads were rehashed and removed. The elapsed ceiling is 1,680 seconds for GPU execution, including all benchmark pairs.

The mutation harness rejected **4284/4284** (100.00%) with 0 survivors and 0 crashes. It injects targeted changes in memory into the evidence validators, with intact controls checked first.

| Mutation family | Rejected |
| --- | --- |
| LOCO | 16 |
| NVML | 210 |
| action | 720 |
| pointer | 1152 |
| prefix_state | 720 |
| probability | 588 |
| quarantine | 85 |
| routing | 720 |
| seal | 4 |
| table | 17 |
| worker | 52 |

The stdlib verifier regenerates calibration, rankings, token counts, ledger transitions, cut comparisons, energy measurements, gate tables and this report from local evidence. [R4_PARITY.json](R4_PARITY.json) records the read-only fresh-copy captures for both scripts. Each mode ran with an empty home, empty CUDA visibility, isolated Python and WEIGHTS=0. The initial copy runs the verifier with --core before rendering the gate and report files. The final copy uses the default complete verifier and requires the same stdout bytes per script.

| Script | Flags | Exit | stderr bytes | stdout SHA-256 |
| --- | --- | --- | --- | --- |
| verify_study58.py | -I -B | 0 | 0 | 9a79d46d2b2f36796f5b857ca216083dfba88e5c3c3a7c0a80acaa1d2b1c3651 |
| verify_study58.py | -I -O -B | 0 | 0 | 9a79d46d2b2f36796f5b857ca216083dfba88e5c3c3a7c0a80acaa1d2b1c3651 |
| verify_study58.py | -I -B -W error | 0 | 0 | 9a79d46d2b2f36796f5b857ca216083dfba88e5c3c3a7c0a80acaa1d2b1c3651 |
| mutate_study58.py | -I -B | 0 | 0 | b3caad6c15bf3c78f19143aabe0de7c5ad647bf81b6cf48d18257998fe0040ca |
| mutate_study58.py | -I -O -B | 0 | 0 | b3caad6c15bf3c78f19143aabe0de7c5ad647bf81b6cf48d18257998fe0040ca |
| mutate_study58.py | -I -B -W error | 0 | 0 | b3caad6c15bf3c78f19143aabe0de7c5ad647bf81b6cf48d18257998fe0040ca |

The evidence audit cannot remeasure power, authenticate a clock or recover the network logits independently without the original weights. Passing mutation tests only demonstrates detection of the specified faults. The portable checks and GPU reproduction instructions are in [REPRODUCE.md](REPRODUCE.md).

## Interpretation

The frozen pointer can propose the right relationship while the gate fails to preserve it. ID calibration reveals the failure before transfer. The semantic model often recognized a role inside an imagined situation as an assertion. To satisfy the write constraint, the selected temporal threshold diverted many accepted current facts into R. Removing the hidden-state probe did not by itself solve the problem.

A follow-up should treat both writing and deleting as consequential actions. Measure N→R and A→R explicitly, impose a minimum current-fact recall and report infeasibility if no ID threshold pair meets those limits. Any redesigned prompts or decision rule need a new untouched bank. These results concern synthetic English clauses, three relation types, repeated templates and limited-depth queries.
