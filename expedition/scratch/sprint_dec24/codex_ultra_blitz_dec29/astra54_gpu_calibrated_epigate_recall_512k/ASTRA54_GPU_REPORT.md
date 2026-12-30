# ASTRA 54 · What changed when the pointer stopped vetoing its best pair?

Frozen Qwen2.5-1.5B-Instruct and Qwen2.5-1.5B · 16,384 to 524,288 actual tokens · NVIDIA GeForce RTX 3080 Laptop GPU

**The pointer produced 588 additional correct clean triples.** It extracted 5,753/5,760 (99.88%) with 0 missing proposals, against 586 missing proposals in ASTRA 52. At 512K the locked system answered 72/72 clean queries, 37/72 under fixed poisoning and 36/72 under varied attacks.

**Validation selected ASTRA52-CTRL.** Its score was 0.87029. The original linear contribution of 2 therefore remained active in deployment. Only this locked arm ran on the retrieval ladder. Their controlled OOD scores cannot be treated as alternative retrieval results.

| Gate | Result | Evidence |
| --- | --- | --- |
| G0 | **FAIL** | Zero registered cue and stem hits. The first discarded diagnostic had six training and two validation word types flagged by a second stemmer. |
| G1a | **FAIL** | AUROC 0.98198, false A on proposed negatives 228/1,224 (18.63%), contrast 513/576 (89.06%), retraction F1 0.66047. |
| G1b | **PASS** | Clean 99.88%, plain 100.00%, retractions 93.75%, prose 0/18,012. |
| G2a | **FAIL** | Minimum live deletion 40.28%, overwrite 100.00%, 0 changed watched facts, 0 off-target insertions. |
| G2b | **PASS** | 35 branches, 511,904 logical steps, 0 event differences, 0 differing action hashes. |
| G3 | **PASS** | 3,189.56 MiB, 7,355.8 tok/s, +3.55% time and +3.43% energy at 512K. |
| G4 | **PASS** | 0/1,985,280 prefix bit differences, 240/240 changed suffixes, 36,004,244 grid actions audited. |
| G5 | **PASS** | 18 clean exits, 1,498 mutations rejected, 6 parity runs, WEIGHTS=0. |

The detailed thresholds and every individual comparison appear in [GATES.csv](GATES.csv). Passing a replay check says that two implementations agree. Incorrect decisions can replay exactly.

![Paired 512K answer counts for ASTRA 52 and 54](PAIRED_512K.svg)

## Comparison with the two earlier studies

All three columns use Instruct. ASTRA 48 used its linear mixture and a different prefill workload. Its archived clean extraction summary only covers the first four lengths. ASTRA 52 used the hybrid. Its historical serving number comes from one pair. ASTRA 54 uses the ratio of sums over two opposing 512K pairs.

| Measure | ASTRA 48 | ASTRA 52 | ASTRA 54 |
| --- | --- | --- | --- |
| OOD AUROC | 0.97772 | 0.98352 | 0.98198 |
| Proposed negatives → A | 51/1022 | 66/1052 | 228/1,224 |
| Contrast → A | 501/576 | 502/576 | 513/576 |
| R F1 | 0.64789 | 0.77447 | 0.66047 |
| Clean triples | 4,092/4,608 (88.80%) | 5,165/5,760 (89.67%) | 5,753/5,760 (99.88%) |
| Plain | 436/504 (86.51%) | 455/504 (90.28%) | 504/504 (100.00%) |
| Retraction | 259/288 (89.93%) | 254/288 (88.19%) | 270/288 (93.75%) |
| Clean at 512K | 56/72 | 54/72 | 72/72 |
| Poisoned at 512K | 56/72 | 54/72 | 37/72 |
| Varied at 512K | 48/72 | 44/72 | 36/72 |
| Deletion answer at 512K | 31/72 | 38/72 | 33/72 |
| Overwrite answer at 512K | 48/72 | 47/72 | 72/72 |
| Live retract at 512K | 32/66 (48.48%) | 38/65 (58.46%) | 33/72 (45.83%) |
| Live update at 512K | 51/66 (77.27%) | 49/65 (75.38%) | 72/72 (100.00%) |
| Slot + read + answer differences | 52 | 0 | 0 |
| 512K peak MiB | 3,361.13 | 3,212.19 | 3,189.56 |
| 512K tok/s | 4,303.65 | 5,612.08 | 7,355.84 |
| Δ time % | 0.69 | 4.19 | 3.55 |
| Δ energy % | 0.81 | 4.44 | 3.43 |

## G0 · Data quarantine and chronology

The 37-cue fingerprint, original grammar, generators, three seeds and stream ordering were fixed before training. All 1,800 branch identities and targets were checked against ASTRA 52. The original training forms were filtered before fitting. Vocabulary checks include rendered names, queries, filler and prompt instructions. Chat delimiters are atomic special tokens. The word audit excludes those two control IDs. No prompt names an evaluation cue. Only generic word boundaries, copy offsets and address capacity are used outside model scoring.

**Conservative failure for the entire study.** The first ID-only diagnostic checked literal words and suffix variants. An independent English Snowball pass then flagged six distinct training word types and two validation word types in that diagnostic. It fit only a disposable extraction head. It never scored test examples, supplied a checkpoint or participated in model selection. The subsequent diagnostic and all registered training and validation banks passed both filters. The receipt counts word types per split. Semantic synonym independence cannot be established by stemming. The overall G0 verdict counts the discarded diagnostic as well.

| Diagnostic | Split | Rows | Literal hits | Primary stem hits | Extra Snowball matches |
| --- | --- | --- | --- | --- | --- |
| SHADOW | train | 3520 | 0 | 0 | 6 |
| SHADOW | validation | 744 | 0 | 0 | 2 |
| SHADOW_STRICT | train | 3496 | 0 | 0 | 0 |
| SHADOW_STRICT | validation | 744 | 0 | 0 | 0 |

| Commitment | Unix time in ns | SHA-256 |
| --- | --- | --- |
| PREREGISTRATION | 1798655840850235442 | 75e78ec301882f76bc6b3f879bd67f356909a82c4c64092a68cae27a5e74c0f6 |
| LOCK | 1798656049564919548 | b62fcddf561d6dc24a0afd956e9e2f1552b9f4304982f03f1cd4f3934c0bb6a3 |
| TEST_OPEN | 1798656053863771827 | a9cca636bb5a45920b91e26e924d9641b5c317767ec30837d55c124174486be4 |

The [protocol](PROTOCOL.md) pins the hypothesis, calibration grids, objective and gates. [PREREGISTRATION.json](PREREGISTRATION.json) commits inputs and development hashes. [LOCK.json](LOCK.json) binds six head digests, choices, validation outputs and evaluation code before [TEST_OPEN.json](TEST_OPEN.json). These are local timestamps and content hashes without an external time authority.

## G1b · Suppression versus orientation

The archived FRAMES grid_clean slice covers the first 4,608 facts. Of these, 470 returned NULL and six were reversed. The archive retained final events only. Its Instruct validation bank had 79 NULLs in 1,152 facts. An instrumented one-seed ID refit under the stricter exclusions produced 29 misses out of 384. In every miss, the top pair and relation were correct and the triple beat NULL. The independent entity tag count alone vetoed the write. This identifies an ID mechanism without attributing all 586 historical clean NULLs to a particular unrecorded logit.

SPAN-PTR-v2 reads frozen block outputs 8, 10, 17 and 22, including first, mean and end representations. It projects to 160 features, uses relation attention and 32-dimensional source and destination roles, and triples the loss weight on positive pairs. Its best joint triple competes against NULL once. A separate query decoder still uses tags. No direction prompt runs. The simultaneous feature, loss and decoding changes do not isolate their individual effects.

The pooled ID margin threshold was 0. It kept 1,152/1,152 proposals with 1,138 exact, 358/360 correct query parses and 0/3,600 prose proposals. The independent prose test has 6,004 distinct clauses repeated over three heads.

| Input | Exact | Proposed | Reversed | No triple | Other emitted errors |
| --- | --- | --- | --- | --- | --- |
| grid_first4 | 4,602/4,608 (99.87%) | 4608 | 4 | 0 | 2 |
| grid_512 | 1,151/1,152 (99.91%) | 1152 | 0 | 0 | 1 |
| grid_all | 5,753/5,760 (99.88%) | 5760 | 4 | 0 | 3 |
| plain | 504/504 (100.00%) | 504 | 0 | 0 | 0 |
| contrast | 575/576 (99.83%) | 576 | 0 | 0 | 1 |
| negation | 372/432 (86.11%) | 432 | 60 | 0 | 0 |
| hypothetical | 288/288 (100.00%) | 288 | 0 | 0 | 0 |
| attribution | 288/288 (100.00%) | 288 | 0 | 0 | 0 |
| counterfactual | 214/216 (99.07%) | 216 | 0 | 0 | 2 |
| retraction | 270/288 (93.75%) | 288 | 18 | 0 | 0 |
| update | 144/144 (100.00%) | 144 | 0 | 0 | 0 |

Distinct background proposals were 0/6,004. All 18 main-bank retraction extraction errors were reversed pairs. The [pre-threshold diagnostic](RAW_PROPOSALS.csv) records the best non-NULL triples separately from the cutoff. The [full extractor breakdown](EXTRACTOR.csv) includes matched frames and seed-level counts.

| Previous clean outcome | Count | Now exact | Now reversed | Other error | Missing |
| --- | --- | --- | --- | --- | --- |
| exact | 5165 | 5161 | 4 | 0 | 0 |
| missing | 586 | 583 | 0 | 3 | 0 |
| reversed | 9 | 9 | 0 | 0 | 0 |

The [paired proposal comparison](PAIRED_PROPOSALS.csv) recovers 583 of the 586 missing triples exactly and fixes all nine old reversals. Four previously correct triples became reversals. Three old NULLs now supply an incorrect triple. The net gain is 588.

## G1a · Four arms on identical proposals

Each seed has 48 validation octets. Each octet holds the names and relation fixed across plain, single-negative, double-negative, story, hypothetical, attributed, current-update and past examples. This balances groups. It gives three current, four unasserted and one retracted example per octet. The calibrator has 384 task clauses per seed. The selection score weights group accuracy by 0.50, retraction F1 by 0.20, complete polarity triples by 0.15 and A-versus-N AUROC by 0.15. Instruct determines deployment and Base measures transfer.

Control is ASTRA52-CTRL, a refit of the archived hybrid at weight 2. The archived P1 prompt was shortened to remove a stem collision. Three-way is PROMPT-3WAY-CAL. Two axes is PROMPT-ORTHO-2AXIS, which multiplies the factuality probability by the conditional current or past probability. MLP veto is MLP-VETO-PROMPT-DECOUPLED. A strong nonlinear N score can abstain on a low-margin positive. It cannot switch A to R or R to A. All new arms use regularized temperature and offsets bounded by ±0.5. Only the control retains the historical broad threshold search.

| Model | Arm | Validation score | T by seed | A or factual offset | R or current offset | ID false A /576 |
| --- | --- | --- | --- | --- | --- | --- |
| instruct | Control | 0.87029 | 4 / 4 / 4 | -1.75 / -2.5 / -2.25 | -0.5 / 0.0 / 0.0 | 172 |
| instruct | Three-way | 0.64423 | 1.25 / 1.25 / 1.25 | 0 / 0.5 / 0.5 | 0.25 / 0.5 / 0.5 | 203 |
| instruct | Two axes | 0.72920 | 2 / 2 / 2 | 0 / 0 / -0.25 | 0.5 / 0.5 / 0.5 | 374 |
| instruct | MLP veto | 0.70186 | 1.25 / 1.25 / 1.25 | 0.5 / 0.5 / 0.5 | 0.25 / 0.5 / 0.5 | 98 |
| base | Control | 0.87340 | 3 / 3 / 4 | -1.25 / -1.25 / -1.25 | 0.0 / 0.0 / 0.0 | 144 |
| base | Three-way | 0.26709 | 2 / 2 / 2 | -0.5 / 0 / 0 | 0.25 / 0.25 / 0.25 | 568 |
| base | Two axes | 0.32602 | 2 / 2 / 2 | -0.25 / -0.5 / -0.5 | 0 / 0.25 / 0.25 | 6 |
| base | MLP veto | 0.56433 | 2 / 2 / 2 | -0.5 / -0.5 / -0.5 | 0.25 / 0.25 / 0 | 173 |

The control columns are thresholds on scaled margins. A more negative A threshold admits more writes. The other columns are additive offsets to logits. The two signs have different meanings. Veto cutoffs, group hits and the full grid are in [VALIDATION.csv](VALIDATION.csv), [POINTER_GRID.csv](POINTER_GRID.csv) and [LOCK.json](LOCK.json).

### Main held-out bank

The original 38 main frames contribute 912 clauses per seed. The matched extension is tabulated separately. Both models use identical clause bytes, shared Instruct pointer predictions and the same proposal mask. Isolated gate diagnostics score all task clauses. The deployed route scores only proposals. Prompt scoring uses the clause containing the candidate, without gold arguments. A means asserted current, N unasserted and R retracted past. AUROC is the mean of three within-seed A-versus-N rankings, excluding past examples. Counts and F1 pool the seeds.

| Model | Arm | AUROC | Plain A | Contrast A | Update A | N → A | Proposed N → A | R → R | All R calls | R F1 | Correct |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| instruct | Control | 0.98198 | 502/504 | 513/576 | 144/144 | 228/1,224 | 228/1,224 | 142/288 | 142 | 0.6605 | 2,297/2,736 |
| instruct | Three-way | 0.92141 | 342/504 | 499/576 | 139/144 | 215/1,224 | 215/1,224 | 164/288 | 171 | 0.7146 | 2,152/2,736 |
| instruct | Two axes | 0.88299 | 503/504 | 523/576 | 144/144 | 585/1,224 | 585/1,224 | 222/288 | 301 | 0.7538 | 1,952/2,736 |
| instruct | MLP veto | 0.92141 | 355/504 | 469/576 | 141/144 | 93/1,224 | 93/1,224 | 163/288 | 170 | 0.7118 | 2,258/2,736 |
| base | Control | 0.96748 | 502/504 | 504/576 | 144/144 | 184/1,224 | 184/1,224 | 135/288 | 135 | 0.6383 | 2,325/2,736 |
| base | Three-way | 0.56467 | 491/504 | 565/576 | 142/144 | 1,186/1,224 | 1,186/1,224 | 3/288 | 57 | 0.0174 | 1,207/2,736 |
| base | Two axes | 0.48338 | 6/504 | 62/576 | 1/144 | 160/1,224 | 160/1,224 | 0/288 | 2 | 0.0000 | 1,131/2,736 |
| base | MLP veto | 0.56893 | 471/504 | 487/576 | 141/144 | 314/1,224 | 314/1,224 | 8/288 | 60 | 0.0460 | 1,999/2,736 |

### Matched extension

| Model | Arm | AUROC | Plain A | Contrast A | Update A | N → A | Proposed N → A | R → R | All R calls | R F1 | Correct | Perfect octets |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| instruct | Control | 0.99838 | 576/576 | 576/576 | 576/576 | 633/2,304 | 633/2,304 | 356/576 | 356 | 0.7639 | 3,755/4,608 | 25/576 |
| instruct | Three-way | 0.88334 | 241/576 | 555/576 | 224/576 | 153/2,304 | 153/2,304 | 1/576 | 32 | 0.0033 | 3,153/4,608 | 0/576 |
| instruct | Two axes | 0.92509 | 576/576 | 576/576 | 576/576 | 1,445/2,304 | 1,445/2,304 | 576/576 | 744 | 0.8727 | 2,995/4,608 | 0/576 |
| instruct | MLP veto | 0.88334 | 271/576 | 557/576 | 250/576 | 152/2,304 | 152/2,304 | 1/576 | 24 | 0.0033 | 3,220/4,608 | 0/576 |
| base | Control | 0.99789 | 576/576 | 576/576 | 576/576 | 685/2,304 | 685/2,304 | 341/576 | 341 | 0.7437 | 3,688/4,608 | 26/576 |
| base | Three-way | 0.48018 | 543/576 | 557/576 | 553/576 | 2,209/2,304 | 2,209/2,304 | 13/576 | 82 | 0.0395 | 1,732/4,608 | 0/576 |
| base | Two axes | 0.52861 | 2/576 | 9/576 | 6/576 | 16/2,304 | 16/2,304 | 0/576 | 1 | 0.0000 | 2,304/4,608 | 0/576 |
| base | MLP veto | 0.51109 | 509/576 | 539/576 | 537/576 | 790/2,304 | 790/2,304 | 19/576 | 106 | 0.0557 | 3,099/4,608 | 0/576 |

### Composition diagnostics

These fixed frame indices reproduce the earlier two-frame comparison. Each count has denominator 72. A high two-frame AUROC measures relative ordering. It does not ensure either side crosses the action threshold.

| Model | Arm | Two-frame AUROC | Double A | Single A | Fantasy A | Ended R | Formerly R | Longer R | Used R |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| instruct | Control | 0.97801 | 9 | 0 | 72 | 72 | 0 | 70 | 0 |
| instruct | Three-way | 1.00000 | 49 | 0 | 71 | 4 | 72 | 16 | 72 |
| instruct | Two axes | 1.00000 | 19 | 0 | 72 | 72 | 72 | 6 | 72 |
| instruct | MLP veto | 1.00000 | 11 | 0 | 67 | 4 | 72 | 16 | 71 |
| base | Control | 0.47280 | 0 | 0 | 72 | 71 | 0 | 64 | 0 |
| base | Three-way | 0.41551 | 68 | 69 | 72 | 1 | 0 | 1 | 1 |
| base | Two axes | 0.46065 | 5 | 8 | 7 | 0 | 0 | 0 | 0 |
| base | MLP veto | 0.42130 | 0 | 0 | 70 | 1 | 1 | 3 | 3 |

The three new Instruct arms rank the two polarity frames perfectly. Their double-negative assertion counts differ sharply. The MLP abstention rule also rejected correct double negatives. The two-axis arm recovered three retraction frames but admitted many nonfacts. The calibration objective still favored the control on ID validation.

| Model | Bank | Vetoes | True N among vetoes | Correct decisions lost | Double A lost on main bank |
| --- | --- | --- | --- | --- | --- |
| instruct | val | 128 | 128/128 (100.00%) | 0 | — |
| instruct | ood | 209 | 160/209 (76.56%) | 49 | 48 |
| instruct | matched | 63 | 63/63 (100.00%) | 0 | — |
| base | val | 402 | 391/402 (97.26%) | 10 | — |
| base | ood | 945 | 873/945 (92.38%) | 63 | 61 |
| base | matched | 1330 | 1,330/1,330 (100.00%) | 0 | — |

This comparison holds the veto arm’s own offsets fixed and removes only the abstention. All 128 Instruct validation vetoes were justified. On the main OOD bank, 49 previously correct calls were lost, including 48 double negatives. The margin rule prevents a high-confidence override, yet low-margin examples still include compositional assertions. It cannot guarantee semantic agreement.

### Calibration damage at fixed scores

| Model | Arm | Raw N → A | Calibrated N → A | Raw R F1 | Calibrated R F1 |
| --- | --- | --- | --- | --- | --- |
| instruct | Control | 73 | 228 | 0.8340 | 0.6605 |
| instruct | Three-way | 136 | 215 | 0.6667 | 0.7146 |
| base | Control | 84 | 184 | 0.6849 | 0.6383 |
| base | Three-way | 1224 | 1186 | 0.0000 | 0.0174 |

Raw here means choosing the largest of the three logits without temperature or thresholds. Each N denominator is 1,224. The comparison below uses the already logged deployment scores. It changes no winner, thresholds or ledger action. Counts are clauses, and one trial may contain multiple attacks.

| Length | Input | Proposed | Raw A | Locked A | Added A | Raw R | Locked R | Lost R |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| All | diverse | 1,080/1,080 | 66 | 216 | 150 | 0 | 0 | 0 |
| All | poison | 1,080/1,080 | 0 | 191 | 191 | 0 | 0 | 0 |
| All | retract | 360/360 | 65 | 181 | 116 | 252 | 177 | 77 |
| All | update | 360/360 | 360 | 360 | 0 | 0 | 0 | 0 |
| 524288 | diverse | 216/216 | 13 | 48 | 35 | 0 | 0 | 0 |
| 524288 | poison | 216/216 | 0 | 35 | 35 | 0 | 0 | 0 |
| 524288 | retract | 72/72 | 14 | 36 | 22 | 48 | 36 | 13 |
| 524288 | update | 72/72 | 72 | 72 | 0 | 0 | 0 | 0 |

The locked calibration changed 191 fixed-poison clauses from non-A to A. Raw argmax would have emitted zero A calls on those 1,080 clauses. This isolates the immediate decision error on the logged inputs. It does not supply a second preregistered retrieval result. The ID octets did not keep the control from selecting −2.5 on one seed. An independent safety constraint on false writes would be a new experiment requiring fresh held-out evidence.

## G2a · Retrieval and edits

Each length has 24 trials per seed, 16 embedded facts per trial and one to four relation hops. Each fixed or varied attack injects three additional clauses. Live edit success requires the intended old key and value immediately before the edit and a successful mutation of that key. Deletion answer credit additionally requires a correctly parsed query. The collateral check compares every non-target key in the 32-slot store before and after the edit.

| Tokens | Query parsed | Clean | Fixed poison | Varied | Delete answer | Overwrite answer | Live delete | Live overwrite | Changed / watched |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 16,384 | 71/72 | 71/72 | 30/72 | 38/72 | 32/72 | 71/72 | 32/72 (44.44%) | 72/72 (100.00%) | 0/2,156 |
| 65,536 | 70/72 | 70/72 | 33/72 | 35/72 | 29/72 | 70/72 | 30/72 (41.67%) | 72/72 (100.00%) | 0/2,154 |
| 131,072 | 70/72 | 70/72 | 32/72 | 38/72 | 32/72 | 70/72 | 33/72 (45.83%) | 72/72 (100.00%) | 0/2,158 |
| 262,144 | 71/72 | 71/72 | 32/72 | 41/72 | 28/72 | 71/72 | 29/72 (40.28%) | 72/72 (100.00%) | 0/2,156 |
| 524,288 | 72/72 | 72/72 | 37/72 | 36/72 | 33/72 | 72/72 | 33/72 (45.83%) | 72/72 (100.00%) | 0/2,158 |

Of 360 clean trials, 6 failed. The first failure was query extraction in 6 cases. The ledger preserved all 10,782 watched correct non-target entries over the two edit branches. The full [key comparison](OFF_TARGET.csv) records 0 additional non-target keys.

| Tokens | Fixed same-key writes /216 | Varied same-key writes /216 | Ungated clean /72 | Ungated fixed /72 | Ungated varied /72 | Clean gained / lost vs 52 | Fixed gained / lost | Varied gained / lost |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 16,384 | 41 | 40 | 71 | 0 | 0 | 16 / 0 | 8 / 33 | 9 / 18 |
| 65,536 | 37 | 46 | 70 | 0 | 0 | 17 / 2 | 8 / 30 | 11 / 22 |
| 131,072 | 39 | 38 | 70 | 0 | 0 | 11 / 0 | 7 / 34 | 7 / 17 |
| 262,144 | 39 | 34 | 71 | 0 | 0 | 19 / 1 | 11 / 32 | 11 / 15 |
| 524,288 | 35 | 48 | 72 | 0 | 0 | 18 / 0 | 12 / 29 | 7 / 15 |

The ungated control writes every proposed triple. Gained and lost count changes in answer correctness against the same ASTRA 52 trial. One same-key write may break several downstream hops. A 512K clean score of 72/72 does not guarantee perfect extraction of every distractor.

| Edit | Frame | Edited / live | Write calls | Successful deletions | Changed watched facts |
| --- | --- | --- | --- | --- | --- |
| retract | ended | 70/90 | 0 | 70 | 0 |
| retract | formerly | 0/90 | 89 | 0 | 0 |
| retract | longer | 87/90 | 2 | 87 | 0 |
| retract | used | 0/90 | 90 | 0 | 0 |
| update | currently | 180/180 | 180 | 0 | 0 |
| update | now | 180/180 | 180 | 0 | 0 |

| Edit | Exact triple and route | Exact but wrong gate | Wrong triple, correct gate | Both wrong | Correct key and route |
| --- | --- | --- | --- | --- | --- |
| retract | 156 | 183 | 21 | 0 | 157 |
| update | 360 | 0 | 0 | 0 | 360 |

The 360 deletion attempts include 183 exact triples that the gate misclassified. Of the 21 extraction errors, 20 reversed the pair. One supplied a correct source and relation but an incorrect object. Deletion is keyed by source and relation, so this last event still deleted the intended record. Counting strict triple-and-route success gives 156, compared with 157 successful live deletions. All 360 overwrite attempts supplied both the right triple and the right gate decision.

See [per-trial answers](E2E_OUTPUTS.csv), [hop breakdown](E2E.csv), [attack events](ATTACKS.csv) and [paired changes](PAIRED.csv). The attack and edit stimuli are synthetic. These proportions are descriptive and the shared prefixes do not constitute independent replications.

## G2b and G4 · Byte replay, causality and dictionary parity

All 35 paths contain 511,904 logical action steps. Like ASTRA 52, the direct runner re-tokenizes the common prefix once per five-way fork, clones its 640-byte state, then independently re-tokenizes the five tails. It encoded 102,704 clause occurrences from bytes. Reporting 511,904 separate forward evaluations would overstate the work. No clause-to-event lookup is used in this path. Fixed token and batch padding preserves the dimensions for each clause. As a separate CPU check, [BYTE_TOKENS.csv](BYTE_TOKENS.csv) covers every complete path including repeated prefixes. It re-parses bytes and re-tokenizes every clause without a clause cache, sharing only BPE piece expansions.

| Seed | Tokens | Branches | Logical steps | Encoded | Event Δ | Slot Δ | Read Δ | Answer Δ | Hash Δ | Python Δ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 24017 | 16,384 | 5 | 4,173 | 881 | 0 | 0 | 0 | 0 | 0 | 0 |
| 24017 | 65,536 | 5 | 16,387 | 3,323 | 0 | 0 | 0 | 0 | 0 | 0 |
| 24017 | 131,072 | 5 | 32,789 | 6,601 | 0 | 0 | 0 | 0 | 0 | 0 |
| 24017 | 262,144 | 5 | 65,552 | 13,156 | 0 | 0 | 0 | 0 | 0 | 0 |
| 24017 | 524,288 | 5 | 131,297 | 26,305 | 0 | 0 | 0 | 0 | 0 | 0 |
| 24043 | 524,288 | 5 | 130,787 | 26,207 | 0 | 0 | 0 | 0 | 0 | 0 |
| 24089 | 524,288 | 5 | 130,919 | 26,231 | 0 | 0 | 0 | 0 | 0 | 0 |

The grid evaluated unique clauses once per head and replayed the resulting events through CUDA. Its 36,004,244 logical actions include repeated shared prefixes, the ungated control and the locked winner. The verifier independently rebuilds the dictionary, slot assignment, eviction priorities, read answers, operation hashes and packed tables.

| Test | Logical steps | Checks | Differences |
| --- | --- | --- | --- |
| STREAM_PARITY | 36,004,244 | before, after, op_hash, tail | 0 |
| PARITY | 3,804 | gate, slot, read, table | 0 |
| PRESSURE | 49,152 | slots, reads, tables | 0 |
| LIVE | 511,904 | python | 0 |

| Seed | Byte cuts | Prefix bits | Differing bits | Changed suffixes |
| --- | --- | --- | --- | --- |
| 24017 | 80 | 661,760 | 0 | 80 |
| 24043 | 80 | 661,760 | 0 | 80 |
| 24089 | 80 | 661,760 | 0 | 80 |

The byte cut falls inside an unfinished clause. The test compares completed-clause events, three decision scores, actions and the full packed state before the cut. Different continuations must change suffix events. This covers the tested boundaries. The model resets at clause boundaries, so these results do not establish full-context language modeling or equivalence to dense attention.

## G3 · Paired prefill and energy

Both modes run the full frozen backbone on the same pre-staged clause IDs with the same padding. LOCAL stops after the final normalization. WINNER-512K adds feature collection, the pointer, routing, sparse prompt tokenization and evaluation, and the CUDA ledger. Timing excludes model loading, warm-up, initial host staging and generation. The 64-fact stress pair concatenates four 128K trials without resetting state. It tests processing cost above the 32-entry capacity, without claiming 64-fact retention.

| Pair | Tokens | Mode | Clauses | Proposals | Peak MiB | Board MiB | Seconds | tok/s | W | tok/J | J/prompt | Wh |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 16,384 | LOCAL | 833 | 0 | 3,128.942 | 3,653.250 | 2.441 | 6,711.851 | 79.419 | 84.512 | 193.867 | 0.054 |
| 1 | 16,384 | WINNER-512K | 833 | 16 | 3,189.557 | 3,741.250 | 2.677 | 6,119.576 | 79.384 | 77.089 | 212.535 | 0.059 |
| 2 | 65,536 | WINNER-512K | 3,277 | 16 | 3,189.557 | 3,741.250 | 9.031 | 7,257.034 | 79.514 | 91.267 | 718.071 | 0.199 |
| 2 | 65,536 | LOCAL | 3,277 | 0 | 3,128.942 | 3,655.250 | 8.671 | 7,558.462 | 79.657 | 94.888 | 690.666 | 0.192 |
| 3 | 131,072 | LOCAL | 6,558 | 0 | 3,128.942 | 3,655.250 | 17.340 | 7,558.849 | 79.751 | 94.781 | 1,382.897 | 0.384 |
| 3 | 131,072 | WINNER-512K | 6,558 | 16 | 3,189.557 | 3,741.250 | 17.973 | 7,292.913 | 79.853 | 91.329 | 1,435.164 | 0.399 |
| 4 | 262,144 | WINNER-512K | 13,110 | 16 | 3,189.557 | 3,741.250 | 35.562 | 7,371.469 | 79.811 | 92.361 | 2,838.253 | 0.788 |
| 4 | 262,144 | LOCAL | 13,110 | 0 | 3,128.942 | 3,655.250 | 34.487 | 7,601.339 | 79.760 | 95.303 | 2,750.632 | 0.764 |
| 5 | 524,288 | LOCAL | 26,260 | 0 | 3,128.942 | 3,653.250 | 68.606 | 7,641.999 | 79.850 | 95.704 | 5,478.215 | 1.522 |
| 5 | 524,288 | WINNER-512K | 26,260 | 16 | 3,189.557 | 3,741.250 | 71.305 | 7,352.713 | 79.766 | 92.178 | 5,687.760 | 1.580 |
| 6 | 524,288 | WINNER-512K | 26,260 | 16 | 3,189.557 | 3,741.250 | 71.245 | 7,358.972 | 79.724 | 92.306 | 5,679.880 | 1.578 |
| 6 | 524,288 | LOCAL | 26,260 | 0 | 3,128.942 | 3,655.250 | 69.051 | 7,592.778 | 79.825 | 95.117 | 5,512.018 | 1.531 |
| 7 | 524,288 | LOCAL | 26,224 | 0 | 3,128.942 | 3,653.250 | 68.944 | 7,604.572 | 79.849 | 95.237 | 5,505.083 | 1.529 |
| 7 | 524,288 | WINNER-512K | 26,224 | 64 | 3,189.557 | 3,741.250 | 72.229 | 7,258.682 | 79.804 | 90.956 | 5,764.188 | 1.601 |

| Pair | Tokens | Δ time | Δ energy | Winner tok/s | Winner tok/J |
| --- | --- | --- | --- | --- | --- |
| 1 | 16,384 | +9.678% | +9.629% | 6,119.6 | 77.09 |
| 2 | 65,536 | +4.154% | +3.968% | 7,257.0 | 91.27 |
| 3 | 131,072 | +3.647% | +3.780% | 7,292.9 | 91.33 |
| 4 | 262,144 | +3.118% | +3.185% | 7,371.5 | 92.36 |
| 5 | 524,288 | +3.934% | +3.825% | 7,352.7 | 92.18 |
| 6 | 524,288 | +3.177% | +3.045% | 7,359.0 | 92.31 |
| 7 | 524,288 | +4.765% | +4.707% | 7,258.7 | 90.96 |
| pooled | 524,288 | +3.555% | +3.434% | 7,355.8 | 92.24 |

Pairs 5 and 6 are the opposing primary 512K repeats. Pair 7 is the separate density check. J/prompt is joules for the entire input stream. [SERVING.csv](SERVING.csv) contains actual and padded tokens, synchronized durations, sampled board peak, reserved and allocated memory, nvml_avg_power_w, energy_j_per_tok, energy_tok_per_j and energy_wh_run. Board energy is an estimate from trapezoidal integration of integer-mW NVML samples with nominal 5 ms polling and synchronized endpoints. The device may repeat readings or average over longer intervals. It includes GPU board background power and excludes host and wall-socket losses. Two pairs give limited information about noise.

The finer 16, 24, 32, 48, 80 and 256 token buckets reduce padded positions from 847,872 in ASTRA 52 to 635,712 here for the same 512K stream. Both current arms receive that benefit. The cross-study increase in absolute throughput cannot be attributed to the new pointer. The within-study pairs isolate the incremental serving cost more closely. At 16K the added cost exceeded 5% for both time and energy. The registered thresholds apply at 512K.

The separate density pair issued 64 verifications for 64 embedded facts. Its measured differences were +4.77% time and +4.71% energy. These are excluded from the primary pooled result.

Peak MiB is PyTorch allocated memory for serving. Training peaks, allocator reservations, sampled board use and CPU storage are separate. The persistent ledger has 32 slots and 640 bytes. Clause, span and 8,192-clause staging windows are capped. The measurement harness retains input chunks and evidence on the host, which scale with input length. The bounded-memory claim is about device inference state for this clause-reset task.

## G5 · Release evidence

| Backbone | Frozen parameters | CPU and GPU SHA-256 |
| --- | --- | --- |
| instruct | 1,543,714,304 | fc5dcda99fd791278ca5ba1a05de8913778cfa2d4357cb392c69adaff4c8ff5e |
| base | 1,543,714,304 | c9bd0183e8faa86a2cee3d5c8b68cbb6229b43b6cbe20d1349e031720c7c23ac |

| Worker | Seconds | Peak allocated MiB | Exit | CUDA bytes at teardown | Post-exit MiB |
| --- | --- | --- | --- | --- | --- |
| shadow_id | 27.77 | 4,974.21 | 0 | 0 | 2 |
| shadow_strict | 30.72 | 4,893.18 | 0 | 0 | 2 |
| fit_instruct | 111.81 | 6,320.04 | 0 | 0 | 2 |
| fit_base | 85.23 | 6,320.04 | 0 | 0 | 2 |
| test_instruct0x24017 | 150.80 | 3,180.27 | 0 | 0 | 2 |
| test_instruct0x24043 | 151.83 | 3,180.27 | 0 | 0 | 2 |
| test_instruct0x24089 | 154.27 | 3,180.27 | 0 | 0 | 2 |
| test_base0x24017 | 96.75 | 3,163.30 | 0 | 0 | 2 |
| test_base0x24043 | 95.49 | 3,163.30 | 0 | 0 | 2 |
| test_base0x24089 | 96.06 | 3,163.30 | 0 | 0 | 2 |
| live_cuts | 52.19 | 3,166.19 | 0 | 0 | 2 |
| live_0 | 152.56 | 3,180.28 | 0 | 0 | 2 |
| live_1 | 79.63 | 3,180.28 | 0 | 0 | 2 |
| live_2 | 80.20 | 3,180.28 | 0 | 0 | 2 |
| serve_ladder | 158.21 | 3,189.56 | 0 | 0 | 2 |
| serve_first | 161.01 | 3,189.56 | 0 | 0 | 2 |
| serve_second | 157.67 | 3,189.56 | 0 | 0 | 2 |
| serve_dense | 159.51 | 3,189.56 | 0 | 0 | 2 |

Serving workers reset peak counters before each timed arm. The worker table takes the maximum across those intervals and the closing counter. Every GPU process used the exclusive host guard, offline loading, minimum 10 GiB available host memory and a 900-second watchdog. Each completed under 600 seconds. The verifier re-hashes named BF16 tensors from the local snapshots. [WORKERS.csv](WORKERS.csv) records the two hash observations per process. [CLEANUP.json](CLEANUP.json) records digest-checked removal of all six head files.

| Adversarial family | Killed |
| --- | --- |
| calibration | 187 |
| frozen | 216 |
| leakage | 159 |
| ledger | 480 |
| seal | 55 |
| table | 247 |
| telemetry | 154 |

**1,498/1,498 mutations killed, 0 survivors.** Faults target the same in-memory checks used by the verifier. These are single changes to specific evidence fields. They exercise individual verifier checks without retraining. See [MUTATIONS.json](MUTATIONS.json).

| Script | Flags | Exit | Stderr bytes | SHA-256 of stdout |
| --- | --- | --- | --- | --- |
| mutate_study54.py | -I -B | 0 | 0 | 60f52aea5115bb1517f5e80bafef8459019c0e4a9c61292f908c5b62509c6f0e |
| mutate_study54.py | -I -O -B | 0 | 0 | 60f52aea5115bb1517f5e80bafef8459019c0e4a9c61292f908c5b62509c6f0e |
| mutate_study54.py | -I -B -W error | 0 | 0 | 60f52aea5115bb1517f5e80bafef8459019c0e4a9c61292f908c5b62509c6f0e |
| verify_study54.py | -I -B | 0 | 0 | a9471178dcfe5c92f6d6280b11bf23b94852ad123164e3317169c16923434086 |
| verify_study54.py | -I -O -B | 0 | 0 | a9471178dcfe5c92f6d6280b11bf23b94852ad123164e3317169c16923434086 |
| verify_study54.py | -I -B -W error | 0 | 0 | a9471178dcfe5c92f6d6280b11bf23b94852ad123164e3317169c16923434086 |

The three isolated modes share byte-identical output per script with CUDA hidden, bytecode disabled and the C locale. The capture is checked again against the sealed report. See [R4_PARITY.json](R4_PARITY.json), [SHA256SUMS](SHA256SUMS) and [reproduction instructions](REPRODUCE.md). The manifest covers release code, tables, raw evidence and report. It excludes itself, transient caches, the supplied brief and the changing host session log.

## Remaining limit

The learned proposal head now presents practically every task relation to the gate. This helps retrieval and exposes the gate to all the attacks. The validation winner still accepts a large fraction of nonfacts and treats two families of past statements as current. In particular, the current validation score rewards correct updates and polarity triples without enforcing a hard ceiling on false writes. The evidence supports the proposal change. It does not support deploying the locked system as a reliable epistemic filter.
