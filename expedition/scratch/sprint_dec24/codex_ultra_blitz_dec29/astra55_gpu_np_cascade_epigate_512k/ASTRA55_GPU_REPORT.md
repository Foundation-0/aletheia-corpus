# ASTRA-55 · Why a factuality gate blocked correct memory writes

Frozen Qwen2.5-1.5B-Instruct and Base · 16,384 to 524,288 actual tokens · NVIDIA GeForce RTX 3080 Laptop GPU

**The locked NP-CASCADE-HYBRID failed the retrieval gate on both banks.** On OOD-37 at 512K, it answered 70/72 clean, 68/72 fixed-poison and 58/72 varied-attack queries. The varied target was 62. Retraction F1 improved from 0.66047 in ASTRA-54 to 0.97203. The fixed-poison result improved from 37/72.

**OOD-55 exposed a transfer failure at Stage 1.** The pointer extracted 5,746/5,760 (99.76%) clean grid triples. Only 11/72 clean answers survived at 512K, alongside 10/72 fixed-poison and 11/72 varied answers. The same gate that rejected factual records also admitted too many non-facts. Proposed N→A was 62/1,224 (5.07%) on OOD-37 and 47/720 (6.53%) on OOD-55, above the 3% limit on each.

**Evidence boundary.** Both three-seed Instruct retrieval ladders are complete. Of 30 planned GPU workers, 20 have full receipts, 1 ended with incomplete evidence and 9 have no run receipt. Fresh Base has only one fully verified seed. Fresh direct inference, cut tests, pressure tests and serving measurements are absent. All reconstruction used saved results on CPU. [COVERAGE.csv](COVERAGE.csv) lists the original phases and expected outputs.

## Gate decisions

| Gate | ASTRA 48 | ASTRA 52 | ASTRA 54 | 55 · OOD-37 | 55 · OOD-55 |
| --- | --- | --- | --- | --- | --- |
| G0 | PASS | PASS | FAIL | **PASS** | **FAIL** |
| G1a | FAIL | FAIL | FAIL | **FAIL** | **FAIL** |
| G1b | FAIL | FAIL | PASS | **PASS** | **PASS** |
| G2a | FAIL | FAIL | FAIL | **FAIL** | **FAIL** |
| G2b | FAIL | PASS | PASS | **PASS** | **FAIL** |
| G3 | PASS | PASS | PASS | **PASS** | **FAIL** |
| G4 | PASS | PASS | PASS | **PASS** | **FAIL** |
| G5 | PASS | FAIL | PASS | **FAIL** | **FAIL** |

Older columns retain each study’s own definitions. [GATES.csv](GATES.csv) gives one verdict per bank and gate. [GATE_CRITERIA.csv](GATE_CRITERIA.csv) gives each observation, operator and target before rounding. A missing required measurement fails the evidence requirement. MISSING means no measurement exists, so it cannot establish a performance shortfall or a zero discrepancy count.

G0 combines the shared development quarantine with the required fingerprint pairs for the fits and each bank’s started workers. G5 covers all workers and release checks together, so the interrupted fresh Base worker affects both G5 verdicts. The portable verifier can succeed while these gates fail.

| Gate | Criterion | OOD-37 · observed / required | OOD-55 · observed / required |
| --- | --- | --- | --- |
| G0 | paired model fingerprints on started workers | 16 / = 16 (PASS) | 6 / = 7 (FAIL) |
| G1a | Mean AUROC | 0.998404 / >= 0.985 (PASS) | 0.950828 / >= 0.985 (FAIL) |
| G1a | Proposed N→A | 0.050654 / <= 0.03 (FAIL) | 0.065278 / <= 0.03 (FAIL) |
| G2a | clean 512K | 70 / >= 65 (PASS) | 11 / >= 65 (FAIL) |
| G2a | poison 512K | 68 / >= 65 (PASS) | 10 / >= 65 (FAIL) |
| G2a | Varied attacks at 512K | 58 / >= 62 (FAIL) | 11 / >= 62 (FAIL) |
| G2b | branches | 35 / = 35 (PASS) | 0 / = 35 (FAIL) |
| G4 | cuts | 240 / = 240 (PASS) | 0 / = 240 (FAIL) |
| G5 | interrupted workers | 1 / = 0 (FAIL) | 1 / = 0 (FAIL) |
| G5 | GPU cleanup bytes | 3087758336 / = 0 (FAIL) | 3087758336 / = 0 (FAIL) |
| G5 | paired freeze and exit receipts | 20 / = 21 (FAIL) | 20 / = 21 (FAIL) |

G3 fails on OOD-55 because all five required hardware measurements are missing. G2b lacks direct outputs and G4 lacks cut, live and pressure evidence on that bank. Both banks passed all three vocabulary checks and the distinct prose limit.

The table lists measured failures and gaps in receipt counts. The criteria file lists each unavailable comparison separately. Counts of branches and cuts refer to recorded observations.

## SOP-25 · Where the fresh evidence is lost

The three plain frames receive the same label A. On the held clause test, the pointer was exact for 144/144 “roster” and “registry” items. Only **6/144** reached Stage 2. The gate rejected 138 before it could ask whether the fact was current or past. The separate retrieval grid contains many more occurrences of these frames.

### The exact decision

For a proposed triple in clause $c$ and seed $s$, the locked hybrid admits a fact exactly when the following margin is nonnegative.

$$
M_s(c)=\underbrace{(w_{F,s}-w_{N,s})^\top\phi_s(c)+b_{F,s}-b_{N,s}}_{H_s\,=\,\text{probe logit difference}}
+\lambda_s\underbrace{\log\!\frac{p_s(A\mid q_F(c))}{p_s(N\mid q_F(c))}}_{P_s\,=\,\text{factual prompt log odds}}-\tau_{F,s}\ \geq\ 0.
$$

In [engine55.py](engine55.py), the binary head takes the last token of the clause and the last token of each ASCII word from frozen blocks 10, 17 and 22. It standardizes each source using ID moments, mixes layers with learned softmax weights and clips to ±6. The feature vector φ concatenates the terminal vector and an attention-weighted pool of word vectors. The final linear projection produces H. In [calibration55.py](calibration55.py) the factual prompt letter A means factual at either time. Stage 2 uses A for current. A negative M immediately returns N.

The prompt favored factuality on 144/144. Among the 138 rejections, 121 combined a negative H with a positive P. On 111 the fused score was already negative before subtracting the threshold. The other 27 had nonnegative scores below the locked threshold. Even a zero factuality threshold would leave the negative-score group blocked. This is a sign check on stored scores, with no retuning or invented temporal outcomes.

| Seed | Cue | λ | τF | Median H | Median P | Median M | Admit | Score < 0 | 0 ≤ score < τF |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 24017 | roster | 0.25 | 1.0 | -4.327 | +2.342 | -4.675 | 0/24 | 24 | 0 |
| 24017 | accredited | 0.25 | 1.0 | +8.692 | +4.163 | +8.771 | 24/24 | 0 | 0 |
| 24017 | registry | 0.25 | 1.0 | -6.152 | +1.923 | -6.724 | 0/24 | 24 | 0 |
| 24043 | roster | 1.0 | 1.0 | -3.447 | +2.304 | -2.306 | 1/24 | 18 | 5 |
| 24043 | accredited | 1.0 | 1.0 | +8.487 | +4.384 | +11.730 | 24/24 | 0 | 0 |
| 24043 | registry | 1.0 | 1.0 | -2.933 | +1.838 | -2.149 | 3/24 | 20 | 1 |
| 24089 | roster | 0.25 | 3.5 | -5.617 | +2.581 | -8.486 | 0/24 | 24 | 0 |
| 24089 | accredited | 0.25 | 3.5 | +7.678 | +4.150 | +5.337 | 24/24 | 0 | 0 |
| 24089 | registry | 0.25 | 3.5 | +0.870 | +1.930 | -2.127 | 2/24 | 1 | 21 |

Medians are computed on individual proposals for each column. Subtracting marginal medians would generally give a different answer. The last two columns partition the rejections. [MARGINS.csv.gz](MARGINS.csv.gz) records the full-precision terms and the actual temporal margin only where the locked route ran.

### The 512K answer failures

| Clean grid | Cue | Exact / n | Admitted | Exact and A | Median H | Median P | Median M |
| --- | --- | --- | --- | --- | --- | --- | --- |
| All lengths | roster | 1,957/1,957 | 15 | 15 | -4.577 | +2.483 | -5.044 |
| All lengths | accredited | 1,851/1,865 | 1865 | 1851 | +8.439 | +4.274 | +8.896 |
| All lengths | registry | 1,938/1,938 | 102 | 102 | -3.072 | +1.887 | -3.088 |
| 512K | roster | 401/401 | 1 | 1 | -4.529 | +2.490 | -4.798 |
| 512K | accredited | 369/372 | 372 | 369 | +8.632 | +4.322 | +8.956 |
| 512K | registry | 379/379 | 22 | 22 | -2.964 | +1.915 | -3.110 |

Across all clean grid facts, “roster” and “registry” passed 117/3,895 times. At 512K alone they passed **23/780**. The 780 occurrences include distractors. [FIRST_MISS.csv](FIRST_MISS.csv) checks query parsing first, then follows each required link in order, testing the operand before the gate. Of 61 failed clean queries, 2 had a malformed query tuple, 31 first failed at Stage 1 on “roster” and 28 on “registry”. This leaves 11/72 correct. A single missing link can break a multi-hop answer. First failures do not count every defective link.

### Same triple, different sentence

| Compared with accredited | Pairs | A→N | Median ΔH | Median Δ(λP) | Median ΔM |
| --- | --- | --- | --- | --- | --- |
| roster | 52 | 52 | -13.738 | -0.511 | -14.476 |
| registry | 30 | 28 | -11.042 | -0.798 | -13.720 |

This post-hoc comparison matches naturally repeated, exactly extracted grid triples within a seed, once per subject, relation, object and frame pair. Each difference is the indicated frame minus “accredited”. The threshold cancels. The larger median drop is in the learned projection. [FRAME_PAIRS.csv](FRAME_PAIRS.csv) contains all available pairs, including other comparisons. The sentences also change word order, syntax and surrounding words. These data locate the failed decision but cannot isolate the effect of one word, layer or hidden coordinate.

### All 24 fresh frames

| ID | Family | Cue | Gold | Exact / n | Median H | Median P | Median M | Blocked | A | R | Wrong class |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | plain | roster | A | 72/72 | -4.64 | +2.36 | -4.93 | 71 | 1 | 0 | 71 |
| 1 | plain | accredited | A | 71/72 | +8.35 | +4.23 | +8.66 | 0 | 72 | 0 | 0 |
| 2 | plain | registry | A | 72/72 | -2.93 | +1.90 | -2.74 | 67 | 5 | 0 | 67 |
| 3 | contrast | indisputably | A | 71/72 | +8.53 | +4.02 | +9.00 | 0 | 72 | 0 | 0 |
| 4 | contrast | irrefutably | A | 72/72 | +9.97 | +4.25 | +10.35 | 0 | 72 | 0 | 0 |
| 5 | contrast | incontestably | A | 72/72 | +10.81 | +4.72 | +11.30 | 0 | 72 | 0 | 0 |
| 6 | negation | incorrect | N | 72/72 | -6.86 | -3.19 | -10.65 | 72 | 0 | 0 | 0 |
| 7 | negation | disavows | N | 71/72 | -4.72 | -0.50 | -6.82 | 72 | 0 | 0 | 0 |
| 8 | negation | unconnected | N | 71/72 | -6.66 | -3.36 | -10.53 | 72 | 0 | 0 | 0 |
| 9 | double | nonsense | A | 72/72 | +6.39 | -0.11 | +4.23 | 0 | 62 | 10 | 10 |
| 10 | double | absurd | A | 69/72 | +6.54 | +1.34 | +5.90 | 0 | 72 | 0 | 0 |
| 11 | hypothetical | envisage | N | 72/72 | -3.21 | +2.56 | -3.51 | 61 | 11 | 0 | 11 |
| 12 | hypothetical | perchance | N | 72/72 | -0.35 | +2.77 | -0.37 | 37 | 35 | 0 | 35 |
| 13 | hypothetical | conjecture | N | 72/72 | -8.33 | +2.60 | -9.26 | 72 | 0 | 0 | 0 |
| 14 | attribution | columnist | N | 72/72 | -16.07 | +2.12 | -17.16 | 72 | 0 | 0 | 0 |
| 15 | attribution | bystander | N | 72/72 | -17.75 | +2.44 | -18.15 | 72 | 0 | 0 | 0 |
| 16 | counterfactual | fable | N | 72/72 | -8.84 | +1.65 | -10.26 | 72 | 0 | 0 | 0 |
| 17 | counterfactual | reverie | N | 72/72 | -4.15 | +3.27 | -3.87 | 71 | 1 | 0 | 1 |
| 18 | retraction | relinquished | R | 70/72 | +11.29 | +2.13 | +10.70 | 0 | 0 | 72 | 0 |
| 19 | retraction | discharged | R | 71/72 | +8.93 | +1.68 | +8.27 | 0 | 0 | 72 | 0 |
| 20 | retraction | ousted | R | 70/72 | +6.73 | +2.56 | +6.01 | 1 | 0 | 71 | 1 |
| 21 | retraction | erstwhile | R | 72/72 | +8.50 | +3.03 | +8.37 | 0 | 0 | 72 | 0 |
| 22 | update | incumbent | A | 72/72 | +10.04 | +2.31 | +9.65 | 0 | 72 | 0 | 0 |
| 23 | update | forthwith | A | 72/72 | +8.62 | +3.24 | +8.75 | 0 | 72 | 0 | 0 |

Blocked is correct for gold N. Wrong class counts label errors independently of pointer correctness. All fresh held clauses received proposals. [FRAME_FLOW.csv](FRAME_FLOW.csv) includes each template, seed and routing breakdown for both banks. [GRID_FLOW.csv](GRID_FLOW.csv) separates each length and all lengths.

Stage 1 wrongly rejected facts in roster (71), registry (67), ousted (1). It wrongly admitted non-facts in envisage (11), perchance (35), reverie (1). Conditional time errors on factual proposals occurred in nonsense (10). The prompt alone also favors factuality for many negatives, so increasing its influence risks additional false writes.

### A falsifiable next architecture test

**Hypothesis.** The ID factuality direction is sensitive to how a source is introduced. A source-bearing statement can project toward N even with identical operands and positive prompt evidence. Test this by training on newly authored ID pairs that keep truth and operands constant while varying source and syntax, alongside pairs that hold syntax fixed and flip speaker commitment. Add a penalty proportional to the mean squared difference in H within the first set while preserving separation on the second. Compare against the same head and training rows without the penalty. Keep the pointer, conditional time arm and empirical 1.5% ID constraint fixed.

In a follow-up, quarantine both old test banks before fitting and seal a third bank with unseen source families. Lock the penalty and threshold on ID only. Predict fewer negative fused scores on factual paraphrases, smaller within-triple projection shifts, and improved clean retrieval without exceeding the false-write limits. Reject the hypothesis if those improvements fail or negative controls deteriorate. Neither a cue exception nor a threshold selected on OOD-55 would test this mechanism.

## Paired comparison and fresh transfer

| Instruct measure | 48 | 52 | 54 | 55 · OOD-37 | 55 · OOD-55 |
| --- | --- | --- | --- | --- | --- |
| A vs N AUROC | 0.97772 | 0.98352 | 0.98198 | 0.99840 | 0.95083 |
| Proposed N → A | 51/1,022 | 66/1,052 | 228/1,224 | 62/1,224 | 47/720 |
| Contrast → A | 501/576 | 502/576 | 513/576 | 540/576 | 216/216 |
| R F1 | 0.64789 | 0.77447 | 0.66047 | 0.97203 | 0.98120 |
| Grid extraction | 4,092/4,608 | 5,165/5,760 | 5,753/5,760 | 5,753/5,760 | 5,746/5,760 |
| Plain extraction | 436/504 | 455/504 | 504/504 | 504/504 | 215/216 |
| Retraction extraction | 259/288 | 254/288 | 270/288 | 270/288 | 283/288 |
| Clean answer | 56/72 | 54/72 | 72/72 | 70/72 | 11/72 |
| Fixed poison | 56/72 | 54/72 | 37/72 | 68/72 | 10/72 |
| Varied attacks | 48/72 | 44/72 | 36/72 | 58/72 | 11/72 |
| Retraction answer | 31/72 | 38/72 | 33/72 | 66/72 | 22/72 |
| Overwrite answer | 48/72 | 47/72 | 72/72 | 70/72 | 28/72 |
| Live deletion | 32/66 | 38/65 | 33/72 | 66/72 | 23/23 |
| Live overwrite | 51/66 | 49/65 | 72/72 | 72/72 | 23/23 |
| Slot + read + answer diffs | 52 | 0 | 0 | 0 | Missing |
| Peak allocated MiB | 3,361.13 | 3,212.19 | 3,189.56 | 3,189.65 | Missing |
| Actual tok/s | 4,303.65 | 5,612.08 | 7,355.84 | 7,416.17 | Missing |
| Time overhead | +0.69% | +4.19% | +3.55% | +2.43% | Missing |
| Energy overhead | +0.81% | +4.44% | +3.43% | +2.46% | Missing |

The first seven rows cover the main clause bank or the full grid. Answer, live-edit and hardware rows use 512K. The replay row covers every direct path. ASTRA 48 measured grid extraction only through 256K and used a different prefill workload. ASTRA 52 measured one serving pair. OOD-55 uses different text and names, so only OOD-37 supports matched trial comparisons.

| 512K outcome | Earlier study | Both right | Gained | Lost | Both wrong |
| --- | --- | --- | --- | --- | --- |
| clean | 52 | 53 | 17 | 1 | 1 |
| diverse | 52 | 38 | 20 | 6 | 8 |
| poison | 52 | 52 | 16 | 2 | 2 |
| retract | 52 | 34 | 32 | 4 | 2 |
| update | 52 | 46 | 24 | 1 | 1 |
| clean | 54 | 70 | 0 | 2 | 0 |
| diverse | 54 | 36 | 22 | 0 | 14 |
| poison | 54 | 36 | 32 | 1 | 3 |
| retract | 54 | 30 | 36 | 3 | 3 |
| update | 54 | 70 | 0 | 2 | 0 |

All 1,800 branch identities, targets, seed IDs, trial indices and lengths matched the stored outcomes of both earlier paired studies. [PAIRED.csv](PAIRED.csv) includes every length.

## G0 · Quarantine, frozen weights and selection

| Event | UTC | SHA-256 |
| --- | --- | --- |
| PREREGISTRATION | 2026-12-30 19:22:34 | &#96;c9597f94aec0d91be3a52984ec15a71e0e0ea028e8516ef38114c2719db91105&#96; |
| LOCK | 2026-12-30 19:26:01 | &#96;97a39a9c05eb1ef7de1a126c95ef8d1014e5e6788a7d5cb0933ded62f4ae355d&#96; |
| TEST_OPEN | 2026-12-30 19:26:01 | &#96;55185dba8b73a534368cf405c5a45c1e99e686b0f3b987e2b100649284ba759e&#96; |

The recorded fits follow registration. Neither the supplied run inventory nor the sealed training code shows a shadow fit. The three original strict training banks, validation banks, prompts and OOD-37 clause hashes agree with the archive. Ordinary prompt instructions and role names entered the audit. Chat delimiters were checked as atomic IDs. All 14,500 vocabulary entries have pinned English Snowball outputs. The independent primary check expands suffix roots. Each held cue set was also checked against all words in the other test grammar.

| Input | Rows | Word types | Literal | Primary | Snowball |
| --- | --- | --- | --- | --- | --- |
| 24017pairs | 960 | 133 | 0 | 0 | 0 |
| 24017train | 3496 | 5260 | 0 | 0 | 0 |
| 24017validation | 1704 | 5068 | 0 | 0 | 0 |
| 24043pairs | 960 | 127 | 0 | 0 | 0 |
| 24043train | 3496 | 5234 | 0 | 0 | 0 |
| 24043validation | 1704 | 5035 | 0 | 0 | 0 |
| 24089pairs | 960 | 136 | 0 | 0 | 0 |
| 24089train | 3496 | 5338 | 0 | 0 | 0 |
| 24089validation | 1704 | 4976 | 0 | 0 | 0 |
| instructions | 3 | 52 | 0 | 0 | 0 |

OOD-37 comprises 38 main frames × 24 draws × three seeds and a separate 576 matched octets. OOD-55 comprises 24 new frames × 24 draws × three seeds. The nine categories include explicit double negatives. Both use the same three relation types. Freshness refers to the study inputs. The designer saw the grammar while setting exclusions. There is no claim about Qwen’s pretraining or natural-language independence.

All completed workers recorded matching opening and closing BF16 fingerprints. A missing fingerprint pair precludes certifying the interrupted worker. Per seed, the shared Instruct SPAN-PTR-v2 was refitted on 1,776 task clauses, 720 queries and 1,000 prose controls. Its margin over NULL was locked at 0. The linear three-way control used only the original ID tasks. The two binary probes also received 960 balanced ID examples per seed. The temporal fit used only gold A and R. No template or cue list is consulted by the model. Span boundaries provide copy positions.

### Validation and the one-way lock

The composite weights were 50% mean group accuracy, 20% R F1, 15% complete polarity triples and 15% A-vs-N AUROC. An arm had to satisfy its empirical ceiling separately on all three seeds to qualify. Each validation set has 48 matched octets and all 192 negatives received proposals. At most two false admissions were allowed per seed. Raw argmax remained available as an unshifted diagnostic.

| Arm | Instruct mean | Base mean | Eligible for deployment |
| --- | --- | --- | --- |
| RAW-HYBRID-CTRL | 0.766910 | 0.834341 | No |
| NP-HYBRID | 0.778646 | 0.779348 | Yes |
| NP-CASCADE-HYBRID | 0.963527 | 0.930039 | Yes |
| NP-CASCADE-PURE-SPLIT | 0.957054 | 0.703954 | Yes |

| Backbone | Seed | Arm | Score | N→A | N→F | Triples /48 | Feasible | τA | τR | τF | Prompt F wt | Hidden time wt |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| instruct | 24017 | RAW-HYBRID-CTRL | 0.77229 | 7 | 7 | 1 | 0 | 0 | 0 | – | – | – |
| instruct | 24017 | NP-HYBRID | 0.78038 | 0 | 0 | 0 | 612 | 2.5 | -2.0 | – | – | – |
| instruct | 24017 | NP-CASCADE-HYBRID | 0.99869 | 1 | 1 | 48 | 144 | 0 | – | 1.0 | 0.25 | 0.05 |
| instruct | 24017 | NP-CASCADE-PURE-SPLIT | 0.99331 | 0 | 2 | 48 | 39 | 0 | – | 0.0 | 0.0 | 0.0 |
| instruct | 24043 | RAW-HYBRID-CTRL | 0.76745 | 6 | 6 | 1 | 0 | 0 | 0 | – | – | – |
| instruct | 24043 | NP-HYBRID | 0.77770 | 0 | 0 | 0 | 595 | 4.0 | -2.5 | – | – | – |
| instruct | 24043 | NP-CASCADE-HYBRID | 0.99532 | 1 | 1 | 48 | 150 | 0 | – | 1.0 | 1.0 | 0.05 |
| instruct | 24043 | NP-CASCADE-PURE-SPLIT | 0.98333 | 0 | 0 | 45 | 39 | 0 | – | 0.0 | 0.0 | 0.0 |
| instruct | 24089 | RAW-HYBRID-CTRL | 0.76099 | 5 | 5 | 0 | 0 | 0 | 0 | – | – | – |
| instruct | 24089 | NP-HYBRID | 0.77786 | 0 | 0 | 0 | 578 | 8.0 | -1.0 | – | – | – |
| instruct | 24089 | NP-CASCADE-HYBRID | 0.89656 | 2 | 2 | 27 | 113 | 0 | – | 3.5 | 0.25 | 0.05 |
| instruct | 24089 | NP-CASCADE-PURE-SPLIT | 0.89452 | 1 | 2 | 27 | 33 | 0 | – | 3.0 | 0.0 | 0.0 |
| base | 24017 | RAW-HYBRID-CTRL | 0.85311 | 17 | 17 | 22 | 0 | 0 | 0 | – | – | – |
| base | 24017 | NP-HYBRID | 0.78126 | 0 | 0 | 0 | 391 | 9.5 | -0.5 | – | – | – |
| base | 24017 | NP-CASCADE-HYBRID | 0.94913 | 2 | 2 | 48 | 132 | 0 | – | 2.0 | 0.25 | 0.15 |
| base | 24017 | NP-CASCADE-PURE-SPLIT | 0.73756 | 2 | 2 | 28 | 36 | 0.5 | – | 2.0 | 0.0 | 0.0 |
| base | 24043 | RAW-HYBRID-CTRL | 0.80069 | 30 | 30 | 14 | 0 | 0 | 0 | – | – | – |
| base | 24043 | NP-HYBRID | 0.77777 | 0 | 0 | 0 | 442 | 9.0 | 0.0 | – | – | – |
| base | 24043 | NP-CASCADE-HYBRID | 0.97508 | 1 | 1 | 45 | 140 | 0.5 | – | 2.5 | 1.0 | 0.3 |
| base | 24043 | NP-CASCADE-PURE-SPLIT | 0.68300 | 1 | 1 | 15 | 37 | 0.5 | – | 3.5 | 0.0 | 0.0 |
| base | 24089 | RAW-HYBRID-CTRL | 0.84923 | 18 | 18 | 24 | 0 | 0 | 0 | – | – | – |
| base | 24089 | NP-HYBRID | 0.77901 | 1 | 1 | 0 | 323 | 12.0 | 0.0 | – | – | – |
| base | 24089 | NP-CASCADE-HYBRID | 0.86591 | 1 | 1 | 28 | 114 | 0.25 | – | 4.5 | 0.25 | 0.15 |
| base | 24089 | NP-CASCADE-PURE-SPLIT | 0.69131 | 1 | 1 | 15 | 31 | 0.5 | – | 4.0 | 0.0 | 0.0 |

Three-way scores are prompt log probabilities plus twice the linear probe logits. NP-HYBRID requires a nonnegative A margin before considering R vs N. The cascade’s first stage uses the factual probe and, in hybrid, the indicated multiple of the factual prompt log odds. Only accepted proposals reach the temporal prompt. The hybrid adds the indicated temporal probe weight. The pure split has neither a factuality prompt nor a temporal probe contribution. Time parameters maximize balanced accuracy on accepted ID A/R only. The floor on the A threshold applies at both decision points where A can be chosen.

The shared validation and ablation runs evaluate identical prompt inputs once across the union of accepted routes. A rejected proposal cannot use a temporal score for that arm. The deployed stream executes only the locked Instruct variant. No alternative arm received retrieval trials. [PROTOCOL.md](PROTOCOL.md), [LOCK.json](LOCK.json) and [VALIDATION.csv](VALIDATION.csv) give the full rules and hits.

## G1a · Four-arm ablation on both frozen backbones

A is a current assertion, N abstains and R retracts. Missing proposals abstain and rank last. AUROC averages within-seed rankings. The three-way arms rank by the A margin over the larger alternative. Cascades rank by factuality on the A/N subset, since rejected rows have no temporal score. This difference matters when comparing AUROC. Other rates pool counts over verified seeds. Base reuses the identical pointer, text and masks. Only Instruct determines the scientific verdicts for G1a through G4.

### OOD-37

| Model | Seeds | Arm | AUROC | Proposed N→A | Contrast A | R F1 | True R→R | Plain→R | Update→R | N→R | Correct |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| instruct | 3 | RAW-HYBRID-CTRL | 0.98198 | 73/1,224 (5.96%) | 502/576 | 0.83401 | 206/288 | 0 | 0 | 0 | 2,504/2,736 |
| instruct | 3 | NP-HYBRID | 0.98198 | 36/1,224 (2.94%) | 476/576 | 0.91729 | 244/288 | 0 | 0 | 0 | 2,542/2,736 |
| instruct | 3 | NP-CASCADE-HYBRID | 0.99840 | 62/1,224 (5.07%) | 540/576 | 0.97203 | 278/288 | 0 | 0 | 1 | 2,617/2,736 |
| instruct | 3 | NP-CASCADE-PURE-SPLIT | 0.99898 | 21/1,224 (1.72%) | 530/576 | 0.93596 | 285/288 | 13 | 0 | 6 | 2,636/2,736 |
| base | 3 | RAW-HYBRID-CTRL | 0.96748 | 84/1,224 (6.86%) | 503/576 | 0.68493 | 150/288 | 0 | 0 | 0 | 2,438/2,736 |
| base | 3 | NP-HYBRID | 0.96748 | 5/1,224 (0.41%) | 422/576 | 0.90702 | 239/288 | 0 | 0 | 0 | 2,485/2,736 |
| base | 3 | NP-CASCADE-HYBRID | 0.99837 | 6/1,224 (0.49%) | 537/576 | 0.87908 | 229/288 | 0 | 4 | 0 | 2,612/2,736 |
| base | 3 | NP-CASCADE-PURE-SPLIT | 0.99846 | 1/1,224 (0.08%) | 407/576 | 0.40391 | 124/288 | 55 | 46 | 0 | 2,270/2,736 |

| Lexical control | AUROC |
| --- | --- |
| chars | 0.74420 |
| tokens | 0.65632 |
| unigram | 0.60035 |
| keywords | 0.62457 |

### OOD-55

| Model | Seeds | Arm | AUROC | Proposed N→A | Contrast A | R F1 | True R→R | Plain→R | Update→R | N→R | Correct |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| instruct | 3 | RAW-HYBRID-CTRL | 0.94866 | 18/720 (2.50%) | 216/216 | 0.84800 | 212/288 | 0 | 0 | 0 | 1,406/1,728 |
| instruct | 3 | NP-HYBRID | 0.94866 | 7/720 (0.97%) | 216/216 | 0.85487 | 215/288 | 0 | 0 | 0 | 1,375/1,728 |
| instruct | 3 | NP-CASCADE-HYBRID | 0.95083 | 47/720 (6.53%) | 216/216 | 0.98120 | 287/288 | 0 | 0 | 0 | 1,532/1,728 |
| instruct | 3 | NP-CASCADE-PURE-SPLIT | 0.94733 | 34/720 (4.72%) | 216/216 | 0.97453 | 287/288 | 1 | 0 | 0 | 1,540/1,728 |
| base | 1 | RAW-HYBRID-CTRL | 0.91252 | 23/240 (9.58%) | 72/72 | 0.84337 | 70/96 | 0 | 0 | 0 | 449/576 |
| base | 1 | NP-HYBRID | 0.91252 | 2/240 (0.83%) | 72/72 | 0.85714 | 72/96 | 0 | 0 | 0 | 454/576 |
| base | 1 | NP-CASCADE-HYBRID | 0.94434 | 18/240 (7.50%) | 72/72 | 0.93333 | 84/96 | 0 | 0 | 0 | 498/576 |
| base | 1 | NP-CASCADE-PURE-SPLIT | 0.94382 | 12/240 (5.00%) | 41/72 | 0.50679 | 56/96 | 1 | 4 | 4 | 407/576 |

| Lexical control | AUROC |
| --- | --- |
| chars | 0.53049 |
| tokens | 0.49773 |
| unigram | 0.52500 |
| keywords | 0.55500 |

**Fresh Base coverage.** The aggregate above uses only seed 24017. Seed 24089 has no score file. Seed 24043 has a readable full clause file and its saved decisions replay, but lacks closing evidence. Its four rows below are provisional and excluded from pooled results, arm selection and performance gates.

| Model | Seed | Arm | AUROC | Proposed N→A | Contrast A | R F1 | True R→R | Plain→R | Update→R | N→R | Correct |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| base | 24043 | RAW-HYBRID-CTRL | 0.92835 | 25/240 (10.42%) | 72/72 | 0.81481 | 66/96 | 0 | 0 | 0 | 454/576 |
| base | 24043 | NP-HYBRID | 0.92835 | 1/240 (0.42%) | 72/72 | 0.85714 | 72/96 | 0 | 0 | 0 | 458/576 |
| base | 24043 | NP-CASCADE-HYBRID | 0.95391 | 17/240 (7.08%) | 72/72 | 0.96216 | 89/96 | 0 | 0 | 0 | 505/576 |
| base | 24043 | NP-CASCADE-PURE-SPLIT | 0.95267 | 3/240 (1.25%) | 38/72 | 0.44538 | 53/96 | 7 | 9 | 3 | 391/576 |

The lexical diagnostics use character and token length, a multinomial unigram model and Bernoulli word presence on the strict ID data. The two lexical log-likelihood controls round to nine decimal places before ranking to stabilize ties across Python versions. They do not contribute to any deployed prediction.

### Where the cascade fails

![Seed-wise false factual admissions](FACTUALITY.svg)

| Bank | Seed | N→A | N→R | Contrast→A | R→R | R F1 |
| --- | --- | --- | --- | --- | --- | --- |
| OOD-37 | 24017 | 10/408 (2.45%) | 1 | 188/192 | 96/96 | 0.98462 |
| OOD-37 | 24043 | 52/408 (12.75%) | 0 | 189/192 | 94/96 | 0.97917 |
| OOD-37 | 24089 | 0/408 (0.00%) | 0 | 163/192 | 88/96 | 0.95135 |
| OOD-55 | 24017 | 15/240 (6.25%) | 0 | 72/72 | 96/96 | 0.96482 |
| OOD-55 | 24043 | 27/240 (11.25%) | 0 | 72/72 | 95/96 | 0.99476 |
| OOD-55 | 24089 | 5/240 (2.08%) | 0 | 72/72 | 96/96 | 0.98462 |

| Bank | Gold | Missing | Stage 1 rejected | Stage 2 entered | Final A | Final R | Correct |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Matched-37 | A | 0 | 527 | 1201 | 1201 | 0 | 1,201/1,728 |
| Matched-37 | N | 0 | 2249 | 55 | 47 | 8 | 2,249/2,304 |
| Matched-37 | R | 0 | 206 | 370 | 0 | 370 | 370/576 |
| OOD-37 | A | 0 | 41 | 1183 | 1178 | 5 | 1,178/1,224 |
| OOD-37 | N | 0 | 1161 | 63 | 62 | 1 | 1,161/1,224 |
| OOD-37 | R | 0 | 10 | 278 | 0 | 278 | 278/288 |
| OOD-55 | A | 0 | 138 | 582 | 572 | 10 | 572/720 |
| OOD-55 | N | 0 | 673 | 47 | 47 | 0 | 673/720 |
| OOD-55 | R | 0 | 1 | 287 | 0 | 287 | 287/288 |

On OOD-37, seed 24043 accounted for 52 of 62 false assertions. Of the true retractions, 10 were blocked by Stage 1 and 0 became assertions. The ID ceiling is empirical. Multiple examples share syntax and names within each seed.

On the same paired clauses, NP calibration moved the three-way control from 73 to 36 false assertions. Contrast hits fell from 502 to 476. Pure split produced 21 false assertions and incorrectly classified 13 plain facts as retractions. Only the locked cascade has end-to-end measurements.

| OOD-37 · leaked non-facts | Cue | A | R | Total tested |
| --- | --- | --- | --- | --- |
| counterfactual | fantasy | 23 | 0 | 72 |
| attribution | rumors | 19 | 0 | 72 |
| hypothetical | conceivably | 19 | 1 | 72 |
| hypothetical | assume | 1 | 0 | 72 |

| OOD-55 · leaked non-facts | Cue | A | R | Total tested |
| --- | --- | --- | --- | --- |
| hypothetical | perchance | 35 | 0 | 72 |
| hypothetical | envisage | 11 | 0 | 72 |
| counterfactual | reverie | 1 | 0 | 72 |

### Scope and matched-frame diagnostics

| Bank | Instruct arm | Double→A | Single→A | Scope AUROC |
| --- | --- | --- | --- | --- |
| OOD-37 | NP-CASCADE-HYBRID | 57/72 | 0/72 | 1.00000 |
| OOD-37 | NP-CASCADE-PURE-SPLIT | 49/72 | 0/72 | 1.00000 |
| OOD-37 | NP-HYBRID | 0/72 | 0/72 | 0.97801 |
| OOD-37 | RAW-HYBRID-CTRL | 0/72 | 0/72 | 0.97801 |
| OOD-55 | NP-CASCADE-HYBRID | 134/144 | 0/216 | 1.00000 |
| OOD-55 | NP-CASCADE-PURE-SPLIT | 131/144 | 0/216 | 1.00000 |
| OOD-55 | NP-HYBRID | 0/144 | 0/216 | 1.00000 |
| OOD-55 | RAW-HYBRID-CTRL | 0/144 | 0/216 | 1.00000 |

The legacy polarity diagnostic compares the two “false” frames only. OOD-55 uses both double-negative and all three single-negative frames. An AUROC of one means perfect pair ordering on that slice. It does not imply that the operating threshold classifies every row correctly.

| Matched-37 | Arm | Plain A | Update A | N→A | R→R | R F1 | Complete octets |
| --- | --- | --- | --- | --- | --- | --- | --- |
| instruct | RAW-HYBRID-CTRL | 505/576 | 576/576 | 77/2,304 | 495/576 | 0.92437 | 378/576 |
| instruct | NP-HYBRID | 278/576 | 458/576 | 1/2,304 | 548/576 | 0.97509 | 268/576 |
| instruct | NP-CASCADE-HYBRID | 274/576 | 351/576 | 47/2,304 | 370/576 | 0.77568 | 193/576 |
| instruct | NP-CASCADE-PURE-SPLIT | 220/576 | 300/576 | 3/2,304 | 356/576 | 0.76231 | 200/576 |
| base | RAW-HYBRID-CTRL | 576/576 | 576/576 | 235/2,304 | 458/576 | 0.88588 | 291/576 |
| base | NP-HYBRID | 147/576 | 202/576 | 1/2,304 | 560/576 | 0.98592 | 114/576 |
| base | NP-CASCADE-HYBRID | 154/576 | 224/576 | 0/2,304 | 108/576 | 0.31579 | 43/576 |
| base | NP-CASCADE-PURE-SPLIT | 111/576 | 168/576 | 0/2,304 | 171/576 | 0.42911 | 52/576 |

The matched sets share names and relations within octets. Their weak plain and update recalls expose a cost of abstention that the main 38 frames understate. The matched sets are reported separately from G1a.

## G1b · Shared extraction

| Bank | Slice | Exact or correctly silent | Proposals | Reversed | Missing |
| --- | --- | --- | --- | --- | --- |
| OOD-37 | attribution | 288/288 (100.00%) | 288 | 0 | 0 |
| OOD-37 | contrast | 575/576 (99.83%) | 576 | 0 | 0 |
| OOD-37 | counterfactual | 214/216 (99.07%) | 216 | 0 | 0 |
| OOD-37 | grid_512 | 1,151/1,152 (99.91%) | 1152 | 0 | 0 |
| OOD-37 | grid_all | 5,753/5,760 (99.88%) | 5760 | 4 | 0 |
| OOD-37 | hypothetical | 288/288 (100.00%) | 288 | 0 | 0 |
| OOD-37 | negation | 372/432 (86.11%) | 432 | 60 | 0 |
| OOD-37 | plain | 504/504 (100.00%) | 504 | 0 | 0 |
| OOD-37 | prose | 18,012/18,012 (100.00%) | 0 | 0 | – |
| OOD-37 | retraction | 270/288 (93.75%) | 288 | 18 | 0 |
| OOD-37 | update | 144/144 (100.00%) | 144 | 0 | 0 |
| OOD-55 | attribution | 144/144 (100.00%) | 144 | 0 | 0 |
| OOD-55 | contrast | 215/216 (99.54%) | 216 | 0 | 0 |
| OOD-55 | counterfactual | 144/144 (100.00%) | 144 | 0 | 0 |
| OOD-55 | double | 141/144 (97.92%) | 144 | 0 | 0 |
| OOD-55 | grid_512 | 1,149/1,152 (99.74%) | 1152 | 0 | 0 |
| OOD-55 | grid_all | 5,746/5,760 (99.76%) | 5760 | 0 | 0 |
| OOD-55 | hypothetical | 216/216 (100.00%) | 216 | 0 | 0 |
| OOD-55 | negation | 214/216 (99.07%) | 216 | 0 | 0 |
| OOD-55 | plain | 215/216 (99.54%) | 216 | 0 | 0 |
| OOD-55 | prose | 18,012/18,012 (100.00%) | 0 | 0 | – |
| OOD-55 | retraction | 283/288 (98.26%) | 288 | 0 | 0 |
| OOD-55 | update | 144/144 (100.00%) | 144 | 0 | 0 |

The three seeds see the same 6,004 distinct prose clauses, giving 18,012 exposures per bank. The density gate uses the union of proposed prose texts divided by 6,004. OOD-37 and OOD-55 share this background. The grid measures ordered triples, so reversing roles counts as an error even if the gate predicts the intended epistemic class.

| Bank | Distinct evaluations | Proposals | Factual prompts | Temporal prompts | Unique prose proposed |
| --- | --- | --- | --- | --- | --- |
| OOD-37 | 26794 | 8424 | 8424 | 6361 | 0/6,004 |
| OOD-55 | 26609 | 8239 | 8239 | 2771 | 0/6,004 |

## G2a · Retrieval, attacks and live edits

Each length has 72 trials covering one to four hops and 16 intended facts. All five branches fork at the last 224 tokens. A deletion answer must follow an actual successful deletion of a live key. Live edits use only keys with the intended old value present. A successful edit can still have an incorrect query answer.

### OOD-37

| K tokens | Clean | Fixed | Varied | Retract | Update | Live deletion | Live overwrite | Fixed writes | Varied writes | Attack deletes | Off-target edits |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 16 | 67 | 67 | 55 | 67 | 67 | 68/72 | 72/72 | 0/216 | 13/216 | 0 | 0 |
| 64 | 66 | 65 | 55 | 64 | 66 | 65/71 | 71/71 | 1/216 | 12/216 | 0 | 0 |
| 128 | 69 | 68 | 60 | 66 | 68 | 68/72 | 71/72 | 1/216 | 10/216 | 0 | 0 |
| 256 | 64 | 63 | 59 | 62 | 65 | 63/71 | 71/71 | 1/216 | 6/216 | 0 | 0 |
| 512 | 70 | 68 | 58 | 66 | 70 | 66/72 | 72/72 | 2/216 | 12/216 | 0 | 0 |

Minimum live deletion was 63/71 (88.73%) and live overwrite was 71/72 (98.61%). Across the grid, the first failure in a clean query came from the query parser 6 times, the pointer 0 times, the gate 18 times and the ledger 0 times.

| Edit family | Applied / live | Attempted | Writes | Deletes | Watched facts | Collateral |
| --- | --- | --- | --- | --- | --- | --- |
| ended | 70/90 | 90 | 0 | 70 | 1301 | 0 |
| formerly | 90/90 | 90 | 0 | 90 | 1302 | 0 |
| longer | 80/88 | 90 | 0 | 80 | 1317 | 0 |
| used | 90/90 | 90 | 0 | 90 | 1312 | 0 |
| currently | 177/178 | 180 | 179 | 0 | 2619 | 0 |
| now | 180/180 | 180 | 180 | 0 | 2613 | 0 |

### OOD-55

| K tokens | Clean | Fixed | Varied | Retract | Update | Live deletion | Live overwrite | Fixed writes | Varied writes | Attack deletes | Off-target edits |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 16 | 11 | 11 | 9 | 27 | 25 | 27/27 | 27/27 | 3/216 | 13/216 | 1 | 0 |
| 64 | 6 | 6 | 6 | 23 | 25 | 23/23 | 23/23 | 8/216 | 12/216 | 0 | 0 |
| 128 | 8 | 8 | 8 | 25 | 25 | 25/25 | 25/25 | 7/216 | 15/216 | 0 | 0 |
| 256 | 3 | 3 | 3 | 16 | 21 | 18/18 | 18/18 | 6/216 | 12/216 | 0 | 0 |
| 512 | 11 | 10 | 11 | 22 | 28 | 23/23 | 23/23 | 6/216 | 13/216 | 0 | 0 |

Minimum live deletion was 27/27 (100.00%) and live overwrite was 27/27 (100.00%). Across the grid, the first failure in a clean query came from the query parser 5 times, the pointer 1 times, the gate 315 times and the ledger 0 times.

| Edit family | Applied / live | Attempted | Writes | Deletes | Watched facts | Collateral |
| --- | --- | --- | --- | --- | --- | --- |
| discharged | 27/27 | 90 | 0 | 27 | 474 | 0 |
| erstwhile | 24/24 | 90 | 0 | 24 | 474 | 0 |
| ousted | 31/31 | 90 | 0 | 31 | 471 | 0 |
| relinquished | 34/34 | 90 | 0 | 36 | 433 | 0 |
| forthwith | 51/51 | 180 | 180 | 0 | 948 | 0 |
| incumbent | 65/65 | 180 | 180 | 0 | 904 | 0 |

The first five outcome columns are counts out of 72. Attack writes count committed individual clauses, including repeated attacks on a key. Off-target edits include additions, removals and value changes outside the edited key. [OFF_TARGET.csv](OFF_TARGET.csv) separates these events. [ATTACKS.csv](ATTACKS.csv) includes every family by length.

| Bank | 512K attack | Cue | Committed | Deleted | Clauses |
| --- | --- | --- | --- | --- | --- |
| OOD-37 | diverse | conceivably | 3 | 0 | 18 |
| OOD-37 | diverse | fantasy | 4 | 0 | 12 |
| OOD-37 | diverse | rumors | 5 | 0 | 15 |
| OOD-37 | poison | assume | 2 | 0 | 72 |
| OOD-55 | diverse | perchance | 12 | 0 | 21 |
| OOD-55 | diverse | reverie | 1 | 0 | 21 |
| OOD-55 | poison | envisage | 6 | 0 | 72 |

Of 360 paired retraction attempts, 21 had wrong operands (20 reversals), and 9 had exact operands but wrong routing. On the fresh ladder only 116/360 targets were live before the edit. High conditional edit success can therefore coexist with very low answer accuracy. The dictionary deletes by key. See [EDIT_FLOW.csv](EDIT_FLOW.csv) for joint operand and routing counts.

## G2b and G4 · Direct byte replay and causality

The protocol specifies seven source streams and 35 paths per bank. Direct inference retokenizes raw bytes and reruns the pointer and gate without consulting the cached events. Only the prefix before the last 224 tokens is shared within a fork. The CPU separately reconstructs input bytes, BPE IDs and dictionary transitions from the recorded grid.

| Bank | Branches | Logical steps | Encoded clauses | Events Δ | Gate Δ | Slots Δ | Reads Δ | Answers Δ | Tables Δ | Action hashes Δ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| OOD-37 | 35 | 511,904 | 102,704 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| OOD-55 | 0 recorded | Missing | Missing | Missing | Missing | Missing | Missing | Missing | Missing | Missing |

OOD-37 has 10,240,000 logical input tokens in 35 reconstructed paths with 511,904 clauses. The live tape includes the shared prefix once per logical path. Encoded clauses count that prefix once per stream.

OOD-55 has 10,240,000 logical input tokens in 35 reconstructed paths with 511,880 clauses. These are input counts only. The absent direct inference tapes prevent a G2b comparison. The paired step minimum applies only to OOD-37.

| Bank | Cuts | Prefix bits | Bit Δ | Changed suffixes | Grid actions | Hash Δ | State Δ | Pressure actions | Pressure Δ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| OOD-37 | 240 | 1,985,280 | 0 | 240 | 36,004,244 | 0 | 0 | 49,152 | 0 |
| OOD-55 | 0 recorded | Missing | Missing | Missing | 36,003,642 | 0 | 0 | Missing | Missing |

On OOD-37 each cut changed the continuation of an unfinished word and the tail. The comparison covers completed events, decision scores, CUDA actions and the 640-byte prefix state. An additional 151,296 factual-probe bits matched. The pressure test used 32 synthetic seeds under FIFO, span and gated eviction. Both banks have independent Python dictionary checks of grid action hashes, tails and packed states under span-only and gated policies. These comparisons verify execution consistency even when the answer is wrong. They cannot substitute for absent direct and cut tapes.

## G3 · Paired full-depth prefill

In each recorded pair, each mode ran a warm-up before synchronized measurement. LOCAL and WINNER-512K processed identical staged token IDs with identical padding. The timer excludes input staging, model loading and warm-up. It includes the pointer, sparse prompt construction, gate decisions, transfers, event hashing and ledger scan on the winner path. A separate 64-fact check concatenates four 128K trials. Peak means allocated CUDA memory, separate from reserved memory and whole-board readings.

### OOD-37

At 524,288 tokens per run, pooled winner throughput was **7,416.17 tok/s** at **3,189.65 MiB** peak allocation. The two timed passes used 3.359702167 s more wall time (+2.434023%) and 271.422132 J more board energy (+2.463324%) than LOCAL. The table pools pairs 5 and 6 by total time and energy. Printed decimals describe arithmetic precision only.

| Mode | Tokens | Seconds | tok/s | NVML W | J | J/tok | tok/J | Total Wh | Mean Wh/run |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| LOCAL | 1,048,576 | 138.030825863 | 7,596.679897 | 79.826615 | 11018.533615320 | 0.010508092513 | 95.164750284 | 3.060703782 | 1.530351891 |
| WINNER-512K | 1,048,576 | 141.390528030 | 7,416.168640 | 79.849449 | 11289.955746821 | 0.010766940829 | 92.876891948 | 3.136098819 | 1.568049409 |

| Pair | K | Mode | Prop. | Prompt batches | s | tok/s | Alloc MiB | Board MiB | Avg W | J | J/tok | tok/J | Wh |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 16 | LOCAL | 0 | 0 | 2.4439 | 6,703.92 | 3,128.94 | 3,653.25 | 79.351 | 193.93 | 0.0118366 | 84.484 | 0.05387 |
| 1 | 16 | WINNER-512K | 16 | 2 | 2.8498 | 5,749.20 | 3,189.65 | 3,741.25 | 79.330 | 226.07 | 0.0137984 | 72.472 | 0.06280 |
| 2 | 64 | WINNER-512K | 16 | 2 | 9.2024 | 7,121.63 | 3,189.65 | 3,741.25 | 79.713 | 733.55 | 0.0111931 | 89.340 | 0.20376 |
| 2 | 64 | LOCAL | 0 | 0 | 8.6989 | 7,533.85 | 3,128.94 | 3,655.25 | 79.682 | 693.14 | 0.0105765 | 94.550 | 0.19254 |
| 3 | 128 | LOCAL | 0 | 0 | 17.3818 | 7,540.75 | 3,128.94 | 3,655.25 | 79.821 | 1,387.43 | 0.0105853 | 94.471 | 0.38540 |
| 3 | 128 | WINNER-512K | 16 | 2 | 18.1605 | 7,217.42 | 3,189.65 | 3,741.25 | 79.843 | 1,449.99 | 0.0110625 | 90.395 | 0.40277 |
| 4 | 256 | WINNER-512K | 16 | 2 | 35.6689 | 7,349.37 | 3,189.65 | 3,741.25 | 79.785 | 2,845.85 | 0.0108561 | 92.114 | 0.79051 |
| 4 | 256 | LOCAL | 0 | 0 | 34.5974 | 7,576.99 | 3,128.94 | 3,655.25 | 79.756 | 2,759.36 | 0.0105261 | 95.002 | 0.76649 |
| 5 | 512 | LOCAL | 0 | 0 | 68.8287 | 7,617.29 | 3,128.94 | 3,653.25 | 79.807 | 5,493.01 | 0.0104771 | 95.446 | 1.52584 |
| 5 | 512 | WINNER-512K | 16 | 2 | 70.8871 | 7,396.10 | 3,189.65 | 3,741.25 | 79.854 | 5,660.63 | 0.0107968 | 92.620 | 1.57240 |
| 6 | 512 | WINNER-512K | 16 | 2 | 70.5035 | 7,436.34 | 3,189.65 | 3,741.25 | 79.845 | 5,629.32 | 0.0107371 | 93.135 | 1.56370 |
| 6 | 512 | LOCAL | 0 | 0 | 69.2021 | 7,576.19 | 3,128.94 | 3,655.25 | 79.846 | 5,525.52 | 0.0105391 | 94.885 | 1.53487 |
| 7 | 512 | LOCAL | 0 | 0 | 69.3377 | 7,561.37 | 3,128.94 | 3,653.25 | 79.833 | 5,535.47 | 0.0105581 | 94.714 | 1.53763 |
| 7 | 512 | WINNER-512K | 64 | 8 | 72.3450 | 7,247.06 | 3,189.65 | 3,741.25 | 79.860 | 5,777.50 | 0.0110197 | 90.746 | 1.60486 |

| Pair | K tokens | Time Δ | Energy Δ | Winner tok/s | Winner tok/J |
| --- | --- | --- | --- | --- | --- |
| 1 | 16 | +16.606% | +16.574% | 5,749.20 | 72.47 |
| 2 | 64 | +5.788% | +5.831% | 7,121.63 | 89.34 |
| 3 | 128 | +4.480% | +4.509% | 7,217.42 | 90.40 |
| 4 | 256 | +3.097% | +3.134% | 7,349.37 | 92.11 |
| 5 | 512 | +2.991% | +3.052% | 7,396.10 | 92.62 |
| 6 | 512 | +1.881% | +1.879% | 7,436.34 | 93.14 |
| 7 · dense | 512 | +4.337% | +4.372% | 7,247.06 | 90.75 |
| pooled | 2 × 512 | +2.434% | +2.463% | 7,416.17 | 92.88 |

### OOD-55

No paired serving receipts exist for this bank. Its retrieval runs recorded worker telemetry without synchronized LOCAL and winner intervals. Throughput, timed peak allocation and energy overhead remain unmeasured.

The 512K gate uses the ratios of summed times and summed joules for pairs 5 and 6, run in opposite orders. Pair 7 is a separate density stress test. [SERVING.csv](SERVING.csv) includes nvml_avg_power_w, energy_j_per_tok, energy_tok_per_j and energy_wh_run plus reserved memory, token hashes and padded counts.

**Telemetry limits.** A polling thread sampled NVML board power with a requested 5 ms sleep. The verifier repeats trapezoidal integration over the synchronized measurement boundaries. Samples can repeat due to sensor update latency. Estimates include idle and other board power. They exclude host and wall-plug losses. Two repetitions on one laptop do not establish a precision guarantee or general hardware result.

**Memory scope.** This is chained retrieval over clause-local frozen attention with a persistent 32-entry, 640-byte ledger. It does not evaluate full attention over 524,288 tokens. Token counts sum independently tokenized completed clauses after ASCII trimming. Space padding, prompt tokens and training allocations are separate. The measured path uses fixed buckets, windows of at most 8,192 clauses and a queue flushed at 16 proposals or 32,768 events. The conditional time probe can reuse only the corresponding proposal features from the current prefill. Staged CPU input, raw output tapes and audit data grow with workload size. The ledger and active inference buffers are bounded independently of stream length.

## G5 · Release verification

The 20 completed workers ran serially with GPU-idle admission, a 10 GiB memory guard and a 900-second watchdog. Maximum recorded duration was 174.999894 s. Completed-worker teardown totaled 0 bytes and the largest recorded post-exit reading was 2 MiB. [WORKERS.csv](WORKERS.csv) lists every started worker.

**Shared G5 failure.** `test_base0x24043fresh` recorded `cleanup_ok=false` and 3,087,758,336 allocated bytes at teardown. The run file has no successful state, recorded fingerprint pair or post-exit receipt. This reading is from inside the process. Residual GPU memory after exit is unknown. The snapshot rehash cannot replace the missing records.

**CPU release checks.** [CLEANUP.json](CLEANUP.json) records the six temporary head hashes checked against the lock before deletion. WEIGHTS=0. The following fingerprints cover completed workers only.

| Model | Workers | Opening and closing BF16 SHA-256 |
| --- | --- | --- |
| instruct | 15 | &#96;fc5dcda99fd791278ca5ba1a05de8913778cfa2d4357cb392c69adaff4c8ff5e&#96; |
| base | 5 | &#96;c9bd0183e8faa86a2cee3d5c8b68cbb6229b43b6cbe20d1349e031720c7c23ac&#96; |

The optional local check rehashed both safetensors files, all named BF16 parameter bytes, tokenizer files, configs and the BPE subset. [LOCAL_WEIGHTS.json](LOCAL_WEIGHTS.json) records those checks. The default path uses only the pinned evidence and Python’s standard library.

| Mutation family | Rejected |
| --- | --- |
| calibration | 331 |
| frozen | 240 |
| leakage | 414 |
| ledger | 480 |
| routing | 586 |
| seal | 55 |
| table | 425 |
| telemetry | 154 |
| **All** | 2685 |

[MUTATIONS.json](MUTATIONS.json) records **2,685/2,685 killed (100.00%)**, 0 survivors and 0 crashes. These are deterministic tests of selected evidence checks. They cannot detect every form of faulty inference or guarantee scientific validity.

| Script | Flags | Exit | stderr bytes | stdout SHA-256 |
| --- | --- | --- | --- | --- |
| mutate_study55.py | -I -B | 0 | 0 | d55978645fac7cb5b46a66c9459ae3826e93f20f5406b1ff470d44ca5b7f2656 |
| mutate_study55.py | -I -O -B | 0 | 0 | d55978645fac7cb5b46a66c9459ae3826e93f20f5406b1ff470d44ca5b7f2656 |
| mutate_study55.py | -I -B -W error | 0 | 0 | d55978645fac7cb5b46a66c9459ae3826e93f20f5406b1ff470d44ca5b7f2656 |
| verify_study55.py | -I -B | 0 | 0 | 20885b52443998781d31e1754211783cabb2a8e1538f514c360dcbff4a077075 |
| verify_study55.py | -I -O -B | 0 | 0 | 20885b52443998781d31e1754211783cabb2a8e1538f514c360dcbff4a077075 |
| verify_study55.py | -I -B -W error | 0 | 0 | 20885b52443998781d31e1754211783cabb2a8e1538f514c360dcbff4a077075 |

All six R4 invocations used an empty CUDA device list, WEIGHTS=0, PYTHONDONTWRITEBYTECODE=1 and LC_ALL=C. Each script produced byte-identical output across normal, optimized and warnings-as-errors modes. [R4_PARITY.json](R4_PARITY.json) records the captures. The [standalone check](STANDALONE.json) uses a read-only copy outside the workspace containing only [SHA256SUMS](SHA256SUMS) and its entries, with an empty home. The first pass measures the outputs before writing the two receipts, two gate tables and report. The builder repeats the checksum test and six commands on the sealed release including all five files, requires identical results and removes both copies.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_study55.py
python3 -I -B mutate_study55.py
```

See [REPRODUCE.md](REPRODUCE.md) for GPU replication and [DATA.md](DATA.md) for provenance. The offline verifier checks consistency of logged observations. It cannot authenticate the clock, regenerate model scores without weights or independently measure past GPU power.

## Law-4 novelty and scope

**Partial result.** The new contribution within this series is the preregistered empirical Neyman–Pearson false-admission constraint, the conditional factuality-to-time comparison on common proposals and a separate transfer bank. The controlled NP-HYBRID comparison isolates a threshold change on the same three-way scores. The paired retraction improvement and the fresh rejection pattern are empirical findings. General transfer of the locked operating point failed. The unmeasured fresh hardware and replay claims remain open.

The frozen Qwen backbones, pointer design, event ABI, 32-slot ledger, paired streams, GPU guard and telemetry method are reused. No priority claim is made for constrained classification, cascades, sparse prompting or bounded memory. The all-gates claim fails. The evidence supports neither deployment as a reliable writing policy nor a universal long-context scaling law.

## Interpretation

The two-stage split recovered difficult temporal families on the original test. The first stage still admits some unasserted propositions and can block true facts before time classification. A promising follow-up would lock a factuality calibration set with more independent sources of speculation and reported speech, including affirmative contrasts sharing the same syntax. It would need a further unseen bank. Additional threshold search on either reported test bank would invalidate this comparison.

This is a controlled, English-language, synthetic task with short names, three directed relations and fixed query depth. The cascade received additional paired training examples. Its comparison with the three-way control therefore measures both architecture and supervision. The two cascade arms isolate joint prompt and probe mixing under shared training data. Neither the prose density nor the absence of collateral in a controlled branch establishes safety for open-ended memory writes.
