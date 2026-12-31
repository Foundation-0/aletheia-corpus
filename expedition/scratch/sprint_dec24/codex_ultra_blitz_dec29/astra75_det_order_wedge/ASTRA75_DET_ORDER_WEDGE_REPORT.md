# ASTRA-75 · Deterministic provenance replay and a frozen-state edge probe

**The preregistered primary failed the accuracy gates.** KG-1 and KG-4 passed. KG-2 and KG-3 failed. One guarded RTX 3080 Laptop GPU run completed, with independent CPU replay of the fit, all 6,696 scored rows and the board telemetry. The [sealed verdict](phase2/VERDICT.json) uses W_edge + DET-ORDER as the sole primary and MGC3(ln 2) + DET-ORDER as the sole zero-weight reference.

The probe gained **245 short answers** and **149 edit answers** over the live reference. Its 95.434 ms mean edit latency was **11.24× faster** than the 1,072.806 ms historic ASTRA-74 primary. Yet the same probe lost **253 OOD answers** against the live reference. It labeled 479 of 876 true OOD writes nonbinding. Those cases contain no competing candidates for ordering to resolve. **The excess OOD errors arise before graph replay.** No fallback was added and no arm was promoted after testing.

## Gate decisions

| Gate | Verdict | Evidence against the frozen requirements |
|---|---|---|
| KG-1 | PASS | Zero exact residual, 92/92 assigned kills, three identical R4 modes, zero measured overlaps, unchanged backbone, 6,146 FP32 parameters ≤8,192 |
| KG-2 | FAIL | Full DOC 60/72 vs ≥64, zero order flips and zero decoys vs ≤2. Edits 149/216 vs ≥180. |
| KG-3 | FAIL | Short 445/648 vs ≥540, OOD 64/360 vs ≥330, 512K 17/72 vs ≥66 |
| KG-4 | PASS | Global allocation 3,009.335 MiB ≤3,300, 0 B OOD range. Means of 38.301 ms at 512K and 95.434 ms per edit vs <120 and <150. Short and OOD nulls both zero vs ≤2 each. Real 5 ms NVML polling, zero final CUDA bytes, 2 MiB after exit. |

## Matched observations

Every score uses the full population. The edit subset is included in T1–T3. A paired win means that the primary alone answered correctly. A loss means that only the comparator answered correctly. The last column uses ASTRA-74’s calibrated MGC3 + K4 primary on the same archived queries. All other score columns are from this run. [Full rows](phase2/QUERIES.csv) and [score summary](phase2/SUMMARY.json) retain the individual results and denominators.

| Original population | FIXED | MGC3 ln 2 | W_edge | Primary wins / losses vs MGC3 | Primary wins / losses vs ASTRA-74 primary |
| --- | ---: | ---: | ---: | ---: | ---: |
| DOC-FRAME-72 | 36/72 | 44/72 | 60/72 | 25 / 9 | 17 / 7 |
| T1 | 60/216 | 60/216 | 113/216 | 82 / 29 | 67 / 30 |
| T2 | 68/216 | 68/216 | 155/216 | 93 / 6 | 77 / 20 |
| T3 | 72/216 | 72/216 | 177/216 | 121 / 16 | 55 / 24 |
| T1–T3 | 200/648 | 200/648 | 445/648 | 296 / 51 | 199 / 74 |
| Edit subset | 0/216 | 0/216 | 149/216 | 149 / 0 | 118 / 11 |
| OOD-58 | 311/360 | 317/360 | 64/360 | 4 / 257 | 9 / 224 |
| OOD 16,384 | 67/72 | 66/72 | 13/72 | 1 / 54 | 2 / 47 |
| OOD 65,536 | 59/72 | 60/72 | 7/72 | 0 / 53 | 1 / 47 |
| OOD 131,072 | 63/72 | 64/72 | 13/72 | 1 / 52 | 3 / 44 |
| OOD 262,144 | 58/72 | 65/72 | 14/72 | 0 / 51 | 1 / 45 |
| OOD 524,288 | 64/72 | 62/72 | 17/72 | 2 / 47 | 2 / 41 |

| DOC diagnostic | Full /72 | Isolated /72 | Decoys full / isolated | Order flips full / isolated | Both frames right full / isolated out of 36 |
| --- | ---: | ---: | ---: | ---: | ---: |
| FIXED | 36 | 41 | 16 / 20 | 0 / 0 | 5 / 5 |
| MGC3 ln 2 | 44 | 50 | 11 / 14 | 0 / 0 | 13 / 14 |
| W_edge | 60 | 67 | 0 / 0 | 0 / 0 | 29 / 32 |

| Scrambled population | FIXED | MGC3 ln 2 | W_edge |
| --- | ---: | ---: | ---: |
| DOC-FRAME-72 | 0/72 | 0/72 | 0/72 |
| T1 | 0/216 | 0/216 | 0/216 |
| T2 | 0/216 | 0/216 | 0/216 |
| T3 | 1/216 | 1/216 | 0/216 |
| T1–T3 | 1/648 | 1/648 | 0/648 |
| Edit subset | 0/216 | 0/216 | 0/216 |
| OOD-58 | 1/360 | 1/360 | 0/360 |
| OOD 16,384 | 0/72 | 0/72 | 0/72 |
| OOD 65,536 | 0/72 | 0/72 | 0/72 |
| OOD 131,072 | 0/72 | 0/72 | 0/72 |
| OOD 262,144 | 1/72 | 1/72 | 0/72 |
| OOD 524,288 | 0/72 | 0/72 | 0/72 |

DOC isolation reads only the contested slot. The primary answered 67 isolated cases correctly but just 60 end to end. The 60 full answers include 29 complete counterfactual pairs. All arms were stable under presentation reversal. Scrambled hits measure accidental agreement, so lower is better. The primary's tendency to abstain on true writes also makes null hits less likely.

## What failed and what improved

The [seven-bucket audit](AUDIT75.json) assigns each original miss once per arm. A miss by the annotated pointer oracle takes priority. Otherwise the audit follows the correct path to the first differing slot. The two historical “wrong winner” categories refer here to a nonbinding candidate that took effect or an obsolete write left active. If neither applies, the correct write was ignored or retracted. This is a translation of the ASTRA-74 taxonomy to a system with no tournament. The audit includes per-miss offsets and actions and verifies every original answer against the predecessor's independent resolver.

| Primary first error | DOC | Short | Edit subset | OOD |
| --- | ---: | ---: | ---: | ---: |
| Annotated oracle already missed | 0 | 9 | 3 | 10 |
| Singleton ignored | 8 | 93 | 15 | 286 |
| Singleton falsely retracted | 0 | 7 | 2 | 0 |
| Nonbinding candidate took effect | 0 | 41 | 19 | 0 |
| Obsolete write survived | 0 | 9 | 9 | 0 |
| Correct write ignored, no wrong winner | 4 | 39 | 15 | 0 |
| Correct write retracted, no wrong winner | 0 | 5 | 4 | 0 |
| Total misses | 12 | 203 | 67 | 296 |

| Population and arm | True writes accepted | Nonbinding ignored | Contested slots correct | Latest of multiple writes resolved |
| --- | ---: | ---: | ---: | ---: |
| DOC-FRAME-72 MGC3 | 206/216 | 36/72 | 50/72 | — |
| DOC-FRAME-72 W_edge | 201/216 | 72/72 | 67/72 | — |
| T1–T3 MGC3 | 1758/1821 | 44/1600 | 135/591 | 135/214 |
| T1–T3 W_edge | 1601/1821 | 1556/1600 | 493/591 | 188/214 |
| Edit subset MGC3 | 711/752 | 6/801 | 135/376 | 135/214 |
| Edit subset W_edge | 672/752 | 781/801 | 325/376 | 188/214 |
| OOD-58 MGC3 | 842/876 | — | — | — |
| OOD-58 W_edge | 397/876 | — | — | — |

**Edit supersession.** The primary resolved 188 of the 214 multi-write slots to the latest annotated value. The live reference resolved 135 and ASTRA-74's K4 tournament had picked the later write 101 times. The historical number measures selection before the winner's unary action. The live numbers measure the final value after all actions. Of the 176 slots where the primary recognized every true write, 167 ended correctly. In the remaining nine, a later nonbinding edge still changed the state. The guarantee from exact replay is conditional on the semantic labels.

**Short cases.** MGC3 ignored only 44 of 1,600 nonbinding edges across T1–T3. The probe ignored 1,556, at the cost of accepting 157 fewer true writes. The primary first went wrong on a nonbinding competitor in 41 short misses, down from 230 in the historical ASTRA-74 primary. It also ignored 93 singleton writes at the first error, up from 22. The two effects explain why the short gain left 95 correct answers still needed to reach KG-3. Edits alone fell 31 short of KG-2.

**DOC.** The probe rejected all 72 nonbinding entries, with zero decoy answers. Eight misses first lost a singleton and four first lost a contested true write. An isolated failure can coincide with a failed upstream hop. These first-error counts therefore need not equal the isolated miss count.

**OOD.** The primary correctly classified 397/876 reachable writes (45.3%), compared with 842/876 (96.1%) for MGC3. All 479 other primary edge decisions were nonbinding. There were zero false retractions. A single dropped write breaks a multi-hop chain. At the query level, 286 of 296 misses first lost a singleton and ten already failed with annotated actions. Errors were present from 16K onward. A 512K memory or ordering failure cannot explain this pattern.

| Original OOD phrasing | W_edge writes | MGC3 writes |
|---|---:|---:|
| Logbook listing | 49/329 | 320/329 |
| Consular log | 142/262 | 259/262 |
| Notary certification | 206/285 | 263/285 |

The [post-run cross-check](CROSSCHECK75.json) also separates roles. The most extreme joint cell was “friend” in a logbook listing, with 2/115 accepted versus 110/115 for MGC3. These descriptive splits point to poor transfer across wording and relations. They do not identify which training choice caused it. The primary was frozen throughout. No test-derived prompt, threshold, retraining or fallback entered these numbers.

There were **no annotated retractions** among the original reachable edges. The synthetic validation split and exact replay tests cover removal. The benchmark offers no estimate of true retraction recall on these domains.

## Resource measurements

Times cover queries on **precomputed pointer tapes**, including reachable-edge search, tokenization, all required forwards, reduction, graph walk and synchronization. Ingestion, model setup, fitting and separate control spans are excluded. The historical speed ratio is a comparison across runs. GPU scheduling and batch shapes can affect it. At 512K, the primary processed 175 short spans across 72 queries. The model never ingested a 524,288-token sequence during query timing.

**Board only.** NVML measures whole-board power, including other board activity, and excludes host energy. The [raw trace](phase2/NVML.json.gz) includes separate measured interval endpoints. For each group, integrate milliwatts over monotonic nanoseconds with trapezoids. Divide summed joules by summed time for `nvml_avg_power_w`, by logical tape tokens for `energy_j_per_tok` and by 3,600 for `energy_wh_run`. The reciprocal token rate is `energy_tok_per_j`. Logical token counts describe each source tape. Only retrieved evidence passes through the encoder. Groups overlap. The last energy row combines both controls because they share identity observations.

| Primary population | Mean ms | Board W | J / logical token | Logical tokens / J | Wh |
| --- | ---: | ---: | ---: | ---: | ---: |
| DOC-FRAME-72 | 62.085 | 74.8215 | 0.000283525398 | 3,527.021 | 0.092906 |
| T1 | 74.374 | 79.2181 | 0.00061646444 | 1,622.154 | 0.353505 |
| T2 | 73.355 | 78.6036 | 0.000603305105 | 1,657.536 | 0.345959 |
| T3 | 74.957 | 76.1613 | 0.000597323061 | 1,674.136 | 0.342529 |
| T1–T3 | 74.229 | 77.9867 | 0.000605697535 | 1,650.989 | 1.041994 |
| Edit subset | 95.434 | 77.7477 | 0.000776344837 | 1,288.087 | 0.445187 |
| OOD-58 | 38.633 | 78.1792 | 1.51100895e-05 | 66,180.945 | 0.302028 |
| OOD 16,384 | 40.939 | 77.2937 | 0.000193133693 | 5,177.760 | 0.063286 |
| OOD 65,536 | 37.004 | 79.2328 | 4.47377742e-05 | 22,352.475 | 0.058639 |
| OOD 131,072 | 40.036 | 77.3443 | 2.36248745e-05 | 42,328.267 | 0.061931 |
| OOD 262,144 | 36.884 | 78.7551 | 1.10808027e-05 | 90,246.170 | 0.058095 |
| OOD 524,288 | 38.301 | 78.4260 | 5.72933846e-06 | 174,540.221 | 0.060076 |
| Null T1–T3 | 5.700 | 77.0878 | 4.59779637e-05 | 21,749.550 | 0.079097 |
| Null OOD-58 | 4.595 | 78.1510 | 1.79659872e-06 | 556,607.320 | 0.035911 |
| All primary spans | 34.295 | 77.6587 | 3.71897991e-05 | 26,889.094 | 1.651251 |
| Both controls together | 45.102 | 77.5622 | 4.8847821e-05 | 20,471.742 | 2.168875 |

| Logical tokens | Peak allocated B | Reserved MiB | Board peak MiB | Primary edges | MGC3 fallbacks |
| --- | ---: | ---: | ---: | ---: | ---: |
| 16,384 | 3,114,776,576 | 3,030.000 | 3,539.250 | 179 | 17 |
| 65,536 | 3,114,776,576 | 3,030.000 | 3,539.250 | 173 | 19 |
| 131,072 | 3,114,776,576 | 3,030.000 | 3,539.250 | 179 | 19 |
| 262,144 | 3,114,776,576 | 3,030.000 | 3,539.250 | 170 | 13 |
| 524,288 | 3,114,776,576 | 3,030.000 | 3,539.250 | 175 | 13 |

The 72 primary 512K spans consumed 216.2753 J across 37,748,736 logical tokens. The [energy receipt](phase2/ENERGY.json) preserves full precision. Across the meter lifetime, including setup, synthetic extraction, controls, idle gaps and teardown, the trace covers 246.772 s at 65.490 W for 16,161.13 J or 4.4892 Wh.

**Polling limitations.** The real NVML thread requested 5 ms sleeps. Its 41,768 samples had a 5.298 ms median gap and 12.851 ms 99th percentile. The longest 988.749 ms gap fell outside all measured intervals. Within original primary queries, the largest integration interval was 27.921 ms and 13 of 1,080 queries had only their two endpoint measurements. These are sampled power estimates. Actual intervals vary with scheduling and NVML call time. The [supplement](CROSSCHECK75.json) reports gaps separately for each span type.

The per-length peak is the maximum across 72 original primary queries with peak tracking reset before each. All five peaks were 2,970.482 MiB. The maximum across setup, synthetic extraction, primary and control work was 3,155,516,416 B (3,009.335 MiB). The corresponding whole-board NVML high of 3,539.25 MiB exceeds 3,300 MiB. The sealed limit applies to **PyTorch allocated memory**. Reserved blocks and device-context overhead affect these other measures.

## Execution and integrity

The [guard log](GUARD75.log) records exclusive heavy-loader admission with 11,560,876 KiB available, 2 MiB GPU use and no active compute application. The wrapper used the requested 10 GiB minimum, idle GPU and 1,800 s timeout. The single [worker opening](phase2/WORKER_OPEN.json) used the offline Python environment, expandable CUDA segments, PyTorch 2.15.0+cu132 and an NVIDIA GeForce RTX 3080 Laptop GPU.

The [fit receipt](phase2/FIT.json) predates the [evaluation opening](phase2/TEST_OPEN.json). Extraction covered 870 synthetic observations in 87 batches. Fitting all candidates from cached features took 0.376597 s on CPU. For λ = 0.0001, 0.001, 0.01, 0.1, 1 and 10, validation hits were 143, 144, 143, 134, 114 and 107 out of 150. The unique best was **λ = 0.001** with 66/69 writes, 21/21 removals and 57/60 nonbinding records correct. Its maximum absolute normal-equation residual was 2.69 × 10⁻¹² before FP32 storage. The training split fit perfectly. The validation result was used for selection and does not demonstrate OOD generalization.

The [frozen probe](phase2/W_edge.npy) raw parameter digest is `b98a6d9dfa2cb3bba27af5c3433a52109223b446ec103783e2de3c77fddcd916`. Opening and closing encoder fingerprints both equal `fc5dcda99fd791278ca5ba1a05de8913778cfa2d4357cb392c69adaff4c8ff5e`. Backbone trainable parameters, updates, OOMs and final allocated and reserved bytes were zero. After the worker exited, the supervisor still held the guard and measured 2 MiB via `nvidia-smi`. See [teardown](phase2/GPU_TEARDOWN.json).

The [schedule](phase2/SCHEDULE.json) records 1,080 originals, 1,080 scrambles and 72 independent DOC reversals. The primary made 5,048 edge observations in 1,303 batches, with **zero pair prompts and zero primary fallbacks**. There were 5,048 shared identity prompts and 980 additional rotations for 490 low-margin edges. The [cross-check](postrun75.sh) matched all 6,028 control prompt hashes, with multiplicity, to the historical unary observations and reproduced FIXED and MGC3 actions using the ASTRA-74 reducer on the new logits. The live reference scored 317/360 OOD versus the historical 316/360, and 44/72 DOC versus 45/72. Using the live comparison avoids silently substituting the earlier logits.

The guarded CPU replay refit the head from the saved [synthetic features](phase2/synthetic_features.npy), verified FP32 equality, retokenized the queries, rescored [evaluation features](phase2/eval_features.npy), replayed [letter logits](phase2/OUTPUTS.json.gz), and checked all rows and 4,465 meter spans. It did not rerun the backbone. The replay digest is `0bb7802265399b0cd7b8344314a0c2d1e7af4fd63ec5baf62e318eb22c4e4e56`. The 17-entry [Phase 2 manifest](phase2/SHA256SUMS.txt) SHA-256 is `2a31ef4d3028dd44717412eb5921f581808962e94e9596c0c5c9e3e32412b81b`.

## What the experiment identifies

All three live arms use the same end offsets, role-wide retraction, pointer candidates and parsed query. The primary changes the prompt, hidden representation and decision rule together. The paired difference measures the effect of that package. It cannot isolate the contribution of any one component. The FIXED control shares its identity scores with the MGC3 reference. Neither adds weights. No primary result can trigger a letter prompt or a second pass.

The [ASTRA-74 operator](../astra74_margin_k4_adjudicator/src/symcancel74.py) already used chronological replay for its unary FIXED and MGC3 ln 2 arms. Only its designated primary suppressed tournament losers. Comparing to that primary changes both selection and classification. Historical batch shapes can also change finite-precision results. A separate treatment effect for deterministic ordering alone is therefore unavailable. The direct test of supersession is the exact replay check plus the measured subset containing multiple annotated writes.

### Frozen benchmark and graph

The experiment reuses the pinned [fixture generator](../astra70_prov_graph_lazy_adjudication/fixtures70.py), six-field evidence records and ASTRA-74 adapter. Seeds are 24017, 24043 and 24089. Archive checks join token-stream and graph hashes, indexed prefixes, queries, targets and populations. Each original has a matched hash-rotated null that changes both endpoints and provenance mentions while preserving the question and target. DOC also has 72 separate forwards with reversed candidate presentation. Reversal preserves timestamps. The 36 frame counterfactuals change which candidate is official. Those are distinct tests.

[DET-ORDER](src/det_graph.py) collects every distinct candidate reachable along the parsed route, including alternative values, with an inherited cap of 24. Each subject–role pair has at most one live value. Sort by increasing integer end offset, then lexicographic immutable record ID `(x,r,y,text,prev)`. A write replaces the slot, a retraction clears it even if its named object differs, and a nonbinding entry leaves it unchanged. This agrees with [Ledger.step](../astra58_gpu_prompt_cascade_512k/ledger48.py) and the default [ASTRA-72 replay](../astra72_symcancel_adjudicator/src/symcancel72.py). Actual end offsets are distinct. Ties are stress-tested synthetically. Walking the resolved graph stops on the first missing slot. A hit requires exact target equality and, for OOD, a correct parsed query. There is no oracle routing at inference.

For any prefix, the slot is the value of the last effective write unless the last effective event was a retraction or there was no effective event. The three transition cases preserve this invariant by induction. Sorting gives the same order for every presentation. Insertion of arbitrary **correctly labeled** nonbinding events cannot change the slot. A semantic error can still admit a later decoy or erase the right answer. No pairwise comparison is needed.

### Frozen classifier and zero-weight reference

The checkpoint is `Qwen2.5-1.5B-Instruct`, revision `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`, from the offline snapshot under `~/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B-Instruct/snapshots/`. The sealed plan contains the three file digests and prompts. Both paths use BF16 SDPA, disabled TF32 and the last real token of right-padded input. The immediately preceding sentence supplies context unless it was itself a proposal. A separate previous proposal is masked. Neither path sees suite labels, target values, historical answers, oracle actions or the position during semantic classification.

The primary [extractor](src/benchmark75.py) uses a letter-free question, subject, role, context and entry. It takes two 1,536-dimensional last-token residuals after blocks 22 and 28, before final output normalization. It normalizes each to unit length in FP32 and concatenates them in one forward pass. The [probe](src/wedge_probe.py) predicts two coordinates. Fixed orthonormal directions (1,−1,0)/√2 and (1,1,−2)/√6 map them into the zero-sum plane of three class scores. Removing a shared score offset preserves argmax. This gives 2 × (3,072 + 1) = **6,146 learned scalars, 24,584 bytes**. No fitted normalization statistics or learned compression matrix are stored. Array file headers and archived feature observations are separate from learned weights.

The ridge objective is summed squared distance to projected one-hot targets plus λ times the squared slope norm. The intercept is unpenalized. With centered design X and centered targets Y, the slope solution is Xᵀ(XXᵀ + λI)⁻¹Y. The implementation solves the linear system in FP64 and checks both slope and intercept normal equations before converting to FP32. Synthetic validation alone selects λ by maximum hits, then lower mean squared error, then larger λ. No validation rows are added to the fit. Class ties use write, retract, nonbinding priority.

FIXED uses the original three tied letter logits projected in FP32. MGC3 uses that row alone when the top-two gap exceeds ln 2. Otherwise it requests the two remaining cyclic permutations, subtracts each row mean, maps class c to letter (c + rotation) mod 3 and averages. The exact gap comparison uses ln 2 = 2 atanh(1/3) with a positive series tail bounded by (9/4)·3⁻ᵏ/k at next odd exponent k. The verifier independently brackets the same value using 2(atanh(1/5) + atanh(1/7)). Rational bounds separate every finite rational gap. Exactness covers the integer state machine and rational reduction of observed logits. Encoder arithmetic, fitting and physical measurements have finite precision.

### Training isolation and CPU evidence

The [generator](src/synthetic_train_gen.py) uses seed 750431 and a fresh [corpus](SYNTHETIC75.json) of shipping, herbarium, observatory and library records. The training split contains 335 writes, 100 removals and 285 nonbinding examples. Validation has 69, 21 and 60 respectively. Name sets are disjoint across the splits. Framed pairs deliberately give the same sentence opposite statuses under different preceding sentences. Nonbinding examples include negation, hearsay, counterfactuals, questions, rejected drafts and unrelated mentions.

During design, the lexical veto rejected some draft wording and names. Revisions used overlap information only. The final [disjointness audit](DISJOINTNESS_AUDIT.json) covers both splits jointly against 13 populations, including DEV74, edits, each OOD length and scrambled provenance. It includes every unique tape clause, filler, question and previous-sentence plus proposal record. The synthetic side contains 803 distinct subject names, 803 value names, 16 roles, 765 masked templates, 5,937 word four-grams, 2,226 masked four-grams and 11,560 Qwen token four-grams. All measured intersections are zero. Words are case-folded alphanumeric sequences. Templates replace entity, value and relation tokens with one common marker. Checks apply within records, including joined evidence pairs. Fixed model instructions are excluded. This tests lexical reuse under explicit normalization. It cannot rule out shared meanings or pretraining exposure.

[Verification](VERIFICATION.json) reports zero rational residual, 4,155 state trials, 4,320 whole-tape versus reachable replay comparisons across prefixes, originals and nulls, and no prefix drift. Annotated pointer replay scores 72/72 DOC, 639/648 short, 213/216 edits, 350/360 OOD and 70/72 at 512K. These are diagnostics for errors already present in parsing or pointers. They are not mathematically strict upper bounds on accidental hits.

The [mutation suite](MUTATIONS.json) killed 92/92 by their designated checks, with zero survivors and zero misattributions. [R4](R4_PARITY.json) records six successful processes across `-I -B`, `-I -O -B` and `-I -B -W error`. Both programs had byte-identical stdout and JSON across modes and empty stderr. The AST pass covered all 12 study Python files and found no bare assertions. The [CPU rehearsal](DRY_RUN.json) used simulated features and power, exercised 28 gate boundaries, and replayed 6,696 output rows.

The [preregistration](PREREGISTRATION_GPU75.json) SHA-256 is `566077682bc131cb0fe0bd9e64fab86be5536b0b26635435d1c0186332bd2796`. The 22-entry [Phase 1 manifest](SHA256SUMS.txt) SHA-256 is `2acfe0d38e38f79a25bd6e4f62d3d22ed1c460acd7576c524495060bfca4c035`. Both were verified before guarded admission.

## Reproduce the checks on CPU

Run from the study directory with the pinned sibling studies and local environment present. The following commands do not reopen the GPU test.

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c PREREGISTRATION_GPU75.sha256
sha256sum -c SHA256SUMS.txt
"$py" -I -B src/register75.py
"$py" -I -B src/run_r4.py --check
bash src/guard75.sh --dry-run
(cd phase2 && sha256sum -c SHA256SUMS.txt)
"$py" -I -B src/run_gpu75.py --replay
"$py" -I -B src/audit75.py | cmp - AUDIT75.json
bash postrun75.sh | cmp - CROSSCHECK75.json
sha256sum -c DELIVERY_SHA256SUMS.txt
```

The [delivery manifest](DELIVERY_SHA256SUMS.txt) covers both sealed phases, this report, the guard log, the descriptive audit and the supplementary CPU cross-check. The ongoing session log and transient caches are excluded.
