# Triad Pareto Report

Shared CPU fixture for bayt-al-hikma#43, weft-loom#104, and kernels#103.
Schema `triad-ah-fixture-v1`. No GPU run. No second training run.

## Verdict

`DO_NOT_PROMOTE`.

Point estimates on this fixture:

- Arm D clears the semantic veto on train-language minimal pairs, abstains on the ambiguous pronoun, and recovers quotation and wordplay by a residual fetch.
- Arm B scores 0 on quotation and 0 on the root-pun controls, so the failure-control battery is alive.
- Ctrl-6, the oracle conceptual ceiling, passes held-out Swahili hops and still scores 0 on quotation, because gold C does not contain residual R.
- No deployable arm passes Swahili. That is a transfer miss under a train-language lexicon, and it blocks any language-universal claim.
- Cold Arm B is dearer than Arm A1 at L=32,64 and cheaper at L=128,256,512.
- Amortized crossover L (index once per seed) is 32. Cold crossover L is 128. A crossover of 32 means the graph bill is already cheaper at the shortest bucket. A crossover of 0 means it never undercuts Arm A1 on this grid.
- Unconstrained FLOPs per correct answer can favor a cheap low-accuracy arm. Matched-accuracy cost is the decision view. Holm-adjusted sign tests on 5 invariant seeds stay above 0.05, so P3 stays shut.

Promotion gate P1 (semantic drop and abstention): 1.
Promotion gate P2 (Arm B fails residuals, Arm D recovers them, fetch stays under 35% of non-quotation items): 1.
Promotion gate P3 (cost dominance plus Holm across families): 0.
Descriptive amortized-cost dominance of D over A1, A2, Ctrl-1, Ctrl-3, and F: 1.

## What the numbers are

Every arm is a deterministic information-access policy on one fixture. The train-language parser is a lexicon, so Arabic, English, Turkish, and Japanese semantic misses come from what the arm stores, not from missed cues. Swahili cues are absent from that lexicon. Queries are canonical probe strings. This is an upper bound under a perfect train-language lexicon, not a learned encoder result.

FLOPs are preregistered integer bills on measured shapes. Token transformer core is `8*L*L + 40*L`. Recurrent core is `24*L` with a ring of 24 events and 80 surface tokens. Graph encode adds a typed-root index of 60000 FLOPs, charged cold on every item and, separately, once per seed. Stage bills sum to the end-to-end total. `train_flops` is the alignment pass over the train lexicon and is not folded into inference FLOPs.

RAPL: UNREADABLE. Energy is not reported in joules. Accounted wall is `e2e_flops / 64` microseconds. Host `perf_counter` and the tracemalloc peak are excluded so three interpreter modes stay byte-identical. Peak bytes in the table are accounted input + concept + residual + output + activation. A tracemalloc sample is taken during the run and discarded.

Seeds 101,202,303,404,505 share one test output. `seed_output_invariant=1`. The sign test still treats the five paired differences as five identical signs.

## Decision table

Deployable arms and the oracle ceiling. Accuracy is basis points (10000 = 100%). FPC is amortized inference FLOPs per correct answer, floor division. Loaded FPC adds train FLOPs. Veto is 1 when negation, role swap, scope, evidentiality, or binding-order accuracy is short of perfect.

| Arm | Class | Acc | Correct | Cold e2e | Amort e2e | FPC amort | Loaded FPC | Train FLOPs | Peak bytes | Quote | Veto |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A1 | deployable token transformer | 79.54% | 175/220 | 125011392 | 125011392 | 714350 | 714411 | 10600 | 10564 | 5/5 | 1 |
| A2 | deployable recurrent | 31.81% | 70/220 | 1400256 | 1400256 | 20003 | 20155 | 10600 | 3972 | 2/5 | 1 |
| B | deployable invariant-only | 84.09% | 185/220 | 14076060 | 936060 | 5059 | 5117 | 10600 | 6464 | 0/5 | 0 |
| C | deployable residual stored, core blocked | 84.09% | 185/220 | 14473282 | 1333282 | 7206 | 7264 | 10600 | 8823 | 0/5 | 0 |
| D | deployable adaptive residual | 90.90% | 200/220 | 14518456 | 1378456 | 6892 | 6945 | 10600 | 8823 | 5/5 | 0 |
| E | deployable dual stream | 90.90% | 200/220 | 139444806 | 126304806 | 631524 | 631577 | 10600 | 17015 | 5/5 | 0 |
| F | deployable non-graph latent | 22.72% | 50/220 | 817344 | 817344 | 16346 | 16558 | 10600 | 2500 | 0/5 | 1 |
| Ctrl-1 | deployable generic compression | 11.36% | 25/220 | 265408 | 265408 | 10616 | 10701 | 2120 | 2369 | 0/5 | 1 |
| Ctrl-2 | deployable graph, English lexicon only | 45.45% | 100/220 | 13862228 | 722228 | 7222 | 7328 | 10600 | 6460 | 0/5 | 1 |
| Ctrl-3 | deployable pivot via English | 63.63% | 140/220 | 125273280 | 125273280 | 894809 | 894884 | 10600 | 2372 | 0/5 | 1 |
| Ctrl-4 | deployable retrieval | 29.54% | 65/220 | 396352 | 396352 | 6097 | 6138 | 2650 | 2371 | 5/5 | 1 |
| Ctrl-5 | deployable shuffled graph | 18.18% | 40/220 | 14074940 | 934940 | 23373 | 23638 | 10600 | 6464 | 0/5 | 1 |
| Ctrl-6 | ORACLE CEILING ONLY | 93.18% | 205/220 | 22440 | 22440 | 109 | 109 | 0 | 2490 | 0/5 | 0 |

Stage sums for the main arms (cold bill, all items):

| Arm | Encode | Core | Residual | Decode | Sum |
| --- | --- | --- | --- | --- | --- |
| A1 | 349184 | 124658688 | 0 | 3520 | 125011392 |
| A2 | 349184 | 1047552 | 0 | 3520 | 1400256 |
| B | 13950904 | 121636 | 0 | 3520 | 14076060 |
| C | 13950904 | 121636 | 397222 | 3520 | 14473282 |
| D | 13922944 | 113248 | 478744 | 3520 | 14518456 |
| E | 14272128 | 124771936 | 397222 | 3520 | 139444806 |
| F | 363264 | 450560 | 0 | 3520 | 817344 |
| Ctrl-6 | 13600 | 5320 | 0 | 3520 | 22440 |

Bytes summed across items (input, concept, residual, output):

| Arm | Input | Concept | Residual | Output |
| --- | --- | --- | --- | --- |
| A1 | 198611 | 0 | 0 | 975 |
| B | 198611 | 160448 | 0 | 910 |
| C | 198611 | 160448 | 198611 | 910 |
| D | 198611 | 149024 | 198611 | 975 |
| E | 198611 | 149024 | 198611 | 975 |
| F | 198611 | 14080 | 0 | 1155 |
| Ctrl-6 | 198611 | 5200 | 0 | 905 |

## Sequence length

Cold crossover L where Arm B's end-to-end bill first drops below Arm A1: **128**.
Amortized crossover L (index built once per seed): **32**. A value of 32 means Arm B is already cheaper at the shortest bucket. A value of 0 means Arm B never undercuts Arm A1 on this grid.

| L | A1 acc | A1 amort | B acc | B cold | B amort | D acc | D amort | A2 acc | F acc |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 32 | 79.54% | 428736 | 84.09% | 2667948 | 39948 | 90.90% | 55132 | 79.54% | 22.72% |
| 64 | 79.54% | 1577664 | 84.09% | 2696268 | 68268 | 90.90% | 96608 | 79.54% | 22.72% |
| 128 | 79.54% | 6038208 | 84.09% | 2752908 | 124908 | 90.90% | 181280 | 0.00% | 22.72% |
| 256 | 79.54% | 23610048 | 84.09% | 2866188 | 238188 | 90.90% | 350624 | 0.00% | 22.72% |
| 512 | 79.54% | 93356736 | 84.09% | 3092748 | 464748 | 90.90% | 694812 | 0.00% | 22.72% |

Hop-only accuracy by depth, pooled over languages and lengths:

| Depth | A1 | A2 | B | D | F | Ctrl-6 |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 100.00% | 40.00% | 100.00% | 100.00% | 100.00% | 100.00% |
| 2 | 100.00% | 40.00% | 100.00% | 100.00% | 0.00% | 100.00% |
| 4 | 100.00% | 40.00% | 100.00% | 100.00% | 0.00% | 100.00% |

Arm A2 matches the token policy while the recurrent ring still holds the prefix, then drops once distractor clauses evict it. That cliff is the constant-state cost of length, measured here, and it is independent of the graph-index crossover.

## Pareto views

Deployable cold frontier (higher accuracy, lower cold FLOPs, oracle excluded): A2, B, D, Ctrl-1, Ctrl-2, Ctrl-4.

(a) Task quality at or below Arm A1 amortized end-to-end FLOPs. Feasible arms, best accuracy first:

| Arm | Acc | Amort e2e |
| --- | --- | --- |
| D | 90.90% | 1378456 |
| B | 84.09% | 936060 |
| C | 84.09% | 1333282 |
| A1 | 79.54% | 125011392 |
| Ctrl-2 | 45.45% | 722228 |
| A2 | 31.81% | 1400256 |
| Ctrl-4 | 29.54% | 396352 |
| F | 22.72% | 817344 |
| Ctrl-5 | 18.18% | 934940 |
| Ctrl-1 | 11.36% | 265408 |

(b) End-to-end amortized cost among deployable arms within 2.00 percentage points of the best deployable accuracy. Winner: **D**.

(c) Net amortized inference FLOPs per correct answer, with no accuracy floor, is the FPC column above. Train-loaded FPC is beside it. A cheap arm with a handful of lucky short-context hits can win (c) and still fail (b). Use (b) for a matched-quality decision and (c) only with the accuracy column in view.

## Family scores

| Family | A1 | A2 | B | D | F | Ctrl-4 | Ctrl-5 | Ctrl-6 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| relational | 20/20 | 8/20 | 20/20 | 20/20 | 20/20 | 20/20 | 0/20 | 20/20 |
| multihop | 40/40 | 16/40 | 40/40 | 40/40 | 0/40 | 0/40 | 0/40 | 40/40 |
| negation | 30/30 | 12/30 | 30/30 | 30/30 | 30/30 | 15/30 | 0/30 | 30/30 |
| role_swap | 20/20 | 8/20 | 20/20 | 20/20 | 0/20 | 10/20 | 0/20 | 20/20 |
| scope | 10/10 | 4/10 | 10/10 | 10/10 | 0/10 | 0/10 | 10/10 | 10/10 |
| evidential | 20/20 | 8/20 | 20/20 | 20/20 | 0/20 | 0/20 | 0/20 | 20/20 |
| binding_order | 0/15 | 0/15 | 15/15 | 15/15 | 0/15 | 0/15 | 0/15 | 15/15 |
| failure_control | 15/15 | 6/15 | 0/15 | 15/15 | 0/15 | 5/15 | 0/15 | 0/15 |
| uncertain | 0/5 | 0/5 | 5/5 | 5/5 | 0/5 | 0/5 | 5/5 | 5/5 |
| numeric | 5/5 | 2/5 | 5/5 | 5/5 | 0/5 | 0/5 | 5/5 | 5/5 |
| correction | 0/10 | 0/10 | 5/10 | 5/10 | 0/10 | 0/10 | 5/10 | 10/10 |
| entailment | 15/15 | 6/15 | 15/15 | 15/15 | 0/15 | 0/15 | 15/15 | 15/15 |
| unseen_sw | 0/15 | 0/15 | 0/15 | 0/15 | 0/15 | 15/15 | 0/15 | 15/15 |

## Negative results

1. Arm B discards R. Quotation 0/5. Wordplay 0/10. The root of `aynriver` and `aynspring` collapses to `ayn`.
2. Arm C stores R and still scores the same quotation and wordplay as Arm B, because the core is blocked from R. Retaining a residual only for realization does not answer a question whose content is the residual. It does increase residual bytes and residual FLOPs.
3. Arm D fetches R on quotation and wordplay items only. Fetch basis points on non-quotation items: 465 (10000 = 100%). Recovery flag: 1.
4. Arm E pays the token bill and the graph bill. Where Arm D already recovered the residual, the second stream adds cost at matched accuracy.
5. Arm F keeps an unordered bag plus a sign. It drops role, evidentiality, multi-hop topology, and binding discipline. Depth-1 neighbor lookup can still succeed. That split is the abstraction-versus-graph contrast on this fixture.
6. Ctrl-5 swaps edge endpoints and collapses role and hop items. The graph bill is real only where order is preserved.
7. Ctrl-3 pivots non-English items through an English-shaped recency policy and erases evidentiality on the way. It also drops quotation bytes.
8. Ctrl-2 keeps the graph and an English-only lexicon, so Arabic, Turkish, Japanese, and Swahili relations do not materialize.
9. Unseen Swahili: deployable correct counts stay at 0. Ctrl-6 is 15/15. No language-universal win is claimed.
10. Narrow bottleneck probe, negation particle deleted before parse: 0/3 on negated members. This is the kernels#103 possessive-negation veto, measured as a probe, not as a hidden term inside overall accuracy.
11. Single global threshold on scores 1/4, 1/2, 3/4 admits the desired set: 0. Decoupled closure gate plus margin head: 1. Arm D uses the decoupled rule.
12. Lossy pool majority-keeps the negative sign: 0. Reversible state keeps both signs: 1. Skew-majority cycle lock value: 1. Reversible log sees the conflict: 1.
13. Batch-1 versus batch replay mismatches on the negation sample: 0.
14. Five seeds do not move a single test answer. A one-sided sign test on five positive copies is 31250 ppm before Holm. After Holm across the preregistered families the adjusted values miss 50000 ppm. Statistical promotion fails even where the point estimate is one-sided.

## Lexical overlap versus semantic hit

Minimal pairs with different gold answers, content tokens only, high overlap at Jaccard milli-units >= 500. Cells count pairs at L=32, once, not once per length.

| Arm | High overlap, both correct | High overlap, broken | Low overlap, both correct | Low overlap, broken |
| --- | --- | --- | --- | --- |
| A1 | 8 | 0 | 1 | 0 |
| B | 7 | 1 | 1 | 0 |
| D | 8 | 0 | 1 | 0 |
| Ctrl-4 | 0 | 8 | 1 | 0 |
| Ctrl-6 | 7 | 1 | 1 | 0 |

False-merge collisions on those pairs (coarsened content sets identical while gold differs): raw 1, stem 1, root 6, out of 9 pairs. Root coarsening is where negation particles and pun surfaces collide.

Separate Arabic-shaped microcorpus (true paraphrase versus root-homograph null). Jaccard is in milli-units (1000 = 1.0). Lift is `1000 * true / null`.

| Layer | True Jaccard | Null Jaccard | Lift |
| --- | --- | --- | --- |
| raw | 333 | 282 | 1180 |
| stem | 333 | 282 | 1180 |
| root | 600 | 533 | 1125 |

Read this table as a metric check. If true overlap rises toward the root while lift falls, coarsening inflated the null. Report the measured direction; do not replace it with the historical 2.11x and 1.49x figures.

## Oracle ceiling versus deployable arms

Ctrl-6 is the only arm that receives `diagnostic_gold_C`. Deployable views are missing `diagnostic_gold_C`, `diagnostic_gold_R`, `gold_answer`, `requires_residual`, `ambiguity_flag`, `pair_perturbation_type`, and `task_family`. Ctrl-6 is excluded from the frontier and from the matched-accuracy winner. It is the semantic ceiling. It is not an answer key for residual questions, and it is not a deployment candidate.

## Reproduce

From the triad directory, three modes:

```
python3 -I -B kernels103_cost/e2e_cost_profiler.py
python3 -I -O -B kernels103_cost/e2e_cost_profiler.py
python3 -I -B -W error kernels103_cost/e2e_cost_profiler.py
```

Stdout is this report. Receipt sha256 `4173e6b58a000b659b5dad065e0e37db1198d91505580c422c2000f3265e4999`. Fixture sha256 `b7c8fc1fb87add115a2748f78681c5cecddc1383731d0090fdf7155e109c2c49`.

