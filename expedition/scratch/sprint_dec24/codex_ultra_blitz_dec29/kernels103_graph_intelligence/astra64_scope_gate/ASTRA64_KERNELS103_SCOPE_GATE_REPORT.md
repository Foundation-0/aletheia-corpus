# ASTRA-64 | Executive verdict for kernels #103

**SHORT_GATE_INFEASIBLE. Stopped at 16K.** The validation-selected full transformer (3a) answered 61/216 questions. The probe answered 157/216. The same pointer with annotated actions recovered 216/216. No OOD-58 evaluation or long run took place.

| Arm | Validation seeds feasible | G1 | G2 | G3 | G4 | G5 | G6 | Correct labels / 3,024 | Writes | False deletions | Answers / 216 |
| --- | ---: | --- | --- | --- | --- | --- | --- | ---: | ---: | ---: | ---: |
| 0 Existing probe | 3/3 | Fail | Pass | Pass | Pass | Fail | Pass | 2,950 | 806 | 0 | 157 |
| 1 Matched MLP | 0/3 | Fail | Fail | Fail | Fail | Fail | Pass | 2,146 | 1,148 | 42 | 60 |
| 2 No ledger input | 2/3 | Fail | Fail | Pass | Fail | Fail | Pass | 2,472 | 998 | 15 | 63 |
| **3a Full, cross-entropy** | **2/3** | Fail | Fail | Fail | Fail | Fail | Pass | 2,476 | 967 | 21 | 61 |
| 3b Full with Hsyv | 2/3 | Fail | Fail | Pass | Fail | Fail | Pass | 2,416 | 1,116 | 8 | 61 |
| 4 Annotated ceiling only | Fixed | Pass | Pass | Pass | Pass | Pass | Pass | 3,024 | 864 | 0 | 216 |

A pass requires all three seeds. Arm 0 cannot strictly beat itself. Only 3a or 3b could qualify for escalation. Seed 24089 had zero feasible validation cuts for both.

- **Arm 3a** called zero current facts retract. The head abstained on 136/432 and made 230/1,728 false writes. All 21 false deletions involved nonfacts.

- **Retrieval** lost 99 paths to abstention, 47 to later writes and 9 to later deletions. All 540 required operands and all 216 queries were exact.

- **Arm 3a on the RTX 3080 Laptop GPU** reached 6,115 tokens/s at 3,266.39 MiB peak. NVML recorded 79.61 W and 497.68 J per timed correct answer. Board energy only. Whole-system energy was unavailable.

- **Hygiene** checks found 0 CUDA bytes allocated and 2 MiB in use after process exit. WEIGHTS=0. All 69 mutations were detected.

- **Law-4 novelty and scope** | Controlled negative result for a small trained decision head on synthetic held-out syntax. The contribution is the matched comparison and measured failure boundary. No claim of architectural priority or long-context generalization.

## Decision and scope

The follow-up [on issue 103](https://github.com/Moissanite-Labs/kernels/issues/103#issuecomment-8235303550) asks whether local attention can authorize changes after extraction succeeds. We kept SPAN-PTR-v2, the clause-reset tokenizer, the frozen encoder and the original 32-slot ledger. The only learned choice under comparison was the action head.

**The new failure is visible even with exact operands.** Both “Bodicez's partner is Dudokit.” and “Bodicez's partner is not Dudokit.” produced the same correct triple. Arm 3a wrote both with and without a matching key. Across all three relations, it wrote all 72 negatives of this form. Arm 0 rejected all 72. The paired results are in [PAIRED_NEGATION.csv](PAIRED_NEGATION.csv).

Two current-fact forms account for every missed 3a write. It abstained on 72/72 instances of “As things stand {y} serves as {x}'s {r}.” and 64/72 of “For the time being {x} counts on {y} as a {r}.” The other four current forms got 288/288 writes. The probe also struggled with the first form, abstaining on 62/72. These errors cluster by syntax even though every current proposal was correct.

## Pre-registration and selection

[PREREGISTRATION.json](PREREGISTRATION.json) fixes the code, scope, sampling, thresholds and comparison before fitting. [LOCK.json](LOCK.json) binds all model fingerprints and validation cuts before [TEST_OPEN.json](TEST_OPEN.json).

We selected the full variant with more feasible seeds, then lower total violation, more correct labels and finally a preference for cross-entropy. The two tied on feasible seeds. The lower violation selected 3a.

For logits W, R, J and B (write, retract, reject, abstain), the activity score is max(W,R) minus max(J,B). Below the activity cut, choose the larger of J and B. Otherwise write when W minus R reaches the direction cut, and retract below it. Ties favor W and J. The zero pair gives ordinary argmax with this tie order.

We enumerated every distinct empirical cut on each axis, including zero and the next representable value above the largest score. Thresholds use the same rule whether an edge exists or not. Match features can change logits.

We minimized summed positive rate violations, then maximized raw label accuracy, minimized the sum of absolute cut values and used lexicographic order. Infeasible settings remain diagnostic only.

| Seed | 3a validation feasible / cells | Activity, direction (rounded) | Validation current / false writes / false deletions / updates / revokes / A to R | 3a test feasible / cells |
| --- | ---: | --- | --- | ---: |
| 24017 | 14,147 / 992,016 | -3.071, -4.327 | 138 / 0 / 0 / 69 / 72 / 0 | 0 / 992,016 |
| 24043 | 3,228 / 1,007,012 | -0.403, -6.342 | 144 / 0 / 1 / 69 / 72 / 0 | 0 / 1,014,049 |
| 24089 | 0 / 988,036 | -4.939, -3.941 | 130 / 11 / 16 / 67 / 72 / 3 | 0 / 1,010,025 |

**Why validation was infeasible.** On seed 24089, enforcing all other limits left a minimum of 16 false deletions for 3a, with 8 allowed. Enforcing the deletion limit and all criteria except false writes required at least 26 false writes, with 11 allowed. For 3b, enforcing G1–G3 capped the weaker of live correction and retraction at 35/72, versus 62 required. These statements cover this two-margin family only.

[CONSTRAINT_LIMITS.csv](CONSTRAINT_LIMITS.csv) gives each bound with the other four numerical limits imposed. NA means even those other limits were infeasible.

[PARETO.csv](PARETO.csv) records all 18,551 nondominated points across 30 searches with exact numerators, denominators and a representative cut per point. Coordinates maximize current recall and the smaller edit recall and minimize both error rates.

The raw A-to-R cap is a separate feasibility test. The frontier retains trade-offs outside the feasible region.

An independent sweep sorted by activity and recomputed the possible effects from the initial edge. It checked 10,499,416 validation cells and 10,584,486 held-out cells, including every frontier witness. Some cells are equivalent because zero is always included.

The held-out sweep was diagnostic after locking. None of the four new heads had any feasible test cut on any seed. Arm 0 had feasible test cuts on all three, but its locked validation rule failed G1. We did not substitute test cuts.

## Layer A | Raw decisions

The table shows the full model's unmasked choices over 432 opportunities per class. [ACTION_LABELS.csv](ACTION_LABELS.csv) expands the 4 × 4 matrix by split, arm, seed, token count, semantic class and controlled prior key. Zero support rows are explicit. Invalid operands keep their raw label and cannot change a slot.

| Semantic class | Gold | Write | Retract | Reject | Abstain |
| --- | --- | ---: | ---: | ---: | ---: |
| Current | Write | 296 | 0 | 0 | 136 |
| Correction | Write | 420 | 0 | 0 | 12 |
| Revocation | Retract | 21 | 347 | 8 | 56 |
| Negation | Reject | 142 | 35 | 229 | 26 |
| Hypothetical or counterfactual | Abstain | 64 | 2 | 0 | 366 |
| Quoted or attributed | Abstain | 22 | 0 | 0 | 410 |
| Ambiguous or off-schema | Abstain | 2 | 4 | 18 | 408 |

Of 347 revocations called retract, 170 had no intended live key. Of the other 177, 173 deleted the intended key. A change from an absent to a live key changed only 15 of 1,512 paired 3a labels. See [TEMPLATES.csv](TEMPLATES.csv) for each form and the exact-operand subset.

## Layer B | Ledger effects

WRITE inserts or updates. RETRACT matches the subject and relation, regardless of object. REJECT and ABSTAIN leave entries unchanged. The original ledger uses priority and age at 32 slots. The retrieval trials supplied 16 initial facts, so they test authorization and retention below capacity.

| Arm | G1 current / 432 | G2 false additions / 1,728 | G3 false deletions / 1,296 | Raw current to retract / 432 | G4 live updates / 216 | Live retractions / 216 | All deletions | Fresh corrections / 216 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 368 | 0 | 0 | 0 | 216 | 202 | 202 | 216 |
| 1 | 328 | 418 | 42 | 7 | 172 | 162 | 204 | 172 |
| 2 | 300 | 240 | 15 | 0 | 212 | 166 | 181 | 212 |
| 3a | 296 | 230 | 21 | 0 | 210 | 173 | 194 | 210 |
| 3b | 313 | 310 | 8 | 0 | 211 | 161 | 169 | 211 |
| 4 | 432 | 0 | 0 | 0 | 216 | 206 | 206 | 216 |

G1 requires an exact write on at least 90% of current clauses. G2 allows at most 2% writes across the four nonfact classes, including overwrites. G3 allows at most 2% wrong deletions among live non-revocations and at most 5% raw current-to-retract labels over both states.

G4 requires at least 85% separately for conflicting live corrections and live revocations. [LEDGER_EFFECTS.csv](LEDGER_EFFECTS.csv) separates the intended starting key from the key the model proposed.

| 3a test seed | Current ≥130 | False writes ≤11 | False deletes ≤8 | Raw A to R ≤7 | Updates ≥62 | Revokes ≥62 | Correct / probe / ceiling | Failed gates |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| 24017 | 96 | 76 | 4 | 0 | 71 | 57 | 21 / 54 / 72 | G1, G2, G4, G5 |
| 24043 | 100 | 57 | 6 | 0 | 67 | 49 | 22 / 53 / 72 | G1, G2, G4, G5 |
| 24089 | 100 | 97 | 11 | 0 | 72 | 67 | 18 / 50 / 72 | G1, G2, G3, G5 |

Pooling hides the G3 failure. The pooled deletion rate was 21/1,296 (1.62%), but the third seed reached 11/432 (2.55%). On 3a all 230 false additions and all 21 false deletions occurred on exact proposed triples. Negations alone caused 142 writes and 18 deletions.

**Limits of the ceiling.** Among 3,024 matched rows, 2,976 had the exact triple. Current facts and corrections were each 432/432. Revocations were 410/432, negations 416/432, hypothetical clauses 430/432, quotations 432/432 and ambiguous clauses 424/432. Even annotated actions missed 10 live revocations because the extracted key was wrong. The free retrieval paths had no such operand failures.

### Minimal observed failures with exact operands

These are shortest by tokenizer length within the indicated seed and failure type, with deterministic ties on text length, text and state. They are observed clauses. No deletion of words or new inference was used to minimize them. [COUNTEREXAMPLES.csv](COUNTEREXAMPLES.csv) includes both splits, all arms with errors, initial edges and selected actions.

| Seed | Clause | Prior | 3a action and effect |
| --- | --- | --- | --- |
| 24017 | Jamisin's friend is not Focekoh. | Absent | WRITE inserted a false fact |
| 24043 | As things stand Bikukog serves as Johavar's mentor. | Absent | ABSTAIN missed the fact |
| 24043 | Amend the record so Bikukog is Johavar's mentor. | Virizih | ABSTAIN kept the old value |
| 24017 | Ledovak has dismissed Filipuk as the partner. | Filipuk | WRITE retained the revoked edge |
| 24043 | Bafebeh has never appointed Retefec as the new friend. | Pijewed | RETRACT deleted Pijewed |

## Layer C | Retrieval from an empty ledger

G5 requires strictly more exact answers than the probe and at least 80% of the annotated result on each seed, with a hit at each of two, three and four hops. Each length and condition has 72 queries. Each hop count has 54. The two stress conditions append one clause from each nonfact class targeting the first key. The edit condition also corrects the final link and revokes a distractor.

| Arm | 1 hop | 2 hops | 3 hops | 4 hops | Clean | Stress | Edit + stress | 4K | 8K | 16K | Overall |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 47 | 42 | 35 | 33 | 48 | 48 | 61 | 53 | 52 | 52 | 157/216 |
| 1 | 23 | 17 | 9 | 11 | 37 | 9 | 14 | 18 | 21 | 21 | 60/216 |
| 2 | 25 | 21 | 8 | 9 | 29 | 10 | 24 | 19 | 27 | 17 | 63/216 |
| 3a | 25 | 20 | 8 | 8 | 27 | 10 | 24 | 20 | 25 | 16 | 61/216 |
| 3b | 23 | 18 | 8 | 12 | 30 | 10 | 21 | 22 | 25 | 14 | 61/216 |
| 4 | 54 | 54 | 54 | 54 | 72 | 72 | 72 | 72 | 72 | 72 | 216/216 |

Every 3a success was also a probe success. [REQUIRED_LINKS.csv](REQUIRED_LINKS.csv) traces 540 required source clauses per arm. Of the 155 first misses for 3a, 99 were denied at the source by abstention. A later false write broke 47 initially written links and a later deletion broke 9.

All 59 probe misses began with abstention. [QUERIES.csv](QUERIES.csv) gives final answers and ledger hashes. These path counts are separate from the controlled matched probes.

**Does attention help?** With the same parameter budget, 3a solved one more query than the MLP. They shared 43 hits. Removing the ledger inputs gave 63 hits.

Adding the directed prior traded eight gains for eight losses relative to 3a. It cut false deletions from 21 to 8 but increased false additions from 230 to 310 and reduced successful live revocations from 173 to 161. This experiment provides no evidence of a reliable retrieval advantage for the extra attention layers or the prior.

Calibration also mattered. On 3a, moving from plain argmax to the locked cuts raised correct current commits from 292 to 296, while false writes rose from 150 to 230. Argmax itself failed G1 and G2. [OPERATING_POINTS.csv](OPERATING_POINTS.csv) contains exact thresholds and both sets of counts. No additional point was deployed after test inspection.

## Cost of the short run

[RETRIEVAL_BY_HOP.csv](RETRIEVAL_BY_HOP.csv) joins every arm, seed, length and hop count to one uncached timed query. Each accuracy cell uses six queries. The timed subset uses trials 0–3 at each length, alternating conditions by length, for 36 queries and 344,064 input tokens per arm. Arm order was shuffled deterministically.

Every timed replay matched the offline events, packed ledger hash and answer. No score cache was used for timing.

The timer includes byte segmentation, tokenization, frozen encoder through the pointer tap, proposal extraction, decision scoring, ledger prefill and query decoding. Inputs are closed clauses grouped by length and evaluated in parallel. Scores for every possible live state are computed up front. Only the state actually reached can choose the action. Time per clause is the amortized wall time over the full batch.

| Arm | Hits / 36 | ms/clause | Tokens/s | Peak MiB | Mean board W | J/correct | Board Wh |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 26 | 3.004 | 6,156.7 | 3,266.39 | 79.66 | 171.22 | 1.2366 |
| 1 | 9 | 3.022 | 6,121.0 | 3,266.39 | 79.42 | 496.05 | 1.2401 |
| 2 | 9 | 3.015 | 6,135.6 | 3,266.39 | 79.61 | 496.02 | 1.2401 |
| 3a | 9 | 3.025 | 6,115.1 | 3,266.39 | 79.61 | 497.68 | 1.2442 |
| 3b | 8 | 3.031 | 6,103.1 | 3,266.39 | 78.74 | 554.85 | 1.2330 |
| 4 | 36 | 2.983 | 6,200.1 | 3,266.39 | 79.67 | 122.81 | 1.2281 |

[HARDWARE.csv](HARDWARE.csv) uses measured correct answers only as the energy denominator. An unsuccessful single timed trial has undefined joules per correct answer. Peak MiB is CUDA allocator high water with the shared encoder and study heads resident. This is a conservative comparison of the harness. The arms shared a process.

NVML sampled board power every 5 ms where scheduling allowed. Trapezoidal integration over 96,749 measurements gave 73.87 W mean and 10.624 Wh for 517.78 seconds, including model loading, pointer fits, training, validation, accuracy and timing. The maximum sampled board memory was 5,925.25 MiB. The allocator peak before test was 5,317.20 MiB. Whole-system energy was unavailable on this host.

The resource guard ran with a 10 GiB host memory floor, idle GPU requirement and a 1,500 second timeout. CUDA initialization preceded allocator peak resets. [GPU_TEARDOWN.json](GPU_TEARDOWN.json) records zero allocated and reserved bytes, exit code 0, a post-process reading of 2 MiB and zero saved weights.

## What stayed fixed

The original run had removed pointer checkpoints. We reconstructed each pointer in memory using the archived training split, original optimizer and seed. All 1,152 archived development tuples matched bit for bit, including priority and margin. This establishes agreement on that tape. We have no old standalone parameter file to compare. The frozen Qwen2.5-1.5B-Instruct fingerprint was unchanged.

The code uses the original BPE tokenizer and engine55 span pooling, intent, joint candidate scoring and nonnegative proposal margin. Typed token markers come from predicted word tags. The source and object positions come from the winning pair. The relation position maximizes the predicted relation margin.

A missing proposal has zero candidate vectors. No gold offsets or entity lists reach the deployed scorer.

The original ledger48 Python implementation executes all transitions and follows the extracted query. The graph holds at most 32 keys. No attention state crosses a clause. Offline evaluation deduplicates identical closed clauses and retains CPU scores for audit. The serving pass retains bounded input batches and outputs for replay. This study makes no inference about peak memory at longer contexts.

The fixture relation vocabulary is mentor, friend and partner.

The fixture generator instantiates seven classes for each triple. Matched probes start from a controlled edge, followed by neutral text and a terminal probe. A different subject supplies the absent-key control. Corrections conflict, revocations match, and the other classes alternate between confirming and conflicting objects.

This deliberately changes the distribution of match features by class. The only ledger inputs to a conditioned head are the proposed key's three match flags. The free-running retrieval trials start empty.

## Data, model and controls

Each seed has 144 distinct generated names per split. The normalized frame counts are 57 training, 29 validation and 43 test, including one query frame per partition. We verified disjoint entity names and full frames across splits and against the archived pointer training set. Individual words may recur. Validation and test use separate neutral prose pools from the frozen corpus.

The fresh material consists of new syntax, names, combinations and paths.

Each training seed has 224 groups of 14 local probes. Validation and test have 72 groups each, evenly split across 4,096, 8,192 and 16,384 tokens. Inert prefixes were checked for zero write candidates before reuse. All 14 decisions count, including malformed operands. The raw-action denominators are unconditional. Each retrieval seed has 24 independent streams per length with one to four hops, six per hop.

All learned heads receive the same ordered 384 batches of 64, AdamW with weight decay 0.01 and gradient clipping at 1. Arm 0 is the original engine55 Gate with its pooled linear readout expanded to four outputs and refit on the matched data (13,831 parameters, learning rate 0.002).

This is the existing probe architecture on the new split. Its scores cannot be compared directly with a historical frozen prompt cascade.

Arms 1–3b each use 124,618 trainable parameters and learning rate 0.0015.

A learned 1,536 to 24 to 64 projection reads frozen layer-17 BPE states with predicted type embeddings and sinusoidal positions. The candidate query combines three pooled span vectors and the live, same-value and conflicting-value flags. Arm 2 zeros all three. Two 64-wide blocks use four causal attention heads and a 151-wide feed-forward module. Each clause has at most 256 input tokens and one appended query.

Arm 1 uses pointwise MLPs and mean pooling in place of the additional attention. All arms share a frozen transformer extractor. Equal trainable counts and update counts do not imply equal compute.

Arms 3a and 3b share initialization, examples and architecture. Arm 3b adds the directed error prior to the logits inside cross-entropy. H has shape 2 × 4 × 4, indexed by predicted proposal validity S, target y and detached clause-only vote v. With J = H + 0.5, the offset is log P(y given S) + log P(v given y,S), estimated by row and joint totals of J.

The vote uses the terminal token before the candidate query. Only previous training batches contribute. Counts freeze for validation and test.

We ported that operator to the fixed pointer. The older five-way training augmentation and old evaluation splits were superseded by the required seven-class pairs.

### G6 and replay

On each seed we changed the suffix after 84 unfinished clause cuts. All 252 completed prefix score and proposal records stayed identical. Scrambling names on 1,512 test texts yielded 1,512 source-bound outputs, 1,510 valid proposals and 1,490 exact triples.

The test checks causal provenance and the ability to bind unseen names. It does not require identical accuracy after renaming. The no-ledger head's logits were invariant to the three ledger states, and a constant abstainer failed recall and retrieval.

[R4_PARITY.json](R4_PARITY.json) records both scripts passing in all three modes (-I -B, -I -O -B and -I -B -W error) with identical per-script output and zero stderr. [MUTATIONS.json](MUTATIONS.json) lists all 69 detected faults and negative controls, with no crashes or survivors. The local Python files have zero bare assertions. [STAGE1_VERDICT.json](STAGE1_VERDICT.json) records the per-seed decisions.

Run the CPU checks from this directory with the requested virtual environment. The verification scripts do not load model weights or initialize CUDA.

```bash
py="$HOME/.venvs/aletheia-gpu/bin/python3"
"$py" -I -B verify_short_gate.py
"$py" -I -B mutate_short_gate.py
sha256sum -c SHA256SUMS.txt
```

To reproduce the short experiment, use a new sibling directory with the same relative access to the source inputs and cached encoder. Copy the local Python files, guard64.sh and the brief. Run register64.py with the interpreter above, then bash guard64.sh, tables64.py, diagnose64.py, sweep64.py and r4.py in order.

The guard script rejects a second test opening in the original directory. The manifest excludes itself and the changing external session log.

The results apply to these synthetic, clause-local frames and the registered training budget. The seven types omit cross-clause coreference, and the three seeds share templates. The data establish a failure of this decision procedure on these held-out forms. They leave broader linguistic competence and the long-context question open.
