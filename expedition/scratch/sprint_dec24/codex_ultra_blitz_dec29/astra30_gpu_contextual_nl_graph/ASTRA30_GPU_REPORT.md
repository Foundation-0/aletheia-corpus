# ASTRA-30-GPU · Contextual role binding on a frozen ComplexSpinor core

**5/6 gates passed. G2 failed.** C+G-NL2 answered **6,749/7,680** prompts correctly (87.88%). Both passive cells cleared 95%. Neither two-hop nor three-hop cell reached 90%. Most inexact writes were missing one operand. No planted edge was committed with its two roles swapped.

| Gate | Result | Decisive evidence |
|---|---|---|
| G1 · Selective scan checkpointing | PASS | 3/3 strict wins, all 384 paired losses equal, all 3 final digests equal |
| G2 · Held-out retrieval | **FAIL** | 6/10 cells passed. All 240 causal cuts were exact |
| G3 · Unified checkpoint | PASS | 3/3 WikiText wins, zero false overrides, 768/768 exact phase trajectories |
| G4 · Serving | PASS | 12/12 required seed × batch comparisons won all three metrics |
| G5 · Ablations | PASS | All six context contrasts cleared 10 pp and both first-write controls collapsed |
| G6 · Audit | PASS | 1,978 targeted mutations killed, zero survivors, both tools byte-identical in all three modes |

The [preregistration](PREREGISTRATION.json) was sealed before GPU work under SHA-256 `f5731a3faf76d1871388756d58543a52f7f41c99081a07d9cbee7aec28b77001`. All results use seeds 24017, 24043 and 24089. [Verdicts](VERDICTS.json) retain every decision. The registered combined head remains the deployed system.

## G2 · Where retrieval failed

Each entry pools 128 matched pairs per seed. A and bare C scored **0/768 in every cell**. The gate required ≥692 correct, ≥576 more than each baseline and ≤76 scrambled-target hits per cell. The 4,096-byte three-hop cell also missed the margin. The null permutes occupied targets at query time, allowing fixed points. “Both” counts pairs with two correct answers.

| T | Suite | Correct / 768 | Accuracy | Both / 384 | Null / 768 | Gate |
|---|---|---|---|---|---|---|
| 4096 | one | 704 | 91.67% | 336 | 37 | PASS |
| 4096 | two | 652 | 84.90% | 310 | 3 | **FAIL** |
| 4096 | three | 562 | 73.18% | 264 | 0 | **FAIL** |
| 4096 | overwrite | 698 | 90.89% | 335 | 43 | PASS |
| 4096 | passive | 732 | 95.31% | 358 | 23 | PASS |
| 8192 | one | 712 | 92.71% | 338 | 40 | PASS |
| 8192 | two | 641 | 83.46% | 302 | 4 | **FAIL** |
| 8192 | three | 600 | 78.12% | 288 | 0 | **FAIL** |
| 8192 | overwrite | 715 | 93.10% | 343 | 54 | PASS |
| 8192 | passive | 733 | 95.44% | 357 | 23 | PASS |

The base prompts yielded 3,378 hits and their counterfactuals 3,371, with 3,231/3,840 pairs both correct. Each prompt contains 16 facts, a competing relation from the same source, normalized WikiText test filler and a final nested question. The first required fact ends 4,000 or 8,000 bytes before the question mark. In overwrite trials this is the stale fact, with the update later at a shuffled location. Seven greedy bytes are recorded with feedback. Scoring compares the reference-length prefix without EOS. All 6,749 hits also copied the complete target span.

**Role order.** The subject owns a directed relation and the object holds the role. “Lola was selected as a trusted mentor by Opal.” encodes Opal → mentor → Lola. The passive suite scored 750/768 on one reversed hop and 715/768 on two hops, comprising 235/264 reversed then active, 232/252 active then reversed and 248/252 both reversed. The first mixed subset is below 90% and is descriptive. Both registered passive cells pass. These are controlled paraphrases with shared relation nouns and nested “of” syntax. Many local word contexts recur across templates.

**Error accounting.** The router fully parsed all 7,680 planted queries, with 7,829 query triggers including distractors. It committed 113,253/122,880 planted writes exactly (92.17% recall, 93.68% precision over 120,890 writes). Of 9,627 inexact writes, 9,404 failed the structural checks after a predicted write, 195 got no action and 28 committed wrong content. The largest groups lacked an object (4,644) or a subject (4,392) while retaining one relation and the other operand. Those groups explain 93.86% of inexact writes.

Of 931 wrong answers, 96 returned the stale value. The first missing required commit was at hop one in 513 cases, hop two in 220 and hop three in 102. Exact write recall was 91.48% in source-first clauses and 97.95% in reversed clauses. Accuracy compounds across required writes. Independence is only an approximation. A three-hop system with independent equal-quality edges and perfect queries would need about 96.55% recall per edge for 90% exact answers.

| Order | Unseen write template | Exact edges | Role swaps |
|---|---|---|---|
| active | For {x}, {y} now serves as a {r}. | 32652 / 36630 | 0 |
| active | The new {r} assigned to {x} is {y}. | 33218 / 36680 | 0 |
| active | {x} now counts {y} as a trusted {r}. | 34618 / 36538 | 0 |
| reversed | As a {r}, {y} was chosen by {x}. | 3260 / 3262 | 0 |
| reversed | {y} is the new {r} picked by {x}. | 3169 / 3316 | 0 |
| reversed | {y} now works as a {r} for {x}. | 3154 / 3222 | 0 |
| reversed | {y} was selected as a trusted {r} by {x}. | 3182 / 3232 | 0 |

[Per-prompt predictions](PREDICTIONS.csv) · [Failure attribution](FAILURES.csv) · [Role counts](ARITY.csv) · [Phrasings](PHRASINGS.csv) · [Per-seed retrieval](NL_RETRIEVAL.csv)

## G5 · Causal controls

The isolated fit zeroes both neighbors during training and inference with identical capacity, examples and optimizer budget. All feature controls use the same core and evaluation prompts. Bare features here still drive a graph. Each number is an exact hit count out of 768. The preregistration defined a sharp context effect as ≥10 percentage points in each two-hop, three-hop and passive cell.

| T | Suite | Isolated | Bare features | Equilibrium | Combined | Context gain, pp |
|---|---|---|---|---|---|---|
| 4096 | one | 542 | 553 | 714 | 704 | 21.09 |
| 4096 | two | 448 | 456 | 675 | 652 | 26.56 |
| 4096 | three | 343 | 310 | 663 | 562 | 28.52 |
| 4096 | overwrite | 550 | 544 | 728 | 698 | 19.27 |
| 4096 | passive | 490 | 482 | 749 | 732 | 31.51 |
| 8192 | one | 547 | 526 | 743 | 712 | 21.48 |
| 8192 | two | 433 | 397 | 700 | 641 | 27.08 |
| 8192 | three | 377 | 372 | 662 | 600 | 29.04 |
| 8192 | overwrite | 546 | 579 | 726 | 715 | 22.01 |
| 8192 | passive | 491 | 448 | 751 | 733 | 31.51 |

The six required gains ranged from 26.56 to 31.51 pp. **Equilibrium alone beat combined in all ten cells**, reaching 7,111/7,680 (92.59%) but still missing 90% in three cells. The results support neighboring context in this router. They do not establish that context was the sole cause of ASTRA-28 errors, since the training distribution, projection and role decoder also changed.

At 4,000 bytes, intact overwrite scored 698/768, first-write scored 75/768 (9.77%) and first-write returned the stale answer 676/768 times (88.02%). At 8,000 bytes those counts were 715, 40 (5.21%) and 718 (93.49%). Both clear the 90% intact, 15% maximum first-write and 85% minimum stale thresholds. [Pooled ablations](ABLATIONS_POOLED.csv) · [Per seed](ABLATIONS.csv)

## What was trained and what was frozen

The exact ASTRA-28 final A and C core arrays were imported read-only and verified by FP32 digest. Their 640-step joint training used WikiText-2 raw-v1, mod-32 sequences and short relational episodes. The old heads were excluded. Each task and ablation uses the same C array per seed. Each core has 2,240,256 FP32 parameters. C uses four TwoSum complex scans with delay pairs (1,2), (4,8), (16,32), (1,1). A uses four RoPE Flash SDPA heads per layer.

All 48 original held-out names were retained. The original 48 training names occur in WikiText train, so the router uses 48 fresh training names. Both router lists are disjoint from WikiText train under case-insensitive whole ASCII words. The historical core training names remain unchanged. [Generator](prose.py) and [preflight tests](test_words.py) check split separation, Bria inside Briar, equal-length whole-word substitution and all 3,840 paired prompts. The [pre-GPU digest](PRETEST.txt) matched the full replay.

**C+G-NL2** adds 0 bytes to C. Its external router uses 22,873 FP32 parameters (91,492 bytes, 1.021% of C). Each single-feature router uses 16,729. Fits used 4,096 annotated short examples, 1,024 AdamW steps of 128 clauses, learning rate 0.003 and projection decay 0.01 × 256/input width. The core stayed gradient-free. Losses combine word and action cross-entropy with a 0.25-weighted pair ranking term.

At period, exclamation mark, question mark or LF, the router uses completed ASCII words within 96 bytes including the boundary. It projects centered embeddings and the final state minus its causal eight-position mean to 24 channels. It pools the first seven letters with first-letter weight three and normalizes. A zero-padded 72 → 128 → 6 network predicts other, subject, object and three relation classes. For two predicted entities the higher subject-minus-object logit gets the subject role, with ties rejected. A learned 9 → 32 → 3 network chooses none, write or query from five counts and four punctuation flags. No name or noun lookup enters inference.

Fixed operations enforce arity, a seven-letter operand limit, inside-out traversal up to three hops and a 32-entry FIFO with overwrite in place. A hit assigns the copied byte logit 32 and others zero. Misses retain dense logits. All [240 causal tests](CAUSAL.csv) changed every subsequent byte while preserving FP32 logits through the cut exactly, with equal SHA-256 pairs and maximum absolute difference 0.0 for dense and augmented C. Of 120 query cuts, 108 had a copy at the cut.

## G1 and G3 · Training parity and shared checkpoint

The fresh training-only comparison used B=1, T=8,192, six discarded warm-up steps and 128 timed updates per seed on pinned raw-v1 windows. BF16 autocast, FP32 masters, TF32 off, Flash-only SDPA, fused AdamW at 0.002 and norm clipping at one were shared. Selective checkpointing replays the pre-normalized scan branch through the output projection. FFN activations are retained. [Loss and digest parity](PARITY.csv) was exact. W weights never entered evaluation.

| Seed | Arm | ms/step | Peak MiB | tok/J | Board W | Wh |
|---|---|---|---|---|---|---|
| 24017 | A | 32.406 | 347.496 | 3589.144 | 70.433 | 0.08115 |
| 24017 | C | 19.864 | 554.992 | 6224.257 | 66.257 | 0.04680 |
| 24017 | C-selckpt | 24.555 | 285.370 | 4489.245 | 74.314 | 0.06488 |
| 24043 | C | 19.924 | 554.992 | 6470.667 | 63.544 | 0.04501 |
| 24043 | C-selckpt | 24.623 | 285.370 | 4509.179 | 73.784 | 0.06460 |
| 24043 | A | 32.882 | 347.496 | 3290.835 | 75.704 | 0.08851 |
| 24089 | C-selckpt | 24.611 | 285.370 | 5016.174 | 66.358 | 0.05807 |
| 24089 | A | 32.887 | 347.496 | 3347.481 | 74.414 | 0.08701 |
| 24089 | C | 20.002 | 554.992 | 5590.726 | 73.256 | 0.05210 |

For the unified cores, each seed used 64 pinned 8,192-byte WikiText test windows. Every NLL delta was 0.0 nats/byte, within 0.005. There were 374 incidental writes and 20 query actions but zero graph hits or false overrides in 1,572,864 positions. At T=4,096 the phase rollouts start with two bytes and require every generated byte to match. A still-exact mod-32 prefix contains no legal alphabetic operand.

| Seed | A NLL | C NLL | C+G-NL2 NLL | A exact | C+G-NL2 exact |
|---|---|---|---|---|---|
| 24017 | 3.288232 | 1.614330 | 1.614330 | 0/256 | 256/256 |
| 24043 | 3.180230 | 1.615850 | 1.615850 | 0/256 | 256/256 |
| 24089 | 2.870898 | 1.619835 | 1.619835 | 0/256 | 256/256 |

## G4 · CUDA-graphed serving

At T=8,192 the timed region starts with the final question byte and includes 32 cached greedy steps, online routing, graph updates and feedback. Prefill, capture and resets are excluded from timing. Peaks cover capture and replay. Eager, warm and measured streams agreed. [Online probes](ONLINE.csv) had zero mismatches and all initial serving copy spans agreed with bulk inference. The online state costs 17,584 bytes per sequence beyond the core cache.

Each pair below lists **Flash A / C+G-NL2**. Rates pool tokens, time and joules by sums. Peaks are seed means. Added latency is the mean paired C+G-NL2 minus C time per batched step, including routing, graph work and copying. It is an end-to-end difference between captured paths. B=1 lost speed and efficiency. Bare C remained faster throughout.

| B | tok/s | Peak MiB | tok/J | Added µs/step |
|---|---|---|---|---|
| 1 | 3,071 / 1,747 | 47.90 / 23.39 | 79.6 / 57.1 | 377.23 |
| 8 | 7,636 / 11,880 | 273.24 / 24.75 | 141.9 / 318.0 | 406.00 |
| 32 | 5,587 / 45,493 | 1,045.82 / 29.41 | 79.0 / 1,027.8 | 449.55 |
| 64 | 5,696 / 85,449 | 2,075.93 / 35.63 | 75.3 / 1,813.4 | 486.04 |
| 128 | 5,936 / 142,851 | 4,136.16 / 55.60 | 75.6 / 2,699.5 | 588.88 |

![Serving throughput, allocated memory and energy efficiency](SERVING_NL2.svg)

[Serving measurements](DECODE.csv) · [Router overhead](OVERHEAD.csv) · [Training](TRAIN.csv) · [NVML intervals](TELEMETRY.csv) · [Worker traces](WORKERS.csv)

## G6 · Measurement and audit limits

All 15 workers ran sequentially on one RTX 3080 Laptop GPU with offline data, expandable segments and bounded logits. One launch stopped before GPU entry because 11.52 GiB host RAM was available against a 12 GiB guard. The host threshold was set to 8 GiB for all workers. The log is retained. Every completed worker recorded zero allocated CUDA bytes at cleanup and 2 MiB GPU usage after exit.

NVML samples board power roughly every 5–7 ms. Trapezoidal integration uses monotonic timestamps and synchronized endpoints without idle subtraction. Whole-worker traces total 6.0019 Wh including setup inside the trace. Active intervals are reported separately. These are board estimates, subject to polling, sensor smoothing and other system activity. They exclude host energy. Token units are bytes for training and serving, sampled word tags for head fitting, and unique prompt bytes for the multi-arm retrieval workload, including its controls and cuts. [Telemetry](TELEMETRY.csv) gives B, T, unit, watts, J/token, tokens/J and Wh.

The standard-library audit regenerates prompts, independently maps sparse detector outputs to events, replays graph and ablation decisions, checks greedy strings and phase trajectories, reintegrates power, hashes all weights and re-derives the gates from raw records and CSVs. It uses integers or Decimal for comparisons. It cannot independently reproduce neural logits or attest hardware from hashes. [Mutation records](MUTATIONS.json) include semantic checks and integrity faults. [R4 receipts](R4.json) cover isolated, optimized and warnings-as-errors execution. The manifest excludes itself, the supplied brief and the live transcript.

Run from this directory with Python 3.12. No GPU or external packages are needed for verification.

```sh
sha256sum -c PREREGISTRATION.sha256
sha256sum -c SHA256SUMS
python3 -I -B verify_audit.py
python3 -I -B mutations.py
python3 -I -B run_r4.py
```
