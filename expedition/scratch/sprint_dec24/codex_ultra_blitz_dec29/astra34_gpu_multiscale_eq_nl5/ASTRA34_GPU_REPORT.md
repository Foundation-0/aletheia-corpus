# ASTRA-34-GPU · Multi-scale Equilibrium routing on frozen ComplexSpinor

**6/6 gates passed.** NL5 answered **7,573/7,680 (98.61%)** archived prompts correctly, a change of +306 answers from NL4. The 4,096-byte three-hop cell moved from 690 to **744/768**. Cached versus bulk greedy differences moved from 17 to **0/22,368**.

| Gate | Verdict | Registered evidence |
| --- | --- | --- |
| G1 · Fresh training | PASS | 3/3 strict wins, 384 paired losses, max Δ 0.0, identical C final digests |
| G2 · Retrieval | PASS | 10/10 cells, 240/240 exact causal cuts |
| G3 · Unified model | PASS | 3/3 seeds, 0 overrides, 768/768 exact phases |
| G4 · Serving | PASS | 12/12 wins, 0 greedy, 0 copy, 0 action and 0 probe differences |
| G5 · Controls | PASS | 22/22 comparisons, including the 20 inherited tests |
| G6 · Audit | PASS | 118,627 mutations killed, 0 survivors, two tools × three identical runs |

**Length reconciliation.** The ASTRA-32 archive uses 4,096 and 8,192 bytes. The primary verdict preserves its exact prompts, SHA-256 `21ff36974fc98b48f4dd40bc29849bc2935d48d8cb90013c4b001a0c653a5bb1`. The brief also specifies 2,048 and 4,096. Both grids are scored below with identical rules. They share 3,840 prompts. The new 2,048-byte rows use distance 1,952 and ±8-byte jitter so all 16 facts fit. The archived rows use distances 4,000 and 8,000 with ±35-byte jitter.

## G4 · Isolating the dense-byte discrepancy

The first batch-dependent affine operation was **block 0 FFN `down` (512 → 256)**. The B=64 and B=128 runs entered it with identical inputs on the first cached token. Replaying the same activation at each of the 17 original row and step pairs changed 38–62 of 256 outputs versus both B=64 and the bulk matrix height. Two 64-row tiles matched bulk on all 17. With that difference removed, the remaining shape-dependent affine maps in the identical-input probe were QKV projections. The trace identifies the operations and the effective controls. It does not identify a proprietary kernel implementation.

Across all four blocks and three seeds at the first decode step, identical-input B=128 versus bulk shape tests changed 80,212 FFN down elements, 72 QKV elements and zero mixer or head elements. After tiling only down, 73 QKV elements still changed. Disabling reduced-precision reduction fixed 16 original decisions but introduced one different failure. Tiling QKV then removed both remaining discrepancies.

Both paths received the same archived feedback for all 32 steps at all five batch sizes. The bulk reference processes four 8,223-byte sequences at a time, with a smaller group at B=1. Maxima are absolute differences over the 256 dense logits before intervention. Greedy comparisons apply the original copy mask. A pinned count covers only the historical 17 positions. A full count includes newly introduced differences.

| Intervention | Max Δz · 17 | Max Δz · B=128 | Max Δz · all | Diffs /17 | Diffs /22,368 |
| --- | --- | --- | --- | --- | --- |
| ASTRA-32 · TF32 off | 0.0625 | 0.078125 | 0.09375 | 17 | 17 |
| Workspace `:4096:8` | 0.0625 | 0.078125 | 0.09375 | 17 | 17 |
| FP32 vocabulary head | 0.01941585540771484375 | 0.07657623291015625 | 0.100082874298095703125 | 1 | 10 |
| FP32 mixer output | 0.0625 | 0.0625 | 0.0625 | 5 | 16 |
| FP32 FFN down | 0.03125 | 0.0625 | 0.125 | 0 | 4 |
| BF16 reduced-precision reduction off | 0.0625 | 0.0625 | 0.0625 | 1 | 2 |
| Also disable split-K | 0.0625 | 0.0625 | 0.0625 | 1 | 2 |
| Tile FFN down only | 0.0625 | 0.0625 | 0.09375 | 1 | 2 |
| Tile down and QKV | 0.03125 | 0.0625 | 0.09375 | 0 | 0 |
| **Reduction off + tile QKV** | 0.03125 | 0.0625 | 0.0625 | 0 | 0 |

**Serving policy.** TF32 was already off. We set `torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False` and apply the existing QKV projection to two row groups only for a 128 × 1 cached step. This tiles one affine operation per block instead of two in the other zero-difference configuration. The choice minimizes extra calls among the successful trials. We did not time the two repairs head to head. A, C and NL5 all use this policy in serving. No checkpoint, recurrence equation, output tie rule or training precision changed. [All 170 pinned comparisons](PIN_REPLAY.csv) · [Identical-input tests](SHAPE_PROBES.csv) · [First down projection](PIN_AFFINE.csv)

## G2 · Held-out answer accuracy

Cells give hits out of 768 and percentage. Each seed supplies 128 pairs per cell. One equal-length destination changes within each pair. Scoring compares the target-length prefix of seven greedy bytes with feedback. Each cell requires ≥692 hits, ≥576 more than both dense baselines, zero hits for A and C, and ≤76 after shuffling occupied destinations. Matched RF3 is NL5-narrow. Mixed is NL5 with the projection split equally between Equilibrium and centered bare features.

| Bytes · task | A | C | NL4 | NL5 | Mixed | RF3 | Shuffled |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 4096/one | 0 (0.00%) | 0 (0.00%) | 737 (95.96%) | 764 (99.48%) | 739 (96.22%) | 667 (86.85%) | 37 (4.82%) |
| 4096/two | 0 (0.00%) | 0 (0.00%) | 708 (92.19%) | 760 (98.96%) | 718 (93.49%) | 632 (82.29%) | 4 (0.52%) |
| 4096/three | 0 (0.00%) | 0 (0.00%) | 690 (89.84%) | 744 (96.88%) | 675 (87.89%) | 565 (73.57%) | 1 (0.13%) |
| 4096/overwrite | 0 (0.00%) | 0 (0.00%) | 741 (96.48%) | 764 (99.48%) | 728 (94.79%) | 689 (89.71%) | 44 (5.73%) |
| 4096/passive | 0 (0.00%) | 0 (0.00%) | 735 (95.70%) | 752 (97.92%) | 703 (91.54%) | 712 (92.71%) | 16 (2.08%) |
| 8192/one | 0 (0.00%) | 0 (0.00%) | 747 (97.27%) | 763 (99.35%) | 747 (97.27%) | 713 (92.84%) | 43 (5.60%) |
| 8192/two | 0 (0.00%) | 0 (0.00%) | 726 (94.53%) | 758 (98.70%) | 702 (91.41%) | 627 (81.64%) | 3 (0.39%) |
| 8192/three | 0 (0.00%) | 0 (0.00%) | 701 (91.28%) | 749 (97.53%) | 695 (90.49%) | 606 (78.91%) | 0 (0.00%) |
| 8192/overwrite | 0 (0.00%) | 0 (0.00%) | 742 (96.61%) | 762 (99.22%) | 736 (95.83%) | 692 (90.10%) | 48 (6.25%) |
| 8192/passive | 0 (0.00%) | 0 (0.00%) | 740 (96.35%) | 757 (98.57%) | 696 (90.62%) | 699 (91.02%) | 24 (3.12%) |

**2,048/4,096 grid.** 7,581/7,680 (98.71%), 10/10 cells, 240/240 cuts, G2 PASS and G5 PASS (22/22). The five 4,096 rows above complete this grid.

| Bytes · task | A | C | NL4 | NL5 | Mixed | RF3 | Shuffled |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2048/one | 0 (0.00%) | 0 (0.00%) | 743 (96.74%) | 760 (98.96%) | 731 (95.18%) | 680 (88.54%) | 44 (5.73%) |
| 2048/two | 0 (0.00%) | 0 (0.00%) | 708 (92.19%) | 757 (98.57%) | 688 (89.58%) | 599 (77.99%) | 3 (0.39%) |
| 2048/three | 0 (0.00%) | 0 (0.00%) | 686 (89.32%) | 758 (98.70%) | 687 (89.45%) | 571 (74.35%) | 1 (0.13%) |
| 2048/overwrite | 0 (0.00%) | 0 (0.00%) | 744 (96.88%) | 765 (99.61%) | 733 (95.44%) | 690 (89.84%) | 43 (5.60%) |
| 2048/passive | 0 (0.00%) | 0 (0.00%) | 743 (96.74%) | 757 (98.57%) | 691 (89.97%) | 697 (90.76%) | 24 (3.12%) |

On the archive, originals scored 3,787/3,840 and edits 3,786/3,840. Both answers were right in 3,766 pairs. Among 107 misses, 0 involved an incorrect question commit, 10 returned a stale value and 97 lacked a required edge. Across both grids 360/360 unique causal tests preserved the full dense and augmented logits through the cut, with exact digests and zero maximum change on passing cuts. [Predictions](PREDICTIONS.csv) · [Failures](FAILURES.csv) · [Cuts](CAUSAL.csv)

**Where accuracy changed.** Both NL4 and NL5 committed all 7,680 gold questions exactly. Exact fact commits rose from 118,675 to 121,942 of 122,880. The gain therefore tracks better writes. The proposed missing-span explanation for question parsing was unsupported. Writes outside gold fact positions also rose from 8,351 to 12,654. [Event counts](ABLATIONS_POOLED.csv)

## G5 · What the wider context contributes

The frozen 2,240,256-parameter C supplies its last normalized state minus the causal eight-byte mean. A weighted sum over the first seven letters of each completed word uses weights 3,1,1,1,1,1,1. A shared bias-free 256 → 24 projection and L2 normalization feed a five-word 120 → 40 SiLU layer. A second five-word layer applies a 200 → 40 SiLU transform to neighbor differences from the center and adds the result to the local representation. A 40 → 6 classifier and 9 → 32 → 3 action head complete the **19,689 FP32 parameters** (78,756 bytes, **0 bytes added to C**). The two convolutions span nine words within the clause. The router has no recurrent hidden state. The parameter count includes the zero center difference in the second layer. The inherited 32-slot last-write table and online byte buffers are external.

Each fit used 4,096 four-clause training examples, 1,024 replacement draws of 128 clauses, the same FP32 AdamW recipe and final update. NL4 and the original window reproduce their archived parameter digests. The archived window keeps its original schedule. Only the bare and mixed controls access static embeddings. The inference path receives no entity lists, templates, relation dictionaries, regular expressions or gold offsets. The generator and scorer retain their labels.

**Development.** Each seed used 768 independent episodes with new pseudowords, new sentence compositions and WikiText validation filler. The criterion was all four gold events present, with total events as tie-breaker. The selected two-layer contrast model reproduced its development parameter digest in all final fits. [Selection rule](DEVELOPMENT.md) · [Records](DEVELOPMENT.csv)

| Dev model | Params | Writes /6,912 | Queries /2,304 | All four /2,304 |
| --- | --- | --- | --- | --- |
| NL4 | 22825 | 6052 | 1838 | 1259 |
| Seven offsets | 23369 | 6210 | 1760 | 1287 |
| Two layers | 19689 | 6205 | 1607 | 1156 |
| Two layers + unit norm | 19689 | 6512 | 1487 | 1239 |
| NL5 · local contrast | 19689 | 6443 | 1674 | 1341 |

**Matched controls.** Counts below are out of 768. RF5, RF3 and RF1 mask context in the same 19,689-parameter architecture. Window is the historical 16,729-parameter model. The last column reports first-write correct and stale counts on overwrite prompts.

| Bytes · task | NL5 | NL4 | Δ | RF5 | RF3 | RF1 | Bare | Mixed | Window | First / stale |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 4096/one | 764 | 737 | +27 | 735 | 667 | 461 | 657 | 739 | 714 | — |
| 4096/two | 760 | 708 | +52 | 721 | 632 | 384 | 626 | 718 | 675 | — |
| 4096/three | 744 | 690 | +54 | 689 | 565 | 310 | 545 | 675 | 663 | — |
| 4096/overwrite | 764 | 741 | +23 | 749 | 689 | 483 | 684 | 728 | 728 | 6 / 762 |
| 4096/passive | 752 | 735 | +17 | 707 | 712 | 421 | 603 | 703 | 749 | — |
| 8192/one | 763 | 747 | +16 | 747 | 713 | 505 | 677 | 747 | 743 | — |
| 8192/two | 758 | 726 | +32 | 715 | 627 | 380 | 633 | 702 | 700 | — |
| 8192/three | 749 | 701 | +48 | 695 | 606 | 329 | 593 | 695 | 662 | — |
| 8192/overwrite | 762 | 742 | +20 | 734 | 692 | 490 | 675 | 736 | 726 | 0 / 768 |
| 8192/passive | 757 | 740 | +17 | 687 | 699 | 420 | 598 | 696 | 751 | — |
| 2048/one | 760 | 743 | +17 | 743 | 680 | 461 | 664 | 731 | 714 | — |
| 2048/two | 757 | 708 | +49 | 708 | 599 | 377 | 588 | 688 | 664 | — |
| 2048/three | 758 | 686 | +72 | 690 | 571 | 285 | 534 | 687 | 656 | — |
| 2048/overwrite | 765 | 744 | +21 | 743 | 690 | 492 | 661 | 733 | 719 | 2 / 766 |
| 2048/passive | 757 | 743 | +14 | 701 | 697 | 403 | 603 | 691 | 740 | — |

| Archive | NL5 | NL4 | RF5 | RF3 | RF1 | Bare | Mixed | Window |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 24017 | 2542 | 2457 | 2317 | 2140 | 1181 | 2023 | 2492 | 2271 |
| 24043 | 2502 | 2381 | 2407 | 2199 | 1376 | 2008 | 2255 | 2430 |
| 24089 | 2529 | 2429 | 2455 | 2263 | 1626 | 2260 | 2392 | 2410 |
| All | 7573 | 7267 | 7179 | 6602 | 4183 | 6291 | 7139 | 7111 |

The archived comparisons require ≥77 hits over RF1 in six multi-hop and passive cells, a strict win over bare in every cell and mixed overall, and a tie or win over Window overall or a strict multi-hop win. First-write must yield ≤115 correct and ≥653 stale at each length. NL5 also had to beat NL4 and RF3 overall. Relative to RF5 alone the change was +394 hits. This comparison isolates the outer receptive field more directly than NL4, which also changes depth and width. [Paired outcomes](DELTAS.csv) · [All decisions](DECISIONS.json)

NL5 beat NL4 in 10/10 cells. The mixed control lost 434 answers overall. It allocates 12 channels to each source, so this comparison also changes the Equilibrium channel budget. The results do not establish that bare features always hurt.

## G1 · Fresh 8,192-byte training

Each fresh run used six discarded warm-up steps, then 128 measured updates. Each C-selckpt run must beat A on all three metrics. C and C-selckpt use identical inputs and initialization. These fits are separate from the six archived joint checkpoints. [Loss and final digest parity](PARITY.csv) · [Training records](TRAIN.csv)

| Seed | Arm | ms/step ↓ | Peak MiB ↓ | Mean W | Wh | tok/J ↑ |
| --- | --- | --- | --- | --- | --- | --- |
| 24017 | A | 32.5579 | 347.496 | 75.528 | 0.087433 | 3,331.38 |
| 24017 | C | 19.9253 | 554.992 | 76.294 | 0.054051 | 5,388.80 |
| 24017 | C-selckpt | 24.4864 | 285.370 | 66.077 | 0.057528 | 5,063.09 |
| 24043 | A | 32.7123 | 347.496 | 71.144 | 0.082748 | 3,519.99 |
| 24043 | C | 19.9548 | 554.992 | 69.665 | 0.049428 | 5,892.86 |
| 24043 | C-selckpt | 24.6598 | 285.370 | 77.175 | 0.067666 | 4,304.54 |
| 24089 | A | 32.9545 | 347.496 | 77.649 | 0.090983 | 3,201.39 |
| 24089 | C | 19.9733 | 554.992 | 62.408 | 0.044320 | 6,572.06 |
| 24089 | C-selckpt | 24.7271 | 285.370 | 76.824 | 0.067543 | 4,312.40 |

## G3 · Same frozen checkpoints on language and phase

WikiText-2 NLL is in nats per byte over 64 windows of 8,192 targets per seed. Each augmented NLL must beat A and stay within 0.005 of C. The phase grid starts from two bytes and requires the entire continuation through index 4,096. A still-exact phase trajectory contains no alphabetic operands, so the router cannot commit a write or copy on that trajectory.

| Seed | A NLL | C NLL | NL5 NLL | Δ vs C | Override bytes | A phase | NL5 phase |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 24017 | 3.288231622 | 1.614330102 | 1.614330102 | 0.000000000 | 0 | 0/256 | 256/256 |
| 24043 | 3.180229742 | 1.615850404 | 1.615850404 | 0.000000000 | 0 | 0/256 | 256/256 |
| 24089 | 2.870898034 | 1.619835174 | 1.619835174 | 0.000000000 | 0 | 0/256 | 256/256 |

On 1,572,864 positions the model recorded 664 writes, 61 queries, 0 successful reads and **0 overridden bytes**. Spurious writes still matter outside this test. [Language](WIKITEXT.csv) · [Phase](PHASE.csv)

## G4 · CUDA graph serving and board energy

Each graph decodes 32 greedy steps after prefill through byte 8,191. All routing and memory updates run on device. Capture, reset and prefill are outside the synchronized intervals. Each arm accumulated at least one second of active replay per cell. Eager, warm and final streams were checked for equality. NVML board power was integrated by the trapezoid rule at measured endpoints and interior samples, without idle subtraction. Wh covers all active repeats across the three seeds. Rates use ratios of sums and peak MiB is the mean across seeds. Strict comparisons use the individual runs and integer time and energy products.

| B | Arm | tok/s | Peak MiB | Mean W | Wh | tok/J | Wins vs A |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | A | 2,611.9 | 44.13 | 39.27 | 0.032876 | 66.51 | — |
| 1 | C | 3,902.1 | 12.10 | 41.88 | 0.035107 | 93.18 | — |
| 1 | C+G-NL5 | 1,473.1 | 19.30 | 30.63 | 0.025880 | 48.09 | 0/3 descriptive |
| 8 | A | 7,290.1 | 269.46 | 55.83 | 0.047376 | 130.59 | — |
| 8 | C | 25,759.4 | 13.16 | 52.73 | 0.044255 | 488.48 | — |
| 8 | C+G-NL5 | 10,388.8 | 22.70 | 39.48 | 0.033242 | 263.12 | 3/3 |
| 32 | A | 5,532.7 | 1,041.99 | 71.14 | 0.065837 | 77.77 | — |
| 32 | C | 103,294.0 | 16.80 | 55.47 | 0.046435 | 1,862.20 | — |
| 32 | C+G-NL5 | 36,409.8 | 35.93 | 47.41 | 0.040005 | 767.90 | 3/3 |
| 64 | A | 5,649.5 | 2,072.04 | 77.31 | 0.070060 | 73.08 | — |
| 64 | C | 196,707.0 | 21.66 | 62.03 | 0.052024 | 3,171.20 | — |
| 64 | C+G-NL5 | 62,712.0 | 61.17 | 50.07 | 0.042244 | 1,252.42 | 3/3 |
| 128 | A | 5,916.7 | 4,132.27 | 78.38 | 0.090440 | 75.48 | — |
| 128 | C | 326,450.4 | 31.52 | 65.95 | 0.055399 | 4,949.62 | — |
| 128 | C+G-NL5 | 96,305.9 | 111.70 | 57.40 | 0.048829 | 1,677.67 | 3/3 |

**Free-running parity.** Greedy, copied and action fields had 0, 0 and 0 differences respectively over 22,368 positions each. Initial copy spans disagreed with retrieval on 0/699 rows. The separate probe recorded 0 field differences across 7,680 steps (93 writes, 48 queries). Adjacent batches differed on 0/315 shared rows, including 0/192 at B=64 versus 128. The old 9 differences were all in this last pair.

Pre-copy dense logits differed in 1,669/22,368 vectors. The maximum absolute difference was 0.0625. Greedy parity is a discrete criterion. The parallel scan and incremental ring still use different floating-point evaluation orders. At B=1, NL5 is slower and less energy efficient than A. This size is descriptive. NL5 adds routing time and memory over C at every batch size. [Per-seed measurements](DECODE.csv) · [Overhead](OVERHEAD.csv) · [Serving chart](SERVING_NL5.svg) · [Logits](SERVING_LOGITS.csv) · [Cross-batch checks](BATCH_STABILITY.csv)

## G6 · Reproduction and evidence checks

| Mutation family | Attempted | Killed | Survived |
| --- | --- | --- | --- |
| Serving bytes and probes | 82,464 | 82,464 | 0 |
| Held-out targets and edits | 17,280 | 17,280 | 0 |
| Causal cuts | 1,800 | 1,800 | 0 |
| Training loss positions | 384 | 384 | 0 |
| Pinned diagnostic records | 1,450 | 1,450 | 0 |
| Detector and graph | 14,006 | 14,006 | 0 |
| Other source, gate, weight, telemetry and table checks | 1,243 | 1,243 | 0 |
| **All** | 118,627 | 118,627 | 0 |

| Tool | Matching runs | Bytes | SHA-256 of stdout |
| --- | --- | --- | --- |
| `mutate_astra34_gpu.py` | 3/3 | 146 | `fc0a9a2af7c41c63d7ed8a4bfc52ecbad03edc133f2ff83178b4af7b5a6cb5b1` |
| `verify_astra34_gpu.py` | 3/3 | 331 | `b2222bed192c93acdaf72ee59b2d61ef40e9aa3afd3826a3caa80a38a936a68e` |

All 11 pilots and 15 final workers released all live CUDA allocations. Maximum post-worker GPU usage was 2 MiB. Maximum sampled board usage in the final workers was 5,069.19 MiB. The standard-library audit uses integers and Decimal, checks for zero bare assertions, replays detector decisions and table logic, integrates raw NVML samples and verifies the manifest. Its mutation scope covers every output field position, probe field, retrieval target, causal cut and paired training loss plus targeted faults. It checks recorded evidence and cannot independently attest hardware execution.

**Mutation scope.** A preflight found two equivalent role swaps between separate occurrences of the same word in filler. The final suite checks every reversed write in the first 32 passive prompts of each cell and seed. It rejects 2,632 distinct-value swaps by semantic replay and 4 equal-value swaps by ordered-pointer integrity. The latter leave the graph values unchanged.

The [final seal](PREREGISTRATION.json) `da93c2b178b1f6d1c84cb11eeba01104178ddc02671b2a3ee773fde07aefdc69` followed diagnostics and development and preceded all final workers. A provisional CPU preflight compared different vector lanes and flagged a numerical difference outside the intended receptive field. The corrected test contrasts the same lane across two evaluations. The [provisional test](reference/preflight/test_router.py) and seal are retained. No final worker used that seal.

Run from this directory with the sibling ASTRA-32 archive available. The R4 runner checks both tools under `-I -B`, `-I -O -B` and `-I -B -W error`. [GPU reproduction](REPRODUCE.md) · [All verdicts](VERDICTS.json) · [Mutation cases](MUTATIONS.json) · [Manifest](SHA256SUMS)

```bash
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c SHA256SUMS
"$py" -I -B verify_astra34_gpu.py
"$py" -I -B mutate_astra34_gpu.py
"$py" -I -B run_r4.py
```

**Scope.** These are controlled English paraphrases with disjoint training and test names, familiar relation nouns and deterministic paired edits. The three seeds and one 8 GiB GPU support a bounded benchmark claim. The experiment does not establish unrestricted language understanding, exact logit equivalence or hardware-independent speedups.
