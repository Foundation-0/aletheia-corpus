# ASTRA-38-GPU · Fair BF16 serving, controlled calibration and 64K retrieval

**Serving.** Original fused C+G-NL5 with cached BF16 operands won **15/15** pooled metric-by-batch comparisons against both Attention implementations. It delivered 5,188.7 tok/s at B = 1 and 386,998.5 tok/s at B = 128. At 64K its exact retrieval score was **193/1,152 (16.75%)**.

**No recipe qualified.** The preregistered validation rule locked **NL5-cal2** (`w15d1`, λ = 0.15, title diversification ON) for diagnostics only. It scored 383/384 (99.74%) passive and 1,115/1,152 (96.79%) multi-hop, 3 multi-hop hits short of the required 1,118. The test data played no role in selection. Wiki test writes fell from 664 to 2, but cal2 passed **0/10** cells on each archive grid. Original NL5 passed **10/10** on both and remains the qualified head.

**The 64K reversal.** NL5 led at 16K and 32K. At 64K, unlimited replay of its detected events rescued 906 misses. The diagnostic had zero evictions and scored **733/1,152 (63.63%)**. It missed more annotated writes than NL5 at all three lengths. Long-context accuracy was descriptive and did not affect selection.

**Precision boundary.** Matched standard and pre-cast BF16 serving outputs agreed. Equality to full FP32 arithmetic **failed**. NL5 differed on 1,761 greedy bytes and cal2 on 1,929, each out of 22,368. The BF16 decision gate below applies only to matched compute. In the data, `np` means NL5-precast, `cal` denotes the locked cal2 head and `cp2` its pre-cast serving arm.

![Serving and continuous retrieval curves](SERVING_AND_64K_SCALING.svg)

## Gate ledger

| Head | G1 serving | G2 2K/4K | G2 4K/8K | G3 Wiki + phase | G4 BF16 decisions | G5 2K/4K | G5 4K/8K |
| --- | --- | --- | --- | --- | --- | --- | --- |
| NL5 | pass | 10/10 | 10/10 | pass | pass | 22/22 | 22/22 |
| cal2 diagnostic | pass | 0/10 | 0/10 | pass | pass | 6/22 | 5/22 |

G1 applies to the original head. The cal2 comparison is descriptive. G4 tests discrete equivalence under the common compute policy. A separate FP32 arithmetic test appears below. Throughout, K means 1,024 bytes and one byte is one token. [Boolean decisions and every control](DECISIONS.json) · [preregistration](PREREGISTRATION.json) · [selection record](LOCK.json)

## 1. Symmetric cached serving

A is dense Attention. C is the bare ComplexSpinor backbone. NL5 adds the learned graph reader to C. We used three paired seeds (24017, 24043, 24089) on one RTX 3080 Laptop. Every arm retained the frozen 2,240,256-parameter FP32 backbone. Precasting cached all 17 core Linear weights and biases once, adding 4,340,224 bytes per model. Standard arms cast the same operands with BF16 autocast. Embeddings, normalization, recurrent state and the 19,689-parameter reader use their original precision. No TF32 or BF16 reduced-precision reductions. At 128 × 1 every QKV map uses two 64-row calls. The CUDA reader uses one 256-thread block per sequence and one launch per cached byte.

The prefix contains the first 8,191 bytes of the archived 8K inputs interleaved across five tasks. A CUDA graph consumes the query byte and generates 32 greedy bytes. Prefill, state restoration, eager reference, at least 1.1 s warm-up and profiling are outside timed replay. Order rotates by seed and batch. Rates pool total tokens over active synchronized seconds or joules across seeds. The wall-clock step is per batch and Δ is relative to C-precast. Peak is maximum live allocator bytes from capture through replay including weights, caches and reset buffers. NVML board power uses trapezoids over active intervals with approximately 5 ms polling and endpoint samples for at least one active second per cell. Short intervals and board sensor smoothing limit precision. Device ops count CUPTI activities including copies in one terminal step at seed 24017 over three replays.

| B | Arm | tok/s | µs/step | Δ µs | Peak MiB | W | tok/J | J/tok | Ops |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | A | 2,694.7 | 371.09 | 184.28 | 44.134 | 64.39 | 41.85 | 0.0238940 | 111 |
| 1 | A-precast | 3,216.8 | 310.86 | 124.05 | 47.899 | 66.49 | 48.38 | 0.0206691 | 77 |
| 1 | C | 4,005.2 | 249.67 | 62.86 | 12.097 | 45.36 | 88.30 | 0.0113248 | 143 |
| 1 | C-precast | 5,353.0 | 186.81 | 0.00 | 15.862 | 43.81 | 122.18 | 0.0081849 | 109 |
| 1 | NL5-unfused | 1,509.7 | 662.37 | 475.56 | 19.300 | 41.17 | 36.67 | 0.0272699 | 437 |
| 1 | NL5-fused | 3,891.0 | 257.00 | 70.19 | 12.349 | 45.39 | 85.72 | 0.0116663 | 144 |
| 1 | NL5-precast | 5,188.7 | 192.73 | 5.91 | 16.113 | 43.41 | 119.54 | 0.0083656 | 110 |
| 1 | cal2-fused | 3,889.4 | 257.11 | 70.30 | 12.349 | 45.85 | 84.82 | 0.0117894 | 144 |
| 1 | cal2-precast | 5,206.1 | 192.08 | 5.27 | 16.113 | 43.26 | 120.33 | 0.0083104 | 110 |
| 8 | A | 7,299.1 | 1,096.02 | 839.06 | 269.457 | 78.00 | 93.58 | 0.0106859 | 111 |
| 8 | A-precast | 7,702.2 | 1,038.67 | 781.70 | 273.235 | 78.04 | 98.70 | 0.0101319 | 77 |
| 8 | C | 26,032.0 | 307.31 | 50.35 | 13.160 | 45.16 | 576.47 | 0.0017347 | 147 |
| 8 | C-precast | 31,133.2 | 256.96 | 0.00 | 16.938 | 43.06 | 723.07 | 0.0013830 | 113 |
| 8 | NL5-unfused | 10,424.9 | 767.39 | 510.43 | 22.701 | 43.15 | 241.59 | 0.0041392 | 439 |
| 8 | NL5-fused | 25,293.7 | 316.28 | 59.32 | 13.854 | 44.67 | 566.24 | 0.0017660 | 148 |
| 8 | NL5-precast | 30,104.5 | 265.74 | 8.78 | 17.632 | 42.77 | 703.87 | 0.0014207 | 114 |
| 8 | cal2-fused | 25,245.9 | 316.88 | 59.92 | 13.854 | 44.48 | 567.54 | 0.0017620 | 148 |
| 8 | cal2-precast | 30,184.3 | 265.04 | 8.08 | 17.632 | 42.57 | 709.11 | 0.0014102 | 114 |
| 32 | A | 5,515.1 | 5,802.21 | 5,553.57 | 1,041.992 | 78.83 | 69.96 | 0.0142929 | 107 |
| 32 | A-precast | 5,565.6 | 5,749.58 | 5,500.93 | 1,045.817 | 79.84 | 69.71 | 0.0143445 | 73 |
| 32 | C | 104,119.5 | 307.34 | 58.69 | 16.805 | 49.58 | 2,099.91 | 0.0004762 | 147 |
| 32 | C-precast | 128,697.7 | 248.64 | 0.00 | 20.630 | 48.19 | 2,670.46 | 0.0003745 | 113 |
| 32 | NL5-unfused | 36,505.7 | 876.58 | 627.93 | 35.927 | 51.18 | 713.30 | 0.0014019 | 440 |
| 32 | NL5-fused | 100,990.3 | 316.86 | 68.22 | 19.015 | 48.82 | 2,068.47 | 0.0004834 | 148 |
| 32 | NL5-precast | 123,824.9 | 258.43 | 9.78 | 22.840 | 47.76 | 2,592.82 | 0.0003857 | 114 |
| 32 | cal2-fused | 101,006.9 | 316.81 | 68.17 | 19.015 | 48.76 | 2,071.48 | 0.0004827 | 148 |
| 32 | cal2-precast | 123,925.0 | 258.22 | 9.58 | 22.840 | 47.88 | 2,588.14 | 0.0003864 | 114 |
| 64 | A | 5,647.3 | 11,332.84 | 11,076.73 | 2,072.039 | 79.87 | 70.70 | 0.0141436 | 107 |
| 64 | A-precast | 5,674.3 | 11,278.95 | 11,022.84 | 2,075.927 | 79.89 | 71.02 | 0.0140796 | 73 |
| 64 | C | 200,277.5 | 319.56 | 63.44 | 21.664 | 55.96 | 3,579.23 | 0.0002794 | 147 |
| 64 | C-precast | 249,890.7 | 256.11 | 0.00 | 25.552 | 55.35 | 4,514.96 | 0.0002215 | 113 |
| 64 | NL5-unfused | 63,270.9 | 1,011.52 | 755.41 | 61.169 | 59.10 | 1,070.55 | 0.0009341 | 439 |
| 64 | NL5-fused | 191,961.0 | 333.40 | 77.29 | 25.896 | 55.29 | 3,471.70 | 0.0002880 | 148 |
| 64 | NL5-precast | 237,077.7 | 269.95 | 13.84 | 29.783 | 55.66 | 4,259.32 | 0.0002348 | 114 |
| 64 | cal2-fused | 192,765.8 | 332.01 | 75.90 | 25.896 | 55.51 | 3,472.78 | 0.0002880 | 148 |
| 64 | cal2-precast | 238,794.9 | 268.01 | 11.90 | 29.783 | 56.38 | 4,235.55 | 0.0002361 | 114 |
| 128 | A | 5,976.8 | 21,416.15 | 21,101.35 | 4,132.272 | 79.85 | 74.85 | 0.0133604 | 127 |
| 128 | A-precast | 5,995.0 | 21,351.18 | 21,036.37 | 4,136.161 | 79.79 | 75.13 | 0.0133100 | 85 |
| 128 | C | 329,736.3 | 388.19 | 73.38 | 31.522 | 59.14 | 5,575.68 | 0.0001794 | 167 |
| 128 | C-precast | 406,600.4 | 314.81 | 0.00 | 35.411 | 61.18 | 6,646.14 | 0.0001505 | 125 |
| 128 | NL5-unfused | 96,936.2 | 1,320.46 | 1,005.65 | 111.703 | 68.75 | 1,410.03 | 0.0007092 | 459 |
| 128 | NL5-fused | 316,569.4 | 404.33 | 89.53 | 39.828 | 60.09 | 5,268.08 | 0.0001898 | 168 |
| 128 | NL5-precast | 386,998.5 | 330.75 | 15.95 | 43.716 | 61.76 | 6,266.46 | 0.0001596 | 126 |
| 128 | cal2-fused | 316,936.8 | 403.87 | 89.06 | 39.828 | 61.09 | 5,188.35 | 0.0001927 | 168 |
| 128 | cal2-precast | 387,170.0 | 330.60 | 15.80 | 43.716 | 62.29 | 6,216.02 | 0.0001609 | 126 |

### Gains from the cache and strict comparisons

| B | A gain | C gain | NL5 gain | cal2 gain | vs A tok/s | vs A tok/J | vs A-precast tok/s | vs A-precast tok/J | NL5 seeds winning all |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 1.194× | 1.336× | 1.334× | 1.339× | 1.926× | 2.856× | 1.613× | 2.471× | 3/3 |
| 8 | 1.055× | 1.196× | 1.190× | 1.196× | 4.124× | 7.521× | 3.909× | 7.132× | 3/3 |
| 32 | 1.009× | 1.236× | 1.226× | 1.227× | 22.452× | 37.059× | 22.248× | 37.193× | 3/3 |
| 64 | 1.005× | 1.248× | 1.235× | 1.239× | 41.981× | 60.242× | 41.781× | 59.970× | 3/3 |
| 128 | 1.003× | 1.233× | 1.222× | 1.222× | 64.750× | 83.723× | 64.554× | 83.406× | 3/3 |

Gains compare each pre-cast arm with its own standard implementation by throughput. The two NL5 cache gains use fused standard baselines. The four ratio columns use NL5-precast as numerator. The last column requires wins over both A arms on throughput, peak allocation and efficiency within the same seed.

| Candidate | Reference | Higher tok/s | Less memory | Higher tok/J | Total |
| --- | --- | --- | --- | --- | --- |
| NL5-precast | A | 5/5 | 5/5 | 5/5 | 15/15 |
| NL5-precast | A-precast | 5/5 | 5/5 | 5/5 | 15/15 |
| cal2-precast | A | 5/5 | 5/5 | 5/5 | 15/15 |
| cal2-precast | A-precast | 5/5 | 5/5 | 5/5 | 15/15 |

At B = 1 the A cache improved throughput by 19.38% and the fused NL5 cache by 33.35%. At B = 128 the respective gains were 0.30% and 22.25%. Precasting raised peak memory relative to each standard arm. The original fused reader added one device operation above the corresponding C core in each batch.

Bare C-precast was faster than NL5-precast at all five batches. The fused reader added 5.91 µs per step at B = 1 and 15.95 µs at B = 128. The small A throughput gains at B ≥ 32 did not always improve efficiency. At B = 32 it changed from 69.96 to 69.71 tok/J. All ratios use unrounded totals. [Per-seed metering](SERVING.csv) · [pooled rates](POOLED.csv) · [CUPTI](PROFILE.csv) · [device operations](DEVICE_OPS.csv) · [eager ATen](ATEN.csv)

| Seed | B | NL5 vs C µs | NL5-precast vs C-precast µs | cal2-precast vs C-precast µs | NL5-precast wins both | cal2-precast wins both |
| --- | --- | --- | --- | --- | --- | --- |
| 24017 | 1 | 6.73 | 4.88 | 5.50 | pass | pass |
| 24017 | 8 | 6.30 | 8.65 | 7.74 | pass | pass |
| 24017 | 32 | 6.27 | 8.22 | 7.21 | pass | pass |
| 24017 | 64 | 13.51 | 12.42 | 10.94 | pass | pass |
| 24017 | 128 | 14.92 | 13.26 | 12.20 | pass | pass |
| 24043 | 1 | 7.47 | 5.36 | 4.39 | pass | pass |
| 24043 | 8 | 9.38 | 6.45 | 5.54 | pass | pass |
| 24043 | 32 | 7.90 | 7.95 | 7.14 | pass | pass |
| 24043 | 64 | 13.23 | 13.87 | 10.68 | pass | pass |
| 24043 | 128 | 16.38 | 16.78 | 17.73 | pass | pass |
| 24089 | 1 | 7.78 | 7.52 | 5.92 | pass | pass |
| 24089 | 8 | 11.24 | 11.24 | 10.95 | pass | pass |
| 24089 | 32 | 14.44 | 13.23 | 14.46 | pass | pass |
| 24089 | 64 | 14.79 | 15.25 | 14.10 | pass | pass |
| 24089 | 128 | 17.13 | 17.83 | 17.52 | pass | pass |

### Discrete parity and precision

| Arm | Greedy /22,368 | Copy /22,368 | Action /22,368 | Span /699 | Probes /7,680 | Shared /315 | vs unfused bytes /67,104 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| NL5-fused | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| NL5-precast | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| cal2-fused | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| cal2-precast | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

Counts are differences. Bulk recomputes the prefix with the first 31 generated bytes. Initial copy payloads are checked against independent archive retrieval. Probes exercise 16 sequences × 160 steps × three seeds with overwrites. Shared rows compare adjacent batch sizes. Probe counts sum copy and action deviations against bulk and the unfused loop. The last column compares concatenated greedy, copy and action streams. For cal2 the unfused reference uses pre-cast weights. [Deltas and comparisons](PARITY.csv) · [probes](PROBES.csv)

Discrete agreement did not imply identical logits. Comparing cached decoding with bulk recomputation, 1,669/22,368 NL5 and 1,626/22,368 cal2 pre-override logit vectors differed. The largest absolute component difference was 0.0625. This comparison is separate from the matched cache test below.

| Standard → pre-cast | Stream bytes compared | Byte diffs | Hidden mismatches /15 | Logit mismatches /15 | Final cache mismatches /15 |
| --- | --- | --- | --- | --- | --- |
| A-precast | 22368 | 0 | 0 | 0 | 0 |
| C-precast | 22368 | 0 | 0 | 0 | 0 |
| NL5-precast | 67104 | 0 | 0 | 0 | 0 |
| cal2-precast | 67104 | 0 | 0 | 0 | 0 |

The standard and pre-cast implementations retain FP32 checkpoints and run the core affine maps in BF16. They match on the recorded outputs and eager hidden, logit and terminal-state hashes. Each dense stream contains greedy bytes only. Each augmented stream also contains copy and action bytes. [Pre-cast checks](PRECAST.csv)

### Arithmetic sensitivity outside G4

In `sensitivity_all`, C runs without autocast or a BF16 cache. The core affine maps, including its output head, use FP32. The same FP32 fused reader, tiling policy and prompts are used. Each path feeds back its own greedy bytes for 32 steps. The FP32 run is eager and the serving stream matched its BF16 eager run. This tests full rollouts, so later changes can reflect divergent histories.

| BF16 vs full FP32 C | Greedy /22,368 | Copy /22,368 | Action /22,368 | Initial span /699 | Rows with any greedy change /699 |
| --- | --- | --- | --- | --- | --- |
| NL5-precast | 1761 | 10 | 0 | 2 | 133 |
| cal2-precast | 1929 | 0 | 3 | 0 | 122 |

| B | Positions per head | NL5 greedy | Copy | Action | cal2 greedy | Copy | Action |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 96 | 16 | 0 | 0 | 0 | 0 | 0 |
| 8 | 768 | 52 | 0 | 0 | 35 | 0 | 0 |
| 32 | 3072 | 270 | 0 | 0 | 289 | 0 | 0 |
| 64 | 6144 | 473 | 5 | 0 | 561 | 0 | 1 |
| 128 | 12288 | 950 | 5 | 0 | 1044 | 0 | 2 |

Every copy or action disagreement is listed below. Rows and steps are zero-based. Repeated prefixes at different batch sizes count separately. The NL5 copy differences cover one five-byte span seen twice, starting on the first prediction. All three cal2 action differences occur after greedy feedback had diverged. [Per seed and batch](FP32.csv) · [step offsets for all 1,398 rollouts](FP32_ROWS.csv)

| Head | Seed | B | Row | First differing greedy step | Copy steps | Action steps |
| --- | --- | --- | --- | --- | --- | --- |
| NL5-precast | 24043 | 64 | 53 | 0 | 0 1 2 3 4 | — |
| NL5-precast | 24043 | 128 | 53 | 0 | 0 1 2 3 4 | — |
| cal2-precast | 24089 | 64 | 60 | 1 | — | 30 |
| cal2-precast | 24089 | 128 | 60 | 1 | — | 30 |
| cal2-precast | 24089 | 128 | 65 | 1 | — | 30 |

## 2. Controlled calibration and selection

The plan hash is `82d24569311103d126368043d83bd7e5dd6ab301dc2cf44a9c914858b9bb8b98`. The validation decision hash is `696350f619babc4cc8ac51fbc049ee3724848c85f4034386c643f436b91a0169`. The evaluation inputs were transferred after the lock. See [test-open receipt](TEST_OPEN.json) and [worker chronology](WORKERS.csv). The actual reference directories were astra32_gpu_eq_window_nl4 for the backbone files and astra34_gpu_multiscale_eq_nl5 for the heads and archived data. ASTRA-36 supplied the starting code and pin metadata. All verification inputs are local.

| WikiText-2 raw UTF-8 | Bytes | SHA-256 |
| --- | --- | --- |
| train | 10938611 | `2e07fe932e1b0d9384b9bb821c9ad5567cdb89b62399b8f55415b0d82c6a15a7` |
| validation | 1146708 | `93abc2e0cd803097893a176fd0de13e75c77a1414c5e64af7bbcf705068938c5` |
| test | 1290546 | `430983e5a711fbc4c6576edffecacf47ff23d58f62f3923d2386d798e0a794c9` |

| Recorded milestone | Unix time (ns) |
| --- | --- |
| Plan registered | 1798639311179065323 |
| Fit began | 1798639356565490774 |
| Validation worker released | 1798639465364988624 |
| Selection locked | 1798639465573545024 |
| Test and archive transfer began | 1798639466595323875 |
| First evaluation worker began | 1798639468419134299 |

The original plan carried inherited corpus and grid fingerprints. Fit loaded train only. Validation loaded validation only. The CPU selector read the three validation records, ranked the six eligible recipes and pinned all three checkpoints before the local test split and archived predictions were mounted. The verifier replays that choice. These source and timestamp checks document the workflow within this release. They cannot independently certify activity outside it.

The 2 × 3 sweep crossed ordinary-negative loss weights 0.15, 0.35 and 0.70 with title diversification OFF/ON. Two auxiliary zero-weight controls isolate the introduction of ordinary negative supervision. Every fit used the original NL5 head, 4,096 fresh balanced synthetic episodes and the same normalized train-prose gaps. ON replaces names on odd episodes with sampled 4–7 letter title-case train words. Ordinary negatives came from a separate identical train-only pool. The frozen C hashes match before and after. Per-seed sample indices, dropout RNG and optimizer settings are matched. Every step uses 24 active, 48 reversed, 24 query and 8 synthetic negative clauses plus 32 ordinary negatives. The loss adds weighted ordinary role and event CE to the supervised CE and a 0.25 rank term. FP32 AdamW, weight decay 0.01, cosine 0.0004 to 0.00002 over 768 updates. Only the final iterate is evaluated. [Training receipts](TRAIN.csv)

Validation used the whole validation file in nonoverlapping 8,192-byte windows including the tail, with 3,440,124 byte exposures over three models. Synthetic validation used seeds +480000, fresh names, validation prose, training grammar and 32 edit pairs per seed, length and task. A missing or wrong retrieved span fails. The thresholds are pooled passive ≥96% and pooled 2–4 hop ≥97%. Eligible recipes would minimize validation writes, then maximize passive and multi-hop hits, prefer smaller weight and OFF. With zero qualifying rows the registered fallback minimizes summed fractional shortfalls first. Neither zero-weight control was eligible. Training used seeds +380000 for synthetic episodes. [All validation cells](VALIDATION.csv)

### Validation only · 2 × 3 candidate set

The hit thresholds round up to 369/384 and 1,118/1,152. Gap is the sum of the two positive shortfalls in percentage points, calculated before rounding. A recipe is on the descriptive Pareto frontier when no other candidate has at most as many writes and at least as many hits on both tasks with one strict improvement. Only the preregistered threshold and fallback rule determined the lock. † marks the locked row.

| λ · names | Writes | Writes per million | Passive | 2–4 hops | Gap (pp) | Frontier | Qualified |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0.15 · OFF | 4 | 1.163 | 339/384 (88.28%) | 790/1,152 (68.58%) | 36.1424 | no | fail |
| 0.15 · ON † | 8 | 2.325 | 383/384 (99.74%) | 1,115/1,152 (96.79%) | 0.2118 | yes | fail |
| 0.35 · OFF | 1 | 0.291 | 325/384 (84.64%) | 747/1,152 (64.84%) | 43.5208 | no | fail |
| 0.35 · ON | 3 | 0.872 | 378/384 (98.44%) | 1,087/1,152 (94.36%) | 2.6424 | yes | fail |
| 0.70 · OFF | 0 | 0.000 | 307/384 (79.95%) | 677/1,152 (58.77%) | 54.2847 | yes | fail |
| 0.70 · ON | 1 | 0.291 | 377/384 (98.18%) | 1,035/1,152 (89.84%) | 7.1562 | yes | fail |

The zero-weight ON control reached both accuracy thresholds with 1,066 validation writes. Both zero-weight controls and original NL5 were excluded from selection by design. Each entry below gives 4K / 8K hits, out of 192 at each length.

| λ · names | Passive | 2 hops | 3 hops | 4 hops |
| --- | --- | --- | --- | --- |
| Original | 188 / 183 | 183 / 185 | 165 / 172 | 170 / 162 |
| 0.00 · OFF | 190 / 182 | 178 / 186 | 163 / 167 | 162 / 162 |
| 0.00 · ON | 192 / 192 | 192 / 192 | 192 / 192 | 192 / 192 |
| 0.15 · OFF | 168 / 171 | 148 / 154 | 129 / 133 | 118 / 108 |
| 0.15 · ON † | 192 / 191 | 189 / 191 | 175 / 181 | 189 / 190 |
| 0.35 · OFF | 160 / 165 | 143 / 148 | 122 / 130 | 108 / 96 |
| 0.35 · ON | 190 / 188 | 189 / 190 | 175 / 175 | 178 / 180 |
| 0.70 · OFF | 154 / 153 | 131 / 139 | 113 / 119 | 90 / 85 |
| 0.70 · ON | 189 / 188 | 178 / 182 | 170 / 174 | 166 / 165 |

### Matched effects and post-lock attribution

| λ · names | Val writes | Val queries | Val passive /384 | Val multi /1,152 | Test writes | Test queries | Test overrides | Passive 2K /768 | 4K /768 | 8K /768 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Original | 1455 | 127 | 371 | 1037 | 664 | 61 | 0 | 757 | 752 | 757 |
| 0.00 · OFF | 1273 | 47 | 372 | 1018 | 631 | 30 | 0 | 583 | 587 | 526 |
| 0.00 · ON | 1066 | 32 | 384 | 1152 | 553 | 14 | 0 | 579 | 585 | 528 |
| 0.15 · OFF | 4 | 3 | 339 | 790 | 0 | 1 | 0 | 502 | 489 | 437 |
| 0.15 · ON † | 8 | 4 | 383 | 1115 | 2 | 1 | 0 | 563 | 552 | 482 |
| 0.35 · OFF | 1 | 2 | 325 | 747 | 0 | 1 | 0 | 487 | 481 | 427 |
| 0.35 · ON | 3 | 4 | 378 | 1087 | 1 | 1 | 0 | 554 | 549 | 481 |
| 0.70 · OFF | 0 | 2 | 307 | 677 | 0 | 0 | 0 | 463 | 458 | 404 |
| 0.70 · ON | 1 | 3 | 377 | 1035 | 1 | 0 | 0 | 533 | 537 | 470 |

† Locked diagnostic. The right-hand test columns were evaluated only after locking. Other fitted heads have only attribution runs on Wiki and passive cells. No test-driven reselection. The shared 4K cells count once. [Factorial evidence](FACTORIAL.csv)

| Single change | Δ val writes | Δ val passive | Δ val multi | Δ test writes | Δ 8K passive |
| --- | --- | --- | --- | --- | --- |
| 0.00 · OFF → 0.15 · OFF | -1269 | -33 | -228 | -631 | -89 |
| 0.00 · OFF → 0.35 · OFF | -1272 | -47 | -271 | -631 | -99 |
| 0.00 · OFF → 0.70 · OFF | -1273 | -65 | -341 | -631 | -122 |
| 0.00 · ON → 0.15 · ON † | -1058 | -1 | -37 | -551 | -46 |
| 0.00 · ON → 0.35 · ON | -1063 | -6 | -65 | -552 | -47 |
| 0.00 · ON → 0.70 · ON | -1065 | -7 | -117 | -552 | -58 |
| 0.00 · OFF → 0.00 · ON | -207 | 12 | 134 | -78 | 2 |
| 0.15 · OFF → 0.15 · ON † | 4 | 44 | 325 | 2 | 45 |
| 0.35 · OFF → 0.35 · ON | 2 | 53 | 340 | 1 | 54 |
| 0.70 · OFF → 0.70 · ON | 1 | 70 | 358 | 1 | 66 |

At fixed names OFF, introducing λ = 0.15 changed test writes from 631 to 0. With names ON the same intervention moved them from 553 to 2. At λ = 0.15, diversification alone changed 8K passive by +45 hits. In these matched runs ordinary negative supervision accounts for the large write reduction.

At λ = 0.15 with names ON, validation passive at 8K was 191/192 (99.48%). Held-out 8K passive was 482/768 (62.76%), **210 hits below the floor**. Even the two λ = 0 controls lost 231 and 229 hits relative to original NL5. The matched zero-weight runs show a substantial loss even before ordinary-negative supervision. Diversification recovered some hits at positive weights. Validation shares the training grammar, while the archive uses held-out forms. These matched differences cannot uniquely decompose the different schedule and samples used in ASTRA-36.

## 3. Single-shot archive and WikiText-2 test

Each cell contains 128 matched pairs × three seeds. A hit requires the seven generated bytes to start with the entire target name (4–7 bytes). Bytes after a shorter target do not affect the score. A passing cell needs at least 692 hits, both dense controls at zero, a lead of at least 576 hits, at most 76 shuffled hits and all 24 suffix cuts exact. Distances are 1,952, 4,000 and 8,000 bytes. The 4K/8K concatenation hash is `21ff36974fc98b48f4dd40bc29849bc2935d48d8cb90013c4b001a0c653a5bb1`. The 2K extension hash is `0c56f94f034a8c0fe7e0b8c85b950a896f2603bd7db6c49d8624ee89089951d8`. The verifier matched every prompt hash, target and historical hit indicator. It did not require identical trailing bytes. No inference path receives gold labels, lexical lists, template matching or gold offsets. Synthetic generation and CPU scoring are separate.

| T | Suite | NL5 /768 | cal2 /768 | Δ hits | A / C | Shuffled NL5 / cal2 | Off-gold writes NL5 / cal2 | G2 NL5 / cal2 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2048 | one | 760 | 619 | -141 | 0 / 0 | 44 / 46 | 888 / 2 | 1 / 0 |
| 2048 | two | 757 | 526 | -231 | 0 / 0 | 3 / 3 | 958 / 2 | 1 / 0 |
| 2048 | three | 758 | 400 | -358 | 0 / 0 | 1 / 0 | 902 / 4 | 1 / 0 |
| 2048 | overwrite | 765 | 597 | -168 | 0 / 0 | 43 / 62 | 921 / 0 | 1 / 0 |
| 2048 | passive | 757 | 563 | -194 | 0 / 0 | 24 / 37 | 912 / 2 | 1 / 0 |
| 4096 | one | 764 | 633 | -131 | 0 / 0 | 37 / 49 | 728 / 0 | 1 / 0 |
| 4096 | two | 760 | 516 | -244 | 0 / 0 | 4 / 6 | 734 / 0 | 1 / 0 |
| 4096 | three | 744 | 414 | -330 | 0 / 0 | 1 / 0 | 834 / 0 | 1 / 0 |
| 4096 | overwrite | 764 | 620 | -144 | 0 / 0 | 44 / 44 | 682 / 0 | 1 / 0 |
| 4096 | passive | 752 | 552 | -200 | 0 / 0 | 16 / 24 | 790 / 0 | 1 / 0 |
| 8192 | one | 763 | 637 | -126 | 0 / 0 | 43 / 63 | 1754 / 10 | 1 / 0 |
| 8192 | two | 758 | 467 | -291 | 0 / 0 | 3 / 3 | 1796 / 6 | 1 / 0 |
| 8192 | three | 749 | 425 | -324 | 0 / 0 | 0 / 0 | 1656 / 4 | 1 / 0 |
| 8192 | overwrite | 762 | 600 | -162 | 0 / 0 | 48 / 51 | 1847 / 8 | 1 / 0 |
| 8192 | passive | 757 | 482 | -275 | 0 / 0 | 24 / 24 | 1833 / 6 | 1 / 0 |

| Grid | Head | Pooled | Off-gold writes | Exact facts /122,880 | Exact queries /7,680 | Below floor /10 |
| --- | --- | --- | --- | --- | --- | --- |
| 2K/4K | nl5 | 7,581/7,680 (98.71%) | 8349 | 121922 | 7680 | 0 |
| 2K/4K | cal | 5,440/7,680 (70.83%) | 10 | 98640 | 7680 | 10 |
| 4K/8K | nl5 | 7,573/7,680 (98.61%) | 12654 | 121942 | 7680 | 0 |
| 4K/8K | cal | 5,346/7,680 (69.61%) | 34 | 98347 | 7680 | 10 |

Off-gold counts writes at positions other than the 16 annotated fact endpoints. The shared 4K condition contributes to each grid. NL5 and cal2 passed 360/360 and 360/360 distinct suffix cuts respectively. Each compares both dense and augmented logits through the cut using full hashes and maximum absolute difference. [Archive and ablation counts](ARCHIVE.csv) · [causal results](CAUSAL.csv)

G5 comprises ten wins over the bare embedding control, six margins ≥77 over isolated words on two-hop, three-hop and passive cells, two overwrite tests with first-write correct ≤115 and stale ≥653, and four pooled comparisons. The latter require wins over NL4, matched RF3 and combined features, and at least a tie with window overall or a strict multihop win. RF5 is descriptive.

### G5 ablations

All cell counts are hits out of 768. RF3 and RF5 denote the three-word and five-word receptive fields. For overwrite cells, the last two columns give correct / stale counts when later writes to the same key are ignored.

| T | Suite | Bare | Isolated | NL4 | Window | RF3 | RF5 | Combined | First NL5 | First cal2 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2048 | one | 664 | 461 | 743 | 714 | 680 | 743 | 731 | — | — |
| 2048 | two | 588 | 377 | 708 | 664 | 599 | 708 | 688 | — | — |
| 2048 | three | 534 | 285 | 686 | 656 | 571 | 690 | 687 | — | — |
| 2048 | overwrite | 661 | 492 | 744 | 719 | 690 | 743 | 733 | 2 / 766 | 85 / 630 |
| 2048 | passive | 603 | 403 | 743 | 740 | 697 | 701 | 691 | — | — |
| 4096 | one | 657 | 461 | 737 | 714 | 667 | 735 | 739 | — | — |
| 4096 | two | 626 | 384 | 708 | 675 | 632 | 721 | 718 | — | — |
| 4096 | three | 545 | 310 | 690 | 663 | 565 | 689 | 675 | — | — |
| 4096 | overwrite | 684 | 483 | 741 | 728 | 689 | 749 | 728 | 6 / 762 | 123 / 602 |
| 4096 | passive | 603 | 421 | 735 | 749 | 712 | 707 | 703 | — | — |
| 8192 | one | 677 | 505 | 747 | 743 | 713 | 747 | 747 | — | — |
| 8192 | two | 633 | 380 | 726 | 700 | 627 | 715 | 702 | — | — |
| 8192 | three | 593 | 329 | 701 | 662 | 606 | 695 | 695 | — | — |
| 8192 | overwrite | 675 | 490 | 742 | 726 | 692 | 734 | 736 | 0 / 768 | 111 / 608 |
| 8192 | passive | 598 | 420 | 740 | 751 | 699 | 687 | 696 | — | — |

| Grid | Head | Bare /10 | Isolated /6 | First /2 | Pooled /4 | NL4 | RF3 | RF5 | Combined | Window | 2+3 hops head / window |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2K/4K | nl5 | 10 | 6 | 2 | 4 | 7235 | 6502 | 7186 | 7093 | 7022 | 3019 / 2658 |
| 2K/4K | cal | 0 | 6 | 0 | 0 | 7235 | 6502 | 7186 | 7093 | 7022 | 1856 / 2658 |
| 4K/8K | nl5 | 10 | 6 | 2 | 4 | 7267 | 6602 | 7179 | 7139 | 7111 | 3011 / 2700 |
| 4K/8K | cal | 0 | 5 | 0 | 0 | 7267 | 6602 | 7179 | 7139 | 7111 | 1822 / 2700 |

The first four numeric columns count passed checks. The next five are reference hits out of 7,680. The two multi-hop counts each use 3,072 prompts. The only missed isolated-word margin for cal2 was at 8K passive (482 − 420 = 62). On 4K/8K it reduced off-gold writes from 12,654 to 34, alongside a drop in correctly extracted facts from 121,942 to 98,347. Both heads extracted all 7,680 final queries.

### WikiText-2 and phase trajectories

The Wiki test uses the pinned 64 windows of 8,192 next-byte positions per seed, with repetitions possible. Every accepted event here is counted as spurious. A query need not yield a copy. The separate phase test autoregresses each mod-32 start and odd stride through position 4,096. A still-exact trajectory contains only byte values below 32 and cannot trigger a reader override. The worker therefore derives augmented phase accuracy from the C rollout. Both augmented phase scores use this same rollout.

| Seed | Head | A nats/B | C nats/B | Augmented nats/B | Writes | Queries | Overrides | Phases /256 | A phases /256 | G3 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 24017 | nl5 | 3.28823162 | 1.61433010 | 1.61433010 | 240 | 25 | 0 | 256 | 0 | 1 |
| 24017 | cal | 3.28823162 | 1.61433010 | 1.61433010 | 0 | 0 | 0 | 256 | 0 | 1 |
| 24043 | nl5 | 3.18022974 | 1.61585040 | 1.61585040 | 206 | 15 | 0 | 256 | 0 | 1 |
| 24043 | cal | 3.18022974 | 1.61585040 | 1.61585040 | 0 | 1 | 0 | 256 | 0 | 1 |
| 24089 | nl5 | 2.87089803 | 1.61983517 | 1.61983517 | 218 | 21 | 0 | 256 | 0 | 1 |
| 24089 | cal | 2.87089803 | 1.61983517 | 1.61983517 | 2 | 0 | 0 | 256 | 0 | 1 |

Across 1,572,864 byte exposures the original → diagnostic change was **664 → 2 writes**, 61 → 1 queries and 0 → 0 override bytes. NL5 and cal2 each preserved all 768/768 phase trajectories. Augmented NLL equaled C on every seed. G3 also requires lower NLL than A with absolute change from C ≤0.005 nats/byte per seed, perfect augmented phases and zero exact A phases. [Wiki and phase results](WIKI.csv)

## 4. Uninterrupted long contexts

All four arms use cached BF16 operands. The long test uses seeds +580000, 64 generated names, 16 directed writes per prompt, Wiki test prose, a final question and 32 matched pairs per seed per suite. The first fact ends at byte index 191. The passive suite alternates one and two hops. A new prompt is generated for each length. The SHA-256 of the concatenated long prompts is `416e5f00cb4d2c18c8ea5733557df06933a7ef2e093e3ff2b3fef39dfc796737`. The four-hop traversal is enabled for both readers without extra training. Dense A uses Flash Attention over the whole prefix with analytic RoPE extension verified on the original range. C processes 4,096-byte slabs aligned with every delay chain, carrying the exact predecessor per residue. The fused kernel iterates sequentially inside each slab with the same byte transition as serving. No reset at slab boundaries. Both readers share the same C prefix states for accuracy and receive separate cloned state for their own greedy feedback. Each timed arm runs alone.

| T | Arm | Pooled | 1 hop | 2 hops | 3 hops | 4 hops | Overwrite | Passive |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 16K | A-precast | 0/1,152 (0.00%) | 0/192 | 0/192 | 0/192 | 0/192 | 0/192 | 0/192 |
| 16K | C-precast | 0/1,152 (0.00%) | 0/192 | 0/192 | 0/192 | 0/192 | 0/192 | 0/192 |
| 16K | NL5-precast | 1,098/1,152 (95.31%) | 191/192 | 182/192 | 180/192 | 178/192 | 191/192 | 176/192 |
| 16K | cal2-precast | 722/1,152 (62.67%) | 167/192 | 107/192 | 93/192 | 86/192 | 149/192 | 120/192 |
| 32K | A-precast | 0/1,152 (0.00%) | 0/192 | 0/192 | 0/192 | 0/192 | 0/192 | 0/192 |
| 32K | C-precast | 0/1,152 (0.00%) | 0/192 | 0/192 | 0/192 | 0/192 | 0/192 | 0/192 |
| 32K | NL5-precast | 1,072/1,152 (93.06%) | 186/192 | 182/192 | 181/192 | 165/192 | 185/192 | 173/192 |
| 32K | cal2-precast | 703/1,152 (61.02%) | 149/192 | 119/192 | 91/192 | 63/192 | 153/192 | 128/192 |
| 64K | A-precast | 0/1,152 (0.00%) | 0/192 | 0/192 | 0/192 | 0/192 | 0/192 | 0/192 |
| 64K | C-precast | 0/1,152 (0.00%) | 0/192 | 0/192 | 0/192 | 0/192 | 0/192 | 0/192 |
| 64K | NL5-precast | 193/1,152 (16.75%) | 32/192 | 27/192 | 18/192 | 28/192 | 64/192 | 24/192 |
| 64K | cal2-precast | 733/1,152 (63.63%) | 149/192 | 121/192 | 107/192 | 73/192 | 160/192 | 123/192 |

### FIFO attribution

| T | Head | Off-gold writes | Exact facts /18,432 | Exact questions /1,152 | Evictions | Prompts with evictions | FIFO misses | Strict misses | Gained / lost vs NL5 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 16K | nl5 | 5964 | 18000 | 1152 | 0 | 0 | 0 | 0 | — |
| 16K | cal | 28 | 14465 | 1152 | 0 | 0 | 0 | 0 | 15 / 391 |
| 32K | nl5 | 12855 | 18026 | 1152 | 60 | 28 | 26 | 26 | — |
| 32K | cal | 78 | 14472 | 1152 | 0 | 0 | 0 | 0 | 27 / 396 |
| 64K | nl5 | 26462 | 17990 | 1152 | 6302 | 982 | 906 | 906 | — |
| 64K | cal | 145 | 14426 | 1152 | 0 | 0 | 0 | 0 | 602 / 62 |

A new key at the 32-entry capacity evicts the oldest key. Updating a present key preserves insertion order. One prompt can evict many keys. A FIFO miss is a wrong response rescued by unlimited replay of exactly the same accepted events. Strict misses also require rescue when non-fact writes are removed. These are offline counterfactuals. Dense arms have no table. [Suite counts](LONG.csv) · [seed counts](LONG_SEEDS.csv)

### Fact extraction by seed

| T | Seed | Head | Hits /384 | Exact facts /6,144 | Missing writes | Swapped | Other wrong | Evictions | FIFO misses |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 16K | 24017 | nl5 | 364 | 6028 | 116 | 0 | 0 | 0 | 0 |
| 16K | 24017 | cal | 181 | 4173 | 1971 | 0 | 0 | 0 | 0 |
| 16K | 24043 | nl5 | 356 | 5950 | 194 | 0 | 0 | 0 | 0 |
| 16K | 24043 | cal | 293 | 5448 | 696 | 0 | 0 | 0 | 0 |
| 16K | 24089 | nl5 | 378 | 6022 | 116 | 6 | 0 | 0 | 0 |
| 16K | 24089 | cal | 248 | 4844 | 1300 | 0 | 0 | 0 | 0 |
| 32K | 24017 | nl5 | 360 | 6032 | 112 | 0 | 0 | 12 | 6 |
| 32K | 24017 | cal | 167 | 4157 | 1987 | 0 | 0 | 0 | 0 |
| 32K | 24043 | nl5 | 355 | 5951 | 191 | 0 | 2 | 10 | 6 |
| 32K | 24043 | cal | 292 | 5426 | 718 | 0 | 0 | 0 | 0 |
| 32K | 24089 | nl5 | 357 | 6043 | 91 | 10 | 0 | 38 | 14 |
| 32K | 24089 | cal | 244 | 4889 | 1253 | 2 | 0 | 0 | 0 |
| 64K | 24017 | nl5 | 95 | 5991 | 153 | 0 | 0 | 1535 | 273 |
| 64K | 24017 | cal | 182 | 4097 | 2047 | 0 | 0 | 0 | 0 |
| 64K | 24043 | nl5 | 40 | 5970 | 174 | 0 | 0 | 2460 | 320 |
| 64K | 24043 | cal | 300 | 5456 | 688 | 0 | 0 | 0 | 0 |
| 64K | 24089 | nl5 | 58 | 6029 | 109 | 6 | 0 | 2307 | 313 |
| 64K | 24089 | cal | 251 | 4873 | 1271 | 0 | 0 | 0 | 0 |

At 64K, unlimited replay recovers **906 of 959** original misses. For the diagnostic it recovers **0 of 419**. At annotated fact endpoints, 4,006 writes are missing in cal2 versus 436 for NL5. Of the 906 NL5 misses rescued by unlimited replay, cal2 actually answered 585 correctly. It gained 602 answers and lost 62 relative to NL5 on the paired 64K set. Swapped means source and destination are reversed with the correct relation. These counts are descriptive and include distractors. Several fact errors can affect one answer. The test covers finite-capacity retrieval and extraction on synthetic prose. General long-context comprehension remains untested.

### End-to-end prefill and seven generated bytes, batch 1

| T | Arm | Median ms | tok/s | Peak bytes | Peak MiB |
| --- | --- | --- | --- | --- | --- |
| 2K | A-precast | 9.314 | 220,627.3 | 40651264 | 38.7681 |
| 2K | C-precast | 12.701 | 161,795.3 | 41681408 | 39.7505 |
| 2K | NL5-precast | 13.071 | 157,214.7 | 41879552 | 39.9395 |
| 2K | cal2-precast | 13.114 | 156,708.2 | 41879552 | 39.9395 |
| 4K | A-precast | 11.254 | 364,587.8 | 65866240 | 62.8149 |
| 4K | C-precast | 12.644 | 324,493.1 | 67912192 | 64.7661 |
| 4K | NL5-precast | 13.248 | 309,717.6 | 68110336 | 64.9551 |
| 4K | cal2-precast | 13.248 | 309,696.7 | 68110336 | 64.9551 |
| 8K | A-precast | 16.706 | 490,789.2 | 116296192 | 110.9087 |
| 8K | C-precast | 15.622 | 524,850.0 | 67912192 | 64.7661 |
| 8K | NL5-precast | 23.215 | 353,176.0 | 68110848 | 64.9556 |
| 8K | cal2-precast | 23.446 | 349,691.3 | 68110848 | 64.9556 |
| 16K | A-precast | 35.721 | 458,856.8 | 219253248 | 209.0962 |
| 16K | C-precast | 23.190 | 706,803.1 | 67912192 | 64.7661 |
| 16K | NL5-precast | 40.358 | 406,135.6 | 68110848 | 64.9556 |
| 16K | cal2-precast | 42.555 | 385,168.2 | 68110848 | 64.9556 |
| 32K | A-precast | 104.350 | 314,086.1 | 425167360 | 405.4712 |
| 32K | C-precast | 33.777 | 970,338.4 | 67912192 | 64.7661 |
| 32K | NL5-precast | 74.860 | 437,814.7 | 68110848 | 64.9556 |
| 32K | cal2-precast | 74.782 | 438,273.1 | 68110848 | 64.9556 |
| 64K | A-precast | 370.286 | 177,006.5 | 836995584 | 798.2212 |
| 64K | C-precast | 60.127 | 1,090,073.7 | 67912192 | 64.7661 |
| 64K | NL5-precast | 148.971 | 439,970.6 | 68110848 | 64.9556 |
| 64K | cal2-precast | 148.906 | 440,164.1 | 68110848 | 64.9556 |

The timing statistic is the median of three per-seed medians, each over five warm synchronized runs on the first one-hop example. Rates count (T + 7) bytes per run, including prefill. The workload includes input transfer, cache allocation, feedback and copying the answer to the host. These are single-example timings, independent of correctness. At 2K–8K the chart combines pre-cast archive accuracy from bulk parsing with separate timing and memory measurements on the streaming path. The archive uses five suites. The long portion adds four-hop and uses fresh seeds and names, so the change across the boundary also reflects a different task distribution. [Full timing](TIMING.csv) · [scaling](SCALING.csv)

The C streaming working set reaches a fixed slab size at 4K. The fixed 32-key table and carried state make streaming GPU space O(1) in prompt length at fixed batch and slab size. NL5 uses 68,110,848 live bytes at 64K. Dense A completed 64K without OOM, peaking at 836,995,584 bytes. Its flash kernel avoids a quadratic score allocation. KV storage and the observed allocation curve grow approximately linearly with T, while attention work grows quadratically. The full-prefix reference, debug traces, CPU prompts and larger batches are excluded from the bounded batch-1 claim. The maximum recorded batched A allocation across the long evaluation was 1,643,903,488 bytes.

For batch-1 prefill plus decode, A-precast finished ahead of NL5-precast at 16K. NL5-precast finished ahead at 32K and 64K. At 64K the ratio of median times was 2.49× and the peak allocation ratio was 12.29×. Bare C was the fastest of the four at all three long horizons and retrieved zero exact answers.

### Batched dense evaluation

A-precast completed all long suites without an allocation or context failure. The timings below sum the six prediction loops for 384 prompts per seed, excluding prompt generation. Batch size decreases as the prompt grows. The peaks apply to these batched loops, separate from the batch-1 measurements above.

| T | Batch | Seconds · 24017 | Seconds · 24043 | Seconds · 24089 | Peak bytes | Peak MiB |
| --- | --- | --- | --- | --- | --- | --- |
| 16K | 8 | 11.258690 | 11.302299 | 11.317670 | 1631492608 | 1,555.9126 |
| 32K | 4 | 38.253351 | 38.166097 | 38.247120 | 1635572224 | 1,559.8032 |
| 64K | 2 | 141.227793 | 140.851274 | 141.253407 | 1643903488 | 1,567.7485 |

### Decision evidence

| T | Head | All prompt positions | Copy diffs | Action diffs | Event rows differing | Hidden hash rows differing | Online incl. drain | Online copy / action diffs | Drain-set bulk copy / action diffs |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 16K | nl5 | 18874368 | 0 | 0 | 0 | 0 | 295038 | 0 / 0 | 0 / 0 |
| 16K | cal | 18874368 | 0 | 0 | 0 | 0 | 295038 | 0 / 0 | 0 / 0 |
| 32K | nl5 | 37748736 | 0 | 0 | 0 | 0 | 589950 | 0 / 0 | 0 / 0 |
| 32K | cal | 37748736 | 0 | 0 | 0 | 0 | 589950 | 0 / 0 | 0 / 0 |
| 64K | nl5 | 75497472 | 0 | 0 | 0 | 0 | 1179774 | 0 / 0 | 0 / 0 |
| 64K | cal | 75497472 | 0 | 0 | 0 | 0 | 1179774 | 0 / 0 | 0 / 0 |

Every prompt position was compared with full-sequence C plus the unfused bulk parser and an independent FIFO replay. Sparse evidence stores every nonzero copy or action and a digest over the dense tape. Event comparison includes operands. The separate PyTorch Online loop used the first prompt per suite and seed, 18 prompts per length, each initialized once and followed by seven spaces to drain pending copies. It shared full-prefix hidden states with the fused and bulk readers. At 64K this checked 1,179,774 positions per head independently of the 75,497,472-position fused versus bulk comparison. This coverage concerns prompt decisions. Generated feedback was scored for retrieval. [Independent online checks](ONLINE.csv)

## 5. Resource and audit receipts

Every GPU worker ran serially through the pinned host guard under isolated Python, with offline data, expandable segments, a 10 GiB host preflight, idle GPU check and a 73% PyTorch allocator cap. The sampled board maximum includes runtime overhead and audit work and can miss brief spikes. Per-workload allocator peaks are separate. The final column comes from a fresh post-exit nvidia-smi query.

| Worker | Available GiB | Before MiB | Trace s | Board J | Sampled board max MiB | Live bytes at exit | After MiB |
| --- | --- | --- | --- | --- | --- | --- | --- |
| fit_all | 13.60 | 2 | 84.05 | 3,865.36 | 2,237.19 | 0 | 2 |
| validate_all | 14.13 | 2 | 21.57 | 1,350.94 | 1,245.19 | 0 | 2 |
| attention_all | 13.94 | 2 | 585.78 | 46,521.41 | 2,225.19 | 0 | 2 |
| streaming_all | 13.68 | 2 | 661.62 | 35,530.53 | 2,209.19 | 0 | 2 |
| retention_all | 13.65 | 2 | 254.21 | 15,421.31 | 4,671.19 | 0 | 2 |
| onlinecheck_all | 13.59 | 2 | 339.39 | 14,104.28 | 5,583.19 | 0 | 2 |
| serving_24017 | 13.13 | 2 | 178.28 | 9,513.01 | 5,081.19 | 0 | 2 |
| serving_24043 | 13.57 | 2 | 175.45 | 9,457.22 | 5,077.19 | 0 | 2 |
| serving_24089 | 14.23 | 2 | 166.45 | 9,210.09 | 5,077.19 | 0 | 2 |
| profileops_all | 13.69 | 2 | 30.65 | 1,682.13 | 5,023.19 | 0 | 2 |
| sensitivity_all | 13.64 | 2 | 18.86 | 1,297.97 | 953.19 | 0 | 2 |

Worker traces include setup, reference checks and warm-up within each sampling interval. The serving tables use only the active replay intervals. [Integrated board energy by worker](WORKER_ENERGY.csv)

The CPU audit regenerated input hashes, replayed pointers, queries, FIFO decisions and controls, checked parameter digests and guard chronology, and integrated raw power samples. It rejected **466,152/466,152** declared mutations (100.00%), with 0 survivors. This covers the listed faults. It cannot establish neural correctness or authenticate an unsigned measurement independently. PyTorch 2.15.0+cu132 and Triton 3.9.0 ran on a single device. Repeated timings share hardware and synthetic edit pairs share context.

The audit checks every shipped Python source for bare `assert` statements using the syntax tree and found zero. The three R4 modes are `-I -B`, `-I -O -B` and `-I -B -W error`. The launcher requires exit status zero, empty stderr and byte-identical stdout for each entry point. Collection uses the core verifier before publication. The full sealed pass also checks the inventory and regenerates both the report and SVG in memory against the same stdout digests.

| Stdlib entry point | Runs | Bytes/run | stderr bytes | Identical stdout SHA-256 |
| --- | --- | --- | --- | --- |
| mutate_astra38_gpu.py | 3 | 891 | 0 | `9a7262f03ae8c028a650007ed9a84e6a2dd6b48162cec92cb685c34c283107f5` |
| verify_astra38_gpu.py | 3 | 464 | 0 | `c93ec0c182c71cda674491194ad17d0852d3624a9b540519fb0e8f781575e7be` |

[Reproduction](REPRODUCE.md) · [worker receipts](WORKERS.csv) · [R4 modes](R4.json) · [mutation families](MUTATIONS.json) · [SHA-256 inventory](SHA256SUMS)
