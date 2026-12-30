# ASTRA-36-GPU · One CUDA kernel for NL5

**Serving won 15/15 seed × batch comparisons.** At B=1 the fused reader reached **3,905.9 tok/s**, 2.58× the contemporaneous unfused implementation, at 84.19 tok/J. **Calibration missed the archived retention gate.** It eliminated all 106 observed 32K evictions, but the 8K passive cell finished two answers below threshold. Keep the original head for the gate-qualified configuration.

| Test | NL5 | NL5-cal | LF |
| --- | --- | --- | --- |
| G1 · independent fresh training | PASS | PASS | PASS |
| G2 · 4K/8K | PASS · 10/10 | **FAIL** · 9/10 | **FAIL** · 3/10 |
| G2 · 2K/4K | 10/10 | 10/10 | 2/10 |
| G3 · NLL, overrides, phase | PASS | PASS | PASS |
| G4 · B ≥ 8 and all decision checks | PASS | PASS | PASS |
| G4-Fused · all B | PASS · 15/15 | PASS · 15/15 | PASS · 15/15 |
| G5 · original controls | PASS · 22/22 | PASS · 22/22 | **FAIL** · 14/22 |
| G6 · evidence audit | PASS | PASS | PASS |
| 16,384 bytes · four-hop reader | 1,093/1,152 (94.88%) | 1,115/1,152 (96.79%) | 736/1,152 (63.89%) |
| 32,768 bytes · four-hop reader | 1,058/1,152 (91.84%) | 1,104/1,152 (95.83%) | 771/1,152 (66.93%) |
| WikiText writes / queries | 664 / 61 | 1 / 0 | 0 / 0 |

NL5 uses the three original FP32 heads. NL5-cal is the exploratory prose calibration. LF is the first calibration with a newline separator. All use 19,689 FP32 parameters (78,756 bytes) external to the 2,240,256-parameter C. Frozen core parameter change and added core weight storage were both zero. Seeds were 24017, 24043 and 24089. The long tests are descriptive.

## Captured serving

| B | Arm | tok/s | Peak MiB | Mean W | Wh | tok/J | µs/step | Δ µs vs C | × unfused | Wins vs A |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | A | 2,689.5 | 44.13 | 65.38 | 0.054884 | 41.14 | 371.82 | 123.06 | — | — |
| 1 | C | 4,020.0 | 12.10 | 46.12 | 0.038547 | 87.17 | 248.76 | 0.00 | — | 3/3 |
| 1 | NL5 unfused | 1,512.6 | 19.30 | 41.57 | 0.035175 | 36.39 | 661.10 | 412.34 | — | 0/3 |
| 1 | NL5 fused | 3,905.9 | 12.35 | 46.40 | 0.038750 | 84.19 | 256.02 | 7.27 | 2.582 | 3/3 |
| 1 | NL5-cal | 3,906.5 | 12.35 | 46.72 | 0.039120 | 83.62 | 255.98 | 7.23 | 2.583 | 3/3 |
| 1 | LF | 3,904.7 | 12.35 | 46.54 | 0.038881 | 83.90 | 256.10 | 7.34 | 2.581 | 3/3 |
| 8 | A | 7,311.6 | 269.46 | 79.29 | 0.067090 | 92.22 | 1,094.15 | 788.61 | — | — |
| 8 | C | 26,183.1 | 13.16 | 45.41 | 0.038113 | 576.54 | 305.54 | 0.00 | — | 3/3 |
| 8 | NL5 unfused | 10,451.9 | 22.70 | 43.36 | 0.036289 | 241.03 | 765.41 | 459.87 | — | 3/3 |
| 8 | NL5 fused | 25,418.0 | 13.85 | 44.99 | 0.037637 | 564.93 | 314.74 | 9.20 | 2.432 | 3/3 |
| 8 | NL5-cal | 25,375.8 | 13.85 | 45.10 | 0.037787 | 562.69 | 315.26 | 9.72 | 2.428 | 3/3 |
| 8 | LF | 25,422.8 | 13.85 | 44.81 | 0.037477 | 567.34 | 314.68 | 9.14 | 2.432 | 3/3 |
| 32 | A | 5,519.6 | 1,041.99 | 79.85 | 0.074072 | 69.12 | 5,797.49 | 5,491.48 | — | — |
| 32 | C | 104,571.6 | 16.80 | 50.34 | 0.042176 | 2,077.24 | 306.01 | 0.00 | — | 3/3 |
| 32 | NL5 unfused | 36,629.2 | 35.93 | 51.66 | 0.043326 | 709.05 | 873.62 | 567.61 | — | 3/3 |
| 32 | NL5 fused | 101,519.1 | 19.01 | 49.53 | 0.041491 | 2,049.82 | 315.21 | 9.20 | 2.772 | 3/3 |
| 32 | NL5-cal | 101,593.3 | 19.01 | 49.88 | 0.041753 | 2,036.95 | 314.98 | 8.97 | 2.774 | 3/3 |
| 32 | LF | 101,465.5 | 19.01 | 49.50 | 0.041488 | 2,049.96 | 315.38 | 9.37 | 2.770 | 3/3 |
| 64 | A | 5,604.9 | 2,072.04 | 79.96 | 0.073038 | 70.10 | 11,418.54 | 11,099.43 | — | — |
| 64 | C | 200,558.6 | 21.66 | 55.65 | 0.046728 | 3,603.64 | 319.11 | 0.00 | — | 3/3 |
| 64 | NL5 unfused | 63,396.4 | 61.17 | 60.24 | 0.050271 | 1,052.42 | 1,009.52 | 690.41 | — | 3/3 |
| 64 | NL5 fused | 192,837.8 | 25.90 | 55.72 | 0.046683 | 3,460.89 | 331.89 | 12.78 | 3.042 | 3/3 |
| 64 | NL5-cal | 192,960.7 | 25.90 | 55.81 | 0.046732 | 3,457.29 | 331.67 | 12.57 | 3.044 | 3/3 |
| 64 | LF | 192,673.3 | 25.90 | 55.53 | 0.046564 | 3,469.72 | 332.17 | 13.06 | 3.039 | 3/3 |
| 128 | A | 5,942.0 | 4,132.27 | 79.71 | 0.091581 | 74.54 | 21,541.61 | 21,153.79 | — | — |
| 128 | C | 330,047.3 | 31.52 | 61.12 | 0.051202 | 5,399.75 | 387.82 | 0.00 | — | 3/3 |
| 128 | NL5 unfused | 96,994.1 | 111.70 | 70.25 | 0.059336 | 1,380.61 | 1,319.67 | 931.84 | — | 3/3 |
| 128 | NL5 fused | 317,083.1 | 39.83 | 61.79 | 0.051882 | 5,131.63 | 403.68 | 15.86 | 3.269 | 3/3 |
| 128 | NL5-cal | 317,438.5 | 39.83 | 60.94 | 0.051109 | 5,209.30 | 403.23 | 15.40 | 3.273 | 3/3 |
| 128 | LF | 317,276.0 | 39.83 | 61.41 | 0.051529 | 5,166.78 | 403.43 | 15.61 | 3.271 | 3/3 |

[Seed-level integer timings and energy](SERVING.csv) · [Pooled precision](POOLED.csv) · [Relative throughput and efficiency](SERVING_NL5.svg)

The table compares against the same-run unfused implementation. Against the archived ASTRA-34 rates, the five speedups in ascending batch order were 2.652×, 2.447×, 2.788×, 3.075×, 3.292×.

Each of the 90 cells replayed 32 greedy steps over actual interleaved 8,192-byte prompts in one CUDA graph. Prefill, reset and the ≥1.1 s warm-up were outside timing. Each arm ran for ≥1 s of synchronized active intervals. Rotated order, one RTX 3080 Laptop 8 GiB, TF32 off, BF16 reduced-precision reduction off and two 64-row QKV projections only at 128 × 1 applied to every arm. Unmodified A and C share the capture policy. The graph itself has no host decisions or device synchronizations. CPU bulk priming and verification run outside it.

Rates use pooled counts, elapsed time and joules. Peak is the maximum live PyTorch allocation from capture through replay, including reset snapshots. Wh sums measured active intervals across seeds. NVML board power uses interval endpoints and interior polls at about 5 ms with trapezoidal integration and no idle subtraction. Strict wins require all three inequalities within each seed. [Whole metered workers](WORKER_ENERGY.csv) include startup of the workload and diagnostics. Power sampling, clocks and execution order can move small differences, including negative overhead estimates. Equal parameter counts do not guarantee identical timings.

### Decision parity

| Fused head | Greedy | Copy | Action | Online bytes | Initial spans | Probes | Shared rows |
| --- | --- | --- | --- | --- | --- | --- | --- |
| NL5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| NL5-cal | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| LF | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

Each head covers 22,368 positions per greedy, copy and action channel, 699 initial spans, 7,680 two-channel probe positions and 315 shared rows across adjacent batch sizes. The comparison uses an independent bulk pass with each stream’s first 31 generated bytes, eager online routing, graph warm replay and final replay. Original online outputs also match archived ASTRA-34 tapes. Maximum absolute dense online/bulk logit difference was 0.0625. This is exact decision parity on the measured streams. FP32 dot-product association differs, so arbitrary inputs and intermediate tensors have no bitwise guarantee. [Parity](PARITY.csv) · [Probes](PROBES.csv)

### Kernel and dense path

One 256-thread block owns each sequence. [nl5.cu](nl5.cu) updates a seven-state ring plus current state and accumulates up to seven letters with weights 3,1,1,1,1,1,1. It keeps the latest 24 word starts, clips to 96 bytes at commit and executes the learned projection, local and contrast layers, role pairing and event head only at nonempty clause terminators. The block applies FIFO writes, reverse-order relation traversal and pending copy scores. [fused.py](fused.py) bridges priming and replay. Packing the router for CUDA duplicates 78,756 bytes while the PyTorch head remains resident. This cost is included in the peak. Name and sentence inventories stay in generation, training or scoring.

CUPTI counted 143 → 437 → 144 device operations for C → unfused → fused at B=1 and 167 → 459 → 168 at B=128. The fused kernel alone averaged 4.868 / 101.846 µs on a letter / query terminator at B=1 and 7.344 / 159.231 µs at B=128. These are instrumented microprofiles of eight single-byte replays, separate from end-to-end measurements. [Ordered device timings](DEVICE_OPS.csv) · [Eager ATen attribution](ATEN.csv) · [Profile](PROFILE.csv)

Graph replay already removes Python dispatch. A separate [projection diagnostic](PRECAST.csv) cached BF16 copies of frozen affine operands, leaving scan and FFN arithmetic intact. Hidden outputs, logits and final rings were byte-identical in all six comparisons. Median GPU event time per step was B=1 246.2 → 183.8 µs · B=128 384.6 → 312.1 µs. This diagnostic uses fixed order and 16 graph replays per case. It costs 4,340,224 additional bytes. No serving arm used it.

## 16K and 32K stress

Each task has 192 prompts per length, 32 matched pairs per seed. A single equal-length edit changes the decisive destination. The 64 fresh alphabetic names are absent as words in all three WikiText splits and disjoint from earlier entity inventories. Each prompt has 16 facts, an initial fact at byte index 191, held-out phrasings and normalized test-split filler. Accuracy uses the target-length prefix of seven feedback bytes. A and C scored zero. Prompt SHA-256 was `190793c039ea69ad91ffa72756b0d5c45aef623387f90c43f6be3216a0aa68de`.

**The stock reader rejects four relations.** Its unchanged scores including that failure were 926/1,152 (80.38%) and 895/1,152 (77.69%) for NL5, 931/1,152 (80.82%) and 918/1,152 (79.69%) for NL5-cal. The table allows four relations for all heads. This changes only the legal count and traversal limit. Both versions share the original 96-byte scope, the same predicted roles, 32 slots and weights. Stock four-hop accuracy was 0/192 per length. No four-hop positives were fitted. An additional [streaming check](STREAMING.csv) starts with empty state on the first example of every cell, feeds dense hidden states byte by byte and observes 0 copy and 0 action differences across 2,654,964 positions.

| Bytes | Task | NL5 hits | Cal hits | LF hits | Filler writes NL5 → cal | NL5 evictions | FIFO misses | Recovered by cal |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 16,384 | one | 190 | 191 | 157 | 908 → 2 | 0 | 0 | 0 |
| 16,384 | two | 185 | 192 | 127 | 1003 → 4 | 0 | 0 | 0 |
| 16,384 | three | 182 | 181 | 103 | 1023 → 4 | 0 | 0 | 0 |
| 16,384 | four | 167 | 184 | 94 | 1010 → 2 | 0 | 0 | 0 |
| 16,384 | overwrite | 189 | 192 | 161 | 974 → 4 | 0 | 0 | 0 |
| 16,384 | passive | 180 | 175 | 94 | 968 → 2 | 0 | 0 | 0 |
| 32,768 | one | 181 | 190 | 160 | 2205 → 4 | 14 | 8 | 7 |
| 32,768 | two | 182 | 191 | 139 | 2216 → 10 | 16 | 6 | 6 |
| 32,768 | three | 180 | 189 | 122 | 2022 → 6 | 14 | 6 | 6 |
| 32,768 | four | 163 | 186 | 96 | 2214 → 10 | 28 | 12 | 12 |
| 32,768 | overwrite | 184 | 188 | 153 | 2174 → 14 | 10 | 2 | 2 |
| 32,768 | passive | 168 | 160 | 101 | 2130 → 4 | 24 | 14 | 12 |

At 16K, NL5-cal cut filler writes from 5,886 to 18 and gained 47 answers while losing 25. Neither reader evicted a key. At 32K, writes fell from 12,961 to 48. NL5 evicted 106 keys in 50 prompts. We attribute a miss to FIFO pressure only if two replays both restore the target, one with unlimited capacity and the other suppressing only filler writes. Both preserve detector errors on facts. Of 48 such misses, NL5-cal recovered 45. It gained 81 answers and lost 35 overall. Calibration also changes detection, so the 46-answer net gain cannot all be attributed to eviction prevention. LF made 2 and 0 filler writes, with no evictions. [Task counts](LONG.csv) · [Seed counts](LONG_SEEDS.csv)

**B=1 latency in ms / live peak MiB** includes bulk prefill and seven feedback bytes. Values are medians of three seed medians, each from five synchronized runs, with the largest peak. A fit both lengths after extending its 8,224-position RoPE buffer with the original formula and verifying the entire overlap. No OOM occurred. [Timing records](LONG_TIMING.csv)

| Bytes | A | C | NL5 | NL5-cal | LF |
| --- | --- | --- | --- | --- | --- |
| 16,384 | 39.183 / 208.96 | 24.098 / 178.72 | 27.092 / 178.80 | 28.083 / 178.80 | 25.012 / 178.80 |
| 32,768 | 106.708 / 401.33 | 35.988 / 346.85 | 39.156 / 346.92 | 40.625 / 346.92 | 38.228 / 346.92 |

## Retention and calibration

| Head | Wiki writes | Queries | Bytes overridden | Δ NLL | 4K/8K hits | Off-gold writes | Exact facts | 2K/4K hits |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| NL5 | 664 | 61 | 0 | 0.000000000 | 7,573/7,680 (98.61%) | 12,654 | 121,942 | 7,581/7,680 (98.71%) |
| NL5-cal | 1 | 0 | 0 | 0.000000000 | 7,479/7,680 (97.38%) | 38 | 121,413 | 7,491/7,680 (97.54%) |
| LF | 0 | 0 | 0 | 0.000000000 | 6,293/7,680 (81.94%) | 4 | 109,949 | 6,228/7,680 (81.09%) |

The 1,572,864 sampled WikiText test positions use the original 64 × 8,192 windows per seed. Each head preserved exactly 768/768 phase rollouts, with A at 0/768. Until a first error every phase byte is below 32 and cannot form an alphabetic operand, so both calibrations share C’s verified trajectory. [Per-seed WikiText](WIKI.csv)

**Original → NL5-cal hits out of 768.** The archived 4K/8K prompt SHA-256 is `21ff36974fc98b48f4dd40bc29849bc2935d48d8cb90013c4b001a0c653a5bb1`. The shared 4K cells are counted once per grid. All three heads passed all 360 distinct causal cuts apiece. The original head passed 22/22 ablations on both grids. NL5-cal also passed both control grids. The 8K passive result of 690/768 fails the minimum 692 even though the pooled percentage exceeds 90%. [Cell counts and all controls](ARCHIVE.csv) · [Cuts](CAUSAL.csv) · [Full decisions](DECISIONS.json)

| Bytes | One | Two | Three | Overwrite | Passive |
| --- | --- | --- | --- | --- | --- |
| 2048 | 760 → 766 | 757 → 760 | 758 → 760 | 765 → 766 | 757 → 698 |
| 4096 | 764 → 762 | 760 → 764 | 744 → 759 | 764 → 763 | 752 → 693 |
| 8192 | 763 → 766 | 758 → 762 | 749 → 755 | 762 → 765 | 757 → 690 |

The original head was tested at long range before refitting. LF placed raw train fragments and a newline before synthetic clauses. Its poor long result exposed a possible separator shortcut. The [follow-up recipe](CALIBRATION.md) replaced fragments with ordinary train sentences and diversified names on half the episodes using title-case train words. This bundled change cannot isolate the effect of negative examples. The follow-up is exploratory because LF long results were already known. Both started from the same archived head per seed and used 1,024 FP32 AdamW updates, each with 96 positive and 32 negative clauses. Only the last iterate was scored. Both use no-action labels and other roles for WikiText negatives. No validation or test bytes entered either fit. Distinct SHA-256 pins establish split identity. Common phrases can recur across splits. [Fit provenance](CALIBRATION.csv)

- train `2e07fe932e1b0d9384b9bb821c9ad5567cdb89b62399b8f55415b0d82c6a15a7`
- validation `93abc2e0cd803097893a176fd0de13e75c77a1414c5e64af7bbcf705068938c5`
- test `430983e5a711fbc4c6576edffecacf47ff23d58f62f3923d2386d798e0a794c9`

## Training and audit

Fresh selective training beat A in all three seeds under the original time, peak and energy inequalities. All 384 losses and all three final digests matched ordinary C exactly. These fresh models were isolated from the frozen evaluation cores. [Training](TRAIN.csv) · [Parity](TRAIN_CHECK.csv)

**375,337/375,337 faults rejected**, 0 survivors. The [mutation summary](MUTATIONS.json) enumerates one corruption per tested byte field, probe field, target and paired loss, plus detector, causal, split, weight and meter faults. This covers the declared mutation families. It cannot prove absence of implementation defects.

| Tool | Modes | Stdout bytes | Stderr bytes | Stdout SHA-256 |
| --- | --- | --- | --- | --- |
| mutate_astra36_gpu | 3 | 735 | 0 | `6b013541ae478f92265675ac05c09abf4074921e07d4dc22a42265b51357f188` |
| verify_astra36_gpu | 3 | 693 | 0 | `44c8beed491c73fa46fa6ef7823a7d801eaa9aff7bba95b21b645a2b15c39b28` |

The CPU audit regenerates prompt and training bytes, checks weight arrays, recomputes decisions and power integrals, and inspects each worker’s teardown. It does not independently perform neural inference. An initial scope check rejected a long question before completion. The [pilot](raw/pilot/experiment_base.log) is retained. The final generator includes these questions and leaves clipping to the reader. A separate [diagnostic pilot](raw/pilot/precast_check.log) stopped on a B=1 input slice error before timing. Both pilots released all allocations. All 18 completed workers ended at zero live allocations and ≤2 MiB post-process. [Reproduction](REPRODUCE.md) · [Workers](WORKERS.csv) · [Seal](SHA256SUMS)
