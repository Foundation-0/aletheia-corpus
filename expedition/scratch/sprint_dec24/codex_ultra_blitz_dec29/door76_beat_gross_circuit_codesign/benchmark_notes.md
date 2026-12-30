# Circuit-level memory experiment

[Registered protocol](bench/protocol.md) · [All measurements and intervals](results/bench/memory.csv) · [Gross pair counts](results/bench/paired.csv) · [180-qubit pair counts](results/bench/paired180.csv) · [Per-shot bitmaps](results/bench/outcomes.csv)

## Design and scope

Nine circuits, three durations and four physical fault probabilities give 108 cells of 131,072 shots each, totaling 14,155,776 simulated memory blocks. The three primary circuits are the Gross control and the relaxed schedules for [[132,2,14]] and [[144,18,10]]. The six secondary comparisons apply the same sampling and decoding rules. The local digest records the protocol fixed before sampling. The identities of the secondary circuits were added as hardware candidates became available. This is a local commitment without an external timestamp.

One and three noisy cycles give matched numbers of extractions. Circuit depth affects elapsed ticks and the number of idle locations. The final duration uses each code's own **data distance** d, so it compares different storage times across codes. All rates refer to an entire memory block over the indicated duration with a perfect closing syndrome. The simulation includes idles, faulty check preparation and readout, and depolarizing CNOT faults. It omits transport, leakage and crosstalk. A Monte Carlo outcome is specific to the noise model and decoder.

![Registered block and equivalent logical outcomes](results/bench/memory.svg)

## Decoder and time boundaries

A fault in cycle t causes a noisy readout change m that cycle and a persistent data syndrome s. Each following fault-free check extraction reads s, by schedule validity. The successive readout differences therefore contain m at t and m XOR s at t+1, including the perfect boundary when t is last. The simulator shifts these two slices and XORs them into the complete detector history. It reduces the final data modulo the same-type stabilizer row span. This linear construction covers simultaneous errors and repeated cycles without physical corrections between rounds.

Each sector uses the whole detector history in one BP+OSD solve. Equivalent detector columns are merged only after checking equal reduced data. If a column occurs with local probability aᵢ at independent site i, its odd-parity probability is (1 − ∏ᵢ(1 − 2aᵢ))/2. Exclusive local alternatives are added before the product. Other variables can share a site and the two sectors share the sampled Pauli errors. The decoder uses independent column priors within one sector at a time. A block failure is the union of residual X and Z failures.

The C++17 implementation extends the earlier single-cycle frame propagation to a merged space-time detector graph with batch integer min-sum updates. Its scalar fallback follows the same tie order. Each call checks the worst-case belief bound for signed 16-bit lanes. The prior calculation in the sampler uses real logarithms. The independent checker certifies every rounded prior using rational intervals for the logarithm. It reduces the odds to a power of two times a mantissa in [1,2), then bounds the positive remainder of the inverse hyperbolic tangent series.

## Uncertainty

The pointwise 95% Wilson score limits in the CSV use z = 1.959963984540054. A zero count gives the interval [0, 0.00002930715] to the precision shown. At such a cell a zero estimate gives no finite improvement factor. The equivalent logical rate g(f) = 1 − (1 − f)^(1/k) and the transformed limits normalize block failure f by the number k of encoded qubits. They do not estimate a particular logical observable. The limits have no adjustment for simultaneous comparisons. Entries sharing the same n, k, depth and number of cycles share a random stream, which pairs the two Gross schedules at each matching point and also pairs the two [[180,12,12]] candidates. This pairing is by shot index and seed. Gate identities can change under rescheduling.

## Observations

A denotes `180-12-12` and B denotes `180-12-12-b`. The files with paired outcomes put the control first and the rescheduled Gross circuit second for the 144-qubit pair, and A first and B second for the 180-qubit pair. Each count in the two exclusive columns records failure of just one member.

The four count columns give joint X-or-Z block failures out of 131,072. The last two columns are point estimates **per million blocks** and **per million equivalent logicals** at p = 0.005 with 95% limits. The linked CSV retains full precision and all four probability points.

| Circuit | Cycles | .001 | .002 | .003 | .005 | Block per million | Equivalent per million |
|---|---:|---:|---:|---:|---:|---:|---:|
| Gross control | 1 | 0 | 0 | 6 | 94 | 717.2 [586.1, 877.5] | 59.78 [48.86, 73.15] |
| Gross rescheduled | 1 | 0 | 0 | 4 | 124 | 946.0 [793.6, 1 128] | 78.87 [66.16, 94.03] |
| [[126,12,10]] | 1 | 0 | 0 | 8 | 157 | 1 198 [1 025, 1 400] | 99.87 [85.42, 116.8] |
| [[132,2,14]] | 1 | 0 | 0 | 0 | 4 | 30.52 [11.87, 78.47] | 15.26 [5.934, 39.24] |
| [[144,18,10]] | 1 | 0 | 16 | 85 | 861 | 6 569 [6 146, 7 021] | 366.1 [342.4, 391.4] |
| [[154,6,11]] | 1 | 0 | 1 | 0 | 25 | 190.7 [129.2, 281.6] | 31.79 [21.53, 46.93] |
| [[180,12,12]] A | 1 | 0 | 0 | 2 | 78 | 595.1 [476.9, 742.6] | 49.60 [39.75, 61.90] |
| [[180,12,12]] B | 1 | 0 | 1 | 2 | 59 | 450.1 [349.0, 580.5] | 37.52 [29.09, 48.39] |
| [[180,4,14]] | 1 | 0 | 0 | 0 | 0 | 0 [0, 29.31] | 0 [0, 7.327] |
| Gross control | 3 | 0 | 18 | 270 | 7074 | 53 970 [52 760, 55 207] | 4 613 [4 507, 4 721] |
| Gross rescheduled | 3 | 1 | 20 | 270 | 7954 | 60 684 [59 405, 61 990] | 5 203 [5 091, 5 319] |
| [[126,12,10]] | 3 | 0 | 21 | 402 | 10512 | 80 200 [78 742, 81 683] | 6 942 [6 811, 7 076] |
| [[132,2,14]] | 3 | 0 | 2 | 24 | 1023 | 7 805 [7 343, 8 296] | 3 910 [3 678, 4 157] |
| [[144,18,10]] | 3 | 7 | 292 | 2681 | 32293 | 246 376 [244 051, 248 716] | 15 592 [15 423, 15 762] |
| [[154,6,11]] | 3 | 0 | 2 | 92 | 2725 | 20 790 [20 032, 21 577] | 3 495 [3 367, 3 629] |
| [[180,12,12]] A | 3 | 0 | 17 | 186 | 6522 | 49 759 [48 595, 50 949] | 4 244 [4 143, 4 348] |
| [[180,12,12]] B | 3 | 0 | 7 | 123 | 5721 | 43 648 [42 555, 44 767] | 3 712 [3 617, 3 809] |
| [[180,4,14]] | 3 | 0 | 0 | 1 | 279 | 2 129 [1 893, 2 393] | 532.6 [473.7, 598.8] |
| Gross control | 12 | 1 | 140 | 2301 | 56007 | 427 299 [424 624, 429 980] | 45 387 [45 016, 45 760] |
| Gross rescheduled | 12 | 2 | 164 | 2551 | 61010 | 465 469 [462 770, 468 171] | 50 858 [50 460, 51 259] |
| [[126,12,10]] | 10 | 3 | 188 | 3091 | 63307 | 482 994 [480 289, 485 700] | 53 491 [53 080, 53 905] |
| [[132,2,14]] | 14 | 0 | 13 | 438 | 18203 | 138 878 [137 016, 140 761] | 72 033 [71 031, 73 048] |
| [[144,18,10]] | 10 | 50 | 2132 | 19626 | 113567 | 866 447 [864 595, 868 278] | 105 820 [105 135, 106 505] |
| [[154,6,11]] | 11 | 0 | 54 | 945 | 28123 | 214 561 [212 347, 216 792] | 39 453 [39 002, 39 908] |
| [[180,12,12]] A | 12 | 1 | 117 | 1997 | 59164 | 451 385 [448 693, 454 081] | 48 799 [48 411, 49 189] |
| [[180,12,12]] B | 12 | 0 | 67 | 1449 | 55458 | 423 111 [420 439, 425 788] | 44 807 [44 439, 45 177] |
| [[180,4,14]] | 14 | 0 | 3 | 99 | 8019 | 61 180 [59 895, 62 490] | 15 659 [15 322, 16 003] |

### Reading the comparisons

![Matched durations for Gross and candidate B](results/bench/head_to_head.svg)

* **Largest three-cycle improvement.** At p = 0.005, [[180,4,14]] recorded 279 failures against 7,074 for the control. The control's block estimate is 25.35 times as high and its equivalent logical estimate is 8.66 times as high. The four-logical circuit uses more data qubits. Its single-cycle zero count bounds the failure rate without identifying the gain factor.
* **Twelve logicals and circuit distance twelve.** Candidate B has 59 against 94 failures at one cycle and 5,721 against 7,074 at three cycles at p = 0.005. The corresponding control-to-B equivalent logical ratios are 1.59 and 1.24. At three cycles and p = 0.003, the counts are 123 against 270. For twelve cycles, B gives 67 against 140 at p = 0.002 and 1,449 against 2,301 at p = 0.003. At p = 0.005 the twelve-cycle gap narrows to 55,458 against 56,007, with overlapping pointwise intervals. At one cycle and p = 0.002, B has one failure while the control has zero. There is no strict observed advantage at every point.
* **Other twelve-logical circuits.** Candidate A has 78 against 94 failures at one cycle, with overlapping pointwise intervals. Its three-cycle count of 6,522 against 7,074 gives a smaller equivalent rate at p = 0.005. Both codes store for twelve cycles in their long runs. There the result reverses at the same p, with 59,164 against 56,007 failures. At p = 0.003 the twelve-cycle counts are 1,997 against 2,301. [[126,12,10]] costs fewer qubits but has 10,512 failures at three cycles and p = 0.005.
* **Lower check weight.** [[154,6,11]] has 25 single-cycle and 2,725 three-cycle failures at p = 0.005. Its equivalent logical estimates are lower than the control at those durations. For [[132,2,14]] the control-to-candidate ratios at one cycle are 23.5 for blocks and 3.92 for equivalent logicals. At three cycles they are 6.91 and 1.18. The equivalent rate of [[132,2,14]] at fourteen cycles exceeds the control at twelve cycles, despite fewer block failures.
* **Higher rate.** [[144,18,10]] incurs 32,293 three-cycle failures at p = 0.005, with a higher equivalent logical rate than the control. Extra payload and fewer ancillas alone do not guarantee better decoded performance.
* **Same matrices, different schedule.** At p = 0.005, rescheduling Gross from circuit distance ten to eleven increases the observed counts from 94 to 124, 7,074 to 7,954 and 56,007 to 61,010 at one, three and twelve cycles. An increase in minimum fault weight alone does not predict a decrease in finite-noise decoded failure.

At p = 0.005 and three cycles, the two Gross schedules fail together on 2,078 paired shots. Another 4,996 fail only on the control and 5,876 only on the rescheduled circuit. Candidates A and B fail together on 1,425 shots, with 5,097 failures exclusive to A and 4,296 exclusive to B. These paired counts use the registered common seeds within each pair. The comparisons of B against Gross use different seeds.

## Reproduction and audit

Run [the sampling driver](bench/run.py) from this project with no options to sample every cell. It compiles [the simulator](bench/memory.cpp) into temporary local storage and refuses to overwrite a conflicting record. The option `--scalar` disables vector batches. Run the driver with `--replay` to recompute the entire registered study and compare every receipt byte for byte. The replay adds one write-only status byte per shot to a temporary copy of the sampler. Its four bits encode X and Z failures followed by X and Z fallback flags. The original source digest and the canonical ordered circuit input digest are checked for every cell. The reported run used multiple batches. After interruptions, the affected sampling cell and replay jobs restarted from their original seeds. Only complete cells contribute to the tables. Run [the presentation generator](bench/present.py) after replay to regenerate the summary, paired tables and both figures.

[The independent checker](bench/check.py) reconstructs the reverse transfer of each site, the stabilizer quotient, all prior tables, every outcome count and the paired differences. Hexadecimal output bits in each trace field are little endian by byte. A decimal number enclosed in braces expands to that many zero hex digits. The checker verifies the first two shots in each cell from a separately implemented random stream. It also verifies the first nonzero instance of every failure and fallback category from the recorded fault lists. It reruns the integer decoder on all these diagnostic traces with the opposite elimination pivot direction. The CSV endpoints must bracket the Wilson score roots and the inverse-normalized roots within half a unit in the final printed decimal. The independent diagnostic replay covers 501 selected two-sector trajectories. A separate implementation check compared the first 64 shots at p = 0.005 under the scalar and batched builds for the Gross control at one cycle, candidate B at three cycles, and [[180,4,14]], [[132,2,14]] and [[126,12,10]] at their respective d cycles. All five raw receipts matched byte for byte. Full simulation replay uses the original C++17 algorithm and exact byte comparison.
