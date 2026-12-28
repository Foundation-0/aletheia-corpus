# Measurements on SM 86

## Decisions

The first hybrid sweep failed. Both equalized variants lost KL to v4. The larger calibration fit improved the matched variant on a new slice. Its full 65-matrix counterpart missed v4 by six first choices, so it also failed the joint gate. On the dense diagnostic, equalization won KL but trailed NF4 by one first choice.

None of the live state policies met the threshold. Passing third-pass writes into fourth-pass state improved fixed-prefix agreement by one token. It left live agreement unchanged.

**Gate 3 PASS for fused batches of 2,048. FAIL at batch one and 512.** With zero flips across 6,144 paired predictions, adaptive inference delivered 1.313× to 1.319× speed and 1.313× to 1.322× tokens per joule over fixed four. Every easy example used two passes and every hard example used four. The single-query speedups were 1.210× to 1.215×.

On the synthetic test, all three adaptive models solved 1,024/1,024 hard cases at overall PPL near 1.0001. The shallow controls solved 52, 53 and 47 at PPL near 4.02. The larger batch was an engineering follow-up after earlier timing misses. This finding concerns aggregate throughput on independent programs. It does not establish a single-stream generation speedup of 1.25×.

## Reading the quantization tables

The hybrid model has 4,116,202,816 parameters. The dense model has 8,489,553,920. NF means group-64 NF4. The prefix `all` includes the 65-matrix inventory. The `alleq0` row uses the expanded layout with exponent zero. The unprefixed arms share the release pins. KL is forward divergence from the unscaled teacher in nats. Top 5 measures mean overlap. Set 5 requires all five choices. The lowest token index breaks ties.

T minimizes validation loss. FitPPL uses that fixed temperature. Each quality table shares one test slice. The four validation entries follow exponents 0, 0.25, 0.50 and 0.75. Strict wins count better 256-target windows. Joint compares each pair. It requires lower KL, higher Top 1, at least 99% of the named reference speed and no increase over the common baseline bit count.

BPW counts the full tensor payload, including the host embedding, uncompressed parameters, scales, per-matrix tables and half diagonals. It excludes container metadata, cache and activations.

The original hybrid file is 2,949,579,424 bytes. Its loader generates byte signs. Matching half diagonals makes the two kernels identical but adds one byte per diagonal entry relative to that loader. File size and runtime payload differ.

The original packed hybrid uses 40 of the listed matrices in its quantized path. The expanded layout packs 257 projections, including all 65. Its higher compression also changes which weights receive protection. This comparison does not isolate the effect of one gate. All rates are medians of five interleaved 64-token greedy decodes at batch one.

TABLE0

TABLE1

TABLE2

The matched follow-up ran at COMMON_RATIO× the common v4 speed, NATIVE_RATIO× the original loader speed and NF_RATIO× the NF4 speed. The fresh test and the original slice differ in difficulty. Only compare rows on the same slice. The return to the first slice is exploratory. The fitted exponent and temperature stayed locked.

TABLE3

The three live counts each have denominator 128. Live, exits and fixed-prefix replay cover 384 positions. ExitErrors counts replay mistakes on tokens that exited. Text compares 512 forced positions with independent state histories. The live gate requires at least 345 matches and a speed ratio above one. Each speed and efficiency is the median of three prompt runs.

The gate uses a pass-three margin above 2.8125. The short bridge matched 356 of 512 isolated text predictions. The original bridge matched 348. Live execution paid for a speculative readout and a second tail pass on the short path. Eight of its 16 replay mistakes occurred on exits. All four transfer errors occurred on full steps. Small changes can alter every following generated input.

Each intervention replaces just the named fourth-pass state after a repaired update. Freeze retains old values. Short uses the feedforward-free update. Transfer uses third-pass writes. The read intervention changes only the emitted bridge. Both the exit and following full-step columns cover 64 positions. These comparisons include history and interaction effects. They do not add linearly.

TABLE4

Batch tables report throughput on independent queries. HardMatch counts agreement with the four-pass predictions on 1,024 hard cases. The largest batch also fuses the gate reduction. All timing comparisons keep batch size fixed.

Each seed uses the same 40,960 training programs and 163,840 state targets per arm. S trains at two passes. A and B train at four. Both B policies use identical weights. Depth 2 for A and B is a diagnostic. The hard results there show that subsequent computation matters. Accuracy concerns the final symbol only. These are synthetic conditional predictions, with no claim about natural text generation.

Depth passes when both B ratios stay within 1.05 and the A ratio exceeds one. A loses less than 0.06% in PPL and retains perfect accuracy. That directional difference gives little evidence of a practical depth advantage. Speed and efficiency divide adaptive medians by fixed B medians. Timing requires both ratios to reach 1.25 with at most 0.5% changes and fewer passes on easy examples.

TABLE5

Stage totals include setup and cleanup. Units count scored or generated positions plus supervised training targets where applicable. They exclude warmups. These energy averages combine unlike work. Use timed intervals for throughput and efficiency claims. Gap gives the longest spacing between samples in milliseconds. The sampler targets 100 Hz. Board readings can repeat and setup pauses can interrupt sampling.

The first bridge stage includes an exploratory intervention pass that advanced unselected state twice. Its intervention rows were discarded. The isolate stage snapshots every slot and supplies the reported interventions. Live, fixed-prefix and text measurements preceded that code.

An experimental conditional graph crashed during driver instantiation before any timed prediction. The attempt row covers the 869 recorded samples recovered from the process dump. Its units cover completed training and evaluation. The allocator check never ran. The board returned to 2 MiB. This attempt contributes no performance result.
