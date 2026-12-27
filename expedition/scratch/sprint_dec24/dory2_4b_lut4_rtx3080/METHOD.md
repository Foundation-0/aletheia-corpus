# Dory 2.0 4B on one RTX 3080 Laptop GPU

The comparison changes the representation of the 231 mixer matrices. The three quantised models share the same group-64 W8 embedding and output head, copied byte for byte from Tier 2. Each retains the other 541 BF16 tensors from NVIDIA. The BF16 reference uses both original safetensors shards, including the two unquantised vocabulary matrices.

## Replay

Run `bash replay.sh` here on the original offline host with the two source checkpoints in place. It requires a new, empty destination. The GPU wrapper serialises workers and checks the CUDA allocator before exit and board memory afterwards. Each worker records the NVML time series, sampled using the Python bindings from the local package cache if the environment lacks them.

`analyse.py` only reads results. It recomputes the measurements from window totals and power samples, checks the release decision and writes the combined receipt. `diagnostics.json` contains every projection. `protection.json` records validation effects and activation statistics. The individual evaluation files preserve sums per window and state norms per batch.

## What transfers from Metal

The [Nanbeige study](https://github.com/Moissanite-Labs/quant/pull/226) timed a projection stream on Metal. Its LS3 step repeats least squares scale fitting and code reassignment three times at constant storage. Selective W8 is a separate Dory experiment. The original S63 scalar levels and the requested Gaussian Lloyd-Max levels differ, so the experiment measures both.

For a row split into groups of 64, multiply the columns by deterministic signs and apply the Sylvester Hadamard matrix divided by eight. The sign generator runs on CPU using seed `20261227 + 23 * layer + index`, with zero-based alphabetical projection order inside each physical layer. Store that seed in the configuration. The same column signs apply to every row.

`levels.py` solves the 16 centroid equations for a standard normal by alternating midpoint thresholds and conditional means. Round the resulting values to FP16. Initialise the scale to the group RMS, assign nearest levels, then divide the dot product of the group and its codes by the squared norm of the codes. Round the scale to FP16 at every iteration. Even indices occupy the low nibble.

Under the normalised transform the dot product is unchanged before rounding. The fused kernel multiplies activations by the signs, forms the first sum and difference in each lane, then performs five warp shuffles. It reads two codes per byte, rounds scaled levels to FP16 and accumulates in FP32. A single kernel writes the output. It never constructs a dense weight matrix for that GEMV.

Teacher forcing uses the inverse transform and BF16 linear algebra in all packed arms. The fallback uses PyTorch for the transform and recurrence. The GEMV can round differently because it moves the transform to the activation. `micro.json` compares real projection outputs with explicit FP32 reconstruction and records seven timings of 96 calls per shape after eight warmups. Times include the rotation on fused IH-4.

## Choosing the W8 projections

Replace one BF16 down projection at a time with its reconstructed Gaussian LUT4 equivalent. Measure the resulting full-vocabulary KL over 512 validation targets, including all four calls to a shared layer. Rank the 23 physical matrices and promote the first six to symmetric W8 with a group maximum divided by 127. No test token enters this ranking.

The secondary test reserves three of the six slots for shared layers. It takes the three highest validation effects in each of the shared and unshared sets. This comparison uses 16,384 test targets and does not enter release selection.

Weight kurtosis is the fourth central moment divided by the squared variance. SQNR is ten times the base-ten logarithm of squared signal norm divided by squared error norm. Each physical matrix has one vote. Statistics for the gated DeltaProduct layers include every mixer projection, with separate groups for keys, values and write gates.

## Evaluation units

Join all WikiText-2 raw test rows with two newlines and tokenise without automatic special tokens. Split the result into 512-target windows. Each input starts with token 1 and ends one position before its last target. Pad the final input on the right and discard padded positions. There is no state transfer between windows. Each pass uses 14 input layers, four traversals of 24 shared layers and 14 output layers.

Save the four BF16 states after the loop exit gate and the final normalised hidden state. Reapply the original BF16 head in 128-token tiles to obtain every reference logit, with the original shape and precision. Compute log softmax in FP32 over all 131,072 tokens. Accumulate the forward KL, target loss and argmax matches over all positions. Perplexity is the exponential of the pooled mean loss.

For each loop, divide the norm of the state error by the norm of the corresponding BF16 state. For each transition, measure the RMS of the state difference. The two successive ratios of these differences measure whether updates shrink. The loop conditioner changes with depth, so these ratios alone cannot establish a fixed-point property.

The auxiliary 16,384-target comparison measures the fraction of the KL gap closed as (raw KL minus candidate KL) divided by (raw KL minus IH-4 KL). Raw uses one-shot S63 scales, no rotation on down and unsigned H64 elsewhere. The signed S63 arm uses LS3 everywhere. The statistic combines those changes and is sensitive to a small denominator.

## Decode and power

BF16 looks up embedding rows on CPU and streams the up and down matrices at layers 1, 3, 6 and 8 for decode. Evaluation streams all input and output MLPs. The remaining weights stay on the GPU. Tier 2 uses its original decoder. The additional IH-4 control substitutes the neighbouring Gemma release's fused group-64 mixer GEMV, retaining the Dory embedding, head, recurrence and cache.

Each repeat starts with the same prompt and fresh per-loop cache. Exclude prefill and eight cached steps, then time 128 greedy steps with full vocabulary, finite checks and argmax, continuing through stop tokens. Median rates and energy quantities are computed separately. Memory and temperature are maxima. The four short raw completions and four templated requests stop at token 2 or 11, or at the stated token cap.

A second series rotates the order of all five decode paths. Each model runs once per round for three rounds with a fresh load. The receipt includes the percentage of elapsed time with some CPU contention from Linux pressure stall counters, including prefill and warmup. The first series determines the release decision.

NVML samples cover the entire GPU board, including idle draw. CPU and wall power are outside the measurement. Integration uses the trapezoid rule with interpolated endpoints. The polling rate can exceed the sensor refresh rate. The laptop power limit, thermal state and run order were uncontrolled.

Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Decision

The primary comparison and operational parity margins are recorded in `protocol.json`. A lower perplexity or KL qualifies if neither gets worse and top-1 agreement holds. The other route requires both faster decode and fewer joules per token, with at most 1% higher perplexity, 0.010 extra nat of KL per target and a one percentage point drop in agreement. These margins are judgement calls.

The paired intervals resample consecutive blocks of eight windows with replacement and recompute token-weighted statistics. The resampling unit keeps adjacent passages together within each block. A single model, corpus, diagonal seed schedule and laptop limit what the results can establish.
