# When does a correction carry over?

A correction can fit the error in one set of predictions and fail on another. We measured that gap after all 52 layers of Dory-2.0-4B, across positions in the last attention cache of Qwen2.5-0.5B and across passes of a pointer reader. [Results](RESULTS.md) gives the paired comparisons and decisions.

## Check the records

Run `./reproduce_cpu.sh` in this directory. It checks the file list and checksums, hides the device and compares three isolated executions, including optimisation and warnings as errors. It needs a standard interpreter from version 3.12 onward and a shell with arrays. The output is the [numeric summary](results/summary.json).

The replay integrates the sampled power again, pools the text windows, derives the spectrum fractions and effective ranks from the singular values, scores the recorded answers and applies each gate. It regenerates the results page in memory. This checks the recorded measurements. Regenerating the hidden states, logits, fitted maps or graph outputs requires the original local inputs and device.

A hardware repeat needs a fresh results directory containing only `inputs.json`. The [input checker](src/check_inputs.py) uses the packed release root and loader settings in [the launcher](stage.sh). Run the launcher once each with `lens`, `depth` and `pilot`, in sequence. The launcher needs the offline cache, the local resource guard, the packages in `requirements.txt` and a compiler targeting SM 86.

The guard requires an idle device and 12 GiB of available host memory. Each stage has 900 seconds and a 4,700 MiB tensor allocator cap. The loader streams part of the reference from host memory. It releases the reference and checks zero live tensor bytes before loading the compressed network. Device code builds in temporary storage. No checkpoint is bundled.

## How to read the scores

Divergence (KL) measures the mean log probability gap under the reference distribution. Agreement counts identical first choices. Raw perplexity (PPL) exponentiates the mean negative log likelihood (NLL) of the actual next tokens. Fitted PPL uses a separate temperature for each arm. We bisect the inverse temperature 22 times on [0.25, 4] using calibration or validation data. KL and agreement use unscaled scores.

The change in NLL equals the change in KL plus a label term. That term is the difference between the log score change on the observed tokens and its expectation under the reference. A positive term can cancel an improvement in KL. Each text window records raw NLL, fitted NLL, KL and agreement as means, in that order.

## One correction after the final normalisation

Each split has eight windows of 256 targets. Token 1 precedes each window. WikiText-2 raw train at offset 32768 supplies calibration and test at 180224 supplies the in-domain check. We join rows with two newlines. The other check starts at offset zero of GSM8K main test. Each question precedes its worked answer by one newline and records have two newlines between them.

Offsets count tokens without added special symbols. The exact local snapshot revisions, file digests and token digests are in [the input record](results/inputs.json), [the loader](src/textdata.py) and [the lens record](results/lens.json). The three sources use separate files. The fit, temperature and choice of rank use only the training windows.

Four recurrent passes precede the final root mean square normalisation. We subtract the compressed state from the reference state there. Squared singular values give the energy of each direction before centring. Effective rank is the exponential of entropy after normalising the singular values to sum to one. We repeat this for squared values. The bias fraction is squared mean length divided by mean squared length.

Dark adds the mean error. The diagonal fit uses a separate slope and offset per channel. The squared error fit uses centred reduced rank regression with ridge equal to 1% of the mean input Gram diagonal. The other fit minimises forward KL through the frozen output projection. Its update adds a bias and the product of two skinny matrices applied to the compressed state.

Eight passes of 128-token batches use adaptive moments, with rates 0.003 for the bias and 0.0003 for the factors. The penalty is 0.00001 times the sum of the squared factor entries. The lower calibration KL selects the rank. All controls match that rank, the Frobenius norm of the product and the bias norm. They replace both subspaces, permute channels together or refit on shuffled teacher rows.

Text scoring expands the same packed weights in tiles. Timed generation uses the paired lookup kernel at width one. Each of three rotating rounds starts with token 1 and 32 test tokens. After prefill and capture we measure eight warmup steps and then 64 greedy steps, including finite checks and a device copy of the scores.

Success requires at least 5% lower KL, lower raw and fitted PPL, and at most 0.05 percentage points of lost agreement on each held-out set. KL and raw PPL must beat every matched control on both sets. Median paired latency overhead cannot exceed 1.5%.

## Predicting error across cache positions

The last layer supplies two heads of width 64. We use 128 training, eight validation and 32 test records of 257 tokens from WikiText-2 raw offsets 65536, 32768 and 131072 respectively. Each record provides 192 cache rows. Inputs 192 through 255 predict targets 193 through 256. The first 32 rows alone supply the local fit. We apply it to rows 32 through 191. Later entries stay at their original precision.

A uses one symmetric step per token across 128 values, the largest absolute value divided by seven. B3 and B4 round both rotated keys and values on static channel grids spanning the first and 99th percentiles of training prefixes. Endpoints clip outliers. We keep the rounded entries in the original storage format. This measures the effect of rounding and correction on predictions, without testing storage savings.

Static dark adds the mean training residual. The pilot moves this offset one eighth of the way to the local mean residual. It fits a linear correction from four principal directions of the rounded training prefixes to the residual on rows 0 to 31. Each head and store has its own regression. Ridge is twice the mean diagonal of the local four by four Gram matrix. The isotropic fit uses one scalar slope instead.

Controls rotate or permute the affine map, or shuffle the clean prefix rows and rescale the fitted slope matrix to the same norm. Transfer divides the summed squared error of the mean suffix vector by the same sum for raw rounding. We also give the pointwise ratio and the ratio against static dark. Head scores change only the indicated head while keeping the other at reference precision.

A should give transfer of at least 0.98. For each bit width B needs at most 0.85 overall and 0.90 for each head. Against raw and every matched control it needs at least 15% lower KL and lower raw PPL. The latency allowance is 3%. Three rotating rounds include prefill, live correction and 64 greedy outputs. A separate validation request measures 16 warmup outputs per arm.

## Waiting for a distant answer

Each 128-position history contains literals from 32 classes and pointers back by one to 24 positions. A pass reads a parent and a zero vector. A pointer starts at zero. With no additive biases, the query stays at zero until the literal reaches it. The standard generator chooses one or two hops with probability 0.65 and three or four otherwise. Stress forces four hops on every hard case before reading the label.

The model has 256 channels and four heads. A and B train for two and four passes. The shared reader weights losses at those depths by 0.35 and 0.65. Within each seed all three start alike and use 400 identical batches of 64. Separate validation, standard test, calibration and stress sets have 2,048 examples each. Their generator seeds add 2000, 3000, 4000 and 5000 to the training seed number. Training data add 1000.

We check every chain against its target and reject duplicate histories. Before timing, B must solve at least 95% of hard cases and A at most 15% on every seed and split. The hard second update must be exactly zero. No policy sees the chain length or final answer.

The risk score fits early versus late disagreement by ridge regression on the second margin, entropy, update length, state length and cosine with the first state. The five inputs use calibration means and standard deviations. The penalty is two. The intercept has no effect on the ordering. Controls permute the feature weights, use a random direction of equal length or exit on a large state norm.

The margin rule maximises validation exits within 0.5% of the shared four-pass loss. All other rules choose the nearest attainable validation exit count without breaking ties. Small delta exits on a short update. Its collapse tests this exit budget. A rule allowed to defer every case could avoid that loss.

Fixed readers use one static graph each. Adaptive readers run two passes, copy a four-byte decision and launch the second static graph from the host only when needed. Each arm warms up on validation. We compare 16 outputs with direct execution and check repeated decisions. Three rounds process every test history individually.

On the stress split risk must reach 99% hard accuracy, stay within one point of B and beat small delta and all controls on hard accuracy. Small delta must lose hard accuracy against B. Every seed needs at least 1.25 times B throughput and 1.20 times its answers per joule. We also require at least the margin rule's overall accuracy and throughput on each split.

## Board measurements

Uncontrolled laptop GPU board-only telemetry (excluding CPU, RAM, and display); power and energy readings depend on thermal state, ambient temperature, fan curve, and dynamic power limits.

A separate process polls NVML at 100 Hz. The compressed traces include setup for the memory check. The energy records cover synchronised intervals after setup. Each interval includes both bracketing samples. We integrate linear interpolation of the power readings at the endpoints. Sensor values can repeat and polling can miss short peaks.

Minimum and maximum rates use consecutive groups of at least 32 sampling intervals where possible, or the entire window when shorter. Each group must reach 99 Hz. Every gap intersecting the window must stay within 50 ms. Pooled sample counts include brackets. Totals include timed warmups. Arm comparisons exclude warmups and use medians of ratios within rounds.
