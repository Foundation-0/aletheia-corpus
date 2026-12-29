# Can a per-channel gain correct Dory's quantisation error?

The sequential fit cut the gap to the BF16 reference by 9.7021% on GSM8K. It missed the 10% release threshold. Folding also changed the logits compared with multiplying each projection output at runtime. No checkpoint was exported.

## What changed

We tested Dory-2.0-4B-SphereMap-v4-LUT4 on one RTX 3080 Laptop GPU. Each layer adds a learned update to its input. A gain on the output projection scales that update while leaving the skip connection intact. We replaced the existing FP16 group scales for each output row. Inference uses the same kernels, tensor shapes and weight bytes.

The network visits 52 physical layers 124 times. Layers 15 to 38 share weights across four passes. We fit every physical layer once, on the first visit, and hold its gain fixed. This keeps feedback from future passes out of the fit. The later passes can still carry errors from earlier ones.

We used the same BF16 checkpoint, tokenizer, loader and scoring code as Strike 12. Both baselines reproduce its raw perplexity, forward KL divergence and top choice agreement. On GSM8K the final affine correction improves perplexity and raises KL. Those measures answer different questions. Perplexity scores the observed tokens. KL compares the entire predicted distribution with the teacher.

## Data and fit

Each split contains eight consecutive windows of 256 targets. Offsets count tokens before adding the initial token 1. Only WikiText-2 raw train at 32768 supplies calibration. WikiText-2 raw test at 180224 supplies the in-domain check. GSM8K main test at zero supplies the out-of-domain check. Source and token digests must match the previous run. No held-out labels enter a fit.

For input h, let x be the quantised branch update after the loop gate. The target t equals the teacher layer output minus h. The teacher-forced arms use the teacher input for h. The cascade uses the actual compressed input, including every earlier folded correction. Each fit uses all 2,048 calibration positions. The network runs the current layer with the rounded scales before fitting the next.

Ordinary least squares (OLS) estimates a gain as the dot product of x and t divided by the squared length of x, separately per channel. A silent channel keeps unit gain. We estimate the variance v of each slope by leaving out one window at a time. The jackknife variance is seven eighths of the sum of squared deviations from the mean of the eight estimates.

We sort channels by input energy and form 16 groups of 192. Within each group the prior variance is the mean of the squared departure from unity minus v, floored at zero. The Wiener factor divides that prior variance by its sum with v. We multiply the departure from unity by this factor, with zero weight when both variances vanish.

The bias arm centres the data before fitting and adds the remaining mean error after each residual addition. This costs 159,744 FP32 parameters, 638,976 bytes and 380,928 scalar additions per token plus casts. The null permutes the cascade gains independently in each layer with seed 13005. It checks each sorted multiset before rounding the scales.

## How to read the evidence

[Scores](results/summary.json) retain all seven arms. Per-window entries give mean negative log likelihood, forward KL in nats and the fraction of matching first choices. Overall agreement is a percentage.

We scored all 131,072 tokens in the vocabulary, with 32 positions per projection batch and 64 per softmax batch. The arm with lowest held-out KL among the three folded candidates determines K-1 and K-3. This selection makes the comparison descriptive.

[Depth measurements](results/layer_spectrum.json) use calibration only. For each channel, cosine c measures the alignment of x and t across positions. Forward attenuation a is their dot product divided by the squared length of t.

The dark fraction divides the squared norm of the mean error by mean squared error norm. The trajectory compares complete layer outputs and records successive ratios of root mean square error (RMSE). Relative RMSE divides by the teacher RMS.

In units of squared target length, optimal rescaling leaves squared error 1 − c². The original error also includes the removable component (a/c − c)². The diagnostic takes the median residual fraction across channels with 0 < |c| < 1. This local bound applies to a fixed input and a scalar gain. It supplies no bound on final KL.

K-3 compares explicit FP32 multiplication of each BF16 projection output followed by a BF16 cast against folding the same gain into the FP16 scales before expansion. Both paths run the full model on both held-out splits. Rounding the scales, decoded weights and activations at different stages breaks exact equivalence.

[Timing and power](results/nvml.json) cover four pairs in alternating order. Each pair shares a 33-token prompt. After prefill and graph capture we discard eight warmup steps and time 64 greedy steps with CUDA events. The speed gate uses the median within-pair percentage change.

The compressed [sample trace](results/samples.csv.gz) records board power at a target of 100 Hz. We integrate linearly between samples. Session energy includes calibration and scoring. Per-token energy covers timed decode only. Power excludes the host.

## Reproduction

Keep this directory beside the original Strike 12 tree in its current layout. The scripts import its source files and read its input and score records. They require the same offline cache, release, Python environment and CUDA compiler.

The launcher checks the inputs, compiles the original kernels in temporary storage and requests an idle GPU and 10 GiB of host memory through the resource guard. It refuses a nonempty destination.

Run the CPU checks from this directory. These recompute scores from the window means and energy from the samples. Recreating logits and fitted gains requires the guarded run.

```bash
P="$HOME/.venvs/aletheia-gpu/bin/python3"
"$P" -I -B test_fold_invariants.py
"$P" -I -O -B test_fold_invariants.py
"$P" -I -B -W error test_fold_invariants.py
"$P" -I -B diagnostics.py
sha256sum -c SHA256SUMS
```

For a separate hardware repeat, use a fresh directory and the full GPU budget.

```bash
./run.sh ../repeat
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B test_fold_invariants.py ../repeat
```
