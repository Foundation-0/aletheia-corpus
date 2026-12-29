# Calibrating Dory's existing group scales

This experiment tests whether changing the scales in Dory-2.0-4B-SphereMap-v4-LUT4 brings its next-token predictions closer to the BF16 teacher. It gives model developers a way to measure the effect of each change without adding inference operations or parameters.

## Result

**NO_RELEASE.** Arm 3 reduced GSM8K KL by 16.66% and improved every window. Its perplexity rose from 5.130874 to 5.140983. The final norm fold brought that down to 5.140313, above the release limit of 5.107906. The shuffled control raised KL on both tests. No checkpoint was saved.

| Arm | WikiText-2 PPL | KL | Top-1 % | GSM8K PPL | KL | Top-1 % | ARC PPL | KL | Top-1 % |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 21.016333 | 0.051950 | 87.988281 | 5.130874 | 0.039431 | 93.359375 | 9.344136 | 0.031822 | 91.650391 |
| B | 20.933517 | 0.045806 | 88.281250 | 5.118701 | 0.035605 | 94.140625 | 9.294002 | 0.030280 | 91.845703 |
| 1 | 21.205014 | 0.060447 | 86.279297 | 5.157072 | 0.041939 | 93.603516 | 9.303048 | 0.041301 | 89.941406 |
| 2 | 21.265095 | 0.060468 | 86.132812 | 5.155333 | 0.041278 | 93.750000 | 9.299315 | 0.041236 | 90.527344 |
| 3 | 20.918114 | 0.033791 | 89.599609 | 5.140983 | 0.032861 | 93.750000 | 9.359423 | 0.027142 | 92.236328 |
| 4 | 20.903822 | 0.033680 | 89.355469 | 5.140313 | 0.032941 | 93.994141 | 9.356133 | 0.027155 | 92.285156 |
| 5 | 21.213340 | 0.070737 | 85.644531 | 5.122591 | 0.056949 | 91.552734 | 9.363527 | 0.048573 | 89.306641 |
| Affine control | 20.966580 | 0.051856 | 87.304688 | 5.107906 | 0.039905 | 93.017578 | 9.316439 | 0.033714 | 91.162109 |

The [full results](results/cascade.json) include the paired measurements and all window scores. The [audit](results/audit.json) records the quality tests and local error reductions. The [fits](results/fit_3.json) retain each projection's grid scores and eight changes in validation error. Of 231 projections, 230 selected a finite group penalty. One selected the original weights.

## What the checkpoint contains

Dory has 52 physical layers and makes 124 visits. The 23 linear attention layers each have seven projections, q, k, v, z, a, b and out. Six full attention layers each have q, k, v and o. The other 23 layers apply a squared ReLU between up and down. There is no separate gate projection in those layers. The fit covers all 231 mixer projections. It leaves embeddings, loop adapters and the vocabulary head alone.

Each row of a projection stores one FP16 scale per 64 input columns in `scales_f16`. Rows have 48 groups, except the down projections with 192. The loader reads low then high nibbles, multiplies the lookup values by the scales and rounds to FP16. It applies the signed Walsh transform inside each group. Protected int8 weights use the same group layout without rotation.

The design matrix uses the actual BF16 weights expanded by the release runtime. Each column gives one group's partial dot product in FP32. The columns sum to the linear prediction before the final activation cast. Rounding a scale before expanding the weights can change the prediction. Each layer therefore runs with the new FP16 values before the next fit.

## Data and controls

Each split uses eight windows of 256 targets. We used only 2,048 WikiText-2 raw train tokens at offset 32768. The tests use WikiText-2 raw test at 180224 and GSM8K main test at zero. A separate check joins the questions and answer choices from ARC-Challenge test, starting at zero. All 32 windows have distinct token sequences. Each input starts with token 1 and predicts its 256 targets.

The [reference](reference.json) pins source and token hashes and the previous scores. The run checks each baseline window and aggregate. Perplexity measures the probability assigned to observed text. Forward KL measures divergence from the teacher distribution in nats. Top-1 measures agreement with its first choice. Window records contain mean negative log likelihood, KL and agreement as a fraction.

| Arm | Fit |
|---|---|
| A, raw | Original packed model |
| B, cascade | One Wiener gain per output channel on out, o and down at the first visit |
| 1 | The same scalar estimator on every mixer projection |
| 2 | Scalar estimates shared across all visits |
| 3 | Separate gains per input group, fitted jointly over visits |
| 4 | Arm 3 with a per-channel Wiener gain folded into BF16 `model.norm_f.weight`, without bias |
| 5 | Shuffle the chosen gains within each projection with seed 14005, keeping the same final norm |

The previous affine fit is a comparison for perplexity. It includes a bias and sits outside the seven arms. The lower GSM8K KL of arms 3 and 4 determines which arm supplies the null and timing weights. This use of test data for ranking makes the comparison descriptive. The held-out sets never determine fitted gains or penalties.

## Fitting one physical layer

For a projection before a nonlinearity, the target is the teacher projection on its own normalised and conditioned input. For the final projection, the target is the teacher layer output minus the current student input. We include the loop gate in each partial dot product. This matches the scalar reference's residual target. We recompute the input to the last projection after folding its predecessors.

The scalar estimator shrinks each least-squares slope toward one. It estimates noise by omitting each calibration window in turn and pools channels of similar energy to estimate the prior variance. B repeats the original procedure. The new arms clip gains to [0.75, 1.25]. They reject nonfinite values, preserve original zeros and subnormals and skip any update that would underflow.

For layers 15 through 38 we take one joint sweep. We run the corrected prefix and record the four entry states of the uncorrected recurrent block. At each layer we concatenate visits within each window, fit once, then advance all four states using the rounded scales. The entry states stay fixed during this sweep. We replay the full recurrence with the new weights before fitting the suffix.

For each row let Z contain the group outputs, e be the target minus their sum, G the group count and τ the squared norm of their sum. The gain change d has mean α and centred part η. We minimise ‖e − Zd‖² + τλαα² + (τλη/G)‖η‖². For finite penalties the system matrix is ZᵀZ + (τλη/G)I + τ(λα − λη)11ᵀ/G². The right side is Zᵀe.

The [solver](ridge.py) uses one Cholesky factorisation per finite group penalty and a rank-one adjustment for the mean penalty. It searches mean penalties 0.05, 1 and infinity and group penalties 0.25, 2, 16 and infinity. Infinite penalties fix the corresponding component to zero. Two infinite penalties give identity. JSON null denotes infinity.

Each projection selects the lowest summed squared error across eight omitted windows. The omitted window contributes no visits to that fold's normal equations or energy. The score uses clipped gains before storage rounding. Earlier layers stay fixed, so this is a local validation of the current projection. The selected pair is refit on all windows. The null checks exact sorted gain changes before rounding.

## Reading the measurements

The local diagnostic uses the first teacher input to each layer. For each channel it removes the best scalar multiple of the predicted update from the teacher update. Both residual energies use the original squared error as denominator. The median compares the same channels before and after folding. The pooled statistic instead weights channels by their original residual energy.

The projection table in the audit compares local validation error with identity and with the best scalar grid choice on the same inputs. It measures local prediction error. It cannot assign changes in final KL to individual projections. The trajectory records physical layer, visit and root mean squared error relative to teacher RMS after each residual addition.

Each decode pair uses the same 33-token prompt in alternating order. CUDA events time 64 greedy tokens after eight warmup tokens. The speed test takes the absolute median of four paired percentage changes. NVML samples board power near 100 Hz. Linear interpolation gives energy over the timed windows. Host power is excluded.

Arm 3 changed 48,320,927 of 49,133,568 scales. Paired median decode speed changed by −0.0208%. The reload in RAM matched all logits on WikiText-2 and GSM8K. The failed perplexity gate ruled out writing a checkpoint, so the disk reload remains unverified.

## Reproduction

Run from this directory with the local offline Hugging Face cache, original Dory release, GPU virtual environment, NVML bindings, CUDA compiler and host resource guard. The scripts include the loader, scoring code and kernels. They do not read another experiment directory. Use an empty output directory under this experiment.

```bash
./run.sh ../repeat
python3 -I -B audit.py ../repeat
```

The CPU checks use real LUT4 and int8 tiles and compare the solver with independent dense systems. The GPU run serialises changed tensors in RAM and applies them to a fresh model. A comparison with a checkpoint read from disk requires a separate release check.

```bash
P="$HOME/.venvs/aletheia-gpu/bin/python3"
"$P" -I -B test_invariants.py
"$P" -I -O -B test_invariants.py
"$P" -I -B -W error test_invariants.py
python3 -I -B audit.py
sha256sum -c SHA256SUMS
```
