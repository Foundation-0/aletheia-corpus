# Projection and spatial results

The three-product kernel gives accurate FP32 outputs on the synthetic grid. The maximum relative L2 error is 3.868e-7. It beats the fast TF32 error by over 771 times on all 16 heavy cases with batch at least eight. At batch one the requested cuBLAS mode itself reaches FP32-like error. The 100-fold requirement fails on those four cases.

Neither split wins both latency and useful GFLOP/J against SGEMM in any of the 16 large-batch cells. Median time ratios are 1.905 for Oz2 and 2.593 for Oz3. The long accumulator misses the precision target. These measurements support keeping the shorter accumulation as a numerical reference.

For Qwen, adding 51,918,944 bytes to 696,041,472 packed projection bytes adds 7.459%. Median graph time rises 8.040%. Raw PPL rises from 8.721425 to 8.738522 against a target of 8.64. The error-ranked correction lowers KL in all eight contexts, yet raises observed token loss in five. The matched norm control has slightly better PPL. No release is recommended.

The longer power check adds at least 1.15 seconds of settling before each 640 ms measurement. Prefer these Dory estimates for energy. At batch one the initial baseline window group reported 52.61 W. With settling it reached 79.84 W. The latency penalty persists at both batch sizes.

| M | Arm | µs | Board W | Window J | GFLOP/J |
|---|---|---|---|---|---|
| 1 | turbo | 81.3231 | 79.8432 | 51.4280 | 11.6175 |
| 1 | tail | 93.5539 | 79.7693 | 51.4357 | 10.1132 |
| 1 | norm | 93.6296 | 79.7099 | 51.2274 | 10.1160 |
| 8 | turbo | 255.6297 | 79.8423 | 51.2612 | 29.5616 |
| 8 | tail | 283.1489 | 79.8857 | 51.3152 | 26.6944 |
| 8 | norm | 284.4213 | 79.9222 | 51.5473 | 26.5701 |

The dense spatial model leads by 12.006 percentage points. Damping adds 0.024 points on average with slightly worse cross entropy. The aligned geometry matters more on this task. This linear ablation cannot establish performance on Othello.

## GEMM

Each column reports median wall time in microseconds over four shapes and two input distributions at the given batch. The last columns give the largest relative L2 error and the largest distance in FP32 representable steps over all 40 cells per method.

| Method | M1 | M8 | M16 | M64 | M256 | L2_max | ULP_max |
|---|---|---|---|---|---|---|---|
| SGEMM | 213.72 | 317.01 | 296.51 | 612.22 | 1636.33 | 7.54073e-07 | 1765507057 |
| TF32 | 213.65 | 250.07 | 261.19 | 340.40 | 773.86 | 0.000303705 | 1999126411 |
| HalfFloat | 115.89 | 122.88 | 125.99 | 133.13 | 410.11 | 0.00030797 | 1998346123 |
| HGEMM | 116.86 | 115.91 | 116.97 | 130.84 | 323.38 | 0.00578838 | 2058975537 |
| Oz2 | 559.09 | 559.17 | 559.19 | 859.32 | 3746.86 | 0.000215195 | 1985514918 |
| Oz3 | 858.12 | 857.94 | 858.03 | 1148.65 | 6426.15 | 3.86751e-07 | 5755694 |
| Oz3Long | 700.11 | 700.52 | 700.96 | 1125.03 | 7998.21 | 1.9789e-05 | 1908033247 |

The next table gives the heavy input at N=1536, K=8960. Energy is for the whole timing interval. Rates count only useful work. All individual measurements are in bench.csv and the intervals are in bench.jsonl.

| M | Method | µs | TFLOP/s | W | J | GFLOP/J | L2 | ULP |
|---|---|---|---|---|---|---|---|---|
| 1 | SGEMM | 154.6162 | 0.1780 | 76.9033 | 24.7322 | 2.3149 | 1.5745e-07 | 2021 |
| 1 | TF32 | 154.5017 | 0.1782 | 78.7722 | 25.3145 | 2.2616 | 1.5745e-07 | 2021 |
| 1 | HalfFloat | 87.9332 | 0.3130 | 76.7915 | 24.7007 | 4.0763 | 0.000295748 | 1970718576 |
| 1 | HGEMM | 83.8457 | 0.3283 | 78.5110 | 25.2977 | 4.1814 | 0.0021957 | 30404752 |
| 1 | Oz2 | 480.8004 | 0.0572 | 78.1960 | 25.1898 | 0.7321 | 0.000201688 | 7207016 |
| 1 | Oz3 | 713.3148 | 0.0386 | 79.8514 | 25.9164 | 0.4832 | 3.46865e-07 | 4428 |
| 1 | Oz3Long | 564.1334 | 0.0488 | 79.1853 | 25.7306 | 0.6162 | 1.30592e-05 | 26952 |
| 8 | SGEMM | 206.8273 | 1.0647 | 75.9360 | 24.5950 | 14.0205 | 4.27665e-07 | 20624 |
| 8 | TF32 | 190.1960 | 1.1578 | 79.3320 | 25.6658 | 14.5938 | 0.000290955 | 1970939760 |
| 8 | HalfFloat | 99.3284 | 2.2169 | 76.8290 | 24.6720 | 28.8550 | 0.000290808 | 1970934128 |
| 8 | HGEMM | 89.4067 | 2.4629 | 76.3554 | 24.5488 | 32.2559 | 0.00186995 | 2020031188 |
| 8 | Oz2 | 480.9454 | 0.4579 | 78.7044 | 25.3612 | 5.8173 | 0.000201246 | 7207016 |
| 8 | Oz3 | 713.0171 | 0.3088 | 77.7499 | 25.2238 | 3.9721 | 3.56877e-07 | 4909 |
| 8 | Oz3Long | 564.0237 | 0.3904 | 78.5450 | 25.5175 | 4.9705 | 1.38532e-05 | 127835 |
| 16 | SGEMM | 194.5166 | 2.2641 | 79.2780 | 25.4753 | 28.5588 | 4.30905e-07 | 20624 |
| 16 | TF32 | 197.3408 | 2.2317 | 77.5129 | 25.1933 | 28.7911 | 0.000294209 | 1970939760 |
| 16 | HalfFloat | 102.5195 | 4.2958 | 77.7324 | 24.9911 | 55.2638 | 0.00029408 | 1970934128 |
| 16 | HGEMM | 91.4580 | 4.8153 | 77.3393 | 24.9546 | 62.2625 | 0.00191993 | 2020031188 |
| 16 | Oz2 | 481.1243 | 0.9154 | 79.3260 | 25.6473 | 11.5392 | 0.000205543 | 1969590866 |
| 16 | Oz3 | 712.8998 | 0.6178 | 79.9437 | 25.9313 | 7.7275 | 3.55576e-07 | 23860 |
| 16 | Oz3Long | 564.4916 | 0.7802 | 75.8844 | 24.2881 | 10.2811 | 1.37484e-05 | 127835 |
| 64 | SGEMM | 409.7371 | 4.2994 | 79.2395 | 25.7142 | 54.2578 | 3.4683e-07 | 266484 |
| 64 | TF32 | 340.3277 | 5.1762 | 78.5157 | 25.4385 | 65.9258 | 0.000291604 | 1981687023 |
| 64 | HalfFloat | 99.2952 | 17.7411 | 77.8360 | 24.9175 | 227.9295 | 0.000291418 | 1981531375 |
| 64 | HGEMM | 93.8152 | 18.7774 | 78.8740 | 25.5729 | 238.0686 | 0.00218247 | 2028755530 |
| 64 | Oz2 | 558.3232 | 3.1552 | 78.8720 | 25.2767 | 40.0037 | 0.000204691 | 1969590866 |
| 64 | Oz3 | 774.8963 | 2.2733 | 79.9496 | 25.7103 | 28.4347 | 3.5544e-07 | 804312 |
| 64 | Oz3Long | 725.7241 | 2.4274 | 78.6491 | 25.5707 | 30.8634 | 1.39717e-05 | 1878694972 |
| 256 | SGEMM | 1133.9086 | 6.2143 | 80.1156 | 26.1630 | 77.5664 | 6.5801e-07 | 13341049 |
| 256 | TF32 | 558.0158 | 12.6277 | 79.9920 | 25.7108 | 157.8615 | 0.000292008 | 1981467887 |
| 256 | HalfFloat | 267.0196 | 26.3892 | 79.8130 | 25.5740 | 330.6378 | 0.000291959 | 1981531375 |
| 256 | HGEMM | 228.3296 | 30.8608 | 79.3320 | 25.8303 | 389.0081 | 0.00174233 | 2035292751 |
| 256 | Oz2 | 2608.5750 | 2.7013 | 79.7811 | 25.8062 | 33.8584 | 0.000206802 | 1971131608 |
| 256 | Oz3 | 3443.3014 | 2.0464 | 79.3196 | 25.4003 | 25.7996 | 3.56633e-07 | 1728135 |
| 256 | Oz3Long | 4780.5416 | 1.4740 | 78.6601 | 25.1945 | 18.7386 | 1.41341e-05 | 1878694972 |

Qwen layer 12 down projection uses the first 256 captured rows. Both inputs started in half precision. Both low planes contain only zeros. The table gives worst errors over the five batch sizes. See real.csv for the timing and energy of every cell.

| Method | L2_max | ULP_max |
|---|---|---|
| SGEMM | 5.19116e-07 | 996040 |
| TF32 | 8.98675e-06 | 8728250 |
| HalfFloat | 4.62235e-06 | 8311110 |
| HGEMM | 0.00231915 | 1977221758 |
| Oz2 | 2.47115e-07 | 774470 |
| Oz3 | 2.47115e-07 | 774470 |
| Oz3Long | 1.38798e-05 | 1790988614 |

## Four-bit transfer

Qwen scores use 4,096 predictions. Additions count FP16 values and int32 output indices. Decode figures are medians of three windows of fixed-position graph replay.

| Arm | PPL | KL | Added_B | µs | W | J | tok/J |
|---|---|---|---|---|---|---|---|
| fp16 | 8.2069911 | 0.00000000 | 0 | n/a | n/a | n/a | n/a |
| adaptive | 8.7214247 | 0.06644847 | 0 | 7574.8483 | 78.9493 | 63.3911 | 1.6722 |
| tail | 8.7385218 | 0.06421536 | 51918944 | 8183.8919 | 78.6457 | 63.0678 | 1.5539 |
| norm | 8.7346706 | 0.06423786 | 51918944 | 8193.4167 | 78.8718 | 63.3207 | 1.5477 |
| nf4 | 8.6431492 | 0.07352649 | 0 | 7689.5956 | 79.9276 | 63.9565 | 1.6270 |

Relative L2 on the layer 12 projection and two matched shapes. Top selects the 2% of output rows with largest single absolute weight, independently of the two selection scores.

| Input | Arm | Weights | Outputs | Top |
|---|---|---|---|---|
| real | adaptive | 0.0794655 | 0.0750080 | 0.0415347 |
| real | norm | 0.0781077 | 0.0736449 | 0.0281961 |
| real | tail | 0.0781053 | 0.0736408 | 0.0281961 |
| real | nf4 | 0.0946350 | 0.0877923 | 0.0585340 |
| null | adaptive | 0.0790786 | 0.0790850 | 0.0788874 |
| null | norm | 0.0782753 | 0.0782561 | 0.0788874 |
| null | tail | 0.0782696 | 0.0782611 | 0.0775416 |
| null | nf4 | 0.0919974 | 0.0919798 | 0.0918742 |
| heavy | adaptive | 0.0634094 | 0.0633724 | 0.0516973 |
| heavy | norm | 0.0624187 | 0.0623874 | 0.0413375 |
| heavy | tail | 0.0622647 | 0.0622458 | 0.0490875 |
| heavy | nf4 | 0.0823167 | 0.0823803 | 0.0631226 |

Dory layer 1 down projection, 256 Gaussian vectors with real weights. Median of three windows. The isolated call includes Python and device launches.

| M | Method | Added_B | L2 | µs | W | J | GFLOP/J |
|---|---|---|---|---|---|---|---|
| 1 | turbo | 0 | 0.0827787 | 78.5932 | 52.6090 | 17.0354 | 18.3033 |
| 1 | tail | 1499380 | 0.0803276 | 93.1605 | 77.9599 | 25.2097 | 10.3499 |
| 1 | norm | 1499380 | 0.0803266 | 94.0929 | 79.9516 | 25.6851 | 10.0361 |
| 8 | turbo | 0 | 0.0827787 | 252.3237 | 79.4289 | 25.6412 | 30.1505 |
| 8 | tail | 1499380 | 0.0803276 | 282.3340 | 79.1958 | 25.4972 | 27.0311 |
| 8 | norm | 1499380 | 0.0803266 | 282.7680 | 79.3780 | 25.6759 | 26.9738 |

## Spatial ablation

| Arm | Bytes | Seed11_% | Seed22_% | Seed33_% | Mean_% | BCE |
|---|---|---|---|---|---|---|
| damped | 19620 | 80.0415 | 80.3871 | 80.0102 | 80.1463 | 0.42201 |
| dense | 19588 | 92.0998 | 92.3286 | 92.0273 | 92.1519 | 0.17912 |
| undamped | 19620 | 80.0293 | 80.3612 | 79.9751 | 80.1219 | 0.42152 |
| permuted | 19620 | 57.8384 | 58.0917 | 57.8606 | 57.9302 | 0.67530 |

## How to read the measurements

The RTX 3080 Laptop has 8 GiB. Synthetic inputs share a seed, shape and RMS of 0.1. The stress case multiplies every 64th column by 40 and replaces alternate rows with near copies plus 0.0001 times the original row. This combines anisotropy and near dependence. The Gaussian control leaves both out. The gate concerns forward error on these products, without a solve or a measured condition number.

Each warp handles a 16 by 8 tile. Four warps cover adjacent output columns. The split rounds to half and stores 2¹¹ times the remaining error in another half. Oz2 uses the two products HH and LH, with the low activation plane on the left. Oz3 adds HL. Both reset the main FP32 MMA sum every 64 inputs, add the pieces in FP32 and fold the correction back with one FMA. Oz3Long leaves the main sum live across K.

The weight split is offline. Each timed split call includes splitting the activation. HalfFloat uses preconverted half operands and FP32 compute and output. HGEMM calls the half-output API. TF32 requests fast TF32 through GemmEx. Library dispatch can choose other arithmetic. SGEMM uses FP32. All errors compare against FP64 products of the supplied inputs. Values of M below 16 still execute a full split tile.

Relative L2 divides the error norm by the reference norm. ULP counts ordered FP32 bit steps from the nearest FP32 reference with signed zeros merged. A sign change near zero can cross billions of representable values. The maximum gives no typical error estimate.

Occupancy uses the CUDA residency API for the independent kernels. Oz2, Oz3 and Oz3Long use 38, 40 and 42 registers, no shared memory and 12, 12 and 10 resident blocks.

Each grid cell has one timed window of at least 320 ms after warmup. The wall clock includes batches, synchronisation and polling. Useful operations equal 2MNK. The split products do extra work. GEMM arms run in seeded random order.

The model arms run in fixed order. Three 800 ms windows replay a single cached Qwen position, including the head and argmax. The resulting token rates describe repeated steps at that position.

The Qwen adaptive codec uses 34 bytes per group of 64 weights. It can choose scalar or polar codes with optional rotation. Each projection retains floor(N/50) output rows of the FP16 residual. Tail ranks by squared reconstruction error and norm ranks by squared original weight norm. Both apply the residual before rounding to half. NF4 is a base-rate comparison. Norm matches the augmented byte count.

The Qwen quality test follows the original eight 512-token contexts including the next label at each boundary. KL averages the full FP16 teacher distribution against each candidate. The layer test uses actual activations and reconstructed weights in double precision.

The synthetic pair uses the same Gaussian activations and base weights. The heavy variant multiplies 0.2% of weights in expectation by 80. Both weight matrices have RMS 0.02 before half conversion.

The Dory run uses packed weights and the original BF16 matrix. It applies the residual after the base BF16 output and includes input conversion and output rounding. The norm and error criteria select whole output channels. Packed byte counts include row indices. They measure storage and logical weight traffic. Hardware DRAM transactions were unavailable.

## What the spatial test measures

Each square predicts the sign of the sum of independent Gaussian values at Chebyshev distance exactly two. Each seed uses 4,096 training and 2,048 held-out boards. A 64 by 153 by 64 ReLU network sees the same board. All models use 240 Adam updates at 0.004, batches of 128 and straight-through quantisation with one half scale per weight tensor. Evaluation decodes signed bytes into float.

The wave embeds a scalar in 200 channels and starts with zero velocity. Four independent pairs of 200 by 12 and 12 by 200 factors produce the force. Each site averages along eight rays with weights 0.25 raised to distance minus one, normalised by row.

Each simultaneous step adds half the old velocity to position and adds the force to 0.55 times velocity. The undamped arm uses 1. The readout projects the final sum of both states.

A fixed permutation conjugates the ray matrix for each null run and preserves its spectrum. Only learned bytes and scales enter the count. Fixed geometry, optimiser and activations are excluded. Both wave and dense models have no biases. Linearity permits training on propagated basis vectors. The direct calculation agrees within 0.000004 on the tested rows.

At four steps the spatial map lies in the span of I, G and G². A force enters velocity one step before it can affect position again. For each output, span.py projects the target row onto those three basis rows.

Under isotropic Gaussian input, sign agreement is one minus their angle divided by π. Allowing different coefficients per site gives the upper bound 80.80224%. A larger channel rank cannot remove this restriction.

The typed graph reference solves the geometry exactly. Its two-hop endpoints minus the one-hop endpoints and the source give the right ring for all 4,096 ordered pairs. This supplies the mask only. It has no learned parameter budget and receives no neural accuracy score.

## Settled projection check

One additional run used the longer settling protocol on the 1536 by 8960 shape. Each pair gives µs and useful GFLOP/J. Both methods still lost on both measures. The raw records are in steady.jsonl.

| Input | M | SGEMM | Oz2 | Oz3 |
|---|---|---|---|---|
| Heavy | 64 | 399.443 / 55.258 | 568.940 / 38.725 | 785.481 / 28.056 |
| Gaussian | 64 | 396.727 / 55.571 | 562.923 / 39.174 | 780.898 / 28.288 |
| Heavy | 256 | 1096.672 / 80.454 | 2596.081 / 33.987 | 3484.214 / 25.296 |
| Gaussian | 256 | 1094.764 / 80.998 | 2664.379 / 33.095 | 3708.324 / 23.781 |

The six GPU scripts returned zero allocated PyTorch bytes. Peak sampled board use was 3656.9375 MiB. The process monitor sampled memory and board power about every 20 ms. Whole-process totals include loading and cleanup. The timing tables integrate only the measured intervals. The board reported 1.0625 MiB in use after each process.
