# GPU Strike 6 | RTX 3080 Laptop, SM 86

**PASS** for grouped v5 on Qwen and for equilibrium decoding. **FAIL** for live Dory bridge exit. Arm B delivered 1.863× speed and 1.861× tokens per joule under the 0.5% rule with no observed flips. See [results](deliverable/RESULTS.md) and [replay](deliverable/README.md).

## Quantisation

| Model | Arm | Bits | α | PPL | KL | Top1% | Top5% | σ | H | T* | Calibrated | Matched | tok/s | tok/J |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Qwen | fp16 | 16.0000 | · | 8.207 | 0.00000 | 100.00 | 100.00 | 2.9394 | 2.0290 | 1.0271 | 8.201 | 8.207 | 84.81 | 1.227 |
| Qwen | nf4 | 4.2503 | 0.00 | 8.643 | 0.07353 | 87.65 | 85.32 | 2.9042 | 2.1198 | 1.0051 | 8.642 | 8.646 | 130.67 | 1.876 |
| Qwen | adaptive | 4.2503 | 0.00 | 8.721 | 0.06645 | 89.23 | 86.59 | 2.9061 | 2.1156 | 1.0085 | 8.719 | 8.717 | 131.02 | 1.897 |
| Qwen | v4 | 4.2625 | 0.00 | 8.820 | 0.07575 | 86.87 | 85.52 | 2.9185 | 2.0807 | 1.0264 | 8.809 | 8.813 | 132.96 | 1.971 |
| Qwen | nf4_row | 4.0079 | 0.00 | 9.276 | 0.16089 | 81.67 | 78.76 | 2.9709 | 2.1520 | 1.0328 | 9.273 | 9.261 | · | · |
| Qwen | v4_row | 4.0204 | 0.00 | 8.970 | 0.09549 | 85.79 | 83.29 | 2.8951 | 2.1467 | 1.0059 | 8.968 | 8.978 | · | · |
| Qwen | v5 | 4.2625 | 0.50 | 8.478 | 0.03393 | 91.33 | 89.17 | 2.9309 | 2.0780 | 1.0242 | 8.475 | 8.486 | 132.60 | 1.925 |
| Qwen | v5_row | 4.0204 | 0.25 | 8.715 | 0.05958 | 87.99 | 86.07 | 2.9109 | 2.0790 | 1.0345 | 8.709 | 8.720 | 134.25 | 1.989 |
| Gemma | bf16 | 16.0000 | 0.00 | 185.371 | 0.00000 | 100.00 | 100.00 | 2.8171 | 1.0248 | 1.6862 | 59.067 | 185.371 | · | · |
| Gemma | nf4 | 4.2500 | 0.00 | 172.391 | 0.31453 | 78.59 | 77.71 | 2.9166 | 1.1345 | 1.6487 | 60.835 | 159.828 | · | · |
| Gemma | nf4_row | 4.0077 | 0.00 | 169.565 | 0.63643 | 70.09 | 68.81 | 2.9395 | 1.2391 | 1.5507 | 65.264 | 159.595 | · | · |
| Gemma | v4 | 4.2611 | 0.00 | 175.357 | 0.30309 | 78.73 | 78.13 | 2.8554 | 1.0946 | 1.6461 | 60.568 | 173.923 | · | · |
| Gemma | v4_row | 4.0187 | 0.00 | 202.545 | 0.43088 | 74.79 | 74.22 | 3.0160 | 1.1221 | 1.6928 | 66.565 | 161.982 | · | · |
| Gemma | v5 | 4.2611 | 0.25 | 153.740 | 0.20184 | 83.03 | 81.88 | 2.8054 | 1.0837 | 1.6468 | 55.775 | 161.879 | · | · |
| Gemma | v5_row | 4.0187 | 0.25 | 189.041 | 0.28633 | 79.38 | 78.77 | 2.9187 | 1.0395 | 1.6602 | 59.316 | 166.349 | · | · |

**Qwen v5 PASS** on all five checks. Validation selected α = 0.50. Grouped v5 won seven of eight test windows against NF4. All five interleaved 64 token runs cleared 131 tok/s. The inverse scale shares the existing sign vector. Rates are medians. The common bit ceiling covers projection storage only. The two layouts use different amounts below it.

Qwen used the previous 4,096 targets. The output head now scores 32 rows at once. Small changes in rounding and tied choices affect the last digits. Gemma used 32 WikiText 2 windows. Each temperature and exponent used 512 validation targets. Matched PPL rescales each prediction to its teacher’s logit standard deviation.

The change in text loss equals teacher KL plus the mean of (teacher probabilities minus the observed one-hot target) dotted with the logit change. This second term can outweigh KL.

Qwen NF4 versus adaptive changed KL by +0.00708 and the second term by -0.01612 nats. Net loss changed by -0.00904. Restoring the top 1% of columns by validation RMS gave 8.479 versus 8.432 PPL. Dense repairs are diagnostic only.

Gemma NF4 versus v4 changed KL by +0.01144 and the second term by -0.02850 nats. Net loss changed by -0.01706. Restoring the top 1% of columns by validation RMS gave 165.406 versus 168.310 PPL. Dense repairs are diagnostic only.

The NF4 advantage over adaptive survived both temperature controls on Qwen. On Gemma, NF4 increased both logit spread and entropy. Calibration moved BF16 and v4 ahead of NF4. Grouped v5 beat NF4 in 26 of 32 Gemma windows. Both original formats already used groups of 64. Row scaling hurt Qwen NF4 and doubled Gemma NF4 KL.

## Equilibrium under repeated passes

| Arm | Rule | PPL4 | PPL8 | Ratio | Flips | TestPass | LivePass | Match | tok/s | tok/J | Speed | Efficiency |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A | strict | 82.53 ± 1.37 | 147.96 ± 6.94 | 1.7921 ± 0.0564 | 0.67 ± 0.58 | 3.997 ± 0.002 | 4.000 ± 0.000 | 1024.00 ± 0.00 | 718.6 ± 0.5 | 11.02 ± 0.03 | 0.978 ± 0.002 | 0.978 ± 0.003 |
| A | budget | 82.53 ± 1.37 | 147.96 ± 6.94 | 1.7921 ± 0.0564 | 22.00 ± 4.58 | 3.957 ± 0.012 | 3.972 ± 0.022 | 946.33 ± 71.93 | 722.2 ± 5.0 | 11.08 ± 0.11 | 0.983 ± 0.005 | 0.983 ± 0.006 |
| B | strict | 83.05 ± 0.16 | 83.05 ± 0.16 | 1.0000 ± 0.0000 | 0.00 ± 0.00 | 2.667 ± 0.577 | 2.667 ± 0.577 | 1024.00 ± 0.00 | 1054.9 ± 239.0 | 16.21 ± 3.74 | 1.477 ± 0.336 | 1.469 ± 0.338 |
| B | budget | 83.05 ± 0.16 | 83.05 ± 0.16 | 1.0000 ± 0.0000 | 0.00 ± 0.00 | 2.000 ± 0.001 | 2.000 ± 0.000 | 1024.00 ± 0.00 | 1330.9 ± 7.1 | 20.54 ± 0.04 | 1.863 ± 0.011 | 1.861 ± 0.007 |
| C | strict | 83.23 ± 0.13 | 83.23 ± 0.13 | 1.0000 ± 0.0000 | 0.00 ± 0.00 | 3.110 ± 0.600 | 3.476 ± 0.483 | 1024.00 ± 0.00 | 786.5 ± 103.5 | 12.30 ± 1.58 | 1.140 ± 0.149 | 1.139 ± 0.148 |
| C | budget | 83.23 ± 0.13 | 83.23 ± 0.13 | 1.0000 ± 0.0000 | 0.33 ± 0.58 | 2.000 ± 0.001 | 2.000 ± 0.000 | 1022.67 ± 2.31 | 1299.5 ± 0.2 | 20.29 ± 0.09 | 1.883 ± 0.002 | 1.878 ± 0.007 |

**B PASS** under both rules on every seed, with zero flips on 12,288 test predictions and all 3,072 live positions intact per rule. **C PASS** under the 0.5% rule, with 3,068 live matches. **C strict FAIL** at 1.140× despite 3,072 matches. A rose from 82.53 to 147.96 PPL. B and C stayed stable.

Seed cells give test flips out of 4,096, live matches out of 1,024, speed and tokens per joule relative to four passes. Each run uses its own generated prefix. Mean ± sample standard deviation uses the three seed medians.

| Arm | Rule | 11 | 22 | 33 |
| --- | --- | --- | --- | --- |
| A | strict | 1 / 1024 / 0.980 / 0.980 | 0 / 1024 / 0.977 / 0.978 | 1 / 1024 / 0.976 / 0.975 |
| A | budget | 18 / 1024 / 0.977 / 0.977 | 21 / 933 / 0.987 / 0.990 | 27 / 882 / 0.985 / 0.982 |
| B | strict | 0 / 1024 / 1.289 / 1.285 | 0 / 1024 / 1.277 / 1.263 | 0 / 1024 / 1.865 / 1.859 |
| B | budget | 0 / 1024 / 1.875 / 1.867 | 0 / 1024 / 1.852 / 1.853 | 0 / 1024 / 1.864 / 1.863 |
| C | strict | 0 / 1024 / 1.131 / 1.132 | 0 / 1024 / 0.995 / 0.996 | 0 / 1024 / 1.292 / 1.291 |
| C | budget | 0 / 1024 / 1.884 / 1.886 | 0 / 1020 / 1.885 / 1.875 | 1 / 1024 / 1.880 / 1.874 |

All arms used 3,145,728 training tokens per seed, width 512 and four layers per recurrent pass. B and C cap the next step at 1.2% of the previous length. The gate selects one validation checkpoint with zero or at most 20 validation flips. The output head runs once after exit. Strong damping makes the later passes nearly redundant. This comparison does not establish an advantage over training a fixed shallow model.

The offline audit multiplies the remaining path bound by √2 times the spectral norm of the output matrix. It uses measured maximum contraction ratios and an observed margin. It gives a conditional certificate. The live norm threshold offers empirical agreement. See the replay for each spectral norm, ratio and certificate count.

## Dory 2.0 4B LUT4

Pass four scored 11.178 PPL on the 512 position probe. The bridge fit used 2,048 validation positions and the gates used a separate 512.

| Bridge | Match/512 | PPL | KL |
| --- | --- | --- | --- |
| identity | 27 | 8094.334 | 6.3462 |
| 128 | 355 | 17.084 | 0.4803 |
| 256 | 348 | 16.363 | 0.4248 |
| mlp | 288 | 27.252 | 0.9073 |

| Policy | Live/384 | Replay/384 | Exit% | tok/s | tok/J | Peak MiB | PPL | KL | Forced/512 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| fixed | 384 | 384 | 0 | 19.419 | 0.244 | 3861.188 | 16.371 | 0.0000 | 512 |
| cosine | 266 | 380 | 2.083 | 19.573 | 0.246 | 3861.188 | 16.381 | 0.0032 | 504 |
| margin | 170 | 379 | 57.031 | 20.416 | 0.256 | 3861.188 | 16.351 | 0.0246 | 488 |
| stress | 36 | 368 | 35.417 | 20.854 | 0.261 | 3861.188 | 17.595 | 0.1284 | 433 |

**Dory FAIL.** The only median above 20.5 tok/s matched 36 of 384 live tokens. The margin gate kept 379 matches with fixed prefixes and 170 live. All nine fixed-prefix errors from the two conservative rules came on full passes following earlier exits. Freezing the other recurrent state caused ten changes in the alternating test. KV substitution alone caused one.

Live uses three cached 128 token generations. Replay forces the fixed decoder’s generated prefixes. PPL, KL and forced agreement use another 512 WikiText 2 targets with independent cache histories. The stress threshold is the validation median cosine.

To isolate state mismatch, the reference repairs all fourth pass state on alternating exits but still emits the bridge prediction. The table measures the next 64 full passes on identical text. KV copies the third pass attention entries. Dynamic freezes the fourth pass convolution and recurrent state.

| Perturbation | Flips/64 | KL |
| --- | --- | --- |
| repair | 0 | 0.000000 |
| kv | 1 | 0.003609 |
| dynamic | 10 | 0.105222 |
| both | 10 | 0.113454 |

## Guarded board measurements

Uncontrolled laptop. Board only, excluding CPU and RAM. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

The sampler targeted 100 Hz. The short probe captured 68 readings in 0.680 s. Hz uses the first and last samples inside each window. Wh includes setup and teardown. Timed rates exclude those costs. Each stage used the offline guard and a fresh process. The C11 launcher stopped after device cleanup during a shell edit. I ran its board check separately before the next stage.

| Stage | Samples | Hz | Peak MiB | Wh | Live B | Exit MiB |
| --- | --- | --- | --- | --- | --- | --- |
| probe-inputs | 68 | 122.22 | 527.19 | 0.0026 | 0 | 2 |
| loops-A11 | 8776 | 100.24 | 1077.19 | 1.7421 | 0 | 2 |
| loops-B11 | 9698 | 100.21 | 1179.19 | 1.9738 | 0 | 2 |
| loops-C11 | 10201 | 100.22 | 1199.19 | 2.0777 | 0 | 2 |
| qwen-all | 20073 | 100.10 | 4195.19 | 3.7828 | 0 | 2 |
| loops-B22 | 9962 | 100.22 | 1179.19 | 1.9989 | 0 | 2 |
| gemma-text | 17579 | 100.12 | 1963.19 | 3.1431 | 0 | 2 |
| loops-C22 | 10365 | 100.22 | 1199.19 | 2.0919 | 0 | 2 |
| bridge-dory | 29846 | 100.06 | 4173.19 | 6.3573 | 0 | 2 |
| loops-A22 | 8717 | 100.21 | 1077.19 | 1.7393 | 0 | 2 |
| loops-C33 | 10226 | 100.10 | 1199.19 | 2.0772 | 0 | 2 |
| loops-A33 | 8758 | 100.15 | 1077.19 | 1.7380 | 0 | 2 |
| loops-B33 | 9617 | 100.10 | 1179.19 | 1.9588 | 0 | 2 |

The weight-free package passed the AST and binary scans, strict prose check (0 failures, 0 warnings) and all three isolated CPU replays. All 75 manifest entries verified.

SHA256SUMS SHA-256 `6e2dd2aaebc178af8d32af37b9df098a64a50185dc9a4c4c155df6d241e63f78`
