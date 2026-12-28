# GPU Strike 5 | RTX 3080 Laptop GPU, SM 86
Offline runs. No weights written. The 100 Hz NVML board readings exclude CPU and RAM. Uncontrolled laptop thermals, fan speed and power limits can alter energy readings. The maximum sample gap was 0.832 s across stages and 10.13 ms during decode. Stage costs include setup and cleanup, normalised by workload count. Decode columns use timed runs only.

| Stage | s | Hz | W | Wh | J/tok / tok/J | Torch / board MiB | Live B | Exit MiB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| bridge-dory | 60.86 | 100.37 | 32.82 | 0.55491 | 0.650288 / 1.53778 | 2940.2 / 3479.2 | 0 | 2 |
| gemma-text | 65.66 | 100.16 | 58.46 | 1.06624 | 0.0585704 / 17.0735 | 1018.3 / 1619.2 | 0 | 2 |
| loops-A | 191.69 | 100.08 | 75.23 | 4.00562 | 0.000451238 / 2216.12 | 271.3 / 819.2 | 0 | 2 |
| loops-B | 356.15 | 100.09 | 77.94 | 7.71072 | 0.000868456 / 1151.47 | 432.7 / 1001.2 | 0 | 2 |
| loops-C | 388.99 | 100.06 | 77.97 | 8.42490 | 0.000948712 / 1054.06 | 450.7 / 1021.2 | 0 | 2 |
| parity-qwen | 16.68 | 101.27 | 37.27 | 0.17268 | 0.607079 / 1.64723 | 1582.2 / 2189.2 | 0 | 2 |
| qwen-all | 119.75 | 100.15 | 70.50 | 2.34514 | 0.38236 / 2.61534 | 3402.1 / 4045.2 | 0 | 2 |

## Frozen Dory 2.0 4B v4
2,048 validation pairs fit each map. A separate 512 validation positions set the thresholds. Test has 512 positions. Gate cells show test flips / mean passes / recurrent steps saved in percent.

| Dory map | Top 1 % at passes 1 / 2 / 3 | KL | PPL | Margin 0 | Clock 0 | Oracle % |
| --- | --- | --- | --- | --- | --- | --- |
| identity | 0.000 / 1.562 / 5.273 | 7.935 / 7.541 / 6.346 | 35257.288 / 26074.323 / 8094.334 | 3 / 3.9902 / 0.244 | 0 / 4.0000 / 0.000 | 1.758 |
| orthogonal | 12.695 / 8.398 / 21.875 | 5.382 / 7.121 / 3.836 | 2986.963 / 19781.070 / 595.390 | 0 / 4.0000 / 0.000 | 0 / 3.9961 / 0.098 | 13.818 |
| ridge64 | 52.344 / 55.859 / 64.648 | 1.185 / 1.013 / 0.620 | 34.313 / 29.995 / 20.033 | 0 / 3.9414 / 1.465 | 0 / 4.0000 / 0.000 | 43.604 |
| ridge256 | 59.961 / 62.695 / 67.773 | 0.827 / 0.701 / 0.425 | 23.976 / 21.653 / 16.349 | 0 / 3.8066 / 4.834 | 1 / 3.9766 / 0.586 | 48.730 |

Rank 256 crosses 60% on passes two and three. The fitted rotation reached 21.88% at best. Full PPL is 11.178. The margin gate saves an estimated 10.400% at one flip and 14.600% at three. The estimate excludes prefix effects and repeated output layers.

## Matched training and depth
A uses final loss, B adds damping and auxiliary losses, C adds a unit sphere. All saw the same 31,948,800 training targets. B and C exceeded five minutes to keep the token count fixed. Each split scores 4,096 predictions. Decode checks once after pass two.

| Arm | Train s | Val 4 / test 4 / test 8 PPL | Mean ratios 2 / 3 / 4 | Certified | Fixed tok/s / tok/J | Adaptive tok/s / tok/J |
| --- | --- | --- | --- | --- | --- | --- |
| A | 182.4 | 93.616 / 146.669 / 499.919 | 0.6397 / 0.7503 / 0.7918 | 0 / 4.0000 / 0.000 | n/a | n/a |
| B | 343.7 | 103.770 / 151.516 / 151.511 | 0.1000 / 0.1000 / 0.1000 | 0 / 2.7676 / 30.811 | 2392.56 / 40.0473 | 2294.74 / 39.8813 |
| C | 373.9 | 96.374 / 153.453 / 153.454 | 0.0997 / 0.1000 / 0.1000 | 0 / 2.9062 / 27.344 | 2138.79 / 37.1994 | 2078.96 / 36.3246 |

A already took smaller steps on average. B stabilises depth and costs 3.30% in fourth pass test PPL. B saves certified steps but slows decode by 4.09%. This intervention bundles multiple changes at one seed. The exploratory C check after pass three exited on 844 of 1,024 generated tokens. All tokens matched. Throughput and efficiency rose from 2137.42 to 2215.63 tok/s and from 38.080 to 39.087 tok/J.

Validation budgets of 0, 5 and 10 flips can be exceeded on test. These rules are empirical.

| Model | Margin 0 | Margin 5 | Margin 10 | Clock 0 | Clock 5 | Clock 10 |
| --- | --- | --- | --- | --- | --- | --- |
| A | 0 / 3.9297 / 1.758 | 8 / 3.7773 / 5.566 | 10 / 3.7559 / 6.104 | 0 / 3.9238 / 1.904 | 9 / 3.7383 / 6.543 | 14 / 3.6250 / 9.375 |
| B | 1 / 2.2324 / 44.189 | 11 / 1.7363 / 56.592 | 16 / 1.4902 / 62.744 | 4 / 1.9688 / 50.781 | 11 / 1.4062 / 64.844 | 19 / 1.2598 / 68.506 |
| C | 1 / 2.4590 / 38.525 | 4 / 2.0508 / 48.730 | 9 / 1.8398 / 54.004 | 3 / 2.0312 / 49.219 | 7 / 1.5723 / 60.693 | 9 / 1.3984 / 65.039 |

## Qwen2.5 1.5B Instruct and Gemma 4 E2B it
Qwen uses 4,096 predictions, 196 projections and five graph runs. Gemma streams 205 active projections over 32 windows. Bits count projection payload. Top 5 measures set overlap.

| Model | Arm | Bits | PPL | KL | Top 1 % | Top 5 % | Graph tok/s / tok/J |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Qwen | fp16 | 16.0000 | 8.206991 | 0.0000000 | 100.0000 | 100.0000 | 85.41 / 1.0711 |
| Qwen | adaptive | 4.2500 | 8.721425 | 0.0664485 | 89.2090 | 86.5820 | 131.47 / 1.7386 |
| Qwen | nf4 | 4.2500 | 8.643149 | 0.0735265 | 87.6465 | 85.3271 | 131.39 / 1.7348 |
| Qwen | v4 | 4.2500 | 8.819802 | 0.0757479 | 86.8652 | 85.5225 | 133.80 / 1.7349 |
| Qwen | protected | 4.3364 | 8.728708 | 0.0675683 | 87.9395 | 86.1035 | 133.22 / 1.7213 |
| Gemma | bf16 | 16.0000 | 185.371271 | 0.0000000 | 100.0000 | 100.0000 | n/a |
| Gemma | nf4 | 4.2500 | 172.391048 | 0.3145299 | 78.5889 | 77.7087 | n/a |
| Gemma | v3 | 4.2500 | 175.935474 | 0.3565081 | 76.7273 | 76.3965 | n/a |
| Gemma | v4 | 4.2500 | 175.357036 | 0.3030865 | 78.7292 | 78.1348 | n/a |

The Qwen gate failed. Protecting 23 matrices used 4.348 bits including signs and tables. It beat NF4 on KL, agreement and speed but lost on PPL and tok/J. Gemma v4 won packed KL and agreement. NF4 won PPL.

All 60 hashes and three CPU replay modes passed. Both prose checks passed cleanly. No bare Python asserts. Both CUDA sources compiled with warnings as errors. Index products use 64 bit sizes. CodeQL was unavailable.
Manifest SHA-256 `153a8d882bb74e599a82c9499299c94dff8a58e41ef0cfe652e44dec747ea63e`.
