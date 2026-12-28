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

