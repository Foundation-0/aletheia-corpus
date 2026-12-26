# SmolLM2-135M KV verification · 2026-12-12
[PR #12](https://github.com/Moissanite-Labs/pc-wsc/pull/12) · `1c967442a85182a8e96f27ff4ca25b1dd0948696` · [CI PASS](https://github.com/Moissanite-Labs/pc-wsc/actions/runs/49018843960) · [Results comment](https://github.com/Moissanite-Labs/pc-wsc/pull/12#issuecomment-7658737830)
Across 90 heads, min/p25/median/p75/p90/max raw cosine was 0.4592/0.8271/0.8746/0.8954/0.9107/0.9576 (82 ≥ 0.72). Centered ρ was −0.1446/0.1564/0.3137/0.4417/0.4883/0.6473 (0 ≥ 0.72).
Median static energy was 79.89%. Scalar/channel AR R² medians were 0.0984/0.1124. Centered DPCM lost to stock KIVI on PPL and KL throughout. Neither hybrid nor centered KIVI dominated on both metrics.
Two held-out passages × 1,024 predictions, all 30 layers. Cells give PPL / forward KL (nats) / top-1 agreement (%) / mean attention relative L2. FP32 scored 16.48533 / 0 / 100 / 0.
K keeps FP32 values. KV compresses both. Sealed bpe includes each mean and selector over 15 blocks per prompt and head. [Full results](https://github.com/Moissanite-Labs/pc-wsc/blob/1c967442a85182a8e96f27ff4ca25b1dd0948696/studies/rope_dpcm/SMOLLM.md)

| Cache | Method | 2.3671875 bpe | 3.3515625 bpe | 4.3359375 bpe |
|---|---|---:|---:|---:|
| K | RTN | 99.71484 / 1.7560718 / 32.422 / 1.07801 | 17.80745 / 0.0652879 / 85.156 / 0.26351 | 16.60162 / 0.0103937 / 93.408 / 0.10418 |
| K | KIVI | 19.23840 / 0.1332039 / 78.076 / 0.37629 | 16.68150 / 0.0091131 / 93.506 / 0.10605 | 16.52141 / 0.0017974 / 96.973 / 0.04751 |
| K | Hadamard | 27.79817 / 0.5137295 / 58.203 / 0.67460 | 16.90266 / 0.0247403 / 89.844 / 0.16747 | 16.51638 / 0.0042267 / 96.094 / 0.06946 |
| K | Centered KIVI | 18.66133 / 0.1071269 / 79.932 / 0.31907 | 16.63757 / 0.0076993 / 94.482 / 0.09625 | 16.52302 / 0.0016795 / 97.656 / 0.04347 |
| K | Centered Hadamard | 18.35767 / 0.1118129 / 79.248 / 0.36217 | 16.69897 / 0.0098158 / 93.848 / 0.11617 | 16.55077 / 0.0021933 / 96.924 / 0.05687 |
| K | Raw DPCM | 67.76977 / 1.4025815 / 39.551 / 0.99623 | 17.23272 / 0.0361492 / 87.549 / 0.21678 | 16.47297 / 0.0056334 / 95.117 / 0.08606 |
| K | Centered DPCM | 51.22565 / 1.1003049 / 47.266 / 0.91021 | 16.87449 / 0.0244495 / 91.064 / 0.19052 | 16.52183 / 0.0035805 / 96.240 / 0.07434 |
| K | Hybrid | 18.61056 / 0.1045883 / 81.055 / 0.31754 | 16.64322 / 0.0079871 / 94.531 / 0.09692 | 16.52430 / 0.0017075 / 97.217 / 0.04388 |
| KV | RTN | 127.97734 / 1.9987404 / 30.127 / 1.20208 | 18.02056 / 0.0693652 / 83.984 / 0.28455 | 16.56811 / 0.0103939 / 93.066 / 0.11066 |
| KV | KIVI | 19.54130 / 0.1574523 / 76.025 / 0.45795 | 16.61966 / 0.0117826 / 93.359 / 0.13623 | 16.51522 / 0.0023418 / 96.631 / 0.06006 |
| KV | Hadamard | 31.17955 / 0.5987752 / 55.713 / 0.75670 | 17.04245 / 0.0291484 / 89.014 / 0.18381 | 16.54819 / 0.0044250 / 95.752 / 0.07517 |
| KV | Centered KIVI | 19.13299 / 0.1265594 / 77.686 / 0.40761 | 16.61935 / 0.0108276 / 94.238 / 0.12766 | 16.56525 / 0.0020713 / 97.412 / 0.05579 |
| KV | Centered Hadamard | 18.74412 / 0.1310735 / 78.320 / 0.41625 | 16.72027 / 0.0118949 / 92.969 / 0.13277 | 16.53392 / 0.0025304 / 96.631 / 0.06316 |
| KV | Raw DPCM | 84.38609 / 1.5857459 / 39.404 / 1.09903 | 17.22876 / 0.0393789 / 87.256 / 0.23353 | 16.49758 / 0.0061303 / 94.629 / 0.09328 |
| KV | Centered DPCM | 67.62452 / 1.3775927 / 42.139 / 1.03974 | 16.88357 / 0.0277168 / 89.941 / 0.20856 | 16.52862 / 0.0043864 / 95.898 / 0.08294 |
| KV | Hybrid | 19.12543 / 0.1327004 / 77.979 / 0.41465 | 16.63350 / 0.0105527 / 94.043 / 0.12765 | 16.54602 / 0.0020302 / 97.412 / 0.05585 |

Hybrid DPCM choices out of 2,700 records at 2/3/4 bits were K 55 (2.037%), 75 (2.778%), 78 (2.889%) and KV 55 (2.037%), 80 (2.963%), 78 (2.889%).
Peak CPU RSS was 1,153.2 MiB for the full run and 1,160.4 MiB on repeat verification. Transformers agreed on 2,048/2,048 top-1 tokens, max logit error 0.00006390.
53 tests passed in all three isolated modes. Strict C11, ASan, UBSan, two exact arm repeats, legacy replay and the safety scan passed. Zero secrets, host paths, bare assertions or bytecode caches. WEIGHTS=0. Temporary data removed.
