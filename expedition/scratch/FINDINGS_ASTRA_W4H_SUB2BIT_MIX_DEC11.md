# Wave 4H · SmolLM2-135M · Dec 11, 2026 · Both registered gates failed
Local main `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4h-sub2bit-mix` at `9a2b2503cf960105ce25d1d1f233f18889e001f8` · [results](../../astra-w4h-sub2bit-mix/ACCURACY.md) · [CPU](../../astra-w4h-sub2bit-mix/native/RESULTS.md)
Prereg SHA-256 `0d7ce462b6c13aab8e2a36faaa02e352a578baa5af28058e5f517ae3bd4c95b2` at `1327a128a686fe95bf5fec7eca2565aa8f87470f`, before one test pass per model.
CPU only, offline. Cal 3ad26b10, val 327bcc47, test 1d570a1d. 96 distinct windows, no shared 16-token spans, 4,064 labels/split.
210 projections, 210 header B. PPL below is validation / test. Scalar LDLQ independently optimized at Fisher’s exact bytes.
| Fisher bpw | Fisher E8 | Oracle bpw | Val-oracle E8 | Scalar |
|---:|---:|---:|---:|---:|
| 2.049958 | 80.77840 / 87.38785 | 2.049929 | 81.53832 / 86.95492 | 100.46926 / 107.56100 |
| 2.249987 | 87.43889 / 87.02187 | 2.249958 | 66.77855 / 72.74181 | 76.04559 / 83.86366 |
| 2.349900 | 65.27982 / 69.62695 | 2.349900 | 63.54882 / 69.28353 | 73.68754 / 80.47804 |
| 2.499871 | 59.91976 / 65.06037 | 2.499871 | 58.11461 / 63.92712 | 65.11576 / 73.06628 |
| 2.749900 | 53.86630 / 58.30897 | 2.749900 | 52.89624 / 58.21003 | 55.23973 / 61.37880 |

Diagonal 2.349958 bpw 65.97394 / 69.55405. Exploratory half-step 2.249987 bpw 67.74377 / 72.46936 after calibration KL spike 3.92 → 0.61.
FP32 36.90742 / 37.89682. Uniform 64 distilled 2.25 82.01929 / 87.66564. Uniform 32 small step 2.50 76.05778 / 82.11654. Q2_K 3.28125 9,225.93239 / 9,050.77761.
F235 31,185,618 B, 1.8373× FP32. Wins /32 vs uniform 64, uniform 32, scalar, Q2_K were 30, 31, 26, 32. F250 won 31, 31, 26, 32.
Best test 58.21003 at 2.749900. No compressed arm below 55 on test. Exact additive DP verified independently across 630 validation substitutions.
F235 down alone added 0.24729 validation nats (62% of allowance), KL 0.24874. Product kurtosis 180.64. Upgrade correlation coupled 0.841, diagonal 0.211.
| C11 VNNI median linear / full tok/s | 1T | 4T | 8T |
|---|---:|---:|---:|
| F235 | 83.72 / 30.24 | 241.55 / 73.68 | 298.09 / 81.04 |
| Uniform 64 distilled | 90.64 / 30.14 | 215.66 / 64.52 | 266.60 / 80.00 |
| Q2_K | 48.61 / 24.24 | 143.01 / 61.20 | 165.16 / 70.48 |
| INT2 WS | 115.95 / 40.85 | 263.60 / 78.46 | 315.69 / 86.76 |

Seven shuffled rounds, shared host load 18.51–19.64. Zero-LUT kernels prebound, indirect tile calls remain. Literal zero dispatch overhead unproved.
Four A8 streams × 3 tokens × 1T/8T vs NumPy, 0 mismatches and 0 ULP. ASan+UBSan clean. 36 C + 40 evidence mutants rejected in all three modes.
Three isolated audits byte-identical. Peak process RSS 581,076 KiB. WEIGHTS=0, zero downloads/remotes/pushes. MIT additions, inherited Apache-2.0 notices.
SHA256SUMS PASS (142 entries), digest `0c1a92cf4c67046a4b25b202f09fe42a048269d1de3dd008b92c34c275584568`.
