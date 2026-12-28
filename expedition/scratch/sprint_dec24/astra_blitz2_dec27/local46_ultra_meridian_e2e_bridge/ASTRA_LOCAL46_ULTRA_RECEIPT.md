# Meridian verification receipt

Ten seeds per task used 200 training examples each, all at most 16 tokens. Each entry counts whole answers out of 8,000, with 200 held-out trials per seed and task. Each of the four settings in the second column attained the stated count.

| Tokens | Full, soft, guarded 3 and guarded 4 | Attention | Perceptron | Uniform 3 | Uniform 4 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 8000 | 333 | 268 | 517 | 1495 |
| 32 | 8000 | 329 | 285 | 625 | 1651 |
| 64 | 8000 | 312 | 256 | 653 | 1764 |
| 128 | 8000 | 309 | 296 | 680 | 1771 |
| 512 | 8000 | 327 | 295 | 647 | 1765 |
| 1024 | 8000 | 339 | 272 | 667 | 1797 |
| 2048 | 8000 | 344 | 276 | 691 | 1747 |

Both guarded rates scored 2000/2000 per domain at 2048. W80 served 10 fits and VQ served 30. The complete files averaged 2.6000 and 3.6340 bits per weight. All 80 passed the margin test. The original minimum gap was 6.622001 and maximum score changes were 2.230062 and 0.881060.

Uniform rounding changed routes in 39/40 and 35/40 fits. Rounding the gated head on the joint maximum gave 267 and 1558 correct at 2048. An independent head scale and clipped uniform rounding each restored 8000 at both rates.

| Tokens | C++17 forward / cached stream / batch, million tokens per second | Peak array MB in the same order |
| ---: | --- | --- |
| 1024 | 36.750 / 331.351 / 66.314 | 0.668032 / 0.008824 / 0.025256 |
| 4096 | 90.686 / 255.092 / 60.022 | 0.680320 / 0.033400 / 0.098984 |
| 8192 | 107.549 / 192.224 / 90.883 | 0.711576 / 0.066168 / 0.197288 |

Strict compilation and ASan/UBSan passed. The largest finite difference error was 2.558 × 10⁻⁹. Numerical updates agreed within 8.37 × 10⁻¹⁴. All 84,000 scores and 360 probe answers matched.

Lean 4.37.1 passed the warning-free build and `--fresh` replay. All 143 theorems have zero axiom dependencies, including 120 score table checks. The proof covers these fixed vocabularies and assumes the specified operations.

All 150 entries in `SHA256SUMS` passed. The manifest digest is `7a34cd42df43a4d7554ea2b75ad1b22bd8409396f5b14b717410a61ae506cee2`. The strict apros and duplicate checks returned zero failures and zero warnings.
