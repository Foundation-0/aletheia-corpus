# Grouping tokens before merging them | FALSIFIED
Gate A FAIL. Grammar opener cuts 8358/13570 to 1362/13570, down 83.704235% (needed 90%). CPython PASS 63270/233462 = 0.2710077015 (limit 0.65), raw 0.9258680213.
Gate B FAIL on grammar and CPython at both sizes. Paired two-sided p < 0.01 and gains of 0.030 / 0.015 BPB required against all five controls.
Total bits per original byte, mean ± sample SD for seeds 17, 29, 43, 71, 101. Models have 171,136 and 1,514,656 parameters.

| Arm | Grammar 171k | CPython 171k | Grammar 1.51M | CPython 1.51M |
|:--|--:|--:|--:|--:|
| `l1_baseline` | 1.050090 ± 0.002676 | 2.732781 ± 0.006889 | 1.066875 ± 0.002705 | 2.439258 ± 0.009667 |
| `l2_factored_supersymbol` | 1.069794 ± 0.005459 | 2.755543 ± 0.007143 | 1.075164 ± 0.011212 | 2.474685 ± 0.008927 |
| `l2_entropy_spike` | 1.048745 ± 0.001776 | 2.684021 ± 0.007273 | 1.050958 ± 0.004177 | 2.367807 ± 0.004189 |
| `lhsq_random_class_null` | 1.050814 ± 0.000885 | 3.417501 ± 0.008409 | 1.038344 ± 0.001368 | 3.093442 ± 0.002977 |
| `lhsq_rev_only_ablation` | 1.043516 ± 0.001355 | 3.297664 ± 0.003823 | 1.041572 ± 0.001093 | 2.996741 ± 0.003655 |
| `lhsq_bi_full` | 1.043631 ± 0.001059 | 3.302055 ± 0.004259 | 1.041572 ± 0.001093 | 3.000093 ± 0.004388 |

Full grammar macro + fiber (small, large) is 0.2927016 + 0.7509294 = 1.0436310 and 0.2921734 + 0.7493988 = 1.0415722. Full and reversible maps coincide.
Full CPython macro + fiber is 0.6361436 + 2.6659113 = 3.3020549 and 0.6278091 + 2.3722836 = 3.0000927. Local costs exceed the savings vs Layer 1.
The fiber cost includes the common 64-bit length and four CPython escape bytes. Shared models and dictionaries assumed. No weights saved.
RTX 3080 Laptop GPU, guarded separately at each budget. Verified 120 fits, 20 paired tests, both traces and 627 exact checks in three modes with six planted faults caught.

| Parameters | Samples | Seconds | Mean W | Wh | NVML peak MiB | Torch peak MiB | Exit bytes | Post MiB |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 171,136 | 2,484 | 126.668 | 75.267 | 2.648330 | 705.1875 | 154.6206 | 0 | 2 |
| 1,514,656 | 3,078 | 156.438 | 76.305 | 3.315835 | 721.1875 | 185.2358 | 0 | 2 |

[weft PR 523](https://github.com/Moissanite-Labs/weft/pull/523) OPEN, MERGEABLE, 4/4 required checks PASS (verify, telemetry-browser, dco, papers).
Commit `d8fb229840d783b3e48b5390f7ef68b9d60a0d63`. [Tracker update](https://github.com/Moissanite-Labs/quant/issues/140#issuecomment-8019452371).
[Verified report](verified/STAGE1_VERDICT.json) and [protocol](verified/PROTOCOL.md). SHA256SUMS 11/11 PASS. WEIGHTS=0.
The five large grammar pairs against reversible-only tie exactly. The paired t statistic is undefined, recorded as p=1. The random control uses one fixed frequency-banded shuffle.
