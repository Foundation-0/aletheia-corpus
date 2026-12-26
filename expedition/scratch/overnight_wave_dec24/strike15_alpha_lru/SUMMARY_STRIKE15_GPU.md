# Recency pointers and Layer 2 | FALSIFIED
Gate A FAIL on CPython. Ratio 102721/233462 = 0.439990 ≤ 0.72. Hits 35519/154384 = 23.0069% < 50%, misses 118865. F=16, K=16.
Grammar ratio 7949/47302 = 0.168048, 18531 hits (81.8977%), 4096 misses. F=10, K=16. Calibration used training only.
Gate B FAIL. Results by corpus and size are grammar 171k PASS, CPython 171k FAIL, grammar 1.51M FAIL, CPython 1.51M FAIL. Paired two-sided p < 0.01, grammar margin 0.05 BPB.
Total bits per original byte, mean ± sample SD across 17, 29, 43, 71, 101. Both sizes include every head.

| Arm | Grammar 171k | CPython 171k | Grammar 1.51M | CPython 1.51M |
|:--|--:|--:|--:|--:|
| `l1_baseline` | 0.395771 ± 0.006659 | 2.732781 ± 0.006889 | 0.378750 ± 0.006434 | 2.439258 ± 0.009667 |
| `l2_supersymbol` | 0.439015 ± 0.023991 | 2.755543 ± 0.007143 | 0.439102 ± 0.036159 | 2.474685 ± 0.008927 |
| `l2_entropy_spike` | 0.393228 ± 0.005701 | 2.684021 ± 0.007273 | 0.354150 ± 0.001053 | 2.367807 ± 0.004189 |
| `lhsq_anon_spatial` | 0.611986 ± 0.002066 | 3.302055 ± 0.004258 | 0.580849 ± 0.001588 | 3.000093 ± 0.004388 |
| `alpha_lru_only` | 0.324430 ± 0.001773 | 3.345116 ± 0.008361 | 0.321607 ± 0.001688 | 3.118082 ± 0.002429 |
| `alpha_lru_l2` | 0.310359 ± 0.000548 | 3.290527 ± 0.006804 | 0.314456 ± 0.002764 | 3.057878 ± 0.003878 |

On CPython, merging changed the cost relative to pointers alone by -0.054589 BPB at 171k and -0.060204 at 1.51M. Compared with entropy routing, the changes were +0.606506 and +0.690071 BPB.
Grammar at 1.51M missed the entropy margin with a gain of 0.039694 BPB (p = 2.64235e-06).
Merged CPython macro + recovery including 96 bits overhead is 1.537507 + 1.753019 = 3.290527 and 1.515613 + 1.542265 = 3.057878 BPB.
Ideal model costs assume shared weights and codebooks. The exact cyclic threshold does not generalise to all access orders.
Guarded RTX 3080 Laptop GPU. All 120 fits, 20 paired comparisons, both traces and byte round trips verified.

| Parameters | NVML samples | Seconds | Mean W | Wh | Device peak MiB | Torch peak MiB | Exit bytes | Post MiB |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 171,136 | 2,629 | 135.724 | 71.857 | 2.709067 | 1045.1875 | 480.3379 | 0 | 2 |
| 1,514,656 | 3,299 | 169.711 | 72.977 | 3.440291 | 927.1875 | 348.5156 | 0 | 2 |

Three exact modes agree, eight planted faults caught. [Report](verified/STAGE1_VERDICT.json) and [README](verified/README.md). SHA256SUMS PASS. WEIGHTS=0.
[weft PR 524](https://github.com/Moissanite-Labs/weft/pull/524) OPEN, MERGEABLE. Required checks 4/4 PASS (verify, telemetry-browser, dco, papers).
Commit `5ccc6a06a2df5b80e4a67003088bf776fabcf90e`. [Tracker update](https://github.com/Moissanite-Labs/quant/issues/140#issuecomment-8019764940).
