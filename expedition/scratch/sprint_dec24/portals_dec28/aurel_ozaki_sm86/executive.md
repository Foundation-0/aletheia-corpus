# Astra Aurel | SM 86 decision | 28 December 2026
**No release.** Retain the chunked three-product kernel as a precision reference. The [audit package](deliverable/README.md) contains measurements, independent source and replay checks. No PR opened.
Aurel HEAD `2b9d852e83f026798c3397abb9b5dd516ca55122` · q8 SHA-256 `a4c566ff5e87becccba6cb5a5d852366d7f3c92b87c614cd58f4ff2b1c272527`
CPU replay verified 962W/124D/914L over 2,000 games, **51.20%**, paired 95% CI [50.051,52.349]%. The artifact uses 44 state features, rank-8 rays and two parameter sets over four steps.
| Gate | Decision | Measured evidence |
|---|---|---|
| K-A1 | Absolute pass, combined fail | Oz3 worst relative L2 3.867509e-7. Heavy TF32/Oz3 error >771× at M≥8 (16/16), >100× at M1 in 0/4. Long reduction worst 1.978898e-5. |
| K-A2 | Fail | M≥64 joint wins 0/16 each. Median Oz2/Oz3 time vs SGEMM 1.905×/2.593× and GFLOP/J 0.540×/0.399×. At M1 time 2.286×/3.561×. |
| K-A3 | Fail | Tail adds 7.4592% projection bytes and 8.0403% time. PPL misses 8.64. Heavy output L2 0.0633724 → 0.0622458. Dory settled M1 81.3231 → 93.5539 µs. |
| B | Dense wins | Three-seed accuracy at 19,620 B wave / 19,588 B MLP. Damped 80.1463%, dense 92.1519%, undamped 80.1219%, permuted 57.9302%. |

| Qwen 4,096 targets | PPL | KL | Median µs | tok/J |
|---|---|---|---|---|
| LUT-4 | 8.7214247 | 0.06644847 | 7574.85 | 1.6722 |
| LUT-4 + residual | 8.7385218 | 0.06421536 | 8183.89 | 1.5539 |
| LUT-4 + norm control | 8.7346706 | 0.06423786 | 8193.42 | 1.5477 |
| NF4 | 8.6431492 | 0.07352649 | 7689.60 | 1.6270 |

| RTX 3080 Laptop 8 GiB | s | nvml_avg_power_w | energy_j | Peak MiB |
|---|---|---|---|---|
| Synthetic 280 cells | 125.820 | 77.892 | 9800.312 | 1316.9375 |
| Qwen transfer | 67.742 | 74.010 | 5013.598 | 3656.9375 |
| Dory v4 | 10.467 | 62.513 | 654.335 | 1308.9375 |
| Qwen real GEMM | 19.957 | 63.022 | 1257.710 | 3296.9375 |
| Context replay | 53.031 | 71.052 | 3767.982 | 3656.9375 |
| Settling check | 62.958 | 77.153 | 4857.351 | 1308.9375 |

NVML samples cover the board, including setup in this table. Rates use timed windows. Short readings lag. Qwen replays one cached position. All runs exited at 0 torch bytes and 1.0625 MiB used. Final idle 2 MiB, 0%.
[Tables](deliverable/RESULTS.md) · [Full grid](deliverable/bench.csv) · [Manifest](deliverable/SHA256SUMS) SHA-256 `3f0b9aa234c877444813b1b5f504c807ca40f2b74454fc5f5a5304fbbed30019` · 29/29 · R4 identical · apros 0/0.

