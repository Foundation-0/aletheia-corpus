# Packed S5 scan on RTX 3080 Laptop
https://github.com/Moissanite-Labs/kernels/pull/41 (OPEN, MERGEABLE)
Branch `feat/packed-s5-nonabelian-prefix-scan` on main
Commit `896020685257f281a6e02b7956e509b883e347ea` verified against the published PR head.
One launch through 2048, three scan passes above it. WEIGHTS=0.
32 rows, 5 warmups and 25 interleaved synchronized batches per seed (17, 29, 43).
Median of seed medians versus fastest serial control (single-threaded C++ lookup). Transfers and allocation excluded.

| L | Packed ms | Serial ms | Packed | Deep incl. matching | Walk incl. matching |
|---:|---:|---:|---:|---:|---:|
| 1024 | 0.006533 | 0.035664 | 5.459054x | 2.842951x | 10.358510x |
| 2048 | 0.007770 | 0.077406 | 9.962162x | 4.284155x | 16.527937x |
| 4096 | 0.015121 | 0.138262 | 9.143707x | 1.123644x | 4.322667x |
| 8192 | 0.021284 | 0.287935 | 13.528237x | 1.803174x | 7.069745x |
| 16384 | 0.032133 | 0.562717 | 17.512121x | 2.088807x | 8.370915x |
| 65536 | 0.112746 | 2.210433 | 19.605423x | 2.322007x | 8.857267x |

1024 cleared 1.5x in every workload. Deep nesting dipped to 1.123644x at 4096.
0/35,203,296 incorrect parallel prefixes (0/176,016,480 wrong images), excluding controls and repeats.
166/166 ordered noncommuting pairs distinguished. 166/166 crossing exits nonidentity. All nested closes restored.
Planted faults caught in 5/5 CPU tests and 5/5 separate CUDA mutations. Unmodified GPU control passed.
Guarded NVML full run including CPU work and warmups used 1066.936 J in 32.413113350 s.
Counter average 32.91680094038236 W. Mean of 3163 power readings 31.370459057856465 W.
Peak sampled VRAM 242.9375 MiB. Released to 1.0625 MiB (2 MiB rounded up), below 50 MiB.
SHA256SUMS, repository CPU CI, existing study check.sh, new check.sh and 3-mode R4 parity passed.
Exact stdout SHA-256 `bf275404bb36e619793b7370324f390887250c326b0da6264b9291688d6caf8c`.
apros strict and duplicate checks passed locally and live, zero warnings. Published README and body matched.
Hosted checks at verification time included 25 SUCCESS.
Confirmed cleanup of `/tmp/wt_kernels_s5_scan` after remote verification.
