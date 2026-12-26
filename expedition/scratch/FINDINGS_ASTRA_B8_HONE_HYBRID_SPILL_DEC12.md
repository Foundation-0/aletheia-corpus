# Hone hybrid spill · CPU results
[PR #12](https://github.com/Moissanite-Labs/hone/pull/12) · [0f5e0ab1f0424ab4fbcd65e8122b0f94c3e621ea](https://github.com/Moissanite-Labs/hone/commit/0f5e0ab1f0424ab4fbcd65e8122b0f94c3e621ea) · [CPU passed](https://github.com/Moissanite-Labs/hone/actions/runs/49012866266) · [Lean 103/103 passed](https://github.com/Moissanite-Labs/hone/actions/runs/49012866272)

[Paired results](https://github.com/Moissanite-Labs/hone/blob/0f5e0ab1f0424ab4fbcd65e8122b0f94c3e621ea/studies/latent_core/results.csv) pool depths 16/32/64, 128 draws per seed (17/29/43). Costs are at 64. Times are warmed batch-one medians. Each spill has one restore.

| Suite | Measure | CoT | Direct | GRU | Slots-8 | Hybrid |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| All | Parameters | 30,516 | 30,516 | 30,764 | 29,884 | 30,012 |
| A | OOD % | 99.05 | 25.43 | 24.48 | 100.00 | 100.00 |
|  | FLOPs | 5,096,608 | 5,918,139 | 4,270,000 | 3,803,392 | 3,803,392 |
|  | µs / spills | 9,708.983 / 0 | 357.567 / 0 | 956.665 / 0 | 1,472.403 / 0 | 1,451.024 / 0 |
| A+ | OOD % | 16.93 | 25.26 | 25.26 | 100.00 | 100.00 |
|  | FLOPs | 11,923,360 | 14,137,531 | 8,015,280 | 3,803,392 | 3,803,392 |
|  | µs / spills | 11,196.017 / 0 | 539.615 / 0 | 1,657.555 / 0 | 1,482.449 / 0 | 1,486.378 / 0 |
| B | OOD % | 96.27 | 25.26 | 26.48 | 100.00 | 100.00 |
|  | FLOPs | 5,096,608 | 5,918,139 | 4,270,000 | 3,838,144 | 3,804,096 |
|  | µs / spills | 10,025.639 / 0 | 357.519 / 0 | 941.663 / 0 | 2,611.121 / 0 | 1,941.622 / 0 |
| C | OOD % | 100.00 | 23.70 | 25.43 | 23.70 | 100.00 |
|  | FLOPs | 16,033,280 | 12,957,787 | 7,547,120 | 3,803,392 | 3,772,672 |
|  | µs / spills | 10,108.722 / 0 | 489.139 / 0 | 1,506.319 / 0 | 1,437.866 / 0 | 1,767.377 / 56 |
| **C+** | OOD % | **26.22** | **23.70** | **25.95** | **23.70** | **100.00** |
|  | FLOPs | 33,198,016 | 23,614,299 | 11,292,400 | 3,803,392 | 3,772,672 |
|  | µs / spills | 11,057.765 / 0 | 678.931 / 0 | 2,320.405 / 0 | 1,489.876 / 0 | 1,814.243 / 56 |

- **Gate 1 passed.** Hybrid ran 6.69×, 7.53× and 5.16× faster than CoT on A, A+ and B. C+ gains were 73.78 points over CoT and 76.30 over Slots-8. CoT scored 100% with benign repeats.
- At d = 9 Slots-8 fell to 62.76%. Hybrid scored 21,504/21,504 on each of C and C+ across every integer depth 9–64.
- **Boundary.** C+ at 64 took 22% longer than Slots-8. At 128 both stacks scored 384/384, with 120 spills and restores each, 15 KiB payload and 3,483/3,417 µs (C/C+). The 64 conflicts reach only the first half at 128. Control and first writes are trusted.
- **Parity.** CPU Inductor captured five static probes (depth 4 for A/A+/B and 9 for C/C+), zero breaks, max logit error 0. Exact training replay on all three seeds.
- **Checks.** 25/25 in each mode (-I -B, -I -O -B, -I -B -W error). Study plus tests 80.43 s, 126.09 s including replay, compilation and null diagnostic. Peak sampled tree RSS 977,020 KiB.
- **Audit-check PASS** with safety and host hygiene. Zero secrets, host paths, bytecode caches or bare assertions. WEIGHTS=0.
