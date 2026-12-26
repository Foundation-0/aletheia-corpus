# LOP3 quadrature and fixed-order ReLU² on RTX 3080

- [Open PR #44 to main](https://github.com/Moissanite-Labs/kernels/pull/44). Local, remote and live PR head `6921654a126dca447146ffebf483b54b8f69bc6f`.
- **GPU parity passed.** 0 mismatches on 3,126 original planes, 7,776 adversarial planes and 256 bytes. Baseline and observer outputs matched. The W4/W8 smoke matched 160 BF16 outputs and 20 compacted index lists.

| Windows | p50 throughput ratio (>1.2×) | Shadow p50 overhead | Shadow p95 overhead (<1%) | Paired p95 overhead |
| ---: | :--- | ---: | :--- | ---: |
| 1,024 | 1.000000000× (Fail) | 0.0000% | 0.000000% (Pass) | 25.0000% |
| 65,536 | 1.032258160× (Fail) | 20.0000% | 0.000000% (Pass) | 20.0000% |
| 1,048,576 | 1.017391253× (Fail) | 0.9346% | 0.925920% (Pass) | 1.8692% |

| ReLU² | Launches with changed winners, fixed / atomic | Fixed / atomic p50 and p95 latency |
| :--- | :--- | :--- |
| W8 | 0/100 vs 99/100 | 166.912/177.152 vs 14.288/14.336 µs |
| W4 | 0/100 vs 99/100 | 144.384/145.120 vs 12.288/13.312 µs |

- Changed winners are relative to the first launch. Fixed order also matched the oracle on 100/100 launches per layout. Both atomic arms had at least one wrong winner in 100/100 per layout. The same serial reducer with atomic compaction changed winners on 99/100 per layout.
- NVML logged 7 readings at roughly 100 ms intervals. Power 13.230–18.215 W, temperature 54–56 °C, peak GPU use 93%, peak allocated VRAM 261,029,888 B. One-second power readings can span multiple arms.
- **Teardown passed.** PyTorch 0 B allocated and 0 B reserved. NVML 1,114,112 B in use. `nvidia-smi` 2 MiB, 0 compute processes.
- The three isolated CPU modes each passed 134,608 checks with identical output. Committed `sha256sum -c --strict SHA256SUMS` passed 7/7. Manifest SHA-256 `82b327cf77c4a8a9474748956a7cc5493c76215934e3b52cbaaf4236c1901df1`.
- Public prose and live PR readback passed apros with 0 errors and 0 warnings. WEIGHTS=0. Bare assertions and Lean builds 0. The commit skipped repository workflows that would build Lean. Managed CodeQL ran separately.
- Shadow timings cover the synthetic device observer. FP16 and acquisition-to-export integration gates remain unmeasured. [Raw JSON and telemetry](wave2_prep/lop3_mu4_prep/rtx3080_bench_results.json)
