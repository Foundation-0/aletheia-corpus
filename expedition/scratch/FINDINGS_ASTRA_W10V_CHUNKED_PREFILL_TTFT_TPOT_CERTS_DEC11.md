# Chunked prefill verification · 2026-12-11
Public Apache-2.0 · https://github.com/Moissanite-Labs/chunked-prefill-ttft-tpot-certs
Remote main `a0e6bbb16549fe1f80b14f157d22b2ab98732881` matches clean local main and the anonymous clone.
Fresh public clone in /tmp passed make check with OMP_NUM_THREADS=1, then was removed.
Peak RSS 142,604 KiB. All six SHA-256 digests and byte-for-byte regeneration passed.
10,310 JSONL records = 84 accounting + 37 traces + 3 frontiers + 3 bandwidth + 3 drift + 10,180 native.
Independent replay passed 503 events and 822 output gaps with zero residual.
7,812 budgets, 34 Pareto choices, three infeasible dual-SLO pairs, three binary32 reversals.
At B=252 and D=4, modeled worst-gap speedups were 4.9375×, 8.875× and 16.75× versus B=P.
Fractional TTFT increases were 1/79, 1/71 and 1/67 with zero compute idle time.
Strict C11 scalar, AVX2 and AVX-512F agreed on 1,691,138 steps and 273,860 budgets per engine.
2,231 native profiles, 1,017 infeasible, zero differing bits. Scalar fallback passed separately.
Python rejected 696 mutations per mode. Native rejected 56 under both optimized and sanitized builds.
Python 3-mode PASS (`-I -B`, `-I -O -B`, `-I -B -W error`). ASan + UBSan PASS.
Fresh-clone median CPU ns/budget over seven rounds, including step writes, on this host
- Scalar 15.535 (1×)
- AVX2 5.278 (2.943×)
- AVX-512F 2.528 (6.146×)
aletheia audit-check PASS. Extended safety, host hygiene and script checks PASS.
WEIGHTS=0, bare asserts=0, caches=0, leaks=0, safety findings=0.
