# Wave 3 verification on one i9-11900H core
[PR #6](https://github.com/Foundation-0/hist0ria/pull/6) · [`1baa646c6a93734420ef6eb13a73a97872a53742`](https://github.com/Foundation-0/hist0ria/commit/1baa646c6a93734420ef6eb13a73a97872a53742) · [CI](https://github.com/Foundation-0/hist0ria/actions/runs/49020948473) — 3/3 passed.
[Measurements and operation counts](https://github.com/Foundation-0/hist0ria/blob/1baa646c6a93734420ef6eb13a73a97872a53742/benchmarks_wave3/RESULTS.md) and the [PR update](https://github.com/Foundation-0/hist0ria/pull/6#issuecomment-7659060816) use a separate 15.072 s run with native C11 and MPFR.

**Zolotarev** — all sampled log₁₀ κ crossings, first entry gives κ* as an exponent. Left beats NS and SVD/eigh. Right beats both plus Polar Express by ≥5%. A dash means no crossing.

| Task | n | 1e−2 | 1e−3 | 1e−6 | 1e−12 |
|---|---|---|---|---|---|
| polar | 64 | 2,3,4 / – | 2,3 / – | 3 / – | – / – |
| polar | 128 | 1,2,3 / 3 | 2,3 / 3 | 1 / – | – / – |
| polar | 256 | 1,2,3,6 / 2,3 | 1,2,3,6 / 3 | – / – | – / – |
| white | 64 | 1,2,3,4,5,6 / 5,6 | 1,2,3,4,5,6 / 5,6 | 1,2,3,4,5,6 / – | 1,2,3,4 / – |
| white | 128 | 1,2,3,4,5,6 / 1,2,3,4,5,6 | 1,2,3,4,5,6 / 2,3,4,5,6 | 1,2,3,4,5 / 2,3,5 | 1,4 / 1,4 |
| white | 256 | 1,2,3,4,5,6 / 1,2,3,4,5,6 | 1,2,3,4,6 / 1,2,3,4,6 | 1 / 1 | – / – |

At n = 128, κ = 10⁴ and ε = 10⁻³, whitening took 1.116 ms with Z10, 3.518 NS, 1.599 PE and 1.687 eigh. Z won 5/72 polar and 32/72 whitening cells.

**Gauss LNS32, 16 KiB** — 2,048-way softmax max KL 2.11e−14 nats, 9.822 vs 3.728 ns/element FP32. Signed GEMV 6.673 vs 0.732 ns/term FP32 FMA. Both OBSTRUCTION.
Viterbi WIN without LUT, 0.544 vs 0.697 ns/edge log FP32, max 4.62e−6 nats. All 64 unscaled FP32 chains underflowed. Forward 2.213 vs 10.015 log FP32 and 0.768 scaled FP32, OBSTRUCTION.

**Activations** — ns/element over [−8,8] in nested / Padé / Horner / Estrin / libm order. All cleared 1e−6 FP32 and 1e−12 FP64. Tail verdicts agreed.
- tanh WIN Padé — FP32 2.243/0.595/5.004/4.470/6.942, FP64 10.245/1.762/8.025/6.675/13.502.
- erf OBSTRUCTION — FP32 16.996/11.107/5.904/5.668/7.545, FP64 57.572/18.995/8.300/6.683/28.523.
- GELU OBSTRUCTION — FP32 14.647/7.484/5.744/5.332/14.120, FP64 39.462/16.691/10.886/7.857/70.502.

All four certificate checks, byte comparisons, controls, 13 Wave 2 and 16 Wave 3 tests passed under `-I -B`, `-I -O -B` and `-I -B -W error`.
Combined parallel replay 50.736 s, sampled peak aggregate RSS 786,588 KiB (10 ms polling), cgroup peak 508,645,376 bytes. Strict C11 and both full ASan/UBSan runs passed.
`aletheia audit-check --safety-scan .` passed. Zero leaks, host paths, bare assertions or bytecode caches. CPU only, WEIGHTS=0.
