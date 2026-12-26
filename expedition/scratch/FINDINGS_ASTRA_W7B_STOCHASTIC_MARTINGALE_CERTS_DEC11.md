# Stochastic martingale certificates

[Public repository](https://github.com/Foundation-0/stochastic-martingale-certs) · Apache-2.0 · clean `main`
Commit `f3682e9d2afcdd0c9cf839771274d576eaf72c23` verified by public clone.

- 163 exact records cover 51 trees, 16 Azuma bounds, 54 ruin walks, 13 doubling horizons, 24 Kelly cases, 2 rounding cases and 3 anticipation witnesses.
- All 60 tests passed per mode. All 16 Python files passed isolated, optimized and warnings-as-errors parity.
- Killed 154/154 source mutants and rejected 1,065/1,065 distinct corruptions.
- The four-leaf martingale has E[Xτ] = X₀ = 1 and tight Doob and Ville bounds at 2. The L² check gives 11/2 ≤ 16.
- Unique Doob drift in the two-step example has A₁ = 1/6 and A₂ = (1/3, 1/3, 1/2, 1/2). Lookahead and forged drift fail.
- Fair ruin gives P(upper) = a/N and E[τ] = a(N−a) via the quadratic martingale. At (2,5) these are 2/5 and 6.
- Truncated doubling has mean 0, almost-sure limit 1 and absolute tail expectation tending to 1.
- Six fair steps give P(S₆ ≥ 3) = 7/64 ≤ exp(−3/4) ≤ 128/269.
- At p = 2/3 the Kelly optimum is 1/3, its advantage over 1/2 is at least 1/64 and the positive zero is (√5−1)/2.
- Binary32 flips 2⁻³² to −2⁻²⁴ and bf16 flips 2⁻¹⁶ to −2⁻⁸.
- C11 passed strict compilation and address/undefined-behavior sanitizers. All 2,384 comparisons per mode agreed bit for bit.
- Sums and maxima on 16,384 paths × 14 steps measured 25.46, 172.08 and 304.32 Mpaths/s for scalar, AVX2 and AVX-512F.
- Median speedups over scalar were 6.76× and 11.95× for paths, 1.29× and 1.27× for drift.
- Clean build and checks peaked at 146,580 KiB child RSS with OMP_NUM_THREADS=1. WEIGHTS=0.
- `aletheia audit-check` PASS. Zero leaks, bytecode caches or bare assertions. All 24 non-manifest files verified by SHA-256.
