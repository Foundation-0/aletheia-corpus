# Corrosion, passivation and cathodic protection · 12 December 2026
[Public repository](https://github.com/aska-physical/corrosion-tafel-evans-passivation-certs) · Apache-2.0 · WEIGHTS=0
Remote `main` at `92b92dbf78da89984f1425e18bb8b83fae852105` matches the clean local tree and anonymous clone.
11 theorems and 7 counterexamples across Evans and Faraday (3/1), Stern–Geary (3/0), area ratio (2/1), passivation (1/2), protection (2/2) and binary32 (0/1).
At 0.1 mV the deliberately small exponential coefficients give zero rounded current and exact slope 3/4194304 A m⁻² V⁻¹. The control stays positive.
The anonymous clone passed `OMP_NUM_THREADS=1 make check` and was removed. All three isolated modes reproduced six certificates, the Evans diagram and SHA256SUMS byte for byte.
Strict C11, ASan and UBSan passed. The oracle, scalar, AVX2 and AVX-512F differed by 0 bits across 16,399 designs × 8 words and suffixes of length 0–33.
Python killed 289/289 mutations (24 source changes, 265 fields). Native killed 30/30 source mutations. Both rates were 100%. All 35 invalid fixtures were rejected.
Seven-trial CPU-time medians in the clone for 512 repeats per block on one thread were 46,122 µs scalar, 12,464 µs AVX2 (3.700×) and 10,240 µs AVX-512F (4.504×).
`aletheia audit-check` PASS locally and in the clone. Four scripts passed all three modes with 0 bare assertions, 0 warnings, 0 `__pycache__`, 0 leaks and 0 safety findings.
