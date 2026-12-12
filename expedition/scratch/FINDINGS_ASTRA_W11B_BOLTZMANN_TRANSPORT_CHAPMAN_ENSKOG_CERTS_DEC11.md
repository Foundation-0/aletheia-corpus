# Boltzmann transport verification · 2026-12-11
[Public repository](https://github.com/aska-physical/boltzmann-transport-chapman-enskog-certs) · Apache-2.0 · clean main
Remote commit `dce5918008849ed9b45afb43cab0e40aa1e2bd0b`
- Local and fresh anonymous clone `make check` PASS. Clone removed after clean status.
- Public run took 9.84 s with OMP_NUM_THREADS=1 and peak RSS 164,536 KiB.
- All 8 JSONL files reproduced byte for byte. SHA256SUMS PASS for 2,008 records.
- 157 isotropic tensor components, 181 equilibrium coefficients and 1,197 BGK grid cases had zero residual.
- 5 channel classes, 351 states, 288 strict entropy drops and 63 balanced. All 81 entropic BGK steps passed.
- 294 relaxation cases, 64 gas cases, 39 Knudsen cases, 57 stress cases and 2 binary32 drift witnesses.
- Shear through order four PASS. Gain is neutral at τ=1/2. First Sonine Pr=2/3 and thermal BGK Pr=1.
- Strict C11, ASan and UBSan PASS on scalar, AVX2 and AVX-512F.
- 43,200 D2Q9 nodes and 43,200 rate cases, 29 fields, 32 short lengths, 0 differing bits.
- Rejected 965 Python mutations per mode and 288 native mutations across three paths.
- Public clone medians over 5 samples of 512 calls × 2,048 nodes. Speedups relative to scalar.
- D2Q9 scalar 21.839 ns/node, AVX2 7.38×, AVX-512F 11.25×.
- Rates scalar 4.577 ns/node, AVX2 2.02×, AVX-512F 2.74×.
- Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error` with zero warnings.
- `aletheia audit-check` PASS. Extended audit PASS for 3/3 scripts, 0 leaks, 0 bare asserts, 0 caches, 0 safety findings, WEIGHTS=0.
