# Quantization calibration certificates — 11 December 2026

[Moissanite-Labs/quant-calibration-certs](https://github.com/Moissanite-Labs/quant-calibration-certs) is public under Apache-2.0.
Local and public main contain one commit, `c886f79d8660703dbc2ffb0a28a7d7ff0b3c217d`. Working tree clean.
- 26 reproducible JSONL records cover 6 Hessian, 6 gauge, 9 lattice and 5 packed products.
- Four-column loss 139/576. Three binary64 contrasts cover a zero pivot, output drift and an indefinite Gram.
- Expected squared error fell from 39599/3200 to 7/128. The coupled example has a tight SSE floor of 128/5.
- 36/36 unit tests passed in each of three isolated modes. All 13 scripts produced identical stdout across modes.
- 264/264 verifier mutants killed (100%). 3,190/3,190 distinct corruptions rejected (100%).
- 663 Python oracle cases yielded 24,185/24,185 bit-exact row comparisons, including automatic and fallback dispatch.
- C11 harness passed 1,305 matrices and 66 invalid calls. Address and undefined-behavior sanitizers passed both builds.
- Exact 1.58-bit fixture uses 316 bytes including scales for 1,600 weights with 528 active.
- Single-thread 256 × 2,048 benchmark used 173,114 active entries and 103,560 bytes including scales.
- Median dense-equivalent GOPS reached 3.6344 scalar, 12.5943 AVX2 and 22.2257 AVX-512F/BMI2.
- AVX-512F/BMI2 delivered 21,196.05 GEMV/s, 6.1154× scalar C and 1539.01× dense Python.
- Benchmark peak RSS 22,960 KiB. Largest child peak across clean build, tests, sanitizers and benchmark 142,048 KiB.
- WEIGHTS=0. SHA256SUMS verified all 25 other tracked files. No leaks, bytecode or bare assertions.
- aletheia audit-check PASS locally and on a public clone with 13/13 scripts. Clean source safety scan PASS.
