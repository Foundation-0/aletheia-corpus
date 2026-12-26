# Rotation certificates · 12 December 2026
[Public repository](https://github.com/Moissanite-Labs/quarot-spinquant-cayley-rotation-certs) · Apache-2.0 · `WEIGHTS=0`
Remote `main` at `27591988fe4a76d5769776a6c6718c57e42bfb87`
Six theorems and 18 counterexample witnesses in seven families, including binary16 and binary32 drift.
Verified 6 Cayley matrices, 8 forward passes, 6 Walsh orders and 6 native fixtures with exact arithmetic.
Fresh anonymous clone passed `OMP_NUM_THREADS=1 make check` including all three Python modes, SHA256SUMS, C11, ASan and UBSan. Clone removed.
Scalar, AVX2 and AVX-512F matched on 24,576 synthetic blocks with 0 differing bits.
Source mutations killed 22/22 Python and 12/12 native (100%).
Seven-trial CPU-time medians relative to scalar on the verification host, in order FWHT / Cayley apply / squared peak and energy.

| Width | AVX2 | AVX-512F |
|---:|---|---|
| 16 | 5.98× / 8.44× / 2.79× | 8.12× / 11.21× / 2.99× |
| 32 | 9.54× / 7.44× / 5.05× | 10.38× / 10.72× / 5.41× |
| 64 | 10.16× / 9.70× / 5.63× | 11.37× / 11.22× / 6.64× |

`aletheia audit-check` PASS locally and in the clone. Both scripts passed all modes. Zero bare assertions, warnings, caches, leaks or safety findings.
