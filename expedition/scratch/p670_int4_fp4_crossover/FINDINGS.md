# P670 x SiliQuant — INT4 vs FP4 (E2M1) Exact-Q Certification

All arithmetic `int`/`fractions.Fraction`; zero floats. Cert: `P670_INT4_FP4_CERT.json`, `all_checks_passed: true`.

## Theorem 1 — crossover
- Uniform[-1,1]: MSE_INT4 = 1/588, MSE_FP4 = 7/1728; FP4/INT4 ratio = 343/144 > 1 (INT4 strictly wins).
- Spike+bulk (bulk uniform on [-r,r], spikes at ±1 exact): crossover r* = (38976 + sqrt(16144128))/56448 ≈ 0.7610 (exact quadratic surd; the defining quadratic on (9/14, 11/14) has non-square discriminant 16144128, so r* is certified in Z[sqrt(D)], not Q).
- r = 2/3 < r*: bulk diff > 0, FP4 strictly beats INT4 (high crest). r = 4/5 > r*: INT4 strictly beats FP4.
- Triangular: INT4 4931/10976 vs FP4 14863/55296 (INT4 wins). Laplace-matched rational histogram: INT4 518925424848847380000/… vs FP4 4653083995203305900448/… (INT4 wins).

## Theorem 2 — FWHT regime flip (d = 16, 32, 64)
- Spiky w = [M, a, a, ...]: before rotation FP4 wins (d=16 witness: FP4 = 0 vs INT4 = 375/49); after w' = H_d w, INT4 wins by >2x (d=16: INT4 240/49 vs FP4 60).
- Dual inversion (d=16): w = [7,6,...,1] (INT4-exact ramp): before INT4 88/49 < FP4 32/9; after H_d w = spread spike, FP4 128/9 < INT4 1408/49. Hadamard does NOT collapse all channels to INT4.

## Theorem 3 — FH-MFQ & PC-WSC (m=12, d=16, H = X^T X, cond = 10^6)
- Totals L_H: pure INT4 516696836/21609 < pure FP4 1958292641/75264; post-FWHT INT4 34592386372853/17287200 < FP4 320929584233/627200.
- Mixed: unweighted MSE 151380883/43218 vs FH-MFQ 1490761/1764 (FH-MFQ strictly lower).
- Witness channel [1, 5/6 x14, 1/10]: Euclidean picks INT4, Hessian picks FP4; L_H INT4 = 1620007/882 vs FP4 = 1669/6 (FH-MFQ strictly better). PC-WSC H + 3/20 I shrinks the decision margin 687332/441 -> 219938209/141120, stabilizing the boundary.

## Receipt
SHA-256 (bit-identical under `python3 -I -B`, `-I -O -B`, `-I -B -W error`):
`de2aab06bdc0735d87e7b7714275cc23cb816b4847532deba290f6cdbe471a40`
