# Continuous stability and exact markets
[PR #14](https://github.com/Foundation-0/verge/pull/14) merged before this update. Its diff is frozen. No duplicate PR or change to main.
Branch `feat/multicell-prestress-stability` now has [8062d1427341e0c1ed8769568b9410b98dfd1821](https://github.com/Foundation-0/verge/commit/8062d1427341e0c1ed8769568b9410b98dfd1821). [Update](https://github.com/Foundation-0/verge/pull/14#issuecomment-7660368505)
[Branch CI](https://github.com/Foundation-0/verge/actions/runs/49028825635) passed in 3m18s on the hosted runner. The [original PR checks](https://github.com/Foundation-0/verge/actions/runs/49019031674) passed.
### Degree-two Gram JSON including masks and precision, zero threshold gap
| m − 1 | 1/2 | 1/4 | 1/16 | 1/64 | 1/256 | 1/1024 |
|---|---:|---:|---:|---:|---:|---:|
| Before, B | 3862 | 3878 | 3931 | 4085 | 4084 | 4373 |
| After, B | 656 | 656 | 659 | 711 | 698 | 701 |
At m = 5/4 the reduction was 5.91×. Warm C11 replay including packing was 10.8× faster in 2D and 10.25× across all 55 3D proofs, with zero fallback.
### Continuous three-torus
| Cells | Cases | Gram | Negative | Missed by 2³ | Missed by 4³ | False stable |
|---|---:|---:|---:|---:|---:|---:|
| Optifab | 30 | 10 | 20 | 20 | 10 | 0 |
| BCC | 30 | 15 | 15 | 15 | 0 | 0 |
| Octet | 30 | 15 | 15 | 15 | 0 | 0 |
| Cubic | 30 | 15 | 15 | 15 | 15 | 0 |
| Total | 120 | 55 | 65 | 65 | 25 | 0 |
The parity trap gave λ = −1/16. All 25 hidden cases had irrational witnesses, including cubic failures at periods 5, 7 and 8.
### Exact prices and unscaled pivots both verified 60/60 LP and 40/40 LCP. Times are median ms for prices / unscaled / HiGHS.
| T | Exact LP + LCP | HiGHS correct LP + LCP | False feasible / infeasible / other | LP ms | LCP ms |
|---|---|---|---|---|---|
| 10 | 12 + 8 | 12 + 8 | 0 / 0 / 0 | .566 / .208 / .864 | .603 / .258 / .829 |
| 30 | 12 + 8 | 10 + 6 | 0 / 3 / 1 | .673 / .290 / .840 | .656 / .300 / .766 |
| 60 | 12 + 8 | 3 + 2 | 10 / 5 / 0 | .693 / .249 / .901 | .663 / .306 / .908 |
| 100 | 12 + 8 | 3 + 2 | 10 / 5 / 0 | .746 / .258 / .918 | .661 / .306 / .902 |
| 150 | 12 + 8 | 3 + 2 | 10 / 5 / 0 | .771 / .269 / .918 | .659 / .309 / .901 |
CPU only, WEIGHTS=0. Three isolated modes, C11 + ASan/UBSan, physics, Lean 65/65 [] and fresh replay passed in parallel in 57.47 s with a warm Lean build. Peak child RSS 803,200 KiB. Hygiene clean.
