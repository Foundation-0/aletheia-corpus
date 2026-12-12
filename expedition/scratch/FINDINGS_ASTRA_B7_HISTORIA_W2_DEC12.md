# Wave 2 · [PR #6](https://github.com/Foundation-0/hist0ria/pull/6) · [8eee33ed241574bc3686cfa62ab3de57358f3efb](https://github.com/Foundation-0/hist0ria/commit/8eee33ed241574bc3686cfa62ab3de57358f3efb) · [All measurements](https://github.com/Foundation-0/hist0ria/blob/8eee33ed241574bc3686cfa62ab3de57358f3efb/benchmarks_wave2/RESULTS.md)
W2-1 cells give max absolute error / ns per query. W/O means WIN/OBSTRUCTION at 10⁻⁶, 10⁻⁹, 10⁻¹² with a 5% margin against the fastest qualifying alternative.
Shockley scored WWW / WWW / OWW at 4 / 16 / 32 KiB. Bilinear always won on raw speed. Pappus rules out a global chart for the coupled control.

| W2-1 · KiB | PGL12 | Bilinear | Bicubic | Newton12 | Matched |
|---|---|---|---|---|---|
| Colebrook–White 4 | 3.6782e-17 / 62.07 | 0.0004799 / 14.27 | 2.1073e-05 / 31.96 | 5.8652e-14 / 33.42 | OOO |
| Colebrook–White 16 | 3.8828e-17 / 67.11 | 0.00011793 / 14.59 | 9.3992e-07 / 32.23 | 5.8652e-14 / 33.91 | OOO |
| Colebrook–White 32 | 2.3825e-14 / 70.15 | 8.5379e-05 / 17.09 | 6.7732e-07 / 31.90 | 5.8652e-14 / 33.42 | OOO |
| Kepler 4 | 4.61e-16 / 49.53 | 0.0081402 / 8.41 | 0.00084436 / 23.38 | 7.4042e-13 / 62.45 | WWW |
| Kepler 16 | 5.0394e-16 / 64.67 | 0.001978 / 8.46 | 4.2063e-05 / 23.33 | 7.4042e-13 / 63.75 | OWO |
| Kepler 32 | 3.6284e-13 / 55.56 | 0.001978 / 8.68 | 3.7913e-05 / 24.03 | 7.4042e-13 / 61.04 | OOW |

| W2-2 · KiB, zone, max/RMS | Stereo | Equirectangular | Cube | Verdict |
|---|---|---|---|---|
| 4 global Laplacian | 174.23 / 15.48 | 929.25 / 15.743 | 344.89 / 20.939 | WIN |
| all polar K−1 | 0 / 0 | 172.36 / 10.796 | 0.035258 / 0.02019 | WIN |
| 32 global harmonics | 0.029719 / 0.0013702 | 0.011285 / 0.00090849 | 0.018859 / 0.00094965 | OBSTRUCTION |
| 32 global kernel | 0.0094359 / 0.00059335 | 0.0027539 / 0.00027686 | 0.0071006 / 0.00051029 | OBSTRUCTION |
| 32 polar harmonics | 0.031926 / 0.002817 | 0.013866 / 0.00082862 | 0.020754 / 0.0017135 | OBSTRUCTION |
| 32 polar Laplacian | 36.092 / 3.6198 | 656.58 / 3.9679 | 30.153 / 2.8915 | OBSTRUCTION |

| W2-3 · bits, dB at ρ = 0.95 | Values RTN / Had / DPCM | Keys RTN / Had / DPCM / RoPE-DPCM | ρ* values / keys |
|---|---|---|---|
| 2 | 9.399 / 9.395 / 18.995 | 9.410 / 9.247 / 12.798 / 18.949 | 0.73 / 0.73 |
| 3 | 14.511 / 14.468 / 24.230 | 14.428 / 14.317 / 15.970 / 24.330 | 0.72 / 0.72 |
| 4 | 19.732 / 19.605 / 29.530 | 19.539 / 19.451 / 18.555 / 29.631 | 0.72 / 0.71 |

- WIN through 0.99 from the first sampled +3 dB gain over both baselines (step 0.01, synthetic). White OBSTRUCTION at 3 bits, RTN = AR1 = 14.345 dB. Open-loop fell to −11.200 dB.
- PASS locally and on [GitHub](https://github.com/Foundation-0/hist0ria/actions/runs/49012736011) in all three modes. Strict C11, ASan/UBSan and audit-check PASS. Zero secrets, host paths or caches. CPU only, WEIGHTS=0. Parallel replay 31.782 s, peak 257.4 MiB.
