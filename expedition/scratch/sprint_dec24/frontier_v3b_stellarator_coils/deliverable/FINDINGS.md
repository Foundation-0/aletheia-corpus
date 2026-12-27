# Round 1 record of the vacuum coil comparison

The tables preserve the original values for comparison. [Round 2](R2_AUDIT_FINDINGS.md) supersedes the interpretations below, including the length claim, the transform convention and the optimisation comparison.

**Result.** An 8-coil set (2 coil shapes) matches the quasisymmetry of a 16-coil set (4 shapes) found by the same solver, with 29 to 32% less total conductor length and the same coil-to-plasma clearance. The price is twice the current per coil and 2.3 times the peak force per length. It is not more tolerant of coil errors.

All sets: 2 field periods, aspect ratio 5.91, edge iota 0.420, R0 = 1 m, B0 = 1 T, vacuum, filament coils. [converged 3D Biot-Savart, DOP853, 200 turns, rtol 1e-10]

| coil set | coils / shapes | edge f_QS | kmax R0 | d_plasma / R0 | d_coil / R0 | total length / R0 | well (V' drop) | iota axis to edge | force MN/m |
|---|---|---|---|---|---|---|---|---|---|
| **new, 8 coils** | 8 / 2 | 0.235% | 3.00 | 0.351 | 0.099 | 63.3 | 0.81% | 0.425 to 0.420 | 1.22 |
| new, 8 coils, wide gap | 8 / 2 | 0.322% | 3.51 | 0.400 | 0.099 | 63.2 | 0.65% | 0.418 to 0.420 | 1.39 |
| 16 coils, curvature cap 3 | 16 / 4 | 0.300% | 3.01 | 0.351 | 0.099 | 92.6 | 0.48% | 0.427 to 0.420 | 0.54 |
| 16 coils, curvature cap 5 | 16 / 4 | 0.246% | 4.31 | 0.350 | 0.099 | 89.7 | 0.49% | 0.415 to 0.420 | 0.52 |
| 16 coils, two-stage | 16 / 4 | 0.310% | 5.09 | 0.336 | 0.093 | 87.0 | 0.56% | 0.406 to 0.420 | 0.54 |
| 8 coils, two-stage | 8 / 2 | 0.604% | 5.09 | 0.331 | 0.093 | 64.0 | 0.59% | 0.399 to 0.419 | 1.20 |
| 4 planar + 4 shaped | 8 / 2 | **1.163%** | 4.57 | 0.351 | 0.091 | 64.0 | 0.44% | 0.456 to 0.420 | 0.97 |


- Every set has V'' < 0 (V' falls outward at each traced step) and closed nested surfaces on 4 traced lines (puncture misfit below 1e-3 R0). A 15-radius iota scan reaches 1.08 of the edge radius with no line lost.

- Caps: every single-stage set allows 8.0 R0 per coil (longest used: 8.0 new, 6.0 for 16 coils). The two-stage 16-coil row had a tighter 5.5 cap, so the fair comparison is with the two single-stage 16-coil rows.

- Doubling the coil quadrature changes the field on the plasma surface by less than 2e-8 relative.

**Coil errors.** [perturbation Monte Carlo, 12 samples per cell, pass = confined, misfit < 5e-3 R0, f_QS < 1%]

| rms displacement / R0 | new, 8 coils | 16, cap 3 | 16, cap 5 | 16, two-stage |
|---|---|---|---|---|
| 0.002 | 12/12, median 0.26% | 12/12, 0.31% | 12/12, 0.26% | 12/12, 0.32% |
| 0.005 | 12/12, 0.34% | 12/12, 0.34% | 12/12, 0.32% | 11/12, 0.39% |
| 0.010 | 12/12, 0.52% | 12/12, 0.47% | 12/12, 0.48% | 10/12, 0.58% |

**Theory.** [exact symbolic, plus numerical checks] Torsion bound |iota| <= (L/2pi) rms(torsion) at any amplitude (integration step on paper). For weakly shaped single-harmonic axes, iota / (B20var max|torsion|) tends to (2N^2-1)/(2(N^2-1)), free of eta and B2c. The limit is not a finite-amplitude bound: a shipped axis has iota = 0.42, V'' < 0 and B20var below 1e-7. [numerical]

**What did not work, and limits.**

- Making half the coils planar costs a factor of 5 in f_QS under these caps and misses the 1% target. This is an optimizer outcome, not a proven obstruction.

- Few-coil single-stage designs already exist in public databases such as QUASR. No comparison with them was made, so novelty and Pareto optimality are not claimed. The coil sets were not built from the flat-B20 axis.

- Optimizations were stopped at about one minute each from a few starts; longer runs could improve any row, including the 16-coil ones. At a smaller plasma gap (0.28 R0) the solver found a 16-coil set at 0.16%, not field-line checked.

- Vacuum only: no finite pressure, bootstrap current, alpha-particle tracing or epsilon_eff. Coils have no thickness. Lean lemmas are a plan, not compiled.

The [replay instructions](README.md) cover both rounds.
