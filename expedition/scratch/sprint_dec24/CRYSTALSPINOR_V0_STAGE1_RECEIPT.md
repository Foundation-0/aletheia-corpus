# CrystalSpinor-0 Stage-1 receipt

**PARTIAL_WITH_DIAGNOSIS**

A1 CrystalSpinor-0 · A2 Local-LLG · A3 Looped-TF + RoPE · A4 gamma=0.
T1 bpb at 128/512. T2 single-needle recall/decoy %. T3 OOD accuracy % at K=4/8/12.

| Arm | Seed | T1 | T2 | T3 | Steps T1/T2/T3 |
|---|---:|---:|---:|---:|---:|
| A1 | 0 | 2.950222382 / 3.006260865 | 9.375 / 9.375 | 29.6875 / 29.6875 / 29.6875 | 114/114/114 |
| A1 | 1 | 3.017439737 / 3.029271455 | 9.375 / 12.5 | 37.5 / 37.5 / 37.5 | 114/114/114 |
| A1 | 2 | 3.091946061 / 3.089640806 | 3.125 / 6.25 | 50 / 50 / 50 | 114/114/114 |
| A2 | 0 | 2.939489288 / 2.984275291 | 9.375 / 9.375 | 29.6875 / 29.6875 / 29.6875 | 114/114/114 |
| A2 | 1 | 3.003766428 / 3.000078088 | 12.5 / 12.5 | 37.5 / 37.5 / 37.5 | 114/114/114 |
| A2 | 2 | 3.036009392 / 3.03134935 | 3.125 / 0 | 50 / 50 / 50 | 114/114/114 |
| A3 | 0 | 2.777225033 / 3.572951954 | 9.375 / 9.375 | 32.8125 / 32.8125 / 32.8125 | 114/114/114 |
| A3 | 1 | 2.874194355 / 3.624238901 | 0 / 0 | 40.625 / 40.625 / 39.0625 | 114/114/114 |
| A3 | 2 | 2.992870295 / 3.869174872 | 6.25 / 6.25 | 45.3125 / 37.5 / 37.5 | 114/114/114 |
| A4 | 0 | 3.06302821 / 3.115682419 | 9.375 / 9.375 | 32.8125 / 32.8125 / 32.8125 | 114/114/114 |
| A4 | 1 | 3.065475867 / 3.096179586 | 9.375 / 9.375 | 37.5 / 37.5 / 37.5 | 114/114/114 |
| A4 | 2 | 3.197974053 / 3.197846098 | 6.25 / 6.25 | 50 / 50 / 50 | 114/114/114 |

Registered gates — G1 NOT_EVALUATED, G2 NOT_EVALUATED, G3 NOT_EVALUATED, G4 NOT_EVALUATED, G5 NOT_EVALUATED.
Provisional seed flags 0/1/2 — G1 F/F/F, G2 F/F/F, G3 F/P/P, G4 —/—/—, G5 P/P/P (P pass, F fail).

Scalar 1-LSB probe on learned PCS rates fixed 24373/65664 with nearest-even and 0/65664 with truncation.
A1 residuals in LSB, max / median range across observed task-seed rows. q115_nearest 2.325e+05 / 0.16699–0.20508 · q115_truncate 2.3249e+05 / 0.36035–0.44727 · w4a8 0.50001 / 0.12227–0.14186.

GPU work 524.1915823 s. Peaks 4883 MiB NVML and 4871684096 B PyTorch reserved. NVML mean 72.01915051 W, peak 80.32 W, energy 37713.00363 J over 523.6524364 s (1048 samples). Final PyTorch 0 B, NVML 2 MiB, compute processes 0.

Training cutoff — time reservation for evaluation.

See the report and verdict JSON for raw counts, losses, calibration and residuals.
