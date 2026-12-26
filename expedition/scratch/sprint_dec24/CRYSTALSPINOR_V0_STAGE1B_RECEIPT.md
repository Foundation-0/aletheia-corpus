# CrystalSpinor-0 Stage-1B RTX 3080 receipt

**Verdict PARTIAL.** L1 warmup 2,650.88/80,000 tok/s. 12/15 rows below 300 total updates.  
**Screening gates.** G1 FAIL · G2 FAIL · G3 FAIL · G4 NOT_EVALUATED · G5 FAIL

FP32 at K=4 for T1 and single-needle T2. T3 reports OOD accuracy at the listed depths.

| Arm | Seed | T1 128 / 512 BPB | T2 recall / decoy | T3 K=4 / 8 / 12 | T1 / T2 / T3 updates |
|---|---:|---|---|---|---|
| L1 | 101 | 4.6033873829314365 / 4.6028741867012615 | 18.75% / 18.75% | 25% / 25% / 25% | 7 / 7 / 7 |
| L1 | 202 | 4.572480036779579 / 4.571592606301127 | 0% / 0% | 50% / 50% / 50% | 7 / 7 / 7 |
| L1 | 303 | 4.714676668374157 / 4.712836797975227 | 0% / 0% | 46.875% / 46.875% / 46.875% | 7 / 7 / 7 |
| L2 | 101 | 4.569957395256724 / 4.569254330179996 | 12.5% / 12.5% | 25% / 25% / 25% | 8 / 8 / 8 |
| L2 | 202 | 4.522522860322252 / 4.522224642405656 | 0% / 0% | 50% / 50% / 50% | 8 / 8 / 8 |
| L2 | 303 | 4.666628155376105 / 4.66360538830454 | 0% / 0% | 43.75% / 43.75% / 43.75% | 8 / 8 / 8 |
| L3 | 101 | 3.3430579295031713 / 3.537955892732242 | 68.75% / 12.5% | 25% / 25% / 28.125% | 146 / 146 / 146 |
| L3 | 202 | 3.253755594077356 / 3.395587622452104 | 18.75% / 18.75% | 21.875% / 25% / 21.875% | 145 / 145 / 145 |
| L3 | 303 | 3.2781172805373746 / 3.7107898577168217 | 31.25% / 12.5% | 37.5% / 25% / 21.875% | 146 / 146 / 146 |
| L4 | 101 | 4.638459460956588 / 4.63847597129107 | 6.25% / 6.25% | 25% / 25% / 25% | 7 / 7 / 7 |
| L4 | 202 | 4.59450207125726 / 4.594367924789587 | 0% / 0% | 37.5% / 37.5% / 37.5% | 7 / 7 / 7 |
| L4 | 303 | 4.731120273588451 / 4.730858172028537 | 0% / 0% | 37.5% / 37.5% / 37.5% | 7 / 7 / 7 |
| L5 | 101 | 4.596851698233348 / 4.596492942423648 | 12.5% / 12.5% | 25% / 25% / 25% | 7 / 7 / 7 |
| L5 | 202 | 4.5678537034713695 / 4.566121494211879 | 0% / 0% | 50% / 50% / 50% | 7 / 7 / 7 |
| L5 | 303 | 4.711987891610567 / 4.707719626181454 | 0% / 0% | 43.75% / 43.75% / 43.75% | 7 / 7 / 7 |

**Track E.** E0 PASS · E1 PASS · E2 PASS · E3 PASS · E4 PASS  
**Q1.15 inner-recurrence witness at q=4/5.** nearest-even → `[-2, -1, 0, 1, 2]`, truncate → `[0, 0, 0, 0, 0]`. Max PCS residual 0.39999998 / 0.80000001 LSB (Δ -0.40000004 LSB).  
**Paired Q1.15 nearest-even − truncate.** BPB at 128/256/512 bytes 128 -2.751722e-05 to +7.945598e-05 (n=15), 256 -3.714825e-05 to +9.527839e-05 (n=15), 512 -0.0001544404 to +8.667926e-05 (n=15). Max residual Δ (LSB) pcs_store -10635.94 to -0.2695236 (n=12), ewald_store -7.480469 to +22.87109 (n=9). Out-of-range counts (nearest/truncate) pcs_store 230 / 626, ewald_store 13,324,155 / 13,200,270.  
**Pow2 linear stores.** Max residual 0.5 LSB, 0 saturations and 0 nonfinite values among 47,130,120,696 audited values.  
**L4 Lyapunov.** 3/3 seeds with 21-point grids. Held-out |Δλ| ≤ 0.02 in 0/9 measured pairs, 0/9 also contractive.  
**L5 exit-in-loop.** L1 − L5 T3 OOD K12 / ID K4 deltas in pp by seed (101 0.00/0.000 · 202 0.0/0.00 · 303 3.12500/-3.12500).  
**RTX 3080 Laptop NVML.** 66.090480 W mean, 80.020000 W peak, 43898.182677 J (12.19393963 Wh), 729 MiB peak VRAM, 667.367 s supervised GPU wall time (664.213 s NVML sample span, 2655 samples).  
**Teardown PASS.** PyTorch 0 B allocated / 0 B reserved, post-exit `nvidia-smi` 2 MiB and 0 compute PIDs. Independent repeat 2 MiB / 0 compute PIDs. Stage-1 SHA-256 matched.

[STAGE1B_VERDICT.json]([REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/STAGE1B_VERDICT.json) · [CRYSTALSPINOR_V0_STAGE1B_REPORT.md]([REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/CRYSTALSPINOR_V0_STAGE1B_REPORT.md)
