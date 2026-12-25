# CrystalSpinor-0 Stage-1C · RTX 3080 Laptop  
**FALSIFIED** · 15 runs · 6,750 updates · 749.74 s · $0 cloud  
G1 FAIL · G2 FAIL · G3 FAIL · G4 FAIL · G5 PASS · exit_control FAIL  
T2 is single-needle at 1024, λ averages T1–T3. OOR totals all audited modes and sites.  
| Arm | Seed | Steps | tok/s | 256 bpb | Δ1024 | T2 | λ | OOR | NaN/Inf |  
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |  
| L1 | 101 | 450 | 210664.86 | 3.48079471 | -0.00338462 | 12.500% | -0.413431 | 285483 | 0 |  
| L2 | 101 | 450 | 235223.18 | 3.48730047 | -0.00184744 | 6.250% | -0.056351 | 267164 | 0 |  
| L3 | 101 | 450 | 173475.88 | 3.37245871 | +0.29206335 | 6.250% | 0.003923 | 207 | 0 |  
| L4 | 101 | 450 | 201608.34 | 4.10620205 | -0.01903642 | 3.125% | -1.697971 | 895587 | 0 |  
| L5 | 101 | 450 | 164030.16 | 3.40158466 | -0.00320472 | 6.250% | -0.285142 | 221523 | 0 |  
| L1 | 202 | 450 | 209150.23 | 3.56482130 | +0.00432296 | 6.250% | -0.200365 | 299863 | 0 |  
| L2 | 202 | 450 | 236328.30 | 3.36727240 | -0.00268224 | 3.125% | -0.549531 | 2097872 | 0 |  
| L3 | 202 | 450 | 174830.59 | 3.32398609 | +0.27709363 | 0.000% | 0.005212 | 351 | 0 |  
| L4 | 202 | 450 | 205985.22 | 3.44372144 | +0.00028343 | 3.125% | -1.700901 | 1189155 | 0 |  
| L5 | 202 | 450 | 162063.81 | 3.51412770 | -0.00448737 | 9.375% | -0.833504 | 223661 | 0 |  
| L1 | 303 | 450 | 205763.51 | 3.52496329 | -0.00452865 | 9.375% | -0.503525 | 267773 | 0 |  
| L2 | 303 | 450 | 231652.54 | 3.58004005 | -0.00274072 | 6.250% | 0.055292 | 3065630 | 0 |  
| L3 | 303 | 450 | 174446.44 | 3.42411954 | +0.11940549 | 50.000% | 0.016492 | 944 | 0 |  
| L4 | 303 | 450 | 202484.67 | 3.52372226 | +0.00084478 | 6.250% | -1.716217 | 919787 | 0 |  
| L5 | 303 | 450 | 162553.72 | 3.50902669 | -0.00389644 | 3.125% | -0.584361 | 449131 | 0 |  
  
L4 matched 0/9 held-out contracting pairs at |Δλ| ≤ 0.05, 0/9 at ≤ 0.02.  
Linear 0/300,959,249,112, Q4.11 0/258,201,354,240, per-row pow2 112/86,067,118,080 out of range. PCS writes 378,289/17,930,649,600, spheres 8,575,446/85,013,379,072.  
Live PCS sticking across the 12 spin runs, paired against nearest-even.  
q115_nearest 10233935/4776254119 (0.2142670%), Δ4× +0.00000000 bpb, Δrecall +0.0000 pp  
q115_truncate 8217951/4773865034 (0.1721446%), Δ4× +0.00451773 bpb, Δrecall +0.0000 pp  
feedback 9356738/4776334972 (0.1958979%), Δ4× -0.00004526 bpb, Δrecall +0.0000 pp  
NVML 7,451 samples, 75.2279 W mean, 80.29 W peak, 15.607323 Wh, 1269 MiB peak. Teardown 0 B PyTorch, 2 MiB NVML, 0 compute PIDs.  
CPU 3/3 isolated modes, 86 parity checks each. GPU 86/86 below 1e-4, max 1.8328428e-06. L1 microbenchmark 211,248.88 tok/s (79.69× Stage-1B).  
E0 PASS · E1 PASS · E2 PASS · E3 PASS · E4 PASS · E5 PASS  
See [report](crystalspinor_v0/CRYSTALSPINOR_V0_STAGE1C_REPORT.md) and [JSON](crystalspinor_v0/STAGE1C_VERDICT.json).  
Long sequence GPU parity 24/24, max 2.8044056e-06. Post-campaign per-row correction tested separately on 444 GPU pole cases and 50,331,648 random writes, 0 OOR. Trained counts above are unchanged.  
SHA256SUMS covers 32 files.
