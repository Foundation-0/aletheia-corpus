# CrystalSpinor-0 Stage 2 · RTX 3080 Laptop
**FALSIFIED** · 18,000 updates across 15 runs · 1215.54 s

L1 beat RoPE at both lengths on 0/3 seeds. Mean L1 − RoPE was +3.34737 bpb at 256 and +2.69156 bpb at 1024. L1 recall minus permutation was -0.260 pp vs +23.438 pp for RoPE.
L1 missed the recall gate.
The longest training window was 72.78 s. The end-to-end run exceeded 1,100 s by 115.54 s.

G1 **FAIL** · G2 **FAIL** · G3 **FAIL** · G4 **FAIL** · G5 **FAIL** · exit_control **FAIL**
E0 **PASS** · E1 **PASS** · E2 **PASS** · E3 **PASS** · E4 **PASS** · E5 **PASS**

Three-seed means at K4. λ averages T1–T3. OOR and nonfinite counts are totals.

| Arm | Steps | tok/s | 256 | 1024 | Δ1024 | Recall | Perm | Decoy | Gap pp | T3 OOD | λ | OOR | NaN/Inf |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 1200 | 197,514 | 6.32418 | 6.31222 | -0.01197 | 5.990% | 6.250% | 5.859% | -0.260 | 35.156% | 0.3990 | 0 | 0 |
| L2 | 1200 | 222,461 | 7.88982 | 7.89138 | +0.00157 | 6.771% | 6.641% | 6.510% | +0.130 | 35.026% | 0.6781 | 0 | 0 |
| L3 | 1200 | 181,437 | 2.97682 | 3.62066 | +0.64384 | 30.469% | 7.031% | 6.250% | +23.438 | 34.635% | 0.0316 | 0 | 0 |
| L4 | 1200 | 194,035 | 3.53164 | 3.54156 | +0.00993 | 7.161% | 7.031% | 6.120% | +0.130 | 33.594% | -0.4911 | 0 | 0 |
| L5 | 1200 | 135,184 | 7.79779 | 9.32674 | +1.52896 | 6.510% | 7.031% | 7.161% | -0.521 | 39.193% | 0.5807 | 0 | 0 |

L4 held-out contracting matches at 0.05 and 0.02 were 0/9 and 0/9. Both rates were negative in 2/9 pairs.
Trained L5 linear condition numbers in seed order were 1.51608, 1.44233, 1.64720.
0 OOR across 2,000,299,267,800 audited values. 0 nonfinite observations.

- q115_nearest stuck on 42,768,858/11,459,325,134 eligible writes (0.373223%, +0.000000 pp vs nearest). Paired Δ1024 +0.0000000 bpb and Δrecall +0.000 pp.
- q115_truncate stuck on 35,107,683/11,454,960,083 eligible writes (0.306485%, -0.066739 pp vs nearest). Paired Δ1024 +0.0082541 bpb and Δrecall +0.228 pp.
- feedback stuck on 38,850,157/11,459,444,876 eligible writes (0.339023%, -0.034200 pp vs nearest). Paired Δ1024 -0.0018999 bpb and Δrecall +0.195 pp.

NVML measured 78.74 W and 26.5222 Wh over 12,102 samples, including 17.9573 Wh in training windows. Peak board memory was 1461 MiB.
Mean W / mJ per token / tokens per J / Wh per run · L1 79.12 / 0.40059 / 2496.3 / 1.0939 · L2 79.50 / 0.35738 / 2798.2 / 0.9759 · L3 79.62 / 0.43882 / 2278.8 / 1.1983 · L4 79.39 / 0.40913 / 2444.2 / 1.1172 · L5 79.24 / 0.58614 / 1706.1 / 1.6005
Teardown measured 0 B allocated and 0 B reserved in PyTorch. NVML went from 2 to 2 MiB with 0 compute processes left.

[Report](crystalspinor_v0/CRYSTALSPINOR_V0_STAGE2_REPORT.md) · [Measurements](crystalspinor_v0/STAGE2_VERDICT.json)
