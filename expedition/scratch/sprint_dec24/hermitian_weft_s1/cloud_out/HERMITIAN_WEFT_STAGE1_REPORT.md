# Hermitian-Weft Stage 1

**STAGE1_FAIL** on cuda with 1024 updates and 600 examples per evaluation.

| Arm | C4 BPB | Binding | Analytical FLOPs | Measured FLOPs | Train s | Eval s | Peak B |
|---|---:|---:|---:|---:|---:|---:|---:|
| candidate | 4.47420672 | 61/600 | 707297361788928 | 707297361788928 | 152.69 | 16.92 | 1556127744 |
| static_haar | 4.38905294 | 58/600 | 707278034436096 | 707278034436096 | 151.82 | 16.87 | 1539325952 |
| additive_memory | 4.34794866 | 60/600 | 707297361788928 | 707297361788928 | 141.01 | 16.12 | 1487970304 |
| flat_sliding8 | 4.18166207 | 60/600 | 759762534793216 | 759762534793216 | 21.34 | 2.57 | 1178003968 |

Matrix FLOPs count two operations per MAC, dense masked attention and unit triangular solves. Measured counts use the first fixed-shape forward and backward dispatch trace times the update count. Scalar operations and AdamW are excluded.

Candidate/flat ratios are {'analytical_flops': 0.9309453011939218, 'measured_flops': 0.9309453011939218}.

One-sided sign tests exclude ties. Four additional Holm slots have p = 1.

- bpb W/L/T 7/593/0, p = 1, Holm-6 = 1
- binding W/L/T 4/3/593, p = 0.5, Holm-6 = 1

BPB gain -0.08515378, flat gap +0.29254464, binding margin +0.1667 pp.
Quality gates {'bpb_holm': False, 'binding_holm': False, 'gain': False, 'gap': False, 'accuracy': False, 'margin': False}.

- pre FP32 max difference 0.0, all eight prefix argmax checks passed
- post FP32 max difference 0.0, all eight prefix argmax checks passed
- Chunk parity max difference 9.5367431640625e-07
- Exit allocation 0 B
- NVML {'samples': 10613, 'target_hz': 20, 'max_temp_c': 77, 'max_gap_s': 0.13296699700003956, 'throttle_or': 5, 'xids': [], 'faults': [], 'pauses': 0, 'peak_device_bytes': 2759458816, 'elapsed_s': 530.58538223}
