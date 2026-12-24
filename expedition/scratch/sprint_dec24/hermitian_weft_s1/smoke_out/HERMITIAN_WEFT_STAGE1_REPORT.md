# Hermitian-Weft Stage 1

**SMOKE_ONLY** on cpu with 4 updates and 8 examples per evaluation.

| Arm | C4 BPB | Binding | Analytical FLOPs | Measured FLOPs | Train s | Eval s | Peak B |
|---|---:|---:|---:|---:|---:|---:|---:|
| candidate | 44.91016346 | 0/8 | 74777100288 | 74777100288 | 1.27 | 1.59 | 0 |
| static_haar | 44.47689826 | 0/8 | 74767663104 | 74767663104 | 1.03 | 1.72 | 0 |
| additive_memory | 40.74526006 | 0/8 | 74777100288 | 74777100288 | 1.00 | 1.49 | 0 |
| flat_sliding8 | 58.19381117 | 3/8 | 100394860544 | 100394860544 | 0.91 | 2.46 | 0 |

Matrix FLOPs count two operations per MAC, dense masked attention and unit triangular solves. Measured counts use the first fixed-shape forward and backward dispatch trace times the update count. Scalar operations and AdamW are excluded.

Candidate/flat ratios are {'analytical_flops': 0.7448299632352942, 'measured_flops': 0.7448299632352942}.

One-sided sign tests exclude ties. Four additional Holm slots have p = 1.

- bpb W/L/T 1/7/0, p = 0.99609375, Holm-6 = 1
- binding W/L/T 0/0/8, p = 1, Holm-6 = 1

BPB gain -0.43326520, flat gap -13.28364771, binding margin +0.0000 pp.
Quality gates {'bpb_holm': False, 'binding_holm': False, 'gain': False, 'gap': True, 'accuracy': False, 'margin': False}.

- pre FP32 max difference 0.0, all eight prefix argmax checks passed
- post FP32 max difference 0.0, all eight prefix argmax checks passed
- Chunk parity max difference 9.5367431640625e-07
- Exit allocation 0 B
- NVML {'samples': 0, 'target_hz': 0, 'max_temp_c': 0, 'max_gap_s': 0, 'throttle_or': 0, 'xids': [], 'faults': [], 'pauses': 0, 'peak_device_bytes': 0, 'elapsed_s': 0}
