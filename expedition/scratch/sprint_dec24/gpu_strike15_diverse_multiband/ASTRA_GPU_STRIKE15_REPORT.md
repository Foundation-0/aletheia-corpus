# Dory 2.0 4B SphereMap LUT4 calibration

**NO_RELEASE**. Calibration selected arm 3 from parent 2. WikiText-2 KL fell 26.50%, short of the required 30%. Its PPL rose from 21.0163 to 21.0799. No checkpoint was written.

## BF16 teacher on 2,048 targets per split
| Split | PPL | NLL | Entropy | Logit RMS | Logit std |
|---|---:|---:|---:|---:|---:|
| WikiText-2 | 20.5191313427 | 3.0213576872 | 2.3664063669 | 3.3729542429 | 2.3705558047 |
| GSM8K | 5.2101636606 | 1.6506112681 | 1.1701245052 | 3.2850003807 | 2.1717893089 |
| ARC-Challenge | 9.3638159946 | 2.2368528991 | 1.7276559708 | 3.2745925324 | 2.4158133933 |

The teacher has lower entropy and higher PPL than A on both question sets. Matching it more closely can raise PPL. Softening arm 2 with the scalar alone lowered PPL on both, while moving farther from the teacher in KL.

A is the original. Each cell gives forward KL, PPL, top-1 agreement (%) and KL wins over A out of eight. 2K uses 2,048 adjacent training tokens. The 16,384-token fits use 32 spaced WikiText-2 and 32 coding windows. Arms are full (1), stronger down penalties (2), scalar norm (T), diagonal plus scalar (3) and shuffled (4).

| Arm | WikiText-2 | GSM8K | ARC-Challenge |
|---|---|---|---|
| A | 0.05194951 / 21.016333 / 87.988 / - | 0.03943085 / 5.130874 / 93.359 / - | 0.03182208 / 9.344136 / 91.650 / - |
| 2K | 0.03379060 / 20.918114 / 89.600 / 8 | 0.03286123 / 5.140983 / 93.750 / 8 | 0.02714237 / 9.359423 / 92.236 / 8 |
| 1 | 0.03819861 / 21.384949 / 89.209 / 8 | 0.02839484 / 5.139152 / 94.434 / 8 | 0.02579066 / 9.316828 / 92.920 / 8 |
| 2 | 0.03813531 / 21.380266 / 89.307 / 8 | 0.02895760 / 5.143234 / 94.434 / 8 | 0.02578627 / 9.307900 / 92.236 / 8 |
| T | 0.03820371 / 21.125494 / 89.502 / 8 | 0.02906246 / 5.094521 / 94.287 / 8 | 0.02616441 / 9.257922 / 92.383 / 8 |
| 3 | 0.03818302 / 21.079920 / 89.697 / 8 | 0.02892665 / 5.093362 / 94.336 / 8 | 0.02621945 / 9.245986 / 92.480 / 8 |
| 4 | 0.06772895 / 21.093690 / 86.035 / 0 | 0.05180862 / 5.135269 / 92.285 / 0 | 0.04321145 / 9.346359 / 90.527 / 0 |

Group gains beat scalar or unchanged scales on 23/23 down projections in arm 2. The norm multiplier was 0.9840060. Both larger fits improved OOD KL over 2K and lost some WikiText-2 fidelity. Sample size and domain changed together.

## Layer 38 relative RMSE in pass order (%)

| Arm | Calibration | WikiText-2 | GSM8K | ARC-Challenge |
|---|---|---|---|---|
| A | 12.22 / 28.45 / 24.57 / 11.46 | 14.52 / 28.40 / 23.19 / 11.30 | 11.88 / 35.81 / 33.31 / 16.36 | 12.90 / 26.81 / 23.47 / 12.19 |
| 2K | 11.30 / 25.24 / 22.29 / 10.60 | 11.98 / 22.75 / 18.39 / 9.36 | 10.85 / 32.66 / 30.65 / 15.15 | 12.02 / 24.52 / 21.33 / 11.73 |
| 1 | 9.73 / 21.80 / 19.34 / 8.97 | 12.37 / 23.76 / 20.09 / 9.74 | 10.37 / 30.03 / 28.49 / 14.11 | 11.55 / 23.45 / 20.96 / 11.38 |
| 2 | 9.65 / 21.52 / 19.10 / 8.83 | 12.35 / 23.82 / 20.24 / 9.78 | 10.35 / 30.11 / 28.54 / 14.27 | 11.60 / 23.53 / 21.04 / 11.41 |
| 4 | 14.18 / 30.75 / 25.93 / 12.89 | 16.86 / 30.80 / 25.23 / 12.44 | 13.79 / 38.25 / 34.40 / 18.17 | 14.53 / 29.20 / 25.52 / 13.67 |

T and 3 share the parent trajectory. Greedy comparisons use 16 generated tokens for each of eight prompts. The table gives exact continuations and matching token positions.

| Arm | GSM8K | ARC-Challenge |
|---|---|---|
| A | 1/8, 70/128 | 2/8, 60/128 |
| 2K | 4/8, 101/128 | 5/8, 83/128 |
| 1 | 4/8, 94/128 | 2/8, 66/128 |
| 2 | 3/8, 77/128 | 2/8, 66/128 |
| T | 3/8, 78/128 | 2/8, 77/128 |
| 3 | 3/8, 77/128 | 2/8, 66/128 |
| 4 | 0/8, 51/128 | 1/8, 56/128 |

## CUDA events and NVML board energy
| Arm | Median tok/s | W | J/tok | tok/J | Wh for 256 tokens |
|---|---:|---:|---:|---:|---:|
| A | 36.635856 | 73.408073 | 2.004440 | 0.498892 | 0.142538 |
| 3 | 36.636997 | 73.175720 | 1.997708 | 0.500574 | 0.142059 |

Four alternating pairs used eight warmup and 64 timed tokens per run. Paired changes (%) were +0.0051, -0.0610, +0.0557, +0.0773.

| Gate | Outcome | Evidence |
|---|---|---|
| K-1 | FAIL | KL reductions in split order (%) 26.500, 26.640, 17.606. Wins 24/24. Top-1 PASS, PPL FAIL, null PASS. |
| K-2 | PASS | Both the parent and the selected arm beat 2K on GSM8K and ARC KL. No matching 8-token or 64-character sequences in the full tests. |
| K-3 | Incomplete | 0 extra tensor bytes. Median +0.0304%. RAM reload maximum logit difference 0.0 on all splits. No disk checkpoint. |
| K-4 | PASS | Three unit-test modes, strict prose checks and SHA-256 verification passed. |

The [audit](deliverable/results/audit.json) gives full precision, signed and absolute PPL gaps and every window. The [method](deliverable/README.md) separates the observed loss from its expectation under BF16.
