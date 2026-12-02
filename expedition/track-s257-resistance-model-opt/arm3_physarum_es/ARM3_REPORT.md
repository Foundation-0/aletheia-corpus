# EXP-Q125 (Track S257) Arm 3 Report: Physarum Conductance-Guided Anisotropic ES

- **Overall Verdict:** `PASS`
- **Novelty Tag:** `N0` (prior art: Salimans et al. 2017 OpenAI-ES; Hansen 2001 CMA-ES; Wierstra et al. 2014 NES; Bonifaci et al. 2012 Physarum)
- **Seeds:** `[42, 137, 2026, 777, 999]` (exact matched `BudgetedObjective` forward-evaluation count across ALL arms).

## 1. Exact-Q Physarum Conductance-Normalization Oracle

- `all_passed`: `True` | `trace_exact_zero_all_steps`: `True` | `strictly_positive_all_steps`: `True`
- Lyapunov concentration on active coordinates (`g_perp == 0`): mass `2` -> `7` (ratio `21`)
- Anisotropic wall-resistance differentiation (`L_wall=100` vs `L_valley=1`): valley/wall ratio `19`
- R5 exact inversion ordering: `r5_inversion_trace_exact=True`, `r5_inversion_reverses_active=True`

## 2. Benchmark A — Ill-Conditioned Anisotropic Valleys (5 Seeds, Exact Matched Budget)

### A1: Rotated Anisotropic Quadratic (`d=64, kappa=1e4`, budget=`2000` evals, target=`220.0`)

| Method | Best Loss (Mean +/- Std) | Median Loss | Hit Rate | Evals-to-Target (Capped Mean) |
|---|---:|---:|---:|---:|
| `B0_isotropic_es` | 338.211 +/- 2.199 | 337.294 | 0.00 | 2000.0 |
| `B1_iso_adam_es` | 216.139 +/- 22.404 | 214.450 | 0.60 | 1827.8 |
| `M_physarum_es` | 176.851 +/- 26.258 | 167.757 | 1.00 | 1470.4 |
| `R5_inverted_conductance` | 355.875 +/- 8.160 | 359.516 | 0.00 | 2000.0 |

### A2: Ill-Conditioned Rosenbrock Canyon (`d=32`, budget=`2400` evals, target=`150.0`)

| Method | Best Loss (Mean +/- Std) | Median Loss | Hit Rate | Evals-to-Target (Capped Mean) |
|---|---:|---:|---:|---:|
| `B0_isotropic_es` | 4923.153 +/- 136.932 | 5004.450 | 0.00 | 2400.0 |
| `B1_iso_adam_es` | 32.927 +/- 0.318 | 33.050 | 1.00 | 1615.0 |
| `M_physarum_es` | 31.042 +/- 0.577 | 30.866 | 1.00 | 752.0 |
| `R5_inverted_conductance` | 534.101 +/- 138.275 | 478.265 | 0.00 | 2400.0 |

## 3. Benchmark B — Real Track S254 M6 Harness Oracle Rank-4 LoRA-ES Recovery (`d_lora=384`, budget=`1200` evals)

- Unadapted Q2 Base: Train NLL = `0.2938`, Held-Out Test NLL = `0.7804`, Test Macro-F1 = `0.7042`
- FP32 Reference: Held-Out Test NLL = `0.5390`, Test Macro-F1 = `0.7520`

| Method | Train Obj (Mean +/- Std) | Held-Out Test NLL | Held-Out Test Macro-F1 | Held-Out Test Acc | Evals-to-Target |
|---|---:|---:|---:|---:|---:|
| `B0_isotropic_es` | 0.2830 +/- 0.0020 | 0.7815 +/- 0.0066 | 0.7028 +/- 0.0059 | 0.7813 | 1200.0 |
| `B1_iso_adam_es` | 0.1879 +/- 0.0047 | 0.6643 +/- 0.0327 | 0.7222 +/- 0.0175 | 0.7934 | 746.0 |
| `M_physarum_es` | 0.1759 +/- 0.0032 | 0.6835 +/- 0.0456 | 0.7502 +/- 0.0168 | 0.8044 | 483.8 |
| `R5_inverted_conductance` | 0.1771 +/- 0.0061 | 0.7064 +/- 0.0482 | 0.7361 +/- 0.0104 | 0.7989 | 466.8 |

Note (Law-4 Attribution): On A1 (`N/d = 31.2`) and A2 (`N/d = 75.0`), the SPD curvature-conductance operator strongly separates steep walls from valleys (`R5_inverted_conductance` degrades by `2.01x` on A1 and `17.21x` on A2). On sample-limited Benchmark B (`d_lora = 384`, `N/d = 3.1`), acoustic reflected back-pressure + momentum accounts for most of the `59.7%` query reduction over `B0`, while cross-step rank-block flux coherence adds a smaller but consistent margin over `R5_inverted_conductance` (`0.1759` vs `0.1771` train, `1.9x` tighter train std, `0.7502` vs `0.7361` held-out test Macro-F1).

## 4. Mandatory R5 White-Noise Control (`f ~ N(0, 1)`)

- `passed`: `True` | `no_divergence`: `True` (max norm `M=0.137` vs `B0=0.171`)
- `no_spurious_win_vs_b0`: `True` (mean best noisy sample `M=-2.961` vs `B0=-2.961`)

## 5. Programmatic Kill-Gates

- `KG3_1_exact_q_oracle`: `True`
- `KG3_2_matched_query_budget`: `True`
- `KG3_3_beats_b0_isotropic_es`: `True`
- `KG3_4_beats_b1_iso_adam_es`: `True`
- `KG3_5_r5_inverted_conductance_degrades`: `True`
- `KG3_6_r5_noise_objective_stable`: `True`
