# EXP-Q125 (Track S257) Arm 2 Report: Silicon-Impedance Series-Parallel Mixed-Precision Quantization

- **Overall Verdict:** `PASS`
- **Novelty Tag:** `N0` (prior art: HAWQ-V2 Dong et al. 2020; Roofline Williams-Waterman-Patterson 2009; Physarum IRLS Bonifaci et al. 2012)
- **Hardware Anchor (`EXP-Q124`):** `11th Gen Intel(R) Core(TM) i9-11900H @ 2.50GHz` — L1d `49152` B (`284.90` GB/s), L2 `1310720` B (`147.79` GB/s), L3 `25165824` B (`57.13` GB/s), DRAM (`22.33` GB/s), INT8 MAC `128.94` GOP/s.

## 1. Exact-Q Series-Parallel Resistance & KKT Water-Filling Oracle

- `all_passed`: `True` | `R_total_exact`: `16/3` | `R_par1`: `1` | `R_par2`: `4/3`
- `kirchhoff_exact`: `True` | `tellegen_residual_exact_zero`: `True` | `mobius_derivative_residual_exact_zero`: `True`
- `kkt_all_conditions_exact`: `True` | `budget_residual_exact`: `0` | `lambda_star`: `383985/5687891936`
- Serial vs Parallel bit allocation (exact Q): serial mean = `2804783155/355493246` > parallel mean = `1043786191/355493246`; impedance-shift monotone = `True`

## 2. Part A — Multi-Block Series-Parallel ResNet on Real M5 Lean Triage (3 Seeds `{42, 137, 2026}`, 3,106 Test Theorems; post-quarantine from 3,115 raw split)

FP32 Reference: Test Macro-F1 = `0.4788`, Test NLL = `0.9007`.

| Regime | Policy | Max bpw | Test Macro-F1 | Test NLL | KL to FP32 | SQNR (dB) | Serial b | Parallel b | WS Roofline (ns) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `bpw_4` | `B0_uniform` | 4.000 | 0.4628 +/- 0.0258 | 0.9093 | 0.003650 | 20.41 | 4.00 | 4.00 | 1875.8 |
| `bpw_4` | `B1_sensitivity_only` | 3.986 | 0.4774 +/- 0.0193 | 0.9004 | 0.000139 | 18.00 | 7.17 | 3.25 | 1875.8 |
| `bpw_4` | `M_impedance_sp` | 3.986 | 0.4787 +/- 0.0222 | 0.9016 | 0.000088 | 15.52 | 8.00 | 3.06 | 1875.8 |
| `bpw_4` | `R5_inverted_sp` | 4.000 | 0.4418 +/- 0.0439 | 0.9629 | 0.084589 | 6.82 | 2.75 | 4.44 | 1875.8 |
| `bpw_3` | `B0_uniform` | 3.000 | 0.4959 +/- 0.0201 | 0.9014 | 0.014934 | 13.79 | 3.00 | 3.00 | 1875.8 |
| `bpw_3` | `B1_sensitivity_only` | 2.987 | 0.4833 +/- 0.0110 | 0.9061 | 0.004539 | 12.57 | 6.00 | 2.38 | 1875.8 |
| `bpw_3` | `M_impedance_sp` | 2.987 | 0.4776 +/- 0.0208 | 0.9028 | 0.002243 | 11.22 | 7.00 | 2.25 | 1875.8 |
| `bpw_3` | `R5_inverted_sp` | 3.000 | 0.4529 +/- 0.0419 | 0.9473 | 0.080978 | 6.80 | 2.58 | 3.19 | 1875.8 |

### Silicon-Impedance Cache-Cliff Pinning (`<= 49,152 B` L1d Residency vs L2-Spilling Uniform 3-bit)

Note: Per `EXP-Q124`, 120K-param AVX2 INT8 matvecs are compute-bound (`t_roof_ws_ns = 1875.8 ns`), while working-set memory-transfer impedance `t_mem_ws_ns = bytes / BW_tier` drops `~2.05x` across the `11th Gen Intel(R) Core(TM) i9-11900H @ 2.50GHz` `L2 (147.79 GB/s) -> L1d (284.90 GB/s)` cache cliff.

| Policy | Cache Tier | Max WS Bytes | Test Macro-F1 | Test NLL | KL to FP32 | Mem Transfer (ns) | Mem Speedup vs B0-3b | Roofline (ns) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `B0_uniform (3-bit)` | `L2` | 52,144 | 0.4959 | 0.9014 | 0.014934 | 352.8 | 1.00x | 1875.8 |
| `B1_l1d_fisher` | `L1d` | 49,132 | 0.4562 | 0.9106 | 0.006668 | 171.9 | 2.05x | 1875.8 |
| `M_impedance_sp_l1pin` | `L1d` | 49,132 | 0.4785 | 0.9021 | 0.004636 | 172.5 | 2.05x | 1875.8 |

## 3. Part B — Real Exported Track S254 FP32 Weight Banks (Read-Only from `$HOME/hf-releases/aletheia-micromodels/`)

| Bank | Regime | Policy | bpw | Test Macro-F1 | Test NLL | KL to FP32 | SQNR (dB) | WS Tier | WS Roofline (ns) |
|---|---|---|---:|---:|---:|---:|---:|---|---:|
| `m5-lean-triage` | `bpw_4` | `B0_uniform` | 4.000 | 0.4672 | 1.0376 | 0.000854 | 18.95 | `L2` | 3599.7 |
| `m5-lean-triage` | `bpw_4` | `B1_sensitivity_only` | 3.985 | 0.4623 | 1.0413 | 0.001215 | 17.06 | `L2` | 3599.7 |
| `m5-lean-triage` | `bpw_4` | `M_impedance_sp` | 3.985 | 0.4681 | 1.0260 | 0.000517 | 18.19 | `L2` | 3599.7 |
| `m5-lean-triage` | `bpw_4` | `R5_inverted_sp` | 4.000 | 0.4607 | 1.0526 | 0.021463 | 6.81 | `L2` | 3599.7 |
| `m5-lean-triage` | `bpw_3` | `B0_uniform` | 3.000 | 0.4586 | 1.0507 | 0.005726 | 12.31 | `L2` | 3599.7 |
| `m5-lean-triage` | `bpw_3` | `B1_sensitivity_only` | 2.996 | 0.4575 | 1.0609 | 0.004348 | 10.97 | `L2` | 3599.7 |
| `m5-lean-triage` | `bpw_3` | `M_impedance_sp` | 2.996 | 0.4561 | 1.0469 | 0.003484 | 10.90 | `L2` | 3599.7 |
| `m5-lean-triage` | `bpw_3` | `R5_inverted_sp` | 3.000 | 0.4505 | 1.0760 | 0.033541 | 5.76 | `L2` | 3599.7 |
| `m6-harness-oracle` | `bpw_4` | `B0_uniform` | 4.000 | 0.7520 | 0.5367 | 0.001880 | 18.04 | `L1d` | 1346.9 |
| `m6-harness-oracle` | `bpw_4` | `B1_sensitivity_only` | 3.970 | 0.7561 | 0.5340 | 0.001175 | 16.08 | `L1d` | 1346.9 |
| `m6-harness-oracle` | `bpw_4` | `M_impedance_sp` | 3.970 | 0.7561 | 0.5329 | 0.001101 | 16.99 | `L1d` | 1346.9 |
| `m6-harness-oracle` | `bpw_4` | `R5_inverted_sp` | 4.000 | 0.7125 | 0.6645 | 0.081192 | 5.66 | `L1d` | 1346.9 |
| `m6-harness-oracle` | `bpw_3` | `B0_uniform` | 3.000 | 0.7486 | 0.5588 | 0.010633 | 11.43 | `L1d` | 1346.9 |
| `m6-harness-oracle` | `bpw_3` | `B1_sensitivity_only` | 2.972 | 0.7120 | 0.5830 | 0.027304 | 8.79 | `L1d` | 1346.9 |
| `m6-harness-oracle` | `bpw_3` | `M_impedance_sp` | 2.972 | 0.7486 | 0.5494 | 0.006248 | 10.53 | `L1d` | 1346.9 |
| `m6-harness-oracle` | `bpw_3` | `R5_inverted_sp` | 3.000 | 0.6914 | 0.7173 | 0.111982 | 4.70 | `L1d` | 1346.9 |

## 4. Programmatic Kill-Gates

- `KG2_1_exact_q_oracle`: `True`
- `KG2_2_budget_conservation`: `True`
- `KG2_3_beats_uniform_ge_5pct_kl`: `True`
- `KG2_4_beats_fisher_b1_ge_5pct_kl`: `True`
- `KG2_5_l1d_mem_impedance_pareto_vs_b0_3bit`: `True`
- `KG2_6_r5_inverted_collapse`: `True`
