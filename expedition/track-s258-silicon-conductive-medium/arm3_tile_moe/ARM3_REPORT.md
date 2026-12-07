# EXP-Q126 (Track S258) Arm 3 Report: Instantaneous Hardware Tile-Boundary Back-Pressure MoE on Live Silicon

- **Overall Arm 3 Verdict:** `PARTIAL`
- **Novelty Tag:** `N0` (N0 synthesis / empirical silicon characterization pending blinded external multi-architecture verification; prior art explicitly credited (Switch/GShard, DeepSeek-V3/Ergo router_bias, EXP-Q124 P4 cache cliff, EXP-Q125 Arm 1 p-Laplacian back-pressure).)
- **CPU Pinning:** Core `2` (`pinned=True`, `affinity=[2]`)
- **CPU (CPUID):** `11th Gen Intel(R) Core(TM) i9-11900H @ 2.50GHz` (`AVX2=True`, `FMA=True`, `BMI2=True`)
- **INTERPOSE SHA-256:** `acee3b29c8350b3bdc710174a9d90f3cf45a48973e85b153a14d2dd4f69a2d50`
- **ARM3_RESULTS SHA-256:** `4b491aafba2423f6faf2c030343a12ae2dff8242427ca734af5d130ac02e2b32`
- **`libtile_moe.so` SHA-256:** `074c21e678ee1fdf36705e0f11a0002f3c9d604914c498d41bba6c18f309ad66`
- **`tile_moe_san` SHA-256:** `43182e09d90d82074724557d01db96a67337cb447739429cb051050118be7811`

## 1. Kill-Gate Summary (Strictly Derived from `ARM3_RESULTS.json`)

| Kill Gate | Status | Passed |
|---|---|---|
| `KG_0_exact_q_tile_oracle` | `PASS` | `True` |
| `KG_1_silicon_c11_avx2_kernel` | `PASS` | `True` |
| `KG_2_shift_balance_and_silicon_speedup` | `PASS` | `True` |
| `KG_3_heldout_f1_preservation` | `PARTIAL` | `False` |
| `KG_4_r5_falsification_controls` | `PASS` | `True` |

## 2. Exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`) Tile-Wave Packing Oracle (`KG_0`)

- **All Exact-$\mathbb{Q}$ Theorems Passed:** `True` (`arithmetic=exact_fractions_Fraction_and_int_zero_float`)
- **Theorem Q1 (Packing Bounds & Balanced-Window Optimality):** `True` (3 exhaustive composition grids + 7 hardware shapes)
- **Theorem Q2 (Straggler-Redirection Wave & $\Phi_3$ Descent Identity):** `True` (4 exact rational cases)
- **Theorem Q3 (Instantaneous Tile-Boundary $p=3$ Conductance & Continuity Law):** `True` (4 exact configs)
- **Theorem Q4 (Discrete Microbatch Stream vs Naive/Frozen/R5):** `True`

| Exact-Q Scenario | Lower Bound $W_{\min}$ | `naive` $W$ ($W_{\max}$) | `frozen_skew_p3` $W$ ($W_{\max}$) | `inst_tile_p3` $W$ ($W_{\max}$) | `r5_inverted` $W$ ($W_{\max}$) | Spread $\le B_{\text{tile}}$ |
|---|---:|---:|---:|---:|---:|---|
| `E8_B32_Bt8_skew_burst` | 8 | 10 (4) | 9 (4) | **8 (1)** | 12 (4) | `0 <= 8` |
| `E8_B64_Bt16_skew_burst` | 8 | 10 (4) | 10 (4) | **8 (1)** | 12 (4) | `0 <= 16` |
| `E8_B54_Bt8_non_multiple_tail` | 14 | 15 (7) | 14 (7) | **15 (2)** | 17 (7) | `8 <= 8` |
| `E16_B128_Bt16_skew_burst` | 16 | 21 (8) | 18 (8) | **16 (1)** | 24 (7) | `0 <= 16` |

## 3. Live Silicon C11 AVX2/FMA Tiled MoE Calibration & Tile-Wave Cliff (`KG_1`)

- **ASan + UBSan (`tile_moe_san`):** `rc=0`, `stderr_bytes=0`, `marker=True`, `passed=True`
- **Runtime `-1` ISA Sentinel (`TM_ERR_NO_ISA`):** `True`
- **FP32 Scalar↔AVX2 Parity (`<1e-5`):** `E8_d256_B32_Bt8: 2.98e-07`, `E8_d256_B64_Bt16: 2.38e-07`, `E16_d256_B128_Bt16: 4.77e-07`
- **INT8 Scalar↔AVX2 Exact Parity (`diff==0`):** `INT8_E8_d256_B32_Bt8: diff=0`, `INT8_E16_d256_B64_Bt16: diff=0`

### Silicon Cliff: `E16_d256_B128_Bt16` (`E=16`, `d=256`, `B=128`, `B_tile=16`, total weights=`8192 KiB`)

| Pattern | Waves $W$ | $W_{\max}$ | Wasted Slots | SIMD Occ | Median `ns/tok` | Slowdown | Effective GFLOP/s | Hardware Tile GFLOP/s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `balanced_16x16` | 16 | 1 | 0 | 1.000 | 4883.0 | 1.000x | 107.4 | 107.4 |
| `4_stragglers_17` | 20 | 2 | 64 | 0.800 | 6083.5 | 1.246x | 86.2 | 107.7 |
| `8_stragglers_17` | 24 | 2 | 128 | 0.667 | 7217.7 | 1.478x | 72.6 | 109.0 |
| `skew_24waves` | 24 | 2 | 128 | 0.667 | 7396.9 | 1.515x | 70.9 | 106.3 |

### Silicon Cliff: `E8_d256_B32_Bt8` (`E=8`, `d=256`, `B=32`, `B_tile=8`, total weights=`4096 KiB`)

| Pattern | Waves $W$ | $W_{\max}$ | Wasted Slots | SIMD Occ | Median `ns/tok` | Slowdown | Effective GFLOP/s | Hardware Tile GFLOP/s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `balanced_8x8` | 8 | 1 | 0 | 1.000 | 5569.5 | 1.000x | 94.1 | 94.1 |
| `1_straggler_9` | 9 | 2 | 8 | 0.889 | 6269.5 | 1.126x | 83.6 | 94.1 |
| `4_stragglers_9` | 12 | 2 | 32 | 0.667 | 8297.7 | 1.490x | 63.2 | 94.8 |
| `skew_12waves` | 12 | 2 | 32 | 0.667 | 8754.7 | 1.572x | 59.9 | 89.8 |
| `r5_burst_14waves` | 14 | 4 | 48 | 0.571 | 9603.5 | 1.724x | 54.6 | 95.5 |

### Silicon Cliff: `E8_d256_B64_Bt16` (`E=8`, `d=256`, `B=64`, `B_tile=16`, total weights=`4096 KiB`)

| Pattern | Waves $W$ | $W_{\max}$ | Wasted Slots | SIMD Occ | Median `ns/tok` | Slowdown | Effective GFLOP/s | Hardware Tile GFLOP/s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `balanced_16x8` | 8 | 1 | 0 | 1.000 | 5224.7 | 1.000x | 100.3 | 100.3 |
| `1_straggler_17` | 9 | 2 | 16 | 0.889 | 6171.4 | 1.181x | 85.0 | 95.6 |
| `4_stragglers_17` | 12 | 2 | 64 | 0.667 | 7843.7 | 1.501x | 66.8 | 100.3 |
| `skew_12waves` | 12 | 2 | 64 | 0.667 | 7822.6 | 1.497x | 67.0 | 100.5 |
| `r5_burst_14waves` | 14 | 4 | 96 | 0.571 | 9064.3 | 1.735x | 57.8 | 101.2 |

## 4. Multi-Seed Shift Regimes: Held-Out F1, Load Balance, and Real C11 AVX2 `ns/token` (`KG_2`, `KG_3`)

### Regime: `m6_natural_shift` — Real Track S254 m6-harness-oracle group-disjoint natural train->test shift (IID microbatch stream)

- **Splits:** train=`593`, val=`137`, test=`182` | `d_in=48`, `C=5`, matched params=`7344`, seeds=`[42, 137, 2026]`, epochs=`30`, silicon=`E=8, d=256, trials=31`

| Router | Test Macro-F1 | Test Load CV | Train Load CV | Active / Eff Exp | `Bt=8` Waves (Waste) | `Bt=8` C11 `ns/tok` | `Bt=16` Waves | `Bt=16` C11 `ns/tok` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `B0_softmax_naive` | 0.6495 ± 0.0154 | 0.7602 ± 0.0796 | 0.7663 ± 0.1216 | 6.00 / 5.42 | 62.7 (137.3) | 7744.0 ± 468.9 | 32.3 | 7522.4 ± 900.2 |
| `B1_softmax_aux` | 0.6391 ± 0.0209 | 0.5484 ± 0.0568 | 0.1877 ± 0.0051 | 8.00 / 6.96 | 67.0 (172.0) | 8345.7 ± 474.0 | 32.3 | 7400.2 ± 323.3 |
| `B2_router_bias` | 0.6189 ± 0.0025 | 0.4460 ± 0.0621 | 0.0423 ± 0.0013 | 8.00 / 7.31 | 66.0 (164.0) | 8246.3 ± 594.0 | 32.0 | 8089.2 ± 1310.7 |
| `B3_frozen_p3` | 0.5998 ± 0.0106 | 0.4977 ± 0.1009 | 0.0409 ± 0.0102 | 8.00 / 7.13 | 69.0 (188.0) | 8622.0 ± 510.7 | 31.7 | 7641.2 ± 549.9 |
| `M_inst_tile_p3` | 0.5967 ± 0.0021 | 0.1978 ± 0.0621 | 0.0256 ± 0.0067 | 8.00 / 7.83 | 53.3 (62.7) | 6817.4 ± 464.9 | 26.7 | 6203.8 ± 375.4 |
| `R5_inverted_tile_pressure` | 0.6411 ± 0.0030 | 1.2816 ± 0.2172 | 1.2187 ± 0.2127 | 5.00 / 3.74 | 63.7 (145.3) | 7862.6 ± 298.8 | 34.0 | 7895.3 ± 408.5 |
| `R5_shuffled_labels` | 0.1860 ± 0.0305 | 0.1713 ± 0.1148 | 0.0380 ± 0.0132 | 8.00 / 7.83 | 53.0 (60.0) | 6764.5 ± 296.7 | 26.7 | 6426.4 ± 431.8 |

### Regime: `zipf_to_uniform` — Skewed Zipf(s=1.35) train -> Uniform test (EXP-Q125 Arm 1 frozen-wall shift regime)

- **Splits:** train=`960`, val=`320`, test=`480` | `d_in=24`, `C=4`, matched params=`3944`, seeds=`[42, 137, 2026]`, epochs=`25`, silicon=`E=8, d=256, trials=31`

| Router | Test Macro-F1 | Test Load CV | Train Load CV | Active / Eff Exp | `Bt=8` Waves (Waste) | `Bt=8` C11 `ns/tok` | `Bt=16` Waves | `Bt=16` C11 `ns/tok` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `B0_softmax_naive` | 0.8692 ± 0.0087 | 0.4138 ± 0.1008 | 0.5573 ± 0.0806 | 8.00 / 7.26 | 174.0 (432.0) | 8721.3 ± 236.2 | 90.3 | 8092.3 ± 168.6 |
| `B1_softmax_aux` | 0.8782 ± 0.0078 | 0.3879 ± 0.0191 | 0.1998 ± 0.0623 | 8.00 / 7.42 | 172.7 (421.3) | 8649.3 ± 147.5 | 88.0 | 7893.8 ± 154.7 |
| `B2_router_bias` | 0.8755 ± 0.0151 | 0.4143 ± 0.0600 | 0.0184 ± 0.0016 | 8.00 / 7.32 | 174.0 (432.0) | 8716.1 ± 133.3 | 91.0 | 8126.3 ± 132.6 |
| `B3_frozen_p3` | 0.8601 ± 0.0217 | 0.4644 ± 0.0282 | 0.0213 ± 0.0047 | 8.00 / 7.14 | 173.7 (429.3) | 8702.3 ± 62.5 | 90.3 | 8081.3 ± 222.0 |
| `M_inst_tile_p3` | 0.8578 ± 0.0064 | 0.0904 ± 0.0289 | 0.0824 ± 0.0405 | 8.00 / 7.96 | 136.3 (130.7) | 7037.1 ± 132.2 | 71.7 | 6549.4 ± 107.2 |
| `R5_inverted_tile_pressure` | 0.8722 ± 0.0079 | 0.7971 ± 0.1234 | 0.8957 ± 0.1259 | 7.67 / 5.94 | 176.7 (453.3) | 8820.1 ± 16.8 | 92.0 | 8221.9 ± 217.1 |
| `R5_shuffled_labels` | 0.2269 ± 0.0236 | 0.1817 ± 0.0164 | 0.1668 ± 0.1671 | 8.00 / 7.87 | 140.3 (162.7) | 7245.7 ± 144.9 | 74.7 | 6814.0 ± 107.2 |

### Regime: `uniform_to_burst` — Uniform train -> Skewed Burst Zipf(s=1.50) test (reverse test-time congestion shift)

- **Splits:** train=`960`, val=`320`, test=`480` | `d_in=24`, `C=4`, matched params=`3944`, seeds=`[42, 137, 2026]`, epochs=`25`, silicon=`E=8, d=256, trials=31`

| Router | Test Macro-F1 | Test Load CV | Train Load CV | Active / Eff Exp | `Bt=8` Waves (Waste) | `Bt=8` C11 `ns/tok` | `Bt=16` Waves | `Bt=16` C11 `ns/tok` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `B0_softmax_naive` | 0.8470 ± 0.0048 | 0.6330 ± 0.1138 | 0.4049 ± 0.0615 | 7.33 / 6.45 | 177.0 (456.0) | 8183.5 ± 247.1 | 92.7 | 7963.8 ± 426.1 |
| `B1_softmax_aux` | 0.8461 ± 0.0173 | 0.5238 ± 0.0575 | 0.1740 ± 0.0657 | 8.00 / 7.04 | 174.0 (432.0) | 8082.0 ± 87.9 | 89.7 | 7645.8 ± 197.7 |
| `B2_router_bias` | 0.8580 ± 0.0082 | 0.5292 ± 0.0610 | 0.0325 ± 0.0030 | 8.00 / 7.01 | 174.0 (432.0) | 8101.4 ± 285.4 | 90.3 | 7743.0 ± 342.5 |
| `B3_frozen_p3` | 0.8459 ± 0.0135 | 0.5404 ± 0.0637 | 0.0236 ± 0.0025 | 8.00 / 7.00 | 171.3 (410.7) | 7943.5 ± 265.7 | 88.7 | 7576.7 ± 213.5 |
| `M_inst_tile_p3` | 0.8361 ± 0.0190 | 0.2719 ± 0.0697 | 0.0423 ± 0.0104 | 8.00 / 7.71 | 138.3 (146.7) | 6571.7 ± 130.7 | 72.0 | 6308.3 ± 394.9 |
| `R5_inverted_tile_pressure` | 0.8525 ± 0.0080 | 0.8444 ± 0.0697 | 0.5212 ± 0.2283 | 7.67 / 5.94 | 174.3 (434.7) | 8006.5 ± 251.5 | 88.7 | 7650.9 ± 342.3 |
| `R5_shuffled_labels` | 0.2606 ± 0.0299 | 0.2121 ± 0.0949 | 0.0293 ± 0.0127 | 8.00 / 7.80 | 138.0 (144.0) | 6582.3 ± 231.7 | 73.3 | 6389.7 ± 185.3 |

## 5. Mandatory R5 Falsification Controls (`KG_4`)

| R5 Control Check | Passed |
|---|---|
| `m6_natural_shift_r5_inv_collapses_effective_experts` | `True` |
| `m6_natural_shift_r5_inv_inflates_bt8_waves` | `True` |
| `m6_natural_shift_r5_inv_worsens_bt8_c11_ns_tok` | `True` |
| `m6_natural_shift_r5_inv_worsens_te_cv` | `True` |
| `m6_natural_shift_r5_shuffled_labels_chance_f1` | `True` |
| `uniform_to_burst_r5_inv_collapses_effective_experts` | `True` |
| `uniform_to_burst_r5_inv_inflates_bt8_waves` | `True` |
| `uniform_to_burst_r5_inv_worsens_bt8_c11_ns_tok` | `True` |
| `uniform_to_burst_r5_inv_worsens_te_cv` | `True` |
| `uniform_to_burst_r5_shuffled_labels_chance_f1` | `True` |
| `zipf_to_uniform_r5_inv_collapses_effective_experts` | `True` |
| `zipf_to_uniform_r5_inv_inflates_bt8_waves` | `True` |
| `zipf_to_uniform_r5_inv_worsens_bt8_c11_ns_tok` | `True` |
| `zipf_to_uniform_r5_inv_worsens_te_cv` | `True` |
| `zipf_to_uniform_r5_shuffled_labels_chance_f1` | `True` |

