# EXP-Q125 (Track S257) Arm 1 Report: Fluid $p$-Laplacian MoE Routing & *Physarum* Continuous Pruning

- **Overall Arm 1 Verdict:** `PARTIAL`
- **Novelty Tag:** `N0` (N0 synthesis/empirical characterization pending blinded non-Claude external multi-architecture verification; prior art explicitly credited in PREREG_Q125.md.)
- **PREREG SHA-256:** `21142d60272081227550e572255535b6704ab8c54d13df914e65bc34b9a26000`
- **INTERPOSE SHA-256:** `58459c5ac58d78450d30e0e457a227aacc53e5126a4ca9b0d945eb6d2c9d4e85`
- **ARM1_RESULTS SHA-256:** `303829865b4761595e1cf2dcdcc14ab47dcb18f07ad8468503694bbdc224fbc5`

## 1. Kill-Gate Summary (Strictly Derived from `ARM1_RESULTS.json`)

| Kill Gate | Status | Passed |
|---|---|---|
| `KG_0_exact_q_oracle` | `PASS` | `True` |
| `KG_1_arm1a_turbulent_routing` | `PARTIAL` | `False` |
| `KG_2_arm1b_physarum_pruning` | `PASS` | `True` |
| `KG_3_r5_falsification_controls` | `PASS` | `True` |
| `KG_4_arm2_impedance_quant` | `PENDING_ARM2` | `False` |
| `KG_5_arm3_physarum_es` | `PENDING_ARM3` | `False` |

## 2. Exact-$\mathbb{Q}$ (`fractions.Fraction`) Oracle Verification

- **All Exact-$\mathbb{Q}$ Theorems Passed:** `True`
- **Theorem Q1a (Turbulent $p=3$ Relaxation + R5 Inversion):** `True` (3 exact rational cases)
- **Theorem Q1b (Discrete 32-Token Top-2 Stream):** `True` — max share `1/2` (naive, 2/8 active) -> `11/64` (turbulent $p=3$, 8/8 active); R5 inverted `1/2` (2/8 active)
- **Theorem Q1c (Integral Turbulent Wall Resistance Fixed Point & Contraction):** `True` (`fixed_point_exact=True`, `strict_overload_reduced=True`)
- **Theorem Q2 (*Physarum* Decay & Parallel Competition):** `True` — exact closed-form geometric zero-flux collapse ($\mu \in \{1, 2\}$) and coupled parallel selection (`shortest_share_monotone=True`)

## 3. Benchmark A — Real Track S254 Dataset (`m6_harness_oracle`, 5-class `task_lane`)

- **Splits:** train=593, val=137, test=182 | `d_in=48`, `C=5`, matched params=`7344`, seeds=`[42, 137, 2026]`, epochs=`30`

### Router Comparison (3-Seed Mean ± Std)

| Router | Test Macro-F1 | Test Acc | Test Load CV | Train Load CV | Max Share | Active Exp (/8) | Norm Entropy |
|---|---|---|---|---|---|---|---|
| `B0_softmax_naive` | 0.6495 ± 0.0154 | 0.7051 ± 0.0202 | 0.7602 ± 0.0796 | 0.7663 ± 0.1216 | 0.2546 | 6.00 | 0.8104 |
| `B1_softmax_aux` | 0.6391 ± 0.0209 | 0.6923 ± 0.0162 | 0.5484 ± 0.0568 | 0.1877 ± 0.0051 | 0.2601 | 8.00 | 0.9326 |
| `B2_router_bias` | 0.6189 ± 0.0025 | 0.6868 ± 0.0045 | 0.4460 ± 0.0621 | 0.0423 ± 0.0013 | 0.2482 | 8.00 | 0.9564 |
| `M_turbulent_p3` | 0.5998 ± 0.0106 | 0.6648 ± 0.0119 | 0.4977 ± 0.1009 | 0.0409 ± 0.0102 | 0.2445 | 8.00 | 0.9439 |
| `M_turb_p3_prop` | 0.6225 ± 0.0164 | 0.6868 ± 0.0179 | 0.4766 ± 0.0414 | 0.2498 ± 0.0461 | 0.2463 | 8.00 | 0.9463 |
| `M_turbulent_p1.5` | 0.6442 ± 0.0130 | 0.6996 ± 0.0137 | 0.4891 ± 0.0585 | 0.0294 ± 0.0061 | 0.2418 | 8.00 | 0.9476 |
| `M_turbulent_p2.0` | 0.6301 ± 0.0082 | 0.6960 ± 0.0026 | 0.4893 ± 0.0647 | 0.0401 ± 0.0085 | 0.2491 | 8.00 | 0.9475 |
| `M_turbulent_p4.0` | 0.6303 ± 0.0160 | 0.6886 ± 0.0113 | 0.5266 ± 0.0900 | 0.0443 ± 0.0129 | 0.2491 | 8.00 | 0.9391 |
| `R5_inverted_pressure` | 0.6423 ± 0.0149 | 0.6923 ± 0.0162 | 1.7321 ± 0.0000 | 1.7321 ± 0.0000 | 0.5000 | 2.00 | 0.3333 |
| `R5_shuffled_labels` | 0.1714 ± 0.0143 | 0.2454 ± 0.0026 | 0.5479 ± 0.0223 | 0.0530 ± 0.0024 | 0.2582 | 8.00 | 0.9339 |

### Phase 1b — *Physarum* Continuous Pruning vs Magnitude & Random (on Trained `M_turbulent_p3`)

- **Unpruned (0% sparsity):** Test Macro-F1 = `0.5998`, Test Acc = `0.6648`

| Pruning Method | 25% Sparsity F1 | 50% Sparsity F1 | 75% Sparsity F1 | Mean F1 (25–75%) | 75% Sparsity Acc |
|---|---|---|---|---|---|
| `M_physarum_prune` | 0.6021 ± 0.0076 | 0.6108 ± 0.0185 | 0.5212 ± 0.0457 | 0.5780 | 0.6026 |
| `B0_magnitude_prune` | 0.6023 ± 0.0135 | 0.5948 ± 0.0132 | 0.4969 ± 0.0422 | 0.5647 | 0.5183 |
| `B1_random_prune` | 0.5272 ± 0.0362 | 0.4847 ± 0.0392 | 0.3853 ± 0.0455 | 0.4657 | 0.4927 |

## 4. Benchmark B — Controlled Zipfian-Skewed Multi-Regime (`zipf_regime8`, 4-class)

- **Splits:** train=960, val=320, test=480 | `d_in=24`, `C=4`, matched params=`3944`, seeds=`[42, 137, 2026]`, epochs=`25`

### Router Comparison (3-Seed Mean ± Std)

| Router | Test Macro-F1 | Test Acc | Test Load CV | Train Load CV | Max Share | Active Exp (/8) | Norm Entropy |
|---|---|---|---|---|---|---|---|
| `B0_softmax_naive` | 0.8829 ± 0.0059 | 0.8840 ± 0.0055 | 0.3908 ± 0.1046 | 0.5455 ± 0.0652 | 0.2059 | 7.67 | 0.9541 |
| `B1_softmax_aux` | 0.8651 ± 0.0138 | 0.8660 ± 0.0130 | 0.3421 ± 0.0535 | 0.1784 ± 0.0689 | 0.1847 | 8.00 | 0.9690 |
| `B2_router_bias` | 0.8714 ± 0.0079 | 0.8729 ± 0.0074 | 0.4149 ± 0.0424 | 0.0219 ± 0.0093 | 0.2028 | 8.00 | 0.9551 |
| `M_turbulent_p3` | 0.8734 ± 0.0044 | 0.8743 ± 0.0043 | 0.4662 ± 0.0073 | 0.0104 ± 0.0016 | 0.2156 | 8.00 | 0.9444 |
| `M_turb_p3_prop` | 0.8774 ± 0.0109 | 0.8785 ± 0.0103 | 0.3573 ± 0.1173 | 0.2001 ± 0.0539 | 0.1906 | 8.00 | 0.9646 |
| `M_turbulent_p1.5` | 0.8801 ± 0.0076 | 0.8812 ± 0.0074 | 0.4755 ± 0.0097 | 0.0238 ± 0.0081 | 0.2142 | 8.00 | 0.9416 |
| `M_turbulent_p2.0` | 0.8678 ± 0.0096 | 0.8688 ± 0.0103 | 0.4233 ± 0.0542 | 0.0198 ± 0.0013 | 0.2056 | 8.00 | 0.9525 |
| `M_turbulent_p4.0` | 0.8780 ± 0.0059 | 0.8792 ± 0.0059 | 0.4352 ± 0.0252 | 0.0259 ± 0.0116 | 0.2028 | 8.00 | 0.9510 |
| `R5_inverted_pressure` | 0.8707 ± 0.0079 | 0.8715 ± 0.0080 | 1.7321 ± 0.0000 | 1.7321 ± 0.0000 | 0.5000 | 2.00 | 0.3333 |
| `R5_shuffled_labels` | 0.2485 ± 0.0350 | 0.2493 ± 0.0357 | 0.4257 ± 0.0822 | 0.0324 ± 0.0104 | 0.2153 | 8.00 | 0.9519 |

### Phase 1b — *Physarum* Continuous Pruning vs Magnitude & Random (on Trained `M_turbulent_p3`)

- **Unpruned (0% sparsity):** Test Macro-F1 = `0.8734`, Test Acc = `0.8743`

| Pruning Method | 25% Sparsity F1 | 50% Sparsity F1 | 75% Sparsity F1 | Mean F1 (25–75%) | 75% Sparsity Acc |
|---|---|---|---|---|---|
| `M_physarum_prune` | 0.8728 ± 0.0025 | 0.8496 ± 0.0091 | 0.7270 ± 0.0365 | 0.8164 | 0.7264 |
| `B0_magnitude_prune` | 0.8742 ± 0.0056 | 0.8184 ± 0.0296 | 0.6296 ± 0.0245 | 0.7740 | 0.6326 |
| `B1_random_prune` | 0.7355 ± 0.0441 | 0.6126 ± 0.0233 | 0.5354 ± 0.0146 | 0.6278 | 0.5500 |

## 5. Mandatory R5 Falsification Controls (`KG_3`)

| R5 Check | Triggered / Passed |
|---|---|
| `m6_inverted_worsens_max_share` | `True` |
| `m6_inverted_worsens_test_cv` | `True` |
| `m6_random_prune_trails_physarum_75pct` | `True` |
| `m6_shuffled_labels_chance_f1` | `True` |
| `zipf_inverted_worsens_max_share` | `True` |
| `zipf_inverted_worsens_test_cv` | `True` |
| `zipf_random_prune_trails_physarum_75pct` | `True` |
| `zipf_shuffled_labels_chance_f1` | `True` |
