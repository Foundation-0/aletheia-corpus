# EXP-Q126 (Track S258) Arm 2 Report: Hardware-in-the-Loop (HIL) Physarum Conductance-ES Through Real Silicon Cliffs

- **Overall Verdict:** `PASS` | **Novelty Tag:** `N0`
- **Pinned CPU Core:** `Core 1` (`48 KiB L1d`, `1.28 MiB L2`, live `CLOCK_MONOTONIC_RAW` nanoseconds)
- **Dataset & Model:** Track S254 `track-s254-m5-lean-triage` (`proof_tier_3class`, `512` train batch / `3106` strictly held-out test theorems, `25` R5-quarantined)
- **Joint Optimization Space:** `d = 35` (`8` 2D quadrant precision knobs across `4` blocks + `4` per-block SIMD widths + `23` continuous weights), `lambda = 0.00010 / ns`, budget = `600` evals/seed across `5` seeds `[42, 137, 2026, 777, 999]`

## 1. Exact-Q Non-Convex Pareto Cliff & Conductance Oracle

- `all_passed`: `True` | FLOP-proxy winner: `C_flop_proxy_opt` (`114688 B > 49152 B`) vs true impedance winner: `C_hil_l1d_pareto_opt` (`45056 B <= 49152 B`)
- Non-monotonic SIMD alignment witness (`135 -> 136` ch): `2283/5 ns -> 1972/5 ns` (`simd_nonmonotonic_inversion=True`)
- Exact-Q conductance trace conservation: `trace_residual_zero_all_steps=True`, `r5_inv_reverses_valley_cliff=True`, exact-Z budget `unbudgeted_evals=0`

## 2. Live Core 1 C11 AVX2 Engine & Measured Silicon Cliffs

- AVX2 vs scalar C11 reference parity: `max_int_diff = 0`, `max_logit_diff = 0.0`
- ASan + UBSan standalone binary (`hil_silicon_san`): `rc = 0`, `stderr_len = 0`, `passed = True`
- Measured `48 KiB L1d` cliff (`INT8 192 ch / 48 KiB` vs `224 ch / 56 KiB`): `493.0 ns -> 689.4 ns` (`2.39x` marginal ns/channel cliff!)
- Measured non-monotonic SIMD alignment cliff (`INT8 135 ch -> 136 ch`): `403.1 ns -> 341.4 ns` (`-61.7 ns` drop for `+1` channel!)
- Measured FLOP-proxy inversion on live silicon (`Q2LUT 512 ch / 32 KiB` vs `INT8 448 ch / 112 KiB`): `912.2 ns` vs `1436.5 ns` (`1.57x` faster despite `+14.3%` MORE FLOPs!)

## 3. Held-Out Test & Live Silicon Pareto Results (5 Seeds, Exact Matched Budget)

| Method | Held-Out Test NLL | Held-Out Macro-F1 | Real Silicon ns (Mean +/- Std) | Speedup vs B0 | Real Composite J (Test) | Active Ch | Active KiB | Auto L1d Rate | Evals-to-Target |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `B0_uniform_int8` | 0.8717 +/- 0.0000 | 0.4891 +/- 0.0000 | 2833.6 +/- 0.0 | 1.00x | 1.1551 +/- 0.0000 | 896 | 224.0 | 0% | 600.0 |
| `B1_flop_proxy_es` | 0.9328 +/- 0.0178 | 0.4507 +/- 0.0040 | 663.9 +/- 68.7 | 4.32x | 0.9992 +/- 0.0159 | 185 | 25.9 | 100% | 146.2 |
| `B2_hil_isotropic_es` | 0.8592 +/- 0.0089 | 0.5013 +/- 0.0082 | 1643.2 +/- 110.4 | 1.73x | 1.0235 +/- 0.0181 | 816 | 50.2 | 20% | 600.0 |
| `M_hil_physarum_es` | 0.8720 +/- 0.0293 | 0.4743 +/- 0.0123 | 855.4 +/- 303.3 | 3.86x | 0.9575 +/- 0.0484 | 408 | 36.5 | 80% | 283.6 |
| `R5_inverted_conductance` | 0.8767 +/- 0.0129 | 0.4924 +/- 0.0153 | 1407.8 +/- 293.3 | 2.11x | 1.0175 +/- 0.0346 | 622 | 53.8 | 40% | 422.8 |
| `R5_shuffled_latency` | 0.8828 +/- 0.0176 | 0.4993 +/- 0.0105 | 2574.8 +/- 195.4 | 1.11x | 1.1403 +/- 0.0276 | 819 | 150.8 | 0% | 1.8 |

## 4. Autonomous L1d Discovery, Budget Savings & R5 Causality

- **Composite J & Pareto Advantage:** `M_hil_physarum_es` achieves the lowest real held-out composite `J = 0.9575` (`-0.1976` vs `B0_uniform_int8`, `-0.0417` vs hardware-blind `B1_flop_proxy_es`, `-0.0660` vs `B2_hil_isotropic_es`) at `855.4 ns` (`3.31x` faster than `B0`, `1.92x` faster than `B2`). Hardware-blind `B1_flop_proxy_es` can only reduce FLOPs by aggressively pruning to `185` channels (`Q2LUT` active-block usage `7%`), degrading Test NLL to `0.9328` and Macro-F1 to `0.4507`, whereas `M_hil_physarum_es` autonomously shifts `77%` of active blocks to `2-bit vpshufb` (`Q2LUT`) to pack `408` channels inside `L1d` with Test NLL `0.8720` and Macro-F1 `0.4743`.
- **Autonomous L1d Discovery (ZERO `48 KiB` hint in objective):** `M_hil_physarum_es` pins `80%` of seeds inside `48 KiB L1d` (mean SIMD-aligned channel fraction `99.6%`), compared to `100%` for `B1_flop_proxy_es` and `0%` for `R5_shuffled_latency`.
- **Query Budget Savings vs `B2_hil_isotropic_es`:** `52.7%` fewer evaluations to reach target composite `J`.
- **R5 Causal Margins:** `R5_inverted_conductance` degrades real composite `J` by `+0.0600` (`1407.8 ns`); `R5_shuffled_latency` degrades real composite `J` by `+0.1828` (`2574.8 ns`, `3.01x` slower than `M_hil_physarum_es`).

## 5. Discovered Per-Seed Configurations (`M_hil_physarum_es`)

| Seed | Modes | Widths | Active KiB | In L1d | SIMD Ch% | Real ns | Test NLL | Test F1 |
|---:|---|---|---:|---|---:|---:|---:|---:|
| 42 | `Q2LUT/INT8/INT4/Q2LUT` | `[224, 0, 0, 0]` | 14.0 | `True` | 100.0% | 408.4 | 0.8519 | 0.4719 |
| 137 | `Q2LUT/Q2LUT/Q2LUT/Q2LUT` | `[224, 160, 80, 224]` | 43.0 | `True` | 100.0% | 1294.7 | 0.8575 | 0.4874 |
| 2026 | `INT8/Q2LUT/Q2LUT/INT4` | `[144, 75, 129, 32]` | 52.8 | `False` | 98.9% | 1065.3 | 0.9247 | 0.4529 |
| 777 | `INT8/Q2LUT/INT4/Q2LUT` | `[121, 128, 0, 96]` | 44.2 | `True` | 99.7% | 718.2 | 0.8819 | 0.4855 |
| 999 | `INT4/Q2LUT/Q2LUT/Q2LUT` | `[51, 224, 128, 0]` | 28.4 | `True` | 99.3% | 790.1 | 0.8438 | 0.4739 |

## 6. Programmatic Kill-Gates

- `KG2_1_exact_q_pareto_cliff_oracle`: `True`
- `KG2_2_c11_avx2_parity_and_asan_ubsan`: `True`
- `KG2_3_matched_budgeted_objective`: `True`
- `KG2_4_beats_b0_and_b1_flop_proxy`: `True`
- `KG2_5_beats_b2_isotropic_and_saves_evals`: `True`
- `KG2_6_autonomous_l1d_discovery`: `True`
- `KG2_7_r5_inverted_and_shuffled_degrade`: `True`
