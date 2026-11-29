# Track S210 Stage-1 Report (`EXP-Q105a`: `LoopQuant` + `xllm-loop` on `SiliQwen 2.0`)

- **Models:** BF16 `Qwen/Qwen2.5-1.5B-Instruct` (`989aa7980e4cf806f80c7fef2b1adb7bc71aa306`) & quantized `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`, `rot_mode=1`, `4.7304 bpw`)
- **PREREGISTRATION.md SHA-256:** `b6c74f07e9f9448566c9dfd331e10fe4b79c2a8dac304b257d77109d05a7a037` | **Paired Outcomes SHA-256:** `e125946d63aa6e166ca0f7bf1e022e2699e3818fde475121e348629c188f6a5a`
- **Decision:** `PARTIAL_UNLOCK` (`overall_pass=False`)
- **Primary (`cal`-selected) Treatment:** `slqw_loopquant_xllm` (eval-best: `slqw_xllm_loop`)
- **Kill Gates:** `KG-1=False`, `KG-2=True`, `KG-3=False`, `KG-4=True`
- **Bitwidth / Storage Budget:** `LoopQuant` overhead `+0.00508 bpw` (`980,992 B`), `xllm-loop` `Q_l` overhead `+0.00204 bpw` (`393,216 B`); exact `U1_G32` 4-bit weights on `L12..L15`, `backprop_bytes=0 B`.

## 1. Held-Out Eval Summary (`N_eval=1164`: ARC-Easy `800` + ARC-Challenge `300` + S200 `64` + WT2 `32x128`)

| Arm | `acc_norm` | `acc_01` | `L_ans` | `L_margin` | `NLL_unif` | `WT2 PPL` | `H15 Cos Drift` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `bf16_k1` | `0.6357` | `0.6521` | `-2.8123` | `-1.1956` | `2.7194` | `23.657` | `0.000000` |
| `bf16_k2` | `0.6564` | `0.6546` | `-2.7649` | `-1.1724` | `2.7531` | `24.014` | `0.000000` |
| `slqw_base_k1` | `0.6400` | `0.6392` | `-2.8259` | `-1.1981` | `2.7072` | `25.206` | `0.016600` |
| `slqw_base_k2` | `0.6460` | `0.6572` | `-2.8353` | `-1.1756` | `2.7499` | `25.689` | `0.011644` |
| `slqw_loopquant_k1` | `0.6366` | `0.6435` | `-2.8994` | `-1.2025` | `2.7387` | `25.146` | `0.013170` |
| `slqw_loopquant_k2` | `0.6426` | `0.6529` | `-2.8958` | `-1.1763` | `2.7668` | `25.698` | `0.008299` |
| `slqw_xllm_loop_k2` | `0.6452` | `0.6538` | `-2.8314` | `-1.1757` | `2.7485` | `25.703` | `0.011330` |
| `slqw_loopquant_xllm_k2` | `0.6443` | `0.6512` | `-2.9008` | `-1.1754` | `2.7676` | `25.811` | `0.008606` |
| `null_shuffled_hessian_k1` | `0.6469` | `0.6546` | `-2.8682` | `-1.1887` | `2.7643` | `26.129` | `0.093314` |
| `null_shuffled_hessian_k2` | `0.6349` | `0.6435` | `-3.0451` | `-1.1956` | `2.7706` | `26.564` | `0.074042` |
| `null_random_ortho_k2` | `0.6443` | `0.6512` | `-2.8351` | `-1.1746` | `2.7476` | `25.716` | `0.011951` |
| `null_combined_k2` | `0.6375` | `0.6418` | `-3.0553` | `-1.1948` | `2.7698` | `26.540` | `0.074207` |

## 2. Reference Baselines & Treatment Kill-Gate Tests (`10,000` Paired Permutations)

- **BF16 Reference Ceiling:** `K=1 -> K=2` `acc_norm` `0.6357 -> 0.6564` (`+2.06 pp`, `p=0.00490`), `L_ans` `+0.0473` (`p=0.00010`), `L_margin` `+0.0232` (`p=0.00010`).
- **SiliQwen 2.0 Baseline Obstruction:** `K=1 -> K=2` `acc_norm` `0.6400 -> 0.6460` (`+0.60 pp`, `p=0.26947`), `L_ans` `-0.0094` (`p=0.77082`).

| Treatment | `KG-1/2/3` | `d_acc(K2-K1)` (`p`) | `vs Base K2` (`p`) | `vs Matched Null` (`p`) | `K1 d_acc` / `WT2 dPPL (K1/K2)` | `H15 Drift Cut` | `d_L_ans (K2-K1)` (`p`) | `rho(L_ans)` |
|---|---|---|---|---|---|---|---|---:|
| `slqw_loopquant` | `False/True/False` | `+0.60 pp` (`0.28667`) | `-0.34 pp` (`0.82792`) | `+0.77 pp` (`0.21548`) | `-0.34 pp` / `-0.059` / `+0.009` | `+28.73%` | `+0.0036` (`0.39996`) | `0.9512` |
| `slqw_xllm_loop` | `False/True/False` | `+0.52 pp` (`0.31087`) | `-0.09 pp` (`0.77292`) | `+0.09 pp` (`0.50005`) | `+0.00 pp` / `+0.000` / `+0.014` | `+2.70%` | `-0.0056` (`0.67483`) | `0.9535` |
| `**slqw_loopquant_xllm**` | `False/True/False` | `+0.77 pp` (`0.22208`) | `-0.17 pp` (`0.71923`) | `+0.69 pp` (`0.24348`) | `-0.34 pp` / `-0.059` / `+0.121` | `+26.09%` | `-0.0014` (`0.53985`) | `0.9501` |

## 3. Suite Breakdown & Calibration Diagnostics

| Arm | `ARC-Easy acc_norm` | `ARC-Chal acc_norm` | `S200 acc_norm` | `WT2 H15 Drift` |
|---|---:|---:|---:|---:|
| `bf16_k1` | `0.7400` | `0.4300` | `0.2969` | `0.000000` |
| `bf16_k2` | `0.7662` | `0.4467` | `0.2656` | `0.000000` |
| `slqw_base_k1` | `0.7462` | `0.4267` | `0.3125` | `0.014451` |
| `slqw_base_k2` | `0.7525` | `0.4367` | `0.2969` | `0.011734` |
| `slqw_loopquant_k1` | `0.7362` | `0.4400` | `0.3125` | `0.014400` |
| `slqw_loopquant_k2` | `0.7538` | `0.4233` | `0.2812` | `0.011870` |
| `slqw_xllm_loop_k2` | `0.7525` | `0.4300` | `0.3125` | `0.011770` |
| `slqw_loopquant_xllm_k2` | `0.7500` | `0.4333` | `0.3125` | `0.012282` |
| `null_shuffled_hessian_k2` | `0.7338` | `0.4233` | `0.3906` | `0.029779` |
| `null_random_ortho_k2` | `0.7500` | `0.4333` | `0.3125` | `0.011934` |
| `null_combined_k2` | `0.7350` | `0.4300` | `0.3906` | `0.030366` |

## 4. Hardware Resources, Live NVML Telemetry (`KG-4`), & Scope

- **Primary Treatment Summary (`slqw_loopquant_xllm`):** `K=2 - K=1` = `+0.77 pp` (BF16 gap recovery ratio = `0.375`), `H15` cosine drift cut = `+26.09%` (`p=0.00010`), `L_choice_margin(K2-K1)` = `+0.0271` (`p=0.00010`).
- **Selected `cal` Hyperparameters:** `eta_bf16=0.5`, `eta_base=0.375`, `eta_lq=0.375`, `xllm_base={'alpha_err': 0.5, 'alpha_pre': 0.25, 'eta_1': 0.375, 'eta_2': 0.375}`, `xllm_lq={'alpha_err': 1.0, 'alpha_pre': 0.0, 'eta_1': 0.375, 'eta_2': 0.375}`.
- **Resources:** `peak_vram_gib=6.123`, `cuda_alloc_after_bytes=0 B`, `total_tokens=4017091`.
- **Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `76.42 W`, `0.01097 J/tok`, `91.17 tok/J`, `12.239032 Wh`, `peak=77.0 C` (`56834` samples @ `98.6 Hz`) — Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **Verification Scope:** `--check` verifies `PREREGISTRATION.md` SHA-256, `paired_outcomes.json` SHA-256, 10,000-perm `KG-1..KG-4` re-derivation, `STAGE1_REPORT.md` exact parity, and AST/text hygiene offline in pure stdlib; GPU forward scores, calibration, drift, WT2, VRAM, and NVML are immutable live-GPU measurements.
