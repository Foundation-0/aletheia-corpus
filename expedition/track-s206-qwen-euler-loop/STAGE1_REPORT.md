# Track S206 Stage-1 Report (`EXP-Q103a`: `P259e` `K=2` Damped Euler vs Heavy-Ball & Null)

- **Models:** BF16 `Qwen/Qwen2.5-1.5B-Instruct` (`989aa7980e4cf806f80c7fef2b1adb7bc71aa306`) & quantized `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`, `rot_mode=1`)
- **PREREG SHA-256:** `739576f963a932f9265b1e1798b1dd49073daa61bf9105e4d44873cf531e02d4` | **Paired Outcomes SHA-256:** `6343e987536eb87ec527ad5619d15b981df63c629517217c61f962da04d27ca7`
- **Decision:** `PARTIAL_UNLOCK` (`overall_pass=False`)
- **Kill Gates:** `KG-1=False` (`bf16=True`, `siliqwen2=False`), `KG-2=False` (`bf16=True`, `siliqwen2=False`), `KG-3=True`, `KG-4=True`
- **Novelty & Oracle Tags (`SOP-18`):** `N0` (`P259e` / `TFLT`), `N1` (cal-selected `K=2` Damped Euler vs Heavy-Ball vs `null_band` across BF16 `Qwen2.5-1.5B` & quantized `SiliQwen 2.0` + `S200` `L_ans`/`L_MCF` + micro-MoE thrash ablation), `backprop_bytes_rollout=0 B`.

## 1. Cal-Only Tuning (`N_cal=224`) & Combined Held-Out Eval (`N_eval=1164`)
### BF16 Qwen2.5-1.5B-Instruct (`cal`-selected `eta*=0.375`, overhead `+11.2%`)
| Arm | `acc_01` | `acc_norm` | `ans_acc_tok` | `L_ans` | `NLL_unif` | `tok/s` |
|---|---:|---:|---:|---:|---:|---:|
| `k1_baseline` | `0.6521` | `0.6340` | `0.6452` | `-2.8116` | `2.5668` | `5063.4` |
| `k2_damped_euler` | `0.6692` | `0.6667` | `0.6735` | `-2.8388` | `2.6047` | `4552.5` |
| `k2_heavy_ball` | `0.6486` | `0.6392` | `0.6469` | `-2.7809` | `2.6064` | `4548.5` |
| `null_band` | `0.6375` | `0.6057` | `0.6160` | `-3.0293` | `2.6092` | `4558.2` |
| `null_wrong_sign` | `0.6615` | `0.6624` | `0.6667` | `-2.9323` | `2.6173` | `4544.5` |

- **Paired Permutation Tests (`bf16`):** `Euler vs K=1` (`d_L_ans=-0.02716`, `p=0.96841`; `d_acc_norm=+0.0326`, `p=0.00040`), `Euler vs null_band` (`d_L_ans=+0.19050`, `p=0.00020`; `d_acc_norm=+0.0610`, `p=0.00020`), `Euler vs Heavy-Ball` (`d_L_ans=-0.05786`, `p=1.00000`; `d_acc_norm=+0.0275`, `p=0.00080`)

### Quantized SiliQwen 2.0 (.slqw v2) (`cal`-selected `eta*=0.375`, overhead `+11.9%`)
| Arm | `acc_01` | `acc_norm` | `ans_acc_tok` | `L_ans` | `NLL_unif` | `tok/s` |
|---|---:|---:|---:|---:|---:|---:|
| `k1_baseline` | `0.6400` | `0.6418` | `0.6271` | `-2.8277` | `2.5646` | `5080.6` |
| `k2_damped_euler` | `0.6581` | `0.6435` | `0.6546` | `-2.8389` | `2.6003` | `4541.7` |
| `k2_heavy_ball` | `0.6418` | `0.6332` | `0.6323` | `-2.8381` | `2.6057` | `4531.6` |
| `null_band` | `0.6220` | `0.6031` | `0.6100` | `-3.0832` | `2.6057` | `4553.6` |
| `null_wrong_sign` | `0.6460` | `0.6435` | `0.6460` | `-2.9071` | `2.6151` | `4545.4` |

- **Paired Permutation Tests (`siliqwen2`):** `Euler vs K=1` (`d_L_ans=-0.01121`, `p=0.80944`; `d_acc_norm=+0.0017`, `p=0.44911`), `Euler vs null_band` (`d_L_ans=+0.24429`, `p=0.00020`; `d_acc_norm=+0.0404`, `p=0.00020`), `Euler vs Heavy-Ball` (`d_L_ans=-0.00082`, `p=0.51790`; `d_acc_norm=+0.0103`, `p=0.14237`)

## 2. Suite Breakdown (`ARC-Easy`, `ARC-Challenge`, & `S200` `L_ans`/`L_MCF` Stability)
| Model / Arm | `ARC-Easy acc_norm` | `ARC-Chal acc_norm` | `S200 L_MCF` | `S200 L_ans` | `perm_var_z(L_ans/L_MCF)` |
|---|---:|---:|---:|---:|---:|
| `bf16/k1_baseline` | `0.7375` | `0.4300` | `-1.4016` | `-2.6081` | `0.0487 / 0.5974` |
| `bf16/k2_damped_euler` | `0.7688` | `0.4667` | `-1.6345` | `-2.3738` | `0.1261 / 0.4485` |
| `bf16/k2_heavy_ball` | `0.7500` | `0.4167` | `-1.3429` | `-2.7570` | `0.0671 / 0.6870` |
| `bf16/null_band` | `0.7175` | `0.3733` | `-1.4391` | `-2.7096` | `0.0824 / 0.6452` |
| `siliqwen2/k1_baseline` | `0.7488` | `0.4267` | `-1.6433` | `-2.1216` | `0.0621 / 0.8774` |
| `siliqwen2/k2_damped_euler` | `0.7525` | `0.4233` | `-1.7671` | `-2.1636` | `0.0939 / 0.5730` |
| `siliqwen2/k2_heavy_ball` | `0.7475` | `0.4167` | `-1.6078` | `-2.3126` | `0.0682 / 0.8265` |
| `siliqwen2/null_band` | `0.7063` | `0.3833` | `-1.4042` | `-2.0893` | `0.1088 / 0.7364` |

## 3. Quantization Parity (`KG-3`), Synthetic Micro-MoE Thrash (`Part 2`), & Live NVML
- **Quantization Parity (`SiliQwen 2.0` vs `BF16`):** `spearman_L_ans(K=2 Euler)=0.9691` (vs `K=1` `0.9575`), `pearson_L_ans(K=2)=0.9770`, `delta_acc_norm=-0.0232`, `delta_L_ans=-0.00010`.
- **Micro-MoE Routing-Thrash Diagnostic (`synthetic_micro_moe_cpu_ablation`, `5` seeds, `E=128`, `top_k=8`):** `block_mode_flip=0.0116` -> `layer_mode_flip=0.0050` (`2.32x` cut) -> `frozen_route_flip=0.0000` (`rel_L2=0.0004`).
- **Law-4 MoE Scope Limit:** Synthetic micro-MoE CPU ablation (Inkling-2-Mini / Silqing cached only as 19G NVFP4, 14G siliquant-hf-v1, and 12G .slqi; zero PyTorch BF16 weights <= 7.0 GiB VRAM).
- **Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `78.93 W`, `0.01734 J/tok`, `57.66 tok/J`, `10.739087 Wh`, `peak=77.0 C` (`48365` @ `98.7 Hz`) — Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **Resources:** `peak_vram_gib=3.533`, `cuda_alloc_after=0 B`, `total_tokens=2229156`.
