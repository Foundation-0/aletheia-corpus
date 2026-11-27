# Track S182f (`EXP-Q79b`) - SiliQwen 1.0 Final Flagship Stage-1 Report

- **Verdict:** `FAIL` (`aletheia.s182f.stage1_siliqwen_v1.v1`)
- **Selected Winner:** `V3_F1b_L10_26_QO_Valves_16step` seed `1753`
- **Target Repos:** `ahrazzle/SiliQwen-1.0` / `Moissanite-Labs/siliqwen` (staged locally, `upload_authorized=false`)
- **Staged Model Bytes:** `1,359,683,413 B` (`tied lm_head` omitted, `effective_bpw=5.4494`)

## Static Base Comparison (`V0` vs `V1_SuperBase_F1b`)

| Arm | CD GT NLL | CD Pass@1 | GSM8K Gold NLL | GSM8K Pass@1 | WT2 NLL | WT2 PPL |
|---|---:|---:|---:|---:|---:|---:|
| `V0_Shipped_45bpw` | 0.53489 | 0.0703 | 0.64160 | 0.0781 | 2.64225 | 14.0448 |
| `V1_SuperBase_F1b` | 0.54155 | 0.0625 | 0.62831 | 0.0938 | 2.63809 | 13.9864 |

## Low-Variance Hoisted ES Arms Atop `V1_SuperBase_F1b` (`16` Updates, `N_PAIRS=5`)

- `V2_F1b_L10_23_QO_16step` CD mean / selected: `0.53866` / `0.53497`
- `V3_F1b_L10_26_QO_Valves_16step` CD mean / selected: `0.52614` / `0.52415`
- Winner GSM8K NLL delta vs `V0` (mean / sel): `-0.01709` / `-0.01842`
- Winner WT2 NLL delta vs `V0` (mean / sel): `-0.00437` / `-0.00475`
- Peak VRAM: `4662.1 MiB` | GPU Wall: `526.1 s` | Reload diff: `0.0` | Post torch alloc: `0.0 MiB`
