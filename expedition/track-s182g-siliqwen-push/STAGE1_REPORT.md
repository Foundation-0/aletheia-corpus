# Track S182g (`EXP-Q79c`) - SiliQwen 1.0 Final 48-Step Hoisted Convergence Push

- **Verdict:** `PARTIAL_PROMOTE_SELECTIVE` (`aletheia.s182g.stage1_siliqwen_push.v1`)
- **Selected Flagship:** `S182g_F1b_L10_26_QO_Valves_48step` seed `1753` (`best_step=44`)
- **Target Repos:** `ahrazzle/SiliQwen-1.0` / `Moissanite-Labs/siliqwen` (staged locally at `$HOME/hf-releases/staging-siliqwen-1.0-final/`, `upload_authorized=false`)
- **Staged Model Bytes:** `1,359,756,096 B` (`tied lm_head` omitted, `effective_bpw=5.4498`)

## Matched Cross-Artifact Comparison

| Artifact | CD GT NLL | CD Pass@1 | GSM8K Gold NLL | GSM8K Pass@1 | WT2 NLL | WT2 PPL |
|---|---:|---:|---:|---:|---:|---:|
| `V0_Shipped_45bpw` | 0.53489 | 0.0703 | 0.64160 | 0.0781 | 2.64225 | 14.0448 |
| `V1_SuperBase_F1b` | 0.54155 | 0.0625 | 0.62831 | 0.0938 | 2.63809 | 13.9864 |
| `S182f_staging_v1` (`1753`, `16` steps) | 0.52415 | 0.0547 | 0.62318 | 0.0938 | 2.63750 | 13.9783 |
| `S182g_final` (`1753`, step `44`) | 0.51340 | 0.0703 | 0.62541 | 0.0781 | 2.64330 | 14.0595 |

## Step `0 / 16 / 32 / 48` Held-Out Trajectories (`2` Seeds: `1753, 1751`)

| Seed | Step | CD GT NLL | CD Pass@1 | GSM8K NLL | GSM8K Pass@1 | WT2 NLL | WT2 PPL |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `1753` | `0` | 0.54155 | 0.0625 | 0.62831 | 0.0938 | 2.63809 | 13.9864 |
| `1753` | `16` | 0.53136 | 0.0625 | 0.62623 | 0.0781 | 2.63967 | 14.0086 |
| `1753` | `32` | 0.52340 | 0.0625 | 0.62490 | 0.0938 | 2.64050 | 14.0203 |
| `1753` | `48` | 0.51340 | 0.0703 | 0.62541 | 0.0781 | 2.64330 | 14.0595 |
| `1751` | `0` | 0.54155 | 0.0625 | 0.62831 | 0.0938 | 2.63809 | 13.9864 |
| `1751` | `16` | 0.53138 | 0.0703 | 0.62651 | 0.0938 | 2.63908 | 14.0003 |
| `1751` | `32` | 0.53234 | 0.0703 | 0.62814 | 0.0938 | 2.63992 | 14.0120 |
| `1751` | `48` | 0.53234 | 0.0703 | 0.62814 | 0.0938 | 2.63992 | 14.0120 |

- **Peak VRAM:** `4666.4 MiB` (`< 6144.0 MiB`) | **GPU Wall:** `484.9 s` (`<= 600.0 s`) | **Reload diff:** `0.0` | **Post torch alloc:** `0.0 MiB`
