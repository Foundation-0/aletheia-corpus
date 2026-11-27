# Track S182b2 (EXP-Q76c-R1) Stage-1 Report: Gemma-4-E2B-it Form A (bos=2 Fix + 1x Hoist + <5.8 GiB / <=600s)

- **Overall Stage-1 Verdict**: `KILL_FALSIFIED` (0/3 Kill Gates PASS)
- **Winning Deep Arm**: `G3_Sanctuary_Auto_QO_Down_PLE`
- **Hardware / Governance**: `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `0 B` backprop, `+0 B` sidecar, `0` SECDED, peak alloc `4928.6 MiB` (<= 5939.2 MiB / 5.8 GiB), peak reserved `5270.0 MiB` (<= 6656.0 MiB / 6.5 GiB), GPU wall-clock `802.3 s` (<= 900 s)

## Fix 1 Sanity Check: Explicit `bos_token_id = 2` vs Collapsed `no_bos`

- `wt2_test[0]` `no_bos`: `11.101388` nats -> `with_bos=2`: `4.648381` nats (delta `-6.453007`)
- `cd_test[:16]` `no_bos`: `2.376753` nats -> `with_bos=2`: `1.325589` nats (delta `-1.051164`)

## KG-GD1: SiliQuant A_16-BlockH4 vs RTN45 & Packed Footprint (`bos=2` Enforced)

| Model Variant | Global Fro MSE | WT2 Test NLL | Countdown Test GT NLL | Peak VRAM (MiB) | SECDED |
|---|---:|---:|---:|---:|---:|
| `G0_Base_A16` (packed) | 2.742428e-06 | 5.116801 | 1.397878 | 2772.0 | 0 |
| `G0_RTN45_q11` | 5.327147e-06 | 5.366438 | 1.587098 | - | - |
| `G0_RTN45_q09` | 7.683320e-06 | 5.244138 | 1.297131 | - | - |

- **KG-GD1 Verdict**: `KILL_FALSIFIED`

## KG-GD2: Exact 1x-Only Double Hoist (`h_16, shared_KV_0..14`; `2x mode=3` Dropped)

- Max `1x` unperturbed logit abs error: `0.000e+00` (cap `1e-5`)
- Max `1x` perturbed logit abs error: `0.000e+00` (cap `1e-5`)
- AB/BA median `2P=6` ES rollout speedup: `1.485x` (floor `1.50x`)
- **KG-GD2 Verdict**: `KILL_FALSIFIED`

## KG-GD3: 3-Seed Head-to-Head Arms (Calibrated `N_UPDATES=3, P=3` Budget)

| Arm | Linears | Subspace d | Mean CD GT NLL | Mean CD Pass@1 | Mean WT2 Drift | Mean GSM8K OOD Drift | Cal-Sel GSM8K Drift |
|---|---:|---:|---:|---:|---:|---:|---:|
| `G1_Naive_L10_27` | 46 | 638976 | 1.311984 | 0.1432 | +0.002124 | -0.063450 | -0.063450 |
| `G2_Valley_L16_33_QO` | 36 | 565248 | 1.365440 | 0.1224 | +0.008192 | -0.006676 | -0.006676 |
| `G3_Sanctuary_Auto_QO_Down_PLE` | 56 | 1292288 | 1.350010 | 0.1224 | -0.019944 | -0.023596 | -0.023596 |

- **KG-GD3 Verdict**: `KILL_FALSIFIED`
- **Staging**: `$HOME/hf-releases/staging-s182b2-gemma4-e2b-bos-fix` (`upload_authorized=False`, `reload_diff=0.000e+00`, `SECDED=0`)
