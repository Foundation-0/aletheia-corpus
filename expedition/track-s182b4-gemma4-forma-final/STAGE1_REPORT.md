# Track S182b4 (`EXP-Q76d-FormA-R1`) Stage-1 Report: Gemma-4-E2B-it Form A Final (`valve_sigma=0.0005`)

- **Overall Stage-1 Verdict**: `PARTIAL_PROMOTE_SELECTIVE` (2/3 Kill Gates PASS)
- **Winning Arm**: `H1_L10_27_Anchor`
- **Hardware / Governance**: `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `0 B` backprop, `+0 B` sidecar, `0` SECDED, peak alloc `5019.9 MiB` (<= 5939.2), peak reserved `5498.0 MiB` (< 6144.0), GPU wall `480.7 s` (<= 600.0)

## KG-KS1: `H0_Base_A16` Footprint, `bos=2` Grounding & `S182b3` Baseline Parity

- `wt2_test[0]` `no_bos`: `11.101388` -> `with_bos=2`: `4.648381` (`-6.453007`)
- `H0_Base_A16`: packed `2932.0 MiB`, `WT2=5.116801`, `CD_NLL=1.397878`, `CD_Pass@1=0.1094`, `GSM_NLL=1.846517`, `SECDED=0`, `S182b3_H0_max_diff=0.000e+00`
- **KG-KS1 Verdict**: `PASS`

## KG-KS2: Exact `L0..L9` Prefix Hoist (`28.6%` Skipped, `0.0` Drift)

- Max `1x` unperturbed logit abs error: `0.000e+00` (cap `1e-5`)
- Max `1x` perturbed (LoRA + calm FP32 valves) logit abs error: `0.000e+00` (cap `1e-5`)
- AB/BA median `2P=6` speedup: `1.265x` (floor `1.15x`)
- **KG-KS2 Verdict**: `PASS`

## KG-KS3: 3-Seed Head-to-Head (`H1_L10_27_Anchor` [S182b3] vs `H2_KVHub_Sanctuary_CalmValves` [`valve_sigma=0.0005`])

| Arm | Linears | LoRA d | Valves | Mean CD NLL | Mean CD Pass@1 | Mean WT2 Drift | Mean GSM8K Drift | Cal-Sel GSM Drift |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `H1_L10_27_Anchor` | 46 | 638976 | 0 | 1.253168 | 0.1198 | -0.077231 | -0.111532 | -0.111532 |
| `H2_KVHub_Sanctuary_CalmValves` | 47 | 572416 | 107534 | 1.300269 | 0.1120 | -0.194480 | -0.176674 | -0.176674 |

- **KG-KS3 Verdict**: `KILL_FALSIFIED`
- **Staging**: `$HOME/hf-releases/staging-gemma4-e2b-forma-final` (`upload_authorized=False`, `reload_diff=0.000e+00`, `SECDED=0`)
