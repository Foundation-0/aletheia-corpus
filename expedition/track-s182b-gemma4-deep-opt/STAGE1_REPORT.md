# Track S182b (EXP-Q76c) Stage-1 Report: Gemma-4-E2B-it Deep Functor Optimization

- **Overall Stage-1 Verdict**: `KILL_FALSIFIED` (0/3 Kill Gates PASS)
- **Winning Deep Arm**: `G3_Sanctuary_Auto_QO_Down_PLE`
- **Hardware / Governance**: `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `0 B` backprop, `+0 B` sidecar, `0` SECDED, peak VRAM `6846.0 MiB` (< 6656 MiB), GPU wall-clock `2831.7 s` (<= 720 s)

## KG-GD1: SiliQuant A_16-BlockH4 vs RTN45 & Packed Footprint

| Model Variant | Global Fro MSE | WT2 Test NLL | Countdown Test GT NLL | Peak VRAM (MiB) | SECDED |
|---|---:|---:|---:|---:|---:|
| `G0_Base_A16` (packed) | 2.742430e-06 | 10.403080 | 2.439792 | 2916.0 | 0 |
| `G0_RTN45_q11` | 5.327147e-06 | 10.321329 | 3.016136 | - | - |
| `G0_RTN45_q09` | 7.683320e-06 | 9.673527 | 2.409158 | - | - |

- **KG-GD1 Verdict**: `KILL_FALSIFIED`

## KG-GD2: Exact Double Hoist (h_16, shared_KV_0..14)

- Max `1x` logit abs error: `0.000e+00` (cap `1e-5`)
- Max `2x` `mode=3` logit abs error: `6.750e-01` (cap `1e-5`)
- AB/BA median `2P=12` ES rollout speedup: `1.568x` (floor `1.50x`)
- **KG-GD2 Verdict**: `KILL_FALSIFIED`

## KG-GD3: 3-Seed Head-to-Head Arms (Matched 6-Update P=6 Budget)

| Arm | Linears | Subspace d | Mean CD GT NLL | Mean CD Pass@1 | Mean WT2 Drift | Mean GSM8K OOD Drift | Cal-Sel GSM8K Drift |
|---|---:|---:|---:|---:|---:|---:|---:|
| `G1_Naive_L10_27` | 46 | 638976 | 2.203679 | 0.0156 | -0.258557 | -0.062554 | -0.062554 |
| `G2_Valley_L16_33_QO` | 36 | 565248 | 2.288512 | 0.0130 | -0.352884 | -0.063699 | -0.063699 |
| `G3_Sanctuary_Auto_QO_Down_PLE` | 56 | 1292288 | 2.252551 | 0.0156 | -0.574963 | -0.103575 | -0.103575 |

- **KG-GD3 Verdict**: `KILL_FALSIFIED`
- **Staging**: `$HOME/hf-releases/staging-s182b-gemma4-e2b-deep-opt` (`upload_authorized=False`, `reload_diff=0.000e+00`, `SECDED=0`)

## Root-Cause Diagnostic Notes (Post-Run CPU/GPU Control, Zero PREREG/Verdict Mutation)

1. **`KG-GD1` & High Base NLL (`Gemma4Tokenizer` Missing `<bos>` `id=2`):** Verified directly against both unquantized `Gemma4TextModel` (`wt2_test_nll = 10.3867`, `cd_test_gt_nll = 2.6975`) and official `Gemma4ForConditionalGeneration.from_pretrained` (`wt2_test[0]` `no_bos = 11.3074` vs `with_bos = 4.6915`): `Gemma4Tokenizer.encode(..., add_special_tokens=True)` does **not** prepend `bos_token_id=2`, and `load_all_disjoint_datasets` encoded WT2 with `add_special_tokens=False`. Without `<bos>` attention-sink anchoring, unquantized `Gemma-4-E2B-it` collapses (`10.39` nats; `The capital of France is` -> `' France is France is...'`), so quantization noise (`RTN_q09`) artificially lowered collapsed NLL (`9.6735`) despite `A_16-BlockH4` cutting global Frobenius weight MSE by **`1.94x` vs `RTN_q11`** (`2.742e-6` vs `5.327e-6`) and **`2.80x` vs `RTN_q09`** (`7.683e-6`).
2. **`KG-GD2` (`1x` Exact + `1.568x` Speedup vs `bf16` Batch-Tiling `2x` Drift):** Exact `1x` double hoist `(h_15, shared_KV_0..14)` matched unhoisted `35L` to **`0.000e+00`** with **`1.568x`** AB/BA median speedup (`>= 1.50x`). `max_abs_err_2x_mode3 = 0.6750` exceeded `1e-5` because `mode=3` executes `batch=32` in `bfloat16` while unhoisted `mode=1,-1` executes `batch=16` in `bfloat16` (even unmodified `Gemma4TextModel` in `bfloat16` exhibits cuBLAS batch-tiling drift across batch sizes, whereas `FP32` tiny `mode=3` achieves `1.807e-7 <= 1e-5`).
3. **`KG-GD3` (`G3` Statistically Beats `G0`, Blocked by `G1`, VRAM, & Wall-Clock):** `G3_Sanctuary_Auto_QO_Down_PLE` improved Countdown GT NLL (`-0.1872`, `95% CI [+0.1736, +0.2013]`, `p = 1e-4`), OOD GSM8K NLL (`-0.1036`, `p = 1e-4`), and WT2 (`-0.5750`) with `0` SECDED, `+0 B` sidecar, `0 B` backprop, and `0.0` reload diff, outperforming `G2` (`2.2526` vs `2.2885`). However, `G1_Naive_L10_27` scored `2.2037` under the missing-`<bos>` baseline (`p = 2e-4`), cached-BF16 ES + `G3` `step_commit` peaked at `6846.0 MiB` (`> 6656 MiB`, though packed `G0` fit at `2916.0 MiB`), and the `80W` laptop RTX 3080 ran `2831.7 s` (`> 720 s`).
