# FINDINGS_DIR2_TRANSFER.md

- Mode: `full` | Device: `cpu` | Dtype: `torch.float32`
- Script SHA-256: `96f2e3c37203fbd7de2c8fce6879acfb49ca6582e5bfcac7eeb322fa03601cb3`
- Blueprint SHA-256: `3289bdb974af4d9308fd0961e0b9a17b736dd3dc6951b5589ee6020458a4a811`
- Model: `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-0.5B/snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987` (24 layers, 96 attn modules, r_uniform=8)
- Seeds: [42, 137, 2026] | Steps: 20 | Split: train=64 val=16 test=48 (group overlaps: 0/0/0)
- Base-weight integrity: 9 checksum verifications, drift_detected=False

## Parameter parity (planned == actual, exact)
| Arm | Planned | Actual (all seeds) | Test NLL mean | Test PPL | EM strict | EM numeric |
|---|---|---|---|---|---|---|
| ZeroShot_Base | 0 | 0 | 0.9678 | 2.63 | 0.0000 | 0.0000 |
| Uniform_MS_LoRA | 1081344 | [1081344] | 0.6431 | 1.90 | 0.0000 | 0.0000 |
| Inkling_Blueprint_WhiteBox | 1081600 | [1081600] | 0.6437 | 1.90 | 0.0000 | 0.0000 |
| Inverted_Prior_Null | 1081344 | [1081344] | 0.6448 | 1.91 | 0.0000 | 0.0000 |

## Deltas vs base (unfloored / floored)
| Arm | dEM strict | dEM numeric | dNLL gain | floored dEM num | floored dNLL |
|---|---|---|---|---|---|
| Uniform_MS_LoRA | +0.0000 | +0.0000 | +0.3247 | 0.0000 | 0.3247 |
| Inkling_Blueprint_WhiteBox | +0.0000 | +0.0000 | +0.3242 | 0.0000 | 0.3242 |
| Inverted_Prior_Null | +0.0000 | +0.0000 | +0.3231 | 0.0000 | 0.3231 |

## Paired tests (per-example, seed-averaged)
| Comparison | mean dNLL (a-b) | Wilcoxon p | Boot CI95 | McNemar b/c | McNemar p |
|---|---|---|---|---|---|
| inkling_vs_uniform | +0.0005 | 0.7877 | [-0.0008, +0.0020] | 0/0 | 1 |
| inkling_vs_inverted | -0.0011 | 0.075 | [-0.0025, +0.0004] | 0/0 | 1 |
| uniform_vs_inverted | -0.0016 | 0.02995 | [-0.0029, -0.0004] | 0/0 | 1 |

## Verdict: **NULL_NO_DIFFERENCE**
- No paired significant NLL or exact-match difference between arms
- Peak VRAM: 0.0 MiB | post-teardown allocated bytes: 0
