# FINDINGS_DIR2_TRANSFER.md

- Mode: `smoke-e2e` | Device: `cpu` | Dtype: `torch.float32`
- Script SHA-256: `f45fd7b7ee2d1457bf49b66bd946754d5fc2c115042e196b456af925045dd7b2`
- Blueprint SHA-256: `a0108517f06f42b169613b87580550b3ebcda06338125fd2b815847fc633bb1a`
- Model: `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-0.5B/snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987` (6 layers, 24 attn modules, r_uniform=4)
- Seeds: [42, 137] | Steps: 4 | Split: train=12 val=4 test=4 (group overlaps: 0/0/0)
- Base-weight integrity: 6 checksum verifications, drift_detected=False

## Parameter parity (planned == actual, exact)
| Arm | Planned | Actual (all seeds) | Test NLL mean | Test PPL | EM strict | EM numeric |
|---|---|---|---|---|---|---|
| ZeroShot_Base | 0 | 0 | 12.0283 | 167429.51 | 0.0000 | 0.0000 |
| Uniform_MS_LoRA | 10752 | [10752] | 11.7985 | 133052.01 | 0.0000 | 0.0000 |
| Inkling_Blueprint_WhiteBox | 10784 | [10784] | 11.7833 | 131050.30 | 0.0000 | 0.0000 |
| Inverted_Prior_Null | 10752 | [10752] | 11.8012 | 133405.90 | 0.0000 | 0.0000 |

## Deltas vs base (unfloored / floored)
| Arm | dEM strict | dEM numeric | dNLL gain | floored dEM num | floored dNLL |
|---|---|---|---|---|---|
| Uniform_MS_LoRA | +0.0000 | +0.0000 | +0.2298 | 0.0000 | 0.2298 |
| Inkling_Blueprint_WhiteBox | +0.0000 | +0.0000 | +0.2450 | 0.0000 | 0.2450 |
| Inverted_Prior_Null | +0.0000 | +0.0000 | +0.2272 | 0.0000 | 0.2272 |

## Paired tests (per-example, seed-averaged)
| Comparison | mean dNLL (a-b) | Wilcoxon p | Boot CI95 | McNemar b/c | McNemar p |
|---|---|---|---|---|---|
| inkling_vs_uniform | -0.0152 | 0.25 | [-0.0246, -0.0037] | 0/0 | 1 |
| inkling_vs_inverted | -0.0178 | 0.125 | [-0.0267, -0.0089] | 0/0 | 1 |
| uniform_vs_inverted | -0.0027 | 0.625 | [-0.0102, +0.0049] | 0/0 | 1 |

## Verdict: **NULL_NO_DIFFERENCE**
- No paired significant NLL or exact-match difference between arms
- Peak VRAM: 0.0 MiB | post-teardown allocated bytes: 0
