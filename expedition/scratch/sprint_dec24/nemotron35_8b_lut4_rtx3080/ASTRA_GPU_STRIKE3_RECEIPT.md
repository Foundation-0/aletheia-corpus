# Local Nemotron 3.5 Decision 8B SphereMap v3 LUT4 receipt

2026-12-27T18:36:23.693384+00:00. Local only. No Hub upload. Public release requires separate approval.

Release directory `[REDACTED_SECRET:unix_home_path]/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4`. Scripts and local records `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nemotron35_8b_lut4_rtx3080`.

## Source and checkpoint

`nvidia/NVIDIA-Nemotron-3.5-Decision-8B-BF16` at `cb83b363e8cbef0b2345a5f656eee0c5fc820146`. OpenMDW 1.1. The upstream LICENSE and NOTICE are byte-identical, with a second copy of NOTICE as NOTICE_UPSTREAM_LICENSE.txt. The installed Transformers 5.24.0 supplies Ministral 3 and the decision utilities. The local NVIDIA wrapper supplies NemotronForDecision. It uses the untied vocabulary head at a bidirectional mask.

8,489,553,920 parameters. All 238 projections (7,415,529,472 weights) use signed H64 rotation, 16 Gaussian Lloyd-Max centroids, three scale refits and a group size of 64. The other 71 tensors (1,074,024,448 BF16 parameters) passed bitwise equality checks.

6,087,613,448 bytes across both shards including headers, 5.6695318 GiB and 5.736568499 bits per parameter. The embedding lives on the host. All packed projections and the head run on cuda:0.

- `model-00001-of-00002.safetensors`  `1489db839ee5762a836bb795fef91a92f9eeaba93a82ee616d88b043420eecf0`
- `model-00002-of-00002.safetensors`  `4985b22b2e81f4e704714475705d1c2dfb411ad70f445ee47084a469da822126`

The fresh staged loader reproduced 8 native answers, returned finite vocabulary logits of shape [1, 49, 131072] and reproduced 128 greedy cached steps.

## Native behaviour

| Weights | Correct / 8 | Match BF16 / 8 | Option KL | Reads/s | ms/read | J/read |
| --- | --- | --- | --- | --- | --- | --- |
| BF16 | 8 | 8 | 0.0 | 0.42992153288748136 | 2326.0058487503557 | 75.16070734549977 |
| SphereMap v3 LUT4 | 8 | 8 | 0.000576813828652049 | 5.4631550871132 | 183.04441006239358 | 13.494383051055447 |
| Uniform RTN-4 | 8 | 8 | 9.920062159582205e-05 | 7.054384378060912 | 141.75581403105753 | 10.282558516326487 |

Bidirectional masked vocabulary probe, one withheld token per test window, no suffix.

| Weights | PPL | KL mean | KL median | Top 1 % | Top 5 set % | Overlap % | First in five % |
| --- | --- | --- | --- | --- | --- | --- | --- |
| BF16 | 16.91839307179768 | 0.0 | 0.0 | 100.0 | 100.0 | 100.0 | 100.0 |
| SphereMap v3 LUT4 | 16.689944051004638 | 0.13388397553064743 | 0.04537267871892868 | 84.40677966101696 | 38.813559322033896 | 83.86440677966101 | 98.30508474576271 |
| Uniform RTN-4 | 17.949690682824826 | 0.14462786641873 | 0.06596003775278439 | 82.37288135593221 | 34.40677966101695 | 82.0677966101695 | 98.30508474576271 |

## Forced causal diagnostic

301,616 WikiText-2 raw test targets, 590 disjoint windows, BOS 1. Teacher states replayed to the same full-vocabulary logits by SHA-256. Top five set requires equality of unordered sets, overlap measures shared IDs. These scores and decode rates use a causal mask that the native model does not use.

| Weights | PPL | KL mean | KL median | Top 1 % | Top 5 set % | Overlap % | First in five % |
| --- | --- | --- | --- | --- | --- | --- | --- |
| BF16 | 11.170120052360096 | 0.0 | 0.0 | 100.0 | 100.0 | 100.0 | 100.0 |
| SphereMap v3 LUT4 | 11.551703621124394 | 0.0501283232272283 | 0.02809754070548498 | 89.3188690255159 | 46.876160415893054 | 87.28973264017824 | 99.60214312238078 |
| Uniform RTN-4 | 11.774634838438557 | 0.0658815203917866 | 0.03690243301357778 | 87.70158081799374 | 42.207641504429475 | 85.66481884250173 | 99.47516046894064 |

| Weights | tok/s | TTFT ms | nvml_avg_power_w | energy_j_per_tok | energy_tok_per_j | energy_wh_run |
| --- | --- | --- | --- | --- | --- | --- |
| BF16 | 0.4683626820834624 | 2124.9230220128084 | 32.25171548888239 | 68.86055768878514 | 0.014522101382325334 | 2.4483753844901384 |
| SphereMap v3 LUT4 | 25.668107160083512 | 147.126013005618 | 78.8812588655682 | 3.104262050366368 | 0.3221377524754971 | 0.11037376179080419 |
| Uniform RTN-4 | 9.585828743822038 | 110.40162098652218 | 79.86112976161634 | 8.331165921682668 | 0.12003121884746082 | 0.2962192327709393 |

One BF16 and three packed repeats of 128 greedy steps each. Medians exclude prefill except TTFT. The LUT4 path fuses decode. RTN unpacks to BF16. The teacher streams 26 layers for timing. Native decisions produce zero output tokens.

Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)

Whole GPU board, including idle, VRAM and any GPU display overhead. Excludes the rest of the laptop and wall losses. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits). The 100 Hz target trace contains 34,828 samples across 10 native and cached intervals. The receipt includes sampling rates, temperature, throttle mask and unknown bits. All integrations replayed from the recorded samples.

The full causal diagnostic favoured LUT4 over RTN in pooled PPL, mean and median KL and agreement. RTN won PPL on 136 windows and KL on six. RTN processed native decisions faster and better preserved the option probabilities. All three tied on the eight answers. Masked teacher-first retention in the top five tied between the packed models.

## Structure

tensor-xray 1.0.1 and CUDA full Gram spectra covered 238 pairs. Median leading singular value ratio 0.99281724, effective rank change +1.984496, entropy change +0.0007293 nats. Lowest pooled layer SQNR at 3. Lowest projection SQNR at `model.layers.28.self_attn.k_proj` (20.846196 dB).

0.60101% of its rotated coefficients exceeded the fitted outer levels, accounting for about 5.5972% of squared error. The largest absolute error occurred in `model.layers.25.self_attn.o_proj`. The spectral report lists all ties and regressions against RTN.

LUT4 improved SQNR and cosine on all 238 projections. It had a larger maximum absolute error on 144, a smaller one on 93 and a tie on one. Five of 41,344 independently refitted scales differed by up to three FP16 steps, with two differing packed bytes. All 7,415,529,472 stored indices passed the separate nearest-level check against the stored scales.

## Host and integrity

| Process | PyTorch MiB | NVML MiB | nvidia-smi MiB | Min host GiB | Cleanup bytes |
| --- | --- | --- | --- | --- | --- |
| build-both | 1713.28466796875 | 2429.1875 | 2131 | 16.281532287597656 | 0 |
| run_tensor_xray-all | 709.90576171875 | 1339.1875 | 1041 | 16.808544158935547 | 0 |
| smoke-lut4 | 4921.97509765625 | 5461.1875 | 5163 | 17.119422912597656 | 0 |
| evaluate-bf16 | 1672.3876953125 | 2251.1875 | 1953 | 15.779953002929688 | 0 |
| evaluate-lut4 | 5095.30615234375 | 5619.1875 | 5321 | 16.888233184814453 | 0 |
| evaluate-rtn4 | 5094.04443359375 | 5617.1875 | 5319 | 16.85559844970703 | 0 |
| bench-bf16 | 4797.4873046875 | 5319.1875 | 5019 | 16.76806640625 | 0 |
| bench-lut4 | 4913.99267578125 | 5443.1875 | 5145 | 17.175334930419922 | 0 |
| bench-rtn4 | 4922.87841796875 | 5441.1875 | 5143 | 17.01171875 | 0 |

Peak PyTorch 5095.306 MiB, NVML 5619.188 MiB and nvidia-smi 5321 MiB. Final nvidia-smi read `2 MiB, 0 %`.

- SHA256SUMS verified 25/25. Seal SHA-256 `3f26782a2d766a64e290a0b201a634103211c85bd083433bb7ad0f81aefdfd8c`.
- README.md and FINDINGS.md each passed verify_apros_gate.py --dupes --strict with 0 failures and 0 warnings.
- Publisher dry run returned `DRY_RUN_COMPLETE=PASS`. No live publication command ran.
- Task directory WEIGHTS=0. Workspace extension scan before 1799, after 1799, new 0, changed 0, removed 0. The workspace already contained restricted extensions. A repository-wide zero cannot be certified. Unrelated files were left in place. Counts by extension were {'.bin': 1539, '.gguf': 49, '.pt': 171, '.safetensors': 40}.

## Reproduction

Use the pinned Hub snapshot and cached WikiText parquet specified by eval_protocol.json. With an empty release directory run `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B run.py` from this script directory. Each GPU phase runs offline under the host guard with a 12 GiB minimum, idle GPU check, 1,800-second timeout and four CPU threads. The runner stops at local sealing and never publishes.
