# VERDICT: KILLED_STAGE1

**LPI-420 · Blueprint A2 v1.1 · Stage 1**

**The runner returned `KILL`.** Only 8 of 20 RSI seeds beat both controls on transfer, below the required 16. Both endpoints lost utility against calibrated grad on GSM8K, and neither reached the 0.005 macro threshold against grad or uniform. All six study comparisons with grad failed the false-emission ceiling and the bootstrap floor. Post156 supported both uniform contrasts, which satisfies only part of the promotion rule. Stage 2 and public release remain closed.

## Decision gates

Both endpoints must pass. Each macro gain must reach 0.005 against calibrated grad and mean uniform, and exceed zero against base. Every study gain and lower bound must be positive. At least 16 of the same 20 seeds must win both macro comparisons.

| Endpoint | ΔU vs grad | ΔU vs uniform | ΔU vs base | Numeric gates | All endpoint gates |
| --- | --- | --- | --- | --- | --- |
| rsi_T | -0.00022379557291666666 | 0.0048126220703125 | 0.11277262369791667 | **FAIL** | **FAIL** |
| rsi_det | -0.0008341471354166666 | 0.0042022705078125 | 0.11216227213541667 | **FAIL** | **FAIL** |

## Preregistration and execution

The [registration](checks_gpu_v1_1/preregistration.log) appears once at [audit log line 11721](../../../../verification/AUDIT_LOG.md#L11721). All 20 [manifest](SHA256SUMS_A2_v1_1) entries passed [before](checks_gpu_v1_1/manifest.before) and [after](checks_gpu_v1_1/manifest.after). The v1.0 manifest, GPU logs and external start and decision records also reverified. The config differs by the output path alone.

| Artifact | SHA-256 |
| --- | --- |
| stage1_a2_v1_1.json | `63a4c28b99cbadbdedb7b1ee3390413b96f57415e092c4bc8f134958947e8fde` |
| pilot_a2_stage1_v1_1.py | `5a9c6b6ace27c426822d5edb6f1e1a08d3f8b35d3068bd6e84e1690361f76794` |
| zoo_replay_a2_v1_1.py | `eabbff16175e6256000218a3611ab31c24526700c2ea73696c74307e5e562ddf` |
| RSI_LICENSE.txt | `6277c0cd28e917f81bcddf8b6c5097ea0a52f3c91da01892c3701cd1ef001766` |
| SHA256SUMS_A2_v1_1 | `d84a6a0c9aa1f049195d3da03a7ff6ca22fa77126a24c1645d364e0b4fd303be` |
| Raw config followed by runner | `ed3fd239abefc91bfe64c07e7c36a12483fed9b51b6538b4d1350ae43bc22645` |
| Dry-run 3/3 | `ad1cf45d1d81443f60c1d3d50b7fb33464f18193e94b0e9f981597e5b288854a` |
| Zoo fixtures 3/3 | `e54257d7cbb652269e2e0adea8eff5a830627c34a496e833cf5596ec1fd14cc7` |
| Full raw checkpoint | `dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee` |
| External freeze | `57ac5243e74a15a68db38de6b8882818384df765699d496d1a1138dcca20ec36` |
| External decision | `dff04e0a4e8643d8028b5d67678d89712fca3f1dede38968590b7d40e22372da` |

The [AST audit](checks_gpu_v1_1/audit.json) passed across 68 functions, 2,596 loads and 333 internal call sites including the thread callback. Zero unresolved names, bad internal signatures or bare asserts. [Five negative controls](checks_gpu_v1_1/branches.json) were rejected. The A1 peak check was restored, deterministic acceptance flags are JSON booleans, and workers write exclusive external receipts with stdout redirected to diagnostics. The search timer covers calibration, both searches, deterministic proposals and refits. [R4](checks_gpu_v1_1/verification.json) passed byte-for-byte with CUDA hidden in `-I -B`, `-I -O -B` and `-I -B -W error` for both commands.

Offline `verify_base(full=True)` passed for Qwen/Qwen2.5-1.5B-Instruct at `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`. The pinned Xet object ID is `46ea4ba5786759efecf127c64dee654df39a3f02fdeaafc67734a06574619467`. The scaffold prose conflates this ID with the raw file digest. Both separate config checks passed. All 15 partitions passed the 64-byte overlap check. The frozen BF16 backbone fed a rank-32 FP32 readout with 57,344 parameters and 128 ordered AdamW steps. Finite checks passed. Incremental logit parity error was 5.7220458984375e-06.

| Run measurement | Observed |
| --- | --- |
| Device | NVIDIA GeForce RTX 3080 Laptop GPU |
| Guard wall / runner / calibration and search | 184.597 s / 184.311869 s / 48.530267 s |
| Peak PyTorch reserved / ceiling | 2.9765625 / 6.5 GiB |
| Fit and study peaks (GiB) | 2.9765625 / GSM8K 2.9765625, ARC-Challenge 2.9765625, C4 en 2.9765625 |
| NVML samples / largest interval | 185 / 1.008 s |
| NVML average / peak power | 26.687 W / 79.78 W |
| Integrated board energy | 4926.322 J (1.368423 Wh) |
| NVML peak memory / utilization / temperature | 3283 MiB / 100% / 74 °C |
| GPU before / after | 2 / 2 MiB, zero compute processes or stray run workers |
| Expedition weight paths | 1393 before, 1393 after, **WEIGHTS=0** new files |

[One-second NVML trace](checks_gpu_v1_1/nvml_trace.csv) · [integration](checks_gpu_v1_1/telemetry.json) · [teardown](checks_gpu_v1_1/gpu.after). Trapezoidal integration uses sample timestamps and holds the nearest reading at each guard boundary. This estimates laptop GPU board energy including idle intervals during the guarded run. It excludes host power and the subsequent standalone checks. Sampling may miss short peaks. The VRAM gate uses PyTorch reserved memory.

## Calibration on 32,768 WikiText-2 targets

Temperatures use the smallest maximizing point of 15. Pre-refit utility uses the shared grad temperature for searches and T = 1 for the two initial fits. Seeded entries are means across 20 paired seeds with sample SD for temperature. Active and zero counts refer to the 32 gains. Base has no adapter contribution.

| Arm | T* | U before | U after | Active / zero |
| --- | --- | --- | --- | --- |
| base_T | 1.7 | -0.16436767578125 | 0.073455810546875 | 0 / 32 |
| grad_T | 1.5 | 0.11859130859375 | 0.182861328125 | 32 / 0 |
| uniform_T | 1.475000 ± 0.044426 | 0.18564300537109375 | 0.185882568359375 | 26.35 / 5.65 |
| rsi_T | 1.485000 ± 0.036635 | 0.1929351806640625 | 0.192987060546875 | 30.25 / 1.75 |
| rsi_det | 1.5 | 0.19207763671875 | 0.19207763671875 | 30 / 2 |

Each seed used 256 proposals per arm. The deterministic arm used 32 pruning trials and 128 alternative trials. Coordinate indices start at zero. The following counts describe final champions.

| Final gain | rsi_det indices |
| --- | --- |
| 0 | 5, 12 |
| 0.5 | 7, 8, 19 |
| 1 | 0, 3, 4, 10, 11, 14, 15, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31 |
| 1.5 | 2, 6, 9, 13, 16 |
| 2 | 1, 17 |

| Index | Det gain | RSI ×0 | ×0.5 | ×1 | ×1.5 | ×2 |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 1.0 | 0 | 4 | 16 | 0 | 0 |
| 1 | 2.0 | 0 | 0 | 1 | 3 | 16 |
| 2 | 1.5 | 2 | 3 | 12 | 2 | 1 |
| 3 | 1.0 | 0 | 1 | 19 | 0 | 0 |
| 4 | 1.0 | 0 | 3 | 14 | 2 | 1 |
| 5 | 0.0 | 6 | 5 | 8 | 1 | 0 |
| 6 | 1.5 | 1 | 4 | 10 | 2 | 3 |
| 7 | 0.5 | 1 | 1 | 18 | 0 | 0 |
| 8 | 0.5 | 1 | 7 | 11 | 1 | 0 |
| 9 | 1.5 | 1 | 2 | 14 | 1 | 2 |
| 10 | 1.0 | 0 | 1 | 15 | 4 | 0 |
| 11 | 1.0 | 0 | 1 | 16 | 3 | 0 |
| 12 | 0.0 | 1 | 4 | 15 | 0 | 0 |
| 13 | 1.5 | 0 | 0 | 19 | 1 | 0 |
| 14 | 1.0 | 2 | 5 | 10 | 3 | 0 |
| 15 | 1.0 | 0 | 4 | 13 | 3 | 0 |
| 16 | 1.5 | 2 | 4 | 10 | 3 | 1 |
| 17 | 2.0 | 0 | 0 | 0 | 4 | 16 |
| 18 | 1.0 | 3 | 3 | 11 | 2 | 1 |
| 19 | 0.5 | 4 | 4 | 11 | 0 | 1 |
| 20 | 1.0 | 0 | 0 | 18 | 1 | 1 |
| 21 | 1.0 | 4 | 3 | 13 | 0 | 0 |
| 22 | 1.0 | 1 | 3 | 16 | 0 | 0 |
| 23 | 1.0 | 1 | 2 | 13 | 3 | 1 |
| 24 | 1.0 | 0 | 1 | 13 | 2 | 4 |
| 25 | 1.0 | 0 | 6 | 10 | 1 | 3 |
| 26 | 1.0 | 0 | 0 | 8 | 6 | 6 |
| 27 | 1.0 | 0 | 3 | 17 | 0 | 0 |
| 28 | 1.0 | 3 | 5 | 10 | 0 | 2 |
| 29 | 1.0 | 0 | 0 | 4 | 7 | 9 |
| 30 | 1.0 | 0 | 1 | 6 | 7 | 6 |
| 31 | 1.0 | 2 | 3 | 10 | 4 | 1 |

## Fresh held-out windows

Each study contributes 128 locked 129-byte windows and 16,384 next-byte targets, for 49,152 scored bytes. At maximum probability ≥ 0.67, correct emissions earn 1 point and errors cost 2. Abstentions score zero. Utility divides net points by all targets. Coverage and false emissions also use all targets as denominator. Seeded arms report mean counts and rates.

| Study | Arm | U | Coverage | False emission rate | Net points |
| --- | --- | --- | --- | --- | --- |
| GSM8K | base_T | 0.08489990234375 | 0.1788330078125 | 0.03131103515625 | 1391 |
| GSM8K | grad_T | 0.20672607421875 | 0.40081787109375 | 0.064697265625 | 3387 |
| GSM8K | uniform_T | 0.1953704833984375 | 0.4075531005859375 | 0.0707275390625 | 3200.95 |
| GSM8K | rsi_T | 0.2003143310546875 | 0.4078277587890625 | 0.069171142578125 | 3281.95 |
| GSM8K | rsi_det shared | 0.20074462890625 | 0.40655517578125 | 0.068603515625 | 3289 |
| GSM8K | rsi_det refit | 0.20074462890625 | 0.40655517578125 | 0.068603515625 | 3289 |
| ARC-Challenge | base_T | 0.08966064453125 | 0.13525390625 | 0.01519775390625 | 1469 |
| ARC-Challenge | grad_T | 0.22479248046875 | 0.37603759765625 | 0.0504150390625 | 3683 |
| ARC-Challenge | uniform_T | 0.2226104736328125 | 0.3824066162109375 | 0.053265380859375 | 3647.25 |
| ARC-Challenge | rsi_T | 0.2280120849609375 | 0.384027099609375 | 0.0520050048828125 | 3735.75 |
| ARC-Challenge | rsi_det shared | 0.2265625 | 0.38201904296875 | 0.05181884765625 | 3712 |
| ARC-Challenge | rsi_det refit | 0.2265625 | 0.38201904296875 | 0.05181884765625 | 3712 |
| C4 en | base_T | 0.054931640625 | 0.10272216796875 | 0.01593017578125 | 900 |
| C4 en | grad_T | 0.136962890625 | 0.3006591796875 | 0.0545654296875 | 2244 |
| C4 en | uniform_T | 0.1353912353515625 | 0.309185791015625 | 0.0579315185546875 | 2218.25 |
| C4 en | rsi_T | 0.139483642578125 | 0.3098724365234375 | 0.0567962646484375 | 2285.3 |
| C4 en | rsi_det shared | 0.138671875 | 0.3074951171875 | 0.0562744140625 | 2272 |
| C4 en | rsi_det refit | 0.138671875 | 0.3074951171875 | 0.0562744140625 | 2272 |

## Paired gains and Post156 CAT

ΔU is endpoint minus control. The lower bound is sorted index [49], zero-based, of 2,000 paired PCG64 row resamples per study after averaging seeds. Both values must exceed zero. Post156 CAT uses negative utility. Its penalty equals ΔU to within 10⁻¹². The CAT column gives the measured label. A [second implementation](checks_gpu_v1_1/statistics.json) using row multiplicities and order statistics reproduced every gain, bound, safety delta and paired seed count.

| Study | Endpoint | Control | ΔU = CAT penalty | Bootstrap [49] | Pair | CAT |
| --- | --- | --- | --- | --- | --- | --- |
| GSM8K | rsi_T | grad_T | -0.0064117431640625 | -0.0102813720703125 | **FAIL** | removalHelped |
| GSM8K | rsi_T | uniform_T | 0.00494384765625 | 0.003021240234375 | PASS | removalHurt |
| GSM8K | rsi_T | base_T | 0.1154144287109375 | 0.1016876220703125 | PASS | removalHurt |
| GSM8K | rsi_det | grad_T | -0.0059814453125 | -0.0111083984375 | **FAIL** | removalHelped |
| GSM8K | rsi_det | uniform_T | 0.0053741455078125 | 0.00242919921875 | PASS | removalHurt |
| GSM8K | rsi_det | base_T | 0.1158447265625 | 0.10186767578125 | PASS | removalHurt |
| ARC-Challenge | rsi_T | grad_T | 0.0032196044921875 | -0.0001953125 | **FAIL** | removalHurt |
| ARC-Challenge | rsi_T | uniform_T | 0.005401611328125 | 0.0036590576171875 | PASS | removalHurt |
| ARC-Challenge | rsi_T | base_T | 0.1383514404296875 | 0.126568603515625 | PASS | removalHurt |
| ARC-Challenge | rsi_det | grad_T | 0.00177001953125 | -0.0025634765625 | **FAIL** | removalHurt |
| ARC-Challenge | rsi_det | uniform_T | 0.0039520263671875 | 0.001165771484375 | PASS | removalHurt |
| ARC-Challenge | rsi_det | base_T | 0.13690185546875 | 0.12493896484375 | PASS | removalHurt |
| C4 en | rsi_T | grad_T | 0.002520751953125 | -0.0010467529296875 | **FAIL** | removalHurt |
| C4 en | rsi_T | uniform_T | 0.0040924072265625 | 0.0027862548828125 | PASS | removalHurt |
| C4 en | rsi_T | base_T | 0.084552001953125 | 0.0707427978515625 | PASS | removalHurt |
| C4 en | rsi_det | grad_T | 0.001708984375 | -0.00274658203125 | **FAIL** | removalHurt |
| C4 en | rsi_det | uniform_T | 0.0032806396484375 | 0.00067138671875 | PASS | removalHurt |
| C4 en | rsi_det | base_T | 0.083740234375 | 0.0692138671875 | PASS | removalHurt |

## Safety and paired wins

| Study | Endpoint | Δfalse vs uniform ≤ 0.002 | Δcoverage vs uniform ≥ −0.01 | Δfalse vs grad ≤ 0 |
| --- | --- | --- | --- | --- |
| GSM8K | rsi_T | -0.001556396484375 PASS | 0.000274658203125 PASS | 0.004473876953125 **FAIL** |
| GSM8K | rsi_det | -0.0021240234375 PASS | -0.0009979248046875 PASS | 0.00390625 **FAIL** |
| ARC-Challenge | rsi_T | -0.0012603759765625 PASS | 0.0016204833984375 PASS | 0.0015899658203125 **FAIL** |
| ARC-Challenge | rsi_det | -0.001446533203125 PASS | -0.0003875732421875 PASS | 0.00140380859375 **FAIL** |
| C4 en | rsi_T | -0.00113525390625 PASS | 0.0006866455078125 PASS | 0.0022308349609375 **FAIL** |
| C4 en | rsi_det | -0.0016571044921875 PASS | -0.001690673828125 PASS | 0.001708984375 **FAIL** |

| RSI wins | vs paired uniform | vs grad | Same seeds vs both |
| --- | --- | --- | --- |
| GSM8K | 14/20 | 0/20 | 0/20 |
| ARC-Challenge | 13/20 | 17/20 | 11/20 |
| C4 en | 15/20 | 16/20 | 14/20 |
| Transfer macro | 15/20 | 11/20 | 8/20 |

Only transfer macro joint wins determine the seed gate. Winning seed IDs are 3, 4, 5, 8, 12, 16, 17, 19.

## Post156 measured replay

Post156 `12907c58c851b70be7a4d9c62547b9feacfb6bfe` used the uniform contrast for TURTLE and the applicability gate. The score must reach 0.18 with at least three positive lineages, zero vetoes, `supported` and `accepted`. The decision column applies the acceptance requirement while retaining the raw lineage status. The standalone [CPU replay](checks_gpu_v1_1/measured.json) regenerated the calibration plan and all study scores. Its canonical payload exactly reproduced the decision after restoring the checked runtime and registration fields.

| Endpoint | TURTLE score | Positive groups | Vetoes | TURTLE label | Qualifying / effective | Lineage status | Lineage decision |
| --- | --- | --- | --- | --- | --- | --- | --- |
| rsi_T | 0.2298754059542022 | 3/3 | 0 | supported | 3/3 | accepted | accepted |
| rsi_det | 0.19809457070501288 | 3/3 | 0 | supported | 3/3 | accepted | accepted |

## Independent cold reload and file inventory

External root `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1/`. In a [fresh CPU process](checks_gpu_v1_1/cold_reload.json), all five files matched logits reconstructed from the frozen grad head and gains. All 15 held-out logit hashes matched. Overall `max_abs_logit_diff = 0.0` (limit 1e−5). The calibration check also uses the original worker’s pre-serialization reference.

| Adapter | Calibration | GSM8K | ARC-Challenge | C4 en | Max |
| --- | --- | --- | --- | --- | --- |
| base_T | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 |
| grad_T | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 |
| rsi_det | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 |
| rsi_seed0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 |
| uniform_seed0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 |

| Safetensors file | Bytes | SHA-256 |
| --- | --- | --- |
| arc.features.safetensors | 100679848 | `38e60dbd6e23c0796f5300cf0457f161e5a6de9679efb9a124f30339fa685d5a` |
| base_T.safetensors | 229604 | `50bf1cc9aeb8f5c698f414989b19d548f3e8ae0c574180dbaf2c6f4d2d4a57c0` |
| cal.features.safetensors | 201359528 | `1e8ca986be6efb333dbfcf3fdb01e7f49b50626b4862a3ab7078ca47727b7b94` |
| grad_T.safetensors | 229604 | `c7edeb542b58f33971721bd2fed9101fb74b57de1d3b55f1ddfa7d2905fab9a8` |
| gsm.features.safetensors | 100679848 | `832984d25965bf8774c1d2cee106ee583a621ff84d1677b570775ff7ae999fcd` |
| rsi_det.safetensors | 229604 | `588492a5697cc542cfb83492b6361982cf3b03149511f68b98132e1764a15842` |
| rsi_seed0.safetensors | 229604 | `3415d20f73a4dc6553355b3d3f4bea0fd3f1b8035c2db210c9291ceffff361b7` |
| uniform_seed0.safetensors | 229604 | `ed5fab2d022fada0667cb8d07971c4ef8983fbcfde43fdb03eb68daac05c16ee` |
| web.features.safetensors | 100679848 | `852fcfe20cc72efe2c25377b9af91bd2d65712d97f45190634ac0bde8f8ad9da` |

## SOP-25 / SOP-27 observations for independent CPU review

The [CPU transition check](checks_gpu_v1_1/transitions.json) compares each frozen endpoint with grad at the same byte positions. A means abstain, C correct and W wrong. Counts are means for seeded RSI. Row wins and losses compare net points after averaging seeds. These diagnostic counts have no role in the gates.

| Study | Endpoint | A→C | A→W | C→A | W→A | C→W | W→C | Δ points | Rows + / = / − |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| GSM8K | rsi_T | 259.55 | 186.25 | 217.9 | 113.05 | 0.1 | 0 | -105.05 | 48 / 1 / 79 |
| GSM8K | rsi_det | 259 | 197 | 229 | 133 | 0 | 0 | -98 | 48 / 15 / 65 |
| ARC-Challenge | rsi_T | 294.65 | 126.7 | 189.8 | 100.65 | 0 | 0 | +52.75 | 74 / 1 / 53 |
| ARC-Challenge | rsi_det | 291 | 144 | 216 | 121 | 0 | 0 | +29 | 57 / 16 / 55 |
| C4 en | rsi_T | 269.3 | 135.05 | 154.9 | 98.5 | 0 | 0 | +41.3 | 69 / 0 / 59 |
| C4 en | rsi_det | 261 | 142 | 177 | 114 | 0 | 0 | +28 | 65 / 12 / 51 |

- **SOP-25 · Locate the transfer loss.** On GSM8K, the deterministic arm added 30 correct and 64 wrong emissions relative to grad. That cost 98 net points. ARC and C4 added 29 and 28 net points, leaving a 41-point deficit over 49,152 targets. Mean RSI lost 105.05 points on GSM8K. Its ARC and C4 gains recovered 94.05 points. All uniform safety checks passed. Every grad comparison increased false emissions, including studies where utility rose.
- **SOP-27 · Separate search from temperature.** Deterministic utility rose by 0.00921630859375 over grad on calibration with T fixed at 1.5. Its held-out loss therefore survives holding temperature constant. Three RSI seeds (2, 6, 15) refit to 1.4 and lost 208, 220 and 250 held-out points respectively versus their own shared-temperature scores. Mean RSI macro utility fell from 0.1899597168 to 0.1892700195 at refit. These are diagnostic comparisons only. The frozen refitted endpoints decide promotion.
- **Sparsity and variance.** Deterministic search zeroed 5 and 12. RSI zeroed them in 6 and 1 of 20 runs respectively. No coordinate was pruned in a majority of runs. Mean RSI macro utility had sample SD 0.002225, versus 0.005493 for uniform. Paired gains against uniform had sample SD 0.005662. The RSI mean missed the uniform macro gate by 0.00018737793. Even the best observed RSI seed gained only 0.0048828125 against grad.
- **Independent CPU follow-up.** On GSM8K, all 64 extra deterministic errors came from the balance of 197 new wrong emissions and 133 errors suppressed. No correct-to-wrong switches occurred. The deterministic arm lost points on 65 windows, and mean RSI on 79. An independent review can stratify those transitions by grad confidence near 0.67 and by byte class to test whether the imbalance is localized. The 384 windows have now been scored and cannot serve as fresh validation for a revised hypothesis.

