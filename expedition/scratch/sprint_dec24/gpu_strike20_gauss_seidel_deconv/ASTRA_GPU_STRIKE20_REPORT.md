# VERDICT: PROMOTE_V2

M2, the frozen Jacobi baseline, won selection and had the lowest test KL on all four splits. BEST gained +5.606183 / +4.169307 / +4.476009 / +6.031069 percentage points of KL reduction over v1 in table order. Its reference text perplexity was higher than v1 on all four splits. It won 56/56 windows against A and 51/56 against v1. Its reflection won 0/24 short and 0/32 long windows against A.

## Frozen choice
The [protocol](deliverable/PROTOCOL.md) used the pinned LiquidAI/LFM3-1.7B revision `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. Of 64 windows, 48 fit scales, eight tuned settings and eight selected BEST. [Freeze](deliverable/results/freeze.sha256) SHA-256 `d4fdb95ca82a11e2ed792b92af74a3a59b1cb137ffbb8cdd5e63e2c6cc06e5a7` preceded test access.

| GS1 λ | γ 0.85 | γ 0.92 | γ 1.0 |
|---|---:|---:|---:|
| 0.05 | 0.081617328833 | 0.081094395379 | 0.080619987092 |
| 0.25 | 0.082599559799 | 0.082210371685 | 0.081174634472 |

The per-layer penalty fit scored 0.080859808469 on hyper-validation. It chose λ 0.05 in 16/24 layers. GS1 used λ 0.05 and γ 1.0. GS2_damp scored 0.080755704926 at γ 0.92 and stayed diagnostic.

| Arm | Hyper-validation KL | Selection KL |
|---|---:|---:|
| GS1 | 0.080619987092 | 0.075918979704 |
| GS2 | 0.080798487413 | 0.075755024888 |
| GS_block | 0.080486610168 | 0.075371260385 |
| M2 | 0.078734503985 | 0.073424283496 |

M2 used the pinned local Jacobi scales from S1. GS1 started at A. GS2 began from GS1. The comparison changes the starting point and penalty scheme as well as the order of updates. It cannot isolate the causal effect of order alone.

## Forward KL and agreement

The [audit](deliverable/results/audit.json) reproduced A, v1 and M2 with maximum absolute KL error 0. No calibration token 8-gram or 64-character span overlapped the test windows or prompts. Wiki 16K is 32 × 512 targets. Each other split is 8 × 256. Wins count lower KL. GSM and ARC count exact 16-token teacher matches out of eight.

| Arm | Wiki 2K | Wiki 16K | GSM8K | ARC-C | vs A | vs v1 | GSM | ARC |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 0.1293762389 | 0.1128894667 | 0.0769087441 | 0.0806851157 | 0 | 1 | 0 | 1 |
| v1 | 0.1011880971 | 0.0868906742 | 0.0648313784 | 0.0679980908 | 55 | 0 | 0 | 1 |
| S1 | 0.1032282404 | 0.0881700182 | 0.0648050779 | 0.0681838895 | 55 | 9 | 0 | 1 |
| M2 | 0.0939350288 | 0.0821839656 | 0.0613889358 | 0.0631319155 | 56 | 51 | 0 | 1 |
| GS1 | 0.0944009243 | 0.0834590112 | 0.0633516451 | 0.0634702951 | 56 | 50 | 1 | 1 |
| GS2 | 0.0946952284 | 0.0836361778 | 0.0633741076 | 0.0636801271 | 56 | 49 | 1 | 1 |
| GS2_damp | 0.0948138758 | 0.0835657118 | 0.0635205213 | 0.0636543557 | 56 | 49 | 1 | 1 |
| GS_block | 0.0949074293 | 0.0834031260 | 0.0629150748 | 0.0635503842 | 56 | 49 | 1 | 1 |
| BEST | 0.0939350288 | 0.0821839656 | 0.0613889358 | 0.0631319155 | 56 | 51 | 0 | 1 |
| N_S1 | 0.2665297053 | 0.2302219406 | 0.1420170208 | 0.1527565235 | 0 | 0 | 0 | 0 |
| N_M2 | 0.2462486999 | 0.2129208737 | 0.1300492153 | 0.1425217988 | 0 | 0 | 0 | 0 |
| N_GS1 | 0.2442135319 | 0.2094749826 | 0.1275557641 | 0.1400513956 | 0 | 0 | 0 | 0 |
| N_GS2 | 0.2460334329 | 0.2124461931 | 0.1280557374 | 0.1414733245 | 0 | 0 | 0 | 0 |
| N_GS2_damp | 0.2459980416 | 0.2120325169 | 0.1287652080 | 0.1416156867 | 0 | 0 | 0 | 0 |
| N_GS_block | 0.2429755135 | 0.2085017062 | 0.1264278192 | 0.1396500254 | 0 | 0 | 0 | 0 |
| N_BEST | 0.2462486999 | 0.2129208737 | 0.1300492153 | 0.1425217988 | 0 | 0 | 0 | 0 |

| Split | A KL | v1 KL | Selected KL | Reduction from A | Gain over v1 (pp) | v1 PPL | Selected PPL | Wins vs A | Wins vs v1 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Wiki 2K | 0.129376239 | 0.101188097 | 0.093935029 | 27.3939% | +5.6062 | 37.93458 | 38.17294 | 8/8 | 8/8 |
| Wiki 16K | 0.112889467 | 0.086890674 | 0.082183966 | 27.1996% | +4.1693 | 21.34933 | 21.36116 | 32/32 | 31/32 |
| GSM8K | 0.076908744 | 0.064831378 | 0.061388936 | 20.1795% | +4.4760 | 5.89918 | 5.94656 | 8/8 | 5/8 |
| ARC-C | 0.080685116 | 0.067998091 | 0.063131916 | 21.7552% | +6.0311 | 12.28857 | 12.33241 | 8/8 | 7/8 |

[Layer drift](deliverable/results/drift.json) covers all arms. R divides the reflected KL increase by the absolute fitted change from A. All reflections hold the norm at A. GS2 raised R relative to GS1 on every split. No sequential fit reached R ≤ 3.

| R | Wiki 2K | Wiki 16K | GSM8K | ARC-C |
|---|---:|---:|---:|---:|
| S1 | 5.24527592 | 4.74656520 | 5.37921947 | 5.76514708 |
| M2 | 3.29764308 | 3.25776827 | 3.42404173 | 3.52281536 |
| GS1 | 3.28338128 | 3.28182199 | 3.73583022 | 3.44855640 |
| GS2 | 3.36371958 | 3.40326610 | 3.77897060 | 3.57472800 |
| GS2_damp | 3.37424274 | 3.38098074 | 3.87328957 | 3.57767775 |
| GS_block | 3.29571215 | 3.24259428 | 3.53867695 | 3.44125087 |
| BEST | 3.29764308 | 3.25776827 | 3.42404173 | 3.52281536 |

## Cold reload and paired decode
The [checkpoint](deliverable/results/storage.json) changed 153 scale tensors and kept all 153 packed matrices, the header and final norm. It contained 1,304,068,752 B with 0 B added, 0 extra inference FLOPs and 0 nonfinite values. [Cold reload](deliverable/results/reload.json) matched 176/176 hashes across 22,528 targets with max_abs_logit_diff = 0.0.

The RTX 3080 Laptop GPU ran a 64-token prefill, 16 warmup steps, a fresh prefill and 128 cached steps. [Paired retention](deliverable/results/parity.json) was 100.3095% / 100.8731% / 98.0343%. Median 100.3095%. NVML sampled board power, including display and idle load. Temperature and power limits were uncontrolled. UNCONTROLLED_LAPTOP_NOT_CLAIMED.

| Pair | Arm | tok/s | NVML W | J/token | tokens/J | Wh/run | Peak MiB |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | A | 59.974761 | 61.741952 | 1.029466 | 0.971378 | 0.036603 | 1813.187500 |
| 1 | BEST | 60.160401 | 58.045812 | 0.964851 | 1.036430 | 0.034306 | 1813.187500 |
| 2 | BEST | 60.556187 | 56.858166 | 0.938932 | 1.065039 | 0.033384 | 1813.187500 |
| 2 | A | 60.032056 | 59.288854 | 0.987620 | 1.012535 | 0.035115 | 1813.187500 |
| 3 | A | 60.517505 | 58.624145 | 0.968714 | 1.032297 | 0.034443 | 1813.187500 |
| 3 | BEST | 59.327894 | 58.678797 | 0.989059 | 1.011062 | 0.035167 | 1813.187500 |

| Arm | tok/s | NVML W | J/token | tokens/J | Wh/run | Peak MiB |
|---|---:|---:|---:|---:|---:|---:|
| A | 60.032056 | 59.288854 | 0.987620 | 1.012535 | 0.035115 | 1813.1875 |
| BEST | 60.160401 | 58.045812 | 0.964851 | 1.036430 | 0.034306 | 1813.1875 |

## Integrity
All 14 recorded GPU stages returned to zero live bytes and at most 2 MiB after exit. The three CPU modes passed. README checks had zero failures and warnings. Raw and decoded scans found no host identifiers, stray files, bytecode or bare assertions. No weights entered the project.

[Deliverable](deliverable/README.md) SHA256SUMS digest `495ce769852abef114fdadd5a29fdc3f42a9136b4fb3051d33aa0f4fce0a9da7`. Checkpoint SHA-256 `91f2e25a829e59513b9ae7ba07040d4cd68f44c20c571e66de191a2b2ba44e1a`.

Local [v2 release]([REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/) SHA256SUMS digest `957fb711541c442bb5676debf424418ef549f13b1da89d88d7af86cd80546519`. The snapshot had no standalone NOTICE. NOTICE duplicates LICENSE byte for byte. No upload, push or PR.
