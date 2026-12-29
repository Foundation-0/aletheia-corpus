# VERDICT: PROMOTE | LFM3-1.7B S+R
Scales alone passed every fidelity gate. Reversing the scale changes with the norm fixed raised KL and perplexity on every split. The norm alone cut KL by 0.77% to 1.16%. On GSM8K, refitting it on S lowered perplexity but raised KL by 0.00002630. The effect transfers across three tested families. Only LFM3 held the norm fixed in the null.

The pinned [BF16 source](deliverable/results/preflight.json) at `f72dfe953f534820b0cbbbff63b003fd2d43ced5` passed offline loading. [Calibration](deliverable/results/overlap.json) used 48 spaced WikiText-2 train and 16 code windows of 256 targets. All four test splits shared zero token 8-grams and zero 64-character spans with calibration.

Four folds on windows 0 to 47 selected among 12 ridge settings per shared input. Windows 48 to 55 chose R and S+R penalties 0.02 and 0.2 with hinge weights 0 and 0.05. [Validation](deliverable/results/selection.json) on windows 56 to 63 selected S+R before test scoring, KL 0.076828979780 versus 0.077373352620 for S.

KL and negative log likelihood use nats per target. PPL is exp(NLL). Top-1 and exact 16-token continuations compare with BF16. Wins count lower KL than A. Wiki 16K uses 32 × 512 targets, the other splits 8 × 256. Only the sixth GSM8K window regressed for S+R. Exact matches stayed at baseline.

| Split | Arm | KL | NLL | PPL | Top-1 % | KL wins | Exact / 8 |
|---|---|---:|---:|---:|---:|---:|---:|
| Wiki 2K | A | 0.1293762389 | 3.6848711201 | 39.839987545 | 80.85937500 | ref | NA |
| Wiki 2K | N_scale | 0.2665297053 | 3.8139828720 | 45.330625876 | 71.77734375 | 0/8 | NA |
| Wiki 2K | S | 0.1032282404 | 3.6505091129 | 38.494258984 | 81.73828125 | 8/8 | NA |
| Wiki 2K | R | 0.1283786060 | 3.6707931634 | 39.283051384 | 80.71289062 | 6/8 | NA |
| Wiki 2K | S+R | 0.1011880971 | 3.6358631065 | 37.934580355 | 81.64062500 | 8/8 | NA |
| Wiki 16K | A | 0.1128894667 | 3.1073704560 | 22.362164725 | 82.40356445 | ref | NA |
| Wiki 16K | N_scale | 0.2302219406 | 3.2194207037 | 25.013625682 | 75.07324219 | 0/32 | NA |
| Wiki 16K | S | 0.0881700182 | 3.0708809818 | 21.560889062 | 84.46044922 | 32/32 | NA |
| Wiki 16K | R | 0.1115749365 | 3.0978114308 | 22.149422652 | 82.52563477 | 30/32 | NA |
| Wiki 16K | S+R | 0.0868906742 | 3.0610204686 | 21.349332372 | 84.51538086 | 32/32 | NA |
| GSM8K | A | 0.0769087441 | 1.8019482277 | 6.061445044 | 88.23242188 | ref | 0 |
| GSM8K | N_scale | 0.1420170208 | 1.8527823323 | 6.377539294 | 84.96093750 | 0/8 | 0 |
| GSM8K | S | 0.0648050779 | 1.7826215237 | 5.945422072 | 88.03710938 | 7/8 | 0 |
| GSM8K | R | 0.0760672756 | 1.7948942291 | 6.018838070 | 88.28125000 | 8/8 | 0 |
| GSM8K | S+R | 0.0648313784 | 1.7748129399 | 5.899177532 | 88.03710938 | 7/8 | 0 |
| ARC-C | A | 0.0806851157 | 2.5401392441 | 12.681436664 | 84.32617188 | ref | 1 |
| ARC-C | N_scale | 0.1527565235 | 2.6098926728 | 13.597591382 | 80.41992188 | 0/8 | 0 |
| ARC-C | S | 0.0681838895 | 2.5193664765 | 12.420725349 | 86.91406250 | 8/8 | 1 |
| ARC-C | R | 0.0799943527 | 2.5333401468 | 12.595506795 | 84.13085938 | 6/8 | 1 |
| ARC-C | S+R | 0.0679980908 | 2.5086696899 | 12.288571571 | 87.01171875 | 8/8 | 1 |

## Scale and readout effects
B denotes S+R. Scale = S − A, norm = R − A, interaction = (B − S) − (R − A), null = N_scale − A. Scale + norm + interaction = B − A before rounding. R and B fit separate readouts, so the interaction includes refitting.

| Split | Contrast | ΔKL | ΔNLL | ΔPPL | ΔTop-1 pp | ΔExact |
|---|---|---:|---:|---:|---:|---:|
| Wiki 2K | Scale | -0.0261479984 | -0.0343620072 | -1.345728561 | +0.87890625 | NA |
| Wiki 2K | Norm | -0.0009976329 | -0.0140779567 | -0.556936161 | -0.14648438 | NA |
| Wiki 2K | Interaction | -0.0010425104 | -0.0005680496 | -0.002742468 | +0.04882812 | NA |
| Wiki 2K | Null | +0.1371534664 | +0.1291117519 | +5.490638330 | -9.08203125 | NA |
| Wiki 16K | Scale | -0.0247194485 | -0.0364894742 | -0.801275663 | +2.05688477 | NA |
| Wiki 16K | Norm | -0.0013145302 | -0.0095590252 | -0.212742073 | +0.12207031 | NA |
| Wiki 16K | Interaction | +0.0000351862 | -0.0003014880 | +0.001185384 | -0.06713867 | NA |
| Wiki 16K | Null | +0.1173324739 | +0.1120502477 | +2.651460957 | -7.33032227 | NA |
| GSM8K | Scale | -0.0121036662 | -0.0193267040 | -0.116022972 | -0.19531250 | 0 |
| GSM8K | Norm | -0.0008414685 | -0.0070539987 | -0.042606974 | +0.04882812 | 0 |
| GSM8K | Interaction | +0.0008677690 | -0.0007545852 | -0.003637566 | -0.04882812 | 0 |
| GSM8K | Null | +0.0651082767 | +0.0508341046 | +0.316094250 | -3.27148438 | 0 |
| ARC-C | Scale | -0.0125012262 | -0.0207727677 | -0.260711315 | +2.58789062 | 0 |
| ARC-C | Norm | -0.0006907630 | -0.0067990974 | -0.085929869 | -0.19531250 | 0 |
| ARC-C | Interaction | +0.0005049643 | -0.0038976892 | -0.046223909 | +0.29296875 | 0 |
| ARC-C | Null | +0.0720714078 | +0.0697534287 | +0.916154719 | -3.90625000 | -1 |

| Model and fit, KL reduction vs own A | Wiki 2K | Wiki 16K | GSM8K | ARC-C | Short wins | Null wins |
|---|---:|---:|---:|---:|---:|---:|
| [Dory 2.0 4B](../gpu_strike16_balanced_release/ASTRA_GPU_STRIKE16_REPORT.md) recurrent attention, M+NormFold | 31.099659% | NA | 28.340610% | 19.826418% | 24/24 | 0/24 |
| [Gemma 4 E4B IT](../gpu_strike17_gemma4_deconv/ASTRA_GPU_STRIKE17_GEMMA4_REPORT.md) shared KV attention, B3 | 21.518650% | 20.608715% | 18.256462% | 15.282744% | 23/24 | 0/24 |
| LFM3-1.7B gated convolution and GQA, S+R | 21.787727% | 23.030309% | 15.703501% | 15.724121% | 23/24 | 0/24 |
| LFM3-1.7B gated convolution and GQA, S | 20.210820% | 21.897037% | 15.737698% | 15.493844% | 23/24 | 0/24 |

## Cold decode on the RTX 3080 Laptop GPU
Three alternating pairs used 128 cached steps after warmup, with the reference PyTorch convolution. The median paired change was +0.931178% (100.931178% retained). Rates and energy use medians. Memory uses maxima. Paired ratios ranged from 95.03% to 103.49%, so the result does not establish a speedup.

| Arm | Trials in tok/s | Median | PyTorch MiB | NVML MiB | nvml_avg_power_w | energy_j_per_tok | energy_tok_per_j | energy_wh_run |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| A | 59.737307, 60.653634, 55.258655 | 59.737307 | 1256.976562 | 1813.187500 | 59.923117 | 1.012759 | 0.987402 | 0.036009 |
| S+R | 60.293567, 57.640900, 57.184618 | 57.640900 | 1256.976562 | 1813.187500 | 58.881309 | 1.001981 | 0.998023 | 0.035626 |

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)**  
NVML sampled board power at 100 Hz including idle and display load. Energy covers timed decode only. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

[Storage](deliverable/results/storage.json) matched at 1,304,068,752 bytes, identical 439-tensor headers, 0 B and 0 extra inference FLOPs, all finite. All 153 packed matrices stayed fixed. [Scale audit](deliverable/results/interventions.json) found 22,681,347 of 22,910,464 scales changed, every delta exactly mirrored within ±25%. A, N_scale and S kept the upstream final norm.

[Cold reload](deliverable/results/reload.json) matched 4/4 split hashes and 176/176 block hashes across 22,528 targets. Direct comparison gave max_abs_logit_diff = 0.0. All measurement processes released every CUDA allocation and exited at 2 MiB.

[All gates passed](deliverable/results/audit.json). Local release at `~/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/` with upstream license and notice. No upload or push. [Staged GPU](seal.log) matched four prefixes with zero difference and zero live bytes. All three R4 modes passed 11/11 tests and the staged CPU check. Strict apros returned 0/0. Project weight inventory unchanged at 1,750 paths.

- Model SHA-256 a2730da080b02fb0f8ac1743e003b2590612a2d5a5de9b6b42346d2f3d87f586 and release manifest (15 verified) SHA-256 2e59ca8d3ac8bec08196c37585b427b93b44d5dd2eb418da77939e428bdcc250
- [Deliverable manifest](deliverable/SHA256SUMS), 45 verified, SHA-256 b5728f82c37df2a000bc9d3272432ad805429be7ece27c53c1b4222790a4728b
