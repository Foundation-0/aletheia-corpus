# VERDICT: NO_PROMOTE_KEEP_V1 | W3_FALSIFIED

**M2 passed the quality and runtime tests.** It gained 5.606183, 4.169307, 4.476009 and 6.031069 percentage points over v1 on Wiki 2K, Wiki 16K, GSM8K and ARC-C. I applied the brief's “or falsified” veto to W3. No v2 release was staged.

M2 lowered KL against A in 56/56 windows. M3 edged out M2 on all four tests but lost validation. Refitting the norm hurt M2 on all four. The positive Fisher weight reduced R everywhere, yet R stayed above 4 on every split and KL rose slightly on GSM8K.

The [audit](deliverable/results/audit.json) reproduced A, S1, N_S1 and v1 S+R exactly from the frozen controls. The [split check](deliverable/results/evaluation.json) found zero shared token 8-grams or 64-character spans with calibration. Wiki 16K is 32 × 512 targets. Each other split is 8 × 256.

## Test results

Each cell gives forward KL in nats per target. Lower is better. The last two columns count exact 16-token matches to BF16 out of eight prompts. All arms add 0 inference FLOPs.

| Arm | Wiki 2K | Wiki 16K | GSM8K | ARC-C | ΔB | GSM / 8 | ARC / 8 |
|---|---:|---:|---:|---:|---:|---:|---:|
| A | 0.1293762389 | 0.1128894667 | 0.0769087441 | 0.0806851157 | 0 | 0 | 1 |
| S1 | 0.1032282404 | 0.0881700182 | 0.0648050779 | 0.0681838895 | 0 | 0 | 1 |
| N_S1 | 0.2665297053 | 0.2302219406 | 0.1420170208 | 0.1527565235 | 0 | 0 | 0 |
| S+R | 0.1011880971 | 0.0868906742 | 0.0648313784 | 0.0679980908 | 0 | 0 | 1 |
| S_damp | 0.1002854963 | 0.0860798521 | 0.0634207459 | 0.0660321482 | 0 | 0 | 1 |
| F1 | 0.1032282404 | 0.0881700182 | 0.0648050779 | 0.0681838895 | 0 | 0 | 1 |
| N_F1 | 0.2665297053 | 0.2302219406 | 0.1420170208 | 0.1527565235 | 0 | 0 | 0 |
| M2 | 0.0939350288 | 0.0821839656 | 0.0613889358 | 0.0631319155 | 0 | 0 | 1 |
| M3 | 0.0939152698 | 0.0820936141 | 0.0608630079 | 0.0628505982 | 0 | 1 | 1 |
| C1_global | 0.1032157813 | 0.0881613861 | 0.0642003577 | 0.0680245926 | 0 | 0 | 1 |
| C1_perproj | 0.1034893754 | 0.0881572436 | 0.0649447854 | 0.0684306601 | 4896 | 1 | 1 |
| BEST | 0.0939350288 | 0.0821839656 | 0.0613889358 | 0.0631319155 | 0 | 0 | 1 |
| BEST+R | 0.0941838324 | 0.0821958445 | 0.0614612627 | 0.0631968071 | 0 | 1 | 1 |
| N_BEST | 0.2462486999 | 0.2129208737 | 0.1300492153 | 0.1425217988 | 0 | 0 | 0 |
| F_pos | 0.1024531895 | 0.0875046038 | 0.0648178402 | 0.0677991577 | 0 | 1 | 1 |
| N_pos | 0.2617847979 | 0.2288357833 | 0.1405762098 | 0.1510765267 | 0 | 0 | 0 |

## Reflection and transfer

R is the increase in KL for a reflection divided by the absolute change for its fitted arm, both relative to A. Gains use unrounded KL and percentage points of reduction from A.

| Split | R(S1) | R(F1) | ΔKL F1 vs S1 | R(F_pos) | ΔKL F_pos vs S1 | R(BEST) | Winner vs v1, pp |
|---|---:|---:|---:|---:|---:|---:|---:|
| Wiki 2K | 5.24527592 | 5.24527592 | 0.0000000000 | 4.91803724 | -0.0007750509 | 3.29764308 | +5.606183 |
| Wiki 16K | 4.74656520 | 4.74656520 | 0.0000000000 | 4.56753764 | -0.0006654144 | 3.25776827 | +4.169307 |
| GSM8K | 5.37921947 | 5.37921947 | 0.0000000000 | 5.26573251 | +0.0000127623 | 3.42404173 | +4.476009 |
| ARC-C | 5.76514708 | 5.76514708 | 0.0000000000 | 5.46264478 | -0.0003847318 | 3.52281536 | +6.031069 |

N_S1, N_F1, N_pos and N_BEST each beat A on 0/24 short windows.

* S1 KL reduction vs A was 20.210820% / 21.897037% / 15.737698% / 15.493844%.
* S+R KL reduction vs A was 21.787727% / 23.030309% / 15.703501% / 15.724121%.
* BEST KL reduction vs A was 27.393910% / 27.199616% / 20.179511% / 21.755190%.

## Calibration and W3

The [plan](deliverable/PROTOCOL.md) used the pinned LiquidAI/LFM3-1.7B revision `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. The first 48 windows fitted scales and sensitivities. Windows 48 to 55 picked hyperparameters. Windows 56 to 63 picked the winner. The [freeze](deliverable/results/freeze.sha256) preceded all test scoring.

| Fit | Hyper-validation KL | Selection KL |
|---|---|---:|
| S1 | 0.081922821666 | 0.077373352620 |
| M2, teacher / local | 0.082329069261 / 0.078734503985 | 0.073424283496 |
| M3, teacher / local | 0.092889218587 / 0.079032801820 | 0.073635690849 |
| C1_global, λ 0.01 / 1 | 0.082475761030 / 0.082377108345 | 0.077882952282 |
| C1_perproj, λ 0.01 / 1 | 0.082017826287 / 0.082486383340 | 0.077679742540 |

Both [passes](deliverable/results/multi.json) chose teacher weights applied to the previous rounded student's inputs. The [centroid solves](deliverable/results/centroids.json) used two cycles with λ scaled by the mean Gram diagonal. Neither table improved selection KL. Damping M2 scored 0.074448681556. Refitting its norm scored 0.073766911657. [BEST](deliverable/results/selection.json) kept M2 and the original norm.

[S_damp](deliverable/results/start.json) scored 0.075706626953 at γ = 0.65, 0.075430822680 at 0.80 and 0.077373352620 at 1.00. The quadratic through A, S1 and N_S1 on these same windows predicts γ* = 0.751728. Actual KL at 0.80 exceeded its prediction by 0.000358142.

Damping helps along this line. Under the quadratic, 1/γ* = 2(R−1)/(R+1) = η + ρ/η. Neither observation separates overshoot from orthogonal curvature. The proposed ρ/η of 0.30 to 0.41 remains unidentified.

[Fisher weighting](deliverable/results/fisher.json) gave hyper-validation KL 0.081922821666, 0.081957156913, 0.082239240936 and 0.086081839273 at β = 0, 0.25, 0.5 and 1. Zero won. F1 and N_F1 match S1 and N_S1 byte for byte. [F_pos](deliverable/DIAGNOSTIC.md) uses the best positive β, 0.25, only for diagnosis.

Token weights use squared gradient norms of √(2 KL). Row weights use mean squared KL gradients. Both approximate Fisher sensitivity. A [native BF16 backward check](deliverable/results/sensitivities.json) at one position gave cosine 0.999919 and 1.275% relative gradient error. The W3 verdict covers the predicted joint improvement in KL and R under this weighting.

## Cold reload and decode

The [temporary candidate](deliverable/results/storage.json) changed only 153 scale tensors. All 153 packed matrices, the original norm and the header matched A. Size stayed 1,304,068,752 B. The shared LUT replaces 32 B of runtime constants. Separate tables add 153 × 16 × 2 = 4,896 B. The [cold reload](deliverable/results/reload.json) matched 176/176 blocks across 22,528 targets with `max_abs_logit_diff = 0.0`.

Three alternating [NVML pairs](deliverable/results/parity.json) on the RTX 3080 Laptop GPU used the original Gaussian kernel, 64-token prefill, warmup and 128 cached steps. M2 retained 106.2314%, 101.2790% and 99.5410% of A's rate. Median 101.2790% cleared 95%. Columns give medians and peak memory.

| Arm | tok/s | NVML MiB | PyTorch MiB | W | J/token | tokens/J | Wh/run |
|---|---:|---:|---:|---:|---:|---:|---:|
| A | 59.055357 | 1813.1875 | 1256.9766 | 58.967724 | 0.994789 | 1.005238 | 0.035370 |
| M2 | 60.112087 | 1813.1875 | 1256.9766 | 60.446874 | 1.010637 | 0.989475 | 0.035934 |

Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)

NVML sampled board power at about 100 Hz including idle and display load. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

All 14 measured GPU stages released every allocation and exited at 2 MiB. No weights entered the project. R4 passed [normal](deliverable/results/tests_normal.log), [optimised](deliverable/results/tests_optimized.log) and [warnings as errors](deliverable/results/tests_warnings.log) with 23/23 each. Strict apros returned 0 failures and 0 warnings.

[SHA256SUMS](deliverable/SHA256SUMS) verified 91/91 files. Manifest SHA-256 `2d6ea08f8051a009e0278f797dbfcdd524930d4f5b7fe7a97654736b5100aa95`.
