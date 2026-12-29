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

Short null wins against A on 24 windows totalled N_S1 0/24, N_F1 0/24, N_pos 0/24, N_BEST 0/24.

S1 KL reduction vs A was 20.210820% / 21.897037% / 15.737698% / 15.493844%.
S+R KL reduction vs A was 21.787727% / 23.030309% / 15.703501% / 15.724121%.
BEST KL reduction vs A was 27.393910% / 27.199616% / 20.179511% / 21.755190%.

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

Damping helps along this line. Under the quadratic, 1/γ* = 2(R−1)/(R+1) = η + ρ/η. Neither observation separates overshoot from orthogonal curvature. The proposed 0.30 to 0.41 share remains unidentified.

[Fisher weighting](deliverable/results/fisher.json) gave hyper-validation KL 0.081922821666, 0.081957156913, 0.082239240936 and 0.086081839273 at β = 0, 0.25, 0.5 and 1. Zero won. F1 and N_F1 match S1 and N_S1 byte for byte. [F_pos](deliverable/DIAGNOSTIC.md) uses the best positive β, 0.25, only for diagnosis.

The weights use squared same-token KL gradients, a proxy for the full Fisher matrix. A [native BF16 backward check](deliverable/results/sensitivities.json) at one position gave cosine 0.999919 and 1.275% relative gradient error. The W3 verdict covers the predicted joint improvement in KL and R under this weighting.
