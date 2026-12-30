# VERDICT: KILLED_STAGE1

**The fixed signs and Hadamard transform account for 99.31% of the held-out KL reduction from identity LUT4 to RSI.** On the three equally weighted studies, forward KL averaged 0.02638945 for identity, 0.00550288 for the fixed transform, 0.00535687 for RSI and 0.00538331 for random search.

The preregistered parent failed while reading the first study receipt. Its KILL is preserved. The separately guarded held-out replay independently fails the all-gates rule.

- Macro ΔKL was **0.0000264379**, below 0.0002. All three lower bounds against random were negative, and RSI raised NLL on GSM8K and ARC-C against random.
- Forward throughput reached **91.69%** for RSI and **91.97%** for random. Both fell below 95% in the original frozen timing experiment.
- TURTLE scored **0.02583366** against 0.18 and returned **mixed**. All three groups were positive, with no veto and accepted lineage.

## Original decision and supplemental evidence

The [primary run](checks_gpu_v1_1/stage.stderr) completed all 130 search sweeps, saved four packed conditions and froze timing before evaluating any study. Its first ARC-C subprocess returned successfully. The pinned Transformers auto-docstring code printed [two lines](checks_gpu_v1_1/stage.stdout) starting with `[ERROR]` on stdout ahead of JSON. The parent called `json.loads(raw)` on that entire stream and raised `JSONDecodeError` at column 2. Its original `decision.json` records KILL with SHA-256 `eea3a00a76032d32e2e6493dd167a043a2281cc749c0880a48c0cddee7e69da5`. [Original measured replay](checks_gpu_v1_1/original_measured.stderr) stopped at the missing freeze pointer. No ARC-C rows from that first process were persisted, so their equality to the repeat cannot be tested.

The [conditional procedure](checks_gpu_v1_1/contingency.md) was logged at 04:35:26 UTC, during search and before freeze. [Recovery code](checks_gpu_v1_1/recovery.sha256) was pinned separately. At 04:37:19 UTC the [second guarded command](checks_gpu_v1_1/recovery_body.sh) reran only the three frozen study commands, including ARC-C once more. It removed exactly the known two-line prefix, validated the freeze binding and saved the raw streams for [ARC-C](checks_gpu_v1_1/arc.stdout), [GSM8K](checks_gpu_v1_1/gsm.stdout) and [C4 en](checks_gpu_v1_1/web.stdout). It made no proposals or model changes. [All eight original files](checks_gpu_v1_1/original.sha256) remained byte-identical. The supplemental [Zoo reader](checks_gpu_v1_1/zoo_replay_c_v1_1.py) changes only the import directory and input filename to read `supplement.json`. All held-out tables below use this separate replay. The original KILL stands independently.

## Calibration and selected angles

All four FFN down projections are 2048 × 7680. Both searches started at the same zero vector on WikiText-2 rows [7936, 8192). The objective is token-weighted forward KL in nats. Each group of four entries below corresponds to one layer, L20 through L23, in units of π/16. The teacher has zero self-KL by definition.

| Condition | Forward KL | Accepted / proposed | Final angles by layer | Midpoint ties |
| --- | --- | --- | --- | --- |
| unrotated_lut4 (I) | 0.03228121250110653 | — | — | 17 |
| fixed_hadamard_sign (θ = 0) | 0.007261851069923969 | — | `0 0 0 0 / 0 0 0 0 / 0 0 0 0 / 0 0 0 0` | 347 |
| rot_rsi | 0.0068838517037901345 | 8/64 | `-1 0 1 0 / 1 0 1 0 / 0 0 2 0 / 0 0 1 0` | 13 |
| rot_random | 0.00696163308349479 | 2/64 | `2 -2 2 2 / 2 -1 -1 -2 / 1 2 2 1 / -1 1 2 -1` | 13 |
| bf16_teacher | 0.0 | — | — | — |

BF16 teacher calibration NLL was 5.092766180476253 nats/token. The initial score is excluded from accepted proposals. Both arms used PCG64 seed 421 and strict improvement > 1e−12 on the five-value grid {−2, −1, 0, 1, 2}.

| Search | Distinct vectors including start | Accepted proposal numbers, 1-based |
| --- | --- | --- |
| rot_rsi | 49 | 2, 3, 5, 6, 7, 9, 20, 64 |
| rot_random | 65 | 1, 25 |

The [independent CPU reload](checks_gpu_v1_1/cold_reload.json) also measured relative Frobenius reconstruction error ‖decode − WT‖F / ‖WT‖F against the BF16 teacher transformed in FP32. These per-layer diagnostics do not enter promotion.

| Condition | L20 | L21 | L22 | L23 |
| --- | --- | --- | --- | --- |
| unrotated_lut4 (I) | 0.0992034064 | 0.0986989317 | 0.1005024475 | 0.1023534814 |
| fixed_hadamard_sign (θ = 0) | 0.0940439465 | 0.0940716302 | 0.0939743367 | 0.0939641315 |
| rot_rsi | 0.0940471786 | 0.0940564305 | 0.0939597063 | 0.0939720342 |
| rot_random | 0.0940599208 | 0.0940683489 | 0.0939869663 | 0.0939981171 |

## Held-out decomposition

Each study contributes 96 locked rows. Each row contributes its mean next-token loss with equal weight. Values are in nats. Forward KL uses the full BF16 teacher distribution as reference. Displayed means and contrasts are rounded to ten decimal places. [Full-precision metrics](checks_gpu_v1_1/metrics.json) determine all comparisons.

| Condition | GSM8K KL | GSM8K NLL | ARC-C KL | ARC-C NLL | C4 en KL | C4 en NLL |
| --- | --- | --- | --- | --- | --- | --- |
| unrotated_lut4 (I) | 0.0191749629 | 3.0614846476 | 0.0264263665 | 3.8457330183 | 0.0335670225 | 5.1334087751 |
| fixed_hadamard_sign (θ = 0) | 0.0046873759 | 3.0430857483 | 0.0053078249 | 3.8325141093 | 0.0065134526 | 5.0827103314 |
| rot_rsi | 0.0045947353 | 3.0431448665 | 0.0051703671 | 3.8354120217 | 0.0063055045 | 5.0817334812 |
| rot_random | 0.0046522250 | 3.0364558034 | 0.0051842611 | 3.8290776996 | 0.0063134345 | 5.0820582544 |
| bf16_teacher | 0.0000000000 | 3.0379698059 | 0.0000000000 | 3.8313146966 | 0.0000000000 | 5.0842592235 |

Positive differences favor RSI. Each bound is sorted index 49, zero-based, from 2,000 paired row resamples with the same draws across controls in a study. The six primary comparisons each require ΔKL > 0, bound > 0 and ΔNLL ≥ 0. CAT reports the change when replacing RSI with that control.

| Study | Control − RSI | ΔKL | [49] | ΔNLL | KL wins / 96 | CAT | All three |
| --- | --- | --- | --- | --- | --- | --- | --- |
| GSM8K | rot_random | +0.0000574897 | -0.0000684658 | -0.0066890631 | 53 | removalHurt | **fail** |
| GSM8K | unrotated_lut4 | +0.0145802276 | +0.0137804875 | +0.0183397812 | 96 | removalHurt | pass |
| ARC-C | rot_random | +0.0000138941 | -0.0001273587 | -0.0063343221 | 46 | removalHurt | **fail** |
| ARC-C | unrotated_lut4 | +0.0212559995 | +0.0202666402 | +0.0103209966 | 96 | removalHurt | pass |
| C4 en | rot_random | +0.0000079300 | -0.0001139784 | +0.0003247732 | 50 | removalHurt | **fail** |
| C4 en | unrotated_lut4 | +0.0272615180 | +0.0260643928 | +0.0516752939 | 96 | removalHurt | pass |

The fixed transform isolates the effect of changing the Givens angles. Its paired values are diagnostic only. Each gⱼ uses the smaller of the random and identity gains above.

| Study | Tokens | θ = 0 − RSI ΔKL | [49] | ΔNLL | KL wins / 96 | gⱼ | gⱼ > 0 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| GSM8K | 3201 | +0.0000926406 | -0.0000528635 | -0.0000591182 | 52 | +0.0000574897 | pass |
| ARC-C | 2483 | +0.0001374579 | -0.0000013896 | -0.0028979124 | 54 | +0.0000138941 | pass |
| C4 en | 2828 | +0.0002079481 | +0.0000299119 | +0.0009768502 | 59 | +0.0000079300 | pass |

### Post156 and lineage

**Macro ΔKL = 2.6437903299065505e-05** against a minimum of 0.0002. Of six required comparisons, 6 had positive mean gains, 3 had positive lower bounds and 4 had nonnegative NLL gains. The statistical gate failed.

TURTLE returned **mixed** with score 0.025833663843235974 (minimum 0.18), 3 positive and 0 negative of 3 applicable groups, veto `false`. Promotion requires three applicable positives, zero vetoes and `supported`. The study lineage gate returned **accepted** with 3/3 qualifying and 0 unresolved. It requires `accepted`.

Offline [supplemental measured replay](checks_gpu_v1_1/measured.json) at Post156 `12907c58c851b70be7a4d9c62547b9feacfb6bfe` reproduced the search, six CAT pairs, gains, bounds, TURTLE inputs and verdict, lineage, resource checks and supplemental `KILL` exactly. A [second calculation](checks_gpu_v1_1/metrics.py) checked each order statistic by partitioning the resampled means and independently rebuilt the study lineage groups.

## Math, invariance and latency

| Check | rot_rsi | rot_random | Requirement |
| --- | --- | --- | --- |
| ‖TᵀT − I‖∞ | 4.787836793695988e-16 | 6.873767298467193e-16 | < 1e−6 |
| FP32 normalized identity error | 3.295318176700453e-07 | 2.7896303488721015e-07 | ≤ 1e−5 |
| Dense inverse-fold normalized error | 5.829942897652631e-07 | 3.061846232040996e-07 | ≤ 1e−5 |
| SwiGLU noncommutation max absolute difference | 2.8667826652526855 | 4.757330417633057 | > 0 |

Interleaved synchronized timings used 10 warmups and 30 samples per arm and mode. Both rotated arms require at least 0.95× identity forward throughput. Cached decode reports latency relative to identity.

| Arm | Median forward 128 (s) | Throughput ratio | Forward gate | Median cached step (s) | Latency ratio |
| --- | --- | --- | --- | --- | --- |
| unrotated_lut4 | 0.026774388999911025 | 1.0 | reference | 0.0180747150152456 | 1.0 |
| rot_rsi | 0.029201772485976107 | 0.9168754743490036 | **fail** | 0.018660021494724788 | 1.0323826117858839 |
| rot_random | 0.029111722004017793 | 0.9197116198147198 | **fail** | 0.01862278899352532 | 1.0303226898912337 |

All teacher parameters, packed scales, decoded values and scored losses were finite. The 64-byte cross-partition overlap count was zero. The synthetic decoder covered all 256 packed byte values and was sensitive to both scale and centroid changes.

## Cold reload

Each study ran in a fresh CUDA subprocess. All four packed conditions passed bitwise decode after the S₁₆ relabeling π(i) = (5i + 3) mod 16. Reopening the files and recomputing all 1,152 condition-row pairs gave **max_abs_diff = 0.0** for decoded weights, logits, KL and NLL. The [separate CPU process](checks_gpu_v1_1/cold.py) verified angles, all 16 matrices, repeated file loads and a direct NumPy nibble lookup against Torch, including relabeling. Its decoded maximum absolute difference was 0.0.

The [fresh CPU forward probe](checks_gpu_v1_1/cpu_probe.json) used the first four locked rows per study, 48 condition-row pairs. CPU canonical and relabeled logits, KL and NLL agreed exactly. Maximum absolute CPU versus CUDA row differences were 0.0013118555541363555 KL and 0.017739320173859596 NLL. These compare different backends, outside the within-backend bitwise gate. The [probe took 126.53 seconds](checks_gpu_v1_1/cpu_probe.stderr), so CPU coverage was limited to these three batches. Only CUDA covered all 288 rows.

## Execution receipts

The first command exited 1 after the first study returned. The guarded supplemental command exited 0. Combined wall time sums the two bash time readings. The conservative elapsed check includes the intervening gap. Board energy excludes the gap.

| Guarded command | Wall s | Samples | Sampled s | Mean W | Peak W | Energy J | Wh | Peak MiB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Primary | 430.813 | 431 | 430.148 | 73.5086388406 | 79.69 | 31619.59398 | 8.78322055 | 4563 |
| Supplement | 61.972 | 62 | 61.026 | 50.285453823 | 74.55 | 3068.720105 | 0.852422251389 | 4429 |


| Measurement | Observed |
| --- | --- |
| GPU | NVIDIA GeForce RTX 3080 Laptop GPU |
| Guarded wall clock sum | 492.785 s |
| Primary stage elapsed | 428.82711749500595 s |
| Through supplemental decision < 2,100 s | 510.625752 s |
| Peak PyTorch reserved ≤ 6.5 GiB | 4.205078125 GiB |
| Stage and GSM8K / ARC-C / C4 en reserved peaks (GiB) | 4.205078125 / 4.09375 / 3.994140625 / 4.052734375 |
| External NVML samples | 493 over 491.174 s, largest gap 1.008 s |
| Board power, time-weighted mean / peak | 70.62327013441265 W / 79.69 W |
| Sampled board energy | 34688.314085 J = 9.635642801388888 Wh |
| Peak device memory / GPU utilization | 4563 MiB / 97% |

Energy integrates [primary](checks_gpu_v1_1/nvml.csv) and [supplemental](checks_gpu_v1_1/recovery_nvml.csv) one-second nvidia-smi samples by the trapezoidal rule over observed timestamps, including idle draw. The VRAM gate uses PyTorch reserved memory. NVML includes device-wide overhead.

## SOP-25 / SOP-27 diagnostics

Positive KL differences mean the second condition reduced loss. The held-out mean here weights studies equally. The promotion metric uses the smaller gain in each study. Here it equals the random − RSI mean because random was the stronger control throughout.

| Split | I − fixed | Fixed − RSI | Fixed − random | Random − RSI | I − RSI |
| --- | --- | --- | --- | --- | --- |
| Calibration | +0.0250193614 | +0.0003779994 | +0.0003002180 | +0.0000777814 | +0.0253973608 |
| GSM8K | +0.0144875870 | +0.0000926406 | +0.0000351509 | +0.0000574897 | +0.0145802276 |
| ARC-C | +0.0211185416 | +0.0001374579 | +0.0001235638 | +0.0000138941 | +0.0212559995 |
| C4 en | +0.0270535699 | +0.0002079481 | +0.0002000181 | +0.0000079300 | +0.0272615180 |
| Held-out mean | +0.0208865662 | +0.0001460155 | +0.0001195776 | +0.0000264379 | +0.0210325817 |

**Fixed transform.** The fraction (KLᵢ − KLfixed) / (KLᵢ − KLRSI) was 98.51% on calibration and 99.31% on the equal-study held-out mean. Fixed mixing reduced relative reconstruction error in all four layers. That pattern is consistent with improved incoherence within quantization blocks. The design tests signs and Hadamard jointly, so neither component has an isolated estimate.

**Givens angles.** RSI improved on the fixed transform by 0.00037800 on calibration and 0.00014602 on held-out data. Only C4 en had a positive diagnostic [49] against fixed. KL measures teacher agreement, while NLL scores observed next tokens. The small KL improvement coexisted with higher NLL on both question studies.

**Search efficiency.** RSI accepted eight proposals compared with two for random and won the calibration comparison by 0.00007778 nats. On held-out data, RSI beat random on 149 of 288 rows and beat identity on all 288. Random was the tighter control in every study. The single seed and three negative lower bounds against random leave an RSI advantage unresolved. An independent CPU Why-Peel can inspect whether the few high-impact rows dominate those means and compare residuals by layer without reselecting angles.

**Runtime and receipt handling.** Both searched arms pay for online activation mixing. Their similar timing is consistent with shared transform overhead. The timing design cannot separate Hadamard, signs and Givens costs. For the next CPU preflight, exercise the complete child-to-parent JSON handoff with the pinned model import and direct diagnostics to stderr. A dry run that skips the teacher import cannot detect this failure.

## Preregistration and scope

[Audit line 11714](../../../../verification/AUDIT_LOG.md#L11714) was appended at 04:29:50 UTC on 2026-12-29, before [device preflight](checks_gpu_v1_1/preflight.log) and the [guarded launch](checks_gpu_v1_1/launch.sh) at 04:29:50.591032807 UTC. The [v1.1 manifest](SHA256SUMS_C_v1_1) passed 19/19 before and after execution. The [original manifest](SHA256SUMS_C) passed 16/16 and the original report and check directories matched their [pre-run hashes](checks_gpu_v1_1/legacy.sha256).

| Pinned bytes in order | SHA-256 |
|---|---|
| [Config](stage1_c_v1_1.json) | `a2471b9c6ae7951019635dc90fea0b782e66548f2cbb2742dc086decf22472a0` |
| [Runner](pilot_c_stage1_v1_1.py) | `0e42698430bb5707605a093723e30de0dba6807aadac8847e0c4ad5109a5991f` |
| [Runtime](stage1_runtime_v1_1.py) | `73d0886f3b531bf206a1efa24d58a47795e5a45525463cc16f66ad69097f890c` |
| [Zoo](zoo_replay_c_v1_1.py) | `8b58ff8e0bee88d0c8b21afc3f146ac88e4d640a23b9342f6263ca9c45ba4955` |
| Raw config + runner | `c73a1ab111493c1246fd7287de41bc131f90b7e72cfa670f6479a7403b519d0e` |
| Raw config + runner + runtime | `0f4e319458bef89ca3445cf9e4e3e0c7389aad2aaf72651ae5e97792597c8acd` |
| SHA256SUMS_C_v1_1 | `9a4193c3cbb2143a95816123d3e37b3ebf3b2ea6dee98aa3c43f86161cbda67e` |

The [T1 peel](SOP27_WHY_PEEL_STAGE1_C_PIN_MISMATCH.md) identifies the Xet ID `2b9d5a54a773ac33ffd53bd50baf170ebeb718cd94ea271a8ef4c89a01b582f5`. The [full 3,457,635,448-byte digest](checks_gpu_v1_1/payload.log) is `135922caef64e81e52af88ede8b7c3ddaa9d6da220a9737fb3065275dbfb4330`, independently recorded in [SphereMap pins](../../gpu_strike20_gauss_seidel_deconv/deliverable/pins.json). The snapshot stays at LiquidAI/LFM3-1.7B revision `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. Only the two identifiers and output path changed in the config. Both the runtime and Zoo needed separate copies because they pinned v1.0 paths. The fixed diagnostic was saved after the unchanged three-arm timing loop.

[CPU R4](checks_gpu_v1_1/r4.log) passed 3/3 with `model_pins(full=True)` under `-I -B`, `-I -O -B` and `-I -B -W error`. Dry-run SHA-256 was `0f609cad9874f4da3615397d2a7e3027462669d7ff2d317afb6e05c840693d4e` and Post156 fixtures passed 3/3 with `30837bef411be4a80b07ad304294fbf7fcb6ebdd525f3d0ae3ee8f076c6c58a8`. All used the offline aletheia-gpu venv with bytecode disabled. The guard required 10 GiB available RAM and an idle GPU, with a 2,100-second timeout. The pinned teacher emitted cache-API deprecation and docstring messages during loading and inference. The snapshot was left unchanged.

## Artifact integrity and teardown

[Artifact inventory](checks_gpu_v1_1/artifacts.sha256) covers `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1-v1_1/`. The freeze SHA-256 is `9f10e5911f867a3e12f534faafdca0903bb8dad57386c40086f2ec46e3a41ede`. The supplemental assessment SHA-256 is `ce49a91a0962897b474ad5c24a718b15d5a7366c17eadc859fe8a3fec7ff1033`. The [offline measured result](checks_gpu_v1_1/measured.json) SHA-256 is `01b0d1f3e0171a7ed77f38c40ff42141c3dc2d3aee412029ddc9f4d5df58992e`.

**WEIGHTS=0 new files.** [Sorted NUL-delimited inventories](checks_gpu_v1_1/inventory.log) of Expedition contained the same 1,344 pre-existing .pt, .pth, .safetensors and .bin paths before execution and after both commands. Byte comparison passed, SHA-256 `474e01c58db9a1422d668f329876bee1e72bde8c15b49c222d54f248bd9af822`. Blueprint C itself contained zero matching files.

[Primary](checks_gpu_v1_1/teardown.log) and [supplemental](checks_gpu_v1_1/recovery_teardown.log) teardown each measured 2 MiB used, 0% utilization, zero GPU compute processes, zero remaining Stage 1 Python processes and zero allocated bytes in a fresh PyTorch process. No Stage 2 or publication occurred.
