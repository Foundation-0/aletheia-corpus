# VERDICT: STAGE1_FROZEN_READY_FOR_STAGE2

**LPI-420 · Blueprint E · Qwen2.5-1.5B-Instruct-RSI-Zoo · 28 layers · 2026-12-29 UTC**

The K-06 run of `--stage1-search --timeout 5400` exited 0. Stage 1 committed the freeze after calibration replay. A second CPU-only replay of the saved inputs reproduced the canonical search trace and the seven-arm selection. **Stage 2 did not run.** All results below are calibration results.

- Freeze file `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/freeze_e.json` (1,075,089 bytes)
- Freeze SHA-256 `17001b2f46fbbd2cf746ad0f543666d79fd17bf45e74c2df1c7af334a74e9c3f`
- Stage 0 receipt SHA-256 `8b1ac789f3852107bb25313062e2fcf0f4220b657d0901a39ddc2f4bad673bb8`

## Calibration results

**Raw Rotation won** by 3.076339183394339e-11 TURTLE points. The 125-point global grid selected **(0.75, 0.25, 0.0)** in math, science, code order across all 14 groups. The uniform merge uses one third for each adapter. All seeded searches used the raw representation.

| Calibration endpoint | TURTLE | KL | Δ math | Δ science | Δ code | Feasible |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Raw Rotation | 0.9999999995066384 | 0.011287287692539394 | 0.21905687389274436 | 0.46543661410250536 | 0.7256212774664162 | yes |
| Orthogonal Rotation | 0.999999999475875 | 0.009608701249817386 | 0.21845220681279898 | 0.3050177422241136 | 0.631441656500101 | yes |
| Uniform merge | 0.999999985631047 | 0.009247047011740506 | 0.18534104463954765 | 0.5185436133170354 | 0.7172620377192894 | yes |
| Global 3-parameter grid | 0.999999999184814 | 0.012428668182110414 | 0.21403513321032125 | 0.3799664155489114 | 0.3984428755939007 | yes |
| RSI mean | 0.9999999988787152 | 0.027199403336271643 | 0.21112992794563373 | 0.38495134052402946 | 0.7282831994195779 | 5/5 |
| Uniform search mean | 0.9999999994066573 | 0.01993951357435435 | 0.21726415424297252 | 0.4788215996003561 | 0.7121234541138013 | 5/5 |
| Gain shuffle | 0.9999999988152475 | 0.010662546497769654 | 0.21033752306054038 | 0.24473575265155478 | 0.721034047504266 | yes |
| Joint LoRA | 0.9999999953694205 | 0.042638883111067116 | 0.19666492318113643 | 0.35497541862216986 | 0.647606203953425 | yes |

Δ is teacher NLL minus candidate NLL in nats. Teacher NLL was 0.5170197486877441 for math, 1.3789496763993723 for science and 1.6239589912196 for code. Feasibility requires every Δ ≥ 0 and KL ≤ 0.05. Seed means are arithmetic means of the five endpoint metrics. Scores are near 1, so the table retains full precision.

### Paired search

RSI won **0/5** pairs on TURTLE and **2/5** on macro NLL (seeds 1 and 4), with no ties. Positive differences favor RSI. The NLL column averages the three domain differences for each pair.

| Seed | RSI score | Uniform score | RSI − uniform | RSI KL | Uniform KL | Uniform − RSI macro NLL |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0.9999999990859912 | 0.9999999994417071 | -3.5571590117911e-10 | 0.02468868129653856 | 0.022182085958775133 | -0.05493547113716581 |
| 1 | 0.9999999989254892 | 0.9999999993027451 | -3.77255893191375e-10 | 0.032007116242311895 | 0.023772995395120233 | 0.029554417681487793 |
| 2 | 0.9999999990460684 | 0.9999999994289307 | -3.828622974211271e-10 | 0.02423650911077857 | 0.019656398915685713 | -0.07905732219377475 |
| 3 | 0.9999999983049935 | 0.9999999994820779 | -1.1770843189040647e-09 | 0.028229992487467825 | 0.01673856860725209 | -0.059547017570770966 |
| 4 | 0.9999999990310335 | 0.9999999993778257 | -3.467921505517779e-10 | 0.026834717544261366 | 0.017347518994938582 | 0.02424415977374239 |

Mean paired score difference was -5.279421122494909e-10. Mean paired NLL advantage was -0.02794824668929627 nats. RSI and uniform search respectively had median scores of 0.9999999990310335 and 0.9999999994289307, with sample standard deviations of 3.261578167905703e-10 and 6.899613502008581e-11.

### Seven selected generation arms

`teacher_28l`, `joint_lora`, `uniform_merge`, `global_3param`, `gain_shuffle_null`, `rsi_zoo_det_28l`, `rsi_zoo_full_28l_0`

Seed 0 had the highest feasible RSI score. The selection rule compares only RSI seeds for the seventh slot.

## Execution and integrity

- **1,721 proposals** comprised 168 per Rotation representation, 125 grid points and 126 per seed for each of two methods across five seeds. Seven starts and three fixed trials brought the total to **1,731 trials**. The trace contained **1,706 distinct evaluations and 25 cache hits**, matching the timing and cache records.
- Guard wall time was **4250.643852600 s** (70.8441 min), including preflight, replay and teardown. The pilot recorded 4224.262487640 s before replay, including 36.591705947 s applying weights and 4180.457738865 s scoring. The K-06 guard required 10 GiB available and an idle GPU, with a 5,500 s timeout. Both Hugging Face offline flags and bytecode suppression were enabled.
- RTX 3080 Laptop GPU peak was **6,263 MiB** via `nvidia-smi`, 6,561.25 MiB via legacy NVML including reservations, and 5.91015625 GiB reserved by PyTorch. Peak temperature was 79 °C. No OOM occurred. Both monitors stopped. Post-run `nvidia-smi` showed **2 MiB, 0%**, with no compute process.
- NVML recorded 8,413 samples from 11:29:22.391081 to 12:40:13.043556 UTC over 4250.652472940 s. Trapezoidal integration of board power gave **324,588.774141 J (90.163548 Wh)** at 76.362106 W mean and 80.493 W peak. The cumulative counter rose by 383,732.138 J (106.592261 Wh), implying 90.276055 W on average. That exceeds the sampled peak and the displayed 80 W cap, so the energy estimate uses sampled power.
- Before and after, `sha256sum -c SHA256SUMS_E` passed **20/20**, the manifest digest stayed `8ab29984cdf171106aed846a282c6456ceeb53ff0242deb74522d673135df9d8`, and the Stage 0 receipt and four adapters (880 optimizer steps) matched. The freeze binds the verified adapter, spec and partition digests. **WEIGHTS=0** against the 2,160-path expedition inventory `89bf5386a28bd0ba25a95d779f1ff30ad7b8ed428c2373010d593105ce248800`. Blueprint E contained zero `__pycache__` directories.
- Run evidence beside the freeze uses the prefix `stage1_5400_20261229T112922Z` with suffixes `.log`, `_run.json`, `_nvml.csv` and `_smi.csv`.
