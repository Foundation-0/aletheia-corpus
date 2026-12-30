# VERDICT: DO_NOT_PROMOTE

**LPI-420 · Blueprint E · Stage 2 · 29 December 2026 UTC**

**Deterministic RSI reduced macro assistant NLL from 1.10775 to 0.57711 nats, but greedy accuracy fell from 38.89% to 26.67%.** It solved 35 more GSM8K problems and tied MBPP. It lost 90 correct ARC answers, with 116 responses outside the required format compared with nine for the base. Both RSI endpoints cleared all six NLL gain and bootstrap checks. Chat improved from 8/12 to 9/12.

Three gates blocked promotion. Greedy accuracy missed the macro and ARC thresholds. The uniform merge and uniform search comparisons each had a Post156 veto, on code and math respectively. Only MBPP cleared the bootstrap requirement against the global control. Decode throughput reached 95.77% of the base, below the 98% floor.

| Gate | Criterion | Result |
|---|---|---|
| 1 | Teacher improvement | FAIL |
| 2 | Generalization KL | PASS |
| 3 | All five controls | FAIL |
| 4 | Offline decision replay | PASS |
| 5 | Export and hardware | FAIL |

The pilot exited **0**. The locked program exports deterministic RSI before it decides promotion. The model, measurements and decision remain local under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l`. The canonical decision is `decision_e.json`. I saved `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/verdict_e.json` as an exact copy, with the original `outcome` value used in this header.

## Frozen selection

`[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/freeze_e.json` · 1,075,089 bytes · SHA-256 `17001b2f46fbbd2cf746ad0f543666d79fd17bf45e74c2df1c7af334a74e9c3f`. This matches the [Stage 1 receipt](ASTRA_LPI420_STAGE1_FREEZE_REPORT.md) before and after evaluation. Stage 1 took 4250.643852599955 s under the guard, including 4224.262487639964 s through search. The search tested 1,721 proposals in 1,731 trial calls, with 1,706 distinct evaluations and 25 cache hits.

Raw Rotation won on calibration. The global grid selected (0.75, 0.25, 0), and seed 0 won among the feasible RSI seeds. The exported model uses deterministic raw gains. All 28 layers and all attention heads remain present. The LoRA updates use rank 16 and alpha 32 across q, k, v, o and gate, up, down projections. The locked search has no per-head switch. Each triple gives math, science, code gains, with zero marking an inactive specialist. Deterministic RSI uses 30/42 nonzero coordinates.

| Layers (zero-based) | Det. attention | Det. MLP | Seed 0 attention | Seed 0 MLP |
|---|---|---|---|---|
| 0–3 | 0.5 / 0 / 0.5 | 0.75 / 0 / 0 | 1 / 1 / 0.75 | 0.75 / 0.25 / 0.25 |
| 4–7 | 0.25 / 0 / 0 | 0.75 / 0 / 0.25 | 1 / 1 / 0.75 | 0.75 / 0.25 / 0.75 |
| 8–11 | 0.5 / 0.25 / 0.25 | 0.5 / 0 / 0.25 | 0.75 / 0.25 / 0 | 0.75 / 0.25 / 1 |
| 12–15 | 0.5 / 0 / 0.25 | 0.5 / 0.25 / 0.5 | 0.5 / 0 / 0.25 | 0.75 / 0.75 / 0.25 |
| 16–19 | 0.5 / 0.5 / 0.25 | 0.75 / 0.25 / 0.25 | 0 / 1.25 / 0.75 | 0.75 / 0.25 / 0.25 |
| 20–23 | 0.75 / 0 / 0.75 | 0.75 / 0 / 0.75 | 1 / 0.25 / 0.25 | 1.25 / 0.25 / 0.75 |
| 24–27 | 0.75 / 0 / 0.25 | 0.75 / 0 / 0.25 | 0.5 / 0.25 / 0 | 0.75 / 1 / 0.25 |

Calibration used 24 examples per domain plus 16 generalization windows. Teacher NLL in math, science, code order was 0.5170197486877441 / 1.3789496763993723 / 1.6239589912196. The calibration veto requires each teacher-minus-model gain ≥ 0 and KL ≤ 0.05. The frozen endpoint check returned **PASS**.

| Calibration arm | TURTLE | KL | NLL gain in math / science / code | Feasible |
|---|---|---|---|---|
| `rsi_zoo_det_28l` | 0.9999999995066384 | 0.011287287692539394 | 0.21905687 / 0.46543661 / 0.72562128 | PASS |
| `ablation_orth` | 0.999999999475875 | 0.009608701249817386 | 0.21845221 / 0.30501774 / 0.63144166 | PASS |
| `joint_lora` | 0.9999999953694205 | 0.042638883111067116 | 0.19666492 / 0.35497542 / 0.64760620 | PASS |
| `uniform_merge` | 0.999999985631047 | 0.009247047011740506 | 0.18534104 / 0.51854361 / 0.71726204 | PASS |
| `global_3param` | 0.999999999184814 | 0.012428668182110414 | 0.21403513 / 0.37996642 / 0.39844288 | PASS |
| `gain_shuffle_null` | 0.9999999988152475 | 0.010662546497769654 | 0.21033752 / 0.24473575 / 0.72103405 | PASS |
| `rsi_zoo_full_28l_0` | 0.9999999990859912 | 0.02468868129653856 | 0.21289093 / 0.31667175 / 0.70741356 | PASS |
| `rsi_zoo_full_28l_1` | 0.9999999989254892 | 0.032007116242311895 | 0.21127309 / 0.38266097 / 0.72984179 | PASS |
| `rsi_zoo_full_28l_2` | 0.9999999990460684 | 0.02423650911077857 | 0.21246375 / 0.29346957 / 0.73553443 | PASS |
| `rsi_zoo_full_28l_3` | 0.9999999983049935 | 0.028229992487467825 | 0.20671488 / 0.36901348 / 0.73482577 | PASS |
| `rsi_zoo_full_28l_4` | 0.9999999990310335 | 0.026834717544261366 | 0.21230700 / 0.56294094 / 0.73380045 | PASS |
| `uniform_search_0` | 0.9999999994417071 | 0.022182085958775133 | 0.21782046 / 0.45504261 / 0.72891958 | PASS |
| `uniform_search_1` | 0.9999999993027451 | 0.023772995395120233 | 0.21559798 / 0.30279644 / 0.71671817 | PASS |
| `uniform_search_2` | 0.9999999994289307 | 0.019656398915685713 | 0.21759419 / 0.52661966 / 0.73442586 | PASS |
| `uniform_search_3` | 0.9999999994820779 | 0.01673856860725209 | 0.21857105 / 0.61924848 / 0.65137565 | PASS |
| `uniform_search_4` | 0.9999999993778257 | 0.017347518994938582 | 0.21673709 / 0.49040082 / 0.72917800 | PASS |

## Held-out scorecard

The base is `Qwen2.5-1.5B-Instruct` at revision `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`. The 17 measured arms each score 150 GSM8K rows, 150 ARC rows (52 Challenge, 98 Easy) and 150 MBPP rows. Assistant NLL averages answer-token losses within rows, then rows within each domain. Macro NLL weights the domains equally. Generalization uses 48 C4 and 48 WikiText-2 windows of 128 tokens each. KL is forward KL from the base over the full vocabulary. Losses are in nats. Positive Δ favors the arm. All checks use unrounded values.

| Arm | GSM8K | ARC | MBPP | Macro | Δ vs base | Gen. NLL | Gen. KL | TURTLE vs base |
|---|---|---|---|---|---|---|---|---|
| `teacher_28l` | 0.69568541 | 1.02351869 | 1.60404981 | 1.10775130 | 0.00000000 | 2.98274648 | 0.00000000 | 0.0 |
| `rsi_zoo_det_28l` | 0.44861393 | 0.43678115 | 0.84592481 | 0.57710663 | 0.53064467 | 2.98803843 | 0.01139922 | 0.9999999999700424 |
| `ablation_orth` | 0.44354750 | 0.44771628 | 0.93987847 | 0.61038075 | 0.49737056 | 2.98595180 | 0.01000538 | 0.9999999999819502 |
| `joint_lora` | 0.44184151 | 0.68810898 | 0.84469569 | 0.65821539 | 0.44953591 | 3.01433363 | 0.04047637 | 0.9999999999847805 |
| `uniform_merge` | 0.47722458 | 0.45696959 | 0.84580299 | 0.59333239 | 0.51441892 | 2.98588030 | 0.00915248 | 0.9999999994763382 |
| `global_3param` | 0.44519484 | 0.37517241 | 1.19901922 | 0.67312883 | 0.43462248 | 2.98610321 | 0.01295597 | 0.9999999999787178 |
| `gain_shuffle_null` | 0.45645246 | 0.49745767 | 0.85334844 | 0.60241952 | 0.50533178 | 2.98823174 | 0.01121575 | 0.9999999999343961 |
| `rsi_zoo_full_28l_0` | 0.44915909 | 0.45099571 | 0.83522578 | 0.57846019 | 0.52929111 | 2.99391145 | 0.02448166 | 0.999999999968364 |
| `rsi_zoo_full_28l_1` | 0.45047064 | 0.45940385 | 0.82549135 | 0.57845528 | 0.52929602 | 3.00148532 | 0.03104069 | 0.9999999999639303 |
| `rsi_zoo_full_28l_2` | 0.45104723 | 0.48084364 | 0.83385457 | 0.58858181 | 0.51916949 | 2.99692623 | 0.02403408 | 0.9999999999617895 |
| `rsi_zoo_full_28l_3` | 0.45692756 | 0.38618185 | 0.82781413 | 0.55697451 | 0.55077679 | 2.99961998 | 0.02741295 | 0.999999999931204 |
| `rsi_zoo_full_28l_4` | 0.44915777 | 0.43803132 | 0.82490094 | 0.57069667 | 0.53705463 | 2.99437412 | 0.02653841 | 0.9999999999683682 |
| `uniform_search_0` | 0.44745322 | 0.50734164 | 0.83545482 | 0.59674989 | 0.51100141 | 2.99570284 | 0.02163213 | 0.9999999999733254 |
| `uniform_search_1` | 0.44318206 | 0.63274670 | 0.85259574 | 0.64284150 | 0.46490980 | 2.99309773 | 0.02356932 | 0.9999999999825978 |
| `uniform_search_2` | 0.44705049 | 0.40770057 | 0.83052439 | 0.56175848 | 0.54599282 | 2.99305350 | 0.01987080 | 0.9999999999743783 |
| `uniform_search_3` | 0.44226123 | 0.41177716 | 0.90520637 | 0.58641492 | 0.52133638 | 2.98811103 | 0.01662833 | 0.9999999999841287 |
| `uniform_search_4` | 0.44475298 | 0.54400827 | 0.83135460 | 0.60670528 | 0.50104602 | 2.99163453 | 0.01751880 | 0.9999999999796376 |

Five-seed means are derived from the same runs. Generalization NLL below averages the five window means.

| Arm | GSM8K | ARC | MBPP | Macro | Δ vs base | Gen. NLL | Gen. KL | TURTLE vs base |
|---|---|---|---|---|---|---|---|---|
| `rsi_zoo_full_28l` | 0.45135246 | 0.44309127 | 0.82945736 | 0.57463370 | 0.53311761 | 2.99726342 | 0.02670156 | 0.9999999999606052 |
| `uniform_search` | 0.44494000 | 0.50071487 | 0.85102718 | 0.59889402 | 0.50885729 | 2.99231993 | 0.01984388 | 0.9999999999792533 |

### Greedy accuracy across seven arms

The locked protocol assigns generation to seven arms. Each saw 450 tasks and six chats, for 3,150 task answers and 42 chats. GSM8K requires the exact number on a `####` line, ARC requires a single choice, and MBPP pass@1 uses the sandboxed test list. Each domain cell gives correct out of 150 and percent. Logic is a chat item. Calibration is a separate selection split.

| Arm | GSM8K | ARC | MBPP | Macro % | Δ pp vs base | Chat /12 |
|---|---|---|---|---|---|---|
| `teacher_28l` | 49 (32.67%) | 118 (78.67%) | 8 (5.33%) | 38.8889 | +0.0000 | 8 |
| `joint_lora` | 66 (44.00%) | 0 (0.00%) | 4 (2.67%) | 15.5556 | -23.3333 | 9 |
| `uniform_merge` | 88 (58.67%) | 18 (12.00%) | 13 (8.67%) | 26.4444 | -12.4444 | 10 |
| `global_3param` | 81 (54.00%) | 20 (13.33%) | 9 (6.00%) | 24.4444 | -14.4444 | 8 |
| `gain_shuffle_null` | 90 (60.00%) | 19 (12.67%) | 10 (6.67%) | 26.4444 | -12.4444 | 9 |
| `rsi_zoo_det_28l` | 84 (56.00%) | 28 (18.67%) | 8 (5.33%) | 26.6667 | -12.2222 | 9 |
| `rsi_zoo_full_28l_0` | 78 (52.00%) | 2 (1.33%) | 8 (5.33%) | 19.5556 | -19.3333 | 9 |

ARC format diagnostic from the saved completions. The locked scorer accepts one letter A–E, optional trailing period or closing parenthesis, and surrounding spaces, tabs or line breaks. A reply with extra text receives zero. This breakdown preserves the original accuracy and does not infer whether a longer reply chose the right answer.

| Arm | Correct | Valid format, wrong answer | Outside format | Total |
|---|---|---|---|---|
| `teacher_28l` | 118 | 23 | 9 | 150 |
| `joint_lora` | 0 | 0 | 150 | 150 |
| `uniform_merge` | 18 | 1 | 131 | 150 |
| `global_3param` | 20 | 5 | 125 | 150 |
| `gain_shuffle_null` | 19 | 3 | 128 | 150 |
| `rsi_zoo_det_28l` | 28 | 6 | 116 | 150 |
| `rsi_zoo_full_28l_0` | 2 | 0 | 148 | 150 |

### Six chat prompts

| Arm | Change | Python | Sky | Logic | Summary | List | Total /12 | Strict /6 |
|---|---|---|---|---|---|---|---|---|
| `teacher_28l` | 2 | 2 | 1 | 0 | 2 | 1 | 8 | 3 |
| `joint_lora` | 1 | 2 | 2 | 2 | 1 | 1 | 9 | 3 |
| `uniform_merge` | 1 | 2 | 2 | 2 | 2 | 1 | 10 | 4 |
| `global_3param` | 0 | 2 | 2 | 2 | 1 | 1 | 8 | 3 |
| `gain_shuffle_null` | 0 | 2 | 2 | 2 | 2 | 1 | 9 | 4 |
| `rsi_zoo_det_28l` | 0 | 2 | 2 | 2 | 2 | 1 | 9 | 4 |
| `rsi_zoo_full_28l_0` | 0 | 2 | 2 | 2 | 2 | 1 | 9 | 4 |

The rubric awards 2 for a strict pass, 1 for a defined near miss and 0 otherwise. Full outputs and rubric details are in `evidence_e.json` under `transcripts`.

| Prompt | Base response | Deterministic RSI response |
|---|---|---|
| Notebook change | Calculated $4 correctly. | Reported 14 dollars for 25 − 3 × 7. The correct change is $4. |
| Vowel counter | Handled both cases and passed all six tests. Added an explanation. | Lowercased each character and passed all six tests. |
| Blue sky | Described scattering without naming Rayleigh. | Named Rayleigh scattering. The rubric gives full credit despite a misleading claim that blue light arrives first. |
| Logic | Restated Sam’s lack of punctuality. | Concluded that Sam is not a librarian. |
| Bike lane | Kept all five required facts in one sentence. | Kept all five required facts in one sentence. |
| Primary colors | Three lines without numbering. | Three colors on one line without numbering. |

## Promotion gates

All five gates are required. The preflight verified the partition witness, 17 historical locks and zero 64-byte overlap. The MBPP reference check exceeded 98% in every split, with 373/374 on official train, 372/373 on locked train, 24/24 on calibration and 149/150 on test. The denominator includes test task 123, whose reference failed.

### 1 · Teacher improvement — FAIL

Paired gain equals control minus candidate. The lower endpoint is sorted index 49 from 2,000 paired row bootstrap samples using PCG64 seeds 42001, 42002 and 42003 in domain order. Each gain and lower endpoint must exceed zero.

| Endpoint | Domain | NLL gain | Gain > 0 | Lower [49] | Lower > 0 |
|---|---|---|---|---|---|
| `rsi_zoo_det_28l` | math | 0.24707148015499114 | PASS | 0.2257665814459324 | PASS |
| `rsi_zoo_det_28l` | sci | 0.5867375434230553 | PASS | 0.2693397974120798 | PASS |
| `rsi_zoo_det_28l` | code | 0.75812499721845 | PASS | 0.6793290017048518 | PASS |
| `rsi_zoo_full_28l` | math | 0.24433295367161434 | PASS | 0.22188973470528922 | PASS |
| `rsi_zoo_full_28l` | sci | 0.5804274185830014 | PASS | 0.21659724534287136 | PASS |
| `rsi_zoo_full_28l` | code | 0.7745924530824025 | PASS | 0.6924245390494664 | PASS |

| Greedy or chat condition | Observed | Result |
|---|---|---|
| Deterministic macro accuracy > teacher | 26.666667% vs 38.888889% | FAIL |
| Mean improvement ≥ 2 pp | -12.222222222222214 | FAIL |
| math change ≥ −1.5 pp | 23.333333333333343 | PASS |
| sci change ≥ −1.5 pp | -59.999999999999986 | FAIL |
| code change ≥ −1.5 pp | 0.0 | PASS |
| Chat ≥ teacher | 9 vs 8 | PASS |

### 2 · Generalization — PASS

| Endpoint | Mean KL | KL ≤ 0.05 |
|---|---|---|
| `rsi_zoo_det_28l` | 0.011399221233053444 | PASS |
| `rsi_zoo_full_28l` | 0.026701556256739423 | PASS |

### 3 · Composition and training controls — FAIL

The five-seed RSI mean faces the five-seed uniform search mean. Deterministic RSI faces the other four controls.

| Control | Paired macro NLL gain | GSM8K lower | ARC lower | MBPP lower | Control gate |
|---|---|---|---|---|---|
| `uniform_merge` | 0.016225757609685792 | 0.022776994506518045 | -0.11475831260164947 | -0.005333296557267507 | FAIL |
| `uniform_search` | 0.0242603214149745 | -0.00800166169802347 | 0.000701546704440279 | 0.01621344518661499 | FAIL |
| `global_3param` | 0.09602219615100896 | -0.005373543550570806 | -0.14996188325991777 | 0.3108006666103999 | FAIL |
| `joint_lora` | 0.08110875992743079 | -0.012037115693092347 | -0.007451979106845101 | -0.02452239324649175 | PASS |
| `gain_shuffle_null` | 0.025312892344116135 | 0.005771886507670084 | -0.0037052409493965872 | 0.002364042301972707 | PASS |

Post156 requires TURTLE ≥ 0.18, three positive groups out of three, zero negative groups or vetoes, a supported label, accepted lineage, three qualifying lineages and no unresolved splits. The first two comparisons require this full check.

| Control | TURTLE | Positive / total | Negative | Veto | Label | Lineage | Qualifying | Unresolved | Post156 |
|---|---|---|---|---|---|---|---|---|---|
| `uniform_merge` | 0.33196896784583607 | 2/3 | 1 | True | notSupported | proposed | 2 | 0 | FAIL |
| `uniform_search` | 0.2100626243700178 | 2/3 | 1 | True | notSupported | proposed | 2 | 0 | FAIL |
| `global_3param` | -0.00997323936519047 | 1/3 | 2 | True | notSupported | proposed | 1 | 0 | FAIL |
| `joint_lora` | 0.0871485630939684 | 1/3 | 2 | True | notSupported | proposed | 1 | 0 | FAIL |
| `gain_shuffle_null` | 0.40344475193544005 | 3/3 | 0 | False | supported | accepted | 3 | 0 | PASS |

| Control | Condition | Observed | Result |
|---|---|---|---|
| Uniform merge | Macro gain > 0 | 0.016225757609685792 | PASS |
| Uniform merge | Post156 passes | FAIL | FAIL |
| Uniform search | Macro gain > 0 | 0.0242603214149745 | PASS |
| Uniform search | Post156 passes | FAIL | FAIL |
| Uniform search | At least four strict paired wins | 4/5 | PASS |
| Global | Higher teacher-relative TURTLE or lower macro NLL | 0.9999999999700424 vs 0.9999999999787178, gain 0.09602219615100896 | PASS |
| Global | Macro gain > 0 | 0.09602219615100896 | PASS |
| Global | At least two positive lower bounds | 1/3 | FAIL |
| Joint | Higher teacher-relative TURTLE or higher accuracy | 0.9999999999700424 vs 0.9999999999847805, 26.6667% vs 15.5556% | PASS |
| Joint | Strictly lower KL | 0.011399221233053444 vs 0.040476374347539 | PASS |
| Shuffle | Strictly better feasible calibration score | 0.9999999995066384 vs 0.9999999988152475 | PASS |
| Shuffle | Macro gain > 0 | 0.025312892344116135 | PASS |

| Seed | Uniform − RSI macro NLL | RSI win |
|---|---|---|
| 0 | 0.018289701310398754 | Yes |
| 1 | 0.06438621788989822 | Yes |
| 2 | -0.026823329462810463 | No |
| 3 | 0.029440407073990277 | Yes |
| 4 | 0.03600861026339571 | Yes |

### 4 · Isolated measured replay — PASS

The pilot verified the pending receipt before finalizing it. The separate replay log is `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/stage2_20261229T124316Z_replay.log`. A separate CPU-only process then replayed the frozen search and recalculated the decision from the held-out measurements. It compared canonical JSON bytes, including every score and gate. It did not regenerate tokens. The requested copy also passed a direct byte comparison.

    env CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B zoo_replay_e.py --measured

Exit 0 · `identical offline measured replay 66a5205921a79b286e6728fc50a6f4c035c80aa2bd4c19d516a002a466fb1336`

| Receipt under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l` | Bytes | SHA-256 |
|---|---|---|
| `freeze_e.json` | 1075089 | `17001b2f46fbbd2cf746ad0f543666d79fd17bf45e74c2df1c7af334a74e9c3f` |
| `evidence_e.json` | 1201291 | `2e4c75bb98180d76d11ee4bb79fd3a03dd3bfa3244a46def761680f150cacdc7` |
| `decision_e.json` | 21474 | `66a5205921a79b286e6728fc50a6f4c035c80aa2bd4c19d516a002a466fb1336` |
| `verdict_e.json` | 21474 | `66a5205921a79b286e6728fc50a6f4c035c80aa2bd4c19d516a002a466fb1336` |
| `measured_replay_verified_e.json` | 109 | `c560bde4be4fab12f5ac7d8503b04860677e65436d3d645204d2e37ad1e09978` |

### 5 · Operational checks — FAIL

| Requirement | Observation | Result |
|---|---|---|
| FP32 merge error ≤ 1e−5 | 2.60770320892334e-08 | PASS |
| Cold reload error ≤ 1e−4 | 0.0 | PASS |
| Prefill ratio ≥ 0.98 | 0.9884486097605116 | PASS |
| Decode ratio ≥ 0.98 | 0.9577207104433954 | FAIL |
| Peak reserved ≤ 7 GiB across stages | 5.984375 | PASS |
| Exit allocation = 0 bytes | 0 | PASS |
| WEIGHTS = 0 | 0 | PASS |
| Parameters = 1,543,714,304 | 1543714304 | PASS |
| Vanilla Qwen2ForCausalLM | Qwen2ForCausalLM | PASS |
| Remote code disabled | `trust_remote_code=False` | PASS |
| Attribution verified | Five files match locked sources | PASS |
| Positive finite NVML J/token for both phases and arms | See all four measurements below | PASS |

## Runtime and energy

The guard ran for **1304.882289431 s**. The pilot recorded **1278.0038216030225 s** for evaluation and export. The RTX 3080 Laptop GPU has 8,192 MiB available in hardware. The sampled nvidia-smi peak was **6,341 MiB**, maximum temperature 81 °C, and the gate used **6128.0 MiB** of peak PyTorch reservations across stages.

The external NVML monitor logged 5,106 board power samples from 2026-12-29T12:43:16.291490+00:00 through 2026-12-29T13:05:01.179503+00:00. Trapezoidal integration clipped to the monotonic guard boundaries gave 95300.89962186418 J. The resulting **nvml_avg_power_w** was **73.03409694020799** and **energy_wh_run** was **26.4724721171845**. The sampled peak was 80.877 W. The counter over the monitoring interval advanced 139425.71 J. The two instruments are reported separately.

The locked receipt measures energy per token in controlled benchmarks. Prefill covers 30 × 512 tokens and decode covers 5 × 64 generated tokens after warmup. The reciprocal gives tokens per joule. These figures apply to their respective phases. The full job includes scoring, generation, CPU verification and teardown, with no single token count recorded.

| Model | Phase | Tokens/s | energy_j_per_tok | energy_tok_per_j | Source |
|---|---|---|---|---|---|
| `teacher_28l` | prefill | 9133.939335364292 | 0.012702343750000485 | 78.72562888246209 | NVML total energy counter |
| `teacher_28l` | decode | 73.43506028405653 | 1.4910624999989524 | 0.6706626985795047 | NVML total energy counter |
| `rsi_zoo_det_28l` | prefill | 9028.429637677686 | 0.011290690104093908 | 88.56854548132611 | NVML total energy counter |
| `rsi_zoo_det_28l` | decode | 70.33027810670019 | 1.5309531250037254 | 0.653187862951432 | NVML total energy counter |

The counter advanced at an average of 106.849 W, above the sampled peak and the 80 W board limit. Treat the counter-based benchmark efficiencies as instrument readings with a discrepancy. The run estimate uses sampled board power. The registered gate tests whether the readings are finite and positive.

Raw telemetry and run receipt share prefix `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/stage2_20261229T124316Z` with suffixes `_nvml.csv`, `_smi.csv`, `_run.json`. The pilot stores J/token and throughput under `operational.nvml`. Run energy, mean power and reciprocal efficiency are calculated here without changing the decision.

## Vanilla checkpoint

`[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/Qwen2.5-1.5B-Instruct-RSI-Zoo` · 3,098,910,045 bytes total. The pilot saved safetensors, loaded the model in a fresh CPU process with `trust_remote_code=False` and reloaded the export on the GPU for the benchmarks. The cold probe used token IDs 42, 94, 12, 5. An additional isolated offline CPU check loaded Qwen2ForCausalLM and Qwen2Tokenizer from this directory with remote code disabled. A chat-template forward pass returned finite logits of shape [1, 30, 151936]. The model retained 28 layers, 12 attention heads and two KV heads per layer. Neither configuration declares an auto_map and the directory contains no Python files.

| File | Exact bytes |
|---|---|
| `EFMW_LICENSE.txt` | 1244 |
| `LICENSE` | 11343 |
| `NOTICES.md` | 1421 |
| `ROTATION_LICENSE.txt` | 1106 |
| `RSI_LICENSE.txt` | 1081 |
| `chat_template.jinja` | 2507 |
| `config.json` | 1373 |
| `generation_config.json` | 242 |
| `model.safetensors` | 3087467144 |
| `tokenizer.json` | 11421892 |
| `tokenizer_config.json` | 692 |

Model SHA-256 `edb7db3dd36d249bab51d7d094784bcd9512c56f3ce28ef3a1e1a7adb8506ffe`.

## Earlier LPI-420 pilots

Only the intact Qwen comparison in the E tables uses the same held-out rows, scorer and task mix. The previous pilots all ended at KILLED_STAGE1. Their original units and controls matter when interpreting those outcomes.

| Pilot | Prior result | Reason promotion stopped |
|---|---|---|
| [B v1.1](../ASTRA_LPI420_STAGE1_B_V1_1_REPORT.md) | Macro ΔNLL −0.006318366155028343 nats/byte against plain and stale controls | All six gains and lower bounds were negative. The original B run had stopped before training. |
| [A1](../blueprint_a/ASTRA_LPI420_STAGE1_A_REPORT.md) | Next-byte Δutility +0.005262586805555555 vs uniform | Below +0.01. GSM8K had a veto. |
| [C v1.1](../blueprint_c/ASTRA_LPI420_STAGE1_C_V1_1_REPORT.md) | Supplemental LUT4 ΔKL +0.0000264379 vs random | Primary receipt parsing failed. Supplemental gain missed 0.0002 and throughput missed 95%. |
| [A2 v1.1](../blueprint_a2/ASTRA_LPI420_STAGE1_A2_V1_1_REPORT.md) | Transfer Δutility −0.00022379557291666666 vs calibrated grad and +0.0048126220703125 vs uniform | 8/20 seeds beat both controls, below 16/20. |
| [D](../blueprint_d/ASTRA_LPI420_STAGE1_D_REPORT.md) | 22-layer equal-weight KL/NLL loss 1.6376055986452038 deterministic, 1.7429538235310211 seeded, 1.6858288577935938 L2 | The seeded endpoint lost to L2 on all three studies. |

The [D chat diagnostic](../blueprint_d/why_peel_d_v1_0/CHAT_COHERENCE_DIAG.md) gave 8/12 for its intact teacher and 3/12 for deterministic 22L. E scored 8/12 for its teacher and 9/12 for deterministic 28L. The E run uses its own locked sandbox and generation settings.

## Execution and integrity

The [run log](stage2_eval_run.log) records stdout, stderr, timing and the immediate GPU check. The canonical guard at `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py` required 10 GiB free host memory and an idle GPU, with a 3,660 s guard limit and 3,600 s pilot limit. The inherited environment selected `CUDA_VISIBLE_DEVICES=0` as required by the pilot, enabled offline datasets, and used the requested offline hub, allocator and bytecode settings.

Preflight reported `2 MiB, 0 %`. Immediately after exit the GPU showed **2 MiB, 0 %**, with no compute processes. Both monitors stopped.

**SHA256SUMS_E passed 20/20 before and 20/20 after.** Both manifest hashes were `8ab29984cdf171106aed846a282c6456ceeb53ff0242deb74522d673135df9d8`. Blueprint E contained zero `__pycache__` directories. After export, `df -h /home` showed 952G total, 920G used, **24G available**, 98% utilization.

**WEIGHTS=0 passed under the preregistered definition.** The pilot checked the project inventory before and after, and a separate post-run scan confirmed the same 2,160 paths with SHA-256 `89bf5386a28bd0ba25a95d779f1ff30ad7b8ed428c2373010d593105ce248800`. The locked inventory checks paths across six suffixes, excluding .git.

**The literal zero-file check fails on the pre-existing tree.** A separate unrestricted name scan of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` found the same 40 `.safetensors`, 1,133 `.bin` and 171 `.pt` paths before and after. No existing files were removed. All new model files are in the release directory.
