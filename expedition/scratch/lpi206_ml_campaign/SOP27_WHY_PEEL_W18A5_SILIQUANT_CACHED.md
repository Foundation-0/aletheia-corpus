# W18-A5 — INCOMPLETE

A dash denotes an unmeasured condition. The experiment requires complete results for both models and three matching full-run hashes. KL is FP32-to-quantized on held-out prose; arithmetic is unrestricted-vocabulary top-1.

## FP32

| Model | Condition | KL | NLL | ΔNLL | PPL | Top-1 agreement | Correct / 142 | D_ADD | D_SUB | W_ADD | W_SUB | Mean margin | Mean abs margin shift |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| B | FP32 | 0 | 3.3990172 | 0 | 29.934664 | 1 | 140 | 0.94444444 | 1 | 1 | 1 | 2.8646089 | 0 |
| I | FP32 | — | — | — | — | — | — | — | — | — | — | — | — |

## Isolated

| Model | Condition | KL | NLL | ΔNLL | PPL | Top-1 agreement | Correct / 142 | D_ADD | D_SUB | W_ADD | W_SUB | Mean margin | Mean abs margin shift |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| B | ISO_L24_27_G3_VFP32 | 0.031137126 | 3.4215831 | 0.022565947 | 30.617848 | 0.88903394 | 139 | 0.91666667 | 1 | 1 | 1 | 2.9182224 | 0.20070161 |
| B | ISO_L24_27_GFP32_V3 | 0.026936447 | 3.4297066 | 0.030689426 | 30.867584 | 0.86814621 | 139 | 0.91666667 | 1 | 1 | 1 | 2.9151029 | 0.29130934 |
| B | ISO_L24_27_G2_VFP32 | 0.17208859 | 3.5567579 | 0.15774072 | 35.049378 | 0.75326371 | 137 | 0.86111111 | 1 | 1 | 1 | 2.4840953 | 0.47156783 |
| B | ISO_L24_27_GFP32_V2 | 0.22908557 | 3.5786016 | 0.17958441 | 35.823409 | 0.75456919 | 140 | 0.94444444 | 1 | 1 | 1 | 3.0157586 | 0.43444158 |
| I | ISO_L24_27_G3_VFP32 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ISO_L24_27_GFP32_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ISO_L24_27_G2_VFP32 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ISO_L24_27_GFP32_V2 | — | — | — | — | — | — | — | — | — | — | — | — |

## E2 3 bpw

| Model | Condition | KL | NLL | ΔNLL | PPL | Top-1 agreement | Correct / 142 | D_ADD | D_SUB | W_ADD | W_SUB | Mean margin | Mean abs margin shift |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| B | L24_27_G3_V3 | 0.045284283 | 3.4300562 | 0.031039075 | 30.878379 | 0.845953 | 136 | 0.83333333 | 1 | 1 | 1 | 2.9931535 | 0.41250749 |
| B | L24_27_G4_V2 | 0.23396087 | 3.5865994 | 0.18758227 | 36.111069 | 0.75326371 | 139 | 0.91666667 | 1 | 1 | 1 | 3.0376786 | 0.46349826 |
| B | L24_27_G2_V4 | 0.17450099 | 3.562379 | 0.16336188 | 35.246951 | 0.74543081 | 130 | 0.69444444 | 0.97142857 | 1 | 1 | 2.4947661 | 0.50757657 |
| B | L24_27_SURG_G4_24_26_V4_25_27 | 0.21805087 | 3.6187021 | 0.21968499 | 37.28914 | 0.72193211 | 138 | 0.88888889 | 1 | 1 | 1 | 3.0469915 | 0.49155466 |
| B | L24_27_INV_V4_24_26_G4_25_27 | 0.19175443 | 3.5285059 | 0.12948878 | 34.073022 | 0.75195822 | 139 | 0.91666667 | 1 | 1 | 1 | 2.6453397 | 0.52238904 |
| I | L24_27_G3_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_G4_V2 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_G2_V4 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_SURG_G4_24_26_V4_25_27 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_INV_V4_24_26_G4_25_27 | — | — | — | — | — | — | — | — | — | — | — | — |

## E2 4 bpw

| Model | Condition | KL | NLL | ΔNLL | PPL | Top-1 agreement | Correct / 142 | D_ADD | D_SUB | W_ADD | W_SUB | Mean margin | Mean abs margin shift |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| B | L24_27_G4_V4 | 0.0098272662 | 3.4089713 | 0.0099541652 | 30.234127 | 0.93472585 | 140 | 0.94444444 | 1 | 1 | 1 | 2.8308692 | 0.15923945 |
| B | L24_27_G5_V3 | 0.032065161 | 3.4337333 | 0.034716156 | 30.99213 | 0.8616188 | 139 | 0.91666667 | 1 | 1 | 1 | 2.9199052 | 0.30381486 |
| B | L24_27_G3_V5 | 0.021776453 | 3.4084916 | 0.0094744827 | 30.219628 | 0.89033943 | 139 | 0.91666667 | 1 | 1 | 1 | 3.009849 | 0.28042554 |
| I | L24_27_G4_V4 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_G5_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_G3_V5 | — | — | — | — | — | — | — | — | — | — | — | — |

## E3 3-bit

| Model | Condition | KL | NLL | ΔNLL | PPL | Top-1 agreement | Correct / 142 | D_ADD | D_SUB | W_ADD | W_SUB | Mean margin | Mean abs margin shift |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| B | RTN_MAX | 0.045774472 | 3.4038895 | 0.0048723232 | 30.080872 | 0.8694517 | 139 | 0.91666667 | 1 | 1 | 1 | 2.9750471 | 0.29395529 |
| B | FROB_MSE | 0.033276043 | 3.3868437 | -0.012173421 | 29.572466 | 0.88642298 | 139 | 0.91666667 | 1 | 1 | 1 | 2.7443989 | 0.25811461 |
| B | RAW_E_GRAM | 0.034378327 | 3.3920764 | -0.0069407542 | 29.727615 | 0.87859008 | 140 | 0.94444444 | 1 | 1 | 1 | 2.7024083 | 0.27066929 |
| B | GAIN_EGAMMA_GRAM | 0.037205961 | 3.387959 | -0.011058152 | 29.605466 | 0.87075718 | 140 | 0.94444444 | 1 | 1 | 1 | 2.760462 | 0.27371851 |
| B | ACT_EGAMMA_CAL | 0.050016671 | 3.3665804 | -0.032436794 | 28.979259 | 0.85248042 | 139 | 0.91666667 | 1 | 1 | 1 | 2.801638 | 0.15720135 |
| I | RTN_MAX | — | — | — | — | — | — | — | — | — | — | — | — |
| I | FROB_MSE | — | — | — | — | — | — | — | — | — | — | — | — |
| I | RAW_E_GRAM | — | — | — | — | — | — | — | — | — | — | — | — |
| I | GAIN_EGAMMA_GRAM | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ACT_EGAMMA_CAL | — | — | — | — | — | — | — | — | — | — | — | — |

## E3 2-bit

| Model | Condition | KL | NLL | ΔNLL | PPL | Top-1 agreement | Correct / 142 | D_ADD | D_SUB | W_ADD | W_SUB | Mean margin | Mean abs margin shift |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| B | RTN_MAX | 0.61764809 | 3.7923668 | 0.3933496 | 44.361268 | 0.5156658 | 116 | 0.5 | 0.77142857 | 1 | 1 | 2.1913945 | 0.84545315 |
| B | FROB_MSE | 0.15234912 | 3.4698079 | 0.070790789 | 32.130571 | 0.74673629 | 132 | 0.75 | 0.97142857 | 1 | 1 | 2.6411437 | 0.44745425 |
| B | RAW_E_GRAM | 0.15234912 | 3.4698079 | 0.070790789 | 32.130571 | 0.74673629 | 132 | 0.75 | 0.97142857 | 1 | 1 | 2.6411437 | 0.44745425 |
| B | GAIN_EGAMMA_GRAM | — | — | — | — | — | — | — | — | — | — | — | — |
| B | ACT_EGAMMA_CAL | — | — | — | — | — | — | — | — | — | — | — | — |
| I | RTN_MAX | — | — | — | — | — | — | — | — | — | — | — | — |
| I | FROB_MSE | — | — | — | — | — | — | — | — | — | — | — | — |
| I | RAW_E_GRAM | — | — | — | — | — | — | — | — | — | — | — | — |
| I | GAIN_EGAMMA_GRAM | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ACT_EGAMMA_CAL | — | — | — | — | — | — | — | — | — | — | — | — |

## Cache and clip selections

- B cache: {"cache_from_23": {"arithmetic_hidden_max_abs_diff": 0.0, "arithmetic_logits_max_abs_diff": 0.0, "prose_hidden_max_abs_diff": 0.0, "prose_logits_max_abs_diff": 0.0}, "cache_from_26": {"arithmetic_hidden_max_abs_diff": 0.0, "arithmetic_logits_max_abs_diff": 0.0, "prose_hidden_max_abs_diff": 0.0, "prose_logits_max_abs_diff": 0.0}}
- B 3-bit mean α and disagreement counts: {"difference_count": {"ACT_EGAMMA_CAL_vs_FROB_MSE": 57, "ACT_EGAMMA_CAL_vs_RAW_E_GRAM": 53, "GAIN_EGAMMA_GRAM_vs_FROB_MSE": 20, "GAIN_EGAMMA_GRAM_vs_RAW_E_GRAM": 20}, "mean_alpha": {"ACT_EGAMMA_CAL": 0.7528571428571429, "FROB_MSE": 0.8, "GAIN_EGAMMA_GRAM": 0.79, "RAW_E_GRAM": 0.7885714285714286, "RTN_MAX": 1.0}}
- B 2-bit mean α and disagreement counts: {"difference_count": {"ACT_EGAMMA_CAL_vs_FROB_MSE": 7, "ACT_EGAMMA_CAL_vs_RAW_E_GRAM": 7, "GAIN_EGAMMA_GRAM_vs_FROB_MSE": 0, "GAIN_EGAMMA_GRAM_vs_RAW_E_GRAM": 0}, "mean_alpha": {"ACT_EGAMMA_CAL": 0.6564285714285715, "FROB_MSE": 0.65, "GAIN_EGAMMA_GRAM": 0.65, "RAW_E_GRAM": 0.65, "RTN_MAX": 1.0}}
- I cache: {}
- I 3-bit mean α and disagreement counts: not measured
- I 2-bit mean α and disagreement counts: not measured

## Why-peel

For W_down[SiLU(g) ⊙ v], a small gate perturbation contributes W_down[(SiLU′(g) ⊙ δg) ⊙ v]; a value perturbation contributes W_down[SiLU(g) ⊙ δv]. Their directions and magnitudes depend on inputs, weights and correlations, so these expressions do not establish which branch is more sensitive.

Prose KL averages distribution changes across held-out tokens. Arithmetic accuracy counts changes of the winning token and can flip on small-margin prompts. Rankings can differ, but a double dissociation and its mechanism require the missing controls and cannot be inferred from these formulas.

The EΓ Gram weights output directions by embedding and final normalization gains, whereas Frobenius weights weight errors uniformly. EΓ is a proxy, not exact KL: RMS normalization has an input-dependent Jacobian and KL has a probability-dependent softmax metric. Channelwise activation RMS also omits cross-channel covariance. Held-out measurements are needed to choose between objectives. The limited prose and arithmetic samples do not justify a universal mechanism or compression claim.

In the measured Base 2-bit isolated controls, gate-only had KL 0.172089 and 137/142 correct; value-only had KL 0.229086 and 140/142. At 3 bits the corresponding KLs were 0.031137 and 0.026936, with both 139/142. The ranking depends on bit width and metric; these measurements do not establish a universal branch mechanism.

For Base 3-bpw E2, G3/V3, G4/V2 and G2/V4 yielded KL 0.045284, 0.233961 and 0.174501, and arithmetic 136, 139 and 130 correct. At 4 bpw, uniform G4/V4 had the lowest KL of the three tested allocations. These are sample-specific tradeoffs, with no Instruct replication.

For Base 3-bit E3, Frobenius KL was 0.033276 versus EΓ 0.037206 and RTN 0.045774; arithmetic was 139, 140 and 139 respectively. EΓ and Frobenius selected different α in 20 of 70 blocks. The held-out KL does not support an EΓ improvement over Frobenius in this sample, though one more arithmetic item was correct. At 2 bits their selected α values were identical in all 70 blocks, but the EΓ evaluation had not completed at timeout.

The first guarded run hit its 360-second timeout during Base 2-bit E3; it is incomplete and never loaded Instruct. Three full-output hashes are unavailable.

## T1–T4 false-bedrock sieve

| T1 proposition | T2 variation | T3 discriminator | T4 verdict |
|---|---|---|---|
| B: branch sensitivity at 3 bits | Gate-only vs value-only | KL and correct | MEASURED: gate/value KL 0.031137126/0.026936447, correct 139/139 |
| B: branch sensitivity at 2 bits | Gate-only vs value-only | KL and correct | MEASURED: gate/value KL 0.17208859/0.22908557, correct 137/140 |
| B: L24_27_G4_V2 reduces KL | L24_27_G3_V3 | Strict held-out KL | NOT SUPPORTED in sample |
| B: L24_27_G2_V4 reduces KL | L24_27_G3_V3 | Strict held-out KL | NOT SUPPORTED in sample |
| B: L24_27_SURG_G4_24_26_V4_25_27 reduces KL | L24_27_G3_V3 | Strict held-out KL | NOT SUPPORTED in sample |
| B: L24_27_INV_V4_24_26_G4_25_27 reduces KL | L24_27_G3_V3 | Strict held-out KL | NOT SUPPORTED in sample |
| B: L24_27_G5_V3 reduces KL | L24_27_G4_V4 | Strict held-out KL | NOT SUPPORTED in sample |
| B: L24_27_G3_V5 reduces KL | L24_27_G4_V4 | Strict held-out KL | NOT SUPPORTED in sample |
| B: 3-bit FROB_MSE reduces KL | RTN_MAX | Strict held-out KL | SUPPORTED in sample |
| B: 3-bit RAW_E_GRAM reduces KL | RTN_MAX | Strict held-out KL | SUPPORTED in sample |
| B: 3-bit RAW_E_GRAM reduces KL | FROB_MSE | Strict held-out KL | NOT SUPPORTED in sample |
| B: 3-bit GAIN_EGAMMA_GRAM reduces KL | RTN_MAX | Strict held-out KL | SUPPORTED in sample |
| B: 3-bit GAIN_EGAMMA_GRAM reduces KL | FROB_MSE | Strict held-out KL | NOT SUPPORTED in sample |
| B: 3-bit ACT_EGAMMA_CAL reduces KL | RTN_MAX | Strict held-out KL | NOT SUPPORTED in sample |
| B: 3-bit ACT_EGAMMA_CAL reduces KL | FROB_MSE | Strict held-out KL | NOT SUPPORTED in sample |
| B: 2-bit FROB_MSE reduces KL | RTN_MAX | Strict held-out KL | SUPPORTED in sample |
| B: 2-bit RAW_E_GRAM reduces KL | RTN_MAX | Strict held-out KL | SUPPORTED in sample |
| B: 2-bit RAW_E_GRAM reduces KL | FROB_MSE | Strict held-out KL | NOT SUPPORTED in sample |
| B: 2-bit GAIN_EGAMMA_GRAM reduces KL | RTN_MAX | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| B: 2-bit GAIN_EGAMMA_GRAM reduces KL | FROB_MSE | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| B: 2-bit ACT_EGAMMA_CAL reduces KL | RTN_MAX | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| B: 2-bit ACT_EGAMMA_CAL reduces KL | FROB_MSE | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: branch sensitivity at 3 bits | Gate-only vs value-only | KL and correct | OPEN_BOUNDARY — missing control |
| I: branch sensitivity at 2 bits | Gate-only vs value-only | KL and correct | OPEN_BOUNDARY — missing control |
| I: L24_27_G4_V2 reduces KL | L24_27_G3_V3 | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: L24_27_G2_V4 reduces KL | L24_27_G3_V3 | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: L24_27_SURG_G4_24_26_V4_25_27 reduces KL | L24_27_G3_V3 | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: L24_27_INV_V4_24_26_G4_25_27 reduces KL | L24_27_G3_V3 | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: L24_27_G5_V3 reduces KL | L24_27_G4_V4 | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: L24_27_G3_V5 reduces KL | L24_27_G4_V4 | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 3-bit FROB_MSE reduces KL | RTN_MAX | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 3-bit RAW_E_GRAM reduces KL | RTN_MAX | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 3-bit RAW_E_GRAM reduces KL | FROB_MSE | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 3-bit GAIN_EGAMMA_GRAM reduces KL | RTN_MAX | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 3-bit GAIN_EGAMMA_GRAM reduces KL | FROB_MSE | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 3-bit ACT_EGAMMA_CAL reduces KL | RTN_MAX | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 3-bit ACT_EGAMMA_CAL reduces KL | FROB_MSE | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 2-bit FROB_MSE reduces KL | RTN_MAX | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 2-bit RAW_E_GRAM reduces KL | RTN_MAX | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 2-bit RAW_E_GRAM reduces KL | FROB_MSE | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 2-bit GAIN_EGAMMA_GRAM reduces KL | RTN_MAX | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 2-bit GAIN_EGAMMA_GRAM reduces KL | FROB_MSE | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 2-bit ACT_EGAMMA_CAL reduces KL | RTN_MAX | Strict held-out KL | OPEN_BOUNDARY — missing condition |
| I: 2-bit ACT_EGAMMA_CAL reduces KL | FROB_MSE | Strict held-out KL | OPEN_BOUNDARY — missing condition |

Bare asserts: 0. Checkpointed results and hashes of incomplete runs cannot prove R4 parity.

Run 1 (`-I -B`) and run 3 (`-I -B -W error`) each timed out at 360 seconds and have identical **incomplete** checkpoint SHA-256 `f21ddfc7035a0041c3a5a7d35df7ec324caa8a6e2b5298728a0f824ba50a0a8d`. Run 2 (`-I -O -B`) was stopped early before its 360-second limit because the execution window was ending. No complete three-run hashes exist.
