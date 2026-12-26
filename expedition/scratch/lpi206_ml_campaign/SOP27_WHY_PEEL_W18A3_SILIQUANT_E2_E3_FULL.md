# W18-A3 — INCOMPLETE

The full study, Instruct measurements, E3, and full 3× R4 parity are not established. The first run reached the fifth Base allocation before the 360-second guard stopped it. A second run checkpoints completed evaluations; dashes mean unmeasured. The JSON status is authoritative. Values are unreplicated.

KL is FP32-to-quantized nats on masked next-token positions; arithmetic is unrestricted-vocabulary top-1 on 142 prompts. Margin is the correct-token logit minus the largest rival. Each allocation changes both bit widths at once, so its KL ratio is an allocation comparison, not an isolated branch sensitivity ratio.

## E2

| Model | Condition | KL | NLL | ΔNLL | PPL | Agreement | Correct / 142 | D_ADD | D_SUB | W_ADD | W_SUB | Mean margin | Mean absolute margin shift |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| B | FP32 | 0 | 3.3990171515020946 | 0 | 29.934664344462103 | 1 | 140 | 0.9444444444444444 | 1 | 1 | 1 | 2.8646089124007963 | 0 |
| B | L24_27_G3_V3 | 0.04528428303385476 | 3.4300562265631185 | 0.03103907506102388 | 30.878378885987527 | 0.8459530026109661 | 136 | 0.8333333333333334 | 1 | 1 | 1 | 2.9931531825535735 | 0.4125071109180719 |
| B | L24_27_G4_V2 | 0.23396087000933713 | 3.5865994259767056 | 0.18758227447461095 | 36.11106853552909 | 0.7532637075718016 | 139 | 0.9166666666666666 | 1 | 1 | 1 | 3.0376780603972957 | 0.4634982229958118 |
| B | L24_27_G2_V4 | 0.17450098824445254 | 3.5623790296674467 | 0.16336187816535208 | 35.246951021292816 | 0.7454308093994778 | 130 | 0.6944444444444444 | 0.9714285714285714 | 1 | 1 | 2.494765671206192 | 0.5075765663469342 |
| B | L24_27_SURG_G4_24_26_V4_25_27 | 0.21805086550811825 | 3.618702141529424 | 0.21968499002732944 | 37.28914037616827 | 0.7219321148825065 | 138 | 0.8888888888888888 | 1 | 1 | 1 | 3.0469910930579815 | 0.491554770671146 |
| B | L24_27_INV_V4_24_26_G4_25_27 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | L24_27_G4_V4 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | L24_27_G5_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | L24_27_G3_V5 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | MID4_G3_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | MID4_G4_V2 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | MID4_G2_V4 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | ALL_G3_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | ALL_G4_V2 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | ALL_G2_V4 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | ALL_G4_V4 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | ALL_G5_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | ALL_G3_V5 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | ALL_D4_G4_V4 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | ALL_D4_G5_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| B | ALL_D4_G3_V5 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | FP32 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_G3_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_G4_V2 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_G2_V4 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_SURG_G4_24_26_V4_25_27 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_INV_V4_24_26_G4_25_27 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_G4_V4 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_G5_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | L24_27_G3_V5 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | MID4_G3_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | MID4_G4_V2 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | MID4_G2_V4 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ALL_G3_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ALL_G4_V2 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ALL_G2_V4 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ALL_G4_V4 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ALL_G5_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ALL_G3_V5 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ALL_D4_G4_V4 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ALL_D4_G5_V3 | — | — | — | — | — | — | — | — | — | — | — | — |
| I | ALL_D4_G3_V5 | — | — | — | — | — | — | — | — | — | — | — | — |

## E3

| Model | Bits | Objective | KL | NLL | ΔNLL | PPL | Agreement | Correct / 142 | D_ADD | D_SUB | W_ADD | W_SUB | Mean margin | Mean absolute margin shift |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| B | 3 | RTN_MAX | — | — | — | — | — | — | — | — | — | — | — | — |
| B | 3 | FROB_MSE | — | — | — | — | — | — | — | — | — | — | — | — |
| B | 3 | RAW_E_GRAM | — | — | — | — | — | — | — | — | — | — | — | — |
| B | 3 | GAIN_EGAMMA_GRAM | — | — | — | — | — | — | — | — | — | — | — | — |
| B | 3 | ACT_EGAMMA_CAL | — | — | — | — | — | — | — | — | — | — | — | — |
| B | 2 | RTN_MAX | — | — | — | — | — | — | — | — | — | — | — | — |
| B | 2 | FROB_MSE | — | — | — | — | — | — | — | — | — | — | — | — |
| B | 2 | RAW_E_GRAM | — | — | — | — | — | — | — | — | — | — | — | — |
| B | 2 | GAIN_EGAMMA_GRAM | — | — | — | — | — | — | — | — | — | — | — | — |
| B | 2 | ACT_EGAMMA_CAL | — | — | — | — | — | — | — | — | — | — | — | — |
| I | 3 | RTN_MAX | — | — | — | — | — | — | — | — | — | — | — | — |
| I | 3 | FROB_MSE | — | — | — | — | — | — | — | — | — | — | — | — |
| I | 3 | RAW_E_GRAM | — | — | — | — | — | — | — | — | — | — | — | — |
| I | 3 | GAIN_EGAMMA_GRAM | — | — | — | — | — | — | — | — | — | — | — | — |
| I | 3 | ACT_EGAMMA_CAL | — | — | — | — | — | — | — | — | — | — | — | — |
| I | 2 | RTN_MAX | — | — | — | — | — | — | — | — | — | — | — | — |
| I | 2 | FROB_MSE | — | — | — | — | — | — | — | — | — | — | — | — |
| I | 2 | RAW_E_GRAM | — | — | — | — | — | — | — | — | — | — | — | — |
| I | 2 | GAIN_EGAMMA_GRAM | — | — | — | — | — | — | — | — | — | — | — | — |
| I | 2 | ACT_EGAMMA_CAL | — | — | — | — | — | — | — | — | — | — | — | — |

## T1–T4 false-bedrock sieve

T4 uses held-out KL; a tie fails the strict improvement criterion. The other metrics are shown above.

| T1 proposition | T2 variation | T3 discriminator | T4 verdict |
|---|---|---|---|
| B L24_27_G4_V2 improves held-out KL | L24_27_G3_V3 uniform | KL comparison | FALSE_BEDROCK_SUSPECT |
| B L24_27_G2_V4 improves held-out KL | L24_27_G3_V3 uniform | KL comparison | FALSE_BEDROCK_SUSPECT |
| B L24_27_SURG_G4_24_26_V4_25_27 improves held-out KL | L24_27_G3_V3 uniform | KL comparison | FALSE_BEDROCK_SUSPECT |
| B L24_27_INV_V4_24_26_G4_25_27 improves held-out KL | L24_27_G3_V3 uniform | KL comparison | OPEN_BOUNDARY |
| B L24_27_G5_V3 improves held-out KL | L24_27_G4_V4 uniform | KL comparison | OPEN_BOUNDARY |
| B L24_27_G3_V5 improves held-out KL | L24_27_G4_V4 uniform | KL comparison | OPEN_BOUNDARY |
| B MID4_G4_V2 improves held-out KL | MID4_G3_V3 uniform | KL comparison | OPEN_BOUNDARY |
| B MID4_G2_V4 improves held-out KL | MID4_G3_V3 uniform | KL comparison | OPEN_BOUNDARY |
| B ALL_G4_V2 improves held-out KL | ALL_G3_V3 uniform | KL comparison | OPEN_BOUNDARY |
| B ALL_G2_V4 improves held-out KL | ALL_G3_V3 uniform | KL comparison | OPEN_BOUNDARY |
| B ALL_G5_V3 improves held-out KL | ALL_G4_V4 uniform | KL comparison | OPEN_BOUNDARY |
| B ALL_G3_V5 improves held-out KL | ALL_G4_V4 uniform | KL comparison | OPEN_BOUNDARY |
| B ALL_D4_G5_V3 improves held-out KL | ALL_D4_G4_V4 uniform | KL comparison | OPEN_BOUNDARY |
| B ALL_D4_G3_V5 improves held-out KL | ALL_D4_G4_V4 uniform | KL comparison | OPEN_BOUNDARY |
| I L24_27_G4_V2 improves held-out KL | L24_27_G3_V3 uniform | KL comparison | OPEN_BOUNDARY |
| I L24_27_G2_V4 improves held-out KL | L24_27_G3_V3 uniform | KL comparison | OPEN_BOUNDARY |
| I L24_27_SURG_G4_24_26_V4_25_27 improves held-out KL | L24_27_G3_V3 uniform | KL comparison | OPEN_BOUNDARY |
| I L24_27_INV_V4_24_26_G4_25_27 improves held-out KL | L24_27_G3_V3 uniform | KL comparison | OPEN_BOUNDARY |
| I L24_27_G5_V3 improves held-out KL | L24_27_G4_V4 uniform | KL comparison | OPEN_BOUNDARY |
| I L24_27_G3_V5 improves held-out KL | L24_27_G4_V4 uniform | KL comparison | OPEN_BOUNDARY |
| I MID4_G4_V2 improves held-out KL | MID4_G3_V3 uniform | KL comparison | OPEN_BOUNDARY |
| I MID4_G2_V4 improves held-out KL | MID4_G3_V3 uniform | KL comparison | OPEN_BOUNDARY |
| I ALL_G4_V2 improves held-out KL | ALL_G3_V3 uniform | KL comparison | OPEN_BOUNDARY |
| I ALL_G2_V4 improves held-out KL | ALL_G3_V3 uniform | KL comparison | OPEN_BOUNDARY |
| I ALL_G5_V3 improves held-out KL | ALL_G4_V4 uniform | KL comparison | OPEN_BOUNDARY |
| I ALL_G3_V5 improves held-out KL | ALL_G4_V4 uniform | KL comparison | OPEN_BOUNDARY |
| I ALL_D4_G5_V3 improves held-out KL | ALL_D4_G4_V4 uniform | KL comparison | OPEN_BOUNDARY |
| I ALL_D4_G3_V5 improves held-out KL | ALL_D4_G4_V4 uniform | KL comparison | OPEN_BOUNDARY |
| B 3-bit FROB_MSE improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| B 3-bit RAW_E_GRAM improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| B 3-bit GAIN_EGAMMA_GRAM improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| B 3-bit ACT_EGAMMA_CAL improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| B 2-bit FROB_MSE improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| B 2-bit RAW_E_GRAM improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| B 2-bit GAIN_EGAMMA_GRAM improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| B 2-bit ACT_EGAMMA_CAL improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| I 3-bit FROB_MSE improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| I 3-bit RAW_E_GRAM improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| I 3-bit GAIN_EGAMMA_GRAM improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| I 3-bit ACT_EGAMMA_CAL improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| I 2-bit FROB_MSE improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| I 2-bit RAW_E_GRAM improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| I 2-bit GAIN_EGAMMA_GRAM improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |
| I 2-bit ACT_EGAMMA_CAL improves KL | RTN_MAX | KL comparison | OPEN_BOUNDARY |

Base late allocation KL ratio (G2/V4 divided by G4/V2): 0.7458554425681884. This compares coupled allocations, not independent gate and value perturbations.

The full Gram objectives are surrogates, not direct KL objectives. Clip choices are absorbed in group scale and real offset. Equal budgets have equal metadata counts, not equal numerical scale and offset values. Full-run parity across the three interpreter modes has not been verified.
