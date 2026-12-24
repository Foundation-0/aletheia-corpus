# W18-A4 — INCOMPLETE

No isolated, E2, or E3 result was obtained. The single guarded -I -B run failed because the maximum full-vocabulary logit difference across the 142 unpadded-versus-padded FP32 arithmetic comparisons was 0.00009632110595703125, exceeding the required strict 1e-5 bound. The Base FP32 full prose and arithmetic forward batches took 56.526 s, excluding scoring, quantization and clipping; that measurement does not support a 180 s full two-model schedule. No complete 3× R4 run or equality of output hashes is established. Timings are not stored in the results JSON.

The script reuses W18-A3 inputs and quantizer. Its AST has zero bare asserts. The check compared all 142 prompts; each unbatched forward used its unpadded input. The FP32 outputs agree exactly with W18-A3's reported Base baseline. The cached FP32 h_23 and h_26 paths both had max absolute hidden-state and full projected logit differences of zero for Base prose and arithmetic. Neither Instruct nor quantized paths have been validated.

Values below are empirical, not general claims. Dashes are unmeasured. KL is held-out FP32-to-quantized nats; arithmetic uses unrestricted-vocabulary top-1.

## Isolated branches

| Model | Condition | KL | NLL | PPL | Top-1 agreement | Correct / 142 | Mean margin | Mean absolute margin shift |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| B | ISO_L24_27_G3_VFP32 | — | — | — | — | — | — | — |
| B | ISO_L24_27_GFP32_V3 | — | — | — | — | — | — | — |
| B | ISO_L24_27_G2_VFP32 | — | — | — | — | — | — | — |
| B | ISO_L24_27_GFP32_V2 | — | — | — | — | — | — | — |
| I | ISO_L24_27_G3_VFP32 | — | — | — | — | — | — | — |
| I | ISO_L24_27_GFP32_V3 | — | — | — | — | — | — | — |
| I | ISO_L24_27_G2_VFP32 | — | — | — | — | — | — | — |
| I | ISO_L24_27_GFP32_V2 | — | — | — | — | — | — | — |

## E2

| Model | Condition | KL | NLL | PPL | Top-1 agreement | Correct / 142 | Mean margin | Mean absolute margin shift |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| B | FP32 | 0 | 3.3990171515020946 | 29.934664344462103 | 1 | 140 | 2.8646089124007963 | 0 |
| B | L24_27_G3_V3 | — | — | — | — | — | — | — |
| B | L24_27_G4_V2 | — | — | — | — | — | — | — |
| B | L24_27_G2_V4 | — | — | — | — | — | — | — |
| B | L24_27_SURG_G4_24_26_V4_25_27 | — | — | — | — | — | — | — |
| B | L24_27_INV_V4_24_26_G4_25_27 | — | — | — | — | — | — | — |
| B | L24_27_G4_V4 | — | — | — | — | — | — | — |
| B | L24_27_G5_V3 | — | — | — | — | — | — | — |
| B | L24_27_G3_V5 | — | — | — | — | — | — | — |
| B | MID4_G3_V3 | — | — | — | — | — | — | — |
| B | MID4_G4_V2 | — | — | — | — | — | — | — |
| B | MID4_G2_V4 | — | — | — | — | — | — | — |
| B | ALL_G3_V3 | — | — | — | — | — | — | — |
| B | ALL_G4_V2 | — | — | — | — | — | — | — |
| B | ALL_G2_V4 | — | — | — | — | — | — | — |
| B | ALL_G4_V4 | — | — | — | — | — | — | — |
| B | ALL_G5_V3 | — | — | — | — | — | — | — |
| B | ALL_G3_V5 | — | — | — | — | — | — | — |
| B | ALL_D4_G4_V4 | — | — | — | — | — | — | — |
| B | ALL_D4_G5_V3 | — | — | — | — | — | — | — |
| B | ALL_D4_G3_V5 | — | — | — | — | — | — | — |
| I | FP32 | — | — | — | — | — | — | — |
| I | L24_27_G3_V3 | — | — | — | — | — | — | — |
| I | L24_27_G4_V2 | — | — | — | — | — | — | — |
| I | L24_27_G2_V4 | — | — | — | — | — | — | — |
| I | L24_27_SURG_G4_24_26_V4_25_27 | — | — | — | — | — | — | — |
| I | L24_27_INV_V4_24_26_G4_25_27 | — | — | — | — | — | — | — |
| I | L24_27_G4_V4 | — | — | — | — | — | — | — |
| I | L24_27_G5_V3 | — | — | — | — | — | — | — |
| I | L24_27_G3_V5 | — | — | — | — | — | — | — |
| I | MID4_G3_V3 | — | — | — | — | — | — | — |
| I | MID4_G4_V2 | — | — | — | — | — | — | — |
| I | MID4_G2_V4 | — | — | — | — | — | — | — |
| I | ALL_G3_V3 | — | — | — | — | — | — | — |
| I | ALL_G4_V2 | — | — | — | — | — | — | — |
| I | ALL_G2_V4 | — | — | — | — | — | — | — |
| I | ALL_G4_V4 | — | — | — | — | — | — | — |
| I | ALL_G5_V3 | — | — | — | — | — | — | — |
| I | ALL_G3_V5 | — | — | — | — | — | — | — |
| I | ALL_D4_G4_V4 | — | — | — | — | — | — | — |
| I | ALL_D4_G5_V3 | — | — | — | — | — | — | — |
| I | ALL_D4_G3_V5 | — | — | — | — | — | — | — |

## E3

| Model | Condition | KL | NLL | PPL | Top-1 agreement | Correct / 142 | Mean margin | Mean absolute margin shift |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| B | 3-bit RTN_MAX | — | — | — | — | — | — | — |
| B | 3-bit FROB_MSE | — | — | — | — | — | — | — |
| B | 3-bit RAW_E_GRAM | — | — | — | — | — | — | — |
| B | 3-bit GAIN_EGAMMA_GRAM | — | — | — | — | — | — | — |
| B | 3-bit ACT_EGAMMA_CAL | — | — | — | — | — | — | — |
| B | 2-bit RTN_MAX | — | — | — | — | — | — | — |
| B | 2-bit FROB_MSE | — | — | — | — | — | — | — |
| B | 2-bit RAW_E_GRAM | — | — | — | — | — | — | — |
| B | 2-bit GAIN_EGAMMA_GRAM | — | — | — | — | — | — | — |
| B | 2-bit ACT_EGAMMA_CAL | — | — | — | — | — | — | — |
| I | 3-bit RTN_MAX | — | — | — | — | — | — | — |
| I | 3-bit FROB_MSE | — | — | — | — | — | — | — |
| I | 3-bit RAW_E_GRAM | — | — | — | — | — | — | — |
| I | 3-bit GAIN_EGAMMA_GRAM | — | — | — | — | — | — | — |
| I | 3-bit ACT_EGAMMA_CAL | — | — | — | — | — | — | — |
| I | 2-bit RTN_MAX | — | — | — | — | — | — | — |
| I | 2-bit FROB_MSE | — | — | — | — | — | — | — |
| I | 2-bit RAW_E_GRAM | — | — | — | — | — | — | — |
| I | 2-bit GAIN_EGAMMA_GRAM | — | — | — | — | — | — | — |
| I | 2-bit ACT_EGAMMA_CAL | — | — | — | — | — | — | — |

No block clipping selection, disagreement count, panel accuracy for quantized conditions, Instruct metric, or W18-A4 double-dissociation replication was measured.

## T1–T4 false-bedrock sieve

Law-4 scope: local empirical anchor only; no novelty claim. All W18-A4 quantitative comparisons below are OPEN_BOUNDARY because required observations are missing.

| T1 proposition | T2 variation | T3 discriminator | T4 verdict |
|---|---|---|---|
| B: one branch is more sensitive at 3 bits | Gate-only vs value-only, L24–27 | Held-out KL and arithmetic accuracy | OPEN_BOUNDARY |
| B: one branch is more sensitive at 2 bits | Gate-only vs value-only, L24–27 | Held-out KL and arithmetic accuracy | OPEN_BOUNDARY |
| B: L24_27_G4_V2 improves held-out KL | L24_27_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| B: L24_27_G2_V4 improves held-out KL | L24_27_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| B: L24_27_SURG_G4_24_26_V4_25_27 improves held-out KL | L24_27_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| B: L24_27_INV_V4_24_26_G4_25_27 improves held-out KL | L24_27_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| B: L24_27_G5_V3 improves held-out KL | L24_27_G4_V4 | Strict KL improvement | OPEN_BOUNDARY |
| B: L24_27_G3_V5 improves held-out KL | L24_27_G4_V4 | Strict KL improvement | OPEN_BOUNDARY |
| B: MID4_G4_V2 improves held-out KL | MID4_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| B: MID4_G2_V4 improves held-out KL | MID4_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| B: ALL_G4_V2 improves held-out KL | ALL_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| B: ALL_G2_V4 improves held-out KL | ALL_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| B: ALL_G5_V3 improves held-out KL | ALL_G4_V4 | Strict KL improvement | OPEN_BOUNDARY |
| B: ALL_G3_V5 improves held-out KL | ALL_G4_V4 | Strict KL improvement | OPEN_BOUNDARY |
| B: ALL_D4_G5_V3 improves held-out KL | ALL_D4_G4_V4 | Strict KL improvement | OPEN_BOUNDARY |
| B: ALL_D4_G3_V5 improves held-out KL | ALL_D4_G4_V4 | Strict KL improvement | OPEN_BOUNDARY |
| B: 3-bit FROB_MSE improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| B: 3-bit RAW_E_GRAM improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| B: 3-bit GAIN_EGAMMA_GRAM improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| B: 3-bit ACT_EGAMMA_CAL improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| B: 2-bit FROB_MSE improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| B: 2-bit RAW_E_GRAM improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| B: 2-bit GAIN_EGAMMA_GRAM improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| B: 2-bit ACT_EGAMMA_CAL improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| I: one branch is more sensitive at 3 bits | Gate-only vs value-only, L24–27 | Held-out KL and arithmetic accuracy | OPEN_BOUNDARY |
| I: one branch is more sensitive at 2 bits | Gate-only vs value-only, L24–27 | Held-out KL and arithmetic accuracy | OPEN_BOUNDARY |
| I: L24_27_G4_V2 improves held-out KL | L24_27_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| I: L24_27_G2_V4 improves held-out KL | L24_27_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| I: L24_27_SURG_G4_24_26_V4_25_27 improves held-out KL | L24_27_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| I: L24_27_INV_V4_24_26_G4_25_27 improves held-out KL | L24_27_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| I: L24_27_G5_V3 improves held-out KL | L24_27_G4_V4 | Strict KL improvement | OPEN_BOUNDARY |
| I: L24_27_G3_V5 improves held-out KL | L24_27_G4_V4 | Strict KL improvement | OPEN_BOUNDARY |
| I: MID4_G4_V2 improves held-out KL | MID4_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| I: MID4_G2_V4 improves held-out KL | MID4_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| I: ALL_G4_V2 improves held-out KL | ALL_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| I: ALL_G2_V4 improves held-out KL | ALL_G3_V3 | Strict KL improvement | OPEN_BOUNDARY |
| I: ALL_G5_V3 improves held-out KL | ALL_G4_V4 | Strict KL improvement | OPEN_BOUNDARY |
| I: ALL_G3_V5 improves held-out KL | ALL_G4_V4 | Strict KL improvement | OPEN_BOUNDARY |
| I: ALL_D4_G5_V3 improves held-out KL | ALL_D4_G4_V4 | Strict KL improvement | OPEN_BOUNDARY |
| I: ALL_D4_G3_V5 improves held-out KL | ALL_D4_G4_V4 | Strict KL improvement | OPEN_BOUNDARY |
| I: 3-bit FROB_MSE improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| I: 3-bit RAW_E_GRAM improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| I: 3-bit GAIN_EGAMMA_GRAM improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| I: 3-bit ACT_EGAMMA_CAL improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| I: 2-bit FROB_MSE improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| I: 2-bit RAW_E_GRAM improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| I: 2-bit GAIN_EGAMMA_GRAM improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |
| I: 2-bit ACT_EGAMMA_CAL improves held-out KL | RTN_MAX | Strict KL improvement | OPEN_BOUNDARY |

## Why-peel: scope of the earlier observation

W18-A3 reported Base late-layer G4/V2 arithmetic 139/142 and KL 0.23396087000933713; G2/V4 was 130/142 and KL 0.17450098824445254. Why can those rankings differ? KL averages full-vocabulary distribution changes over prose positions, whereas arithmetic accuracy counts discrete argmax outcomes on a separate prompt panel. Why might allocations affect those quantities differently? Branches and input distributions can produce different logit perturbations; coupled-allocation measurements cannot establish which branch or mechanism caused the pattern. Why stop there? W18-A4 isolated-branch, Instruct, and 4-bpw results are missing, so replication and mechanism remain OPEN_BOUNDARY.
