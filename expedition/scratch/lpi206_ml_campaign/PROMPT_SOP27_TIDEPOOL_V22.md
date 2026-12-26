# LPI-239 Tidepool v2.2 Controlled Pilot: Mandatory SOP-25 x SOP-27 Expectation-Mismatch Inversion & False-Bedrock Sieve (T1-T4)

## Style & Hygiene Rules
- **ZERO em dashes (`—`)** anywhere!
- Strictly read-only diagnosis + lightweight exact Python accounting (do NOT compile or run heavy benchmarks or take `heavy_model_loader.lock`).
- Do NOT touch `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/` or `[REDACTED_SECRET:private_org_ref]/`.

## Inputs to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W22_LPI239_TIDEPOOL_V22_PILOT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_TIDEPOOL_V21_PILOT.md`
3. `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v22_pilot/STAGE3B_TIDEPOOL_RECEIPT_S23901_V22_PILOT.json`
4. Relevant v2.2 edits in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/`.

## Exact SOP-25 x SOP-27 Peel Questions (Apply T1, T2, T3, T4 Rigorously!)
Tidepool v2.2 improved `G1` (`0.903 ms`, `1.0387x` AR speed), `G3` (`PR 15.51 -> 23.04`), and `G5` (`cert2 10 -> 95`, `speed 0.999x -> 1.0159x`, `0` flips), YET triggered THREE sharp expectation mismatches:
1. **Mismatch 1 (`G2` Invariance):** Despite implementing Fixes #1-#3 from v2.1's peel (which predicted up to `-2.31` BPB recovery), the `Tidepool - AR` gap barely moved (`2.318 -> 2.268`, only `-0.05` BPB)! WHY?! Peel through T1 (bug/wiring/grad/init/masking-of-context-features), T2 (metric/architecture/basis mismatch), T3 (dual/factorization flip: **how is `G2` BPB actually computed for masked diffusion vs AR in the harness? Are adjacent context bytes masked at eval time? Is `G2` asking a 1-step simultaneous masked predictor to beat an autoregressive chain-rule predictor on conditional entropy $H(X_i \mid X_{\text{unmasked}})$ vs $H(X_i \mid X_{<i})$?!**), and **T4**: either produce an **EXACT information-theoretic / quantitative certificate** proving what part of the `2.268` BPB gap is true bedrock under simultaneous masking vs what part is still `T1/T2` prototype/representation debt, OR tag `FALSE_BEDROCK_SUSPECT` and identify the exact missing operator!
2. **Mismatch 2 (`G4` Slight Regression):** Why did `KL` move from `0.000258` (v2.1 PASS) to `0.005753` (v2.2 FAIL vs `<0.004727`) while `W4` delta BPB is only `+0.000315`? Pinpoint the exact C++ quantization sensitivity line!
3. **Mismatch 3 (`G5` Ceiling `1.0159x`):** With `cert2` up `9.5x` (`10 -> 95`) and `early cert 579/579`, why did wall-clock speedup only rise from `0.999x` to `1.0159x`? Compute the exact millisecond budget (fixed common-mode overhead vs remaining cert cost vs saved scan cost) to see the true hard upper bound on `G5` speedup under the current loop!
4. **Also check `LPI-255` Bare Crossover Connection (`Stage A -> B`, Law 5, 0 smuggling):** Does a two-regime local-vs-global crossover (`O_loc` short-range byte dependency vs `O_glob` long-range spherical diffusion) apply rigorously here (e.g., exact multi-step / block-semi-AR / iterative unmasking schedule vs single-shot)? Recommend the exact decisive next move for `v2.3` (or honest gate redesign if `G2` compares apples-to-oranges `1-shot` masked NLL vs chain-rule AR NLL!).

## Required Outputs (ZERO em dashes!)
1. Full peel report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_TIDEPOOL_V22_PILOT.md`
2. Compact receipt (`<=12L`, `0` em dashes): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_SOP27_TIDEPOOL_V22.md`
