# LPI-239 Tidepool v2.1 Controlled Pilot: Mandatory SOP-25 x SOP-27 Recursive Why-Peel & False-Bedrock Sieve (T1-T4)

## Style & Hygiene Rules
- **ZERO em dashes (`—`)** anywhere in your markdown output! Use colons, semicolons, parentheses, or commas.
- Pure read-and-diagnose pass (do NOT run heavy C++ training benchmarks or take `heavy_model_loader.lock`). Lightweight exact Python/read inspection of the v2.1 source and JSON receipt is encouraged.
- Do NOT touch `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/` or `[REDACTED_SECRET:private_org_ref]/`.

## Context to Inspect
Read:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_TIDEPOOL_V21_PILOT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_TIDEPOOL_V20_PILOT.md`
3. `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v21_pilot/STAGE3B_TIDEPOOL_RECEIPT_S23901_V21_PILOT.json`
4. Relevant Tidepool v2.1 C++20 source files referenced in the v2.1 report (e.g., inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` or wherever the report specifies).

## Exact Task (SOP-25 Surprise Inversion + SOP-27 Recursive Why-Peeling + T1-T4 Sieve)
Tidepool v2.1 jumped to **4/6 gates PASS** (`G1, G3, G4, G6` PASS; `57/57` self-tests; `16/16` W4 parity per arm; `BPB 4.7515` beats `MDLM 5.4881` cleanly), leaving TWO striking surprises:
- **Surprise A (`G5` Paradox):** `cert2 = 10`, `early cert = 519/519`, `flips = 0`, YET `speed = 0.999x`! Why did `100%` early certification (`519/519`) yield ZERO wall-clock speedup (`0.999x`)?
- **Surprise B (`G2` Gap):** `Tidepool BPB = 4.751508` beats `MDLM = 5.488131` by `0.737` BPB, yet sits `2.318` BPB behind `AR = 2.433718` under the exact same 30s compute budget!

Apply **SOP-25 (Expectation-Mismatch Inversion)** + **SOP-27 (Future-Back Inversion + Recursive "Why?" Peeling to certified bedrock)** + **Mandatory Four-Test False-Bedrock Sieve (`T1` prototype/capacity/bug split, `T2` basis/metric/representation swap, `T3` dual/quotient/inversion flip, `T4` explicit true-bedrock certificate — if no T4 certificate, tag `FALSE_BEDROCK_SUSPECT` and keep peeling!)**:
1. Peel **Surprise A (`G5` `519/519` early cert vs `0.999x` speed)** layer-by-layer down to the exact C++ line/operator mechanism (distinguish T1 implementation/control-flow/measurement artifact from T2/T3 structural certificate-cost overhead).
2. Peel **Surprise B (`G2` `4.75` vs `AR 2.43` vs `MDLM 5.49`)** layer-by-layer: isolate the exact fraction of the `2.318` BPB gap coming from (i) masking/training-objective/loss-weighting/step-count mismatch (`T1`), (ii) representation/head/embedding/geometry/context-mixing bottleneck (`T2`), (iii) fundamental non-autoregressive conditional-independence / multi-token joint entropy lower bound under the current factorization (`T3/T4`), with exact quantitative accounting from the logged metrics & code!
3. Apply **Future-Back Inversion** ("stand in a Tidepool v2.2/v3.0 that beats BOTH MDLM and passes G2+G5 on bare AVX-512") to output a **strictly ranked, minimal surgical fix list for Tidepool v2.2** (each item tagged with T1/T2/T3/T4, exact C++ file:line target, expected quantitative BPB/speed delta, and falsifiable kill gate!).

## Required Outputs
1. Full peel report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_TIDEPOOL_V21_PILOT.md` (`0` em dashes!)
2. Compact receipt (`<=12L`, `0` em dashes): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_SOP27_TIDEPOOL_V21.md`
