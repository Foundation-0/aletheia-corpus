# Mandatory SOP-25 x SOP-27 Why-Peel: Tidepool v2.3 Controlled Pilot (`vibe/mistral-5-0-nano`)

## Strict Rules
- **ZERO em dashes (`—`)** anywhere!
- **STRICT H4 & PRIVACY AIR-GAP:** Work strictly in public `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` and `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`. NEVER touch `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/` or `[REDACTED_SECRET:private_org_ref]/`.
- **READ-ONLY ON TIDEPOOL SOURCE:** Do NOT modify C++ source or run heavy training here. Inspect reports, aggregate JSON, and targeted C++ lines only.

## Context to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W23_LPI239_TIDEPOOL_V23_PILOT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_TIDEPOOL_V23_PILOT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_TIDEPOOL_V22_PILOT.md`
4. Aggregate JSON `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v23_pilot/STAGE3B_TIDEPOOL_RECEIPT_S23901_V23_PILOT.json`
5. Relevant code lines in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` (`model.hpp`, `diagnostics_v21.hpp`, `experiment.hpp`, `solver.hpp` as referenced in the report).

## Exact Mission (SOP-25 Surprise-to-Operator Inversion + SOP-27 Recursive Why-Peel + T1-T4 False-Bedrock Sieve)
`Tidepool v2.3` completely fixed `G4` (`W4 KL 0.005753 -> 0.001010`, `prior_max_w4_logit_delta -> 0.000000`, `13/13 PASS`), passed `G3 (25/25)` and `G6 (15/15)`, and improved Val BPB (`4.8468 -> 4.7778`), YET STILL hit `NO_GO_WITH_NEXT_PEEL` on three exact surprises:
1. **`G2` (`Val BPB 4.7778` vs fresh AR `2.4559`) & Persistent Negative Sphere Residual Drag (`-0.531303`):** Even with radius-4/8 far taps in the sphere residual mixing and learned gate `0.563173`, WHY is the frozen-decomposition residual drag STILL `-0.531303` (making the sphere residual actively HURT BPB compared to the local prior alone?!)?
   - Apply the **T1-T4 False-Bedrock Sieve** ruthlessly:
     - **T1 (Prototype/capacity/gradient/init bug split):** Is the residual failing to learn in 30s because of gradient scaling, sphere normalization, Walsh projection interference, learning-rate mismatch, or zero/wrong gradient flow into the radius-4/8 taps? Check exact logged training curves, gate values, and C++ backprop equations!
     - **T2 (Basis/metric/representation swap):** Compare byte-level factorized Walsh/sphere mixing vs context-conditioned attention/SSM/state-space recurrence (and check whether the `LPI-256` bare mechanism, non-factorized coupled fiber state vs factorized site-local mixing, or `LPI-255` two-regime operator exposes why a static/fixed-tap residual cannot beat AR!).
     - **T3 (Dual/quotient/inversion flip):** Is the AR baseline (`2.4559`) seeing strictly causal next-byte conditioning with stateful recurrence / wider effective context while Tidepool's sphere residual mixes symmetric/masked or low-rank pooled context whose conditional entropy floor is provably higher? Compute exact information-theoretic / rank / capacity lower bounds from the logged diagnostics!
     - **T4 (True-bedrock certificate vs `FALSE_BEDROCK_SUSPECT`):** Certify with exact numbers from `STAGE3B_TIDEPOOL_RECEIPT_S23901_V23_PILOT.json` and C++ equations whether `-0.531303` is a **fixable T1/T2 architectural/optimization bug** OR a **true-bedrock structural obstruction** of the current v2.3 residual operator!
2. **`G1` (`0.790x` AR rate, down from `1.0387x` in `v2.2`!) & `G5` (`0.9912x < 1.10x` under `loadavg 4.3-4.6`):**
   - Separate exact **architectural compute cost** (extra radius-4/8 tap flops/cache misses added in v2.3) from **host load noise** (`loadavg 4.3-4.6`). Compute exact expected `G1` and `G5` ratios on an idle host vs what code change is required to guarantee `G1 >= 1.05x` and `G5 >= 1.15x`!
3. **Decisive `v2.4` Architectural Pivot Specification (Exact Kill Gates):**
   - Specify the minimal, highest-leverage exact changes for `Tidepool v2.4` (no hand-waving, exact `file:line` targets and exact formulas!) that turn the sphere residual **strictly positive** (`residual_delta > 0`), close the BPB gap toward/past AR on matched compute, and recover `G1 > 1.0x` and `G5 > 1.10x`.

## Required Outputs (all inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`, ZERO em dashes!)
1. Full peel report: `SOP27_WHY_PEEL_LPI239_TIDEPOOL_V23_PILOT.md`
2. Compact receipt (`<=12L`, `0` em dashes, T1-T4 verdict + exact root causes of `-0.531303` drag, `G1 0.790x`, `G5 0.9912x` + exact v2.4 spec + SHA-256): `RECEIPT_SOP27_PEEL_TIDEPOOL_V23.md`
