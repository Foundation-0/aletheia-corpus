# LPI-239 Tidepool v2.2 Pilot Audit, Gate Aggregation & Report Finalization (vibe mistral-5-0-nano)

## Context (Work Already Built & Executed!)
The previous `vibe/mistral-5-0-flash` worker implemented Tidepool v2.2 in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/`, compiled `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v22_pilot/tidepool_v22_final`, passed `self-test-final.json` (`68/68` PASS, `0` errors), and executed ALL THREE 30s-cap controlled pilot arms (`Final_95.json`, `AR_final.json`, `MDLM_final.json`) right before its 1200s wall-clock timeout!

## Strict Hygiene & Style Rules
- **ZERO em dashes (`—`)** anywhere in your outputs!
- Do NOT touch `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/` or `[REDACTED_SECRET:private_org_ref]/`.
- `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
- Do NOT modify C++ source code or re-run training unless you discover a missing read-only gate-evaluation invocation (check `Final_95.json`, `AR_final.json`, `MDLM_final.json` first!).

## Exact Task
1. Inspect ALL completed artifacts in `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v22_pilot/` (`self-test-final.json`, `build_final.sha256`, `Final_95.json`, `AR_final.json`, `MDLM_final.json`, and `*.log`) PLUS the v2.2 C++ edits in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` (comparing against `REPORT_W21_LPI239_TIDEPOOL_V21_PILOT.md` and `STAGE3B_TIDEPOOL_RECEIPT_S23901_V21_PILOT.json`).
2. Compute and audit ALL 6 gates (`G1..G6`) exactly using the SAME gate formulas & thresholds as `STAGE3B_TIDEPOOL_RECEIPT_S23901_V21_PILOT.json` (verify `W4` parity across arms, exact BPB for `Final_95` vs `AR` vs `MDLM`, `G1` tok/s & latency, `G3` erank & PR, `G4` KL, `G5` `cert2`, early certs, flips, & wall-clock speedup, `G6` random & central null).
3. Write the unified JSON receipt `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v22_pilot/STAGE3B_TIDEPOOL_RECEIPT_S23901_V22_PILOT.json` matching the v2.1 receipt schema.
4. Write the full audited report `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W22_LPI239_TIDEPOOL_V22_PILOT.md` (`0` em dashes!) including:
   - Exact side-by-side table comparing `v2.0 -> v2.1 -> v2.2` across every gate (`G1..G6`), BPB, speed, cert metrics, and scalar/byte budget.
   - Exact list of implemented `v2.2` C++ changes (`file:line`), confirming whether Tidepool remained a genuine non-autoregressive diffusion architecture (no causal AR cheating!).
   - Honest gate verdict (`GO_TO_220S` if all 6 gates PASS, or `NO_GO_WITH_NEXT_PEEL` with exact remaining bottleneck!).
5. Write a compact `<=12L` receipt (`0` em dashes) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_TIDEPOOL_V22_PILOT.md` with the gate table, binary SHA-256, and verdict.
