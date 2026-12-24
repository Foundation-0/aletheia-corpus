# LPI-239 Tidepool v2.3 Surgical Build & Guarded 30s Controlled Pilot (vibe mistral-5-0-flash)

## Strict Hygiene & Air-Gap Rules
- **ZERO em dashes (`—`)** anywhere in code comments, reports, or receipts!
- Do NOT touch `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/` or `[REDACTED_SECRET:private_org_ref]/`.
- `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (all outputs/receipts under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v23_pilot/`).
- Wrap ONLY the final 30s-per-arm controlled pilot run with `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --timeout-seconds 360 -- ...`.

## Inputs to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_TIDEPOOL_V22_PILOT.md` (the exact 4-item decisive v2.3 roadmap!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W22_LPI239_TIDEPOOL_V22_PILOT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` (`model.hpp`, `diagnostics_v21.hpp`, `experiment.hpp`).

## Exact 4 Decisive Moves for Tidepool v2.3 (From SOP-27 Peel!)
1. **Run Frozen `diagnostics_v21.hpp` Null Suite on v2.2 Weights First (Missing T4 Operator):**
   - Measure the exact frozen decomposition on `v2.2` weights BEFORE editing so we have ground-truth before/after attribution!
2. **Fix `G4` Blocker (`model.hpp:316` Rounding Asymmetry + Log Learned Gate):**
   - Quantize/round the skip-1 channel consistently inside the `G32` step-rounding boundary (eliminating the `0.5*(latent - grid)` FP32-vs-W4 divergence that caused `KL` to jump `22.3x` from `0.000258` to `0.005753`!) and log the learned gate value (`model.hpp:290`, slot 23 `[63]`). Target: `G4 KL < 0.004727` PASS!
3. **Clear `G5` (`>= 1.10x` Speedup with `0` Flips):**
   - Make final-label extraction common-mode across full and adaptive arms (fixing the asymmetric `model.hpp:493-504` depth-6 top-2 overhead where adaptive paid full certificates for `2,687` hidden sites while full paid cheap top-2!) and log first-failure indices so `C <= 32.30 ms` and wall-clock speedup crosses `>= 1.10x` cleanly with `0` flips!
4. **Make Long-Range `O_glob` Sphere Residual Net-Positive (True Architecture Breakthrough, NOT More Radius-1/2 Priors!):**
   - Per `SOP-27` + `LPI-255`, `O_loc` (radius 1-2 prior) was already saturated while the `69.39%` long-range gap lives in `O_glob` (currently net-negative!). Upgrade the multi-site / long-range spherical residual mixing (`O_glob`, preserving genuine bare-metal C++20 AVX-512 geometry, `<=98,688` scalars / `<=56,832 B` or clearly documented budget, zero causal cheating beyond the protocol!) so `O_glob` delivers a verified net-positive BPB gain on held-out val (`train-val` gap controlled!) and also run the exact frozen `diagnostics` decomposition on `v2.3`!
5. **Compile, Self-Test (`>=68/68` PASS, `W4` parity `16/16`), Run Guarded 30s Pilot (`seed=23901`, `Final_95`, `AR`, `MDLM`), & Produce Unified Receipt + Report:**
   - Ensure the `AR` control arm runs cleanly with the exact same `v2.1` final settings (no accidental preliminary-run regression!).
   - Write `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v23_pilot/STAGE3B_TIDEPOOL_RECEIPT_S23901_V23_PILOT.json`.
   - Write full report `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W23_LPI239_TIDEPOOL_V23_PILOT.md` (`0` em dashes!) and `<=12L` receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_TIDEPOOL_V23_PILOT.md` (`0` em dashes!). Finish well within `1200s`!
