# LPI-239 Tidepool v2.2 Surgical Build & Guarded 30s Controlled Pilot (vibe mistral-5-0-flash)

## Strict Hygiene & Air-Gap Rules
- **ZERO em dashes (`—`)** anywhere in code comments, reports, or receipts!
- Do NOT touch `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/` or `[REDACTED_SECRET:private_org_ref]/`.
- `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (all run outputs/checkpoints/JSON receipts go under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v22_pilot/`!).
- ZERO bare `assert`s in any Python helper; preserve exact `W4` parity and full `C++20` + AVX-512 self-tests (`>=57/57` PASS).
- Wrap ONLY the final 30s-per-arm controlled pilot run with `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --timeout-seconds 360 -- ...` so `heavy_model_loader.lock` is held only during the timed benchmark.

## Inputs to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_TIDEPOOL_V21_PILOT.md` (the exact ranked 6-item v2.2 fix roadmap!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_TIDEPOOL_V21_PILOT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` (specifically `model.hpp`, `diagnostics_v21.hpp`, training/eval harness, and build scripts).

## Mission: Implement Ranked Tidepool v2.2 Fixes to Clear G2 and G5 While Preserving G1, G3, G4, G6!
Tidepool v2.1 already passed `G1, G3, G4, G6` (`57/57` self-tests, `16/16` W4 parity per arm, beats MDLM `4.7515` vs `5.4881`). Implement the ranked surgical fixes from `SOP27_WHY_PEEL_LPI239_TIDEPOOL_V21_PILOT.md` cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`:
1. **Fix #1 (Residual gate, `T2`, `model.hpp:305`):** Eliminate the `-0.0705` BPB Walsh residual drag via clean gated residual blending (verified no regression on `G3/G4/G6`).
2. **Fix #2 (Compact prior allocation, `T2`, `model.hpp:285-287`):** Remove the `-0.6388` BPB compact prior representation bottleneck within the strict scalar/memory budget.
3. **Fix #3 (Multi-byte context channel, `T2`, up to `-1.6085` BPB):** Add a genuine multi-byte context-mixing channel (preserving bidirectional non-autoregressive diffusion semantics! Do NOT cheat by turning Tidepool into a left-to-right causal AR model unless explicitly logged as an ablation, keep the core Tidepool arm a true bare-metal spherical/Walsh diffusion architecture with multi-byte context features!).
4. **Fix #4 & #5 (G5 Certificate speed breakthrough, `T1`, `model.hpp:413,419-428,328-330`):**
   - Replace the scalar `510 nextafter` per site-check loop with a fast vectorized/pre-filtered AVX-512 exact-bound certificate check (sound over-approximation using exact IEEE-754 ulp/margin bound verified bit-exact against the reference certificate on self-tests!).
   - Gate certificate rounds cleanly (`k+1 >= 5` or adaptive margin pre-filter) and skip vacuous depth-6 (`tail=0`) certificate checks so saved window-scans translate into genuine >1.15x+ wall-clock speedup with `0` flips!
5. **Fix #6 (Text target parity, `T1`):** Restore clean text target exposure parity across arms if safe within the 30s cap.

## Verification & Controlled Pilot
1. Build with full AVX-512 flags; run all unit & self-tests (`>=57/57` PASS, plus new v2.2 certificate soundness & multi-byte context unit tests!) and verify `W4` parity `16/16` per arm!
2. Run the guarded 30s-per-arm controlled pilot (`seed=23901`, `Final_95`, same protocol as v2.1) saving JSON receipt to `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v22_pilot/STAGE3B_TIDEPOOL_RECEIPT_S23901_V22_PILOT.json`.
3. Render an honest gate verdict (`GO_TO_220S` if all 6 gates PASS or clearly cross threshold, else `NO_GO_WITH_NEXT_PEEL` with exact delta vs v2.1 and next minimal bottleneck!).
4. Check `git status` in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` (ensure `WEIGHTS=0`, no stray temporary binaries or artifacts tracked). Do NOT push yet (we push after locked 220s benchmark!).

## Required Outputs (ZERO em dashes!)
1. Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W22_LPI239_TIDEPOOL_V22_PILOT.md`
2. Compact receipt (`<=12L`, `0` em dashes, gate table + binary SHA-256 + verdict): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_TIDEPOOL_V22_PILOT.md`
