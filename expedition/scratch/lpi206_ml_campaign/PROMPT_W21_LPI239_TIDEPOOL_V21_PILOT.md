# LPI-239 Tidepool v2.1 Surgical Build & Guarded 30s-Per-Arm Controlled Pilot (`codex/gpt-6.2-sol`)

## Hard Rules (ZERO EXCEPTIONS!)
- **ZERO `sili-` prefixes** anywhere.
- **ZERO em dashes (`—`)** anywhere in docs/reports/comments.
- **`WEIGHTS=0`**: NEVER save model checkpoints/weights inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`! Save all pilot JSON receipts/artifacts under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v21_pilot/`.
- **Exact Parameter Parity**: Preserve `98,688` trainable scalars / `56,832 B` memory budget parity against baselines (if adding a tiny zero-init scalar residual gain, document exact scalar count and keep strictly `<= 98,704` scalars and exact fair byte budget!).
- **Host Admission Control (`K-06`):** Wrap EVERY benchmark binary run with `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --timeout-seconds 360 -- <cmd>`! Do NOT touch GPU (`GPU_NEEDS_RESET` — CPU AVX-512 only!).
- **No bare `assert`s** in any Python verification script; 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Mandatory Primary Inputs (READ FIRST!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_TIDEPOOL_V20_PILOT.md` (the exact 6 ranked surgical interventions for `Tidepool v2.1`!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_TIDEPOOL_V20_PILOT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` (existing v2.0 C++20 + AVX-512 codebase, `Makefile`/build scripts, self-tests, and benchmark harness)

## Mission: Implement Tidepool v2.1 Surgical Fixes & Run Guarded 30s-Per-Arm Controlled Pilot
1. Implement ALL 6 ranked surgical interventions from `SOP27_WHY_PEEL_LPI239_TIDEPOOL_V20_PILOT.md` cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` (preserving `G1` AVX-512 throughput and `G3` spectral rank!):
   - **Fix 1 (`G2` Readout Decoupling & Immediate Previous-Byte Conditional Log-Odds Prior):** Stop equating the raw unit-sphere state directly with final predictive logits across every modality; add immediate previous-byte conditional bigram-ratio log-odds prior + clean readout decoupling.
   - **Fix 2 (`G6` Equal-Nearest Mean Anchor Default + Zero-Init Trainable Residual Gain):** Replace single-nearest bias with exact mean of ALL equally-nearest observed pixels as default anchor, with zero-initialized trainable residual gain!
   - **Fix 3 (Deterministic Hidden-Mask Prefix Init):** Eliminate noisy random hidden-mask drift on prefix conditioning.
   - **Fix 4 (`G5` Early CE/Margin Supervision + Task-Adaptive `Q`/Latch):** Add early-scan supervision so scan-2 certificates actually fire cleanly with zero accuracy degradation (`0` flips / real compute savings!).
   - **Fix 5 (`G4` W4-Aware Forward/Quotient KL Regularization with Training-Frozen Temperature):** Bring W4 KL strictly below the `0.004727` threshold WITHOUT sacrificing BPB!
   - **Fix 6 (Optimizer Isolation `1x/.95` vs `1x/.99`):** Cleanly verify the better EMA/decay setting under the exact same fair 30s-per-arm wall-clock budget!
2. **Build & Verify Cleanly:**
   - Compile with C++20 + AVX-512 flags (matching v2.0), run full C++ self-test (`>=36/36` PASS, adding unit tests for Fixes 1-6!) and exact W4 parity suite (`16/16` PASS).
   - Run the guarded 30s-per-arm controlled pilot via `host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 360 -- ...`, saving the JSON receipt to `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v21_pilot/STAGE3B_TIDEPOOL_RECEIPT_S23901_V21_PILOT.json`.
   - Evaluate ALL 6 hard gates (`G1` throughput/overhead, `G2` P4 BPB vs AR & MDLM, `G3` min erank/PR, `G4` W4 KL `< 0.004727`, `G5` early certs/flips, `G6` random & central inpainting MSE `< 0.018083` null) honestly! Give a crisp **`GO_TO_220S`** vs **`NO_GO_WITH_NEXT_PEEL`** verdict!
3. Do NOT git push yet (keep changes clean in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`, `WEIGHTS=0`, clean `git status` of artifacts/binaries).

## Required Outputs (0 em dashes!)
- Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_TIDEPOOL_V21_PILOT.md`
- Receipt (`<=15L`, exact G1..G6 table, binary/JSON/report SHA-256s, GO/NO-GO verdict): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_TIDEPOOL_V21_PILOT.md`
- JSON receipt: `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v21_pilot/STAGE3B_TIDEPOOL_RECEIPT_S23901_V21_PILOT.json`
