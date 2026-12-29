# Finish `GPU_STRIKE23` (`Gemma-4-E4B-IT` v2): Resume From Frozen Checkpoint & Complete Held-Out Test + Report

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike23_gemma4_v2_deconv/BRIEF_ASTRA_GPU_STRIKE23_GEMMA4_V2.md` for the full original specification.

## Current State (DO NOT RE-RUN THE 45-MINUTE SWEEP!)
The Stage-1 run ALREADY completed all sweeps, selection, 47-file freeze (`deliverable/results/freeze.sha256`), `overlap.json`, `test_teacher.json`, and started `launch.py test 0` right before hitting the 2700s timeout!
1. **Wait for GPU idle cleanly first:** Before touching the GPU, wrap EVERY GPU command with:
   `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 -- ...`
   (PID `2531642` running `launch.py test 0` may still be finishing for 1-2 minutes; wait for it to finish cleanly — do NOT kill it unless hung >5 min with 0% GPU util!)
2. **Verify freeze integrity** (`freeze.sha256` against existing swept files — ZERO modification of frozen files!).
3. **Complete ONLY the unfinished held-out test evaluations, matched nulls, kurtosis telemetry, and kill-gate verdict** from `BRIEF_ASTRA_GPU_STRIKE23_GEMMA4_V2.md` (reuse `test_teacher.json` and any valid `test_*.json` already written!).
4. **Follow exact verdict & packaging rules:**
   - Emit `# VERDICT: PROMOTE_V2` ONLY if ALL pre-registered kill gates pass (and stage HF release under `$HOME/hf-releases/Gemma-4-E4B-IT-SphereMap-LUT4-W8-Deconv-v2/` with `WEIGHTS=0` in `expedition/`).
   - Otherwise emit `# VERDICT: KEEP_V1` (or `# VERDICT: MIXED_KEEP_V1`) with full exact-metric diagnostic tables (`J_local`, `J_dc` drift-canceling control, `GS_local`, `LUT_per_proj`, `+R`, `B3`, `A`, kurtosis telemetry, per-layer drift breakdown, matched nulls!) so we settle the 3-architecture law cleanly!
   - Confirm `nvidia-smi < 50 MiB` (`memory_allocated() == 0`), `WEIGHTS=0` in `expedition/`, `apros --dupes --strict 0/0` on `deliverable/README.md`, and clean sorted self-excluding `deliverable/SHA256SUMS`.

Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike23_gemma4_v2_deconv/ASTRA_GPU_STRIKE23_REPORT.md` starting with `# VERDICT: ...`.
