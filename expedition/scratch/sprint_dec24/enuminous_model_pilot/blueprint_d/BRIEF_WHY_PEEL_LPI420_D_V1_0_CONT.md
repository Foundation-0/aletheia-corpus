# Continuation: Finish Cross-Family SOP-25/SOP-27 Why-Peel (`LPI-420` Blueprint D v1.0)

The previous run wrote all three analysis scripts under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/why_peel_d_v1_0/` (`why_peel_cpu.py`, `why_peel_gpu.py`, `summarize_gpu.py`) and timed out right before finishing execution and writing the final report.

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/BRIEF_WHY_PEEL_LPI420_D_V1_0.md` for the full rules and required sections, then:
1. Reuse the existing `why_peel_cpu.py`, `why_peel_gpu.py`, and `summarize_gpu.py` directly (only fix a bug if one surfaces; do NOT rewrite from scratch!).
2. Run `why_peel_cpu.py` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.
3. Run `why_peel_gpu.py` wrapped in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 360 -- ...` (strictly `D_cal` ONLY + read-only 6-prompt generation sanity check; zero held-out contamination; zero edits to any v1.0 file or `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/`).
4. Run `summarize_gpu.py` and verify `WEIGHTS=0` in `expedition/` and `nvidia-smi` GPU idle (`< 50 MiB`).
5. Write the complete, thorough, evidence-backed report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/SOP27_WHY_PEEL_LPI420_D_V1_0.md` starting with one of the four required `# VERDICT: ...` headers and ending with an airtight Blueprint D v2 specification (with fresh zero-overlap held-out splits!) if recommending v2.
