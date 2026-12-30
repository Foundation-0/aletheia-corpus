# Task: Complete `LPI-420` Blueprint E — Dedicated Stage 1 Calibration & Freeze (`--stage1-search --timeout 5400`)

## Objective & Strict Rules
- Prior `--timeout 3600` run completed **1,469 / 1,721 proposals (`85.4%`)** cleanly at `2.429 s/proposal` (`6,263 MiB` peak VRAM, zero OOMs, projected total `4,211 s` = `70.2 min` before replay). CLI `--timeout 5400` sets `signal.alarm(5400)` natively with **ZERO edits to any locked file**.
- Working dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e`
- **NEVER edit or weaken any locked protocol file (`SHA256SUMS_E`, `stage1_e.json`, `partitions_e.json.gz`, `pilot_e_stage1.py`, `search_e.py`, `gpu_e.py`, `zoo_replay_e.py`).**
- **Keep `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.** Zero `__pycache__` in `blueprint_e/`.
- **Strict environment:** `PYTHONDONTWRITEBYTECODE=1`, `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, `HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1`.
- **Strict Host Guard (`K-06`):**
  ```bash
  python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 5500 -- \
    env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1 \
    [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B pilot_e_stage1.py --stage1-search --timeout 5400
  ```
- **Reuse committed Stage 0:** Verify `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/adapters_e.json` SHA-256 = `8b1ac789f3852107bb25313062e2fcf0f4220b657d0901a39ddc2f4bad673bb8` and `sha256sum -c SHA256SUMS_E` (20/20 OK) before AND after!
- **STOP cleanly after Stage 1 commits `freeze_e.json` and GPU is released** — Stage 2 (`--stage2-eval`) will run next in its own dedicated fresh budget!

## Post-Run Verification & Deliverable
- Confirm GPU teardown (`nvidia-smi` `< 50 MiB`, `0%`), `sha256sum -c SHA256SUMS_E` (20/20 OK), `0` `__pycache__`, `WEIGHTS=0`.
- Verify `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/freeze_e.json` exists, record its SHA-256, exact calibration comparison table (raw vs orthogonal Rotation, uniform merge, global 3-param grid, 5-seed RSI vs 5-seed uniform search, paired wins, selected 7 arms, proposal/trial/cache counts, wall time, peak VRAM, NVML energy).
- Append a concise receipt row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e/ASTRA_LPI420_STAGE1_FREEZE_REPORT.md` starting with `# VERDICT: STAGE1_FROZEN_READY_FOR_STAGE2` (or exact failure header if any error occurs).
