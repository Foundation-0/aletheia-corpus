# Task: Execute `LPI-421` M3 Stage-2 RTX 3080 GPU Run (`Qwen2.5-1.5B-Instruct` Residual-Stream Mori–Zwanzig + `H64+LUT4`)

## Strict Rules
- Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/m3_stage2_qwen`
- **NEVER edit any locked protocol file (`SHA256SUMS`, `manifest_128_docs.json`, `run_m3_stage2_qwen.py`, preregistration JSON).** Verify `sha256sum -c SHA256SUMS` (5/5 OK) BEFORE and AFTER!
- **STRICTLY use canonical `host_resource_guard.py`** at `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py` (NEVER `publish/aletheia-corpus/...`!).
- **Strict environment:** `PYTHONDONTWRITEBYTECODE=1`, `HF_HUB_OFFLINE=1`, `HF_DATASETS_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.
- **Keep `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`** and `0` `__pycache__`.

## Exact Execution Steps
1. **Preflight Checks:**
   - `sha256sum -c SHA256SUMS` (5/5 OK).
   - `nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader` (`< 300 MiB`, `0%`) and `MemAvailable >= 12 GiB`.
2. **Execute Guarded Stage-2 GPU Run:**
   ```bash
   python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
     --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 1500 -- \
     env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
     [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/m3_stage2_qwen/run_m3_stage2_qwen.py --run-gpu
   ```
   (Capture full stdout/stderr to `m3_stage2_gpu_run.log`.)
3. **Post-Run Verification & Teardown:**
   - Confirm GPU teardown: `nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader` (`< 50 MiB`, `0%`).
   - Verify `STAGE2_M3_VERDICT.json` exists, is valid JSON, record its SHA-256, exact decision (`PROMOTE` / `FALSIFIED` / `STOPPED_ON_DIRECTIONAL_GATE` / etc.), all 9 arm NLL/KL/latency/memory/directional-ratio numbers, paired bootstrap / sign test / Holm-adjusted p-values, and NVML telemetry.
   - Verify `sha256sum -c SHA256SUMS` (5/5 OK) and `0` `__pycache__`.
   - Append a concise receipt row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.

## Required Output Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/m3_stage2_qwen/ASTRA_M3_STAGE2_GPU_REPORT.md` starting with:
`# VERDICT: <EXACT_VERDICT_FROM_STAGE2_M3_VERDICT_JSON>`
Include exact `STAGE2_M3_VERDICT.json` SHA-256, complete 9-arm table (WikiText-2 + CPython stdlib, NLL, KL, byte footprint, lag/memory-kernel directional diagnostics, paired Holm p-values), NVML telemetry, peak VRAM, wall time, GPU teardown receipt, and honest Law-4 interpretation of what passed vs failed.
