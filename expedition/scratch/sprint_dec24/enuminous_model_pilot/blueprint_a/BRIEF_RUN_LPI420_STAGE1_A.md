# Task: LPI-420 Blueprint A Stage-1 RTX 3080 Laptop GPU Execution (Qwen2.5-1.5B-Instruct + enuminous/RSI Selective Readout)

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a/`.

## Hard Constraints
1. **Immutable Preregistered Runner & Spec:** Do NOT modify `stage1_a.json`, `pilot_a_stage1.py`, `zoo_replay_a.py`, `SHA256SUMS_A`, or any file in the parent directory (`enuminous_model_pilot/` or `blueprint_c/`).
2. **Pre-GPU Preregistration Check & Audit Log Append (BEFORE CUDA):**
   - Run `sha256sum -c SHA256SUMS_A` and confirm all hashes pass.
   - Verify exact hashes:
     - `stage1_a.json`: `389dff38bb0ab9879b86bd3bd70851990b04ff7403fd3195f9de7bbaa367aca7`
     - `pilot_a_stage1.py`: `55d0a93f980711f91384ebd1c5eda30f9925205954cd235416e0c7b17a7005c5`
     - Raw concat `stage1_a.json + pilot_a_stage1.py`: `4d00df84401bb900d8d9b7659443e4193ed3b33774cbe4929baa4a6fd165c548`
   - Verify `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1` does not exist.
   - Capture before-run `WEIGHTS=0` baseline inventory of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (`.pt`, `.pth`, `.safetensors`, `.bin`) and GPU idle status (`nvidia-smi`).
   - Append the preregistration line from `BLUEPRINT_A_SCAFFOLD_REPORT.md` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` BEFORE launching CUDA.
3. **Guarded RTX 3080 Laptop GPU Execution + External NVML Telemetry:**
   - Start a lightweight external `nvidia-smi --query-gpu=timestamp,power.draw,memory.used,utilization.gpu --format=csv,noheader,nounits -l 1` logger writing to `checks_gpu/nvml.csv` (outside the training loop!) and stop it immediately when the guarded command finishes.
   - Run the exact preregistered Stage-1 command under `host_resource_guard.py`:
     ```bash
     time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 \
       python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
       --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2200 -- \
       [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B \
       [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a/pilot_a_stage1.py --stage1
     ```
   - Save all verification artifacts (logs, `nvml.csv`, cold-reload receipt, metrics JSON) inside `blueprint_a/checks_gpu/`. Keep ALL model weights/adapters/features strictly inside `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1/`.
4. **Post-Training Verification (ALL Mandatory):**
   - Run offline CPU `zoo_replay_a.py --measured` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` and verify exact reproduction of frozen scores, CAT on `-U`, TURTLE score, applicable positives, vetoes, label, and `lineage_applicability_gate.py` verdict.
   - Run offline CPU `pilot_a_stage1.py --study gsm`, `--study arc`, `--study web` AND an independent cold-reload check loading the frozen `.safetensors` adapter from `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1/` and verifying `max_abs_logit_diff` (target `0.0`, <= `1e-5`).
   - Verify `WEIGHTS=0` new `.pt/.pth/.safetensors/.bin` files created anywhere in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
   - Verify GPU teardown: `nvidia-smi < 50 MiB`, `0%` utilization, zero compute processes, fresh-process `torch.cuda.memory_allocated() == 0`.
5. **Report & Verdict:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a/ASTRA_LPI420_STAGE1_A_REPORT.md` starting with exact line 1 `# VERDICT: PROMOTE_TO_STAGE2` or `# VERDICT: KILLED_STAGE1` strictly according to ALL preregistered rules in `stage1_a.json` / `BLUEPRINT_A_SCAFFOLD_REPORT.md` (`macro ΔU >= 0.01`, every paired `g_jk > 0` and `[49] > 0`, every `Δfalse <= 0.002`, every `Δcoverage >= -0.01`, `TURTLE >= 0.18`, `>= 3` applicable positives, `0` vetoes, `supported`, `accepted`, peak reserved `<= 6.5 GiB`, elapsed `< 2,100 s`, finite state, `0` overlap, cold reload `<= 1e-5`).
   - Include:
     - Full per-study table (`GSM8K`, `ARC-C`, `C4 en`) for `rsi_coord`, `uniform_search`, and `grad_only`: Utility `U`, `ΔU` (vs uniform and vs grad_only), `[49]` bootstrap lower endpoint, accuracy/correct rate, false-emit rate (`Δfalse`), coverage (`Δcoverage`), and `g_j`.
     - Exact search trajectory summary: final learned gains `a_0..a_7` for `rsi_coord` vs `uniform_search`, calibration utility trajectory (init `U`, best `U`, accepted step count out of 64 for both arms, exact step-by-step improvements).
     - Complete Post156 Zoo CAT/TURTLE and `lineage_applicability_gate.py` outputs.
     - Exact RTX 3080 Laptop GPU wall time, peak reserved VRAM, NVML average/peak power (W) and trapezoidal energy (J / Wh), cold-reload `max_abs_diff`, `WEIGHTS=0`, and teardown receipt.
     - Initial SOP-25/SOP-27 mechanism diagnosis of WHY `rsi_coord` beat, tied, or lost to `uniform_search` and `grad_only`.
   - Append the final Stage-1 A outcome row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - Do NOT publish to Hugging Face or start Stage 2 yet (an independent CPU Why-Peel + cross-family blinded audit come next!).
