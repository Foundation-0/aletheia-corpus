# Task: LPI-420 Blueprint C Stage-1 RTX 3080 Laptop GPU Execution (LFM3-1.7B SphereMap LUT4 x enuminous/Rotation + RSI)

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/`.

## Hard Constraints
1. **Immutable Preregistered Runner & Spec:** Do NOT modify `stage1_c.json`, `pilot_c_stage1.py`, `stage1_runtime.py`, `zoo_replay_c.py`, `SHA256SUMS_C`, or any file outside `blueprint_c/checks_gpu/` (except appending the preregistration and outcome rows to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`).
2. **Pre-GPU Preregistration Check & Audit Log Append (BEFORE CUDA):**
   - Run `sha256sum -c SHA256SUMS_C` and confirm all hashes pass.
   - Verify exact hashes:
     - `stage1_c.json`: `a4063807f7cb938eb8e2a23fc6bb967a18c1e950080a17aeedc3f9376b1ec396`
     - `pilot_c_stage1.py`: `b31507d54bfd029c0e631eb61e3f5b7d21918c41570f48e2f02dd46ef9fe7e3b`
     - `stage1_runtime.py`: `eb9acad006d7b357cce924a76035707fd8a2ced3aa3e4854338d1ab107ed3631`
     - Raw concat `stage1_c.json + pilot_c_stage1.py + stage1_runtime.py`: `5629ae56154372f227dddb40101ee63ce659d00d9ee95c7b3133ebd1c46b6596`
   - Verify `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1` does not exist.
   - Capture before-run `WEIGHTS=0` baseline inventory of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (`.pt`, `.pth`, `.safetensors`, `.bin`) and GPU idle status (`nvidia-smi`).
   - Append the preregistration line from `BLUEPRINT_C_SCAFFOLD_REPORT.md` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` BEFORE launching CUDA.
3. **Guarded RTX 3080 Laptop GPU Execution + External NVML Telemetry:**
   - Start a lightweight external `nvidia-smi --query-gpu=timestamp,power.draw,memory.used,utilization.gpu --format=csv,noheader,nounits -l 1` logger writing to `checks_gpu/nvml.csv` (outside the training/search loop!) and stop it immediately when the guarded command finishes.
   - Run the exact preregistered Stage-1 command under `host_resource_guard.py`:
     ```bash
     time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 \
       python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
       --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2200 -- \
       [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B \
       [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/pilot_c_stage1.py --stage1
     ```
   - Save all verification artifacts (logs, `nvml.csv`, cold-reload receipt, metrics JSON) inside `blueprint_c/checks_gpu/`. Keep ALL quantized checkpoints/tensors/outputs strictly under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1/`.
4. **Post-Training Verification (ALL Mandatory):**
   - Run offline CPU `zoo_replay_c.py --measured` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` and verify exact reproduction of frozen scores, CAT pairs, TURTLE score, applicable positives, vetoes, label, and `lineage_applicability_gate.py` verdict.
   - Verify all Stage-1 math & invariance receipts (`||T^T T - I||_inf`, FP32 identity, dense inverse-fold error, SwiGLU noncommutation test, bitwise `S_16` LUT permutation invariance `max_abs_diff == 0.0`, forward throughput ratio `>= 95%`, cached decode latency ratio).
   - Run an independent cold-reload verification loading the frozen packed LUT4 `.safetensors` and rotation angle metadata from `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1/` (check decoded weight exact equality and `S_16` permutation bitwise equality `max_abs_diff == 0.0` on CPU, plus study replay parity if fast).
   - Verify `WEIGHTS=0` new `.pt/.pth/.safetensors/.bin` files created anywhere in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
   - Verify GPU teardown: `nvidia-smi < 50 MiB`, `0%` utilization, zero compute processes, fresh-process `torch.cuda.memory_allocated() == 0`.
5. **Report & Verdict:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/ASTRA_LPI420_STAGE1_C_REPORT.md` starting with exact line 1 `# VERDICT: PROMOTE_TO_STAGE2` or `# VERDICT: KILLED_STAGE1` strictly according to ALL preregistered rules in `stage1_c.json` / `BLUEPRINT_C_SCAFFOLD_REPORT.md` (`macro ΔKL >= 0.0002`, all 6 paired gains & `[49]` bootstrap bounds > 0, nonnegative NLL gains, `>= 95%` unrotated forward throughput, `TURTLE >= 0.18`, `>= 3` applicable positives, `0` vetoes, `supported`, `accepted`, peak reserved `<= 6.5 GiB`, elapsed `< 2,100 s`, finite state, `0` overlap, `S_16` bitwise parity `0.0`).
   - Include:
     - Full per-study table (`GSM8K`, `ARC-C`, `C4 en`) for `rot_rsi`, `rot_random`, `unrotated_lut4` (and teacher BF16 NLL): forward KL, `ΔKL` vs random and vs unrotated, `[49]` bootstrap bounds, NLL and `ΔNLL`, `g_j`, and macro `ΔKL`.
     - Exact search trajectory summary: all-zero Hadamard+sign KL (`θ = 0`) vs best `rot_rsi` KL (accepted step count out of 64, final 16 angles!) vs best `rot_random` KL (accepted step count out of 64, final 16 angles!) vs `unrotated_lut4` KL (`T = I`) — **specifically separating the `H_64/8 + D` Hadamard gain from the learned `R_θ` Givens angle search gain!**
     - Exact timing / latency table (forward throughput ratio & cached decode latency ratio), exact math/invariance table (`||T^T T - I||_inf`, `S_16` `max_abs_diff`, inverse-fold error), complete Post156 Zoo & lineage outputs, RTX 3080 Laptop GPU wall time / peak VRAM / NVML power & energy (`W`, `J`, `Wh`), cold reload, `WEIGHTS=0`, and teardown.
     - Initial SOP-25/SOP-27 diagnosis of WHY `rot_rsi` won, tied, or lost against `rot_random` and `unrotated_lut4`.
   - Append the final Stage-1 C outcome row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - Do NOT publish to Hugging Face or start Stage 2 yet (an independent CPU Why-Peel + cross-family blinded audit come next!).
