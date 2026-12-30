# Task: LPI-420 Blueprint B Stage-1 v1.1 Preregistration & RTX 3080 Laptop GPU Execution

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/`.

## Context
Attempt v1.0 (`pilot_stage1.py`, `stage1.json`, `SHA256SUMS`, `ASTRA_LPI420_STAGE1_B_REPORT.md`) failed BEFORE training (0/3,072 steps, 4.312 s) solely because `pilot_stage1.py#L339` hardcoded `"4060" in torch.cuda.get_device_name(0)`, whereas this machine's single GPU is an **NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB VRAM)**. Per Aletheia Law 2 and SOP-27 T1, this is pure prototype friction, not a scientific falsification of Blueprint B.

## Hard Constraints
1. **Immutable v1.0 Audit Trail:** Do NOT modify `pilot_stage1.py`, `stage1.json`, `SHA256SUMS`, `zoo_replay.py`, or `ASTRA_LPI420_STAGE1_B_REPORT.md`. Keep every v1.0 file byte-identical.
2. **Exact v1.1 Delta Only:** Create `pilot_stage1_v1_1.py` (and `stage1_v1_1.json` only if `stage1.json` pins the output path or device name; otherwise reuse `stage1.json` unchanged) and `zoo_replay_v1_1.py` (pointing at `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1-v1_1`). The ONLY allowed diff between `pilot_stage1.py` and `pilot_stage1_v1_1.py` is:
   - Replace the `"4060"` name substring check with `torch.cuda.device_count() == 1 and torch.cuda.get_device_properties(0).total_memory >= 7 * 2**30` (and require single visible NVIDIA CUDA GPU, logging `device_name=torch.cuda.get_device_name(0)` in `start.json` and `freeze.json`).
   - Point output root to a fresh non-existent directory `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1-v1_1` (and update `SCRIPT`/config path reference if embedded).
   - ZERO changes to model architecture, hyperparameters, seeds, optimizer, step counts, datasets, study partitions, evaluation code, or promotion/kill thresholds.
   - Verify via `diff -u pilot_stage1.py pilot_stage1_v1_1.py` and include the exact diff line count and summary in the report.
3. **SOP-27 T1-T4 Peel for Attempt v1.0:** First write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/SOP27_WHY_PEEL_STAGE1_B_HW_GATE.md` documenting:
   - T1 (prototype/bug split): hardcoded `"4060"` device-name check on an RTX 3080 Laptop GPU; 0/3,072 optimizer steps; 0 held-out rows scored; treatment efficacy untested.
   - T2 (basis/metric swap) & T3 (dual/quotient): Step-0 exploratory attention-mass audit noted (`0.0998` treatment vs `0.0635` plain vs `0.1009` stale; `0.00914` vs `0.00502` vs `0.00810` on next-byte-matching slots), confirming lag-bias plumbing works at initialization while trained ΔNLL remains untested.
   - T4 (bedrock verdict): Certified T1 prototype friction, NOT scientific bedrock; resolved cleanly by immutable v1.1 preregistration below.
4. **Pre-GPU Preregistration (BEFORE touching CUDA):**
   - Run R4 3-mode CPU dry-run on `pilot_stage1_v1_1.py --dry-run` (`-I -B`, `-I -O -B`, `-I -B -W error`) using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` and verify byte-identical output matching v1.0 `checks/normal.json` (and 0 bare `assert`s).
   - Compute SHA-256 of the v1.1 spec/config, `pilot_stage1_v1_1.py`, `zoo_replay_v1_1.py`, and their concatenation; write `SHA256SUMS_v1_1` and append a clean v1.1 SHA-256 preregistration entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` BEFORE launching GPU.
5. **Guarded RTX 3080 Laptop GPU Execution:**
   - Ensure `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1-v1_1` does not exist before starting.
   - Run under `host_resource_guard.py`:
     ```bash
     time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 \
       python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
       --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 1400 -- \
       [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B \
       [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/pilot_stage1_v1_1.py --stage1
     ```
   - Capture wall time, peak reserved VRAM, and real NVML power/energy telemetry if available (or note cleanly if NVML polling was not hooked into the unchanged training loop, without modifying the training loop).
6. **Post-Training Verification (ALL Mandatory):**
   - Run offline CPU `zoo_replay_v1_1.py --measured` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) against `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1-v1_1/` using the real `Post156` Zoo and `lineage_applicability_gate.py`. Confirm exact reproduction of frozen scores and record full CAT pairs, TURTLE score, positives, vetoes, label, and lineage verdict.
   - Run an independent cold-reload check (fresh CPU process) loading the frozen `.safetensors` checkpoints from `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1-v1_1/` and re-scoring a deterministic held-out verification slice (or all 3 studies if fast) to verify exact `max_abs_diff == 0.0` (or exact measured float diff) vs the recorded JSON scores.
   - Verify `WEIGHTS=0` new `.pt/.pth/.safetensors/.bin` files created anywhere inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
   - Verify GPU teardown: `nvidia-smi` `< 50 MiB` used, `0%` util, zero lingering compute processes, and fresh-process `torch.cuda.memory_allocated() == 0`.
7. **Report & Verdict:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/ASTRA_LPI420_STAGE1_B_V1_1_REPORT.md` starting with exact line 1 `# VERDICT: PROMOTE_TO_STAGE2` or `# VERDICT: KILLED_STAGE1` strictly according to the preregistered promotion rules (macro ΔNLL >= 0.005 nats/byte, all 6 paired gains and `[49]` bootstrap bounds > 0, TURTLE >= 0.18, >= 3 applicable positives, 0 vetoes, `supported`, `accepted`, peak reserved <= 6.5 GiB, elapsed < 1,140 s, finite state, 0 64-byte overlap).
   - Include complete per-study table (`GSM8K`, `ARC-C`, `C4 en` for Treatment `(1,0)`, Plain `(0,0)`, Stale `(0,1)`, Δ plain, `[49]` plain, Δ stale, `[49]` stale, `g_j`, macro ΔNLL), full Zoo/lineage outputs, exact wall time, peak VRAM, GPU device name (`NVIDIA GeForce RTX 3080 Laptop GPU`), cold-reload max abs diff, preregistration SHAs, and concise initial SOP-25/SOP-27 diagnosis of WHY Treatment won or lost!
   - Append the final v1.1 outcome row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - Do NOT publish to Hugging Face or start Stage 2 yet (we will run an independent CPU Why-Peel + cross-family blinded audit first!).
