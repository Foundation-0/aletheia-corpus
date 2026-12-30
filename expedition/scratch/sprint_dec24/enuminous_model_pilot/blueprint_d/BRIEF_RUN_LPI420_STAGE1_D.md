# LPI-420 Blueprint D — Pre-Lock BF16 Folding Gate Fix & Live RTX 3080 Laptop GPU Stage-1 Execution

## Context & Strict Rules
- **Blueprint D** (`Qwen2.5-1.5B-Instruct` Apache-2.0 vanilla `28 -> 22` layer discrete backbone pruning + 44 zero-overhead folded `(alpha_l, beta_l)` residual gains via `enuminous/RSI`, competing against `ShortGPT` BI, `L2-norm`, matched-budget 5-seed `uniform`, and `greedy_22l` diagnostic) passed CPU scaffold verification (`BLUEPRINT_D_SCAFFOLD_REPORT.md`) with **ZERO GPU execution and ZERO `AUDIT_LOG.md` append yet**.
- **Pre-preregistration catch from `BLUEPRINT_D_SCAFFOLD_REPORT.md`:** The scaffold honestly flagged one impossible BF16 arithmetic gate: comparing BF16 runtime output-scaling `(W x) * g` against BF16 weight-folding `(W * g) x` with a `<= 1e-5` gate when BF16 machine epsilon is `2^-7 = 0.0078125` (the tiny CPU smoke already measured `0.001953125` = 1 BF16 ULP, while FP32 folding parity is `3.58e-7` and cold-reloading the exported folded BF16 vanilla HF checkpoint is **`0.0` exact bitwise match**!).
- **Zero Claude / H4 strict.** Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1` and `PYTHONDONTWRITEBYTECODE=1`.
- **WEIGHTS=0 in `expedition/`:** ALL binary/model/checkpoint/receipt outputs MUST go under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/` (NEVER inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`).

## Required Reading (On Disk)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/BLUEPRINT_D_SCAFFOLD_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/stage1_d.json`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/pilot_d_stage1.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/zoo_replay_d.py`

## Step 1: Pre-Lock BF16 Gate Fix, Full Re-Verification & Preregistration Freeze (BEFORE CUDA!)
1. Since NO GPU run and NO `AUDIT_LOG.md` preregistration have occurred yet, fix ONLY the BF16-epsilon gate in `stage1_d.json` / `pilot_d_stage1.py` / `zoo_replay_d.py`:
   - Keep the **FP32 mathematical folding parity gate `<= 1e-5`** (verified `3.58e-7`).
   - Keep the **exported vanilla HF BF16 cold-reload gate `<= 1e-4`** (comparing active folded BF16 model logits against fresh-subprocess `AutoModelForCausalLM.from_pretrained(..., trust_remote_code=False)` logits — verified `0.0` exact bitwise match!).
   - Convert the BF16 runtime-output-scaling vs BF16 weight-folding comparison into a **recorded diagnostic** (NOT a `<= 1e-5` promotion kill gate against `7.8e-3` BF16 ULP!). Keep EVERY scientific parameter, partition, search budget, baseline, statistical gate, speedup gate (`>= 1.15x`), parameter reduction gate (`>= 15%`), and Post156 Zoo gate (`TURTLE >= 0.18`, `3/3`, `0` vetoes, `supported`, `accepted` against BOTH `shortgpt_22l` and `uniform_22l`) 100% unchanged!
2. Re-run ALL CPU verification suites cleanly with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`:
   - `checks/audit_d.py` (AST undefined-name / signature / bare-assert / IPC audit: 0 errors!)
   - `checks/verify_r4_d.py` (R4 3/3 byte-identical dry-run & Post156 Zoo fixtures!)
   - `checks/cpu_runtime_smoke.py` & `checks/measured_replay_smoke.py`
3. Re-generate `SHA256SUMS_D` and verify `sha256sum -c SHA256SUMS_D` passes 100%!
4. Append the updated final Blueprint D Stage 1 SHA-256 preregistration line (with the final `stage1_d.json`, `pilot_d_stage1.py`, and raw concat SHA-256!) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` BEFORE touching CUDA, and verify once with `grep -F -- <concat_sha>`.

## Step 2: Live RTX 3080 Laptop GPU Execution + External NVML Telemetry
1. Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/checks_gpu/` for logs, NVML trace, cold-reload check, and measured Zoo replay.
2. Confirm `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/` is absent/clean and `nvidia-smi` shows GPU idle (`< 300 MiB`).
3. Start a 1-second background `nvidia-smi` NVML sampler (`timestamp,power.draw,memory.used,utilization.gpu,temperature.gpu` -> `checks_gpu/nvml_trace.csv`, cleanly killed via `trap`), and execute:
   ```bash
   cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d &&
   sha256sum -c SHA256SUMS_D &&
   time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
     python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
     --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2100 -- \
     [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B pilot_d_stage1.py --stage1
   ```

## Step 3: Independent Offline Measured Zoo Replay, Vanilla HF Cold Reload & Hygiene Checks
1. Run offline CPU measured replay with CUDA hidden:
   ```bash
   cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d &&
   CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
     [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B zoo_replay_d.py --measured
   ```
   Confirm exact agreement with the runner's measured decision!
2. Confirm the exported vanilla Hugging Face model under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/` loads cleanly in a fresh subprocess with **`AutoModelForCausalLM.from_pretrained(..., trust_remote_code=False)`**, has `config.num_hidden_layers == 22`, matches `max_abs_logit_diff <= 1e-4` (report exact float!), and also test a 20-token greedy generation sanity check (saved to `checks_gpu/`, confirming coherent non-degenerate text output!).
3. Confirm `sha256sum -c SHA256SUMS_D` STILL passes 100% after execution, GPU teardown (`nvidia-smi` `< 50 MiB`, `0` stray processes), and `WEIGHTS=0` new weight files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
4. Record SHA-256 digests and sizes of all exported model files under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/`.

## Step 4: Write Report
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/ASTRA_LPI420_STAGE1_D_REPORT.md` starting on line 1 with:
`# VERDICT: PROMOTE_TO_STAGE2` OR `# VERDICT: KILLED_STAGE1`
(strictly per the preregistered all-gates rule with zero post-hoc edits!).
Include complete exact tables for:
- Final preregistration SHA-256s, AST audit, R4 3/3, GPU name (`NVIDIA GeForce RTX 3080 Laptop GPU`), wall time, peak PyTorch reserved VRAM, external NVML power/energy/VRAM telemetry, GPU teardown, `WEIGHTS=0`.
- Dropped 6-of-26 interior layer indices for EVERY arm (`shortgpt_22l`, `l2_norm_22l`, `greedy_22l`, `rsi_mask_det_22l`, `rsi_det_22l`, plus 5-seed `rsi_full_22l` and `uniform_22l` summaries) AND the 44 folded `(alpha_l, beta_l)` gains of `rsi_det_22l` (how many non-1.0 gains, distribution).
- Calibration `L_cal` (`0.5*KL + 0.5*NLL`), KL, NLL, accepted proposals across all arms (explicitly showing `rsi_mask_det_22l` vs `rsi_det_22l` decomposition!).
- Full held-out 3-study table (`GSM8K`, `C4 en`, `WikiText-2 test`, 96 fresh rows each = 36,864 scored tokens): `L_eval`, `KL`, `NLL` for `teacher_28l`, `shortgpt_22l`, `l2_norm_22l`, `greedy_22l`, `uniform_22l` (5-seed mean), `rsi_mask_22l` (5-seed mean), `rsi_full_22l` (5-seed mean), `rsi_mask_det_22l`, and `rsi_det_22l`.
- Exact paired contrasts (`rsi_det_22l` & `rsi_full_22l` vs `shortgpt_22l`, `uniform_22l`, `l2_norm_22l`, AND diagnostic vs `greedy_22l` and `rsi_mask_det_22l`), sorted `[49]` 2,000-resample row-bootstrap bounds, paired seed win counts (`out of 5`).
- Full Post156 Zoo measured replay table (`CAT`, `TURTLE`, positive lineages, vetoes, `supported`/`notSupported`, `accepted`/`rejected` vs BOTH `shortgpt_22l` and `uniform_22l`).
- Real measured inference efficiency (`teacher_28l` vs exported vanilla `model_rsi_det_22l`): prefill `tok/s`, cached 1-token decode `tok/s`, speedup ratio, parameter count reduction, `.safetensors` byte reduction, KV-cache reduction, NVML `J/tok` if measured, cold-reload `max_abs_logit_diff`, and brief coherent generation sample.
- Concise initial SOP-25 / SOP-27 diagnostic observations (mask pruning vs folded gain split, layer-drop pattern vs ShortGPT's contiguous collapse, comparison vs greedy, and readiness for cross-family host-GPU blinded audit & public HF release if promoted!).
