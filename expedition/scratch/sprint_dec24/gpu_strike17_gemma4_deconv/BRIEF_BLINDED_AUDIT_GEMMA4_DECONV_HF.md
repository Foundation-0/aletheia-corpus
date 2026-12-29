# Blinded Independent 7-Gate Audit: Staged Model Package `Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv`

You are an independent, adversarial technical auditor. Verify every claim directly from files, checksums, safetensors headers, raw JSON receipts, and fresh cold executions. Do NOT trust any summary report, do NOT modify any audited file, do NOT upload to Hugging Face or push to GitHub, and leave ZERO `__pycache__` or temporary artifacts inside the audited directories (`PYTHONDONTWRITEBYTECODE=1`).

## Audited Artifacts
1. **Staged HF Model Package:** `[REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/`
2. **Baseline Checkpoint (read-only reference):** `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/`
3. **Companion Study Deliverable:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/deliverable/`

## Mandatory 7 Audit Gates (Execute Every Gate Independently)
1. **Checksums & Inventory:**
   - Run `(cd [REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv && sha256sum -c SHA256SUMS)` -> confirm RC=0, every regular file (except `SHA256SUMS` itself) covered, ZERO `__pycache__/`, `*.pyc`, `.DS_Store`, `*.log`.
   - Run `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/deliverable && sha256sum -c SHA256SUMS)` -> confirm RC=0, ZERO weight files (`.safetensors`, `.bin`, `.pt`, `.pth`, `.gguf`) in the deliverable or experiment tree.
2. **Safetensors Structural Equivalence & Fineness (Python in `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`):**
   - Compare `[REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/model.safetensors` against baseline `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/model.safetensors`:
     - Exact file size equality (`6,476,741,268 B`, `0 B` delta), byte-identical safetensors JSON header (1,011 keys, shapes, dtypes, metadata).
     - Identify the EXACT set of changed tensors vs bit-identical tensors: confirm ONLY quantization scale tensors (95 LUT4 + 248 W8 = 343 projections) and the final norm weight tensor changed — ZERO weight nibbles/codes/embeddings/lm_head mutated!
     - Confirm `0` NaN and `0` Inf across all 1,011 tensors, and report min/max scale ratios across all changed scale tensors and the final norm tensor.
3. **Fresh Cold Staged Tests (CPU R4 + Guarded GPU):**
   - Run staged `test_cpu.py` in all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) -> confirm RC=0.
   - Run companion study unit tests (`deliverable/` tests) in all 3 R4 modes -> confirm RC=0.
   - Run staged `verify_gpu.py` wrapped through host guard:
     `HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 300 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/verify_gpu.py`
     -> confirm RC=0, exact `max_abs_logit_diff == 0.0`, `cleanup_bytes == 0`, and post-exit `nvidia-smi < 50 MiB`.
4. **Metrics, Receipts & Anti-Cherry-Picking Reconciliation:**
   - Cross-check EVERY numeric claim in `Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/README.md` against raw JSON receipts in `deliverable/results/{audit.json,overlap.json,evaluate_reload.json,...}`:
     - WikiText-2 2K, WikiText-2 16K (16,384 targets), GSM8K, ARC-Challenge KL/PPL/Top-1/window wins (`8/8`, `32/32`, `7/8`, `8/8`, total `23/24`), Matched Null (`0/24`), greedy continuation counts, overlap zero-contamination (`0` shared 8-grams / 64-char spans).
     - Cold disk reload `max_abs_logit_diff == 0.0`, `176/176` block hashes, model SHA-256 match (`d75626c5...`).
     - Paired decode `tok/s`, `-0.154%` delta (`99.846%`), peak VRAM (`PyTorch` & `NVML`), and all 4 real NVML metrics (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`).
     - Confirm `audit.json` discloses ALL evaluated arms (`A`, `N`, `B1`, `B2`, `B3`, `B2+B3`) and that arm selection (`B3`) was based strictly on calibration validation KL (not test KL).
5. **External Prose Gate & Energy Disclaimer:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/README.md` -> confirm `0/0`, RC=0.
   - Confirm verbatim uncontrolled-laptop energy disclaimer and all 4 required NVML fields exist in the HF card.
6. **Licenses & Leak/Hygiene Scan (Staged HF Package):**
   - Confirm `LICENSE`, `NOTICE`, `NOTICE_UPSTREAM_LICENSE.txt` exist and are non-empty and consistent with upstream Apache-2.0 / Gemma terms.
   - Independently scan EVERY non-binary text file in `[REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/` (excluding raw upstream `tokenizer.json` if needed, though check text fields) for: `/home/`, `shahid`, credential patterns, em dashes (`—`), `../`, and internal IDs (`Track S`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `GPU_STRIKE`, `STRIKE`, `K-1`..`K-4`). Confirm `0` leaks in the HF package. (Note separately any non-blocking internal paths inside the un-scrubbed internal `deliverable/`.)
7. **Post-Audit Re-Check (Zero Mutation):**
   - Re-run `sha256sum -c SHA256SUMS` on BOTH the HF package and deliverable to prove ZERO files were modified and ZERO `__pycache__` files were created.

## Output
Write your concise, evidence-packed verdict (`## VERDICT: PASS` or `## VERDICT: FAIL` on line 1, with a 7-row gate table containing exact observed evidence) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/BLINDED_AUDIT_GEMMA4_DECONV_HF.md`
