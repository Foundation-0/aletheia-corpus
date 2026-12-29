# Blinded Independent 7-Gate Pre-Publish Audit: `Dory-2.0-4B-SphereMap-v4-LUT4-Deconv`

Perform a strict, independent, blinded audit of BOTH:
1. Staged public release package: `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/`
2. Companion reproducibility study: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/deliverable/`

Do NOT trust any summary report — verify every gate directly from files, commands, checksums, and tests. Do NOT upload anything to Hugging Face or push to GitHub.

## Strict Audit Rules
- Set `PYTHONDONTWRITEBYTECODE=1`.
- For Python runs, use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` for CPU tests).
- Wrap the single GPU smoke check (`verify_gpu.py`) in:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 300 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B verify_gpu.py`
- Do NOT modify any file inside either directory (and remove any `__pycache__` if accidentally created).

## The 7 Mandatory Audit Gates
1. **Checksums & File Inventory:**
   - Verify `(cd [REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv && sha256sum -c SHA256SUMS)` passes 100% (record exact file count) and check that every regular file in the directory (except `SHA256SUMS` itself) is covered, with ZERO `__pycache__`, `*.pyc`, `.DS_Store`, or stray logs.
   - Verify `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/deliverable && sha256sum -c SHA256SUMS)` passes 100% (record exact count) and verify `0` weight files (`.safetensors`, `.bin`, `.pt`, `.pth`, `.gguf`) exist anywhere in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/`.
2. **Zero-Byte-Overhead & Safetensors Schema Equivalence:**
   - Using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, compare `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/model.safetensors` against the original `Dory-2.0-4B-SphereMap-v4-LUT4/model.safetensors` (find its path in `[REDACTED_SECRET:unix_home_path]/hf-releases/` or `deliverable/`):
     - Exact byte size identical (`2,949,579,424 B`, `0 B` delta).
     - Exact tensor key set (`1,008` keys), shapes, and dtypes identical.
     - Verify ONLY the expected `scales_f16` (231 mixer projections) and `model.norm.weight` tensors changed, with zero NaNs/Infs and bounded scale ratios.
3. **Cold Staged CPU & GPU Tests (R4 Parity):**
   - Run `test_cpu.py` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` across ALL 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) -> require RC=0 on all three.
   - Run guarded `verify_gpu.py` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` -> require RC=0 and confirm `nvidia-smi` returns to `< 50 MiB` VRAM after exit.
   - Run the unit tests inside `deliverable/` across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) -> require RC=0.
4. **Metric & Receipt Consistency Audit:**
   - Cross-check every metric claimed in `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/README.md` and `deliverable/README.md` directly against the raw JSON measurement receipts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/results/` (KL reductions `-31.100% / -28.341% / -19.826%`, PPLs `20.9537 / 5.1321 / 9.2530`, Top-1 agreements, `24/24` window wins vs `0/24` Null, cold reload `max_logit_diff = 0.0 / 0.0 / 0.0`, paired decode speed, NVML telemetry, greedy continuation counts `77/128` and `69/128`).
   - Confirm zero cherry-picking and zero overclaiming.
5. **External Prose (`apros`) & NVML Disclaimer:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on BOTH `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/README.md` AND `deliverable/README.md` -> require `0/0` on both.
   - Confirm the HF model card includes real NVML fields (`nvml_avg_power_w` or W, `J/tok`, `tok/J`, `Wh`) AND the verbatim energy disclaimer (*"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*).
6. **Upstream Licenses & Zero-Leak Hygiene:**
   - Confirm `LICENSE`, `LICENSE-APACHE-2.0.txt`, and `NOTICE_UPSTREAM_LICENSE.txt` exist and are non-empty in the staged HF directory.
   - Scan all text/code/markdown files in BOTH directories (excluding `tokenizer.json`) for `/home/`, `shahid`, secrets/tokens, em dash `—`, broken `../`, or internal IDs (`Track S`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `STRIKE`, `GPU_STRIKE`, `K-1`, `K-2`, `K-3`, `K-4` in the HF README!) -> require ZERO hits in the staged HF release!
7. **Source Re-Check:**
   - Re-verify `sha256sum -c SHA256SUMS` on BOTH directories to confirm nothing was mutated or polluted by `__pycache__`.

## Deliverable Output
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/BLINDED_AUDIT_DORY_DECONV_HF.md` (<= 35 lines) starting with:
`## VERDICT: PASS` or `## VERDICT: FAIL`
followed by a 7-row Markdown table with exact observed command RCs, counts, tensor diff summary, and any non-blocking notes or blocking defects.
