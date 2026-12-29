# Package & Finalize Staged HF Release `Dory-2.0-4B-SphereMap-v4-LUT4-Deconv`

The RTX 3080 refit (`refit.rc=0`) and full cold on-disk reload verification (`cold.rc=0`, `disk paired median +0.045%`, `post_cleanup_allocated_bytes=0`, `post-exit 2 MiB 0%`) ALREADY SUCCEEDED and staged `model.safetensors` (`2,949,579,424 B`, `0 B` extra weight bytes) into:
`[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/`

Your task is strictly packaging, running the staged `test_cpu.py` + `verify_gpu.py` checks, writing the `apros`-compliant HF model card `README.md`, generating `SHA256SUMS`, verifying `deliverable/` R4 tests + checksums, and updating `ASTRA_GPU_STRIKE16_REPORT.md` to `PROMOTE`. **Do NOT re-run the refit or modify `model.safetensors`.**

## Required Reading First
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/ASTRA_GPU_STRIKE16_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/compare.log`, `cold.log`, `refit.log`, and the JSON receipts inside `results/` and `work/` (read exact measured numbers — zero hand-copied guesses!).
- Also read the existing HF model card of the original checkpoint (check `ls [REDACTED_SECRET:unix_home_path]/hf-releases/` for `Dory-2.0-4B-SphereMap-v4-LUT4/README.md` or similar) so YAML frontmatter, license attribution, usage examples, and hardware notes stay consistent and accurate.

## Exact Steps
1. **Verify Staged Release Smoke Tests:**
   - Run `test_cpu.py` in `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error` if clean; record exact RCs).
   - Run `verify_gpu.py` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` wrapped in:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 300 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B verify_gpu.py`
     Verify RC=0 and `nvidia-smi` returns to `< 50 MiB` after exit.
   - Delete any `__pycache__` created inside `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/`.
2. **Write HF Model Card (`[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/README.md`):**
   - Include clean HF YAML frontmatter (`license`, `base_model`, `tags`, `pipeline_tag: text-generation`, etc., matching the original `Dory-2.0-4B-SphereMap-v4-LUT4` card).
   - State clearly and honestly in Raz's voice (`apros`):
     - What changed: per-group FP16 scale deconvolution across all 231 mixer projections plus a zero-FLOP final `norm.weight` fold (`0` extra weight bytes, identical `2,949,579,424`-byte `model.safetensors`, identical tensor keys/shapes/dtypes, `0` extra FLOPs, drop-in replacement).
     - Exact cold-loaded on-disk fidelity metrics vs original `Dory-2.0-4B-SphereMap-v4-LUT4` and BF16 teacher on WikiText-2 (`-31.100%` KL, PPL `20.9537`), GSM8K (`-28.341%` KL, PPL `5.1321`), and ARC-Challenge (`-19.826%` KL, PPL `9.2530`), `24/24` window wins vs `0/24` matched null, exact cold reload `max_logit_diff`, and honest note of the greedy 16-token continuation counts (`77/128` GSM8K, `69/128` ARC vs `70/128` and `60/128` for original).
     - Real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, median `tok/s` and paired speed delta) PLUS the mandatory verbatim disclaimer:
       *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*
     - Upstream licenses (`LICENSE`, `LICENSE-APACHE-2.0.txt`, `NOTICE_UPSTREAM_LICENSE.txt`) and reproduction / usage commands.
   - **STRICT PROSE HYGIENE:** ZERO internal IDs (`Track S`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `STRIKE`, `GPU_STRIKE`, `K-1..K-4`), ZERO host paths (`/home/`, `shahid`), ZERO em dashes (`—`), ZERO secrets.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/README.md` -> require `0` failures and `0` warnings!
3. **Generate & Verify Release `SHA256SUMS`:**
   - Inside `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/`, confirm zero `__pycache__` / `*.pyc` / `.DS_Store`, then generate `SHA256SUMS` over all regular files (sorted, relative paths, excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes 100%.
4. **Verify `deliverable/` Study Directory:**
   - Re-run `deliverable/` CPU unit tests across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES=""`), remove any `__pycache__`, update `deliverable/README.md` (verify `apros --dupes --strict` `0/0`) and `deliverable/SHA256SUMS` (verify `sha256sum -c SHA256SUMS` 100%).
   - Verify ZERO weight files (`.safetensors`, `.bin`, `.pt`, `.pth`, `.gguf`) exist anywhere inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/`.
5. **Update Final Report (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/ASTRA_GPU_STRIKE16_REPORT.md`):**
   - Update verdict from `PENDING_DISK_CHECK` to **`PROMOTE`** (if and only if every check above passes 100%).
   - Include: exact `fit drift` diagnosis and fix (from `compare.log` / `deliverable/stage.py`), exact cold on-disk reload numbers (`max_logit_diff`, KL/PPL/Top-1/24-of-24, paired `tok/s` + NVML), `test_cpu.py` & `verify_gpu.py` RCs, `SHA256SUMS` counts for BOTH `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` and `deliverable/`, and `apros --dupes --strict` `0/0` receipts.
