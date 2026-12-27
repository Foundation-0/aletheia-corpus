# Gemma-4-E4B-it SphereMap-v3 LUT4 on RTX 3080 — Continuation & Staging Seal

Your previous run (`ASTRA_GEMMA4_E4B_LUT4_RTX3080.log`) timed out at 2460s while `quality-ih4` was cleanly past 301 of 571 windows on the RTX 3080 (`5331 MiB, 100%` — STILL RUNNING!).

## Critical Safety Rules (`K-06` & `SOP-13`)
1. **DO NOT KILL the active `quality-ih4` GPU process!** Check `nvidia-smi --query-compute-apps=pid,used_memory --format=csv,noheader` and wait cleanly for it to exit (`nvidia-smi` drops below `50 MiB`) BEFORE starting any new GPU work!
2. Never overlap two GPU processes. Always wrap any subsequent GPU invocation (`./guarded.sh` / `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle`) cleanly.
3. Stage final weights ONLY under `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/` (`WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`).
4. Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.

## Exact Continuation Steps
1. Wait cleanly for the currently running `quality-ih4` GPU process to finish and verify `quality-ih4.json` completes all 571/571 windows AND `nvidia-smi < 50 MiB`.
2. Inspect `scoring.json`, `quality-ih4.json`, `quality-A.json`, `quality-raw.json`, and any remaining benchmark arms (`interleave` decode speed + real NVML `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` if not already completed!).
3. Complete the full apples-to-apples head-to-head decision (`BF16` vs `SphereMap-v2 IH-4` vs `SphereMap-v3 LUT4` arms) and execute `after_score.sh` (staging winner under `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/`, running the staged smoke test under `host_resource_guard.py`, generating `eval_nvml_receipt.json`, `README.md`, `FINDINGS.md`, `SHA256SUMS`, and sealing).
4. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`, then verify:
   - Root `config.json` is present in `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/` (for HF `trackDownloads`),
   - Upstream Gemma license / notice (`LICENSE` / `NOTICE`) and exact attribution to `google/gemma-4-E4B-it` are present,
   - `README.md` (HF model card) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gemma4_e4b_lut4_rtx3080/FINDINGS.md` (`<= 35` lines) BOTH pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS!), with ZERO internal IDs (`Track S*`, `S63`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `R4`, `Strike`, `Round`, `Wave`, internal script names like `audit.sh` or `after_score.sh`), ZERO `/home/` paths, ZERO em-dashes (`—`), and exact NVML disclaimer!
   - `sha256sum -c SHA256SUMS` passes 100% inside `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/`.
5. Confirm post-exit GPU VRAM `nvidia-smi < 50 MiB` and `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
6. DO NOT upload to Hugging Face yet (we will run a separate blinded cross-family audit first!). End with a concise summary table of the exact head-to-head results, staged directory SHA count, and `READY_FOR_BLINDED_AUDIT` (or `NO_WINNER` if LUT4 failed to beat `IH-4`).
