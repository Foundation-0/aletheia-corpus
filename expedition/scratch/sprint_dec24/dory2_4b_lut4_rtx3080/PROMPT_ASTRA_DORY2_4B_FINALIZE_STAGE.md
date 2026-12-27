# Dory-2.0-4B RTX 3080 — Finalize Interleaved Benchmark, Stage & Seal Release (GPT-6.3-Astra)

You are completing the finalization, staging, smoke-testing, and release sealing of **Dory-2.0-4B (`H_64 + D_64 + LUT4` vs `SphereMap-v2 IH-4` vs `BF16`)** inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_4b_lut4_rtx3080/`.

## Context
Your prior run completed all primary 590-window WikiText-2 full-test evaluations (`eval-bf16.json`, `eval-ih4.json`, `eval-lut.json`, `eval-protected.json`), all supplementary controls (`eval-raw`, `eval-loop`, `eval-metal`, `eval-rms`), all primary NVML decode runs (`decode-bf16/ih4/lut/protected/fused`), and all chat coherence checks (`chat-*`), and wrote `analyse.py`, `stage.py`, `seal.py`, and `report.py`. It timed out right as `launch.py interleave all` (PID `784742`) was finishing the interleaved thermal-drift control.

## Exact Steps to Execute
1. **Wait for Active GPU Interleave Process to Exit Cleanly (`K-06`):**
   - Check if `launch.py interleave all` (PID `784742` or any `aletheia-gpu` python process) is still running. Wait cleanly for it to finish (do NOT kill it if it is still progressing cleanly; once finished, confirm `nvidia-smi` memory used `< 50 MiB` before launching any GPU script!).
   - Confirm `interleaved.json` (or final interleaved results) is complete and consistent with `analyse.py`.
2. **Run Analysis, Release Decision, Staging & Staged Smoke Test:**
   - Run `analyse.py` to generate `eval_nvml_receipt.json` and inspect the full exact comparison across `BF16`, `Tier 2 IH-4`, `Fused IH-4`, `Gaussian LUT4`, and `LUT4 + W8 Protected` (plus supplementary controls).
   - If a winner passes release criteria, run `stage.py` to stage the EXACT scored checkpoint into `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/` (with `config.json`, `modeling_dory2.py`, `configuration_dory2.py`, `dory_lut4.py`, tokenizer files, upstream `LICENSE` / `LICENSE-APACHE-2.0.txt` / `NOTICE_UPSTREAM_LICENSE.txt`).
   - Run the independent staged-folder reload + greedy generation + perplexity/decode smoke test (ensuring GPU cleanup `memory_allocated()==0` and post-exit `nvidia-smi < 50 MiB`!).
   - Once the staged checkpoint passes smoke testing, clean up any temporary `.work/` directory inside `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/` so ONLY clean release files remain, and run `seal.py` + `report.py`.
3. **Strict Public HF Hygiene (`SOP-13` & `SOP-24`) BEFORE Sealing `SHA256SUMS`:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` so the staged `README.md` conforms 100%.
   - **CRITICAL HYGIENE FIX:** Ensure `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/README.md` (and `eval_nvml_receipt.json` / `FINDINGS.md` inside the release dir) contains:
     - **ZERO internal IDs** (remove `S63` — replace with plain technical terminology like "per-group Hadamard-weighted calibration arm"; zero `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `R4`, `Wave-*`, `Round-*`, `#45xx`).
     - **ZERO `/home/` or local host paths**, **ZERO em-dashes (`—`, U+2014)**.
     - **Real NVML metrics** (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`) PLUS the mandatory explicit NVML measurement disclaimer (board-level instantaneous GPU power telemetry, not wall-plug total system energy).
     - Complete YAML frontmatter (`base_model: nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16`, `license: apache-2.0` or matching upstream license from `NOTICE_UPSTREAM_LICENSE.txt`, `tags`, `library_name`).
     - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/README.md --dupes --strict` and ensure **0/0 PASS**!
   - Regenerate `SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/` and verify `sha256sum -c SHA256SUMS` passes 100%!
   - Verify `WEIGHTS=0` added inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (`audit.sh`) and `nvidia-smi < 50 MiB` at exit!
4. **Concise Summary (`FINDINGS.md`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_4b_lut4_rtx3080/FINDINGS.md` (`<= 35` lines): exact winner, exact 590-window WikiText-2 PPL / delta-PPL / KL / Top-1 agreement table across all models, exact RTX 3080 tok/s / peak VRAM / NVML W / J/tok / Wh (primary AND interleaved), exact staged SHA-256 & byte size, `verify_apros_gate.py` result, and `nvidia-smi` post-exit VRAM.
   - **DO NOT upload to Hugging Face Hub** — leave the verified staged directory ready for blinded cross-family audit and publishing.
