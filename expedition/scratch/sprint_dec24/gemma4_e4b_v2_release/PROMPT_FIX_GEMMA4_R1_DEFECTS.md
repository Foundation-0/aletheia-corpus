# Fix Blinded-Audit P0/P1 Defects in Gemma-4-E4B-it HF Staging (Pre-R2 Re-Audit)

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!

Our independent blinded cross-family audit flagged 3 P0/P1 defects in `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/`. Fix EVERY ONE of them cleanly (do NOT upload live yet — we must pass Blinded R2 Audit first!):

## Defects to Fix
1. **P0 — `LICENSE` has `Copyright 2026 Alibaba Cloud` at line 190!!**
   - Inspect Google's actual upstream `google/gemma-4-E4B-it` snapshot in `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/` (check `LICENSE` / `README.md` in `models--google--gemma-4-E4B-it/snapshots/*/`).
   - Replace `LICENSE` with the exact upstream Apache-2.0 license text (WITHOUT any Alibaba Cloud copyright!) matching `google/gemma-4-E4B-it`, AND confirm `NOTICE_UPSTREAM_LICENSE.txt` and `README.md` YAML frontmatter (`license: apache-2.0`, `base_model: google/gemma-4-E4B-it`, add `library_name: transformers` or appropriate tag, fix `license_link` if upstream is pure Apache-2.0 vs Gemma terms — match Google's exact upstream `google/gemma-4-E4B-it` card!).
2. **P1 — Unsupported LUT4/WikiText-2 table in `README.md:114-124` + rounding mismatch (`30.68` vs `30.6953`):**
   - EVERY single number in `README.md` MUST be backed by a primary receipt file present INSIDE `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/`.
   - Either:
     - (a) Copy the clean Gemma-4 out-of-sample comparison JSON receipt from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike3_lut4_inversion/` into `tier2_cuda_metal_ih4/` (scrubbed of any `/home/` paths or internal IDs, and ensure EVERY number in `README.md` matches that receipt to exact decimal precision, e.g. `30.70` or `30.6953`!), OR
     - (b) Remove the external LUT4 table from `README.md` and keep `README.md` 100% strictly grounded in `eval_r1_fused_receipt.json`, `quant_manifest.json`, and `cliff_predictor_receipt.json` (which is cleaner and avoids any external discrepancy!). Option (b) is cleaner unless the comparison receipt is completely self-contained and clean; choose whichever passes 100% verbatim audit with ZERO unsupported numbers!
   - Also check the minor P2 items: reconcile top-level peak NVML (`2943 MiB`) vs decode-window (`2931 MiB`) clearly, avoid claiming "8 GiB" unless stated as "NVIDIA GeForce RTX 3080 Laptop GPU (8 GiB VRAM)" transparently, and check `gemma4_spheremap.py:265` BF16 note.
3. **P1 — Explicit NVML GPU Board-Power Disclaimer (`README.md:57-70`):**
   - Add an unmistakable, explicit disclaimer right in the Energy / NVML section: NVML measures GPU board power only (not CPU, DRAM, display, cooling, or wall-socket system power), collected on an uncontrolled laptop thermal/power state — report `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` verbatim from `eval_r1_fused_receipt.json` with this explicit disclaimer!
4. **Do NOT touch `chat_template.jinja`** (that is Google's unmodified upstream tokenizer file — leave upstream tokenizer files bit-identical!).
5. **Re-seal & Dry-Run Verify:**
   - Regenerate `SHA256SUMS` over ALL files in `tier2_cuda_metal_ih4/` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes 100%.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/README.md --dupes --strict` -> MUST return `0` failures / `0` warnings!
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/publish_hf_artifact.sh --dry-run ...` (exact flags per `aletheia-hf-publish/SKILL.md`) -> MUST return `DRY_RUN_COMPLETE=PASS`!
   - Write a concise receipt (`<=15` lines) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gemma4_e4b_v2_release/FIX_R1_RECEIPT.md`.
