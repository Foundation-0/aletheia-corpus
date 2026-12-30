# Finish Blueprint D CPU Scaffold (99% Complete — Final Verification, `SHA256SUMS_D`, and Report)

## Context
- The previous Blueprint D scaffold worker completed almost everything inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/` (`stage1_d.json`, `pilot_d_stage1.py`, `zoo_replay_d.py`, `partitions_d.json.gz`, `NOTICES.md`, `QWEN_LICENSE.txt`, `RSI_LICENSE.txt`, `checks/ast_audit.json`, `checks/r4_receipt.json`, `checks/dry_*.json`, `checks/zoo_*.json`, `checks/cpu_runtime_smoke.json`) and timed out mid-run on `checks/measured_replay_smoke.py` right before writing `SHA256SUMS_D` and `BLUEPRINT_D_SCAFFOLD_REPORT.md`.
- **Strictly CPU-only:** `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`. Do NOT touch CUDA or `verification/AUDIT_LOG.md`.

## Tasks to Complete Cleanly
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/BRIEF_SCAFFOLD_LPI420_BLUEPRINT_D.md` and inspect `blueprint_d/` & `blueprint_d/checks/` (especially `measured_replay_smoke.py`, `r4_receipt.json`, `ast_audit.json`, `cpu_runtime_smoke.json`).
2. Finish running `checks/measured_replay_smoke.py` (and if any code file was modified after `r4_receipt.json` or `ast_audit.json`, re-run `checks/audit_d.py` and `checks/verify_r4_d.py` so every receipt matches the final frozen files 100%!).
3. Verify `WEIGHTS=0` new weight files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (zero `.safetensors`/`.pt`/`.bin` added).
4. Note the BF16 runtime-output-scaling vs BF16 weight-folding nuance if `cpu_runtime_smoke.json` caught a tiny BF16 rounding difference vs exact FP32/folded evaluation (confirm `pilot_d_stage1.py` evaluates folded parity cleanly so cold reload passes `<= 1e-4` or exact `0.0`!).
5. Generate `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/SHA256SUMS_D` covering all frozen files in `blueprint_d/` and confirm `sha256sum -c SHA256SUMS_D` returns 100% PASS!
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/BLUEPRINT_D_SCAFFOLD_REPORT.md` starting on line 1 with:
   `# STATUS: READY_FOR_STAGE1_GPU`
   including:
   - Exact SHA-256 table (all frozen files, raw config + runner concatenated SHA-256, R4 dry-run 3/3 SHA-256, Post156 Zoo fixtures 3/3 SHA-256)
   - Partition provenance & zero-overlap table (18 partitions, 0 shared 64-byte substrings)
   - AST static audit summary (0 unresolved names, 0 bad signatures, 0 bare asserts, file-based JSON IPC)
   - Folding parity & VRAM / wall-time budget summary
   - Exact GPU launch command (with `sha256sum -c SHA256SUMS_D` and `host_resource_guard.py`) + offline CPU `zoo_replay_d.py --measured` command
   - Exact pending `verification/AUDIT_LOG.md` preregistration bullet ready to append pre-GPU.
