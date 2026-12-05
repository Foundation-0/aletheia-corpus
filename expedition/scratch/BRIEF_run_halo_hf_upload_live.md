# Brief: LIVE Modal->HF `private=True` Stripped LoRA Uploads — HALO Flagship #1 & Co-Entry #2 (`wc-opti @ dc632e9c`)

## Context & Authorization
- **PI explicitly greenlit** uploading our HALO fine-tuned LoRA adapters to Hugging Face (keeping **`private=True`** until pre-cutoff `2026-12-10 22:59 UTC` flip per HALO competition rules `#6739`).
- `wc-opti @ dc632e9ce5ebe3402b4b9e21bf1004a20a62a913` is R13-cleared + `+1/-0` `_UPLOAD_IMAGE_ENV["HF_HUB_OFFLINE"] = "0"` fix (`46/46 OK`, `2/2` `--dry-run` PASS with both live eval reports attached!).

## Hard Guardrails
- **ZERO edits to `wc-opti`!** Execute exact `dc632e9c`.
- **Modal Profile:** **`ahraz-arifuddin` ONLY** (NEVER `mlabs`!). Confirm `modal app list = []` on BOTH profiles at end.
- **HF Visibility:** **`private=True` STRICTLY** on BOTH repos (`--private`, NEVER `private=False` yet!).
- **Spend Cap:** `<=$1.00` Modal CPU total (expected `~$0.05`).
- **`WEIGHTS=0`** locally, **`0` secrets printed**, **`wc-showcase#1` UNTOUCHED**, `PYCACHE=0`.

## Exact Execution Steps
1. Verify `git -C [REDACTED_SECRET:unix_home_path]/Projects/wc-opti rev-parse HEAD` == `dc632e9ce5ebe3402b4b9e21bf1004a20a62a913` (`dirty=0`) and push standalone `git -C [REDACTED_SECRET:unix_home_path]/Projects/wc-opti push origin feat/orthtriad-qsi-gate-p441`.
2. Run live CPU Modal->HF upload for **Flagship #1 (`Gemma-4-31B-it` `checkpoint-256`)** with `--execute-upload --private` and `--eval-summary-json [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_halo_eval_and_hf_upload/vol_flagship1_full/eval_report.json` (`32b1475e`).
3. Run live CPU Modal->HF upload for **Co-Entry #2 (`Muse-Glimmer-30B` `checkpoint-96`)** with `--execute-upload --private` and `--eval-summary-json [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_halo_eval_and_hf_upload/vol_coentry2_full/eval_report.json` (`843f21dc`).
4. **Post-Upload Verification (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, ZERO weight downloads!):**
   - For BOTH uploaded `ahrazzle/*` repos, inspect `HfApi().model_info(repo_id)` and file listing (`siblings`):
     - Confirm `private == True` and record exact 40-char commit SHA & repo URL.
     - Confirm ONLY whitelisted inference artifacts (`adapter_config.json`, `adapter_model.safetensors`, tokenizer files if any, `README.md`, `LICENSE`, `SHA256SUMS`, `verification_receipt.json`) — **ZERO `optimizer*`/`trainer_state*`/`scheduler*`/`rng_state*`/`global_step*`**!
     - Fetch tiny JSONs ONLY (`adapter_config.json`, `verification_receipt.json`, `SHA256SUMS`, `README.md` via `hf_hub_download` into temp dir deleted before exit OR API GET, **NEVER download `.safetensors`!**) to confirm:
       - `adapter_config.json` has canonical HF `base_model_name_or_path` (ZERO `/hf_cache/` or `/opti_vol/` paths!).
       - `verification_receipt.json` has `heldout_eval_attached: true`, `0` internal IDs/host paths.
       - `README.md` has `0` internal IDs (`Track *`/`EXP-*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#6xxx`) or `[REDACTED_SECRET:unix_home_path]`.
5. Confirm `modal app list = []` on BOTH `ahraz-arifuddin` AND `mlabs`, `WEIGHTS=0` locally, `wc-opti @ dc632e9c` `dirty=0`, `wc-showcase#1` untouched, `PYCACHE=0`.
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_HALO_HF_UPLOAD_RECEIPT.md` (both repo URLs, full 40-char SHAs, file inventories, `private=True` verification, exact Modal USD spend) + append concise row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`, and run `audit-check --safety-scan --include-host-hygiene PASS`.

## Done Criteria
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (both `private=True` HF repo URLs + full 40-char SHAs, verified file counts & clean `adapter_config.json`, exact Modal USD spend, `apps=[]`, receipt path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
