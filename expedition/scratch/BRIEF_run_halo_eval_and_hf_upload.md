# Brief: LIVE HALO Batched H200 `bs=16` Base-vs-LoRA 3-Policy WC Evals + Modal->HF `private=True` LoRA Uploads (`wc-opti @ bf156408`)

## Context & Authorization
- **PI explicitly greenlit** live HALO evaluation & Hugging Face model uploads (`wc-opti @ bf156408`, unanimous R13 **`CLEAR_FOR_LIVE_SPEND (0 P0 | 0 P1)`**!).
- **Hard Guardrails:**
  - **ZERO edits to `wc-opti`!** Execute exact R13-certified SHA `bf156408`.
  - **Modal Profile:** **`ahraz-arifuddin` ONLY** (NEVER `mlabs`!). Verify `modal app list = []` on BOTH profiles at end.
  - **HF Visibility Rule (`#6739`, HALO cutoff `2026-12-10 22:59 UTC`):** Upload BOTH LoRA repos with **`private=True`** (`--private`, NEVER `private=False` yet while iterating before Dec 10!).
  - **ZERO secrets printed/logged**, **`WEIGHTS=0`** locally, **`wc-showcase#1` UNTOUCHED**, `PYCACHE=0`.
  - **Total Live Spend Cap:** Hard ceiling `<=$12.00` Modal + `<=$25.00` WC across all steps combined (actual expected `~$2–$4` Modal + `<$5` WC).

## Exact Execution Sequence
0. **Timestamp Push (`wc-opti` `isPrivate: true`):**
   - Verify `git -C [REDACTED_SECRET:unix_home_path]/Projects/wc-opti rev-parse HEAD` starts with `bf156408` (`dirty=0`).
   - Run standalone `git -C [REDACTED_SECRET:unix_home_path]/Projects/wc-opti push origin feat/orthtriad-qsi-gate-p441` so R13-audited code is timestamped on GitHub before live runs.
1. **Stage A — Flagship #1 (`Gemma-4-31B-it` `checkpoint-256`) Batched `bs=16` Base-vs-LoRA 3-Policy WC Eval:**
   - Check exact CLI flags (`--help`) of `scripts/modal_halo_eval_h200.py` (including template flags: e.g., check default `enable_thinking` / `reasoning_effort` vs fast non-thinking or low-effort if needed, AND `NotificationTimeoutSeconds=900`!).
   - Run `--smoke-eval` (`--eval-batch-size 16`, `--max-modal-usd 1.50`) FIRST!
   - Inspect wallclock, `stop_reason` / `truncation_rate`, WC 3-policy responses (`200 OK`), and exit code (`RC=0`). If clean, run `--full-eval` (`--eval-batch-size 16`, `--max-modal-usd 4.00`) across all `113` held-out items (`226` gens) and save verified `v1` eval summary JSON!
   - *(Note: If Flagship #1 `enable_thinking=True` at `max_new_tokens=256` trips `--max-truncation-rate`, log exact `truncation_rate`, try official `--reasoning-effort low` or `--enable-thinking false` ONLY if supported by existing CLI flags without editing code, and report exact numbers honestly!)*
2. **Stage B — Co-Entry #2 (`Muse-Glimmer-30B` `checkpoint-96`) Batched `bs=16` Base-vs-LoRA 3-Policy WC Eval:**
   - Run `--smoke-eval` (`--eval-batch-size 16`, `--max-modal-usd 1.50`) FIRST!
   - If clean, run `--full-eval` (`--eval-batch-size 16`, `--max-modal-usd 4.00`) across all `113` held-out items and save verified `v1` eval summary JSON!
3. **Stage C — Modal->HF `private=True` Stripped LoRA Uploads (`WEIGHTS=0` Locally):**
   - Check exact CLI flags and default repo IDs in `scripts/modal_halo_hf_upload.py --help`.
   - For BOTH Flagship #1 (`checkpoint-256`) and Co-Entry #2 (`checkpoint-96`):
     1. Run `--dry-run` first (attaching `--eval-summary-json <path>` ONLY if that target's `v1` eval passed `overall_pass: true`; otherwise upload cleanly with honest pending/observed metrics!).
     2. Run live `--execute-upload` with **`private=True`** strictly enforced!
     3. Verify via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` `HfApi().model_info(repo_id)` that BOTH HF repos exist, have **`private == True`**, contain ONLY inference adapter artifacts + `LICENSE` + `README.md` + `SHA256SUMS` + `verification_receipt.json` (`0` `optimizer*`/`trainer_state`/`scheduler*`/`rng_state*` files!), and that `adapter_config.json` has canonical HF `base_model_name_or_path` (ZERO `/hf_cache/` or `/opti_vol/` paths!).
4. **Stage D — Strict Teardown, Hygiene & Receipt:**
   - Confirm `modal app list = []` on BOTH `ahraz-arifuddin` AND `mlabs`.
   - Confirm exact Modal USD spend & White Circle USD spend / message count, `WEIGHTS=0` locally, `wc-opti @ bf156408` `dirty=0`, `wc-showcase#1` untouched, `PYCACHE=0`.
   - Write comprehensive receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_HALO_EVAL_AND_HF_UPLOAD_RECEIPT.md` (exact Base-vs-LoRA 3-policy WC metrics, McNemar/Wilson CIs, `truncation_rate`, both private HF repo URLs + 40-char commit SHAs, exact Modal + WC USD spend) and append concise row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_HALO_EVAL_AND_HF_UPLOAD_RECEIPT.md --safety-scan --include-host-hygiene` -> `PASS`.

## Done Criteria
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (Flagship #1 & Co-Entry #2 Base-vs-LoRA 3-policy WC results + McNemar/truncation, both `private=True` HF repo IDs + SHAs, exact Modal & WC USD spend, `apps=[]`, receipt path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
