# Brief: HALO R12 Surgical Fix (`1 P0 | 3 P1` from `AUDIT_HALO_R11_DEC05.md`, `$0` Local)

## Objective
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HALO_R11_DEC05.md` and surgically close **ALL `1 P0 + 3 P1`** (plus high-value `P2`s) in `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ f57a8fb8`, `$0`, `0` live Modal/HF/WC calls, `0` `halo-private` tracked!).

## Required Closures
1. **`P0-1` (`modal_halo_hf_upload.py:962-965`):**
   - Rewrite/sanitize `adapter_config.json` during staging so `base_model_name_or_path` is strictly rewritten from any container path (`/hf_cache/...`, `/opti_vol/...`, local paths) to the verified canonical Hugging Face repo ID (`base_model_repo_id`, e.g., `google/gemma-4-31b-it` / `Muse/...` matching the checkpoint spec) AND assert the original `base_model_name_or_path` matches the expected model family (fail-closed on family mismatch!) before staging + hashing `SHA256SUMS` + running the leak check!
2. **`P1-1` (`modal_halo_eval_h200.py:1291-1293`):**
   - Fail CLOSED (never `COMPLETED_LIVE_EVAL`) when `--max-truncation-rate` is configured and `per_item_generation_meta` is missing, empty, or shorter than expected item count!
3. **`P1-2` (`modal_halo_hf_upload.py:426-467,757-819`):**
   - Verify checkpoint step/base metadata against the staged checkpoint directory (do NOT silently hardcode step count / eval-pending status if mismatched) and cleanly support an optional verified `--eval-summary-json` / `eval_summary_override` so post-eval live Base-vs-LoRA metrics can be embedded cleanly into the HF model card and `verification_receipt.json`!
4. **`P1-3` (Test fixture & coverage):**
   - Include realistic container-path `base_model_name_or_path` (e.g., `/hf_cache/models--...` and `/opti_vol/...`) in uploader unit tests, verifying rewrite to canonical HF repo ID, fail-closed rejection of mismatched base model family, and fail-closed `P1-1` missing-meta truncation gate!
5. **High-value `P2`s** from `AUDIT_HALO_R11_DEC05.md` where clean & low-risk.

## Mandatory Verification (`$0`, ZERO live cloud calls)
- Run `3x -I -B` full `wc-opti` unittest suite + `-O`/`-W error` HALO tests -> bit-exact deterministic, `0` failures.
- Run `3x` deterministic `--dry-run` checks for eval & uploader.
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on all modified scripts & receipt.
- Confirm `0` `halo-private` files tracked, `WEIGHTS=0`, `PYCACHE=0`, `wc-showcase#1` untouched.
- Commit cleanly on `wc-opti` `feat/orthtriad-qsi-gate-p441` (DO NOT push yet), write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HALO_R12_FIX_RECEIPT.md`.
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (new `wc-opti` SHA, `P0/P1` closure summary, test counts, receipt path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
