# Brief: Surgical 1-Line Fix in `modal_halo_hf_upload.py` (`_UPLOAD_IMAGE_ENV["HF_HUB_OFFLINE"] = "0"`) + Unit Test (`$0`)

## Root Cause (`#6806`)
In `Foundation-0/wc-opti @ bf156408`:
- `scripts/modal_halo_hf_upload.py:2474` builds `_UPLOAD_IMAGE_ENV = build_image_env(include_pythonpath=True)` (`modal_halo_orthtriad_h200.py:820`), which sets `"HF_HUB_OFFLINE": "1"` for offline training/eval containers.
- Inside the live upload container (`ap-uBE4DvA404amLstehsCSiL`), `api.create_repo()` (`:2342`) failed fail-closed with `OfflineModeIsEnabled`.

## Objective (`$0`, ZERO live Modal/HF/WC calls!)
1. In `scripts/modal_halo_hf_upload.py` ONLY (do NOT modify `modal_halo_orthtriad_h200.py`, `modal_halo_eval_h200.py`, or `eval_orthtriad_wc.py`!):
   - Explicitly override `"HF_HUB_OFFLINE": "0"` (and verify `HF_HUB_DISABLE_TELEMETRY` / non-offline flags are safe) inside `_UPLOAD_IMAGE_ENV` ONLY!
   - Also check whether the upload function body needs `os.environ["HF_HUB_OFFLINE"] = "0"` guard or if Modal image env suffices — check `huggingface_hub.constants.HF_HUB_OFFLINE` import-time behavior (IMPORTANT: `huggingface_hub.constants` caches `HF_HUB_OFFLINE` at import time from `os.environ`, so setting `"HF_HUB_OFFLINE": "0"` in `_UPLOAD_IMAGE_ENV` BEFORE Python starts guarantees `HF_HUB_OFFLINE == False` at import time!).
2. In `tests/test_halo_batched_eval_and_hf_upload.py`:
   - Add a deterministic unit test asserting `_UPLOAD_IMAGE_ENV["HF_HUB_OFFLINE"] == "0"` AND verifying the training/eval `build_image_env()` STILL preserves `"HF_HUB_OFFLINE": "1"`!
3. Verify (`$0`):
   - `git diff --stat` touches ONLY `scripts/modal_halo_hf_upload.py` and `tests/test_halo_batched_eval_and_hf_upload.py`.
   - `3x -I -B` full `wc-opti` unittest suite + `-O`/`-W error` -> `0` failures.
   - `2/2` uploader `--dry-run` checks attaching the LIVE verified eval reports (`scratch/live_halo_eval_and_hf_upload/vol_flagship1_full/eval_report.json @ 32b1475e` & `.../vol_coentry2_full/eval_report.json @ 843f21dc`) -> `RC=0`! (Check whether both pass `overall_pass: true` or if one needs `--eval-summary-json` omitted — report exact `dry-run` behavior!)
   - Single-path `audit-check --safety-scan PASS`, `0` `halo-private` tracked, `WEIGHTS=0`, `PYCACHE=0`, `wc-showcase#1` untouched.
   - Commit cleanly on `wc-opti` `feat/orthtriad-qsi-gate-p441` (DO NOT push yet until verified!), write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HALO_HF_ENV_FIX_RECEIPT.md`.
   - In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (new `wc-opti` SHA, `_UPLOAD_IMAGE_ENV` check, live eval-report dry-run compatibility, receipt path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
