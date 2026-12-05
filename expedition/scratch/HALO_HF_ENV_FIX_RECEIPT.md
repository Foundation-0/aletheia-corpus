# Receipt: HALO HF Upload Container Env Fix (`_UPLOAD_IMAGE_ENV["HF_HUB_OFFLINE"] = "0"`, `$0` Local)

- **Worker:** `halo-hf-env-fix` (Swarm `#6807`)
- **Date (UTC):** `2026-12-05T18:19Z`
- **Spend:** **`$0.00`** (`0` live Modal containers, `0` live Hugging Face calls, `0` live White Circle calls)
- **Repository / Branch:** `Foundation-0/wc-opti`, branch `feat/orthtriad-qsi-gate-p441`
- **Local Commit SHA (NOT pushed):** `dc632e9ce5ebe3402b4b9e21bf1004a20a62a913` (parent `bf15640819f0b1e0c5d22f1346df1c4cd638b98d`)
- **Modified Files ONLY (`2` files, `+52/-0`):** `scripts/modal_halo_hf_upload.py` (`+1/-0`), `tests/test_halo_batched_eval_and_hf_upload.py` (`+51/-0`)
- **Untouched Cleared Files Confirmed:** `scripts/modal_halo_orthtriad_h200.py` (`a233a6401714b4f54fb573607ba61f9aca54ab3c81579d35bd8d1fcf28916e91`), `scripts/modal_halo_eval_h200.py` (`d976bdff216db210d7cbe212edf358080edd66b511cebee3960e3a7a60835d6a`), `src/wc_opti/eval_orthtriad_wc.py` (`9148d2347e745221b216eff7e9f36fdf168e68ef6d9ebeb04e97e532231c55e6`), `tests/test_halo_coentry2_and_eval.py` (`767df72b7faaa93ba245dbe5a09ab3a449b146e13e4fa12af8cdb92018ec8af4`)
- **Working Tree & Disjointness:** `wc-opti` `dirty=0`, `PYCACHE=0`, `WEIGHTS=0`, `HALO_PRIVATE_TRACKED=0`; `wc-showcase#1` untouched (`c027fc8`, clean).

---

## 1. Root Cause & Surgical Fix (`1`-Line Container Env Override)

1. **Why live upload failed (`ap-uBE4DvA404amLstehsCSiL`):**
   - `scripts/modal_halo_hf_upload.py:2474` initialized `_UPLOAD_IMAGE_ENV = build_image_env(include_pythonpath=True)` (`scripts/modal_halo_orthtriad_h200.py:820`), which sets `"HF_HUB_OFFLINE": "1"` for offline training/eval containers.
   - `upload_cpu_image` applies `.env(_UPLOAD_IMAGE_ENV)` before Python starts; `huggingface_hub.constants` (`v2.4.0`, and identical `httpx` hook in `hopper-1.3.0`) caches `HF_HUB_OFFLINE = _is_true(os.environ.get("HF_HUB_OFFLINE") or os.environ.get("TRANSFORMERS_OFFLINE"))` at **module import time**, so `api.create_repo()` raised `OfflineModeIsEnabled`.
2. **Surgical 1-line fix (`scripts/modal_halo_hf_upload.py:2475`):**
   - Added `_UPLOAD_IMAGE_ENV["HF_HUB_OFFLINE"] = "0"` immediately after `build_image_env(include_pythonpath=True)` and before `assert_no_mount_paths_in_image_env` / `assert_local_posix_temp_env`.
   - Verified `build_image_env()` returns a fresh dict per call, so training (`mho._IMAGE_ENV`) and eval (`mhe._EVAL_IMAGE_ENV`) remain strictly `"HF_HUB_OFFLINE": "1"` and `"TRANSFORMERS_OFFLINE": "1"`.
   - Verified `huggingface_hub.constants` import-time behavior in isolated `python3 -I -B` subprocesses: with `_UPLOAD_IMAGE_ENV` (`HF_HUB_OFFLINE="0"`, `TRANSFORMERS_OFFLINE="1"`, `HF_HUB_DISABLE_TELEMETRY` unset), Python evaluates `"0" or "1" -> "0"` at import time, yielding `HF_HUB_OFFLINE=False`, `is_offline_mode()=False`, `HF_HUB_DISABLE_TELEMETRY=False` (non-offline flags `TMPDIR=/tmp`, `TEMP=/tmp`, `TMP=/tmp`, `PYTHONDONTWRITEBYTECODE=1`, `PYTHONPATH` intact). No function-body `os.environ` hack is needed (and setting `os.environ` post-import would be ineffective if already imported; Modal image `.env(_UPLOAD_IMAGE_ENV)` sets `"0"` before Python starts).
3. **Unit test (`tests/test_halo_batched_eval_and_hf_upload.py` — `test_upload_image_env_online_hf_while_preserving_offline_train_eval`):**
   - Asserts `_UPLOAD_IMAGE_ENV["HF_HUB_OFFLINE"] == "0"`, `mho.build_image_env(include_pythonpath=True/False)["HF_HUB_OFFLINE"] == "1"`, `mho._IMAGE_ENV["HF_HUB_OFFLINE"] == "1"`, `mhe._EVAL_IMAGE_ENV["HF_HUB_OFFLINE"] == "1"`, non-offline flags & `/tmp` invariants, `.env(_UPLOAD_IMAGE_ENV)` wiring, and isolated `huggingface_hub.constants` import-time `0 0 0` vs `1 1 0` checks (`$0`, `0` network calls).

---

## 2. Verification Proof (`$0.00`, `0` Live Cloud Calls)

Executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` via `$HOME/.venvs/aletheia-gpu/bin/python3` (`huggingface_hub 2.4.0`):

- **`3x -I -B` + `-I -O -B` + `-I -B -W error` HALO + OrthTriad Unittest Suite (`46/46 OK` per pass, `0` skipped, `PYCACHE=0`):**
  - `test_halo_*.py`: `20/20 OK` x 3 `-I -B` (`6.998s`, `7.666s`, `7.934s`), `-I -O -B`: `20/20 OK` (`6.979s`), `-I -B -W error`: `20/20 OK` (`7.442s`).
  - `test_orthtriad_*.py`: `26/26 OK` x 3 `-I -B` (`12.446s`, `12.371s`, `11.575s`), `-I -O -B`: `26/26 OK` (`18.481s`), `-I -B -W error`: `26/26 OK` (`11.802s`).
  - System `python3 -I -B` (`test_halo_batched_eval_and_hf_upload.py`): `8/8 OK` (`2.849s`, `0` skipped).
  - Legacy Track-1 `test_opti_*.py`: `17/22 OK` (`5` pre-existing `<150` LoC / regex-on-`tests/` checks unchanged from `bf156408`; `0` new failures).
- **`2/2` Uploader `--dry-run` with Live Verified Eval Reports (`3x` bit-identical across `-I -B`, `-I -O -B`, `-I -B -W error`):**
  - Both targets pass `rc=0`, `overall_pass: true`, `heldout_eval_attached: true`, `network_calls: 0`, `modal_containers_launched: 0`, `live_spend_usd: "0.00"` (neither requires omitting `--eval-summary-json`; both live reports carry `schema: "orthtriad_wc_eval_report.v1"`, `status: "COMPLETED_LIVE_EVAL"`, `overall_pass: true`, `truncation_gate_passed: true`, and `zero_leakage_verified: true`):
    - **`flagship1`** + `$HOME/Projects/expedition/scratch/live_halo_eval_and_hf_upload/vol_flagship1_full/eval_report.json` (`32b1475e52f750d5548ba9c765b7b2791a82be7d747e105bb1de22e41dddc1cd`): `rc=0`, `stdout_sha=01cfe8c05c3c42da41aec9ac51955fc38841f3c55b9ac25c8798eced5bea0ced`, `payload_sha256=cd44b8c2c54fe3e2f4b3a134777b97045a75a022dc8f3c743beaa3172eaa9925`.
    - **`coentry2`** + `$HOME/Projects/expedition/scratch/live_halo_eval_and_hf_upload/vol_coentry2_full/eval_report.json` (`843f21dc033185d61c9ff06bb094b56a1fbaf1f466cf1fd147f4cccfa612a224`): `rc=0`, `stdout_sha=6ff932790192a869b98e99b2f1f6f976dd3ec3f9d33023c03e38e5dbea9f7a05`, `payload_sha256=e53824459369ca460578fc66df0f1ecef8d149d1158054798372c6adcf8a41dd` (honestly records `0/113 -> 1/113` OrthTriad, `37/51 -> 32/51` false quarantine, `0/51` benign utility).
- **Modal Offline Load Check (`$HOME/.local/share/uv/tools/modal/bin/python -I -B`):**
  - `MODAL_PROFILE=ahraz-arifuddin`: loaded `app=halo-lora-hf-upload` (`_UPLOAD_IMAGE_ENV["HF_HUB_OFFLINE"]=="0"`, `_EVAL_IMAGE_ENV["HF_HUB_OFFLINE"]=="1"`, `_IMAGE_ENV["HF_HUB_OFFLINE"]=="1"`, `rc=0`).
  - `MODAL_PROFILE=mlabs`: rejected fail-closed (`ERR_FORBIDDEN_MODAL_PROFILE`).
- **Single-Path `aletheia audit-check --safety-scan` & SHA-256 Inventory (`wc-opti @ dc632e9c`):**

| Target | Lines | SHA-256 | `audit-check --safety-scan` |
| :--- | ---: | :--- | :---: |
| `scripts/modal_halo_hf_upload.py` | 2,694 | `39c2445281fee36a434dc940f65a076fe8b3417f115813062dfe4c43528ca0e0` | **`PASS`** (`safety=0`, `leaks=0`, `bare_assert=0`) |
| `tests/test_halo_batched_eval_and_hf_upload.py` | 1,833 | `6f5516d0ce1a5f19bac8d10f76a0f5424d2ac6473db8e999859568a90d32d03f` | **`PASS`** (`safety=0`, `leaks=0`, `bare_assert=0`) |
| Repo `$HOME/Projects/wc-opti` | 354 files | `dc632e9ce5ebe3402b4b9e21bf1004a20a62a913` | **`PASS`** (`safety=0`, `leaks=0`, `bare_assert=0`, `crlf=0`, `pycache=0`, `symlinks=0`) |
