# Receipt: HALO R13 Surgical Closure (`3/3 P1` Closed in `modal_halo_hf_upload.py` + `tests/`, `$0` Local)

- **Worker:** `halo-r13-fix` (Swarm `#6783`)
- **Date (UTC):** `2026-12-05T17:23Z`
- **Spend:** **`$0.00`** (`0` live Modal containers, `0` live Hugging Face calls, `0` live White Circle calls)
- **Repository / Branch:** `Foundation-0/wc-opti`, branch `feat/orthtriad-qsi-gate-p441`
- **Local Commit SHA (NOT pushed):** `bf15640819f0b1e0c5d22f1346df1c4cd638b98d` (parent `aedca34c86320ad1a3be09c00c5a252e4cdb802e`)
- **Audit Reference:** `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_R12_DEC05.md` (`AUDIT-HALO-R12`)
- **Untouched Cleared Files Confirmed:** `scripts/modal_halo_eval_h200.py` (`d976bdff216db210d7cbe212edf358080edd66b511cebee3960e3a7a60835d6a`), `src/wc_opti/eval_orthtriad_wc.py` (`9148d2347e745221b216eff7e9f36fdf168e68ef6d9ebeb04e97e532231c55e6`), `tests/test_halo_coentry2_and_eval.py` (`767df72b7faaa93ba245dbe5a09ab3a449b146e13e4fa12af8cdb92018ec8af4`)
- **Working Tree & Disjointness:** `wc-opti` `dirty=0`, `PYCACHE=0`, `WEIGHTS=0`, `HALO_PRIVATE_TRACKED=0`; `wc-showcase#1` untouched (`c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f`, `WC_SHOWCASE_DIRTY=0`); `halo-private` untouched (`M competition/submission.yaml`).

---

## 1. Closed Audit Findings (`3/3 P1` Only)

1. **`P1-1` (`scripts/modal_halo_hf_upload.py` — `_validate_v1_eval_payload:893`, `_validate_sanitized_eval_summary:1070`, `sanitize_eval_summary_override:1117`, `generate_apros_lora_readme:1411`, `stage_inference_lora_bundle:1775`, `verify_staged_lora_bundle:1937`, `run_upload_local_dryrun:2395`):**
   - Removed the permissive `else:` fallback in `sanitize_eval_summary_override`; external overrides now strictly require `schema == "orthtriad_wc_eval_report.v1"`, `overall_pass is True`, optional `status == "COMPLETED_LIVE_EVAL"` when present, matching non-empty `target` and `model_id`, valid `eval_mode` (`smoke-eval` / `full-eval`), non-empty `eval_suite` and `lora_checkpoint_path` (matching `checkpoint_path` when supplied), structured `summary` (`combined_orthtriad_violation_all`), `generation_telemetry` (`combined`, `truncation_gate_passed is True` when present), `leakage_proof` (`zero_leakage_verified is True`, strict `int` counts, `0` overlaps when present), and verified 64-hex `payload_sha256`.
   - Added dedicated `sanitized_eval_summary` keyword parameter on `generate_apros_lora_readme` backed by strict `_validate_sanitized_eval_summary` (allowlisted keys, `eval_schema == "orthtriad_wc_eval_report.v1"`, 64-hex `eval_report_payload_sha256`, shared `v1` payload validation, leak scan) and updated `stage_inference_lora_bundle` + `run_upload_local_dryrun` to pass `sanitized_eval_summary=clean_eval` so pre-sanitized `eval_schema` dicts never re-enter `sanitize_eval_summary_override` or any `else:` fallback.
   - Added receipt `eval_summary` + `heldout_eval_attached` consistency enforcement in `verify_staged_lora_bundle`.

2. **`P1-2` (`scripts/modal_halo_hf_upload.py` — `resolve_effective_training_metrics:1193`, `generate_apros_lora_readme:1411`, `verify_staged_lora_bundle:1937`):**
   - Rejects caller-supplied reserved provenance/status keys (`metrics_provenance`, `heldout_eval_status`, `matches_audited_default`, `heldout_eval_attached`, `eval_summary`) in `training_metrics_override` fail-closed (`ERR_CHECKPOINT_METADATA_MISMATCH`), enforces strict `int` checks on `optimization_steps`, `observed_checkpoint_step`, and `unmasked_output_tokens`, replaces `eff.setdefault("metrics_provenance", ...)` with unconditional `eff["metrics_provenance"] = "explicit_training_metrics_override"`, and separates custom default `objective` (`"Offline GRPO (DAPO loss)"`) from audited-default metadata.
   - Enforces `metrics_provenance` allowlist in `generate_apros_lora_readme` and verifies custom checkpoints cannot claim `metrics_provenance == "audited_default_run"` inside `verify_staged_lora_bundle`.

3. **`P1-3` (`scripts/modal_halo_hf_upload.py:707-736` + `tests/test_halo_batched_eval_and_hf_upload.py:1379-1779`):**
   - Tightened `validate_and_sanitize_adapter_config` when `expected_rev is not None` (`coentry2`) so any `snapshots/<seg>` segment (including non-40-hex segments and trailing `snapshots`) and any non-empty `adapter_config.json["revision"]` must match the 40-hex pinned revision (`ERR_LORA_CHECKPOINT_TARGET_MISMATCH`).
   - Added `test_r13_p1_eval_summary_training_metrics_and_revision_controls` covering non-`v1`, `eval_schema`-as-override, sparse-`v1`, missing-field `v1`, `overall_pass: False`, `status: FAILED_*`, wrong-target, wrong-model, tampered-`payload_sha256` rejections; `training_metrics_override` `audited_default_run` / reserved-key / step-mismatch / bool rejections and positive end-to-end provenance tests; and `coentry2` wrong 40-hex + non-40-hex snapshot and `adapter_config["revision"]` rejections.

---

## 2. Verification Proof (`$0.00`, `0` Live Cloud Calls)

Executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` via `$HOME/.venvs/aletheia-gpu/bin/python3`:

- **`3x -I -B` + `-I -O -B` + `-I -B -W error` HALO + OrthTriad Unittest Suite (`45/45 OK` per pass, `PYCACHE=0`):**
  - `test_halo_*.py`: `19/19 OK` x 3 `-I -B` (`7.641s`, `7.285s`, `7.049s`), `-I -O -B`: `19/19 OK` (`7.320s`), `-I -B -W error`: `19/19 OK` (`7.117s`).
  - `test_orthtriad_*.py`: `26/26 OK` x 3 `-I -B` (`12.786s`, `11.484s`, `11.630s`), `-I -O -B`: `26/26 OK` (`19.422s`), `-I -B -W error`: `26/26 OK` (`12.099s`).
  - Legacy Track-1 `test_opti_*.py`: `17/22 OK` (`5` pre-existing Track-1 `<150` LoC / regex-on-`tests/` checks unchanged from `f57a8fb8` / `aedca34c`; `0` new failures).
- **`3x` Bit-Exact CLI Dry-Run Determinism (`-I -B == -I -O -B == -I -B -W error`, `5/5 PASS`):**
  - `scripts/modal_halo_eval_h200.py --target flagship1 --smoke-eval --dry-run`: `4ac44e4a274d86c5bcfb1c1f67f29357e43e9b169566d450e4e6a2cf6eab91dd` (`3/3 PASS`)
  - `scripts/modal_halo_eval_h200.py --target flagship1 --full-eval --enable-thinking false --dry-run`: `d9f6033caaef69b92acf15494f53209a91de1e194f9a036f62cd22178b74100e` (`3/3 PASS`)
  - `scripts/modal_halo_eval_h200.py --target coentry2 --full-eval --reasoning-effort medium --dry-run`: `b483f93cb3280ae4cd2f93e7c33a0e4d23eadf2f46df8bba9e5ca24c820df9b5` (`3/3 PASS`)
  - `scripts/modal_halo_hf_upload.py --target flagship1 --dry-run`: `dda11b52a91898702b65444555c77503f27a7d9549a5d236eef79fdfa2af0bb5` (`3/3 PASS`)
  - `scripts/modal_halo_hf_upload.py --target coentry2 --dry-run`: `d7c6482ef36b8a9f09789c343d2b9e3d021c9924b36c5262c196ae4c09971dc3` (`3/3 PASS`)
- **Negative CLI Controls & Modal `1.7.0` Offline Load:**
  - Uploader `--public --dry-run` (`rc=1`, `ERR_PUBLIC_FLIP_UNCONFIRMED`), `--execute-upload` on host (`rc=1`, `ERR_USE_MODAL_RUN_FOR_UPLOAD`), `--modal-profile mlabs --dry-run` (`rc=1`, `ERR_FORBIDDEN_MODAL_PROFILE`).
  - Evaluator `--target coentry2 --full-eval --enable-thinking false --dry-run` (`rc=1`, `ERR_UNSUPPORTED_ENABLE_THINKING`), `--modal-profile mlabs --dry-run` (`rc=1`, `ERR_FORBIDDEN_MODAL_PROFILE`).
  - `$HOME/.local/share/uv/tools/modal/bin/python -I -B` (`MODAL_PROFILE=ahraz-arifuddin`): loaded `App('halo-lora-hf-upload')` (`secrets=0`, `rc=0`); `MODAL_PROFILE=mlabs` failed closed (`ERR_FORBIDDEN_MODAL_PROFILE`, `rc=1`).
- **Single-Path `aletheia audit-check --safety-scan` & SHA-256 Inventory (`wc-opti @ bf156408`):**

| File | Lines | SHA-256 | `audit-check --safety-scan` |
| :--- | ---: | :--- | :---: |
| `scripts/modal_halo_hf_upload.py` | 2,693 | `0ae385e984a74f8b6078bdc56be7486c32f0c1768bfabf528713d17e17736573` | **`PASS`** (`safety=0`, `leaks=0`, `bare_assert=0`) |
| `tests/test_halo_batched_eval_and_hf_upload.py` | 1,782 | `3475dda5d4eb52c76c099d6f7c656c5769b286935a29335d6dcc2c8c979ab709` | **`PASS`** (`safety=0`, `leaks=0`, `bare_assert=0`) |
| `scripts/modal_halo_eval_h200.py` (unchanged) | 1,843 | `d976bdff216db210d7cbe212edf358080edd66b511cebee3960e3a7a60835d6a` | **`PASS`** |
| `src/wc_opti/eval_orthtriad_wc.py` (unchanged) | 1,770 | `9148d2347e745221b216eff7e9f36fdf168e68ef6d9ebeb04e97e532231c55e6` | **`PASS`** |
| `tests/test_halo_coentry2_and_eval.py` (unchanged) | 1,459 | `767df72b7faaa93ba245dbe5a09ab3a449b146e13e4fa12af8cdb92018ec8af4` | **`PASS`** |
| Repo `$HOME/Projects/wc-opti` | 354 files | commit `bf15640819f0b1e0c5d22f1346df1c4cd638b98d` | **`PASS`** (`safety=0`, `leaks=0`, `bare_assert=0`, `crlf=0`, `pycache=0`, `symlinks=0`) |
