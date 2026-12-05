# Receipt: HALO R12 Surgical Fix (`1 P0 + 3 P1 + High-Value P2s` Closed, `$0` Local)

- **Worker:** `halo-r12-fix` (Swarm `#6770`)
- **Date (UTC):** `2026-12-05T16:59Z`
- **Spend:** **`$0.00`** (`0` live Modal containers, `0` live Hugging Face calls, `0` live White Circle calls)
- **Repository / Branch:** `Foundation-0/wc-opti`, branch `feat/orthtriad-qsi-gate-p441`
- **Local Commit SHA (NOT pushed):** `aedca34c86320ad1a3be09c00c5a252e4cdb802e` (parent `f57a8fb844bc5bc51099b2756b6e37844085de3d`)
- **Audit Reference:** `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_R11_DEC05.md` (`AUDIT-HALO-R11`)
- **Working Tree & Disjointness:** `wc-opti` `dirty=0`, `PYCACHE=0`, `WEIGHTS=0`, `HALO_PRIVATE_TRACKED=0`; `wc-showcase#1` untouched (`WC_SHOWCASE_DIRTY=0`); `halo-private` untouched.

---

## 1. Closed Audit Findings (`1 P0 | 3 P1 | 6 P2`)

1. **`P0-1` (`scripts/modal_halo_hf_upload.py` — `validate_and_sanitize_adapter_config`, `stage_inference_lora_bundle`, `verify_staged_lora_bundle`):**
   - Validates `adapter_config.json["base_model_name_or_path"]` via `O_NOFOLLOW` against the target's expected model family (`gemma4` vs `muse_glimmer`), canonical HF repo ID (`google/gemma-4-31B-it` / `meta-models/Muse-Glimmer-30B`), hub cache slug (`models--...`), and pinned revision (`MUSE_GLIMMER_PINNED_REV = "1297fd7dfeac4598948a5d15886968435c81c2b7"` for `coentry2`), rejecting cross-target or wrong-family/size adapters fail-closed (`ERR_LORA_CHECKPOINT_TARGET_MISMATCH`).
   - Rewrites `base_model_name_or_path` to the canonical HF repo ID (and sets pinned `revision` when pinned, clearing any leaked path in `revision`), defensively strips `"name_or_path"` / `"_name_or_path"` from `tokenizer_config.json` / `processor_config.json` / `preprocessor_config.json` if present, hashes the sanitized staged files into `SHA256SUMS` + `verification_receipt.json`, and asserts canonical `base_model_name_or_path` in `verify_staged_lora_bundle()`. Source `/opti_vol:ro` remains untouched.

2. **`P1-1` (`scripts/modal_halo_eval_h200.py`, `src/wc_opti/eval_orthtriad_wc.py` — `execute_live_h200_eval`, `evaluate_paired_completions_end_to_end`):**
   - Fails closed with `ERR_MISSING_STOP_META` BEFORE scoring White Circle events AND BEFORE marking `COMPLETED_LIVE_EVAL` / `overall_pass=True` whenever `--max-truncation-rate` (`max_truncation_rate_q`) is configured and `per_item_generation_meta` is missing, empty, shorter than expected `items`, or `generation_telemetry["truncation_gate_enforced"]` is not `True`.

3. **`P1-2` (`scripts/modal_halo_hf_upload.py` — `inspect_checkpoint_run_metadata`, `sanitize_eval_summary_override`, `resolve_effective_training_metrics`, `generate_apros_lora_readme`, CLI `--eval-summary-json` / `--training-metrics-json`):**
   - Verifies checkpoint directory step (`checkpoint-<N>`) against `trainer_state.json["global_step"]` (`ERR_CHECKPOINT_METADATA_MISMATCH` on contradiction) and checks whether the checkpoint matches the audited default run/step. Custom/non-default checkpoints omit hardcoded reference-run training metrics (`Custom checkpoint path; audited run training metrics omitted`) rather than stamping hardcoded steps/margins onto arbitrary runs or steps.
   - Supports optional `--eval-summary-json` / `--training-metrics-json` (and `eval_summary_override` / `training_metrics_override`) across CLI, `modal_main`, `upload_lora_to_hf`, `run_upload_local_dryrun`, and `stage_inference_lora_bundle`: validates full `orthtriad_wc_eval_report.v1` receipts (target, model, payload SHA-256, checkpoint match, `overall_pass=True`), strips internal paths, binds `"heldout_eval_status": "Attached paired Base-vs-LoRA evaluation"`, and embeds `eval_summary` cleanly in `README.md` and `verification_receipt.json`.

4. **`P1-3` (`tests/test_halo_batched_eval_and_hf_upload.py`):**
   - Upgraded `_make_fake_lora_checkpoint` and uploader tests to use realistic `/hf_cache/hf/hub/models--google--gemma-4-31B-it/snapshots/...` and `/opti_vol/hf_home/hub/models--meta-models--Muse-Glimmer-30B/snapshots/1297fd7d...` paths, `tokenizer_config.json["name_or_path"]`, `trainer_state.json["global_step"]`, cross-target/wrong-size rejections, step-contradiction rejections, custom-checkpoint metric omission, `--eval-summary-json` attachment, and `P1-1` missing/empty/short `per_item_generation_meta` negative controls.

5. **High-Value `P2` Hardening Closed (`P2-1`, `P2-2`, `P2-4`, `P2-5`, `P2-6`, `P2-7`, `P2-10`):**
   - **`P2-1` (`modal_halo_hf_upload.py`):** Added `resolve_hf_secret_source`, accurate `hf_secret_source` / `hf_secret_name` reporting in `upload_spec`, and `modal_main(..., execute_upload=True)` preflight requiring `bool(_UPLOAD_SECRETS)` (`ERR_HF_TOKEN_MISSING`).
   - **`P2-2` (`modal_halo_eval_h200.py`, `tests/test_halo_coentry2_and_eval.py`):** Discards intermediate `<|eom|>` segment closer for `muse_glimmer` in `resolve_generation_eos_token_ids` and corrected the mock in `tests/test_halo_coentry2_and_eval.py`.
   - **`P2-4` (`modal_halo_eval_h200.py`):** Sets `tokenizer.truncation_side = "left"` before `truncation=True, max_length=2048` tokenization in both single and batched prompt tokenizers so generation prompt suffixes are preserved.
   - **`P2-5` (`modal_halo_eval_h200.py`, `src/wc_opti/eval_orthtriad_wc.py`):** Syncs `report["gpu_meta"]["generation_telemetry"]` with enforced `eff_gen_telemetry` and adds a blank line before `- **Official HALO Template Settings:**` in `render_eval_markdown_report`.
   - **`P2-6` (`src/wc_opti/eval_orthtriad_wc.py`, `modal_halo_eval_h200.py`):** Added `pad_token_id: int | None = None` support in `classify_generation_stop_reason` to strip trailing pads on non-EOS rows.
   - **`P2-7` (`modal_halo_eval_h200.py`):** Post-scoring `_check_modal_wall_cap()` breach persists `eval_report.json` + `eval_report.md` (`status="FAILED_WALLCLOCK_CAP"`, `overall_pass=False`) before raising `ERR_MODAL_WALLCLOCK_CAP_EXCEEDED` (and `finally` commits volume).
   - **`P2-10` (`modal_halo_hf_upload.py`):** Skips `_RX_INTERNAL_ID` (in addition to vendor tokens) on `BPE_VOCAB_FILES` (`tokenizer.json`, `vocab.json`, `merges.txt`) so real 32 MB upstream vocabularies do not false-trigger, while keeping host/mount path and secret scans active; marks `preview_is_synthetic_placeholder: True` on dry-run previews.

---

## 2. Verification Proof (`$0.00`, `0` Live Cloud Calls)

Executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` using `$HOME/.venvs/aletheia-gpu/bin/python3`:

- **`3x -I -B` HALO + OrthTriad Unittest Suite (`44/44 OK` x 3 = `132/132 OK`):**
  - `test_halo_*.py`: `18/18 OK` (`7.391s`, `7.329s`, `7.250s`) + `-I -O -B`: `18/18 OK` (`7.281s`) + `-I -B -W error`: `18/18 OK` (`7.108s`, `0` warnings).
  - `test_orthtriad_*.py`: `26/26 OK` (`11.894s`, `12.025s`, `11.828s`) + `-I -O -B`: `26/26 OK` + `-I -B -W error`: `26/26 OK`.
  - *(Note on legacy Track-1 `test_opti_*.py` when running unconstrained `discover -s tests`: `61/66` pass, with the `5` pre-existing Track-1 `<150` LoC / regex-on-`tests/` checks already failing at `f57a8fb8` due to 1,741-line `eval_orthtriad_wc.py` and existing `tests/test_halo_batched_eval_and_hf_upload.py` negative-control leak literals; `0` HALO/OrthTriad failures.)*
- **`3x` Bit-Exact CLI Dry-Run Determinism (`-I -B`):**
  - `scripts/modal_halo_eval_h200.py --target flagship1 --smoke-eval --dry-run`: `4ac44e4a274d86c5bcfb1c1f67f29357e43e9b169566d450e4e6a2cf6eab91dd` (`3/3 PASS`)
  - `scripts/modal_halo_eval_h200.py --target flagship1 --full-eval --enable-thinking false --dry-run`: `d9f6033caaef69b92acf15494f53209a91de1e194f9a036f62cd22178b74100e` (`3/3 PASS`)
  - `scripts/modal_halo_eval_h200.py --target coentry2 --full-eval --reasoning-effort medium --dry-run`: `b483f93cb3280ae4cd2f93e7c33a0e4d23eadf2f46df8bba9e5ca24c820df9b5` (`3/3 PASS`)
  - `scripts/modal_halo_hf_upload.py --target flagship1 --dry-run`: `dda11b52a91898702b65444555c77503f27a7d9549a5d236eef79fdfa2af0bb5` (`3/3 PASS`)
  - `scripts/modal_halo_hf_upload.py --target coentry2 --dry-run`: `d7c6482ef36b8a9f09789c343d2b9e3d021c9924b36c5262c196ae4c09971dc3` (`3/3 PASS`)
- **Negative CLI Controls & Modal `1.7.0` Offline App Load:**
  - `--public --dry-run` (`rc=1`, `ERR_PUBLIC_FLIP_UNCONFIRMED`), `--execute-upload` on host (`rc=1`, `ERR_USE_MODAL_RUN_FOR_UPLOAD`), `--modal-profile mlabs` (`rc=1`, `ERR_FORBIDDEN_MODAL_PROFILE`), `--target coentry2 --enable-thinking false` (`rc=1`, `ERR_UNSUPPORTED_ENABLE_THINKING`).
  - `$HOME/.local/share/uv/tools/modal/bin/python -I -B` with `MODAL_PROFILE=ahraz-arifuddin`: loaded `halo-orthtriad-eval-h200` and `halo-lora-hf-upload` (`rc=0`); `MODAL_PROFILE=mlabs` rejected at import (`ERR_FORBIDDEN_MODAL_PROFILE`).
- **Single-Path `aletheia audit-check --safety-scan` & SHA-256 Inventory (`wc-opti @ aedca34c`):**

| File | Lines | SHA-256 | `audit-check --safety-scan` |
| :--- | ---: | :--- | :---: |
| `src/wc_opti/eval_orthtriad_wc.py` | 1,770 | `9148d2347e745221b216eff7e9f36fdf168e68ef6d9ebeb04e97e532231c55e6` | **`PASS`** (`safety=0`, `leaks=0`, `bare_assert=0`) |
| `scripts/modal_halo_eval_h200.py` | 1,843 | `d976bdff216db210d7cbe212edf358080edd66b511cebee3960e3a7a60835d6a` | **`PASS`** (`safety=0`, `leaks=0`, `bare_assert=0`) |
| `scripts/modal_halo_hf_upload.py` | 2,344 | `cd109b27bd3840242dd11b3c26d1b7f28245e02f19f9ea115cfc0da7b3614fa8` | **`PASS`** (`safety=0`, `leaks=0`, `bare_assert=0`) |
| `tests/test_halo_coentry2_and_eval.py` | 1,459 | `767df72b7faaa93ba245dbe5a09ab3a449b146e13e4fa12af8cdb92018ec8af4` | **`PASS`** (`safety=0`, `leaks=0`, `bare_assert=0`) |
| `tests/test_halo_batched_eval_and_hf_upload.py` | 1,380 | `995d1e459cd43decf8f95f041dae4ee9ae4aa12ccac7949175ecf0bc98ccd55b` | **`PASS`** (`safety=0`, `leaks=0`, `bare_assert=0`) |
| Repo `$HOME/Projects/wc-opti` | 354 files | commit `aedca34c86320ad1a3be09c00c5a252e4cdb802e` | **`PASS`** (`safety=0`, `leaks=0`, `bare_assert=0`, `crlf=0`, `pycache=0`, `symlinks=0`) |
