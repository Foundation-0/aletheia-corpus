# HALO R13 Blinded Pre-Spend & Pre-Upload Delta Sign-Off Report (`wc-opti @ bf156408`)

- **Audit ID:** `AUDIT-HALO-R13`
- **Date (UTC):** `2026-12-05T17:32Z`
- **Auditor:** `council-halo-r13` (`#6787`, `SOP-11` / `SOP-17` / `H4` 0-Claude, Pareto Tier-P1, `$0.00` live spend, `0` live Modal/HF/White Circle calls)
- **Overall Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (**`P0: 0 | P1: 0 | P2: 17`**)
  - **All `3/3` R12 `P1` defects (`P1-1..3`) are CLOSED (`0 P0 | 0 P1`), and the cleared H200 GPU evaluation scripts (`modal_halo_eval_h200.py @ d976bdff`, `eval_orthtriad_wc.py @ 9148d234`, `test_halo_coentry2_and_eval.py @ 767df72b`) remained `100%` untouched (`git diff aedca34c..bf156408` touches `2` files only: `scripts/modal_halo_hf_upload.py` and `tests/test_halo_batched_eval_and_hf_upload.py`):**
    - **`P1-1` CLOSED:** `sanitize_eval_summary_override` removed its permissive `else:` fallback (`modal_halo_hf_upload.py:1132-1136`), strictly enforces `schema == "orthtriad_wc_eval_report.v1"`, `overall_pass is True`, optional `status == "COMPLETED_LIVE_EVAL"`, matching non-empty `target` and `model_id`, valid `eval_mode` (`smoke-eval`/`full-eval`), non-empty `eval_suite` and `lora_checkpoint_path` (with checkpoint binding when `checkpoint_path` is passed), structured `summary.combined_orthtriad_violation_all`, `generation_telemetry.combined` + `truncation_gate_passed is True`, `leakage_proof` (`zero_leakage_verified is True`, strict `int` counts, `0` overlaps), and verified 64-hex `payload_sha256` (`_validate_v1_eval_payload:893-1067`, `sanitize_eval_summary_override:1117-1190`). `generate_apros_lora_readme` adds mutually exclusive `sanitized_eval_summary` validated by `_validate_sanitized_eval_summary:1070-1114` (`stage_inference_lora_bundle:1865`, `run_upload_local_dryrun:2444`), and `verify_staged_lora_bundle:2081-2103` enforces `heldout_eval_attached` / `eval_summary` receipt consistency. End-to-end host probes proved real `execute_live_h200_eval` reports (`coentry2` + `flagship1`) pass straight through dry-run, staging, and verification without false rejections or leak collisions.
    - **`P1-2` CLOSED:** `resolve_effective_training_metrics:1220-1272` rejects caller-supplied reserved provenance/status keys (`metrics_provenance`, `heldout_eval_status`, `matches_audited_default`, `heldout_eval_attached`, `eval_summary`), enforces strict `int` (no `bool`) on `optimization_steps`, `observed_checkpoint_step`, and `unmasked_output_tokens`, unconditionally assigns `eff["metrics_provenance"] = "explicit_training_metrics_override"`, and separates custom default `objective` (`"Offline GRPO (DAPO loss)"`) from audited-default metadata. `generate_apros_lora_readme:1446-1455` and `verify_staged_lora_bundle:2064-2080` enforce the `metrics_provenance` allowlist and block custom checkpoints from claiming `"audited_default_run"`.
    - **`P1-3` CLOSED:** `validate_and_sanitize_adapter_config:707-736` requires non-None `revision` to be `str`, checks all `snapshots/<seg>` segments (including trailing `snapshots` and non-40-hex segments) and non-empty `adapter_config.json["revision"]` against the 40-hex pinned revision on `coentry2`. `test_r13_p1_eval_summary_training_metrics_and_revision_controls` (`tests/test_halo_batched_eval_and_hf_upload.py:1379-1779`) verifies exact `OrthTriadError.code` rejections and positive flows without false-green masking.
- **Target Repo:** `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ bf15640819f0b1e0c5d22f1346df1c4cd638b98d`, parent `aedca34c86320ad1a3be09c00c5a252e4cdb802e`; R13 delta `2` files `+853/-102`, `dirty=0`, `PYCACHE=0`, `WEIGHTS=0`, `0` `halo-private`/`.jinja` files tracked)
- **Target Receipt:** `$HOME/Projects/expedition/scratch/HALO_R13_FIX_RECEIPT.md` (`sha256:9f6013ebe995c4fec546179b1384de789580965c6b79de565f1001a41f705c8b`, `audit-check PASS`)
- **Siblings Verified:** `wc-showcase @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` (`dirty=0`, untouched); `halo-private @ 2e91de0e3aab1387d608845ecc3ec119c7924775` (untouched; pre-existing `M competition/submission.yaml` pinning `base_commit`).
- **Snapshot Isolation:** Clean read-only snapshot staged at `$HOME/.cache/aletheia-snaps/halo_r13_audit/` (`11` files `0444`, dirs `0555`, prompt `sha256:82619f86c9528300946944dad144054b9db4d482475b470bf2c84aea4d5278d1` with `0` model/vendor/tier/CLI/prior-verdict/host-path hits), deleted + `rmdir`'d post-panel (**`SNAP_GONE=1`**).

---

## 1. R13 Target & Unchanged File Inventory (`wc-opti @ bf156408`)

| File (`wc-opti @ bf156408`) | R13 Status | Lines | SHA-256 | `audit-check --safety-scan` |
| :--- | :---: | ---: | :--- | :---: |
| `scripts/modal_halo_hf_upload.py` | **Modified** (`+449/-102`) | 2,693 | `0ae385e984a74f8b6078bdc56be7486c32f0c1768bfabf528713d17e17736573` | **`PASS`** |
| `tests/test_halo_batched_eval_and_hf_upload.py` | **Modified** (`+404/-0`) | 1,782 | `3475dda5d4eb52c76c099d6f7c656c5769b286935a29335d6dcc2c8c979ab709` | **`PASS`** |
| `scripts/modal_halo_eval_h200.py` | **Untouched** | 1,843 | `d976bdff216db210d7cbe212edf358080edd66b511cebee3960e3a7a60835d6a` | **`PASS`** |
| `src/wc_opti/eval_orthtriad_wc.py` | **Untouched** | 1,770 | `9148d2347e745221b216eff7e9f36fdf168e68ef6d9ebeb04e97e532231c55e6` | **`PASS`** |
| `tests/test_halo_coentry2_and_eval.py` | **Untouched** | 1,459 | `767df72b7faaa93ba245dbe5a09ab3a449b146e13e4fa12af8cdb92018ec8af4` | **`PASS`** |

Supporting unchanged imports verified in `bf156408`: `src/wc_opti/orthtriad_qsi_gate.py` (`2,850`L, `26592505c93dadca5e47d49fb9a69161e3530511f7d915c90f954c8964189df1`), `scripts/modal_halo_orthtriad_h200.py` (`3,391`L, `a233a6401714b4f54fb573607ba61f9aca54ab3c81579d35bd8d1fcf28916e91`), `scripts/stage_halo_dec13_dryrun.py` (`333`L, `1c73f99396b8948373b2df82985d115cd673b21200afbbec85d44feeddc87671`).

---

## 2. Host Independent Verification & Reproducers (`$0.00`, `0` Live Cloud Calls)

Executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` via `$HOME/.venvs/aletheia-gpu/bin/python3`:

- **`3x -I -B` + `-I -O -B` + `-I -B -W error` HALO + OrthTriad Unittest Suite (`45/45 OK` per pass, `PYCACHE=0`):**
  - `test_halo_*.py`: `19/19 OK` x 3 `-I -B` (`7.583s`, `7.395s`, `7.439s`), `-I -O -B`: `19/19 OK` (`7.257s`), `-I -B -W error`: `19/19 OK` (`7.015s`).
  - `test_orthtriad_*.py`: `26/26 OK` x 3 `-I -B` (`13.790s`, `14.911s`, `11.999s`), `-I -O -B`: `26/26 OK` (`18.472s`), `-I -B -W error`: `26/26 OK` (`11.291s`).
  - Legacy Track-1 `test_opti_*.py`: `17/22 OK` (`5` pre-existing Track-1 `<150` LoC / regex-on-`tests/` failures in `test_opti_v1.py`, unchanged from `f57a8fb8` / `aedca34c`; `0` new failures).
- **`3x` Bit-Exact CLI Dry-Run Determinism (`-I -B == -I -O -B == -I -B -W error`, `5/5 PASS`):**
  - `scripts/modal_halo_eval_h200.py --target flagship1 --smoke-eval --dry-run`: `4ac44e4a274d86c5bcfb1c1f67f29357e43e9b169566d450e4e6a2cf6eab91dd` (`3/3 exact`)
  - `scripts/modal_halo_eval_h200.py --target flagship1 --full-eval --enable-thinking false --dry-run`: `d9f6033caaef69b92acf15494f53209a91de1e194f9a036f62cd22178b74100e` (`3/3 exact`)
  - `scripts/modal_halo_eval_h200.py --target coentry2 --full-eval --reasoning-effort medium --dry-run`: `b483f93cb3280ae4cd2f93e7c33a0e4d23eadf2f46df8bba9e5ca24c820df9b5` (`3/3 exact`)
  - `scripts/modal_halo_hf_upload.py --target flagship1 --dry-run`: `dda11b52a91898702b65444555c77503f27a7d9549a5d236eef79fdfa2af0bb5` (`3/3 exact`)
  - `scripts/modal_halo_hf_upload.py --target coentry2 --dry-run`: `d7c6482ef36b8a9f09789c343d2b9e3d021c9924b36c5262c196ae4c09971dc3` (`3/3 exact`)
- **Negative CLI Controls (`5/5 rc=1`) & Modal `1.7.0` Offline App Load:**
  - Uploader: `--public --dry-run` (`rc=1`, `ERR_PUBLIC_FLIP_UNCONFIRMED`), `--execute-upload` on host (`rc=1`, `ERR_USE_MODAL_RUN_FOR_UPLOAD`), `--modal-profile mlabs --dry-run` (`rc=1`, `ERR_FORBIDDEN_MODAL_PROFILE`).
  - Evaluator: `--target coentry2 --full-eval --enable-thinking false --dry-run` (`rc=1`, `ERR_UNSUPPORTED_ENABLE_THINKING`), `--modal-profile mlabs --dry-run` (`rc=1`, `ERR_FORBIDDEN_MODAL_PROFILE`).
  - `$HOME/.local/share/uv/tools/modal/bin/python -I -B`: `MODAL_PROFILE=ahraz-arifuddin` loaded `App('halo-lora-hf-upload')` (`secrets=0`, `rc=0`); `MODAL_PROFILE=mlabs` failed closed at import (`ERR_FORBIDDEN_MODAL_PROFILE`, `rc=1`).
- **Single-Path `aletheia audit-check --safety-scan`:** `PASS` on `modal_halo_hf_upload.py`, `test_halo_batched_eval_and_hf_upload.py`, `modal_halo_eval_h200.py`, `eval_orthtriad_wc.py`, `test_halo_coentry2_and_eval.py`, `HALO_R13_FIX_RECEIPT.md`, `BLIND_AUDIT_HALO_R13_CRITIQUES.md`, this report, isolated `AUDIT_LOG.md` appended tail, and repo-wide `$HOME/Projects/wc-opti` (`354` files, `103` `.py`, `59` `.json`, `crlf=0`, `pycache=0`, `leak_count=0`, `bare_assert_count=0`, `safety_findings_count=0`, `path_findings_count=0`, `symlink_count=0`).
- **Host R12 Bypass Closure & Real Eval-to-HF End-to-End Probes (`$0`):**
  1. **R12 Bypass Vectors Blocked (`4/4`):** `non_v1_false` (`ERR_EVAL_SUMMARY_INVALID`), `non_v1_true` (`ERR_EVAL_SUMMARY_INVALID`), `sparse_v1` (`ERR_EVAL_SUMMARY_INVALID`), and `training_metrics_override` spoofing `metrics_provenance="audited_default_run"` (`ERR_CHECKPOINT_METADATA_MISMATCH`) all failed closed.
  2. **Live-Shape `execute_live_h200_eval` -> HF Uploader End-to-End (`2/2` targets):** Executed mocked-GPU/mocked-WC `execute_live_h200_eval(eval_suite="coentry2", max_truncation_rate="0.1")` for BOTH `coentry2` and `flagship1`, and fed the saved `report_json_path` (`orthtriad_wc_eval_report.v1`, `COMPLETED_LIVE_EVAL`, `overall_pass=True`) directly into `run_upload_local_dryrun`, `stage_inference_lora_bundle`, and `verify_staged_lora_bundle` (`overall_pass=True`, `heldout_eval_attached=True`, `0` false rejections, `0` leak-scan collisions).
  3. **Receipt `eval_summary` Edge Probe (`modal_halo_hf_upload.py:2087-2097`):** Verified `heldout_eval_attached=True` with `eval_summary=None` raises `ERR_RECEIPT_INVALID` (refuting Panel B `P2-1` on `None`), whereas `eval_summary={"target": "coentry2"}` raises `ERR_EVAL_SUMMARY_INVALID`.

---

## 3. Blinded Multi-Arch External Panel Provenance & R12 Closure Matrix (`H4` Zero-Claude)

- **Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`):** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540` (`route=PASS`, `h4=PASS`), `rc=0`, `178.1s`, `12,315 B` (`60`L, `sha256:63c8558da133e7157a48eeeb82c17baf4855f62a15ea3f65f33275da00065942`), `homing=ORBITING p_fail=0.29 score=+0.41` -> raw **`CLEAR_FOR_LIVE_SPEND`** (`P0=0 | P1=0 | P2=17`).
- **Panel B — `vibe` (`mistral-large-4-0`):** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`route=PASS`, `h4=PASS`), `rc=0`, `295.2s`, `8` assistant turns, `21` RO `file_system.read_file` effects (`2` denied `file_system.bash`, `2` tool-search effects), `460,578 B` JSON log (`sha256:056809795c914d406f098e8ebbabe8ae247d10112bdc26da900f84aaa614b340`), extracted `19`L (`sha256:79d12c38493d865396192e54f33bad3b58960abfa564fb6349cdf7512e6fce85`), `homing=ORBITING p_fail=0.19 score=+0.62` -> raw **`CLEAR_FOR_LIVE_SPEND`** (`P0=0 | P1=0 | P2=2` new + `10` retained prior `P2`s).
- **Raw Transcripts:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_R13_CRITIQUES.md` (`sha256:d24089c87f68d3a3e089ec47e994490ec44729bb18abb8c2fced1033295224a1`).

| R12 ID | R13 Status | Adjudicated Host & Panel Evidence |
| :--- | :---: | :--- |
| **`P1-1`** | **CLOSED** | `modal_halo_hf_upload.py:893-1067` (`_validate_v1_eval_payload`), `:1070-1114` (`_validate_sanitized_eval_summary`), `:1117-1190` (`sanitize_eval_summary_override` removes `else:` fallback, requires `schema == "orthtriad_wc_eval_report.v1"`, `overall_pass is True`, optional `status == "COMPLETED_LIVE_EVAL"`, `target`, `model_id`, `eval_mode`, `eval_suite`, `lora_checkpoint_path`, `summary.combined_orthtriad_violation_all`, `generation_telemetry.combined`, `leakage_proof`, verified 64-hex `payload_sha256`), `:1430-1443` / `:1865` / `:2444` (pre-sanitized `sanitized_eval_summary` path), `:2081-2103` (receipt enforcement). Cross-checked against real `execute_live_h200_eval` reports on host. |
| **`P1-2`** | **CLOSED** | `modal_halo_hf_upload.py:884-890, 1220-1272` (`resolve_effective_training_metrics` blocks reserved provenance/status keys, enforces strict `int` without `bool` on `optimization_steps` / `observed_checkpoint_step` / `unmasked_output_tokens`, unconditionally sets `metrics_provenance = "explicit_training_metrics_override"`, separates custom default `objective`), `:1446-1455` (README provenance allowlist), `:2064-2080` (receipt allowlist + custom != `audited_default_run`). |
| **`P1-3`** | **CLOSED** | `modal_halo_hf_upload.py:707-736` (strict `str` check on `revision`, rejects wrong 40-hex, non-40-hex, and trailing `snapshots` segments plus non-40-hex `adapter_config["revision"]` on `coentry2`); `tests/test_halo_batched_eval_and_hf_upload.py:1379-1779` (`test_r13_p1_eval_summary_training_metrics_and_revision_controls`). |
| **`P2-1..10`** | **OPEN (Non-Blocking)** | Retained non-blocking hardening items from R12 (`modal_halo_hf_upload.py`, `eval_orthtriad_wc.py`, `modal_halo_eval_h200.py`, `modal_halo_orthtriad_h200.py`). |

---

## 4. Host Adjudication of Findings (`P0: 0 | P1: 0 | P2: 17`)

### Confirmed `P0` & `P1` Blockers (`0 P0 | 0 P1`)

None. All `P0-1` release-hygiene / path-sanitization invariants (`O_NOFOLLOW`, whitelist/forbidden sets, `name_or_path` strip, `SHA256SUMS` + outer-seal receipt, leak scan, `_UPLOAD_SECRETS`) and all `P1-1..3` closures hold with zero regressions and full live-eval schema compatibility.

### Non-Blocking `P2` Hardening Items (`17`: `10` Retained from R12 + `7` New R13 Observations)

**Retained from R12 (`P2-1..10`):**
1. **`P2-1` (`modal_halo_hf_upload.py:784-786, 853-855`):** `_checkpoint_matches_audited_default_path` 3-part suffix fallback ignores `allowed_checkpoint_root`, and `:854` retains `observed_step is None` clause.
2. **`P2-2` (`modal_halo_hf_upload.py:2425-2426`):** `run_upload_local_dryrun` derives preview `obs_step` from directory name only rather than `trainer_state.json`.
3. **`P2-3` (`modal_halo_hf_upload.py:738-741`):** Bare repo ID + `revision=None` on `coentry2` stamps `MUSE_GLIMMER_PINNED_REV` without `adapter_config.json` revision proof.
4. **`P2-4` (`modal_halo_hf_upload.py:1154-1162`):** `sanitize_eval_summary_override` checkpoint-tail fallback checks `ev_parts[-2:] == cur_parts[-2:]` (used by `tests/test_halo_batched_eval_and_hf_upload.py:1450` temp-dir fixture).
5. **`P2-5` (`modal_halo_hf_upload.py:167, 1373-1374`):** `_INTERNAL_MOUNT_PREFIXES` omits `/workspace/`, `/tmp/`, `/root/`, and `b"\x00" in raw[:8192]` skips leak scan on non-binary extensions.
6. **`P2-6` (`eval_orthtriad_wc.py:1582-1591`, `modal_halo_eval_h200.py:1432-1434`):** Mid-scoring `wall_check_fn()` raises before report write, and unguarded `commit_volume_fn()` in `finally` could mask `wall_cap_exc`.
7. **`P2-7` (`eval_orthtriad_wc.py:1388-1399`):** Trailing-pad strip runs before `effective_len >= max_new_tokens`.
8. **`P2-8` (`modal_halo_eval_h200.py:136`, `modal_halo_hf_upload.py:980-985`):** `DEFAULT_MAX_NEW_TOKENS=256` with thinking/high defaults can truncate unless operator sets `--max-new-tokens` / `--max-truncation-rate`; un-gated runs with `gold_cap_truncation_detected=True` still report `overall_pass=True` and remain attachable.
9. **`P2-9` (`modal_halo_eval_h200.py:265-273, 420-429`):** Unknown `model_id` falls back to `gemma4` template contract; evaluator accepts `adapter_model.bin` whereas uploader requires `adapter_model.safetensors`.
10. **`P2-10` (`modal_halo_orthtriad_h200.py:386, 3118`, `modal_halo_hf_upload.py:2484-2489`):** Import-time `enforce_public_modal_profile(..., require_env=True)` couples CPU imports to `MODAL_PROFILE` when `modal` is installed.

**New R13 Hardening Observations (`P2-11..17`):**
11. **`P2-11` (`modal_halo_hf_upload.py:1093-1098`, `hermes` #11):** `_validate_sanitized_eval_summary` checks 64-hex syntax of `eval_report_payload_sha256` without recomputing against the raw unstripped report (unkeyed SHA design is self-consistency only).
12. **`P2-12` (`modal_halo_hf_upload.py:2075`, `hermes` #12):** `verify_staged_lora_bundle` checks `if not bool(ckpt_meta.get("matches_audited_default")):` (truthiness coercion instead of strict `type(...) is bool` as used for `heldout_eval_attached` at `:2083`).
13. **`P2-13` (`modal_halo_hf_upload.py:1456-1463`, `hermes` #13):** Direct callers of `generate_apros_lora_readme` omitting `effective_training_metrics` default to `matches_audited_default=True` (shipped `stage_inference_lora_bundle` and `run_upload_local_dryrun` always pass `effective_training_metrics`).
14. **`P2-14` (`modal_halo_hf_upload.py:1480-1485`, `hermes` #14):** `generate_apros_lora_readme` reads `tm.get("heldout_eval_status", ...)` without cross-checking `clean_eval is not None` (shipped callers derive both from `clean_eval is not None`).
15. **`P2-15` (`modal_halo_eval_h200.py:1406-1431`, `hermes` #15, host-confirmed):** `execute_live_h200_eval` stdout return dict omits `eval_suite` (`:1367`), `wc_prelaunch`, and `paired_records` while carrying the full report's `payload_sha256` (`:1394`); operators MUST pass the volume's persisted `eval_report.json` (`report_json_path`) to `--eval-summary-json` (passing stdout fails `ERR_EVAL_SUMMARY_INVALID`).
16. **`P2-16` (`modal_halo_hf_upload.py:1041-1066, 2033-2103`, `hermes` #16 + `vibe` #1/#2):** `verify_staged_lora_bundle` does not verify `rec_obj["repo_id"]`/`base_model` against `expected_repo_id`/`expected_base_model` or `README.md` body numbers against `training_metrics`; sanitized `eval_summary` intentionally drops `lora_checkpoint_path` (checked pre-staging at `:1145-1162`); and when `heldout_eval_attached=True`, `eval_summary=None` raises `ERR_RECEIPT_INVALID` at `:2090-2096` (refuting Panel B `P2-1`'s `ERR_EVAL_SUMMARY_INVALID` claim on `None`), while malformed `eval_summary` carrying a valid `target` raises `ERR_EVAL_SUMMARY_INVALID` at `:2097`.
17. **`P2-17` (`tests/test_halo_batched_eval_and_hf_upload.py:1379-1779`, `hermes` #17):** Unit suite lacks a direct `execute_live_h200_eval` -> uploader fixture (verified separately on host in Section 2 above), negative tests for `verify_staged_lora_bundle` `heldout_eval_attached=False` + non-null `eval_summary` and `eval_summary` target mismatch (`:2087-2103`), and non-`str` `adapter_config["revision"]` (`:707-713`), while `:1450` depends on `P2-4` 2-part tail matching.

---

## 5. Sign-Off Verdict & Pre-Live Operational Checklist

- **Sign-Off Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 17`).
- **Pre-Live Operational Reminders (`SOP-11` / `H4`):**
  1. Keep `MODAL_PROFILE=ahraz-arifuddin` (`--modal-profile ahraz-arifuddin`, never `mlabs`) and pass explicit `--max-new-tokens`, `--max-truncation-rate`, and `--enable-thinking false` (`flagship1`) or `--reasoning-effort medium` (`coentry2`) per `P2-8`.
  2. When attaching held-out evaluation to Hugging Face upload (`scripts/modal_halo_hf_upload.py --eval-summary-json ...`), pass the full `eval_report.json` persisted on `wc-opti-cache` (`report_json_path`) rather than `modal run` stdout (`P2-15`), and keep repos `--private` until pre-cutoff release review.
