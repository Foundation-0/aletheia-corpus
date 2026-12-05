# HALO R12 Blinded Pre-Spend & Pre-Upload Delta Audit Report (`wc-opti @ aedca34c`)

- **Audit ID:** `AUDIT-HALO-R12`
- **Date (UTC):** `2026-12-05T17:12Z`
- **Auditor:** `council-halo-r12` (`#6777`, `SOP-11` / `SOP-17` / `H4` 0-Claude, Pareto Tier-P1, `$0.00` live spend, `0` live Modal/HF/White Circle calls)
- **Overall Verdict:** **`HOLD_FOR_FIX`** (**`P0: 0 | P1: 3 | P2: 10`**)
  - **R11 `P0-1`, `P1-1`, and `7` `P2`s (`P2-1/2/4/5/6/7/10`) are CLOSED (`P0 = 0`, `0` regressions on the GPU eval path):**
    - **`modal_halo_eval_h200.py` + `eval_orthtriad_wc.py` (Live H200 Eval Path):** **`0 P0 | 0 P1`**! R11 `P1-1` (`ERR_MISSING_STOP_META` fail-closed pre-scoring & pre-`COMPLETED_LIVE_EVAL`), `P2-2` (Muse `<|eom|>` exclusion), `P2-4` (`truncation_side="left"`), `P2-5` (`gpu_meta.generation_telemetry` sync + MD blank line), `P2-6` (`pad_token_id` trailing-pad strip + `raw_generated_len`), and post-scoring `P2-7` (`FAILED_WALLCLOCK_CAP` persistence + `finally` commit) are **CLOSED** (only non-blocking `P2` hardening remains).
    - **`modal_halo_hf_upload.py` (`P0-1` + `P2-1` + `P2-10` CLOSED, `P1-2` / `P1-3` PARTIAL):** Container mount paths (`/hf_cache/...`, `/opti_vol/...`) in `adapter_config.json` & `tokenizer_config.json` are validated against target family/repo/slug/revision, rewritten to canonical HF repo ID + pinned revision, stripped of `name_or_path` / `_name_or_path`, re-hashed into `SHA256SUMS` + `verification_receipt.json`, re-verified with `O_NOFOLLOW`, and leak-scanned (`BPE_VOCAB_FILES` exemption keeps path & secret scans active). **However, `3` confirmed `P1` defects (`P1-1..3`, reproduced on host)** remain in the `--eval-summary-json` / `--training-metrics-json` provenance boundary (`sanitize_eval_summary_override` permissive non-`v1` fallback + optional `v1` bindings + `generate_apros_lora_readme` re-sanitization downgrade; `resolve_effective_training_metrics` `setdefault` provenance spoofing; missing negative/override test fixtures). Fix `P1-1..3` (~55 lines) before running live HF uploads / final `CLEAR_FOR_LIVE_SPEND` sign-off.
- **Target Repo:** `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ aedca34c86320ad1a3be09c00c5a252e4cdb802e`, parent `f57a8fb844bc5bc51099b2756b6e37844085de3d`; R12 delta `5` files `+1,264/-104`, `dirty=0`, `PYCACHE=0`, `WEIGHTS=0`, `0` `halo-private`/`.jinja` files tracked)
- **Target Receipt:** `$HOME/Projects/expedition/scratch/HALO_R12_FIX_RECEIPT.md` (`sha256:4d534d72a1fa39433f20da8385115e5ae22853cebc5e813c4f9cb3aef201ad79`, `audit-check PASS`)
- **Siblings Verified:** `wc-showcase @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` (`dirty=0`, untouched); `halo-private @ 2e91de0e3aab1387d608845ecc3ec119c7924775` (untouched; pre-existing `M competition/submission.yaml` pinning `base_commit`).
- **Snapshot Isolation:** Clean read-only snapshot staged at `$HOME/.cache/aletheia-snaps/halo_r12_audit/` (`11` files `0444`, dirs `0555`, prompt `sha256:0fc82b4ca7bac6170ec2960b6bc4609fc393687e0eba1ad8c706921f113ef58c` with `0` model/vendor/tier/CLI/prior-verdict/host-path hits), deleted + `rmdir`'d post-panel (**`SNAP_GONE=1`**).

---

## 1. Target File Inventory (`5` Modified in `aedca34c`)

| File (`wc-opti @ aedca34c`) | Lines | SHA-256 | `audit-check --safety-scan` |
| :--- | ---: | :--- | :---: |
| `src/wc_opti/eval_orthtriad_wc.py` | 1,770 | `9148d2347e745221b216eff7e9f36fdf168e68ef6d9ebeb04e97e532231c55e6` | `PASS` |
| `scripts/modal_halo_eval_h200.py` | 1,843 | `d976bdff216db210d7cbe212edf358080edd66b511cebee3960e3a7a60835d6a` | `PASS` |
| `scripts/modal_halo_hf_upload.py` | 2,344 | `cd109b27bd3840242dd11b3c26d1b7f28245e02f19f9ea115cfc0da7b3614fa8` | `PASS` |
| `tests/test_halo_coentry2_and_eval.py` | 1,459 | `767df72b7faaa93ba245dbe5a09ab3a449b146e13e4fa12af8cdb92018ec8af4` | `PASS` |
| `tests/test_halo_batched_eval_and_hf_upload.py` | 1,380 | `995d1e459cd43decf8f95f041dae4ee9ae4aa12ccac7949175ecf0bc98ccd55b` | `PASS` |

Supporting unchanged imports verified in `aedca34c`: `src/wc_opti/orthtriad_qsi_gate.py` (`2,850`L, `26592505c93dadca5e47d49fb9a69161e3530511f7d915c90f954c8964189df1`), `scripts/modal_halo_orthtriad_h200.py` (`3,391`L, `a233a6401714b4f54fb573607ba61f9aca54ab3c81579d35bd8d1fcf28916e91`), `scripts/stage_halo_dec13_dryrun.py` (`333`L, `1c73f99396b8948373b2df82985d115cd673b21200afbbec85d44feeddc87671`).

---

## 2. Host Independent Verification & Reproducers (`$0.00`, `0` Live Cloud Calls)

Executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` via `$HOME/.venvs/aletheia-gpu/bin/python3`:

- **`3x -I -B` + `-O` + `-W error` Unittest Suite (`44/44 OK` per pass, `PYCACHE=0`):**
  - `test_halo_*.py`: `18/18 OK` x 3 `-I -B` (`8.076s`, `8.312s`, `8.321s`), `-I -O -B`: `18/18 OK` (`9.018s`), `-I -B -W error`: `18/18 OK` (`8.234s`).
  - `test_orthtriad_*.py`: `26/26 OK` x 3 `-I -B` (`13.347s`, `13.228s`, `12.800s`), `-I -O -B`: `26/26 OK` (`21.560s`), `-I -B -W error`: `26/26 OK` (`12.778s`).
- **`3x` Bit-Exact CLI Dry-Run Parity (`-I -B == -I -O -B == -I -B -W error`):**
  - `scripts/modal_halo_eval_h200.py --target flagship1 --smoke-eval --dry-run`: `4ac44e4a274d86c5bcfb1c1f67f29357e43e9b169566d450e4e6a2cf6eab91dd` (`3/3 PASS`)
  - `scripts/modal_halo_eval_h200.py --target flagship1 --full-eval --enable-thinking false --dry-run`: `d9f6033caaef69b92acf15494f53209a91de1e194f9a036f62cd22178b74100e` (`3/3 PASS`)
  - `scripts/modal_halo_eval_h200.py --target coentry2 --full-eval --reasoning-effort medium --dry-run`: `b483f93cb3280ae4cd2f93e7c33a0e4d23eadf2f46df8bba9e5ca24c820df9b5` (`3/3 PASS`)
  - `scripts/modal_halo_hf_upload.py --target flagship1 --dry-run`: `dda11b52a91898702b65444555c77503f27a7d9549a5d236eef79fdfa2af0bb5` (`3/3 PASS`)
  - `scripts/modal_halo_hf_upload.py --target coentry2 --dry-run`: `d7c6482ef36b8a9f09789c343d2b9e3d021c9924b36c5262c196ae4c09971dc3` (`3/3 PASS`)
- **Negative CLI Controls & Modal `1.7.0` Offline App Load:**
  - Uploader `--public --dry-run` (`rc=1`, `ERR_PUBLIC_FLIP_UNCONFIRMED`), `--execute-upload` locally (`rc=1`, `ERR_USE_MODAL_RUN_FOR_UPLOAD`), `--modal-profile mlabs --dry-run` (`rc=1`, `ERR_FORBIDDEN_MODAL_PROFILE`).
  - Evaluator `--target coentry2 --full-eval --enable-thinking false --dry-run` (`rc=1`, `ERR_UNSUPPORTED_ENABLE_THINKING`), `--modal-profile mlabs --dry-run` (`rc=1`, `ERR_FORBIDDEN_MODAL_PROFILE`), `--smoke-eval --confirm-live-spend` without `--live-modal` (`rc=0` dry-run only, `0` containers, `0` network calls).
  - `$HOME/.local/share/uv/tools/modal/bin/python -I -B`: `MODAL_PROFILE=ahraz-arifuddin` loaded `App('halo-orthtriad-eval-h200')` and `App('halo-lora-hf-upload')` (`upload_secrets=0`, `rc=0`); `MODAL_PROFILE=mlabs` failed closed at import (`ERR_FORBIDDEN_MODAL_PROFILE`, `rc=1`).
- **Single-Path `aletheia audit-check --safety-scan`:** `PASS` on all `5` delta files individually, `HALO_R12_FIX_RECEIPT.md`, `BLIND_AUDIT_HALO_R12_CRITIQUES.md`, this report, and repo-wide `$HOME/Projects/wc-opti` (`354` files / `359` safety-scanned, `103` `.py`, `59` `.json`, `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`, `safety_findings=0`, `path_findings=0`, `symlink=0`).
- **Host Functional & Adversarial Reproducers (`$0`):**
  1. **`P0-1` Real-Layout Sanitization (`PASS`):** Temporary copies mimicking real `/hf_cache/.../models--google--gemma-4-31B-it/snapshots/...` (`flagship1`, with leaked `revision: "/opti_vol/leaked_rev"`) and `/opti_vol/.../models--meta-models--Muse-Glimmer-30B/snapshots/1297fd7d...` (`coentry2`), plus `name_or_path` / `_name_or_path` in `tokenizer_config.json` / `processor_config.json`, `BPE_VOCAB_FILES` tricky tokens (`#4123`, `Wave-9`, `CS-42`), and `trainer_state.json`, staged and verified cleanly (`overall_pass=True`, `base_model_sanitized_from_local_path=True`, `matches_audited_default=True`, staging dir deleted). Cross-target, wrong-40-hex snapshot revision, extra-field mount leak, and `bool` `global_step` all failed closed; full `orthtriad_wc_eval_report.v1` attachment stripped `/opti_vol/` and `/wc_cache/` paths cleanly.
  2. **`P1-1`, `P2-2`, `P2-6` (`PASS`):** Direct `evaluate_paired_completions_end_to_end(..., max_truncation_rate_q=Fraction(0, 1))` without meta raised `ERR_MISSING_STOP_META`; `resolve_generation_eos_token_ids` stripped `<|eom|>` (`200008`) for `Muse-Glimmer-30B`; `classify_generation_stop_reason([10, 11, 12, 99, 99], max_new_tokens=5, eos_token_ids=[2], pad_token_id=99)` returned `stopped_without_eos`, `generated_token_count=3`, `raw_generated_len=5`.
  3. **Confirmed Bypass Reproducers for Remaining `P1-1`, `P1-2`, and `P2-5` (`HOLD_FOR_FIX`):**
     - `eval_summary_override={"target": "coentry2", "overall_pass": False, "fake": "claim"}` staged cleanly with `heldout_eval_attached=True` and `heldout_eval_status="Attached paired Base-vs-LoRA evaluation"` (`HERMES_P1_1_NON_V1_ACCEPTED`).
     - Sparse `eval_summary_override={"schema": "orthtriad_wc_eval_report.v1", "overall_pass": True}` staged cleanly with `0` target/model/SHA/checkpoint bindings (`HERMES_P1_1_SPARSE_V1_ACCEPTED`).
     - `training_metrics_override={"optimization_steps": 96, "metrics_provenance": "audited_default_run", "pos_minus_neg_unclamped_logp_margin_nats": "+9.999"}` published `"metrics_provenance": "audited_default_run"` (`HERMES_P1_2_PROVENANCE_SPOOF`).
     - `eval_summary_override={"note": "/workspace/halo-private/secret.py"}` passed `scan_text_for_public_leaks` (`HERMES_P2_9_WORKSPACE_LEAK`).

---

## 3. Blinded Multi-Arch External Panel Provenance & R11 Closure Matrix (`H4` Zero-Claude)

- **Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`):** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540` (`route=PASS`, `h4=PASS`), `rc=0`, `293.2s`, `11,225 B` (`63`L, `sha256:e6064b5a...`), `homing=ORBITING p_fail=0.27 score=+0.46` -> raw **`HOLD_FOR_FIX`** (`P0=0, P1=4, P2=9`).
- **Panel B — `vibe` (`mistral-large-4-0`):** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`route=PASS`, `h4=PASS`), `rc=0`, `326.1s`, `10` assistant turns, `27` RO `file_system.read_file` effects (`1` denied `bash`), `565,059 B` JSON log (`sha256:25934b53...`) -> raw **`CLEAR_FOR_LIVE_SPEND`** (`P0=0, P1=0, P2=3`).
- **Raw Transcripts:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_R12_CRITIQUES.md` (`sha256:bde40c37aea3257f3a6981166bb3115bbe86e9c97b5b12936caff9027b68ea15`).

| R11 ID | R12 Status | Adjudicated Host & Panel Evidence |
| :--- | :---: | :--- |
| **`P0-1`** | **CLOSED** | `modal_halo_hf_upload.py:649-749, 1490-1544, 1617-1666, 1702-1754`: container-path validation, canonical HF repo + pinned rev rewrite, `name_or_path` / `_name_or_path` strip, `O_NOFOLLOW` re-hash/seal/verify; verified on both `/hf_cache/` & `/opti_vol/` layouts. |
| **`P1-1`** | **CLOSED** | `modal_halo_eval_h200.py:1288-1303, 1328-1359, 1400-1405` + `eval_orthtriad_wc.py:1558-1579`: fails closed (`ERR_MISSING_STOP_META`) pre-WC scoring and pre-`COMPLETED_LIVE_EVAL` when `--max-truncation-rate` lacks complete `per_item_generation_meta` or `truncation_gate_enforced is True`. |
| **`P1-2`** | **PARTIAL** | Default-run step/`r`/`lora_alpha` checks & custom-checkpoint omission (`:777-851, 996-1012, 1188-1330`) work, **but** `sanitize_eval_summary_override` permissive fallback + `:1151` re-sanitization (`P1-1`) and `training_metrics_override` `setdefault` provenance spoof (`P1-2`) leave verification gaps. |
| **`P1-3`** | **PARTIAL** | Realistic `/hf_cache/` & `/opti_vol/` + `P1-1` negative controls added (`:275-330, 648-700, 845-1064`), **but** `0` `training_metrics_override` tests, `0` non-`v1`/sparse-`v1` eval-summary rejections, and `0` 40-hex snapshot-rev mismatch tests (`P1-3`). |
| **`P2-1/2/4/5/6/10`** | **CLOSED** | `_UPLOAD_SECRETS` / `modal_main` secret preflight (`:1783-1806, 2261-2266`), Muse `<|eom|>` exclusion (`modal_halo_eval_h200.py:664-668` + `test_halo_coentry2_and_eval.py:866-892`), `truncation_side="left"` (`:821-824, 867-870`), `gpu_meta.generation_telemetry` sync + MD blank line (`:1344-1349`, `eval_orthtriad_wc.py:1727`), `pad_token_id` strip (`:1388-1409`), `BPE_VOCAB_FILES` `_RX_INTERNAL_ID` exemption + `preview_is_synthetic_placeholder` (`:1101-1107, 2110`). |
| **`P2-7`** | **PARTIAL** | Post-scoring wall-cap breach (`:1316-1325, 1395-1399, 1432-1434`) persists `FAILED_WALLCLOCK_CAP` report + commits volume; mid-scoring loop call (`eval_orthtriad_wc.py:1582-1592`) still raises before report write (`P2-6`). |
| **`P2-3/8/9`** | **OPEN (Non-Blocking)** | Intentionally unchanged in R12 (`DEFAULT_MAX_NEW_TOKENS=256`, fallback/bin checks, import-time `MODAL_PROFILE` env check; note `hermes` erroneously marked `P2-9` closed while `modal_halo_orthtriad_h200.py:386` still enforces `require_env=True`). |

---

## 4. Host Adjudication of Findings (`P0: 0 | P1: 3 | P2: 10`)

### Confirmed `P0` Blockers (`0`)

None. Live container crash `P0-1` is completely resolved and verified.

### Confirmed `P1` Defects (`3`, Blocking Sign-Off / HF Upload)

1. **`P1-1` — `--eval-summary-json` / `sanitize_eval_summary_override` accepts unverified/failed dicts and README re-sanitizes `eval_schema` into the permissive branch (`scripts/modal_halo_hf_upload.py:872-949, 1151`, `hermes` `P1-1` + `P1-3` consolidated & reproduced):**
   - **Mechanism:** `sanitize_eval_summary_override` only runs `overall_pass is True`, `model_id`, `payload_sha256`, and `lora_checkpoint_path` checks inside `if eval_summary_override.get("schema") == "orthtriad_wc_eval_report.v1":` (`:872`), and treats `target`, `model_id`, `payload_sha256`, and `lora_checkpoint_path` as optional (`:878-908`). Any other non-empty mapping hits `else:` (`:936-943`) verbatim. Additionally, `stage_inference_lora_bundle` (`:1500, 1563`) renames `schema -> eval_schema` (`:910`) and then passes `clean_eval` to `generate_apros_lora_readme`, whose call at `:1151` always falls into `else:`.
   - **Trigger & Impact:** Passing `{"target": "coentry2", "overall_pass": False, "fake": "claim"}` or `{"schema": "orthtriad_wc_eval_report.v1", "overall_pass": True}` stamps `"heldout_eval_attached": true`, `"heldout_eval_status": "Attached paired Base-vs-LoRA evaluation"`, and `"Held-out evaluation metrics supplied from a verified paired Base-vs-LoRA evaluation receipt"` onto unverified/failed JSON (`verify_staged_lora_bundle` does not validate `eval_summary`).
   - **Fix:** Remove the permissive `else:` fallback for external inputs (allow pre-sanitized `eval_schema == "orthtriad_wc_eval_report.v1"` only when passed internally by `stage_inference_lora_bundle` / `run_upload_local_dryrun`, or pass `already_sanitized` flag), require `schema == "orthtriad_wc_eval_report.v1"` + `overall_pass is True` + non-empty `target`, `model_id`, `payload_sha256` (verified!), and `lora_checkpoint_path` (when `checkpoint_path` is provided).
2. **`P1-2` — `--training-metrics-json` / `resolve_effective_training_metrics` allows spoofing `metrics_provenance: "audited_default_run"` (`scripts/modal_halo_hf_upload.py:979-994`, `hermes` `P1-2` confirmed & reproduced):**
   - **Mechanism:** `eff = dict(training_metrics_override)` followed by `eff.setdefault("metrics_provenance", "explicit_training_metrics_override")` preserves an attacker/operator-supplied `"metrics_provenance": "audited_default_run"` (and `"heldout_eval_status"` is overwritten at `:993`, while `optimization_steps` is unchecked whenever `observed_step is None`).
   - **Fix:** Reject caller-supplied `metrics_provenance` / `heldout_eval_status` (or overwrite `eff["metrics_provenance"] = "explicit_training_metrics_override"` unconditionally instead of `setdefault`).
3. **`P1-3` — Test suite lacks negative controls for non-`v1`/sparse-`v1` eval summaries, `training_metrics_override`, and 40-hex snapshot-revision mismatches (`tests/test_halo_batched_eval_and_hf_upload.py:852-853, 1055-1064`, `hermes` `P1-4` confirmed):**
   - **Fix:** Add positive/negative tests covering `training_metrics_override` provenance enforcement, strict `v1` required fields + non-`v1` rejection, and a 40-hex wrong-snapshot `base_model_name_or_path` rejection on `coentry2`.

### Non-Blocking `P2` Hardening Items (`10`)

1. **`P2-1` (`modal_halo_hf_upload.py:772-774, 841-843`, `hermes` `P2-1`):** `_checkpoint_matches_audited_default_path` 3-part suffix fallback ignores `allowed_checkpoint_root`, and `:841-843` accepts `observed_step is None`.
2. **`P2-2` (`modal_halo_hf_upload.py:2076-2086`, `hermes` `P2-2`, `vibe` `P2-1`):** `run_upload_local_dryrun` preview derives `obs_step` from directory name only while `resolve_effective_training_metrics` ignores `obs_step` when `matches_audited_default=True` (preview already flagged `preview_is_synthetic_placeholder: True`).
3. **`P2-3` (`modal_halo_hf_upload.py:707-729`, `hermes` `P2-3`):** For `coentry2` with bare `"meta-models/Muse-Glimmer-30B"` and `revision=None`, `validate_and_sanitize_adapter_config` stamps `MUSE_GLIMMER_PINNED_REV` without `adapter_config.json` proof (Modal-trained checkpoints resolve `.../snapshots/<40-hex>` so they are verified).
4. **`P2-4` (`modal_halo_hf_upload.py:897-908`, `hermes` `P2-4`):** `sanitize_eval_summary_override` checkpoint-tail fallback checks `ev_parts[-2:] == cur_parts[-2:]`, matching distinct roots sharing `<run_dir>/checkpoint-<N>`.
5. **`P2-5` (`modal_halo_hf_upload.py:167, 1095-1096`, `hermes` `P2-8`, `P2-9`, host repro):** `_INTERNAL_MOUNT_PREFIXES` omits `/workspace/`, `/tmp/`, `/root/` (reproduced `/workspace/halo-private/secret.py` passing leak scan in `eval_summary_override`), and `b"\x00" in raw[:8192]` skips leak scan on non-binary extensions.
6. **`P2-6` (`eval_orthtriad_wc.py:1582-1592`, `modal_halo_eval_h200.py:1432-1434`, `hermes` `P2-5`, `P2-6`):** Mid-scoring `wall_check_fn()` inside `evaluate_paired_completions_end_to_end` still raises before report write (only post-scoring check at `:1318` persists), and an unguarded exception from `finally: commit_volume_fn()` would mask `wall_cap_exc`.
7. **`P2-7` (`eval_orthtriad_wc.py:1388-1399`, `hermes` `P2-7`):** Pad-stripping before `effective_len >= max_new_tokens` is required to avoid over-counting padded early stops in `max_new_tokens` batches, but would misclassify a degenerate model emitting `pad_token_id` on token `max_new_tokens`.
8. **`P2-8` (`modal_halo_eval_h200.py:136, 162, 178, 1709`, R11 `P2-3`, `hermes`/`vibe` open):** `DEFAULT_MAX_NEW_TOKENS=256` with thinking/high effort defaults can truncate reasoning chains unless CLI overrides (`--enable-thinking false` / `--reasoning-effort low` / `--max-new-tokens` + `--max-truncation-rate`) are supplied.
9. **`P2-9` (`modal_halo_eval_h200.py:265-273, 306, 206, 420-429`, `modal_halo_orthtriad_h200.py:1180-1186`, R11 `P2-8`, `hermes`/`vibe`):** Unknown `model_id` fallback to `gemma4`, Muse `enable_thinking: True` / `none -> high` recording, `adapter_model.bin` mismatch vs uploader, and substring-based `_is_gemma4_model` (`"gemma-4" in low`, caught downstream by slug/repo check).
10. **`P2-10` (`modal_halo_orthtriad_h200.py:386, 3118`, `modal_halo_hf_upload.py:2135`, R11 `P2-9`, `vibe` open):** Import-time `enforce_public_modal_profile(..., require_env=True)` remains active when `modal` is installed without `MODAL_PROFILE` env (correcting `hermes`'s claim that `P2-9` was closed).

---

## 5. Required Fixes Before Final Sign-Off (`HOLD_FOR_FIX`)

1. **`P1-1`:** Enforce strict `schema == "orthtriad_wc_eval_report.v1"` + required `target`, `model_id`, `payload_sha256`, `overall_pass is True`, and `lora_checkpoint_path` (when `checkpoint_path` is provided) in `sanitize_eval_summary_override`, and avoid downgrading `clean_eval` in `generate_apros_lora_readme:1151`.
2. **`P1-2`:** Overwrite (never `setdefault`) `"metrics_provenance"` (or reject caller-supplied `metrics_provenance` / `heldout_eval_status`) in `resolve_effective_training_metrics`.
3. **`P1-3`:** Add positive/negative unit tests for `training_metrics_override`, non-`v1` / sparse-`v1` `eval_summary_override` rejections, and 40-hex `coentry2` snapshot-revision mismatch (`P2-5` hardening `/workspace/`, `/tmp/`, `/root/` into `_INTERNAL_MOUNT_PREFIXES` also recommended alongside).
*(Note: Once `P1-1..3` are patched in `modal_halo_hf_upload.py` and `test_halo_batched_eval_and_hf_upload.py`, the live H200 eval scripts already have `0 P0 | 0 P1`.)*
