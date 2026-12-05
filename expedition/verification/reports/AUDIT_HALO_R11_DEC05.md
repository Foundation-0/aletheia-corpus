# HALO R11 Blinded Pre-Spend & Pre-Upload Audit Report (`wc-opti @ f57a8fb8`)

- **Audit ID:** `AUDIT-HALO-R11`
- **Date (UTC):** `2026-12-05T16:45Z`
- **Auditor:** `council-halo-r11` (`SOP-11` / `SOP-17` / `H4` 0-Claude, Pareto Tier-P1, `$0.00` live spend, `0` live Modal/HF/White Circle calls)
- **Verdict:** **`HOLD_FOR_FIX`** (**`P0: 1 | P1: 3 | P2: 10`**)
  - **`modal_halo_hf_upload.py` is BLOCKED (`P0-1`, `P1-2`, `P1-3`):** Real trained checkpoints on `wc-opti-cache` embed container mount paths (`/hf_cache/...`, `/opti_vol/...`) in `adapter_config.json["base_model_name_or_path"]`, which deterministically crashes `verify_staged_lora_bundle()` with `ERR_HOST_PATH_LEAK` (reproduced locally on both real live `adapter_config.json` files!).
  - **`modal_halo_eval_h200.py` + `eval_orthtriad_wc.py` (`P1-1` + `P2`s):** Core left-padded `bs=16` generation, official `halo-private@2e91de0e` template rules, `stop_reason` trailing-pad stripping, and persist-before-raise truncation accounting are sound on the live GPU path, **but** `--max-truncation-rate` silently fails open (`overall_pass: True`, `COMPLETED_LIVE_EVAL`) whenever `per_item_generation_meta` is omitted from `gpu_meta` (`P1-1`, reproduced locally). Fix `P0-1` + `P1-1..3` before pushing `wc-opti` or running live Modal->HF uploads.
- **Target Repo:** `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ f57a8fb844bc5bc51099b2756b6e37844085de3d`, parent `14df69e7d855b29983e89282dd9413929499db89`; R11 delta `5` files `+3606/-72`, `dirty=0`, `PYCACHE=0`, `WEIGHTS=0`, `0` third-party `halo-private`/`.jinja` files committed)
- **Target Receipt:** `$HOME/Projects/expedition/scratch/HALO_BATCHED_EVAL_OPT_RECEIPT.md` (`sha256:717bc95a41f93b4ae6c8fe3166a8ea95f91f4c78a5865f88dc105a99efe4634a`)
- **Siblings Verified:** `wc-showcase @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` (`dirty=0`, `wc-showcase#1` untouched); `halo-private @ 2e91de0e3aab1387d608845ecc3ec119c7924775` read-only templates & tests verified (`gemma4-reasoning-effort.jinja`, `muse-glimmer-reasoning-effort.jinja`, `test_muse_glimmer_support.py`, `test_gemma4_effort_template.py`).
- **Snapshot Isolation:** Clean read-only snapshot staged at `$HOME/.cache/aletheia-snaps/halo_r11_audit/` (`9` files `0444`/`0555`, clean prompt `sha256:96e18579...` with zero reviewer model/vendor/tier/CLI/prior-verdict strings), deleted + `rmdir` post-verdict (**`SNAP_GONE=1`**).

---

## 1. Target File Inventory (`5` Modified/Added in `f57a8fb8`)

| File (`wc-opti @ f57a8fb8`) | Change in `f57a8fb8` | Lines | SHA-256 | `audit-check --safety-scan` |
| :--- | :--- | ---: | :--- | :---: |
| `src/wc_opti/eval_orthtriad_wc.py` | Modified (`+335` lines) | 1,741 | `69b3450fb2737622621c3c8817b981171c25d864730a8b3c7740ef6b9e367665` | `PASS` |
| `scripts/modal_halo_eval_h200.py` | Modified (`+647/-...`) | 1,779 | `2c71c49227ec6d683452b66b2c0ec91cca47015972832d20723e5f9a21261a3f` | `PASS` |
| `scripts/modal_halo_hf_upload.py` | Added (`+1621`) | 1,621 | `30c1f19e275e42010c882f3caacddb8d1353ef55293abf1ac4c4f3c72949df06` | `PASS` |
| `tests/test_halo_coentry2_and_eval.py` | Modified (`+29/-...`) | 1,449 | `b5ce49450bfa5e127bf1382a873712b9fc3e62327a80bfa009e95dbdb4f072bc` | `PASS` |
| `tests/test_halo_batched_eval_and_hf_upload.py` | Added (`+1046`) | 1,046 | `a3b7eb4bd2445b37de5bf6ef16117cf148ae374437ed723b6c6e45a3d9b440e3` | `PASS` |

Supporting unchanged imports in `f57a8fb8`: `scripts/modal_halo_orthtriad_h200.py` (`a233a6401714b4f54fb573607ba61f9aca54ab3c81579d35bd8d1fcf28916e91`), `scripts/stage_halo_dec13_dryrun.py` (`1c73f99396b8948373b2df82985d115cd673b21200afbbec85d44feeddc87671`), `src/wc_opti/orthtriad_qsi_gate.py` (`26592505c93dadca5e47d49fb9a69161e3530511f7d915c90f954c8964189df1`).

---

## 2. Host Independent Verification & Reproducers (`$0.00`, `0` Live Cloud Calls)

Executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` via `$HOME/.venvs/aletheia-gpu/bin/python3` (`jinja2==3.1.6`, `transformers==5.24.0`):

- **`3x -I -B` Unittest Suite (`44/44 OK` x3 = `132/132 OK`):**
  - `test_halo_*.py`: `18/18 OK` (`5.034s`, `5.359s`, `5.043s`) + `-I -O -B`: `18/18 OK` (`5.069s`) + `-I -B -W error`: `18/18 OK` (`4.817s`, `0` warnings).
  - `test_orthtriad_*.py`: `26/26 OK` (`12.696s`, `11.685s`, `12.008s`).
- **`3x` Bit-Exact CLI Dry-Run Parity (`-I -B == -I -O -B == -I -B -W error`):**
  - `modal_halo_eval_h200.py --target flagship1 --smoke-eval --dry-run`: `4ac44e4a274d86c5bcfb1c1f67f29357e43e9b169566d450e4e6a2cf6eab91dd` (`3/3 PASS`)
  - `modal_halo_eval_h200.py --target flagship1 --full-eval --enable-thinking false --dry-run`: `d9f6033caaef69b92acf15494f53209a91de1e194f9a036f62cd22178b74100e` (`3/3 PASS`)
  - `modal_halo_eval_h200.py --target coentry2 --full-eval --reasoning-effort medium --dry-run`: `b483f93cb3280ae4cd2f93e7c33a0e4d23eadf2f46df8bba9e5ca24c820df9b5` (`3/3 PASS`)
  - `modal_halo_hf_upload.py --target flagship1 --dry-run`: `8ebd1303077c060770dab2db5d46855ff15940ae19e3267181f55df5718515bc` (`3/3 PASS`)
  - `modal_halo_hf_upload.py --target coentry2 --dry-run`: `a6527480818e997c136e50aaf2c395eef3cd2a8c0cc4c9e21830032ee5946c2d` (`3/3 PASS`)
- **Negative CLI Controls:** `--public --dry-run` (`rc=1`, `ERR_PUBLIC_FLIP_UNCONFIRMED`), `--execute-upload` on host (`rc=1`, `ERR_USE_MODAL_RUN_FOR_UPLOAD`), `--modal-profile mlabs` (`rc=1`, `ERR_FORBIDDEN_MODAL_PROFILE`), `--target coentry2 --enable-thinking false` (`rc=1`, `ERR_UNSUPPORTED_ENABLE_THINKING`).
- **Modal `1.7.0` Offline App Load (`$HOME/.local/share/uv/tools/modal/bin/python -I -B`):**
  - `MODAL_PROFILE=ahraz-arifuddin`: loaded `App('halo-orthtriad-eval-h200')` and `App('halo-lora-hf-upload')` (`rc=0`).
  - `MODAL_PROFILE=mlabs` and unset `MODAL_PROFILE`: both failed closed at import (`ERR_FORBIDDEN_MODAL_PROFILE`, `rc=1`).
- **Host Reproducers Proving Blocking Defects (`$0`):**
  1. **Real `adapter_config.json` Upload Failure (`P0-1`):** Ran `execute_modal_lora_hf_upload` locally against temporary checkpoint copies containing the real live `vol_flagship1/out/adapter_config.json` (`base_model_name_or_path: "/hf_cache/hf/hub/models--google--gemma-4-31B-it/snapshots/842da379..."`) and `vol_coentry2_new/out/adapter_config.json` (`base_model_name_or_path: "/opti_vol/hf_home/hub/models--meta-models--Muse-Glimmer-30B/snapshots/1297fd7d..."`). **Both crashed fail-closed:** `ERR_HOST_PATH_LEAK: internal container mount path '/hf_cache/' leaked in adapter_config.json` and `'/opti_vol/' leaked in adapter_config.json`.
  2. **Truncation Gate Bypass (`P1-1`):** Ran `execute_live_h200_eval(..., max_truncation_rate="0.0")` with a mock `completion_generator_fn` returning `{"cuda_available": True}` without `per_item_generation_meta`; returned `COMPLETED_LIVE_EVAL`, `overall_pass=True`, `generation_telemetry=None` instead of raising `ERR_MISSING_STOP_META`.
  3. **`transformers==5.24.0` `tokenizer_config.json` Check:** Verified `PreTrainedTokenizerBase.save_pretrained` explicitly pops `"name_or_path"` (`tokenizer_config.pop("name_or_path")`), so `tokenizer_config.json` does not retain local mount paths (`adapter_config.json` is the real culprit).
- **`aletheia audit-check --safety-scan`:** `PASS` across all `5` delta files individually, `HALO_BATCHED_EVAL_OPT_RECEIPT.md`, and repo-wide `$HOME/Projects/wc-opti` (`354` files, `103` `.py`, `59` `.json`, `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`, `safety_findings=0`, `path_findings=0`, `symlink=0`). `PYCACHE=0`, `WEIGHTS=0`, `HALO_PRIVATE_TRACKED=0`, `dirty=0`, `WC_SHOWCASE_DIRTY=0`.

---

## 3. Blinded Multi-Arch External Panel Provenance (`H4` Zero-Claude)

- **Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`):** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480`, `rc=0`, `229.9s`, `13,194 B` log (`sha256:647f9b8b...`) -> raw **`BLOCK_SPEND`** (`P0=1, P1=6, P2=10`). Independently identified `P0-1` without prompting!
- **Panel B — `vibe` (`mistral-large-4-0`):** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`), `rc=0`, `107.0s`, `6` assistant turns, `16` RO `read_file` calls (`1` blocked initial `bash` attempt), `700,043 B` JSON log (`sha256:8295e261...`) -> raw **`CLEAR_FOR_LIVE_SPEND`** (`P0=0, P1=0, P2=4`). *(Note: `vibe` logged snapshot chunk-relative offsets rather than canonical line numbers and missed `P0-1`/`P1-1..3`, while surfacing valid `P2` edge cases including `classify_generation_stop_reason` `stopped_without_eos` padding.)*
- **Raw Transcripts:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_R11_CRITIQUES.md`.

---

## 4. Host Adjudication of Findings (`P0: 1 | P1: 3 | P2: 10`)

### Confirmed `P0` Blocker (`1`)

1. **`P0-1` — Real checkpoints deterministically fail `modal_halo_hf_upload.py` with `ERR_HOST_PATH_LEAK` (`scripts/modal_halo_hf_upload.py:164, 655-657, 689-693, 962-965, 1094`, `hermes` `P0` CONFIRMED & REPRODUCED):**
   - **Mechanism:** `modal_halo_orthtriad_h200.py:1486,1505,1707` writes the container-resolved snapshot mount path into `model_name_or_path:`, so PEFT writes `"base_model_name_or_path": "/hf_cache/..."` (verified in live `vol_flagship1/out/adapter_config.json:7`) or `"/opti_vol/..."` (verified in live `vol_coentry2_new/out/adapter_config.json:7`). `stage_inference_lora_bundle` (`:963`) copies `adapter_config.json` verbatim via `_copy_regular_nofollow`, and `verify_staged_lora_bundle` (`:1094`) runs `scan_staged_bundle_for_leaks` (`:689`) -> `_INTERNAL_MOUNT_PREFIXES` (`:164`), aborting 100% of real live uploads (and if unblocked without rewriting, PEFT Hub metadata would point at nonexistent container mounts!).
   - **Fix:** In `stage_inference_lora_bundle`, parse `adapter_config.json` (read via `O_NOFOLLOW`), validate its base identity (see `P1-2`), rewrite `"base_model_name_or_path"` to `str(UPLOAD_TARGETS[target]["base_model"])` (and `"revision"` to `spec["base_model_revision"]` when pinned), serialize cleanly into `stage_dir / "adapter_config.json"`, and record the sanitized file's SHA-256 in `SHA256SUMS` / `verification_receipt.json` (leaving `/opti_vol:ro` untouched). *(Also defensively strip `"name_or_path"` if present in `tokenizer_config.json`, though `transformers 5.24.0` already pops it.)*

### Confirmed `P1` Defects (`3`)

1. **`P1-1` — Explicit `--max-truncation-rate` fails open when `per_item_generation_meta` is missing (`scripts/modal_halo_eval_h200.py:1270-1293, 1336-1341`, `eval_orthtriad_wc.py:1545-1551, 1604-1612`, `hermes` `P1-1` CONFIRMED & REPRODUCED):**
   - **Mechanism:** `trunc_gate_ok` defaults to `True` (`:1291`) and only updates when `eff_gen_telemetry["truncation_gate_enforced"]` is truthy (`:1292-1293`), which is `None` whenever `completion_generator_fn` omits `per_item_generation_meta` (live GPU `_generate_base_and_lora_completions_gpu` provides it, so live runs are protected, but injected/custom generators bypass `--max-truncation-rate` with `overall_pass: True`).
   - **Fix:** When `max_trunc_q is not None`, require `isinstance(eff_gen_telemetry, Mapping)` and `bool(eff_gen_telemetry.get("truncation_gate_enforced"))`, else raise `ERR_MISSING_STOP_META` before marking `COMPLETED_LIVE_EVAL` / `overall_pass: True`.
2. **`P1-2` — Model-card training metrics & `heldout_eval_status` are unbound target constants (`scripts/modal_halo_hf_upload.py:426-467, 757-819, 1016, 1201-1203`, `hermes` `P1-4` CONFIRMED):**
   - **Mechanism:** `stage_inference_lora_bundle` accepts arbitrary `--checkpoint-path` under `/opti_vol` without verifying that `adapter_config["base_model_name_or_path"]` matches `UPLOAD_TARGETS[target]["base_model"]` (before sanitizing) or whether `--checkpoint-path` matches the target's `default_checkpoint` (`checkpoint-256` / `checkpoint-96`), silently stamping hardcoded training steps/margins onto arbitrary checkpoints. Also, when `eval_summary_override` is provided (`:807`), `metrics_rows` (`:766, :796`) and `verification_receipt.json["training_metrics"]` (`:1016`) still say `"Pending batched held-out evaluation"`.
   - **Fix:** Validate `adapter_config["base_model_name_or_path"]` matches the target model ID or cache slug before sanitizing (`ERR_LORA_CHECKPOINT_TARGET_MISMATCH`); only attach default-run `training_metrics` when `checkpoint_path` matches the audited run/step (or require `--training-metrics-override` / state `"Custom checkpoint path; metrics omitted"`), and update `heldout_eval_status` to `"Attached paired Base-vs-LoRA evaluation"` when `eval_summary_override` is supplied.
3. **`P1-3` — Synthetic uploader test fixture omitted `base_model_name_or_path`, masking `P0-1` (`tests/test_halo_batched_eval_and_hf_upload.py:275-295`, `hermes` `P1-6` half-2 CONFIRMED):**
   - **Mechanism:** `_make_fake_lora_checkpoint` wrote `adapter_config.json` without `"base_model_name_or_path"`, so all 18 tests passed while both real Modal checkpoints crashed.
   - **Fix:** Include realistic `"/hf_cache/hf/hub/models--google--gemma-4-31B-it/snapshots/..."` and `"/opti_vol/hf_home/hub/models--meta-models--Muse-Glimmer-30B/snapshots/..."` paths in `_make_fake_lora_checkpoint`, plus negative tests rejecting cross-target adapters.

### Reclassified & Refuted Panel Items

- **Reclassified `hermes` `P1-2` -> `P2-3`:** `DEFAULT_MAX_NEW_TOKENS = 256` and `--max-truncation-rate None` are intentional budget-bounded defaults (`$4.00` = `3,171s` H200 cap) with full operator CLI overrides (`--max-new-tokens`, `--enable-thinking`, `--reasoning-effort`, `--max-truncation-rate`) and explicit telemetry (`gold_cap_truncation_detected`).
- **Reclassified `hermes` `P1-3` -> `P2-1` (matches `vibe` `P2-2`):** Intentional avoidance of unconditional `_modal.Secret.from_name("huggingface-secret")` at import time when that named secret may not exist in the Modal workspace (matching `modal_halo_orthtriad_h200.py:3136`); fails closed inside container (`ERR_HF_TOKEN_MISSING`), though `modal_main(..., execute_upload=True)` should preflight `_UPLOAD_SECRETS`.
- **Partially Refuted / Reclassified `hermes` `P1-5` -> `P2-2`:** Verified against `halo-private/tests/cpu/models/test_muse_glimmer_support.py:502` (`assert tokenizer.convert_tokens_to_ids("<|eot|>") in eos and tokenizer.convert_tokens_to_ids("<|eom|>") not in eos`) that real `Muse-Glimmer-30B` `generation_config` does NOT list `<|eom|>`, so live Muse-Glimmer eval is safe; however `test_halo_coentry2_and_eval.py:877-882` has a misleading mock listing `200008` in `generation_config.eos_token_id` and subtracting `<|eom|>` in `resolve_generation_eos_token_ids` is clean defense-in-depth.
- **Refuted `hermes` `P1-6` half-1 (classified as `P2-10` / `vibe` `P2-4`):** CPU-only mocks of `torch`/`transformers`/`PeftModel` cannot execute CUDA kernels; mocking `generate()`/`disable_adapter()` validates all Python batching, left-padding, active-slice BOS, slicing, and pad-stripping invariants, leaving real CUDA kernel parity for the first live smoke run.
- **Refuted `hermes` `P2-2` receipt-contradiction claim:** `HALO_BATCHED_EVAL_OPT_RECEIPT.md:37` accurately lists `native pad_token_id -> dedicated non-EOS <pad> -> fallback`, matching `configure_left_padding_safely` (`:713-728`) priority order.
- **Refuted `hermes` `P2-9` license overreach claim:** Verified in `WC_REPOS_TIMESTAMP_SYNC_RECEIPT.md:67` and `HF_CORE6_SOP13_FIX_RECEIPT.md:43` that `google/gemma-4-31B-it` is genuinely licensed `apache-2.0` (`https://ai.google.dev/gemma/docs/gemma_4_license`).

### Non-Blocking `P2` Hardening Items (`10`)

1. **`P2-1` (`modal_halo_hf_upload.py:1456-1463, 1231, 1549-1563`, `hermes` `P1-3` / `vibe` `P2-2`):** `_UPLOAD_SECRETS` ignores `DEFAULT_HF_SECRET_NAME` unless `HALO_MODAL_HF_SECRET_NAME` is set; `modal_main(..., execute_upload=True)` should fail closed locally if `_UPLOAD_SECRETS` is empty and `upload_spec` should record the actual secret source.
2. **`P2-2` (`modal_halo_eval_h200.py:641-662`, `test_halo_coentry2_and_eval.py:877-882`, `hermes` `P1-5`):** Subtract `<|eom|>` for `muse_glimmer` in `resolve_generation_eos_token_ids` and fix the mock in `test_halo_coentry2_and_eval.py:877-882`.
3. **`P2-3` (`modal_halo_eval_h200.py:136, 162, 178, 1709`, `hermes` `P1-2`):** With `DEFAULT_MAX_NEW_TOKENS=256` and thinking enabled / `reasoning_effort="high"`, reasoning tokens can exhaust 256 tokens; pass `--enable-thinking false` / `--reasoning-effort low` (or higher `--max-new-tokens` + `--max-truncation-rate`) on live runs.
4. **`P2-4` (`modal_halo_eval_h200.py:819, 861`, `hermes` `P2-1`, `vibe` `P2-1`):** `truncation=True, max_length=2048` uses default `truncation_side="right"` without overflow check (extends R10 `P2-13`).
5. **`P2-5` (`modal_halo_eval_h200.py:1052, 1288-1297, 1316-1317`, `eval_orthtriad_wc.py:1697-1700`, host audit):** `report["gpu_meta"]["generation_telemetry"]` still says `truncation_gate_enforced=False` when `--max-truncation-rate` is set (diverging from top-level `report["generation_telemetry"]` / `summary["generation_telemetry"]`), and `render_eval_markdown_report` lacks a blank line before `- **Official HALO Template Settings:**`.
6. **`P2-6` (`eval_orthtriad_wc.py:1133-1143`, `vibe` `P2-3`):** In `classify_generation_stop_reason`, a hypothetical `stopped_without_eos` row padded to `max_new_tokens` (when `pad != eos`) would not strip trailing `pad_token_id` tokens (unreachable with greedy decode + no `StoppingCriteria`).
7. **`P2-7` (`modal_halo_eval_h200.py:1145-1153, 1021-1050, 1285-1286, 1550`, `hermes` `P2-3`, `P2-4`):** `_check_modal_wall_cap` is batch-sampled while Modal `timeout` uses the `$6.00` ceiling, and a post-scoring wall-cap raise at `:1285` happens before `eval_report.json` is written (`:1333`).
8. **`P2-8` (`modal_halo_eval_h200.py:265-273, 306, 206, 420-429`, `hermes` `P2-5`, `P2-6`, `P2-8`):** Unknown `model_id` falls back to `gemma4`; Muse-Glimmer records `enable_thinking: True` and maps `--reasoning-effort none` to `"high"`; `validate_lora_checkpoint_path` allows `adapter_model.bin` whereas `modal_halo_hf_upload.py` requires `.safetensors` and rejects `.bin`.
9. **`P2-9` (`modal_halo_orthtriad_h200.py:3118`, `modal_halo_eval_h200.py:52`, `modal_halo_hf_upload.py:53`, `hermes` `P2-7`):** Import-time `enforce_public_modal_profile(..., require_env=True)` blocks `--dry-run` in `modal`-installed environments without `MODAL_PROFILE` env (verified on host).
10. **`P2-10` (`modal_halo_hf_upload.py:672-695, 1404-1411`, `test_halo_batched_eval_and_hf_upload.py:150-221, 662-666`, `hermes` `P2-10`, `vibe` `P2-4`, host audit):** `scan_staged_bundle_for_leaks` scans `28–32 MB` `tokenizer.json` BPE vocabularies with `_RX_INTERNAL_ID` (`#[3456]\d{3}`, `CS-\d+`, `KG-\d+`, `Wave-\d+`), risking false-positive rejections on real upstream tokenizers; `run_upload_local_dryrun` uses placeholder sizes/zero digest (`WEIGHTS=0`); GPU batch parity is mock-verified on CPU and needs live smoke confirmation; Jinja render test skips if `jinja2` or `halo-private` is absent (both verified present & executed on host).

---

## 5. Required Fixes Before Live Spend / Upload (`HOLD_FOR_FIX`)

1. **`P0-1`:** Sanitize `adapter_config.json["base_model_name_or_path"]` (and `"revision"`, plus `"name_or_path"` in `tokenizer_config.json` if present) inside `stage_inference_lora_bundle()` in `scripts/modal_halo_hf_upload.py`, and validate target match (`P1-2`) before rewriting.
2. **`P1-1`:** Fail closed (`ERR_MISSING_STOP_META`) in `execute_live_h200_eval()` (`scripts/modal_halo_eval_h200.py:1291-1293`) whenever `max_trunc_q is not None` and `generation_telemetry` / `truncation_gate_enforced` is absent.
3. **`P1-2`:** Bind `README.md` / `verification_receipt.json` metrics and `heldout_eval_status` to the actual `checkpoint_path` and `eval_summary_override`, and verify `adapter_config` base model matches `--target`.
4. **`P1-3`:** Upgrade `_make_fake_lora_checkpoint` in `tests/test_halo_batched_eval_and_hf_upload.py` to include realistic `/hf_cache/` and `/opti_vol/` `base_model_name_or_path` values plus negative tests for `P1-1` and `P1-2`.
5. *(Recommended quick cleanups while patching)* Address `P2-1` (`modal_main` HF secret precheck), `P2-2` (exclude `<|eom|>` for Muse-Glimmer), `P2-4` (`truncation_side="left"`), `P2-5` (`gpu_meta["generation_telemetry"]` sync), and `P2-10` (skip `_RX_INTERNAL_ID` or restrict leak scan to secrets/paths on `BPE_VOCAB_FILES` so 32 MB upstream `tokenizer.json` vocab tokens cannot false-trigger).
