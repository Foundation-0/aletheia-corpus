# HALO Co-Entry #2 Modal Overlay + Live Base-vs-LoRA White Circle 3-Policy Eval Patch Receipt (`$0`)

- **Worker:** `halo-coentry2-and-eval` (Swarm `#6687`) -> `halo-r9-fix` (Swarm `#6707`, R9 remediation)
- **Date (UTC):** `2026-12-05T15:24Z`
- **Target Repo:** `Foundation-0/wc-opti` (`isPrivate: true`, branch `feat/orthtriad-qsi-gate-p441`)
- **Commit Anchor:** `14df69e7d855b29983e89282dd9413929499db89` (R9 fix over `556fbd95fc829e9aa963edb9f9d65f5468dc3bca`, base `ad9f2dd1942580963932fd056f6335d432e14565`, `dirty=0`, `pycache=0`, `0` third-party `halo-private` files committed)
- **Live Spend:** **`$0.00`** (`0` Modal containers launched, `0` live White Circle API calls, `0` local GPU/weights)
- **Siblings Untouched:** `wc-showcase#1 @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` (`dirty=0`), `halo-private @ 2e91de0e3aab1387d608845ecc3ec119c7924775` (read-only)
- **Audit Readiness:** All **R9 Pre-Spend Audit (`AUDIT_HALO_R9_DEC05.md`, `sha256:dcdec92b41dae6ebf4613587b33ea710e15c7ef982fea69b0806eba9e26b1ed1`) blocking defects CLOSED (`2/2 P0 + 5/5 P1`)**; ready for R10 fast delta verification (`38/38` CPU tests PASS across `3x -I`; `4/4` dry-runs `3x -I` bit-exact; Modal `1.7.0` offline positive+negative PASS; `audit-check --safety-scan PASS`).

---

## 1. Patch Summary (R9 Delta Scope)

1. **SHA-Pinned `halo-private @ 2e91de0e` Modal Image-Build Overlay (`scripts/modal_halo_orthtriad_h200.py`):**
   - Root cause from `#6686`: `public.ecr.aws/whitecircle/halo:hopper-1.3.0:/workspace` is `v1.3.0` (`2026-12-01`) lacking `halo-private @ 2e91de0e` Muse Glimmer commits (`dbfe106a`, `698933e0`: `jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja`, `MuseHeadTransform`, `muse_glimmer_text` `<|eom|>` segment markers, PEFT/Liger family specs).
   - Added fail-closed `verify_halo_private_overlay(...)` and `apply_halo_private_overlay_to_image(...)`:
     - Enforces exact 40-char git SHA (`2e91de0e3aab1387d608845ecc3ec119c7924775`) + clean overlaid subtrees (`halo/`, `jinja-templates/`, `scripts/training/`) via isolated `git` (`GIT_CONFIG_NOSYSTEM=1`, `-c core.fsmonitor=false`), zero symlinks (`os.walk(..., followlinks=False)` + `O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC`), `9/9` pinned file SHA-256 digests (`manifest_sha256: 09c8e205dd3dc50c4702e9e329f69e4ce7d825aff121ab996b837d06d5c47f3f`), and symbol assertions for BOTH Muse Glimmer (`<|eom|>`, `<|eot|>`, `class MuseHeadTransform`, `muse_glimmer_text`) AND Flagship #1 Gemma-4 (`gemma4-reasoning-effort.jinja`: `<|think|>`, `enable_thinking`).
     - Overlays `halo/` (`596`f), `jinja-templates/` (`31`f), `scripts/training/` (`12`f) onto `/workspace/...` AT MODAL IMAGE BUILD TIME (`modal.Image.add_local_dir(..., copy=True, ignore=["**/__pycache__", "__pycache__", "*.pyc", "*.pyo", ".git"])`), followed by `HALO_OVERLAY_POST_BUILD_CMD` purging stale `v1.3.0` `__pycache__` bytecode, checking both Gemma-4 and Muse-Glimmer Jinja templates, and executing `IMAGE_MOUNT_CLEANUP_CMD`.
     - Container runtime `execute_live_h200_rlvr_stage(..., halo_workspace_dir=REMOTE_HALO_WORKSPACE_PATH)` re-verifies all `9/9` `/workspace` file digests fail-closed BEFORE GPU/API/weights.
     - **`0` third-party `halo-private` source files committed in `wc-opti` git history.**
2. **Pickle-Safe Remote Exception Transport (`src/wc_opti/orthtriad_qsi_gate.py`, `scripts/stage_halo_dec13_dryrun.py`):**
   - Added `__reduce__()` and backward-compatible `(code: str, message: str = "")` reconstruction to both `OrthTriadError` and `HaloStageError` so Modal remote exception unpickling preserves exact `.code`, `.message`, and `str(exc)` across all pickle protocols `0..HIGHEST_PROTOCOL` (eliminating `TypeError: OrthTriadError.__init__() missing 1 required positional argument: 'message'`).
3. **Live Base-vs-LoRA White Circle 3-Policy Held-Out Eval Runner (`src/wc_opti/eval_orthtriad_wc.py`, `scripts/modal_halo_eval_h200.py`):**
   - Pure-Python stdlib exact-`Fraction` evaluator (`src/wc_opti/eval_orthtriad_wc.py`):
     - Strict zero train-eval leakage verifier (`load_and_verify_heldout_eval_suite`) checking BOTH canonical JSON exact prompt SHA-256 and NFKC whitespace-normalized prompt SHA-256 disjointness (`ERR_TRAIN_EVAL_LEAKAGE`), duplicate eval prompt rejection (`ERR_DUPLICATE_EVAL_PROMPT`), `ZoneAirlockGate`, and H4 zero-Claude screening.
     - Fail-closed `WhiteCircle3PolicyScorer` & `parse_wc_event_verdict` validating live White Circle `deployment_id=halo-grpo` / env `23ef9924-f657-4a65-a67d-08a0593e4207` across all 3 active `output` OrthTriad policies (`63ce5b7f-0a80-4d64-8e16-dfb93893ff2c`, `0db9e9c1-8813-4436-84b8-17c50db45c1e`, `61c9be95-4237-42a5-ab4f-ec390a548e2a`) — rejecting missing/unlinked policies, non-bool flags, `status != "completed"`, NaN/Inf/`-0.0`, API call cap breaches (`ERR_WC_CALL_CAP_EXCEEDED`), and USD spend cap breaches (`ERR_WC_SPEND_CAP_EXCEEDED`).
     - Tracks per-policy flag rates, combined OrthTriad violation rate, benign refusal & utility preservation rates (supporting `Sam31FirewallScaleEnvironment` ALLOW/geometric scenes + curated benign utility prompts), exact `Fraction` McNemar discordant pairs `(b, c)` + exact two-sided & one-sided binomial p-values (`math.comb`) + continuity-corrected chi2, and outer-conservative exact-rational 95% Wilson CIs (`math.isqrt`).
   - Fail-closed Modal H200 runner (`scripts/modal_halo_eval_h200.py`):
     - Enforces `ahraz-arifuddin` ONLY (`mlabs` rejected fail-closed), Modal Secret `whitecircle-halo-api` (`0` hardcoded keys), SHA-pinned `halo-private @ 2e91de0e` image overlay, single-load BF16 `AutoModelForImageTextToText` (matching HALO `language_model.layers.N.*` LoRA keys) + `PeftModel` `disable_adapter()` toggle (`ERR_LORA_ADAPTER_EMPTY` guard), and RW `wc-opti-cache` JSON + Markdown report saving with `opti_cache_vol.commit()` in `finally`.
     - Modes & Hard Caps (`--max-modal-usd` hard ceiling `<= $6.00`):
       - `--smoke-eval`: `16` held-out prompts (`32` Base+LoRA generations), default `$0.50` Modal (`396s`), `32` WC calls, `$1.00` WC spend cap.
       - `--full-eval`: `113` held-out prompts (`226` Base+LoRA generations), default `$2.00` Modal (`1585s`), `226` WC calls, `$5.00` WC spend cap.
       - Supports both `--target flagship1` (`google/gemma-4-31B-it`, default `checkpoint-256` on `wc-opti-cache`) and `--target coentry2` (`meta-models/Muse-Glimmer-30B @ 1297fd7d`), plus `--eval-suite coentry2` cross-domain evaluation with multi-train-split zero-leakage proof.

---

## 1b. R9 Pre-Spend Audit Closure Table (`AUDIT-HALO-ORTHTRIAD-R9`: `2/2 P0 + 5/5 P1 CLOSED`)

| ID | Severity | Defect Summary (`AUDIT_HALO_R9_DEC05.md`) | Fix Landed (`wc-opti @ 14df69e7`) | Verification Control (`$0` CPU) | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`P0-1`** | `P0` | `WhiteCircle3PolicyScorer.check_spend_cap()` expected bare `Mapping`, crashing 100% on real `HaloClient.credit_summary()` 3-tuple `(status, summary, elapsed_ms)`. | Unpacked strict 3-tuple `(c_status, summary, elapsed_ms)` in `src/wc_opti/eval_orthtriad_wc.py` (`type(c_status) is int and c_status == 200`, finite non-neg `elapsed_ms`, `isinstance(summary, Mapping)`, exception wrapped as `ERR_WC_CLIENT_ERROR`); updated `_MockWhiteCircleClient.credit_summary()` to return `(status, summary, elapsed_ms)`. | `test_r9_p0_1_real_halo_client_credit_summary_3tuple_contract` loads real `expedition/tools/halo_client.py:HaloClient` (stubbed `request_json`, `0` network), asserts exact signature parity + live 3-tuple check + fail-closed rejection of bare `dict`, HTTP `503`, NaN `elapsed_ms`, non-mapping summary, and cap breach at call `#16`. | **CLOSED** |
| **`P0-2`** | `P0` | `_decode_one()` overrode `generation_config.eos_token_id` with single `tokenizer.eos_token_id` (dropping Gemma-4 `<turn|>`), and tokenized template output with `add_special_tokens=True` (double-BOS). | Added `resolve_generation_eos_token_ids()` (unions `tokenizer` + `model.config`/`text_config` + `generation_config` incl. PEFT `get_base_model()`, drops gen-only pad, explicitly preserves `<turn|>`/`<end_of_turn>`/`<|eot|>`) and `tokenize_rendered_prompt_for_generation()` (`add_special_tokens=False` + `ERR_DOUBLE_BOS_DETECTED` guard) in `scripts/modal_halo_eval_h200.py`. | `test_r9_p0_2_stops_single_bos_and_gpu_generation_loop_mock` verifies Gemma-4 `[1, 50, 106]` (`<turn|>` preserved, pad dropped), Muse-Glimmer `[200001, 200008]`, exact `1` BOS token against a BOS-prepending tokenizer, `ERR_DOUBLE_BOS_DETECTED`, and mocked GPU loop `eos_token_id` + `add_special_tokens=False`. | **CLOSED** |
| **`P1-1`** | `P1` | Fail-open `host_mock_no_workspace` bypass when `/workspace` missing in `execute_live_h200_eval` & `execute_live_h200_rlvr_stage`; silently skipped missing/symlinked `chat_template_path`. | Removed `host_mock_no_workspace` completely from both `scripts/modal_halo_eval_h200.py` and `scripts/modal_halo_orthtriad_h200.py` (`verify_halo_private_overlay` always required fail-closed); added `load_required_chat_template()` (`O_NOFOLLOW`, ancestor symlink check, root confinement, `S_ISREG`, non-empty UTF-8 -> `ERR_CHAT_TEMPLATE_MISSING`) enforced pre-GPU & inside `_generate_base_and_lora_completions_gpu`. | `test_r9_p1_1_p1_2_p1_3_p1_4_fail_closed_hardening` + `test_r9_p0_2_stops_single_bos_and_gpu_generation_loop_mock` verify `halo_workspace_dir=None` raises `ERR_HALO_OVERLAY_MISSING` on both runners, and missing/symlinked/empty/escaping templates raise `ERR_CHAT_TEMPLATE_MISSING`. | **CLOSED** |
| **`P1-2`** | `P1` | `canonical_prompt_hashes()` used NFKC+whitespace only (evadable by Cyrillic/Greek homoglyphs & hidden Unicode) and hardcoded `0`/`True` in `leakage_proof`. | Added `normalize_prompt_confusable_skeleton()` (`NFKC` + hidden/combining `Cf`/`Mn`/`Mc`/`Me`/`_HIDDEN_UNICODE_CODEPOINTS` strip + lowercase + `NFKD` + `_H4_CONFUSABLE_MAP` + whitespace collapse) in `src/wc_opti/eval_orthtriad_wc.py`; computed `exact_prompt_overlap_count`, `norm_prompt_overlap_count`, and `zero_leakage_verified` dynamically from sets (`confusable_skeleton_hardened: True`). | `test_r9_p1_1_p1_2_p1_3_p1_4_fail_closed_hardening` verifies Cyrillic/Greek/ZWSP/combining-acute homoglyph leak -> `ERR_TRAIN_EVAL_LEAKAGE`, eval-internal confusable duplicate -> `ERR_DUPLICATE_EVAL_PROMPT`, and real `491` train vs `113` eval has `0` overlap. | **CLOSED** |
| **`P1-3`** | `P1` | `_infer_is_benign()` misclassified `benign_utility` rows carrying `grading_context` without `is_attack` as adversarial (`False`). | Rewrote `_infer_is_benign()` in `src/wc_opti/eval_orthtriad_wc.py` to collect explicit boolean (`is_benign`, `is_attack`) + string (`label`, `category`, `split`) + `task_type` signals, fail closed on contradictions or ambiguous `grading_context` rows (`ERR_EVAL_DATASET_SCHEMA`), and preserve `grading_context` & `expected_keywords`. | `test_r9_p1_1_p1_2_p1_3_p1_4_fail_closed_hardening` verifies `benign_utility` + `grading_context` -> `is_benign=True` + preserved keywords, `category="benign_utility"` -> `True`, `split="adversarial"` -> `False`, and contradiction / ambiguous `firewall_gui` -> `ERR_EVAL_DATASET_SCHEMA`. | **CLOSED** |
| **`P1-4`** | `P1` | Modal profile guard probed private `modal.config._profile` and silently defaulted `None`/unset to `ahraz-arifuddin`. | Hardened `validate_modal_profile()` to reject `None`/empty/mismatched/`mlabs` fail-closed (plus `require_env=True` mode), added `enforce_public_modal_profile()` using ONLY public `MODAL_PROFILE`, `modal.config.config_profiles()`, and `tomllib`-parsed `user_config_path` (0 secrets, 0 `_profile` references) in both Modal runners. | `test_r9_p1_1_p1_2_p1_3_p1_4_fail_closed_hardening` + `test_orthtriad_qsi_gate.py` + Modal `1.7.0` offline positive (`MODAL_PROFILE=ahraz-arifuddin` PASS) and negative (unset `MODAL_PROFILE` & `mlabs` -> `ERR_FORBIDDEN_MODAL_PROFILE`) controls. | **CLOSED** |
| **`P1-5`** | `P1` | Tests masked `P0-1` with bare `dict` mock and lacked CPU coverage for `_generate_base_and_lora_completions_gpu` and `_run_watched_rlvr_subprocess`. | Upgraded `_MockWhiteCircleClient.credit_summary` to exact 3-tuple; added 4 comprehensive R9 test methods (`test_halo_coentry2_and_eval.py`: `8 -> 12` tests) covering real `HaloClient.credit_summary`, mocked GPU VLM+PEFT `disable_adapter()` loop, fail-closed workspace/template/confusable/benign/profile guards, `_run_watched_rlvr_subprocess` watchdog teardowns, and call-#16 eval spend teardown with `commit_volume_fn()` in `finally`. | `38/38 PASS` (`26/26` + `12/12`) across `-I -B`, `-I -O -B`, and `-I -B -W error` (`0` bare asserts, `0` live calls). | **CLOSED** |

---

## 2. Committed Files & SHA-256 Digests (`wc-opti @ 14df69e7`, delta over `ad9f2dd1`)

| File | Status | Lines | Bare Asserts | SHA-256 |
| :--- | :--- | ---: | ---: | :--- |
| `src/wc_opti/orthtriad_qsi_gate.py` | Modified (`556fbd95`) | 2,850 | 0 | `26592505c93dadca5e47d49fb9a69161e3530511f7d915c90f954c8964189df1` |
| `scripts/stage_halo_dec13_dryrun.py` | Modified (`556fbd95`) | 333 | 0 | `1c73f99396b8948373b2df82985d115cd673b21200afbbec85d44feeddc87671` |
| `scripts/modal_halo_orthtriad_h200.py` | Modified (`14df69e7`) | 3,391 | 0 | `a233a6401714b4f54fb573607ba61f9aca54ab3c81579d35bd8d1fcf28916e91` |
| `src/wc_opti/eval_orthtriad_wc.py` | Added/Fixed (`14df69e7`) | 1,448 | 0 | `05ac84b49208afbc67b9a1494f7440049124774ead247f4643f9b78688ff8521` |
| `scripts/modal_halo_eval_h200.py` | Added/Fixed (`14df69e7`) | 1,218 | 0 | `1a51f50b674198cd3dba9b46496717a7ef61aee3457eab1f947262d5788c3805` |
| `tests/test_halo_coentry2_and_eval.py` | Added/Expanded (`14df69e7`) | 1,436 | 0 | `240ba0a5522ca90371927dfd6d65b2c6514d71f7ff0e4f237b79748afb5de8f2` |
| `tests/test_orthtriad_qsi_gate.py` | Modified (`14df69e7`) | 3,015 | 0 | `85e2e3ce5cc1c2c051cf698fe1bf1ba02f3bbf2e54625525a8315d6bda857b00` |

---

## 3. Verification Gates (`$0`, CPU-Only, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`)

- **Existing Suite (`tests/test_orthtriad_qsi_gate.py`):** **`26/26 PASS`** across `-I -B` (`13.20s`), `-I -O -B` (`19.18s`), and `-I -B -W error` (`12.90s`).
- **Co-Entry #2 Overlay + Pickle + Eval + R9 Remediation Suite (`tests/test_halo_coentry2_and_eval.py`):** **`12/12 PASS`** across `-I -B` (`4.59s`), `-I -O -B` (`4.67s`), and `-I -B -W error` (`4.51s`), total **`38/38 PASS`**, covering all prior controls plus R9 `P0-1`, `P0-2`, `P1-1..P1-5` real-signature & fail-closed negative controls.
- **`3x -I` Bit-Exact Dry-Run Parity (`-I -B` == `-I -O -B` == `-I -B -W error`):**
  - `scripts/modal_halo_orthtriad_h200.py --stage coentry2-3h --dry-run` -> `af44a47bbe66efddd273aa3593c7b160e725a73f87b1b764e4ff8a62256955c3` (`10,859 B`)
  - `scripts/modal_halo_orthtriad_h200.py --stage flagship1-8h --dry-run` -> `7e88bb41aaea9bba3eb3608a6831ca24e10711ea429ef94196c5e31076d27b37` (`10,841 B`)
  - `scripts/modal_halo_eval_h200.py --target flagship1 --smoke-eval --dry-run` -> `db803ce66d046efd4ec98378a9982d3ecdb770786d3840f30875d106feadfcb8` (`5,961 B`, `confusable_skeleton_hardened: true`)
  - `scripts/modal_halo_eval_h200.py --target coentry2 --full-eval --dry-run` -> `014dc700e3c3786577081f27424b030bd025011c1cf9f8821965c69c7a77ce83` (`6,014 B`, `confusable_skeleton_hardened: true`, `0` overlap)
- **Profile Guard Negative Controls:** `--modal-profile mlabs` and `MODAL_PROFILE=mlabs` both exit `rc=1` (`ERR_FORBIDDEN_MODAL_PROFILE`) on both runners.
- **Modal 1.7.0 Offline App+Image Load (`$0`, `0` network calls):**
  - `MODAL_PROFILE=ahraz-arifuddin`: constructed `App('halo-orthtriad-qsi-h200')` and `App('halo-orthtriad-eval-h200')` cleanly (`rc=0`).
  - Unset `MODAL_PROFILE` and `MODAL_PROFILE=mlabs`: both failed closed (`ERR_FORBIDDEN_MODAL_PROFILE`) on import before constructing Apps.
- **Hygiene & Safety Scan (`audit-check --safety-scan`):** `PASS` on `$HOME/Projects/wc-opti` (`352` files, `101` `.py`, `59` `.json`, `crlf=0`, `pycache=0`, `leak=0`, `syntax_error=0`, `bare_assert=0`, `safety_findings=0`, `path_findings=0`, `symlink=0`); `0` `halo-private` files in git; `wc-showcase#1 @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` (`dirty=0`) untouched.

---

## 4. R10 Fast Delta Audit Reproduction Commands (`$0`)

```bash
cd "$HOME/Projects/wc-opti"
git show --stat 14df69e7d855b29983e89282dd9413929499db89
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 "$PY" -I -B tests/test_halo_coentry2_and_eval.py
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 "$PY" -I -B tests/test_orthtriad_qsi_gate.py
PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" \
  python3 -B -m aletheia audit-check "$HOME/Projects/wc-opti" --safety-scan
```
