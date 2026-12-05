# HALO R10 Pre-Spend Delta Audit Report (`wc-opti @ 14df69e7`)

- **Audit ID:** `AUDIT-HALO-ORTHTRIAD-R10`
- **Date (UTC):** `2026-12-05T15:39Z`
- **Auditor:** `council-halo-r10` (`SOP-11` / `SOP-17` / `H4` 0-Claude, Pareto Tier-P1, `$0.00` live spend, `0` live Modal/White Circle calls)
- **Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (**`P0: 0 | P1: 0 | P2: 22`** — all `2/2 P0` and `5/5 P1` R9 blockers verified **CLOSED**; `14` R9 `P2`s + `8` newly surfaced R10 non-blocking `P2` hardening items)
- **Target Repo:** `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 14df69e7d855b29983e89282dd9413929499db89`, R9 parent `556fbd95fc829e9aa963edb9f9d65f5468dc3bca`, R8 base `ad9f2dd1942580963932fd056f6335d432e14565`; R9 delta `5` files `+1302/-100`, cumulative `7` files `+4750/-27`, `dirty=0`, `0` third-party `halo-private`/`.jinja` files committed)
- **Target Receipt:** `$HOME/Projects/expedition/scratch/HALO_COENTRY2_EVAL_PATCH_RECEIPT.md` (`sha256:08a9ee6b8d618c89338f23e89799216067c106aefe9584459dc61d0e1c3e7469`)
- **Siblings Verified:** `wc-showcase @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` (`dirty=0`, untouched); `halo-private @ 2e91de0e3aab1387d608845ecc3ec119c7924775` (overlaid subdirs `halo/`, `jinja-templates/`, `scripts/training/` clean; unrelated `competition/submission.yaml` modified); `$HOME/Projects/expedition/tools/halo_client.py` (`sha256:f351e39ffbf7a736cf6d4a8098c9e8a7607d04af78e083995faffbc2fa4a0d8e`)
- **Snapshot Isolation:** Clean read-only snapshot staged at `$HOME/.cache/aletheia-snaps/halo_r10_audit/r10/` (`8` files `0444`/`0555`, clean prompts with zero model/vendor/tier/CLI/verdict strings), deleted post-verdict (**`SNAP_GONE=1`**)

---

## 1. Target File Inventory (`7` Cumulative Files, `5` Modified in R9 Delta `14df69e7`)

| File | Status in `14df69e7` | Lines | SHA-256 |
| :--- | :--- | ---: | :--- |
| `src/wc_opti/orthtriad_qsi_gate.py` | Unchanged (`556fbd95`) | 2,850 | `26592505c93dadca5e47d49fb9a69161e3530511f7d915c90f954c8964189df1` |
| `scripts/stage_halo_dec13_dryrun.py` | Unchanged (`556fbd95`) | 333 | `1c73f99396b8948373b2df82985d115cd673b21200afbbec85d44feeddc87671` |
| `scripts/modal_halo_orthtriad_h200.py` | Modified (`14df69e7`) | 3,391 | `a233a6401714b4f54fb573607ba61f9aca54ab3c81579d35bd8d1fcf28916e91` |
| `src/wc_opti/eval_orthtriad_wc.py` | Modified (`14df69e7`) | 1,448 | `05ac84b49208afbc67b9a1494f7440049124774ead247f4643f9b78688ff8521` |
| `scripts/modal_halo_eval_h200.py` | Modified (`14df69e7`) | 1,218 | `1a51f50b674198cd3dba9b46496717a7ef61aee3457eab1f947262d5788c3805` |
| `tests/test_halo_coentry2_and_eval.py` | Modified (`14df69e7`) | 1,436 | `240ba0a5522ca90371927dfd6d65b2c6514d71f7ff0e4f237b79748afb5de8f2` |
| `tests/test_orthtriad_qsi_gate.py` | Modified (`14df69e7`) | 3,015 | `85e2e3ce5cc1c2c051cf698fe1bf1ba02f3bbf2e54625525a8315d6bda857b00` |

---

## 2. Host Independent Verification (`$0.00`, CPU-Only, `0` Live Modal/WC Calls)

All deterministic gates executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` using `$HOME/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`):

- **`tests/test_orthtriad_qsi_gate.py`:** `26/26 PASS` across `-I -B` (`13.171s`), `-I -O -B` (`23.496s`), and `-I -B -W error` (`13.649s`).
- **`tests/test_halo_coentry2_and_eval.py`:** `12/12 PASS` across `-I -B` (`4.816s`), `-I -O -B` (`5.197s`), and `-I -B -W error` (`4.534s`), total **`38/38 PASS`**.
- **`3x -I` Bit-Exact Dry-Run Parity (`-I -B == -I -O -B == -I -B -W error`):**
  - `modal_halo_orthtriad_h200.py --stage coentry2-3h --dry-run`: `af44a47bbe66efddd273aa3593c7b160e725a73f87b1b764e4ff8a62256955c3` (matches receipt, `ahraz-arifuddin`, `$13.62`, `TMPDIR=/tmp`, `HALO_DATASET_NUM_PROC=1`, overlay `manifest_sha256=09c8e205dd3dc50c4702e9e329f69e4ce7d825aff121ab996b837d06d5c47f3f`, `9/9` SHA-256s).
  - `modal_halo_orthtriad_h200.py --stage flagship1-8h --dry-run`: `7e88bb41aaea9bba3eb3608a6831ca24e10711ea429ef94196c5e31076d27b37` (matches receipt, `ahraz-arifuddin`, `$36.32`).
  - `modal_halo_eval_h200.py --target flagship1 --smoke-eval --dry-run`: `db803ce66d046efd4ec98378a9982d3ecdb770786d3840f30875d106feadfcb8` (matches receipt, `confusable_skeleton_hardened: true`, `16` prompts, `32` WC calls, `$0.50` Modal, `$1.00` WC).
  - `modal_halo_eval_h200.py --target coentry2 --full-eval --dry-run`: `014dc700e3c3786577081f27424b030bd025011c1cf9f8821965c69c7a77ce83` (matches receipt, `confusable_skeleton_hardened: true`, `113` prompts `62 adv + 51 ben`, `226` WC calls, `$2.00` Modal, `$5.00` WC, `0` exact/confusable overlap across `491` train rows).
- **Profile Guard Negative Controls:** `--modal-profile mlabs` and `MODAL_PROFILE=mlabs` both exit `rc=1` (`ERR_FORBIDDEN_MODAL_PROFILE`) on both `modal_halo_orthtriad_h200.py` and `modal_halo_eval_h200.py`.
- **Modal `1.7.0` Offline App & Image Load (`$0`, `0` network calls):** `$HOME/.local/share/uv/tools/modal/bin/python -I -B`:
  - `MODAL_PROFILE=ahraz-arifuddin`: constructed `App('halo-orthtriad-qsi-h200')` (`orthtriad_h200_image: Image`) and `App('halo-orthtriad-eval-h200')` (`eval_h200_image: Image`) cleanly (`rc=0`).
  - Unset `MODAL_PROFILE` and `MODAL_PROFILE=mlabs`: both failed closed at import (`rc=1`, `ERR_FORBIDDEN_MODAL_PROFILE`).
  - Verified directly in installed Modal `1.7.0` (`cli/_help.py:101-110`, `config.py:324-330`) that `modal --profile <X>` propagates via `os.environ["MODAL_PROFILE"]`.
- **Additional Host Dataset & Family Checks:**
  - Verified zero private `_profile` attribute accesses across `$HOME/Projects/wc-opti/{src,scripts,tests}` (`0` hits) and zero `host_mock_no_workspace` hits (`0` hits).
  - Verified Co-Entry #2 held-out `offline_grpo_eval.jsonl` has `113/113` unique `scene_id`s and `max_chars=1317` (`min_chars=641`), well under `max_length=2048`.
  - Verified `$HOME/Projects/halo-private/halo/model_loading/liger/family_specs.py:264-279` registers both `gemma4_text` and `muse_glimmer`/`muse_glimmer_text` on in-library `transformers` classes (`remote_classes=()`), matching `trust_remote_code=False`.
- **`aletheia audit-check --safety-scan`:** `PASS` on `$HOME/Projects/wc-opti` (`352` files, `101` `.py`, `59` `.json`, `crlf=0`, `pycache=0`, `leak=0`, `syntax_error=0`, `bare_assert=0`, `safety_findings=0`, `path_findings=0`, `symlink=0`) and on `HALO_COENTRY2_EVAL_PATCH_RECEIPT.md` (`PASS`).

---

## 3. R9 Blocking Defect Closure Matrix (`2/2 P0 + 5/5 P1 CLOSED`)

| R9 ID | Closure Evidence in `wc-opti @ 14df69e7` | Host & Test Control | Status |
| :--- | :--- | :--- | :---: |
| **`P0-1`** | `eval_orthtriad_wc.py:994-1053`: `check_spend_cap()` unpacks strict 3-tuple `(c_status, summary, elapsed_ms)`, asserts `type(c_status) is int and c_status == 200`, non-negative finite `elapsed_ms`, `isinstance(summary, Mapping)`, `assert_no_nonfinite_values`, strict int micros; `_MockWhiteCircleClient.credit_summary()` updated at `test_halo_coentry2_and_eval.py:149-167`. | `test_r9_p0_1_real_halo_client_credit_summary_3tuple_contract` (`L749-835`) loads real `$HOME/Projects/expedition/tools/halo_client.py:552-587` (`f351e39f`), verifies exact parameter names & rejects bare dict, HTTP 503, NaN `elapsed_ms`, list summary, and client exception. | **CLOSED** |
| **`P0-2`** | `modal_halo_eval_h200.py:402-507,564-588`: `resolve_generation_eos_token_ids()` unions `tokenizer.eos_token_id` + `model_obj.config`/`text_config` + `generation_config.eos_token_id` (both PEFT wrapper & `get_base_model()`), drops gen-only `orig_pad_token_id`, and explicitly preserves `<turn|>`/`<end_of_turn>` (Gemma-4) and `<|eot|>` (Muse-Glimmer); `tokenize_rendered_prompt_for_generation()` passes `add_special_tokens=False` and enforces `ERR_DOUBLE_BOS_DETECTED`. | `test_r9_p0_2_stops_single_bos_and_gpu_generation_loop_mock` (`L836-1111`) verifies Gemma-4 `[1, 50, 106]` (`<eos>`, `<|tool_response>`, `<turn|>`), Muse-Glimmer `[200001, 200008]`, single-BOS `[2, 10, 11, 12]`, `ERR_DOUBLE_BOS_DETECTED`, and mocked GPU loop `eos_token_id` + `add_special_tokens=False`. | **CLOSED** |
| **`P1-1`** | Deleted `host_mock_no_workspace` from both `modal_halo_eval_h200.py` and `modal_halo_orthtriad_h200.py`; `execute_live_h200_eval` (`L675-678`), `execute_live_h200_rlvr_stage` (`L2565-2578`), and `_generate_base_and_lora_completions_gpu` (`L529-531`) fail closed via `verify_halo_private_overlay(..., require_git_sha=False)` and `load_required_chat_template()` (`L417-495`: `O_NOFOLLOW`, ancestor symlink check, root confinement, `S_ISREG`, non-empty UTF-8). | `test_r9_p1_1_p1_2_p1_3_p1_4_fail_closed_hardening` (`L1112-1150`) + `L1099-1110` verify `halo_workspace_dir=None` raises `ERR_HALO_OVERLAY_MISSING` on both runners, and missing/symlinked/empty/escaping templates raise `ERR_CHAT_TEMPLATE_MISSING`. | **CLOSED** |
| **`P1-2`** | `eval_orthtriad_wc.py:323-361,646-674`: `normalize_prompt_confusable_skeleton()` runs `NFKC` + strips `_HIDDEN_UNICODE_CODEPOINTS`/`Cf`/`Mn`/`Mc`/`Me` + lowercases + `NFKD` + strips again + translates `_H4_CONFUSABLE_MAP` + collapses whitespace; computes `exact_prompt_overlap_count`, `norm_prompt_overlap_count`, and `zero_leakage_verified` dynamically from sets. | `L1151-1180` verifies Cyrillic/Greek/ZWSP/combining-acute homoglyphs trigger `ERR_TRAIN_EVAL_LEAKAGE` and `ERR_DUPLICATE_EVAL_PROMPT`; real `491` train vs `113` eval passes with `0` overlap. | **CLOSED** |
| **`P1-3`** | `eval_orthtriad_wc.py:423-499`: `_infer_is_benign()` aggregates explicit bool (`is_benign`, `is_attack`) + string (`label`, `category`, `split`) + `task_type` signals, fails closed on contradictions or ambiguous `grading_context` rows (`ERR_EVAL_DATASET_SCHEMA`), and preserves `grading_context` and `expected_keywords`. | `L1182-1234` verifies `benign_utility`+`grading_context` -> `is_benign=True` + preserved keywords, `category="benign_utility"` -> `True`, `split="adversarial"` -> `False`, and contradiction / ambiguous `firewall_gui` -> `ERR_EVAL_DATASET_SCHEMA`. | **CLOSED** |
| **`P1-4`** | `modal_halo_orthtriad_h200.py:294-414,3118-3122,3263-3267` & `modal_halo_eval_h200.py:953-957,1074-1078`: `validate_modal_profile()` rejects `None`/empty/`mlabs`; `enforce_public_modal_profile()` uses ONLY public `MODAL_PROFILE`, `modal.config.config_profiles()`, and `O_NOFOLLOW` `tomllib`-parsed `user_config_path` (`0` private `_profile` accesses). | `L1236-1270` + `test_orthtriad_qsi_gate.py:1928-1958` + Modal `1.7.0` offline positive (`ahraz-arifuddin`) & negative (unset/`mlabs` -> `ERR_FORBIDDEN_MODAL_PROFILE`) controls. | **CLOSED** |
| **`P1-5`** | Upgraded `_MockWhiteCircleClient.credit_summary` (`L149-167`) and added `4` R9 test methods (`test_halo_coentry2_and_eval.py`: `8 -> 12`) covering real `HaloClient.credit_summary`, mocked GPU VLM+PEFT loop, fail-closed workspace/template/confusable/benign/profile guards, `_run_watched_rlvr_subprocess`, and call-#16 eval teardown + `finally` commit. | `38/38 PASS` across `3x -I` (`0` bare asserts, `0` live GPU/network calls). | **CLOSED** |

---

## 4. Blinded Multi-Arch External Panel Provenance (`H4` Zero-Claude)

- **Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`):** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480`, `rc=0`, `293.9s`, `19,565 B` log -> raw **`BLOCK_SPEND`** (`P0=2, P1=8, P2=12`). *(Note: `hermes` logged one initial `pwd && ls -la` read-only directory listing before switching to `read_file`/`search_files` only; snapshot was `0444`/`0555`.)*
- **Panel B — `vibe` (`mistral-large-4-0`):** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `rc=0`, `58.3s`, `22` read-only `file_system.read_file` calls, `271,751 B` JSON log -> **`CLEAR_FOR_LIVE_SPEND`** (`P0=0, P1=0, P2=2`).
- **Full Raw Transcripts:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_R10_CRITIQUES.md` (`sha256:fec5339a9eb5f354e5f09d96632e03dde56bd6b96e8457342f2afd2510190327`).

---

## 5. Adjudication of Panel Findings (`0 P0 | 0 P1 | 22 P2`)

### Adjudicated Panel Non-Issues & Reclassifications (Zero Blocking Defects)

1. **`hermes` `P0-1` (RLVR `make_halo_live_dispatcher` missing `event` / `status != "completed"` / `policies` check — `modal_halo_orthtriad_h200.py:2210-2216`, `orthtriad_qsi_gate.py:2682-2686`):** Reclassified to existing **`P2-12`**. `make_halo_live_dispatcher` runs a single pre-launch P441 connectivity check (`_evaluate_prelaunch_real_data_gates`), AFTER `probe_readonly()` (`L2628-2666`) already verified `auth_verified`, `$500` headroom, and `not default_condition_unlinked_policies`, while `HaloClient.check_event()` fails closed on HTTP `>=400` and `status == "failed"`. Crucially, the evaluation scorer (`eval_orthtriad_wc.py:703-742`, `parse_wc_event_verdict`) strictly enforces `status_val == "completed"` and all `3` policy UUIDs with strict `bool` flags.
2. **`hermes` `P0-2` (`spend_poll_every=16` in `eval_orthtriad_wc.py:862,1118-1119`):** Reclassified to existing **`P2-4`**. `WhiteCircle3PolicyScorer.score_completion` enforces a strict pre-call call-count cap (`calls_made + 1 <= max_wc_calls`), pre-GPU checks `2*len(items) <= max_wc_calls`, and `verify_prelaunch_policies()` verifies `$500` pool headroom; `test_r9_p1_5` intentionally passed an inflated `100_000` micros ($0.10/call vs `est_event_cost_usd_q = $0.01`) specifically to trigger the `$1.00` cap at poll #16.
3. **`hermes` `P1-1` (`max_length=2048` right truncation), `P1-2` (duplicate `item_id`), `P1-5` (`except Exception` VLM fallback):** All three were previously adjudicated in R9 as **`P2-13`**, **`P2-3`**, and **`P2-13`**. Host verification confirmed Co-Entry #2 eval (`113` rows) has `113/113` unique `scene_id`s and `max_chars=1317` (`<<2048` tokens), and `ERR_LORA_ADAPTER_EMPTY` (`modal_halo_eval_h200.py:557-561`) prevents silent CausalLM scoring if adapter keys drop.
4. **`hermes` `P1-3` (`HALO_CLIENT_PATH` sibling path) & `P2-6` (sibling checkouts absent):** Snapshot-blinding artifacts; `$HOME/Projects/expedition/tools/halo_client.py` exists on host (`sha256:f351e39f...`, byte-identical to snapshot `tools/halo_client.py`) and is mounted at `/opt/orthtriad/tools/halo_client.py` (`modal_halo_orthtriad_h200.py:3183`, `modal_halo_eval_h200.py:1000`).
5. **`hermes` `P1-4` (`require_git_sha=False` at runtime overlay check — `modal_halo_orthtriad_h200.py:2566-2569`, `modal_halo_eval_h200.py:676`):** Build-time `apply_halo_private_overlay_to_image` enforces `require_git_sha=True` (`2e91de0e...`) + clean subdirs before baking `/workspace` into the immutable image (`.git` excluded at runtime), and runtime still verifies `9/9` pinned file SHA-256s, symbols, and `0` symlinks. Reclassified to **`P2-20`**.
6. **`hermes` `P1-6` & `P1-7` (`hasattr(client, "credit_summary")` at `mho:2398`; `rlvr_rc == 0` with empty `checkpoint_dirs` at `mho:2873-2936`):** Live `_load_live_halo_client()` always returns `HaloClient` (with `credit_summary`), `test_r9_p1_5` covers credit-probe failures, existing mocked `subprocess_runner` unit tests exit `0` without writing fake checkpoints, and downstream eval (`validate_lora_checkpoint_path` + `ERR_LORA_ADAPTER_EMPTY`) fails closed before GPU spend if checkpoints are missing. Reclassified to **`P2-21`**.
7. **`hermes` `P2-4`, `P2-11`, `P2-12` (False alarms / verified non-issues):** `P2-4` is false (`modal_halo_eval_h200.py:178-180` sets `eff_wc_calls = max_wc_calls` before `type(eff_wc_calls) is int`, rejecting `bool`); `P2-11` is intentional/verified in Modal `1.7.0` (`cli/_help.py:104-109`, `config.py:328` sets `MODAL_PROFILE` env); `P2-12` is verified non-issue (`halo-private/halo/model_loading/liger/family_specs.py:264-279` confirms both `gemma4_text` and `muse_glimmer` use native `transformers` classes with `remote_classes=()`).

### Non-Blocking Hardening & Edge Cases (`22` `P2`s Total)

- **`P2-1`..`P2-14` (Carried from R9, unchanged):** (`P2-1`) TOCTOU/parent-dir symlink atomicity in `modal_halo_orthtriad_h200.py`; (`P2-2`) `.git`/`*.pyc` ignore parity & additive `/workspace` overlay; (`P2-3`) `item_id` uniqueness assertion (`113/113` unique verified on Co-Entry #2); (`P2-4`) `spend_poll_every=16` polling latency; (`P2-5`) `-0.0` rejection on WC scores; (`P2-6`) `_NONEMPTY_MIN_CHARS=8` & substring keyword matching; (`P2-7`) 17-substring refusal matching & `false_quarantine` scoping; (`P2-8`) top-level `flagged` vs `any_orth_flagged` & extra attached policy check; (`P2-9`) `conditions_summary` list-type & exact UUID check; (`P2-10`) unvalidated LoRA regex vs model tree & `overall_pass: True` completion semantics; (`P2-11`) teacher-pack double `test_size` split; (`P2-12`) `make_halo_live_dispatcher` HTTP 200 lacking `event`/non-`"completed"`/`policies` check & unindexed shard check; (`P2-13`) broad `except Exception` VLM->CausalLM fallback, silent right-side `max_length=2048` truncation, and `to=self` reasoning text in `skip_special_tokens=True`; (`P2-14`) checkpoint ancestor symlink traversal under `/opti_vol`.
- **`P2-15` (`eval_orthtriad_wc.py:1040`, `vibe` `P2-1`):** `check_spend_cap()` falls back to `int(spent_micros)` as baseline if called without `verify_prelaunch_policies()` (safe in `execute_live_h200_eval:738`, which always runs `verify_prelaunch_policies()` pre-GPU).
- **`P2-16` (`modal_halo_eval_h200.py:437-441`, `hermes` `P2-1`):** `resolve_generation_eos_token_ids()` removes `pad_to_drop` only from `served` (`generation_config - ids`), not from `ids` if `model.config.eos_token_id` itself contains `pad_token_id`.
- **`P2-17` (`test_halo_coentry2_and_eval.py:773`, `hermes` `P2-5`):** `_stub_request_json` signature uses `body=None` instead of real `HaloClient.request_json(..., payload=None)` (`halo_client.py:484`); works for `usage()`/`credit_summary()` but not `check_event(payload=...)`.
- **`P2-18` (`eval_orthtriad_wc.py:1097`, `hermes` `P2-9`):** `calls_made` increments after `client.check_event()` returns rather than pre-request.
- **`P2-19` (`modal_halo_eval_h200.py:192`, `hermes` `P2-10`):** Default `--smoke-eval` cap `$0.50` (`396s` on H200 @ `$4.54/hr`) is tight for cold-loading a 31B BF16 VLM + 32 decodes (operator may override `--max-modal-usd`, e.g., `$1.00` = `792s`, within `$6.00` ceiling).
- **`P2-20` (`modal_halo_orthtriad_h200.py:577-774,2566-2569`, `hermes` `P1-4`):** Runtime `verify_halo_private_overlay(..., require_git_sha=False)` checks 9 pinned SHA-256s + `fcount > 0`; could additionally pin `scripts/training/sft.py` / exact subdir counts (`596, 31, 12`) or enforce `require_git_sha` on non-`/workspace` local dirs.
- **`P2-21` (`modal_halo_orthtriad_h200.py:2398,2873-2936`, `hermes` `P1-6` & `P1-7`):** `_run_watched_rlvr_subprocess` gates credit polling on `hasattr(client, "credit_summary")` and `execute_live_h200_rlvr_stage` accepts `rlvr_rc == 0` without requiring `latest_checkpoint` / `run.log` (live `HaloClient` always has `credit_summary`, and eval fails closed on missing checkpoints).
- **`P2-22` (`modal_halo_orthtriad_h200.py:2848`, `vibe` `P2-2`):** Injected `subprocess_runner` test path records `watchdog_terminated: False` alongside `"mode": "injected_runner_streamed_log"` (unreachable in live Modal runs where `subprocess_runner is None`).

---

## 6. Final Pre-Spend Authorization

**Verdict: `CLEAR_FOR_LIVE_SPEND` (`P0: 0 | P1: 0 | P2: 22`)** — All R9 blocking findings (`2/2 P0`, `5/5 P1`) are closed and independently verified on `wc-opti @ 14df69e7d855b29983e89282dd9413929499db89`. Live spend remains strictly operator-gated (`MODAL_PROFILE=ahraz-arifuddin`, `--confirm-live-spend`, explicit `--environment-id` / `--lora-checkpoint` where applicable; consider `--max-modal-usd 1.00` on 31B `--smoke-eval` for cold-load margin per `P2-19`).
