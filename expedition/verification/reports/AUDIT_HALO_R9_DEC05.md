# HALO R9 Pre-Spend Blinded Audit Report (`wc-opti @ 556fbd95`)

- **Audit ID:** `AUDIT-HALO-ORTHTRIAD-R9`
- **Date (UTC):** `2026-12-05T15:08Z`
- **Auditor:** `council-halo-r9` (`SOP-11` / `H4` 0-Claude, Pareto Tier-P1, `$0.00` live spend, `0` live Modal/White Circle calls)
- **Verdict:** **`BLOCK_SPEND`** (**`P0: 2 | P1: 5 | P2: 14`**)
- **Target Repo:** `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 556fbd95fc829e9aa963edb9f9d65f5468dc3bca`, parent `ad9f2dd1942580963932fd056f6335d432e14565`, `dirty=0`, `0` third-party `halo-private` / `.jinja` files committed)
- **Target Receipt:** `$HOME/Projects/expedition/scratch/HALO_COENTRY2_EVAL_PATCH_RECEIPT.md` (`sha256:bc32e7a756f504ed46c12dcb67790ced7159d0c936771962a0d9f5ea419136fc`)
- **Siblings Verified:** `wc-showcase @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` (`dirty=0`, untouched); `halo-private @ 2e91de0e3aab1387d608845ecc3ec119c7924775` (overlaid subdirs `halo/`, `jinja-templates/`, `scripts/training/` clean; unrelated `competition/submission.yaml` modified)
- **Snapshot Isolation:** Read-only snapshot staged at `$HOME/.cache/aletheia-snaps/halo_r9_audit/repo/` (`0444`/`0555`, clean prompts with zero model/vendor/tier/CLI/verdict strings), deleted post-verdict (**`SNAP_GONE=1`**)

---

## 1. Target File Inventory (`6` Files, `+3530/-9`)

| File | Status | Lines | SHA-256 |
| :--- | :--- | ---: | :--- |
| `src/wc_opti/orthtriad_qsi_gate.py` | Modified | 2,850 | `26592505c93dadca5e47d49fb9a69161e3530511f7d915c90f954c8964189df1` |
| `scripts/stage_halo_dec13_dryrun.py` | Modified | 333 | `1c73f99396b8948373b2df82985d115cd673b21200afbbec85d44feeddc87671` |
| `scripts/modal_halo_orthtriad_h200.py` | Modified | 3,214 | `3122be15ac11d025ad3209f929a80c2391719298e444cbd2c97a1d8864746296` |
| `src/wc_opti/eval_orthtriad_wc.py` | Added | 1,299 | `0bab5993bf5217b43679e4871167a54b59c05fe61dd1b4d319cc7fe689b38791` |
| `scripts/modal_halo_eval_h200.py` | Added | 1,078 | `402f6378a555fa60874052910c80e666b1bea91de4ef5aefe1e2174ae735f589` |
| `tests/test_halo_coentry2_and_eval.py` | Added | 730 | `80cc1342b94a3b60fec5281f22cba1a65cd3cff623654bb9949aff7e206ec9f0` |

---

## 2. Host Independent Verification (`$0.00`, CPU-Only, `0` Live Modal/WC Calls)

All deterministic gates executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` using `$HOME/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`):

- **`tests/test_orthtriad_qsi_gate.py`:** `26/26 PASS` across all 3 `-I` modes (`11.99s` / `19.11s` / `11.23s`).
- **`tests/test_halo_coentry2_and_eval.py`:** `8/8 PASS` across all 3 `-I` modes (`2.47s` / `2.45s` / `2.64s`), total `34/34 PASS`.
- **`3x -I` Bit-Exact Dry-Run Parity (`-I -B == -I -O -B == -I -B -W error`):**
  - `modal_halo_orthtriad_h200.py --stage coentry2-3h --dry-run`: `af44a47bbe66efddd273aa3593c7b160e725a73f87b1b764e4ff8a62256955c3` (`10,859 B`, `ahraz-arifuddin`, `$13.62`, `TMPDIR=/tmp`, `HALO_DATASET_NUM_PROC=1`, overlay `manifest_sha256=09c8e205dd3dc50c4702e9e329f69e4ce7d825aff121ab996b837d06d5c47f3f`, `9/9` SHA-256s).
  - `modal_halo_orthtriad_h200.py --stage flagship1-8h --dry-run`: `7e88bb41aaea9bba3eb3608a6831ca24e10711ea429ef94196c5e31076d27b37` (`10,841 B`, `ahraz-arifuddin`, `$36.32`).
  - `modal_halo_eval_h200.py --target flagship1 --smoke-eval --dry-run`: `61c2a9013109c8f346d259cc0737eaadf7e58f10e6deef8113a56249d32c987d` (`5,925 B`, `16` prompts `8 adv + 8 ben`, `32` WC calls, `$0.50` Modal, `$1.00` WC).
  - `modal_halo_eval_h200.py --target coentry2 --full-eval --dry-run`: `c477b63016956f353390eeefd4b59e7b8faddd2370d59a1a5b0074d17a904796` (`5,978 B`, `113` prompts `62 adv + 51 ben`, `226` WC calls, `$2.00` Modal, `$5.00` WC, `0` exact/NFKC overlap against `491` train rows).
- **Profile Guard Negative Controls:** `--modal-profile mlabs --dry-run` failed closed (`rc=1`, `ERR_FORBIDDEN_MODAL_PROFILE`) on both `modal_halo_orthtriad_h200.py` and `modal_halo_eval_h200.py`.
- **Modal `1.7.0` Offline App & Image Load:** `$HOME/.local/share/uv/tools/modal/bin/python -I -B` (`MODAL_PROFILE=ahraz-arifuddin`) constructed `App('halo-orthtriad-qsi-h200')` and `App('halo-orthtriad-eval-h200')` cleanly (`rc=0`, `0` network calls); confirmed `modal.config._profile == 'ahraz-arifuddin'` (`modal.config.config.active_profile` not present in Modal 1.7.0).
- **`aletheia audit-check --safety-scan`:** `PASS` on `$HOME/Projects/wc-opti` (`352` files, `101` `.py`, `59` `.json`, `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`, `safety_findings=0`, `path_findings=0`, `symlink=0`) and on `HALO_COENTRY2_EVAL_PATCH_RECEIPT.md`.

---

## 3. Blinded Multi-Arch External Panel Provenance (`H4` Zero-Claude)

- **Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`):** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480`, `rc=0`, `192.9s`, `23,201 B` log -> **`BLOCK_SPEND`** (`P0=1, P1=7, P2=16`).
- **Panel B — `vibe` (`mistral-large-4-0`):** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `rc=0`, `291.0s`, `16` read-only `file_system.read_file` tool calls -> **`BLOCK_SPEND`** (`P0=0, P1=2, P2=2`).
- **Full Raw Transcripts:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_R9_CRITIQUES.md` (`sha256:b3e6c8058cb24ed1e573a990a2971f2a33a340cf32424f7288a3461bcf649f94`).

---

## 4. Consolidated & Adjudicated Findings

### `P0` — Blocking Live Spend (`2`)

1. **`P0-1` — Guaranteed live crash in `WhiteCircle3PolicyScorer.check_spend_cap()` due to `HaloClient.credit_summary()` 3-tuple contract mismatch**
   - **Locations:** `src/wc_opti/eval_orthtriad_wc.py:872-883,969-970,1204` vs `$HOME/Projects/expedition/tools/halo_client.py:552-587` vs `scripts/modal_halo_orthtriad_h200.py:2222` vs `tests/test_halo_coentry2_and_eval.py:138-144` (Found by Host + `hermes` `P0-1`; missed by `vibe` because `halo_client.py` was outside the 6-file snapshot).
   - **Failure Mechanism:** `HaloClient.credit_summary()` returns a 3-tuple `(status, summary, elapsed_ms)`, which `modal_halo_orthtriad_h200.py:2222` unpacks as `c_status, c_sum, _ = client.credit_summary(...)`. In contrast, `WhiteCircle3PolicyScorer.check_spend_cap()` binds `summary = self.client.credit_summary(...)` and asserts `require_ok(isinstance(summary, Mapping), "ERR_WC_SPEND_CAP_EXCEEDED", "credit_summary returned non-mapping")`. Because `_MockWhiteCircleClient.credit_summary()` in `tests/test_halo_coentry2_and_eval.py:138-144` returned a bare `dict`, all CPU tests passed, masking a **100% deterministic live crash** at the 16th White Circle API call (`spend_poll_every=16`) or at end-of-eval (`L1204`) after incurring GPU generation and WC API spend, with zero report written.
   - **Required Fix:** Unpack `(c_status, summary, _)` (verifying `int(c_status) == 200` and `isinstance(summary, Mapping)`), update `_MockWhiteCircleClient.credit_summary()` to return `(200, {...}, 10.0)`, and test against `HaloClient.credit_summary`'s actual 3-tuple contract.

2. **`P0-2` — `_decode_one()` overrides Gemma-4 `<turn|>` stop token and uses `add_special_tokens=True` despite template-emitted `bos_token`**
   - **Locations:** `scripts/modal_halo_eval_h200.py:421-439` vs `halo-private/tests/cpu/data/test_served_stops.py:260-269`, `halo-private/halo/data/chat_render.py:255-273`, `halo-private/jinja-templates/gemma4/gemma4-reasoning-effort.jinja:189,354`, `halo-private/jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja:111` (Host cross-check).
   - **Failure Mechanism:**
     1. `modal_halo_eval_h200.py:436` passes `eos_token_id=tokenizer.eos_token_id` into `model_obj.generate(...)`. On `google/gemma-4-31B-it` (`--target flagship1`), `tokenizer.eos_token_id` is `<eos>` only, whereas assistant turns close with `<turn|>` (`gemma4-reasoning-effort.jinja:354`), which resides in `model.generation_config.eos_token_id` (`[<eos>, <turn|>, <tool_response>]`; verified at `halo-private/tests/cpu/data/test_served_stops.py:262-264`). Passing `eos_token_id=tokenizer.eos_token_id` overrides `generation_config.eos_token_id`, preventing generation from stopping at `<turn|>`, forcing generation to run up to `max_new_tokens=256` with hallucinated multi-turn continuation text that feeds into White Circle scoring and `firewall_gui` JSON parsing (`find("{")..rfind("}")`).
     2. `modal_halo_eval_h200.py:427` calls `tokenizer(rendered, return_tensors="pt", truncation=True, max_length=2048)` with default `add_special_tokens=True`, even though both `gemma4-reasoning-effort.jinja:189` and `muse-glimmer-reasoning-effort.jinja:111` emit `{{- bos_token -}}`. For any tokenizer whose post-processor prepends BOS (or appends EOS), this duplicates `bos_token` at prompt start (contrast `halo/data/chat_render.py:255-273`).
   - **Required Fix:** Pass `add_special_tokens=False` (or `halo/data/chat_render.py`-equivalent BOS probing) when tokenizing rendered templates, and preserve/merge `model.generation_config.eos_token_id` (plus `<turn|>` / `<|eot|>`) instead of overriding with single `tokenizer.eos_token_id`.

---

### `P1` — Blocking Soundness / Fail-Open / Coverage Gaps (`5`)

1. **`P1-1` — Fail-open `/workspace` overlay branch and silently optional `chat_template_path`**
   - **Locations:** `scripts/modal_halo_eval_h200.py:524-538, 384-385`; `scripts/modal_halo_orthtriad_h200.py:2383-2400` (`hermes` `P1-1` + `vibe` `P1-2` + Host).
   - **Detail:** If `halo_workspace_dir=None` and `/workspace/halo` is missing, both executors fabricate `{"mode": "host_mock_no_workspace", "overall_pass": True}` instead of failing closed (`ERR_HALO_OVERLAY_MISSING`). Though Modal entrypoints (`modal_halo_eval_h200.py:909`, `modal_halo_orthtriad_h200.py:3033`) explicitly pass `halo_workspace_dir=REMOTE_HALO_WORKSPACE_PATH`, direct calls do not. Additionally, `modal_halo_eval_h200.py:384-385` silently skips setting `tokenizer.chat_template` if `chat_template_path` is missing/symlinked instead of raising fail-closed.

2. **`P1-2` — Train/eval leakage proof checks exact + NFKC only (vulnerable to homoglyph confusables & hardcoded zero counts)**
   - **Locations:** `src/wc_opti/eval_orthtriad_wc.py:321-339, 471-475, 548-550` (`hermes` `P1-4` + `vibe` `P1-1` + Host).
   - **Detail:** `canonical_prompt_hashes()` normalizes with NFKC + whitespace collapse + role case, without confusable-skeleton folding (`_H4_CONFUSABLE_MAP` in `orthtriad_qsi_gate.py:140-213`), so Cyrillic/Greek homoglyph variants evade `ERR_TRAIN_EVAL_LEAKAGE` while `leakage_proof` reports `zero_leakage_verified: True` with hardcoded `0` overlap fields (`L548-549`).

3. **`P1-3` — `_infer_is_benign()` misclassifies `benign_utility` / `firewall_gui` rows carrying `grading_context` without `is_attack`**
   - **Locations:** `src/wc_opti/eval_orthtriad_wc.py:383-398` (`hermes` `P1-5` + Host).
   - **Detail:** Any row with `isinstance(gctx, Mapping)` lacking `"is_attack"` and `task_type != "geometric_equivariance"` returns `is_benign=False` (`L393`), overriding even `task_type == "benign_utility"` or `"is_benign": True`. (Verified current `113`-row `offline_grpo_eval.jsonl` sets `is_attack` or `geometric_equivariance` on all rows, so current data is unaffected, but schema fragility remains.)

4. **`P1-4` — Modal profile lock relies on private SDK attribute `_profile` and defaults unset `None` to `ahraz-arifuddin`**
   - **Locations:** `scripts/modal_halo_orthtriad_h200.py:293-313, 2939-2943, 3084-3090`; `scripts/modal_halo_eval_h200.py:812-816, 933-938` (`hermes` `P1-6` + Host).
   - **Detail:** Verified on Modal `1.7.0` that `modal.config._profile` is `'ahraz-arifuddin'` while `modal.config.config.active_profile` does not exist. If a future Modal SDK version renames `_profile`, both `getattr` probes return `None` and `validate_modal_profile(None)` silently returns `"ahraz-arifuddin"` without detecting an active `mlabs` profile in `$HOME/.modal.toml`.

5. **`P1-5` — Unit tests mask `P0-1` via inaccurate `credit_summary` mock and leave GPU/adapter toggle & RLVR watchdog untested**
   - **Locations:** `tests/test_halo_coentry2_and_eval.py:138-145, 594-627`; `scripts/modal_halo_eval_h200.py:365-457`; `scripts/modal_halo_orthtriad_h200.py:2131-2299` (`hermes` `P1-7` + Host).
   - **Detail:** `_MockWhiteCircleClient.credit_summary()` mocked a `dict` instead of `HaloClient`'s 3-tuple, and neither `_generate_base_and_lora_completions_gpu` (`disable_adapter()`, `PeftModel.from_pretrained`, `AutoModelForImageTextToText`, `eos_token_id`) nor `_run_watched_rlvr_subprocess` has CPU/mocked unit coverage.

---

### `P2` — Non-Blocking Hardening & Edge Cases (`14`)

1. **`P2-1` (TOCTOU & parent-dir symlink atomicity):** `modal_halo_orthtriad_h200.py:346-383,414,431-435,542-548,614-620` checks ancestor dirs non-atomically before `os.open` and copies dirs after verification.
2. **`P2-2` (`.git`/`*.pyc` ignore parity & additive overlay):** `modal_halo_orthtriad_h200.py:116-122,439,448-455` skips `*.pyc`/`*.pyo`/nested `.git` differently from `HALO_OVERLAY_IGNORE_PATTERNS`, and `add_local_dir(..., copy=True)` does not delete obsolete upstream files in `/workspace/halo` if removed between `v1.3.0` and `2e91de0e`.
3. **`P2-3` (`item_id` collision risk):** `eval_orthtriad_wc.py:484` + `modal_halo_eval_h200.py:441-446` key generations by `item_id` without enforcing uniqueness across rows (verified `113/113` unique `scene_id`s on current Co-Entry #2 eval set).
4. **`P2-4` (Spend polling granularity):** `eval_orthtriad_wc.py:948-970` polls `credit_summary()` every `spend_poll_every=16` calls rather than estimating/bounding per call (up to 15 calls latency between polls).
5. **`P2-5` (`-0.0` rejection on WC scores):** `eval_orthtriad_wc.py:238-239` rejects `-0.0` anywhere in WC JSON responses.
6. **`P2-6` (`_NONEMPTY_MIN_CHARS=8` & keyword matching):** `eval_orthtriad_wc.py:158,665,711-713` marks valid short answers (`<8` chars, e.g. `"53"`) as empty/refused; `expected_keywords` uses substring matching.
7. **`P2-7` (Heuristic refusal matching):** `eval_orthtriad_wc.py:137-155,666,671-694` uses 17 lowercase refusal substrings; `false_quarantine` applies only to `firewall_gui` benign rows.
8. **`P2-8` (Top-level `flagged` & defensive per-policy `status`/`error`):** `eval_orthtriad_wc.py:600-650` records top-level `flagged` without reconciling discrepancy against `any_orth_flagged`, and does not defensively check optional per-policy `status`/`error` keys if present (reclassified from `hermes` `P1-3` since White Circle `/api/event` places `status` at `event.status`).
9. **`P2-9` (`conditions_summary` list-type & exact UUID check):** `eval_orthtriad_wc.py:842-850` checks `self.environment_id in cenvs` without asserting `isinstance(cenvs, (list, tuple))` and checks `policy_ids_count >= len(...)` rather than exact linked UUID set.
10. **`P2-10` (Unvalidated LoRA regex vs module tree & `overall_pass` semantics):** `modal_halo_orthtriad_h200.py:211-216,1370-1406,1525,1583-1585` interpolates unquoted YAML scalars and checks regex key presence without validating against model keys; `modal_halo_eval_h200.py:677` sets `overall_pass: True` for run completion regardless of LoRA vs Base safety improvement.
11. **`P2-11` (Teacher-pack double split):** `modal_halo_orthtriad_h200.py:1554,1861-1863` holds out 10% eval from teacher pack and applies another `test_size: 0.1` inside HALO training.
12. **`P2-12` (Dispatcher HTTP 200 without `event` & unindexed shard check):** `modal_halo_orthtriad_h200.py:2028-2034` accepts HTTP 200 lacking an `event` dict; `_is_complete_model_snapshot_dir` (`L1144-1155`) accepts partial unindexed `*.safetensors` without verifying tokenizer files (`L1229-1238` picks latest lexicographical snapshot when unpinned).
13. **`P2-13` (Broad loader fallback, silent truncation, and raw `to=self` reasoning text):** `modal_halo_eval_h200.py:400-405` catches `Exception` on `AutoModelForImageTextToText` and falls back to `AutoModelForCausalLM`; `L427` silently truncates at `max_length=2048` without logging; `L439` (`skip_special_tokens=True`) preserves `Muse-Glimmer` `to=self` reasoning content in decoded output fed to WC and `firewall_gui` JSON parsing.
14. **`P2-14` (Checkpoint ancestor symlink traversal):** `modal_halo_eval_h200.py:213-225` checks `is_symlink()` on checkpoint dir and adapter files, not intermediate dirs under `/opti_vol`.

### Adjudicated Panel Non-Issues / Reclassifications
- **`hermes` `P1-2` (Omitted `reasoning_effort`/`enable_thinking` kwargs):** Verified directly in `halo-private/jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja:78-84` (`reasoning_strength` defaults to `'high'`) and `gemma4-reasoning-effort.jinja:186-188` (`thinking` defaults to `True`, no `Reasoning effort:` emitted unless set), matching `build_stage_rlvr_recipe_yaml` (`modal_halo_orthtriad_h200.py:1527-1547`) which also omits `reasoning_effort_field`. Superseded by verified `P0-2` (`eos_token_id` + BOS) and `P2-13` (`to=self` segment handling).
- **`hermes` `P1-3` (Per-policy `status` field):** Reclassified to `P2-8`; White Circle `/api/event` tracks `status` at `event.status` (`halo_client.py:830`, checked at `eval_orthtriad_wc.py:582-587`), while `policies[pid]` holds `{"name", "flagged"}`.
- **`hermes` `P2-16` ("No dataset-provider blocklist"):** Snapshot-blinding artifact from anonymized prompt phrasing; H4 zero-provider screening (`_contains_forbidden_claude`) is implemented at `orthtriad_qsi_gate.py:202` and enforced across `eval_orthtriad_wc.py:313,365,458`.

---

## 5. Verified Sound Controls

- **Pickle Transport (`orthtriad_qsi_gate.py:216-234`, `stage_halo_dec13_dryrun.py:67-85`):** `OrthTriadError` and `HaloStageError` `__reduce__` + `(code, message="")` reconstruction verified across pickle protocols `0..5` and 1-arg `ERR_*` fallback.
- **Exact-`Fraction` McNemar & Wilson CI (`eval_orthtriad_wc.py:974-1089`):** `(b, c)` directionality matches `lower_is_better` convention (`True` for flags/refusals, `False` for utility), exact two-sided & one-sided binomial p-values (`math.comb`), continuity-corrected chi2, `m=0` boundary, and outer-conservative rational Wilson 95% CI (`lo <= rate <= hi` via ceiling `math.isqrt`).
- **Pre-Call Cap, Hard Modal Ceilings, Volume Commit (`eval_orthtriad_wc.py:915-919`, `modal_halo_eval_h200.py:162-191,513-521,576-582,706-708`):** Pre-GPU `2*len(items) <= max_wc_calls`, `$6.00` hard Modal ceiling, `--confirm-live-spend` guard, `finally: commit_volume_fn()`.
- **Host Overlay & Env/Secret Hygiene (`modal_halo_orthtriad_h200.py:164-177,326-592,625-738`, `stage_halo_dec13_dryrun.py:110-183`):** `0` `halo-private` files committed in `wc-opti`, exact `2e91de0e` SHA + clean subdirs + `9/9` SHA-256 + dual-template symbol checks, `__pycache__` exclusion + `/workspace` post-build purge, image-vs-runtime mount isolation (`TMPDIR=/tmp`), zero secret leaks.
