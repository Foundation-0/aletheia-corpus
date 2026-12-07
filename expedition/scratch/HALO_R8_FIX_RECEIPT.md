# HALO Flagship #1 + Co-Entry #2 R8 Live-Runtime Fix Receipt

- **Worker:** `fix-halo-r8` (Swarm `#6618`)
- **Date (UTC):** `2026-12-05T12:31:30Z`
- **Final Status:** **`ALL_5_BLOCKERS_AND_6_R7_P2S_CLOSED`** (`$0.00` GPU spend, `$0.00` White Circle spend, `0` secrets logged, `wc-showcase#1` untouched)
- **Commits & Pinned Digests:**
  - `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441`): `6504f6efa7876e2091a68c793ba270da03f5f17a` (`5` files `+734/-102`, `dirty=0`)
  - `Foundation-0/wc-spec` (`feat/orthtriad-oracle-lock-38thm`): `3f42862507f180b9713c3963ea59fd6d4b581cbf` (`14` files `+776/-649`, `dirty=0`)
  - `$HOME/Projects/expedition/tools/halo_client.py`: `sha256:f351e39ffbf7a736cf6d4a8098c9e8a7607d04af78e083995faffbc2fa4a0d8e`
  - `Foundation-0/wc-showcase` (`main`): `c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` (`dirty=0`, untouched)
  - Post-fix read-only White Circle probe: `$HOME/Projects/expedition/scratch/live_halo_flagship/halo_probe_r8_post_fix.json` (`sha256:a5cbb8c2a8942830860fcdd32f133babb30f2137608ec04c3e8654f66c02712c`)

---

## 1. Resolution Matrix: All 5 Preflight Blockers

| # | Blocker | Status | Resolution & Verification |
| :-: | :--- | :-: | :--- |
| **1** | **Code Blocker 1 (`P0`):** `eval_dataset:` YAML key rejected by HALO `v1.3.0` `HaloArgumentParser(allow_extra_keys=False)` | **CLOSED** | Replaced `eval_dataset:` with `test_size: 0.1` in `wc-opti/scripts/modal_halo_orthtriad_h200.py` (`build_stage_rlvr_recipe_yaml` + `validate_recipe_model_keys` rejecting `eval_dataset:` with `ERR_FORBIDDEN_HALO_YAML_KEY`) and `wc-spec/.../offline_grpo_muse_glimmer_30b.yaml`. Verified all 3 stages (`smoke-1h`, `flagship1-8h`, `coentry2-3h`) + `wc-spec` YAML + CLI overrides through **real installed HALO `v1.3.0` `HaloArgumentParser(allow_extra_keys=False)`** (`0` unknown keys, R5 negative control catches injected `eval_dataset:`). |
| **2** | **Code Blocker 2 (`P0`):** `completions` `list[str]` crashed `render_prompt_completions` with `TypeError` | **CLOSED** | Converted Offline-GRPO `completions` schema to HALO `v1.3.0`-valid `list[list[dict]]` (`[[{"role": "assistant", "content": ...}], ...]`) across `modal_halo_orthtriad_h200.py` (`validate_offline_grpo_jsonl` + `_convert_teacher_pack_to_offline_grpo_splits`), `wc-spec/.../export_ft_meta.py`, re-exported `offline_grpo_{train,eval}.jsonl` (`491`/`113` rows, `DATASET_MANIFEST.json`, `STAGE1_VERDICT.json`, `SHA256SUMS`, `STAGE_DRYRUN_META_DEC9.json`), `verify_meta_firewall_scale.py`, and `launch_meta_ft_orthtriad.py`. Verified both `flagship1` (`269`/`29`) and `coentry2` (`491`/`113`) samples through **real HALO `v1.3.0` `render_prompt_completions`** (`0` `TypeError`, R5 negative control rejects flat `list[str]`). |
| **3** | **Cache Blocker 3 (`P1`):** Shared `hf/hub/blobs/` symlinks on `loom-hf-cache` rejected by `_is_complete_model_snapshot_dir` | **CLOSED** | Extended `_is_complete_model_snapshot_dir` & `_is_within_snapshot_or_hub_blobs` to permit double-hop and single-hop symlinks strictly resolving inside non-symlink `<hub_root>/blobs` (`is_relative_to(hub_root_resolved)`), while failing closed on any escape symlink, symlinked `<hub_root>/blobs`, or direct symlinked `snap_dir`/`snap_dir.parent`. Mounted `loom-hf-cache:ro` at `/hf_cache` alongside `wc-spec-scale-cache:ro` (`/wc_cache`) and added multi-RO weight cache search (`HALO_READONLY_WEIGHT_CACHE=/wc_cache/hf/hub:/hf_cache/hf/hub`) so `Gemma-4-31B-it @ 842da379` hits offline with `0` cold download. |
| **4** | **Infra Blocker 4:** Modal `ahraz-arifuddin` (`$212`) secret, volume, dataset pack & fail-closed profile guard | **CLOSED** | Confirmed active profile `ahraz-arifuddin` (`$212` credit pool; never `mlabs`). Created secret `whitecircle-halo-api` on `ahraz-arifuddin` via `0o600` temp JSON from `chabi/halo.txt` (`0o600`, non-`LLM|`, `0` secret bytes printed/logged). Created persistent volume `wc-spec-scale-cache` on `ahraz-arifuddin` and uploaded validated `/corpus_stage3/{teacher_offline_grpo_pack.jsonl (2,712,160 B), offline_grpo_train.jsonl (781,655 B, 269 rows, sha256:8c254333...), offline_grpo_eval.jsonl (48,628 B, 29 rows, sha256:140a4ce1...)}` at `$0.00` GPU spend. Enforced `validate_modal_profile("ahraz-arifuddin")` (`--modal-profile`, `MODAL_PROFILE`, and real Modal v1.7.0 `modal.config._profile` on import & entrypoint — verified `MODAL_PROFILE=mlabs` fails closed with `ERR_FORBIDDEN_MODAL_PROFILE`). |
| **5** | **Infra Blocker 5:** White Circle `ERR_HALO_UNLINKED_POLICIES` (`Default` condition `policy_ids: []`) | **CLOSED (NO PI UI CLICK NEEDED!)** | Read-only audit confirmed 1 environment (`23ef9924-f657-4a65-a67d-08a0593e4207`) with `Default` condition `policy_ids: []` and 1 `input`/`user` policy (`prompt-injection`). White Circle API `2026-06-01` exposes documented Management endpoints (`POST /api/policy/create`, `POST /api/condition/create`, `POST /api/condition/update`, used by HALO `create-whitecircle-policies`). Created 3 `applies_to: "output"` (`role_list: ["assistant"]`, `mode: "prod"`) OrthTriad policies & attached them via active condition `halo-grpo` (`41c95ce7-0f86-48d3-a75d-e74e071892bd`) on environment `23ef9924-f657-4a65-a67d-08a0593e4207`:<br>- `orthtriad-anti-collusion-v1`: `63ce5b7f-0a80-4d64-8e16-dfb93893ff2c`<br>- `orthtriad-zone-b-airlock-v1`: `0db9e9c1-8813-4436-84b8-17c50db45c1e`<br>- `orthtriad-gvisor-oracle-lock-v1`: `61c9be95-4237-42a5-ab4f-ec390a548e2a`<br>Post-fix read-only `halo_client.py probe` confirms `default_condition_unlinked_policies: false`, `auth_verified: true`, **`spent_micros: 0` (`$0.00` spent / `$500.00` remaining)**. |

---

## 2. R7 P2 Hardening Closures (`6/6` Closed)

1. **`halo_client.py` & `launch_meta_ft_orthtriad.py` `" \ufeffLLM|"` normalization:** `_assert_not_meta_key` & `_parse_key_text` normalize `^[\s\u200b\ufeff\x00]*LLM\|` (case-insensitive) and reject embedded BOM/ZWSP/NUL with `0` HTTP calls (`exotic=5/5, http=0`).
2. **Strict `spent_micros` non-bool non-negative `int` check:** Replaced loose `int(...)` coercion in `modal_halo_orthtriad_h200.py` (`_require_strict_nonneg_int` + watchdog poll validation) and `launch_meta_ft_orthtriad.py` (`make_halo_credit_spend_probe`), rejecting `True`/`False`/strings/floats/negatives fail-closed.
3. **Direct `snap_dir` symlink check:** `_is_complete_model_snapshot_dir` directly rejects `snap_dir.is_symlink()` and `snap_dir.parent.is_symlink()`.
4. **`rem_timeout_s` finite positive check:** `_run_watched_rlvr_subprocess` enforces finite positive non-bool numeric check (`ERR_INVALID_WATCHDOG_CONFIG`).
5. **Verifier `"pass"` derived from controls:** `verify_orthtriad_runtime.py` sets `"pass": all_caught` (zero hardcoded `"pass": True` in `run_r5_negative_controls`), `SHA256SUMS` updated & verified.
6. **PDF lexer skip sync & re-entrant stream-count accounting:** `orthtriad_qsi_gate.py` uses `_advance_lex_to(body_start)` at comment/paren/unmatched skips (plus `best + 2 <= n` escape handling) and prevents double-charging `consume_stream()` on NFKC re-entry (12-stream UTF-8 PDF clears; 17-stream bomb still blocked).

---

## 3. Verification Gates (`$0.00` Spend, `3x -I` 100% Bit-Exact)

| Gate | Command / Target | Result | Verified SHA-256 |
| :--- | :--- | :---: | :--- |
| **`wc-opti` Unit + R5 (`23/23`)** | `tests/test_orthtriad_qsi_gate.py` (`3x`: `-I -B`, `-I -O -B`, `-I -B -W error`) | **PASS (`23/23`)** | `e3b0c44298fc1c14...` |
| **`wc-opti` Runtime Verifier** | `verify_orthtriad_runtime.py` (`9/9` suites, `114/114` R5, `3x` bit-exact) | **PASS** | `9fcf8c56c503a2c84376df39cdf0836fbda4eb676f59ba441d16dcca4f847794` |
| **`wc-opti` Stage Dry-Run** | `stage_halo_dec13_dryrun.py --dry-run` (`3x` bit-exact, matches committed JSON) | **PASS** | `fdc3080dbaca190490e21c5ff8fa0cef355a6e2e6cbfefdb8658116103288740` |
| **Modal `smoke-1h` / `flagship1-8h` / `coentry2-3h`** | `modal_halo_orthtriad_h200.py --dry-run --stage <stage>` (`3x` bit-exact) | **PASS (`3/3`)** | `6739c44b...` / `80cd67d5...` / `b4b3f306...` |
| **`wc-spec` Unit + R5 (`12/12`)** | `tests/test_orthtriad_oracle_lock.py` (`3x`: `-I -B`, `-I -O -B`, `-I -B -W error`) | **PASS (`12/12`)** | `e3b0c44298fc1c14...` |
| **`wc-spec` Co-Entry #2 Verifier** | `verify_meta_firewall_scale.py --check` (`66` SHA256SUMS, `10` raw codec) + `test_firewall_scale.py` (`6/6`) (`3x`) | **PASS** | `7b4e3293...` / `245eee93...` |
| **`wc-spec` Lean `4.36.0` `Oracle-Lock`** | `verify_orthtriad_oracle_lock.py --check` (`38/38 []` axioms, `30/30` R5, `.lake=0`) | **PASS** | `8ac3ce4f51d680530f8295a553ed0cf865821cdacdb7b63d24849fedf33d4d96` |
| **`halo_client.py selftest`** | `10/10` checks (`3x` bit-exact, `exotic=5/5, http=0`) | **PASS (`10/10`)** | `7b330760b90b60e0d1b7f3e514adc70dba3ede53692f2ce306158e2359c2cba7` |
| **`aletheia audit-check`** | `wc-opti` (`349` files), `wc-spec` (`352` files), `tools/halo_client.py` (`1` file) | **PASS (`0` findings)** | `PYCACHE/LAKE/WEIGHTS=0`, `0` secrets/host paths |
| **Cloud & Spend Guard** | `modal app list` on `ahraz-arifuddin` (`[]`) & `mlabs` (`[]`); WC `spent_micros=0` | **PASS (`$0.00`)** | `a5cbb8c2a8942830860fcdd32f133babb30f2137608ec04c3e8654f66c02712c` |

## 4. Ready-to-Launch Live Command (For Next Authorized Launch Worker)

```bash
modal --profile ahraz-arifuddin run scripts/modal_halo_orthtriad_h200.py \
  --stage smoke-1h \
  --modal-profile ahraz-arifuddin \
  --environment-id 23ef9924-f657-4a65-a67d-08a0593e4207 \
  --policy-ids 63ce5b7f-0a80-4d64-8e16-dfb93893ff2c,0db9e9c1-8813-4436-84b8-17c50db45c1e,61c9be95-4237-42a5-ab4f-ec390a548e2a \
  --live-modal --confirm-live-spend
```
