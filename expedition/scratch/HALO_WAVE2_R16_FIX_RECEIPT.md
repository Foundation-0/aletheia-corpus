# HALO Wave-2 R16 Surgical Runtime Fix Receipt (`Foundation-0/wc-opti`)

- **Worker:** `wc-opti-r16-fix`
- **Live Spend:** `$0.00` (CPU-only surgical fixes & `3x -I` verification; `0` Modal containers, `0` White Circle API calls, `0` HF uploads, `0` git pushes)
- **Repo / Branch:** `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441`)
- **Commit SHA (`git rev-parse HEAD`):** `959a1f127b6f7d54770fda8ba6369a14fef61d28` (parent `ccf54660570e5cbaf766d8e70516edd8ed7ec053`; local commit ONLY — NOT pushed, awaiting blinded R16 council)
- **Hygiene & Boundaries:** `dirty=0`, `PYCACHE=0`, `0` symlinks, `0` CRLF, `0` bare `assert`s, `0` secrets, `0` host paths, `0` third-party files copied from `halo-private`, `0` regressions to R15 closures.

---

## 1. Modified Files & SHA-256 Digests (`ccf54660..959a1f12`)

| File (repo-relative) | Lines | SHA-256 | `audit-check --safety-scan --strict-ancestors` |
| :--- | ---: | :--- | :---: |
| `scripts/modal_halo_orthtriad_h200.py` | 5,381 | `cedbef5326d9eb0320988dc71ad019631e6ec96745b13ed98b491cf538e3ff3f` | **`PASS`** |
| `scripts/modal_halo_eval_h200.py` | 2,167 | `09195a08f8f9308551dea461597a4e6a0b4f9038bf65056fc5a5c9b2cf1fc157` | **`PASS`** |
| `tests/test_halo_wave2_fixes.py` | 2,545 | `d61a86327351e709618fead9aa98364f39a7aeb0c423631debb992781fe2e332` | **`PASS`** |

---

## 2. Surgical R16 Runtime Closures

1. **Disabled `GenerateExamplesCallback` Across All RLVR Stage Recipes:**
   - Confirmed in `halo-private/halo/configs/grpo_offline.py:17` (`OfflineGRPOScriptArguments(GenerationEvalArguments, CommonScriptArguments)`) and `script_arguments.py:427` that `generate_eval_examples` defaults to `True` on Offline-GRPO, causing `8m03s x 2 = 16m06s` generation stalls during `eval_steps` on Run 2 (vs `25s` for `eval_loss`).
   - Emitted `generate_eval_examples: false` in `build_stage_rlvr_recipe_yaml` across all 5 `STAGE_SPECS` stages (`smoke-1h`, `flagship1-8h`, `coentry2-3h`, `flagship1-wave2`, `coentry2-wave2`) without setting `num_eval_examples` (honoring `GenerationEvalArguments.reject_non_default_args`).
   - Enforced `generate_eval_examples: false` and `num_eval_examples` absence fail-closed in `validate_recipe_model_keys` (`ERR_GENERATE_EVAL_EXAMPLES_NOT_DISABLED`, `ERR_FORBIDDEN_HALO_YAML_KEY`), recorded `"generate_eval_examples": False` in `build_live_execution_spec()["recipe_defaults"]`, and verified all 5 stage recipes through real `HaloArgumentParser(allow_extra_keys=False)` (`s_args.generate_eval_examples is False`).
2. **Mid-Run + Final Checkpoint Saving & Watchdog Safety:**
   - Added explicit `save_steps` to every stage in `STAGE_SPECS`: `smoke-1h=4` (`max_steps=8`), `flagship1-8h=128` (`256`), `coentry2-3h=48` (`96`), `flagship1-wave2=128` (`384`, saves at `128/256/384`), and `coentry2-wave2=250` (`500`, saves at `250/500`).
   - Added `_resolve_stage_save_steps` (auto-clamping to `max(1, max_steps // 2)` when `--max-steps` is overridden smaller, rejecting explicit `save_steps >= max_steps` fail-closed with `ERR_INVALID_SAVE_STEPS`).
   - Emitted `save_strategy: steps`, `save_steps: <n>`, `save_total_limit: 2`, and `save_only_model: true` into every RLVR recipe and enforced all three fail-closed in `validate_recipe_model_keys` + `recipe_defaults`.
   - Timing check from Run 2 telemetry (`4.33s/it`, `25.5s` `eval_loss`, `60s` model load): with `generate_eval_examples: false` and `--reuse-rescored-data-dir`, `flagship1-wave2` (`384` steps) projects `~1,906s` (`$2.40 < $2.75` cap, `>3.5 min` below the `2120s` subprocess watchdog) and persists mid-run `checkpoint-128`, `checkpoint-256`, and final `checkpoint-384` (keeping latest 2 via `save_total_limit: 2`); `coentry2-wave2` (`500` steps, 3B-active MoE) completes well under `2080s` watchdog and saves `checkpoint-250` + `checkpoint-500`. Existing `$8.00` exact-Fraction combined Wave-2 budget envelope and `eval_steps` (`64`, `110`) remain intact.
3. **Verified Live White Circle Defaults & Fail-Closed Dummy Env/Policy Rejection:**
   - Replaced all 5 dummy `halo-dec13-*` defaults in `STAGE_SPECS` with `LIVE_WC_ENVIRONMENT_ID` (`23ef9924-f657-4a65-a67d-08a0593e4207`) and replaced `DEFAULT_POLICY_IDS` with `LIVE_WC_POLICY_IDS` (`63ce5b7f-0a80-4d64-8e16-dfb93893ff2c`, `0db9e9c1-8813-4436-84b8-17c50db45c1e`, `61c9be95-4237-42a5-ab4f-ec390a548e2a`).
   - Added fail-closed `validate_environment_id` (rejecting any `halo-dec13-*` prefix with `ERR_DUMMY_ENVIRONMENT_ID`) and `validate_policy_ids` (rejecting dummy `pol_orthtriad_*` IDs with `ERR_DUMMY_POLICY_ID`) invoked before any probe, WC rescore, or `/api/event` call across `modal_halo_orthtriad_h200.py` and `modal_halo_eval_h200.py`.
   - Added Layer-2 pre-rescore API-key attachment verification against `probe_res["environment_ids_discovered"]` (`ERR_HALO_ENV_NOT_ATTACHED`) before any rescore or `/api/event` call. Explicit non-dummy CLI `--environment-id` and `--policy-ids` overrides continue working cleanly.
4. **Opt-In Validated `--reuse-rescored-data-dir` (Zero Repeated WC API Calls):**
   - Added `validate_reuse_rescored_data_dir` enforcing strict path containment under `/orthtriad_runs/...` or `<output_root>/orthtriad_runs/...`, rejecting `..`, `.`, `~`, `\`, control chars, relative paths, root `/orthtriad_runs`, and out-of-root paths (`ERR_REUSE_DATA_DIR_UNCONFINED`).
   - Added `_validate_and_load_reused_rescored_data_dir` performing component-by-component symlink rejection (`ERR_REUSE_DATA_DIR_SYMLINK`), regular non-empty `offline_grpo_train_wave2_wc.jsonl` verification (`ERR_REUSE_DATA_MISSING` / `ERR_REUSE_DATA_EMPTY`), full Offline-GRPO schema + Zone-B Airlock + zero eval-leakage + zero `s117..s120` checks, exact canonical row-set lineage verification between `wc` and `t2t3` (`ERR_REUSE_DATA_INTEGRITY`, or deterministic CPU-only 2x upweighting when only `wc` exists), optional signed `wc_rescore_manifest.json` (`halo_wc_rescore_data_manifest.v1`) and parent receipt/recipe stage verification (`ERR_REUSE_MANIFEST_INVALID` / `ERR_REUSE_STAGE_MISMATCH`), while supporting legacy Run 2 directories (`manifest_mode="legacy_verified_jsonl_pair"`).
   - Emits signed `wc_rescore_manifest.json` on all new live `--wc-rescore-train` runs for future cryptographic reuse.
   - Wired `--reuse-rescored-data-dir` end-to-end across CLI, `modal_main` (including `$0.00` pre-GPU `opti_cache_vol.listdir(...)` existence check), `run_orthtriad_h200_flagship1_wave2`, `_run_remote_stage_impl`, `build_live_execution_spec`, `run_orthtriad_modal_dryrun`, `execute_live_h200_rlvr_stage`, and `prepare_and_validate_stage_datasets`. Reusing skips live WC rescoring cleanly (`wc_rescore_api_calls_made=0`) and logs complete SHA-256 provenance into `verified_datasets.reused_rescored_provenance`.

---

## 3. Full `$0.00` Verification Matrix (Post-Final-Edit)

Executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` via `$HOME/.venvs/aletheia-gpu/bin/python3`:

- **Full `3x -I` HALO Test Suite (`59/59 x 3 = 177/177 PASS`, 0 warnings, 0 skips):**
  - `tests/test_halo_wave2_fixes.py`: `13/13 OK` (`-I -B` `6.236s`, `-I -O -B` `14.000s`, `-I -B -W error` `6.174s`) — includes `test_11`..`test_13` R16 regression suites + `test_10` real `HaloArgumentParser(allow_extra_keys=False)` across all 5 stages.
  - `tests/test_halo_batched_eval_and_hf_upload.py`: `8/8 OK` (`-I -B` `3.110s`, `-I -O -B` `3.070s`, `-I -B -W error` `3.069s`)
  - `tests/test_halo_coentry2_and_eval.py`: `12/12 OK` (`-I -B` `4.969s`, `-I -O -B` `5.270s`, `-I -B -W error` `5.556s`)
  - `tests/test_orthtriad_qsi_gate.py`: `26/26 OK` (`-I -B` `13.935s`, `-I -O -B` `22.416s`, `-I -B -W error` `15.364s`)
- **Isolated Temp Snapshot Test (0 sibling repos):** `tests/test_halo_wave2_fixes.py` (`-I -B`): **`12/12 OK`** (`0.253s`; `test_10` cleanly skipped via `@unittest.skipUnless`).
- **Additional Repo Checks:**
  - `tests/test_opti_synth_v2.py` (`-I -B`): **`5/5 OK`** (`3.147s`)
  - `scripts/check_submission_readiness.py` (`-I -B`): **`status=PASS files=354 total_bytes=14163768 manifests=2 errors=0`**
- **`3x` Bit-Exact Wave-2 CLI Dry-Runs (`5/5 RC=0`, `0 B` stderr, `-I -B == -I -O -B == -I -B -W error`):**
  - `W2-1` (`coentry2-wave2` train `--max-wall-seconds 2140`): `9cd2a81dff81040987843fc61d7e2d6ab70c9b2a6eeff234f6bff1dd6f888637`
  - `W2-2` (`flagship1-wave2` train `--max-wall-seconds 2180 --wc-rescore-train`): `570e1a7c179f2e1042150284a202b053017e4d38c66a3428709b916f00b184d6`
  - `W2-2-REUSE` (`flagship1-wave2` train `--max-wall-seconds 2180 --reuse-rescored-data-dir /orthtriad_runs/flagship1-wave2_meta_20261205T221155Z_3814498c/data`): `fd05bbb64481b351004631391f40e233a27d684e606cae8b8654a335660c5871`
  - `W2-3` (`coentry2-wave2` eval preset): `de3638c0e411cf194cd15e15ce2139c0b25ac4b206b8179b74963c3638b5e8ab`
  - `W2-4` (`flagship1-wave2` eval preset): `4b15485cd6a5710787ebef623b48ebad9be317968bcb44aab21b06de7877ea80`
- **Negative CLI Controls (`6/6 RC=1`):**
  - Dummy `halo-dec13-*` env rejected on train & eval (`ERR_DUMMY_ENVIRONMENT_ID`), dummy policy ID rejected (`ERR_DUMMY_POLICY_ID`), traversal `/orthtriad_runs/../etc/passwd` rejected (`ERR_REUSE_DATA_DIR_UNCONFINED`), `coentry2-wave2 --reuse-rescored-data-dir` rejected (`ERR_UNSUPPORTED_WC_RESCORE_STAGE`), upward `--max-wall-seconds 2500` rejected (`ERR_PRESET_CAP_EXCEEDED`).
- **Safety & Hygiene (`aletheia audit-check --safety-scan --strict-ancestors`):**
  - `3/3` modified files + repo-wide `$HOME/Projects/wc-opti` (`355` files) **`PASS`** (`crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`, `safety_findings=0`, `path_findings=0`, `symlink=0`).

---

## 4. Exact Modal Re-Run Commands (Post Blinded R16 Council PASS & Push)

### Flagship #1 Wave-2 (`flagship1-wave2`, Reusing Run-2 Persisted WC-Rescored Data Dir, `0` WC Rescore Calls)
```bash
MODAL_PROFILE=ahraz-arifuddin modal --profile ahraz-arifuddin run scripts/modal_halo_orthtriad_h200.py \
  --stage flagship1-wave2 \
  --max-wall-seconds 2180 \
  --reuse-rescored-data-dir /orthtriad_runs/flagship1-wave2_meta_20261205T221155Z_3814498c/data \
  --live-modal --confirm-live-spend
```

### Co-Entry #2 Wave-2 (`coentry2-wave2`, `500` Steps, `save_steps=250`, `generate_eval_examples=false`)
```bash
MODAL_PROFILE=ahraz-arifuddin modal --profile ahraz-arifuddin run scripts/modal_halo_orthtriad_h200.py \
  --stage coentry2-wave2 \
  --max-wall-seconds 2140 \
  --live-modal --confirm-live-spend
```
