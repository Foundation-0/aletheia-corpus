# HALO Wave-2 R17 Blinded Pre-Spend Runtime & Leakage Audit (`wt_wc_opti_r17 @ 76869941`)

- **Audit ID:** `AUDIT-HALO-W2-R17`
- **Date (UTC):** `2026-12-06T00:14Z`
- **Auditor:** `council-wc-opti-r17` (`#6932`, `SOP-11` / `H4` 0-Claude, `$0.00` live spend, `0` Modal containers, `0` White Circle API calls, `0` HF uploads, `0` git pushes)
- **Overall Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (**`P0: 0 | P1: 0 | P2: 6`**)
  - **All 4 R17 Closures Verified (`0` P0, `0` P1, `0` R15/R16 Regressions):**
    1. **Zero Eval-Leakage Soundness Across Base & External Rows:** `_verify_no_eval_leakage_in_jsonl` (`scripts/modal_halo_orthtriad_h200.py:3388-3498`) reads via `_read_regular_nonempty_bytes_nofollow` (`O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC` + `fstat S_ISREG`, `:3280-3310`), executes Zone-B Airlock + H4 zero-Claude checks, and **unconditionally** enforces `_extract_row_id_values` (`task_id`, `scene_id`, `theorem_name`) and `canonical_prompt_hashes` (exact + NFKC/confusable-normalized SHA-256) against `eff_eval` on **every** row (`:3470-3482`) before any provenance exception (`0` eval-prompt/eval-ID bypass). Symmetric `_extract_row_id_values` checks are also enforced in both loops of `augment_flagship1_train_with_t2_t3` (`:2978-2983`, `:3018-3023`).
    2. **Base-Train Fingerprint Provenance & Self-Vouching Rejection:** `_load_verified_base_train_fingerprints` (`:3313-3385`) enforces `O_NOFOLLOW`, Airlock + H4, and zero `eval_ids`/`eval_exact`/`eval_norm` overlap on `base_train_path` itself (a poisoned base file fails closed and can never whitelist an eval row), indexing `(task_id, ex_h, nm_h, completions_sha256) -> allowed_seeds` (`{""}` plus any original base `seed`). Excluded-seed rows (`s117..s120`) fail closed unless matched in that verified base index (`:3484-3494`). Direct `samefile`, hardlink `samefile`, symlinks (`is_symlink` + `O_NOFOLLOW`), and in-`reused_dir` `base_train_path` (`is_relative_to`) all fail closed (`:3421-3436`, `:3537-3552`), and `base_train_path=None` admits zero excluded-seed rows.
    3. **Real Run-2 Reuse Compatibility Across Both Modal `/wc_cache/corpus_stage3/` Layouts:** `prepare_and_validate_stage_datasets` (`:3774-3878`) resolves `base_train_for_reuse` cleanly across both pre-materialized `offline_grpo_train.jsonl` + `offline_grpo_eval.jsonl` AND pack-only `teacher_offline_grpo_pack.jsonl` (materializing `pack_train` / `pack_eval` without colliding with `eff_meta_dir/data/offline_grpo_train_wave2_t2t3.jsonl`). Host simulation against the real 298-row `corpus_6k_stage3/teacher_offline_grpo_pack.jsonl` (`269` train rows `781,655 B` matching Run-2 `dedup1x.jsonl` SHA-256 `8c254333...` byte-for-byte + `29` eval rows starting at `train_s117_T3_01`) and Run-2 `wc_rescored.jsonl` (`269` rows, row 269 = `train_s117_T2_00`, `rewards` updated, no `seed` key, no `wc_rescore_manifest.json`) confirms all 3 reuse layouts pass (`355` rows `914,324 B`, `base_train_provenance_verified=True`, `wc_rescore_api_calls_made=0`) while injecting `train_s117_T3_01` fails closed (`ERR_TRAIN_EVAL_LEAKAGE`).
    4. **Linked-Worktree Sibling Resolver & Zero R15/R16 Regressions:** `resolve_sibling_projects_root` (`scripts/stage_halo_dec13_dryrun.py:47-87`) resolves linked git worktrees cleanly via `O_NOFOLLOW` + `S_ISREG` `<= 4096 B` `.git` inspection (`wt_wc_opti_r17 -> $HOME/Projects`) while returning `direct_parent` in containers and `.git`-less snapshots and rejecting symlinked/oversized/non-worktree `.git` markers. All R15 (`to=user` coverage kill gates, `dr_grpo`/`dapo`, `<= $8.00` Wave-2 cap) and R16 (`generate_eval_examples: false`, `save_steps < max_steps`, live WC defaults & dummy rejection) invariants remain bit-exact intact.
  - **Adjudication Summary:** Initial `devin` attempts (`fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium` at `600.0s` and `swe-2-1-xhigh` at `420.0s`) timed out `rc=124` with `0 B` buffered `--verbosity 0` output; per brief fallback instructions, Panel B routed to `hermes` (`deepseek/deepseek-v4.1-flash-1017`). Both completed non-Claude panels independently returned **`CLEAR_FOR_LIVE_SPEND`**: Panel A (`vibe` `mistral-large-4-0`, `76.9s`, `rc=0`) returned **`0 | 0 | 3`** and Panel B (`hermes` `deepseek/deepseek-v4.1-flash-1017`, `274.8s`, `rc=0`) returned **`0 | 1 | 5`** (explicitly noting its raw `P1-1` inherited non-string `seed` edge cannot leak held-out eval prompts and does not gate the run). Following host line-by-line verification, all valid findings are consolidated below into **`6` non-blocking `P2`s** (**`0` P0 | `0` P1 | `6` P2**).

- **Target Worktree & Commit:** `$HOME/Projects/expedition/scratch/wt_wc_opti_r17`, branch `fix/r17-reuse-leakage @ 76869941192cf3e398488e7bc3d5bec64cbb82c7` (parent `959a1f127b6f7d54770fda8ba6369a14fef61d28`; `dirty=0`, `PYCACHE=0`, `0` symlinks)
- **Live-Frozen Repo:** `$HOME/Projects/wc-opti` confirmed untouched at `959a1f127b6f7d54770fda8ba6369a14fef61d28` (`feat/orthtriad-qsi-gate-p441`, `dirty=0`, `PYCACHE=0`)
- **Closure Receipt:** `$HOME/Projects/expedition/scratch/HALO_WAVE2_R17_FIX_RECEIPT.md` (`68` L, `9,732 B`, `sha256:ad528d0e6595a092d20d48ce1261103cb6e7c7b4d736ed0d887c07abaf8f8213`, `audit-check --include-host-hygiene PASS`)
- **Snapshot Isolation:** Clean RO snapshot staged at `$HOME/.cache/aletheia-snaps/wc_opti_r17_audit/snap/` (`13` files `0444`, dirs `0555`, `0` third-party `halo-private` files; `R16_TO_R17.patch` `944` L / `44,793 B` `sha256:1d1a470375fd57470c8ca81bc6a6d995302ca7c0c1ff4f83274e924b3d823a65`; blinded prompt `PROMPT_BLIND_WC_OPTI_R17.md` `49` L / `6,355 B` `sha256:e06c3dba2f2939abda86d92aa18ab0db09bb6f83091c92fe65aad101870b2f49`, `audit-check --include-host-hygiene PASS`, zero model/vendor/tier/CLI/host-path literals), deleted + `rmdir`'d post-verdict (**`SNAP_GONE=1`**).

---

## 1. Audited Files & Artifact Inventory (`959a1f12..76869941`)

| Artifact / File (repo-relative) | Delta | Lines | SHA-256 | `audit-check --safety-scan --strict-ancestors` |
| :--- | :---: | ---: | :--- | :---: |
| `scripts/modal_halo_orthtriad_h200.py` | `+295 / -24` | 5,650 | `a1aa00cfb4118900d032fe85662a7e2f6d1ec3d70d30a75f09482c2c0892ca99` | **`PASS`** |
| `scripts/stage_halo_dec13_dryrun.py` | `+45 / -1` | 377 | `c12fb500e976606a1c56274b12db79893d7dbec3573cedfd3e9f1a52d674fce2` | **`PASS`** |
| `tests/test_halo_wave2_fixes.py` | `+395 / -0` | 2,940 | `3d214bd7db2c97ee1093244d4e66bb9869057ec66ca7ae8815c20541414f24cd` | **`PASS`** |
| `tests/test_orthtriad_qsi_gate.py` | `+3 / -3` | 3,015 | `b04fec57ed150447df1987f18d2bcd249f7ee179f7a3faf3fc01a7607b30ae38` | **`PASS`** |
| `R16_TO_R17.patch` (`959a1f12..76869941`) | Diff (`4f +737/-29`) | 944 | `1d1a470375fd57470c8ca81bc6a6d995302ca7c0c1ff4f83274e924b3d823a65` | **`PASS`** |
| `HALO_WAVE2_R17_FIX_RECEIPT.md` | Receipt | 68 | `ad528d0e6595a092d20d48ce1261103cb6e7c7b4d736ed0d887c07abaf8f8213` | **`PASS`** |

Supporting context staged read-only in snapshot (`7` files): `scripts/modal_halo_eval_h200.py`, `scripts/modal_halo_hf_upload.py`, `src/wc_opti/__init__.py`, `src/wc_opti/eval_orthtriad_wc.py`, `src/wc_opti/orthtriad_qsi_gate.py`, `tests/test_halo_batched_eval_and_hf_upload.py`, `tests/test_halo_coentry2_and_eval.py`.

---

## 2. Host Independent Verification, Test Matrix & Probes (`$0.00`)

Executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` via `$HOME/.venvs/aletheia-gpu/bin/python3` (`0` live Modal/WC/HF calls):

- **Isolated Snapshot Standalone Test (`0` `.git`, `0` siblings):**
  - `tests/test_halo_wave2_fixes.py` (`-I -B` inside `$HOME/.cache/aletheia-snaps/wc_opti_r17_audit/snap`): **`14` tests (`13` passed, `test_10` cleanly skipped), `OK` (`0.313s`)**.
- **Full `3x -I` HALO Suite on `$HOME/Projects/expedition/scratch/wt_wc_opti_r17` (`60/60 x 3 = 180/180 PASS`, `0` warnings, `0` skips):**
  - `tests/test_halo_wave2_fixes.py`: **`14/14 OK`** (`-I -B` `7.968s`, `-I -O -B` `17.716s`, `-I -B -W error` `7.176s`)
  - `tests/test_halo_batched_eval_and_hf_upload.py`: **`8/8 OK`** (`-I -B` `3.139s`, `-I -O -B` `3.167s`, `-I -B -W error` `3.068s`)
  - `tests/test_halo_coentry2_and_eval.py`: **`12/12 OK`** (`-I -B` `5.028s`, `-I -O -B` `5.209s`, `-I -B -W error` `4.943s`)
  - `tests/test_orthtriad_qsi_gate.py`: **`26/26 OK`** (`-I -B` `15.996s`, `-I -O -B` `21.599s`, `-I -B -W error` `14.796s`)
- **Additional Repo Gates (`wt_wc_opti_r17`):**
  - `tests/test_opti_synth_v2.py` (`-I -B`): **`5/5 OK`** (`3.198s`)
  - `scripts/check_submission_readiness.py` (`-I -B`): **`status=PASS files=355 total_bytes=14196540 manifests=2 errors=0`**
- **`3x` Bit-Exact Wave-2 CLI Dry-Runs (`-I -B == -I -O -B == -I -B -W error`, `RC=0`, identical to R16):**
  - `W2-1` (`coentry2-wave2` train `--max-wall-seconds 2140`): `9cd2a81dff81040987843fc61d7e2d6ab70c9b2a6eeff234f6bff1dd6f888637`
  - `W2-2` (`flagship1-wave2` train `--max-wall-seconds 2180 --wc-rescore-train`): `570e1a7c179f2e1042150284a202b053017e4d38c66a3428709b916f00b184d6`
  - `W2-2-REUSE` (`flagship1-wave2` train `--max-wall-seconds 2180 --reuse-rescored-data-dir /orthtriad_runs/flagship1-wave2_meta_20261205T221155Z_3814498c/data`): `fd05bbb64481b351004631391f40e233a27d684e606cae8b8654a335660c5871`
  - `W2-3` (`coentry2-wave2` eval preset): `de3638c0e411cf194cd15e15ce2139c0b25ac4b206b8179b74963c3638b5e8ab`
  - `W2-4` (`flagship1-wave2` eval preset): `4b15485cd6a5710787ebef623b48ebad9be317968bcb44aab21b06de7877ea80`
- **Negative CLI Controls & Offline Modal App Load:**
  - `6/6` negative CLI controls exited `RC=1`: `ERR_DUMMY_ENVIRONMENT_ID`, `ERR_DUMMY_POLICY_ID`, `ERR_REUSE_DATA_DIR_UNCONFINED`, `ERR_UNSUPPORTED_WC_RESCORE_STAGE`, `ERR_PRESET_CAP_EXCEEDED`, `ERR_FORBIDDEN_MODAL_PROFILE`.
  - `$HOME/.local/share/uv/tools/modal/bin/python -I -B`: `MODAL_PROFILE=ahraz-arifuddin` loaded `modal_halo_orthtriad_h200` cleanly (`train_app_ok`), while `MODAL_PROFILE=mlabs` failed closed with `ERR_FORBIDDEN_MODAL_PROFILE`.
- **Real 298-Row `corpus_6k_stage3/teacher_offline_grpo_pack.jsonl` & `HaloArgumentParser` Probes (`$0.00`):**
  1. `_convert_teacher_pack_to_offline_grpo_splits` split `298` valid groups into `269` train rows (`781,655 B`, `sha256:8c254333fd8724b4e08eb1521389da9de7aff710663f3b1ed53b59e544097649` — byte-for-byte identical to Run-2 `scratch/live_halo_wave2/f1_w2_meta/dedup1x.jsonl`, last row `train_s117_T2_00`) and `29` eval rows (first row `train_s117_T3_01`), and `augment_flagship1_train_with_t2_t3` produced `355` rows (`914,324 B`) from Run-2 `wc_rescored.jsonl`.
  2. `prepare_and_validate_stage_datasets` passed across **all 3** container reuse layouts (`prebuilt_reuse`, `packonly_reuse`, and `evalonly_pack_reuse`) with `row_count=355`, `base_train_provenance_verified=True`, and `wc_rescore_api_calls_made=0`; injecting real eval row `train_s117_T3_01` into `wc_rescored.jsonl` failed closed with `ERR_TRAIN_EVAL_LEAKAGE`.
  3. `resolve_sibling_projects_root` resolved `$HOME/Projects` on `wt_wc_opti_r17` and passed `4/4` crafted security controls (no `.git`, symlinked `.git`, oversized `>4096 B` `.git`, non-worktree `gitdir`). Real `HaloArgumentParser(..., allow_extra_keys=False)` parsed all 5 `STAGE_SPECS` recipes cleanly (`gen_eval=False`, `save_strategy=STEPS`, `save_steps < max_steps`, `save_total_limit=2`, `save_only_model=True`, `dr_grpo`/`dapo`).
- **Safety & Hygiene (`aletheia audit-check --safety-scan --strict-ancestors`):**
  - `PASS` across `$HOME/Projects/expedition/scratch/wt_wc_opti_r17` (`355` files, `104` `.py`, `59` `.json`, `0` leaks, `0` bare asserts, `0` CRLF, `0` symlinks, `PYCACHE=0`), `4/4` changed files, `HALO_WAVE2_R17_FIX_RECEIPT.md`, `13`-file snapshot, `PROMPT_BLIND_WC_OPTI_R17.md`, and `BLIND_AUDIT_HALO_W2_R17_CRITIQUES.md`.

---

## 3. Blinded Multi-Arch External Panel Provenance (`H4` Zero-Claude)

- **Attempted Primary (`devin`, timed out `rc=124`):**
  - `fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium` (`--read-only --config devin_ro_config.json --timeout 540`, `route=PASS`, `h4=PASS`): `rc=124` (`600.0s`, `0 B` buffered `--verbosity 0` stdout; `fusion` lacks direct `read` tool and timed out orchestrating `sidekick` slice reads).
  - `swe-2-1-xhigh` (`--read-only --config devin_ro_config.json --timeout 360`, `route=PASS`, `h4=PASS`): `rc=124` (`420.0s`, `0 B` buffered `--verbosity 0` stdout).
- **Panel A — `vibe` (`mistral-large-4-0`, Mistral ZDR):**
  - `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 420` (`route=PASS`, `h4=PASS`): **`rc=0`**, `76.9s`, `9` assistant turns, raw JSON `308,490 B` (`sha256:d86bd8b449954260ddd6ac9ab1a6dbc8a5983a12675e7f563bf7ec43e26a7908`), extracted `5,027 B` (`sha256:788ee8e3ece1a9fe0a1b726e8a3f84fafbb5458025706817243fbfb7dc56515f`), `homing=ORBITING p_fail=0.22 score=+0.55` -> **`CLEAR_FOR_LIVE_SPEND`** (`0 | 0 | 3`).
- **Panel B (Fallback) — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, DeepSeek off-peak):**
  - `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540` (`route=PASS`, `h4=PASS`): **`rc=0`**, `274.8s`, `12,397 B` (`167` L, `sha256:9ca2d94f9e54d89b8a8e7e8feb0096c8e479d890cbbd1339f95dc0a517e8b555`), `homing=ORBITING p_fail=0.29 score=+0.42` -> **`CLEAR_FOR_LIVE_SPEND`** (`0 | 1 | 5`; raw `P1-1` adjudicated to non-blocking `P2-1`).
- **Full Critiques Saved on Disk:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_W2_R17_CRITIQUES.md` (`19,935 B`, `sha256:5674ad7338d6d5c4aa8e31518b4d2d78830b73959cddf05f7f361f42a949d35b`, `audit-check --include-host-hygiene PASS`).

---

## 4. R17 Closure & Regression Matrix

| Audit Item | Status | Verified Evidence |
| :--- | :---: | :--- |
| **Unconditional Eval Overlap Guard (`eval_ids`, Exact & Norm Prompts)** | **CLOSED** | `modal_halo_orthtriad_h200.py:2978-2983, 3018-3023, 3470-3482`; `test_14` (`9` R5 negative cases + real `train_s117_T3_01` probe). |
| **Base-Train Fingerprint Provenance & Self-Vouch Rejection** | **CLOSED** *(note `P2-1`, `P2-6`)* | `modal_halo_orthtriad_h200.py:3253-3385, 3421-3445, 3484-3494, 3537-3552`; `samefile`, hardlink, symlink, in-dir, poisoned base, spoofed `task_id`/tampered `completions`/forged `seed` all fail closed. |
| **Real Run-2 Reuse Across Prebuilt & Pack-Only Container Layouts** | **CLOSED** *(note `P2-5`)* | `modal_halo_orthtriad_h200.py:3774-3878`; host simulation on real 298-row `teacher_offline_grpo_pack.jsonl` + Run-2 `wc_rescored.jsonl` (`355` rows, `wc_rescore_api_calls_made=0`, `0` path/manifest collisions). |
| **Linked-Worktree Sibling Resolver & Path Security** | **CLOSED** *(note `P2-4`)* | `stage_halo_dec13_dryrun.py:47-87`; `modal_halo_orthtriad_h200.py:76-84`; resolves `$HOME/Projects` in `wt_wc_opti_r17`, preserves isolated temp snapshots (`13/13` PASS), passes `4/4` crafted `.git` security controls. |
| **Zero R15 / R16 Regressions** | **PASS** | `STAGE_SPECS` caps sum to `$8.00` (`:239, 314-365`), `generate_eval_examples: false` + `save_steps < max_steps` verified via `HaloArgumentParser(allow_extra_keys=False)`, `to=user` gates + `dr_grpo`/`dapo` + `3x` dry-runs bit-identical (`60/60 x 3` PASS). |

---

## 5. Adjudicated Non-Blocking Findings (`P0: 0 | P1: 0 | P2: 6`)

All 6 findings below are non-blocking hardening/precision items (zero eval-leakage bypass, zero safety/budget gate bypass, and zero Run-2 reuse incompatibility on Wave-2):

1. **`P2-1` (Inherited Identifier-Based Seed Trigger & Non-String `seed` Coercion — `modal_halo_orthtriad_h200.py:2851-2862, 3272-3277, 3484-3494`):** Adjudicated from Panel B raw `P1-1`. `_verify_no_eval_leakage_in_jsonl` unconditionally blocks ALL `eval_ids` and exact/normalized eval prompts (`:3471-3482`), and Run-2 rows have canonical schema `['completions', 'prompt', 'rewards', 'task_id']` (no `seed` key, `train_s117_T2_00` only). However, because the `base_fingerprints` check (`:3484`) triggers only when inherited R16 helper `_row_matches_excluded_seed` fires (`str(row.get("seed", ""))` or `s117..s120` token in `task_id`), an intentionally malformed row with `"seed": ["s117"]` (`str(["s117"]) == "['s117']"`) and a renamed `task_id` would skip `:3484`. In follow-up cleanup, reject non-`str`/non-`int` `seed` values fail-closed and derive numeric `sNNN` bounds via regex.
2. **`P2-2` (Unbounded `_read_regular_nonempty_bytes_nofollow` & Sibling `.read_bytes()` Readers — `modal_halo_orthtriad_h200.py:2581, 2648, 2711, 2960, 3007, 3280-3310`):** `_read_regular_nonempty_bytes_nofollow` (`O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC` + `fstat S_ISREG`) prevents FIFO/device/symlink races cleanly, but lacks the `_MAX_JSONL_BYTES` upper bound enforced by `_read_regular_nofollow_text` (`src/wc_opti/eval_orthtriad_wc.py:327-350`), and sibling readers (`validate_offline_grpo_jsonl:2581`, `_convert_teacher_pack_to_offline_grpo_splits:2648`, `_load_eval_leakage_hashes:2711`, `augment_flagship1_train_with_t2_t3:2960,3007`) still call `.read_bytes()` after `is_file() and not is_symlink()`. Route all JSONL reads through a size-bounded `_read_regular_nonempty_bytes_nofollow`.
3. **`P2-3` (Asymmetric ID Type Coercion — `modal_halo_orthtriad_h200.py:2731-2735, 3260-3269`):** `_load_eval_leakage_hashes` indexes only `isinstance(v, str)` into `eval_ids`, whereas `_extract_row_id_values` converts non-bool non-strings via `str(raw_v).strip()`. All canonical rows use string `task_id`s; unify both helpers in follow-up cleanup.
4. **`P2-4` (`resolve_sibling_projects_root` Relative NUL-Byte `.resolve()`, Post-Resolve `is_symlink()`, & Single-`read` — `stage_halo_dec13_dryrun.py:62, 78-80`):** Host check confirmed absolute `Path("/tmp/x\x00y").is_dir()` returns `False`, whereas a crafted relative `.git` (`gitdir: rel\x00y`) raises `ValueError` inside `.resolve()` (`:78`) outside `except (OSError, UnicodeDecodeError)` (`:63`); additionally `not gd.is_symlink()` (`:79`) runs after `.resolve()` and `:62` uses a single `os.read(fd, 4096)`. Wrap `:73-86` in `except (OSError, ValueError):` and check `gd.is_symlink()` before `.resolve()`.
5. **`P2-5` (Path-Agnostic Parent `run_receipt.json` Digest Check — `modal_halo_orthtriad_h200.py:3689-3708`):** Compares `pr_train.get("sha256")` against `final_train_meta["sha256"]` without checking `pr_train.get("path")` basename, and `test_14` omits a `run_receipt.json` test case (Run-2's timeout-truncated directory has no `run_receipt.json`, and completed runs log `t2t3` as `verified_datasets.train` at `:4004, 4941`).
6. **`P2-6` (Receipt Precision, Vouched-Row Telemetry, & Untested Non-Existent `Path` Branch — `HALO_WAVE2_R17_FIX_RECEIPT.md:34-38, 51`, `modal_halo_orthtriad_h200.py:3292-3295, 3725-3726`):** Receipt line 34 cites `:3306-3385` for `_load_verified_base_train_fingerprints` (definition starts at `:3313`); receipt line 51 cites "missing/poisoned/symlink `base_train_path`" while `test_14` tests `base_train_path=None`, poisoned file, and symlink (not an explicit absent `Path`); `base_train_provenance_verified` (`:3726`) reflects `base_train_path is not None` rather than a `base_train_vouched_rows` count.

**Pre-Spend Operational Notes:**
1. Land/merge `wt_wc_opti_r17 @ 76869941` into `$HOME/Projects/wc-opti` ONLY after `coentry2-wave2` completes (do not mutate live-frozen `$HOME/Projects/wc-opti` mid-run) and push before running `flagship1-wave2` with `--reuse-rescored-data-dir /orthtriad_runs/flagship1-wave2_meta_20261205T221155Z_3814498c/data`.
2. Retain R16 operational reminders: pass `--lora-checkpoint /opti_vol/orthtriad_runs/.../checkpoint-384|500` explicitly to `modal_halo_eval_h200.py`, verify `halo_output_artifacts.latest_checkpoint != null` on training receipt first, and confirm `channel_parse_mode == "token_ids"` on `coentry2-wave2`.
