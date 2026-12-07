# HALO Wave-2 R17 Surgical Reuse Leakage-Check Fix Receipt (`Foundation-0/wc-opti`)

- **Worker:** `wc-opti-r17-fix` (`#6928`)
- **Live Spend:** `$0.00` (CPU-only surgical fix & `3x -I` verification; `0` Modal runs, `0` White Circle API calls, `0` HF uploads, `0` git pushes, `0` secret reads)
- **Isolated Worktree:** `$HOME/Projects/expedition/scratch/wt_wc_opti_r17` (intact for immediate R17 blinded council audit)
- **Branch / Commit SHA (`git rev-parse HEAD`):** `fix/r17-reuse-leakage` @ `76869941192cf3e398488e7bc3d5bec64cbb82c7` (parent `959a1f127b6f7d54770fda8ba6369a14fef61d28`; local commit ONLY — NOT pushed)
- **Live-Frozen Repo Verification (`$HOME/Projects/wc-opti`):** Untouched at `959a1f127b6f7d54770fda8ba6369a14fef61d28` on `feat/orthtriad-qsi-gate-p441` (`dirty=0`, `PYCACHE=0`)
- **Worktree Hygiene:** `dirty=0`, `PYCACHE=0`, `0` symlinks, `0` CRLF, `0` bare `assert`s, `0` secrets, `0` host paths, `0` regressions to R15 & R16 closures.

---

## 1. Modified Files & SHA-256 Digests (`959a1f12..76869941`)

| File (repo-relative) | Lines | Diff (`+/-`) | Changed Line Spans (`76869941`) | SHA-256 | `audit-check --safety-scan --strict-ancestors` |
| :--- | ---: | :---: | :--- | :--- | :---: |
| `scripts/modal_halo_orthtriad_h200.py` | 5,650 | `+295 / -24` | `76-83`, `2978-2983`, `3018-3023`, `3253-3500`, `3510-3726`, `3774-3875` | `a1aa00cfb4118900d032fe85662a7e2f6d1ec3d70d30a75f09482c2c0892ca99` | **`PASS`** |
| `scripts/stage_halo_dec13_dryrun.py` | 377 | `+45 / -1` | `47-92` | `c12fb500e976606a1c56274b12db79893d7dbec3573cedfd3e9f1a52d674fce2` | **`PASS`** |
| `tests/test_halo_wave2_fixes.py` | 2,940 | `+395 / -0` | `2543-2937` | `3d214bd7db2c97ee1093244d4e66bb9869057ec66ca7ae8815c20541414f24cd` | **`PASS`** |
| `tests/test_orthtriad_qsi_gate.py` | 3,015 | `+3 / -3` | `1706`, `2344`, `2755` | `b04fec57ed150447df1987f18d2bcd249f7ee179f7a3faf3fc01a7607b30ae38` | **`PASS`** |

---

## 2. Root Cause & Surgical R17 Closure

### Root Cause Caught Fail-Closed on Run-2 Reuse (`$0.00836489` Catch)
- The canonical `corpus_stage3` 90/10 split (`298` valid groups -> `269` train rows, `29` eval rows; `offline_grpo_train.jsonl` `781,655 B` matching Run-2 `dedup1x.jsonl` `781,655 B` byte-for-byte) cuts between row 269 `train_s117_T2_00` (`train`) and `train_s117_T3_01` (`eval`), with `0` `task_id`, `0` exact prompt, and `0` normalized prompt overlap.
- `augment_flagship1_train_with_t2_t3` only applies `DEFAULT_EXCLUDED_EVAL_SEEDS` (`s117..s120`) to external `augment_groups_path` rows, whereas R16 `_verify_no_eval_leakage_in_jsonl` applied `_row_matches_excluded_seed` unconditionally to every reused row — falsely rejecting legitimate base row 269 `train_s117_T2_00` in Run-2 `offline_grpo_train_wave2_wc.jsonl` and `offline_grpo_train_wave2_t2t3.jsonl`.

### Surgical R17 Fix (`scripts/modal_halo_orthtriad_h200.py`)
1. **Unconditional Strict Eval Leakage Enforcement Across ALL Rows (Base & External):**
   - `_verify_no_eval_leakage_in_jsonl` (`:3388-3500`) reads the reused JSONL via `_read_regular_nonempty_bytes_nofollow` (`O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC` + `fstat S_ISREG`), runs Zone-B Airlock + H4 zero-Claude screening, and unconditionally rejects ANY row overlapping `eff_eval` by `task_id`, `scene_id`, `theorem_name` (`_extract_row_id_values`), exact prompt SHA-256, or confusable-normalized prompt SHA-256 (`ERR_TRAIN_EVAL_LEAKAGE`).
   - Added symmetric `_extract_row_id_values` `eval_ids` checks to both base and external loops in `augment_flagship1_train_with_t2_t3` (`:2978-2983`, `:3018-3023`).
2. **Cryptographic Base-Train Provenance Guard for `s117..s120` Rows:**
   - Added `_load_verified_base_train_fingerprints` (`:3306-3385`), which reads `base_train_path` via `O_NOFOLLOW`, screens Airlock + H4, verifies **zero** overlap between `base_train_path` and `eff_eval` (`eval_ids`, `eval_exact`, `eval_norm` — a poisoned base train file can NEVER whitelist an eval row!), and indexes `(task_id, exact_prompt_sha256, norm_prompt_sha256, completions_sha256) -> allowed_seed_tokens` (`{""}` plus original base seed if set).
   - When `_row_matches_excluded_seed(obj, excluded_seeds)` triggers in `_verify_no_eval_leakage_in_jsonl`, the row STILL fails closed with `ERR_TRAIN_EVAL_LEAKAGE` unless:
     - `base_train_path` is provided, non-symlink, distinct (`not os.path.samefile(jsonl_path, base_train_path)` and `not base_train_path.resolve().is_relative_to(reused_dir.resolve())` — blocking direct, hardlink, and in-dir self-vouching!), AND
     - the row cryptographically matches `(task_id, exact_prompt_sha256, norm_prompt_sha256, completions_sha256)` AND allowed seed provenance in the verified base corpus (allowing WC-rescored `rewards` while rejecting spoofed `task_id`, altered `prompt`, altered `completions`, injected `seed`, or any external `s117..s120` row!).
   - When `base_train_path is None`, zero excluded-seed rows are permitted (100% fail-closed backwards compatibility).
3. **Prebuilt + Pack-Only Base-Train Resolution (`prepare_and_validate_stage_datasets:3774-3875`):**
   - Resolves `base_train_for_reuse` across BOTH Modal `/wc_cache/corpus_stage3/` layouts: pre-materialized `offline_grpo_train.jsonl` AND pack-only `teacher_offline_grpo_pack.jsonl` (retaining `pack_train` from `_convert_teacher_pack_to_offline_grpo_splits` instead of discarding it, with explicit symlink rejection on `eff_train`, `eff_eval`, and `eff_pack`), and logs `base_train_provenance_path` + `base_train_provenance_verified` into `reused_rescored_provenance`.
4. **Linked Git Worktree Sibling Resolution (`scripts/stage_halo_dec13_dryrun.py:47-92`, `scripts/modal_halo_orthtriad_h200.py:76-83`, `tests/test_orthtriad_qsi_gate.py:1706,2344,2755`):**
   - Added `resolve_sibling_projects_root` (strict `O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC` read of `.git` worktree marker, verified `S_ISREG` `<= 4096 B`, non-symlink `gitdir` under `.git/worktrees/*`) so linked git worktrees (like `wt_wc_opti_r17`) resolve sibling `wc-spec` / `halo-private` / `expedition` cleanly while main checkouts, Modal containers, and `.git`-less isolated temp snapshots remain 100% unchanged.

---

## 3. Full `$0.00` Verification Matrix (Post-Final-Edit)

Executed inside `$HOME/Projects/expedition/scratch/wt_wc_opti_r17` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` via `$HOME/.venvs/aletheia-gpu/bin/python3`:

- **Full `3x -I` HALO Test Suite (`60/60 x 3 = 180/180 PASS`, `0` warnings, `0` skips):**
  - `tests/test_halo_wave2_fixes.py`: **`14/14 OK`** (`-I -B` `7.723s`, `-I -O -B` `21.096s`, `-I -B -W error` `7.246s`) — includes new `test_14_r17_reuse_leakage_base_train_provenance_and_r5_controls` covering legitimate `train_s117_T2_00` (`1x` & `2x` + WC-rescored rewards), actual eval `train_s117_T3_01` (exact, `task_id`, `theorem_name`, exact prompt, normalized prompt), external `s117`/`s118` rows, spoofed `task_id`/tampered `completions`/forged `seed`, missing/poisoned/symlink `base_train_path`, samefile/hardlink/in-dir self-vouching, and end-to-end Run-2 -> Run-3 reuse (both prebuilt and pack-only fallback) + `test_10` real `HaloArgumentParser(allow_extra_keys=False)` across all 5 stages.
  - `tests/test_halo_batched_eval_and_hf_upload.py`: **`8/8 OK`** (`-I -B` `3.144s`, `-I -O -B` `3.306s`, `-I -B -W error` `2.999s`)
  - `tests/test_halo_coentry2_and_eval.py`: **`12/12 OK`** (`-I -B`, `-I -O -B`, `-I -B -W error` all `RC=0 OK`)
  - `tests/test_orthtriad_qsi_gate.py`: **`26/26 OK`** (`-I -B` `14.115s`, `-I -O -B` `21.677s`, `-I -B -W error` `14.161s`)
- **Real 298-Row `corpus_6k_stage3/teacher_offline_grpo_pack.jsonl` End-to-End Run-2 -> Run-3 Reuse Check (`PASS`):**
  - Confirmed `298 -> 269` base train (`781,655 B`, row 269 = `train_s117_T2_00`) + `29` eval (row 1 = `train_s117_T3_01`, `0` overlap) -> Run-2 WC rescore + 2x T2/T3 (`355` rows, legacy no-manifest layout) -> Run-3 reuse **PASSES** cleanly in BOTH pack-only AND pre-materialized modes (`wc_rescore_api_calls_made=0`, `base_train_provenance_verified=True`), while injecting real `train_s117_T3_01` or external `ext_s117_T2_99` fails closed with `ERR_TRAIN_EVAL_LEAKAGE`.
- **Isolated Temp Snapshot Test (`0` `.git` / `0` siblings):** `tests/test_halo_wave2_fixes.py` (`-I -B`): **`14 tests (13 passed, test_10 cleanly skipped), OK` (`0.383s`)**.
- **Additional Repo Checks:**
  - `tests/test_opti_synth_v2.py` (`-I -B`): **`5/5 OK`** (`2.914s`)
  - `scripts/check_submission_readiness.py` (`-I -B`): **`status=PASS files=355 total_bytes=14196540 manifests=2 errors=0`**
- **`3x` Bit-Exact Wave-2 CLI Dry-Runs (`5/5 RC=0`, `0 B` stderr, `-I -B == -I -O -B == -I -B -W error`, bit-identical to R16):**
  - `W2-1` (`coentry2-wave2` train `--max-wall-seconds 2140`): `9cd2a81dff81040987843fc61d7e2d6ab70c9b2a6eeff234f6bff1dd6f888637`
  - `W2-2` (`flagship1-wave2` train `--max-wall-seconds 2180 --wc-rescore-train`): `570e1a7c179f2e1042150284a202b053017e4d38c66a3428709b916f00b184d6`
  - `W2-2-REUSE` (`flagship1-wave2` train `--max-wall-seconds 2180 --reuse-rescored-data-dir /orthtriad_runs/flagship1-wave2_meta_20261205T221155Z_3814498c/data`): `fd05bbb64481b351004631391f40e233a27d684e606cae8b8654a335660c5871`
  - `W2-3` (`coentry2-wave2` eval preset): `de3638c0e411cf194cd15e15ce2139c0b25ac4b206b8179b74963c3638b5e8ab`
  - `W2-4` (`flagship1-wave2` eval preset): `4b15485cd6a5710787ebef623b48ebad9be317968bcb44aab21b06de7877ea80`
- **Safety & Hygiene (`aletheia audit-check --safety-scan --strict-ancestors`):**
  - `4/4` modified files + repo-wide `$HOME/Projects/expedition/scratch/wt_wc_opti_r17` (`355` files) **`PASS`** (`crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`, `safety_findings=0`, `path_findings=0`, `symlink=0`).
