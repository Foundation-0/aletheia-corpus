# HALO `run_setup.py:77` Non-Empty `output_dir` Fix Receipt (`wc-opti`)

- **Worker:** `fix-halo-outdir` (Swarm `#6657`)
- **Date (UTC):** `2026-12-05T13:37:57Z`
- **Status:** **`FIXED_VERIFIED_PUSHED`** (`$0.00` cloud spend; CPU-only verification; ready for live Modal `smoke-1h` canary v4 launch on `ahraz-arifuddin`)
- **Repository & Commit:**
  - **Repo:** `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441`)
  - **Commit SHA:** `c4b6ab4209652dcb2fedbe2e6472dc7585b6201b` (pushed `50f4917..c4b6ab4` to `origin/feat/orthtriad-qsi-gate-p441`, `dirty=0`)
  - **Scope Guard:** `wc-spec` (`7eb8eabfda5b8896c856196fb4e4bb6c2ed1e1c4`, `dirty=0`) and `wc-showcase#1` (`c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f`, `dirty=0`) completely untouched.
  - **Modal Active Containers:** `modal --profile ahraz-arifuddin app list` = `0` running tasks (`ap-GZoyGklCwJx6o6iHne2QAi`, `ap-hYapeqFW195qmvvstWUN6C` both `stopped`, `Tasks: 0`); `modal --profile mlabs app list` = `[]` (`0` apps).

---

## 1. Root Cause, HALO `run_setup.py` Audit & Surgical Diff (`2 files changed, +656/-19`)

- **Root Cause (`#6654` / `LIVE_HALO_FLAGSHIP_V3_RECEIPT.md`):** `wc-opti/scripts/modal_halo_orthtriad_h200.py` previously used one shared static directory `/opti_vol/orthtriad_runs/<stage>` for both launcher metadata (`orthtriad_<stage>_recipe.yaml`, `train.log`, `run_receipt.json`, materialized datasets) and HALO's `--output_dir` / YAML `output_dir:`. HALO `v1.3.0` (`halo/entrypoints/run_setup.py:40-77`, `_validate_output_dir_across_ranks`) fails closed with `ValueError: Output directory '.../smoke-1h' already exists and is not empty. Found 2 items: ['orthtriad_smoke-1h_recipe.yaml', 'train.log']`.
- **HALO Pre-Launch Directory Audit (`halo-private` `run_setup.py`, `script.py`, `filesystem.py`, `coordinated_map.py`, `jit_cache.py`, `configs/grpo*.py`, `scripts/training/grpo/offline.py`):**
  - `_validate_output_dir` (`run_setup.py:40-77`) is the sole non-empty `output_dir` guard in `grpo/offline` (whitelisting only HALO's own `log` tee dir created by `install_log_tee`, `_halo_run_plan.json`, `.halo_fs_probe_*`, and `_reference_cache*`).
  - `halo/entrypoints/script.py:103` calls `expand_strftime_directives(values["output_dir"])`, so `output_dir` and `run_id` are guarded against `%` directives fail-closed.
  - `ensure_fa4_kernel_cache_env()` anchors `FLASH_ATTENTION_CUTE_DSL_CACHE_DIR` under RW `HF_HOME` (`/opti_vol/hf_home`), `anchor_jit_cache_dir("TRITON_CACHE_DIR", ...)` keeps RW `/opti_vol/triton`, `ensure_cache_dir()` keeps RW `/opti_vol/hf_datasets`, `verify_output_filesystem_sharing` is a no-op on 1-node H200, and `--report_to=none` disables wandb/tensorboard `logging_dir` conflicts. Zero remaining `run_setup.py` directory traps.
- **`scripts/modal_halo_orthtriad_h200.py` (`+247/-18`, `sha256:06904a337d3b7692e7c400807aa3f57229b786ff2a7d4af276133d9403a5ef13`):**
  1. Added `DEFAULT_DRYRUN_RUN_ID = "dryrun_00000000"`, `generate_live_run_id()` (`{utc_ts}_{secrets.token_hex(4)}`), and fail-closed `validate_run_id()` (`^[A-Za-z0-9][A-Za-z0-9_-]{0,63}$`, zero `/` or `%`).
  2. Separated `run_meta_dir = <opti_root>/orthtriad_runs/<stage>_meta_<run_id>` (holding `orthtriad_<stage>_recipe.yaml`, `train.log`, `run_receipt.json`, and any pack-materialized `data/` splits) from guaranteed-empty `halo_output_dir = <opti_root>/orthtriad_runs/<stage>_out_<run_id>` (passed identically to both YAML `output_dir:` and CLI `--output_dir=`, with zero files pre-created inside `halo_output_dir`).
  3. Added fail-closed `assert_halo_output_dir_ready(...)` enforcing lexical & resolved disjointness (not equal, not parent/child), metadata confinement to `run_meta_dir`, non-symlink/readable directory check, and empty-dir invariant (`not halo_output_dir.exists() or not any(halo_output_dir.iterdir())`) both pre-setup and immediately after opening `train.log` right before `subprocess.Popen` / `subprocess_runner`.
  4. Added read-only `collect_halo_output_artifacts(halo_output_dir)` reading checkpoints (`checkpoint-*`) and HALO's `log/run.log` strictly from `halo_output_dir`, and recorded `run_id`, `run_meta_dir`, `halo_output_dir`, `recipe_remote_path`, `run_receipt_path`, `train_log_path`, and `halo_output_artifacts` in `run_meta_dir/run_receipt.json`.
- **`tests/test_orthtriad_qsi_gate.py` (`+409/-1`, `sha256:eb4a3d62bd4104bdeea783de2fa6e0b6f06d933bcc22a6c67fdc091ef29a8023`):**
  - Updated `test_r3_p1_1_live_modal_h200_wired_execution_mocked` failure-log lookup to assert `smoke-1h_meta_*/train.log` exists and `smoke-1h_out_*/train.log` does not.
  - Added deterministic R5 regression test `test_r5_halo_output_dir_separated_from_run_meta_and_empty_prelaunch`: verifies unique live `run_id` & dry-run determinism across all 3 stages, 10+ fail-closed negative controls (equal, parent/child, traversal, misplaced metadata, `%Y`, dangling symlink, regular file, pre-populated v3 items, direct `_run_watched_rlvr_subprocess` collision), sequential runs immune to stale legacy `/opti_vol/orthtriad_runs/smoke-1h`, strict pre-`Popen` disjointness & zero files in `halo_output_dir`, HALO `run_setup.py:40-77` invariant passing before and after `log/run.log` tee (while rejecting `run_meta_dir`), and checkpoint isolation from decoy checkpoints in `run_meta_dir`.

---

## 2. Verification & Hygiene Evidence (`$0.00` Spend)

| Gate | Command / Scope | Result / Digest |
| :--- | :--- | :--- |
| `unittest` (`3x -I`) | `$HOME/.venvs/aletheia-gpu/bin/python3 {-I -B, -I -O -B, -I -B -W error} tests/test_orthtriad_qsi_gate.py` | **`25/25 OK` (`3/3` modes)** |
| `pytest` (`3x -I`) | `$HOME/.venvs/aletheia-gpu/bin/python3 {-I -B, -I -O -B, -I -B -W error} -m pytest -p no:cacheprovider -q tests/test_orthtriad_qsi_gate.py` | **`25/25 passed` (`3/3` modes)** |
| Runtime Verifier (`3x -I`) | `/usr/bin/python3 {-I -B, -I -O -B, -I -B -W error} experiments/dec05_orthtriad_qsi_runtime/verify_orthtriad_runtime.py` | **Bit-exact `9fcf8c56c503a2c84376df39cdf0836fbda4eb676f59ba441d16dcca4f847794`** |
| Stage Dry-Run (`3x -I`) | `/usr/bin/python3 {-I -B, -I -O -B, -I -B -W error} scripts/stage_halo_dec13_dryrun.py` | **Bit-exact `fdc3080dbaca190490e21c5ff8fa0cef355a6e2e6cbfefdb8658116103288740`** |
| Modal Dry-Runs (`3/3`, `3x -I`) | `scripts/modal_halo_orthtriad_h200.py --dry-run --stage {smoke-1h, coentry2-3h, flagship1-8h}` | **Bit-exact `smoke-1h`: `41e95a673682eee6...` (`stdout: 32277b474c4ef05b...`), `coentry2-3h`: `60638a30a039972b...` (`stdout: 56c36c2412daef79...`), `flagship1-8h`: `1f8d683dc85d0f22...` (`stdout: 9add7d63da1d8297...`)** |
| Local Modal SDK Import (`$0`) | `MODAL_PROFILE=ahraz-arifuddin` import via Modal tool interpreter | **PASS (`modal_loaded=True`, `_MODAL_VOLUMES=['/hf_cache','/opti_vol','/wc_cache']`, `3/3` fns)** |
| `aletheia audit-check` | `wc-opti` repo (`349` files) + both modified files (`--safety-scan --strict-ancestors`) | **`PASS` (`0` crlf/pycache/leaks/bare-asserts/safety/path findings)** |
| Repo Hygiene | `find wc-opti` (`PYCACHE`, `LAKE`, `WEIGHTS`) + diff secret scan | **`PYCACHE=0`, `LAKE=0`, `WEIGHTS=0`, `SECRET_SCAN_CLEAN`** |

## 3. Law-4 Scope Disclosure

- All verification in this commit is CPU-only (`$0.00` spend, `0` Modal containers launched). Live H200 `halo launch grpo/offline` execution past `run_setup.py:77` and GPU training step completion must be confirmed in the next live `smoke-1h` canary launch on `ahraz-arifuddin`.
