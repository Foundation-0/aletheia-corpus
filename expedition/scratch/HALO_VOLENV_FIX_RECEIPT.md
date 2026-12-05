# HALO Modal Volume Mount Pre-GPU Fix Receipt (`wc-opti`)

- **Worker:** `fix-halo-volenv` (Swarm `#6646`)
- **Date (UTC):** `2026-12-05T13:17:26Z`
- **Status:** **`FIXED_VERIFIED_PUSHED`** (`$0.00` cloud spend; CPU-only verification; ready for live Modal `smoke-1h` canary re-run on `ahraz-arifuddin`)
- **Repository & Commit:**
  - **Repo:** `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441`)
  - **Commit SHA:** `50f49176deec8efc77fb065feba4e0acf458bc90` (pushed `6504f6e..50f4917` to `origin/feat/orthtriad-qsi-gate-p441`, `dirty=0`)
  - **Scope Guard:** `wc-spec` (`7eb8eabfda5b8896c856196fb4e4bb6c2ed1e1c4`, `dirty=0`) and `wc-showcase#1` (`c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f`, `dirty=0`) completely untouched.
  - **Modal Active Containers:** `modal --profile ahraz-arifuddin app list` = `0` running tasks (`ap-hYapeqFW195qmvvstWUN6C` `stopped`, `Tasks: 0`); `modal --profile mlabs app list` = `0` apps.

---

## 1. Root Cause & Exact Surgical Diff (`2 files changed, +340/-12`)

- **Root Cause (`#6645`):** `wc-opti/scripts/modal_halo_orthtriad_h200.py` previously set `_IMAGE_ENV = build_container_env(...)` inside `orthtriad_h200_image.env(_IMAGE_ENV)`, baking `TMPDIR=/opti_vol/tmp`, `UV_CACHE_DIR=/opti_vol/uv`, `HF_HOME=/opti_vol/hf_home`, and `HALO_READONLY_WEIGHT_CACHE=/wc_cache/hf/hub:/hf_cache/hf/hub` into the Modal container image. Container pre-mount initialization populated `/opti_vol`, causing Modal to fail closed with `Runner failed with exception: cannot mount volume on non-empty path: "/opti_vol"`.
- **`scripts/modal_halo_orthtriad_h200.py` (`+110/-12`, `sha256:dc0a88ec271bba717c0ea986c051a0a913b1adf5e985ec5c0a99241ab68ef777`):**
  1. Added `IMAGE_MOUNT_FORBIDDEN_PREFIXES = ("/opti_vol", "/wc_cache", "/hf_cache", "/corpus_stage3")` and `IMAGE_MOUNT_CLEANUP_CMD = "rm -rf /opti_vol /wc_cache /hf_cache /corpus_stage3"`.
  2. Added `build_image_env(include_pythonpath=True)` containing ONLY non-mount image vars (`PYTHONDONTWRITEBYTECODE=1`, `HALO_OPT_ORTHTRIAD_QSI=1`, `HF_HUB_OFFLINE=1`, `TRANSFORMERS_OFFLINE=1`, `TOKENIZERS_PARALLELISM=false`, `TMPDIR=/tmp`, `PYTHONPATH=/opt/orthtriad/src:/opt/orthtriad/scripts:/opt/orthtriad/tools`) — ZERO `/opti_vol/*`, `/wc_cache/*`, `/hf_cache/*`, or `/corpus_stage3/*` values.
  3. Added fail-closed `assert_no_mount_paths_in_image_env(...)` (`ERR_IMAGE_ENV_MOUNT_PATH`), checking normalized/traversal/double-slash/delimited path tokens against all forbidden mount prefixes and `_MODAL_VOLUMES` keys.
  4. Promoted `_IMAGE_ENV = build_image_env(include_pythonpath=True)` to module level (validated even without `modal` installed), wired `orthtriad_h200_image = _modal.Image.from_registry(HOPPER_IMAGE_URI).entrypoint([]).env(_IMAGE_ENV).run_commands(IMAGE_MOUNT_CLEANUP_CMD)`, confirmed `0` `pip_install` calls and `0` `add_local_*` targets overlapping volume mounts across all 3 functions (`run_orthtriad_h200_smoke_1h`, `run_orthtriad_h200_coentry2_3h`, `run_orthtriad_h200_flagship1_8h`).
  5. Exposed `image_env` alongside runtime `env` in `build_live_execution_spec` (validated in `run_orthtriad_modal_dryrun`); runtime `/opti_vol/*` env vars (`TMPDIR=/opti_vol/tmp`, `HF_HOME`, `HF_HUB_CACHE`, `HF_DATASETS_CACHE`, `UV_CACHE_DIR`, `TRITON_CACHE_DIR`, `TORCH_HOME`, `TORCHINDUCTOR_CACHE_DIR`, `CUDA_CACHE_PATH`) and `HALO_READONLY_WEIGHT_CACHE` remain applied strictly at runtime inside `execute_live_h200_rlvr_stage` (`sub_env`, after volumes mount and `mkdir -p` runs).
- **`tests/test_orthtriad_qsi_gate.py` (`+230/-0`, `sha256:7433f4fc169fa7bb3c33a2138d26d8dfa83f7e69e55dd043ee670ddbbffa0a8a`):**
  - Added deterministic R5 regression test `test_r5_modal_image_env_mount_isolation_and_runtime_sub_env`: asserts ZERO forbidden mount-point prefixes in `_IMAGE_ENV` / `build_image_env()`, asserts `TMPDIR=/tmp` in image env, verifies 10 fail-closed R5 negative controls hitting `ERR_IMAGE_ENV_MOUNT_PATH` (including traversal, double-slash, flag-embedded, and full `build_container_env()`), audits `modal_halo_orthtriad_h200.py` AST (`0` `pip_install`, `.env(_IMAGE_ENV)`, `.run_commands(IMAGE_MOUNT_CLEANUP_CMD)`, clean `add_local_*`, all 3 stage functions bound to `orthtriad_h200_image` + `_MODAL_VOLUMES`), and executes `execute_live_h200_rlvr_stage` starting from `env_override=dict(_IMAGE_ENV)` to prove runtime `mkdir -p` + `sub_env` inject all `/opti_vol/*` vars cleanly after mount.

---

## 2. Verification & Hygiene Evidence (`$0.00` Spend)

| Gate | Command / Scope | Result / Digest |
| :--- | :--- | :--- |
| `unittest` (`3x -I`) | `$HOME/.venvs/aletheia-gpu/bin/python3 {-I -B, -I -O -B, -I -B -W error} tests/test_orthtriad_qsi_gate.py` | **`24/24 OK` (`3/3` modes)** |
| `pytest` (`3x -I`) | `$HOME/.venvs/aletheia-gpu/bin/python3 {-I -B, -I -O -B, -I -B -W error} -m pytest -p no:cacheprovider -q tests/test_orthtriad_qsi_gate.py` | **`24/24 passed` (`3/3` modes)** |
| Runtime Verifier (`3x -I`) | `/usr/bin/python3 {-I -B, -I -O -B, -I -B -W error} experiments/dec05_orthtriad_qsi_runtime/verify_orthtriad_runtime.py` | **Bit-exact `9fcf8c56c503a2c84376df39cdf0836fbda4eb676f59ba441d16dcca4f847794`** |
| Modal Dry-Runs (`3/3`, `3x -I`) | `scripts/modal_halo_orthtriad_h200.py --dry-run --stage {smoke-1h, coentry2-3h, flagship1-8h}` | **Bit-exact `smoke-1h`: `1b38f6c7be3706d2...`, `coentry2-3h`: `cd48d6cbd0b60ede...`, `flagship1-8h`: `b68e153e606d3c7c...`** |
| Local Modal SDK Import (`$0`) | `MODAL_PROFILE=ahraz-arifuddin` local import of `modal_halo_orthtriad_h200` | **PASS (`Image`, `_MODAL_VOLUMES=['/hf_cache','/opti_vol','/wc_cache']`, `3/3` fns)** |
| `aletheia audit-check` | `wc-opti` repo (`349` files) + both modified files (`--safety-scan --strict-ancestors`) | **`PASS` (`0` crlf/pycache/leaks/bare-asserts/safety/path findings)** |
| Repo Hygiene | `find wc-opti` (`PYCACHE`, `LAKE`, `WEIGHTS`) | **`PYCACHE=0`, `LAKE=0`, `WEIGHTS=0`** |

## 3. Law-4 Scope Disclosure

- All verification in this commit is CPU-only (`$0.00` spend, `0` Modal containers launched). Live H200 Modal container mount and GPU training must be confirmed in the next live `smoke-1h` canary launch on `ahraz-arifuddin`.
