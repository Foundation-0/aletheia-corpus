# HALO Modal FUSE `AF_UNIX` `Errno 95` Fix Receipt (`TMPDIR=/tmp` in `wc-opti`)

- **Worker:** `fix-halo-tmpdir` (Swarm `#6663`)
- **Date (UTC):** `2026-12-05T13:55Z`
- **Spend:** **`$0.00`** (CPU-only local verification + `$0` dry-runs; `0` running Modal apps on `ahraz-arifuddin` and `mlabs`)
- **Branch & Commit (`wc-opti` ONLY):**
  - **Repo:** `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441`)
  - **Parent SHA:** `c4b6ab4209652dcb2fedbe2e6472dc7585b6201b`
  - **Commit SHA:** **`ad9f2dd1942580963932fd056f6335d432e14565`** (pushed to `origin/feat/orthtriad-qsi-gate-p441`, `dirty=0`)
  - **Diff Stat:** `2 files changed, 460 insertions(+), 16 deletions(-)`
- **Untouched Sibling Repos:**
  - `wc-spec @ 7eb8eabfda5b8896c856196fb4e4bb6c2ed1e1c4` (`dirty=0`)
  - `wc-showcase @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` (`dirty=0`, `wc-showcase#1` untouched)

---

## 1. Root Cause & Surgical Changes

- **Root Cause (v4 live H200 canary `ap-cM1lw4WEsfinlHX2ioBBYA`):**
  `build_container_env()` in `scripts/modal_halo_orthtriad_h200.py:352` set `"TMPDIR": f"{rw_root}/tmp"` (`/opti_vol/tmp`, a Modal Volume FUSE mount). Modal FUSE rejects `AF_UNIX` `socket.bind()` with `OSError: [Errno 95] Operation not supported`, crashing `multiprocess.managers.SyncManager` inside `datasets.Dataset.map(num_proc=12)` (`Applying chat templates`) right after `1188/1188` Gemma-4-31B-it weights loaded in `22s`.
- **Surgical Fix (`scripts/modal_halo_orthtriad_h200.py`):**
  1. **Local POSIX Temp/Socket Env:** Set `"TMPDIR": "/tmp"`, `"TEMP": "/tmp"`, `"TMP": "/tmp"` in both `build_container_env()` and `build_image_env()` so `tempfile`, `multiprocess.SyncManager`, PyTorch `DataLoader`, and `torch.distributed` create `AF_UNIX` sockets strictly on container-local POSIX `/tmp` (never FUSE `/opti_vol`). Persistent large caches (`HF_HOME`, `HF_HUB_CACHE`, `HF_DATASETS_CACHE`, `UV_CACHE_DIR`, `TRITON_CACHE_DIR`, `TORCH_HOME`, `TORCHINDUCTOR_CACHE_DIR`, `CUDA_CACHE_PATH`) remain on RW `/opti_vol/*` (verified FUSE-safe in live v4 log).
  2. **HALO `v1.3.0` In-Process Dataset Map Defense-in-Depth:** Verified against exact git tag `v1.3.0` (`halo-private`, zero diff to HEAD on `grpo_offline.py`, `script_arguments.py`, `coordinated_map.py`, `scripts/training/grpo/offline.py`): set `"HALO_DATASET_NUM_PROC": "1"` in `build_container_env()` / `build_image_env()` AND added `dataset_num_proc: 1` to `build_stage_rlvr_recipe_yaml()` (all 3 stage YAMLs pass real `HaloArgumentParser(allow_extra_keys=False)` with `g_cfg.dataset_num_proc == 1`, `resolve_map_num_proc(1) == 1`, `_maps_in_workers(1) is False`).
  3. **Fail-Closed FUSE Temp/Socket Guard:** Added `LOCAL_POSIX_TEMP_ENV_KEYS = ("TMPDIR", "TEMP", "TMP", "XDG_RUNTIME_DIR")` and `assert_local_posix_temp_env(..., probe_af_unix=...)` (`ERR_FUSE_TEMP_ENV_PATH`), wired into module-level `_IMAGE_ENV`, `build_live_execution_spec()`, `run_dryrun_preflight()` (`probe_af_unix=True`), and `execute_live_h200_rlvr_stage()` (both on `container_env` and pre-`Popen` `sub_env`, `probe_af_unix=True`).
- **R5 Regression Coverage (`tests/test_orthtriad_qsi_gate.py`):**
  - Updated legacy expectations asserting `/opti_vol/tmp` to assert local POSIX `/tmp` + `HALO_DATASET_NUM_PROC="1"`.
  - Added `test_r5_modal_fuse_tmpdir_af_unix_and_halo_parser` covering: `build_container_env()` across default/custom mounts, real `AF_UNIX` `socket.socket(socket.AF_UNIX, socket.SOCK_STREAM).bind()` + `listen()` + `connect()` inside `TMPDIR`, 14+ fail-closed negative controls (including `/opti_vol/tmp`, traversal, symlink escape, `XDG_RUNTIME_DIR=/opti_vol/run` blocking `Popen`, and mocked `Errno 95` `EOPNOTSUPP`), and real HALO `v1.3.0` `HaloArgumentParser(allow_extra_keys=False)` + `coordinated_map` across all 3 stage YAMLs (`smoke-1h`, `flagship1-8h`, `coentry2-3h`).

---

## 2. Verification Matrix (`$0` Spend, Zero Secrets)

| Gate | Command / Scope | Result |
| :--- | :--- | :--- |
| **`3x -I -B` unittest** | `$HOME/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) `tests/test_orthtriad_qsi_gate.py -v` | **`26/26 PASS` (all 3 modes)** |
| **`3x -I -B` pytest** | `$HOME/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) `-m pytest -q tests/test_orthtriad_qsi_gate.py` | **`26/26 PASS` (all 3 modes)** |
| **`3/3` Modal dry-runs (`3x -I -B` + `/usr/bin/python3`)** | `smoke-1h`, `flagship1-8h`, `coentry2-3h` (`probe_af_unix=True` live in preflight) | **`3/3 PASS`, bit-exact (`unique_hashes=1`, `sys == venv`)** |
| **Runtime Verifier** | `experiments/dec05_orthtriad_qsi_runtime/verify_orthtriad_runtime.py` | **`overall_pass: true`, `114/114` R5 controls, `bare_assert_count: 0`** |
| **Aletheia Audit-Check** | `aletheia audit-check $HOME/Projects/wc-opti --safety-scan --strict-ancestors` + per-file on both modified files | **`status=PASS` (`349` files, `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`, `safety_findings=0`, `ancestor_perm=0`)** |
| **Hygiene & Modal State** | `PYCACHE=0`, `LAKE=0`, `WEIGHTS=0`; `modal --profile ahraz-arifuddin app list` & `mlabs` | **`0` running apps on both profiles** |

---

## 3. Exact Digests (`SHA-256`)

| Artifact | SHA-256 |
| :--- | :--- |
| `wc-opti/scripts/modal_halo_orthtriad_h200.py` (`ad9f2dd1`) | `819d77f2baba661164250d135f08209da00547602f8328f9b6542a5f0a3349ab` |
| `wc-opti/tests/test_orthtriad_qsi_gate.py` (`ad9f2dd1`) | `c595950fb1d0281c151fd43f7fa350ccb95ef76e75bb5e1010568a09400fcf89` |
| Dry-run stdout (`smoke-1h`, `3x -I -B`, `sys == venv`) | `822b05adbf7e00817a5ce5452bb95a4435c7fde7afd2a7518d6ae1e360dfac6b` |
| Dry-run stdout (`flagship1-8h`, `3x -I -B`, `sys == venv`) | `ddee22a410120ab54b7daa18d1c3d2a8bb438eca4908a93021f91b85021caa3c` |
| Dry-run stdout (`coentry2-3h`, `3x -I -B`, `sys == venv`) | `dc003b2118f33c04a6d68c597aa161bc9a63d0c8342790d545bfc3e043ae7d57` |
| `verify_orthtriad_runtime.py` `payload_sha256` | `78017a278be330bcc4730aabb94a2b091594d34327bc8dea0422dfffbe36887c` |
