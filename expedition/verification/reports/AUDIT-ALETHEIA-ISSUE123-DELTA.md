# External & Deterministic R2 Delta Audit — `Foundation-0/aletheia#123` (`ecca81af`)

- **Target Repository:** `Foundation-0/aletheia` (`isPrivate == false`, `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/`)
- **Commit Audited:** `ecca81af2c48f252174c6371a03f6febd5b2977a`
- **External Provenance:** Read-only external review (`grok 1.0.92` `grok-4.7-build-fast`) + isolated `/dev/shm` `3× -I` parity, whole-file `BoolOp` mutation sweep, and live CLI `--run-gpu` reproducer
- **Verdict:** **`NEEDS-FIX`**

---

## 1. PR Delta Manifest (`ecca81af2c48`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `studies/tracks_s121_s124_s127/README.md` | 70 | 12647 | `39c11aa78cdec4bc0d4c431dc31640f62f5d29e0a05b9a83de64d06c93c5ed96` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/mlos_zone_b_w11_loopcd_platosphere.json` | 99 | 3249 | `3ee24c5ae3f2bca8083bd9abb2946c9667275ac12ec667e83877d780a0f318bb` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/run_w11_live_loopcd_platosphere.py` | 1457 | 66829 | `93042e66d94fc2c7ca0c7206bf19f22f7935dd6e15dd03e2db9a974482bf0ce4` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/test_w11_live_loopcd_platosphere_r5.py` | 584 | 29608 | `fc6419bb2aaa4f8d4bcb4d19bef03d8587dc0ac0f158daf2ee4b18ffdf4255b6` |

- **Total Audited Target:** `2,210` lines / `112,333` bytes (`4` files).

---

## 2. Deterministic Verification Summary

- **3-Mode Isolated Test Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `test_w11_live_loopcd_platosphere_r5.py` passed **`4 / 4 OK` ×3** (`1.027s`, `0.922s`, `0.939s`).
- **Whole-File `ast.BoolOp` Inversion (`run_w11_live_loopcd_platosphere.py` vs. `test_w11_live_loopcd_platosphere_r5.py`):** **`18 / 41` killed (`23` survivors)** — significant boolean-branch undercoverage at lines `430, 437, 699, 704, 709, 727, 731, 735, 804, 807, 826, 827, 875, 927, 1073, 1196, 1197, 1198, 1257, 1325, 1326, 1422, 1449`.
- **README Arithmetic Consistency:** Confirmed (`44+35+53+54+19+47+51 = 303` stdlib + `37` PyTorch row = `340`, `7` stdlib + `1` PyTorch = `8`).

---

## 3. Blocking Findings (Live-Reproduced & Code-Verified)

### Finding 1 (HIGH): `--run-gpu` Without PyTorch Crashes with Uncaught `ModuleNotFoundError` Traceback (`RC=1`) Instead of Fail-Closed `RC=2`
- **Locations:** `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/run_w11_live_loopcd_platosphere.py:1379, 1419-1448`
- **Live Reproduction:**
  - Running `python3 -B .../run_w11_live_loopcd_platosphere.py --run-gpu --ckpt <file> --eval-bin <file> --out-json <file>` in an environment without `torch` exited **`RC=1` with an uncaught traceback**:
    `line 1379, in run_all_wave11_live_probes: import torch ... ModuleNotFoundError: No module named 'torch'`.
  - Meanwhile `--run-gpu` with missing flags returns `RC=2` (`FAIL S121_W11_PROBE code=BAD_ARGS message=Need --ckpt, --eval-bin, --out-json`), and `README.md` implies `--run-gpu` follows the same `FAIL S121_W11_PROBE` fail-closed contract.
  - Furthermore, passing both `--run-gpu` and `--check-zone-b` (`:1419-1425`) sets `tag = "S121_ZONE_B"` before dispatching `--run-gpu`, mislabeling GPU-path probe failures (unless made mutually exclusive or scoped per branch).

### Finding 2 (MED): `git_head_status` Is Unbound on Live `--run-gpu` and Unverified Against Repository `HEAD`
- **Locations:** `run_w11_live_loopcd_platosphere.py:301-312, 383-401, 1377, 1422-1423`; `test_w11_live_loopcd_platosphere_r5.py:97-104`
- **Details:**
  - `--run-gpu` invokes `run_all_wave11_live_probes` without reading git state (`git_head=None`), emitting `"not_captured_at_run_time"`.
  - `build_zone_b_git_head_fields` and the Zone-B verifier accept any lowercase 40-hex string paired with `"captured"` (`"b" * 40` in the R5 test), without comparing against actual git `HEAD` or detecting detached HEAD / dirty index.

### Finding 3 (MED): JSON Scope, Cache Env Leakage in Tests, & `23` `BoolOp` Survivors
- **Locations:** `run_w11_live_loopcd_platosphere.py` (`_load_json_dict`, `main`); `test_w11_live_loopcd_platosphere_r5.py:519-525`
- **Details:**
  - `main` only wraps `Wave11ProbeError`; malformed JSON on `--selftest-stdlib` or `--run-gpu` paths outside `verify_w11_zone_b_bundle` (`_load_json_dict`) is not covered by corrupt/non-object JSON negative controls.
  - `test_w11_live_loopcd_platosphere_r5.py:519` patches only `HF_HOME`, leaving `HF_HUB_CACHE`, `HUGGINGFACE_HUB_CACHE`, and `TRANSFORMERS_CACHE` un-cleared during offline-snapshot testing.
  - `23 / 41` `BoolOp` nodes survive `test_w11_live_loopcd_platosphere_r5.py`; close survivor gaps alongside the `--run-gpu` fail-closed `ImportError` wrapper and mutually exclusive CLI flags.
