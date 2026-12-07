# Receipt: `EXP-GVISOR-NOFOLLOW-HARDEN` (`gVisor O_DIRECTORY | O_NOFOLLOW` Hardening)

- **Worker:** `gvisor-oracle-harden` (`engineer` profile)
- **Execution Envelope:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` local GPU usage); **`DIFF_R15=0`** (zero modifications to `$HOME/Projects/wc-opti/experiments/round_01..05/`).
- **Root Cause (`WC_SHOWCASE_PR1_EXCAVATION.md` §1.3 / `Moissanite-Labs/transverse-interp#5`):** On gVisor (`runsc`) and virtualized/FUSE VFS layers, `os.open(seg, O_RDONLY | O_DIRECTORY | O_NOFOLLOW, dir_fd=cur_fd)` silently resolves and opens directory symlinks instead of returning `ELOOP`. Hardening pairs `os.lstat(seg, dir_fd=cur_fd)` (`AT_SYMLINK_NOFOLLOW`, rejecting `S_ISLNK` and non-dir/non-regular modes pre-`open`) with `O_NOFOLLOW` `openat` and `os.fstat(fd)` post-validation (`(st_dev, st_ino)`, `S_ISDIR`/`S_ISREG`, `not S_ISLNK`) plus `os.path.realpath` containment verification.

---

## 1. Reusable HALO `Oracle-Lock` Guard Module (`$HOME/Projects/expedition/studies/gvisor_oracle_harden/`)

| File | SHA-256 | Role & Coverage |
|---|---|---|
| `$HOME/Projects/expedition/studies/gvisor_oracle_harden/oracle_lock_fs.py` | `e3450d6bfe7b72235e5e969d0c05a2c9a59e1e4947f842dd6e7388e2643d068d` | Zero-dependency stdlib module (`0` bare `assert`s, `0` floats) providing `validate_path_input`, `verify_realpath_containment`, `open_dir_chain_hardened`, `open_parent_dir_hardened`, `verify_no_symlink_ancestors`, `open_regular_file_hardened`, `read_regular_bytes_hardened`, `read_regular_utf8_hardened`, `atomic_write_bytes_hardened`, `atomic_write_utf8_hardened`. |
| `$HOME/Projects/expedition/studies/gvisor_oracle_harden/test_oracle_lock_fs.py` | `d4391425c1b69470788ab31afb58a704d19d520ac79b0b321505b09b08216d2c` | `5` R5 adversarial test groups covering positive/containment controls, real/chained/dangling symlinks, outside-root & prefix-collision escapes, FIFO/dir/non-regular/hardlink checks (with pre-`open` spy + thread timeout), simulated gVisor `O_DIRECTORY\|O_NOFOLLOW` bypass (proving naive walk bypasses while `oracle_lock_fs` catches both pre-`lstat` and raced `lstat`+`fstat` `st_dev`/`st_ino` mismatch), and input/write error edges. |

**Verification Gates (`studies/gvisor_oracle_harden/`):**
- **`3x -I -B` Bit-Identity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `PASS` (`5/5` tests, identical stdout `sha256: 371191ee87214f322b80425a02a401ee959a425cf25562cd64666a91af55a7be`).
- **`pytest -p no:cacheprovider`:** `5 passed in 0.04s`.
- **`aletheia mutate oracle_lock_fs.py --work-root . --test-cmd "python3 -I -B test_oracle_lock_fs.py" --workers 4 --max-mutants 0`:** **`74/74` killed (`100.0%`, `0` survived, `null_mutant="passed"`, `truncated=false`)**.
- **`aletheia audit-check . --safety-scan --include-host-hygiene --strict-ancestors --scripts test_oracle_lock_fs.py`:** **`PASS` (`0` findings, `PYCACHE=0`, `0` host paths, `0` secrets, `0` bare `assert`s)**.

---

## 2. Patched Live Repositories

### 2.1 `Foundation-0/wc-opti` (`main` @ `57c548d8398bc69319578819f1bf99f1584c860f`, pushed per `SOP-11b`)
- **Commit / Push:** `7d388dc..57c548d` (`main -> origin/main`), DCO signed (`fix(p393): harden ancestor/leaf walks against gVisor O_DIRECTORY|O_NOFOLLOW bypass`).
- **Scope (`DIFF_R15=0` verified):** Only `2` files outside `round_01..05/` modified (`experiments/round_01..05/` diff line count = `0`, `PYCACHE=0`):
  - `experiments/convergence_wave_p393_p400/p393_p398_cgls_abba_thermal/verify_p393_p395.py` (`sha256: 490f0a13c2881c5b33ed6cb68fcd712cf3b8b1eb9a3b5809401f45f7428ff7e2`): hardened `_open_nofollow_dir` and `read_regular_bytes` with `lstat` pre-check + `O_NOFOLLOW` `openat` + `fstat` `(st_dev, st_ino, S_ISDIR/S_ISREG, not S_ISLNK)`.
  - `experiments/convergence_wave_p393_p400/p393_p398_cgls_abba_thermal/test_p393_p395.py` (`sha256: 50ce3598dedf50dee10b685af2ec8b0fabc8ca48b2c1a54f75a7025b5a809cef`): added pre-`open` spy, simulated gVisor `O_DIRECTORY|O_NOFOLLOW` bypass + raced `lstat`/`fstat` `st_dev`/`st_ino` parity tests, and `S_ISREG`-scoped `drifting_fstat`.
- **Gates:**
  - `verify_p393_p395.py --live-lean --check` `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`): `PASS` bit-identical stdout `sha256: 619c39c817e2b9d5dc6ee1fb8453698e814ff9ee8a6ad6b43cc8d3b8f8be83e4` (matches `results.json`, `overall_pass=True`).
  - `test_p393_p395.py` `3x -I`: `PASS` (`test_p393_p395: ALL_TESTS_PASSED`).
  - `aletheia mutate verify_p393_p395.py --max-mutants 0`: **`199/199` killed (`100.0%`, `0` survived, `null_mutant="passed"`)**.
  - `aletheia audit-check ... --safety-scan --include-host-hygiene --lean-audit --allow-project-import Spec --strict-ancestors`: **`PASS` (`0` findings)**.
  - `pytest -p no:cacheprovider tests`: **`22 passed`**.
  - `scripts/check_submission_readiness.py`: **`PASS` (`errors=0`, `files=132`)**.

### 2.2 `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine` (local working tree patched; not pushed)
- **Patched Modules (`lstat` pre-check + `O_DIRECTORY|O_NOFOLLOW` + `fstat` `(st_dev, st_ino)` parity + regression tests):**
  - `aletheia/zone_b_fuzzer.py` (`772742760c579914468d539b76de78631d9f6efeb4b37d3985fbce78f164f79a`) + `tests/test_v21_zone_b_fuzzer.py`
  - `aletheia/claim_witness.py` (`4f3645fc85521388aa918d176bbaed2136771f055bd324ddf4a9a44e8eaf5d20`) + `tests/test_v21_claim_witness.py`
  - `aletheia/flow_audit.py` (`fa5ee56a8120245f28cfce2e389f8028e0ae73695a2ce80f4df10155dba8da86`) + `tests/test_continual_toroid_flow_r5.py`
  - `aletheia/magnetic_field_v21.py` (`3ced0c9e83607a7be7b15b15403acd5db0bc1f806e89c798642c22f59f0521b2`) + `tests/test_v21_magnetic_field.py`
- **Gates:**
  - `pytest -p no:cacheprovider` on the 4 patched suites: **`47 passed in 8.64s`**.
  - Full `PYTHONPATH=. pytest -p no:cacheprovider tests`: `268 passed, 1 failed` (sole failure is pre-existing `test_02_audit_check_r1_to_r4_must_fail_controls` due to pre-existing Nov 27/28 `aletheia/__pycache__` bytecode files left untouched).
  - `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`): `zone_b_fuzzer.py --self-test --json` (`sha256: 0ade961f8390cc78b5768c85fe505c7924902fa6e9a474fc3dca827aa239af26`), `claim_witness.py --self-test --json` (`sha256: c82dbdc6902b8151665ad4cb172839486fbaa838908202bf206518765a833018`), `magnetic_field_v21.py --self-test --json` (`sha256: bd5ed4fd39b9b1bc7fbab07f49a0caced4beda40c319c7123db9d3a8ece2d046`), and all 4 test files (`test_v21_zone_b_fuzzer.py`, `test_v21_claim_witness.py`, `test_v21_magnetic_field.py`, `test_continual_toroid_flow_r5.py`) all `PASS`.
  - Per-file `aletheia audit-check <path> --safety-scan --include-host-hygiene` across all 8 modified files: **`8/8 PASS` (`0` findings)**.

---

## 3. Excavation Inventory of Remaining Sibling Locations (Cataloged Only — SHA-Pinned / Frozen / Outside Write Scope)

- **SHA-pinned / audited studies left untouched (to preserve existing `s168_velocity_certificate.json` / `results.json` digests):**
  - `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/studies/velocity-engine/{preflight.py,trust_core.py,verify_s168_velocity.py}` (pinned by `s168_velocity_certificate.json`) + `evidence/track-s*` archived tracks.
  - `$HOME/Projects/expedition/studies/p387_bw16_had16/verify_bw16_had16.py` (`_read_regular_file_nofollow`: bare `O_DIRECTORY|O_NOFOLLOW`), `$HOME/Projects/expedition/studies/p393_p395_cgls_grind/verify_p393_p395.py` (upstream snapshot of `wc-opti` `p393_p398`), `$HOME/Projects/expedition/studies/p388_jacobi_dft_lean/verify_jacobi_dft.py` (leaf `O_NOFOLLOW` only), `$HOME/Projects/expedition/studies/pure_init_axiom_tomography/src/lean_kernel_utils.py` (atomic write `O_NOFOLLOW` only).
- **Future HALO / Sandbox Integration Target (Read-Only Scan Only):**
  - `$HOME/Projects/halo-private/halo/environments/sandbox/workspace.py` (`_DIR_OPEN_FLAGS = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC`, lines 12, 113, 122, 132, 174, 194, 249) — ready to adopt `$HOME/Projects/expedition/studies/gvisor_oracle_harden/oracle_lock_fs.py` for HALO `Oracle-Lock` and Modal/Baseten sandbox runs.
