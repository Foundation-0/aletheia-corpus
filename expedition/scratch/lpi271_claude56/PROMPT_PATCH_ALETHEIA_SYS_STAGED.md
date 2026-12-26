Task: Pure Linux systems reliability engineering (staged, zero edits to live plugin files yet).
You previously produced `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/AUDIT_ALETHEIA_SYS_OPUS56.md` identifying Hazards 1-5 (P0 heavy-lock drop on signalled guard, P1 D-state nvidia-smi hang, P1 SIGTERM spawn/teardown race, P1 LOCK_EX read-only probes, P1 stale/split receipt reads) plus P2 replaced-lockfile inode check and uncaught OSError in `ext_worker_run.py` and `host_resource_guard.py`.

Instructions:
1. Create staging directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/hardening_stage/`.
2. Copy `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py` and `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` into `hardening_stage/` (DO NOT modify the originals in `~/.gemini/config/plugins/` yet!).
3. Implement clean, minimal, surgical fixes in `hardening_stage/host_resource_guard.py` and `hardening_stage/ext_worker_run.py` for ALL 5 hazards + P2 inode check, preserving 100% of existing CLI flags, JSON schemas, exit codes, and caller compatibility:
   - Hazard 1 (P0): `pass_fds=(held_fd,)` into child (and `pool_fd` in `ext_worker_run.py`), SIGTERM/SIGINT handler, kill process group on any exception, close FD without `LOCK_UN` if group survives SIGKILL.
   - Hazard 2 (P1): Replace `subprocess.run` on `nvidia-smi` with `Popen` + `communicate(timeout=10)` + bounded `kill()` + `wait(timeout=2)` + pipe close, mapping `TimeoutExpired`/`OSError` to `NVIDIA_SMI_FAILED`.
   - Hazard 3 (P1): Deferred `pending` flag while `pgid == 0` checked right after `Popen`, `SIG_IGN` on SIGTERM/SIGINT during `finally` teardown, restore handlers after lock release (NO `pthread_sigmask` around `Popen`).
   - Hazard 4 (P1): Probe with `LOCK_SH | LOCK_NB` in `_probe_slot_occupancy` + 0.2s retry floor (0.05s sleep) on zero-wait lock acquisition.
   - Hazard 5 (P1): Record pre-spawn `(st_ino, st_size, st_mtime_ns)` for `--receipt` and `--expect`, tag unchanged files `STALE` in header (do not change rc), read receipt in one single atomic buffer for hash+size+body, tag `PARTIAL?` on nonzero rc.
   - P2: Compare `os.fstat(fd)` vs `os.stat(path)` after `flock` so unlinked/recreated lockfiles cannot race.
4. Write unified diffs `hardening_stage/host_resource_guard.patch` and `hardening_stage/ext_worker_run.patch` against the originals.
5. Write a thorough, fast (<5s), deterministic unit/regression test suite `hardening_stage/test_sys_hardening.py` (ZERO bare `assert`s; use `unittest` or explicit `if not cond: raise AssertionError(...)`) testing ALL 5 hazards + P2 inode check using temporary lockfiles and mock subprocesses (do NOT touch live system locks!).
6. Verify 3-mode R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `test_sys_hardening.py` plus `py_compile` on both staged scripts.
7. Write a concise <=25-line receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/hardening_stage/RECEIPT_HARDENING.md` with exact diff line counts, SHA-256 hashes, and 3-mode test results.
Zero em dashes or en dashes.
