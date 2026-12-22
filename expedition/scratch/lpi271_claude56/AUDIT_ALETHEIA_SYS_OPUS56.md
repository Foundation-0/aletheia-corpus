# Reliability audit: `ext_worker_run.py` (EWR), `host_resource_guard.py` (HRG)

I read both files in full. This is static analysis only: I ran nothing and edited nothing. CPython and kernel behaviour is from knowledge, not reproduced here.

## Top 5 hazards

**1. P0: a signalled guard frees the heavy lock while the model process keeps running**
- **Where:** `host_resource_guard.py:1670-1675`, `host_resource_guard.py:1666`, `host_resource_guard.py:1849-1851`
- **Failure:**
  - HRG installs no SIGTERM handler. A SIGTERM or SIGKILL sent to its PID ends it without cleanup, and the kernel drops the flock because the child never inherited the FD.
  - With `--timeout-seconds > 0` the child is in its own session, so Ctrl-C reaches only the guard. `proc.wait` raises `KeyboardInterrupt`, only `TimeoutExpired` is caught, and the `finally` unlocks.
  - A second multi-GB loader can then start. The `/proc` scan catches the orphan only if it is a Python process matching a known pattern.
- **Fix:**
  - Pass the lock FD to the child with `pass_fds=(held_fd,)`, so the lock survives guard death.
  - Handle SIGTERM and SIGINT, and kill the group on any exception, not just timeout.
  - If the group is still alive after SIGKILL, close the FD without `LOCK_UN`. An explicit `LOCK_UN` releases it for every inherited copy.

**2. P1: a wedged `nvidia-smi` can hang the guard forever with the heavy lock held**
- **Where:** `host_resource_guard.py:465-472`, `host_resource_guard.py:481-488`, reached under the lock at `host_resource_guard.py:911`
- **Failure:**
  - On timeout, POSIX `subprocess.run` calls `kill()` and then an unbounded `wait()`. If `nvidia-smi` is in uninterruptible sleep (D state), SIGKILL stays pending and `timeout=10` never returns.
  - That is plausible in the driver-fault case this code tries to detect.
  - If the timeout does surface, or the binary is missing, the exception is not a `HostResourceGuardError`. It bypasses `host_resource_guard.py:1878` and gives a traceback with rc=1 instead of rc=2.
- **Fix:** Use `Popen` without a `with` block, then `communicate(timeout=10)`. On expiry, call `kill()` and `wait(timeout=2)`, then close the pipes. Map `TimeoutExpired` and `OSError` to the existing `NVIDIA_SMI_FAILED` code.

**3. P1: SIGTERM can orphan the worker at spawn or cut its teardown short**
- **Where:** `ext_worker_run.py:632-633`, `ext_worker_run.py:641-643`, `ext_worker_run.py:653-654`
- **Failure:**
  - **Spawn race:** the handler can raise inside `Popen`, after the fork but before `pgid = proc.pid`. The `finally` then sees `pgid == 0` and skips the kill.
  - **Repeat signal:** the raising handler stays active during cleanup. A second SIGTERM or Ctrl-C aborts `_kill_process_group` before it escalates to SIGKILL, so a worker that ignores SIGTERM survives.
- **Fix:**
  - While `pgid == 0`, have the handler only set a `pending` flag, and check it right after line 643.
  - Set SIGTERM and SIGINT to `SIG_IGN` as the first step of the `finally`. Restore them after the lock is released.
  - Do not use `pthread_sigmask` around `Popen`, because the child would inherit the blocked mask.

**4. P1: read-only probes take the real lock and cause false "held" or "full" results**
- **Where:** `host_resource_guard.py:621`, `host_resource_guard.py:668`, `host_resource_guard.py:584`, `host_resource_guard.py:711-723`
- **Failure:**
  - `_probe_slot_occupancy` briefly takes `LOCK_EX`. Waiting ext-cli launchers do this to the heavy lock about every 0.25 s.
  - A heavy `--exec` with the default wait of 0 that lands in that window fails with `LOADER_LOCK_HELD`.
  - Two colliding probes each report the heavy lock as held, which cuts the ext-cli cap to 2 (`host_resource_guard.py:161-162`).
  - With a wait of 0, brief contention on the admission lock is also reported as `POOL_FULL`.
- **Fix:** Probe with `LOCK_SH | LOCK_NB` so probes stop colliding. A shared probe can still block an acquirer, so also give the deadlines at lines 574 and 704 a 0.2 s floor with 0.05 s retries.

**5. P1: stale or half-written receipts are reported as valid**
- **Where:** `ext_worker_run.py:677-680`, `ext_worker_run.py:689-690`, `ext_worker_run.py:706`
- **Failure:**
  - EWR never writes the receipt. It only checks that the file exists, so one left from a previous run satisfies `--receipt` or `--expect` and yields rc=0.
  - The hash, size and body come from three separate reads, so a surviving writer can make them disagree.
  - After rc=124, a truncated receipt is shown with no warning.
- **Fix:**
  - Before spawning, record `(st_ino, st_size, st_mtime_ns)` for each path. Afterwards, tag unchanged files `STALE` in the header.
  - Open the receipt once, then derive hash, size and body from that one buffer.
  - Tag it `PARTIAL?` when rc is nonzero.

## Priority hardening checklist

No CLI flags change in any of these.

1. **Make teardown signal-safe in both files (hazards 1 and 3).** Reuse the TERM, drain, KILL logic from `ext_worker_run.py:286-345` in HRG, with deferred signals at spawn and ignored signals during cleanup.
2. **Tie lock lifetime to the worker, and remove probe interference (hazards 1 and 4).** Pass `pool_fd` through `pass_fds` at `ext_worker_run.py:641` too, since a SIGKILLed launcher has the same orphan problem. Then apply the shared probes and short retry floor.
3. **Bound every probe and make results honest (hazards 2 and 5).** Keep `STALE` as header text only at first. Returning rc=4 for it could break callers that list files the worker may legitimately leave unchanged.

## Below the cut

- **P1, process-group escape:** a descendant that calls `setsid` is missed by `killpg` (`ext_worker_run.py:308`, `ext_worker_run.py:328`), yet the slot is still released. Fix it with `PR_SET_CHILD_SUBREAPER` plus a child sweep, or a cgroup scope. This is a larger change than the five above.
- **P2, replaced lockfile:** the inode is not rechecked after `flock` (`host_resource_guard.py:520-526`), so an unlink and recreate race allows two holders. Compare `fstat` with a fresh `stat` of the path after locking.
- **P2, uncaught `OSError`:** a full disk at `host_resource_guard.py:542` or a bad log path at `ext_worker_run.py:630` gives a traceback with rc=1.
- **No pipe deadlock in the main worker path:** output goes straight to a file (`ext_worker_run.py:641`), and `devin_auth_check` does not re-read its pipes after a timeout.
