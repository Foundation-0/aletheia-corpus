# External Concurrency, POSIX Locking & Durability PR Review Report: `siliconcordat/exo` (`HEAD 17c80e82`)

- **Report ID:** `REVIEW-SILICONCORDAT-EXO-GROK47`
- **Date (UTC):** `2026-11-25T09:58Z`
- **Reviewer Provenance:** xAI **Grok 4.7 Build Fast** (`grok-4.7-build-fast` via `grok 1.0.92`, `--no-subagents`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliconcordat-exo-ledger-hardening` (`HEAD 17c80e821784488a519aa03d5db0dbf484f5fc1d` vs `origin/main`, `2 files, +351/-37`)
- **Cross-Family Companion Review:** `REVIEW-SILICONCORDAT-EXO-GLMFLASH.md` (`APPROVE`, flagged missing `ftruncate` rollback as non-blocking) — **OVERRIDDEN BY 3 GENUINE DURABILITY/RESYNC BLOCKERS BELOW**
- **Verdict:** **`REQUEST_CHANGES`** (Lock ordering, `O_NOFOLLOW` + `S_ISREG`, `5/5` tests & `67/67` suite OK, `gate.py` untouched all hold; 3 blocking durability/resync gaps: no `ftruncate` rollback on write/`fsync` failure, unterminated/torn tail wedges `append` or glues records on `SEEK_END`, and second-instance `entries()`/`head_sha256` never resync!)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

**REQUEST_CHANGES.** The in-process lock map and the success-path `fsync`-before-memory-update order are sound, and the new tests pass. A failed or torn append is not rolled back, a trailing partial line is not treated as an incomplete tail, and a second instance’s readers never resync.

## Test receipts

HEAD `17c80e8`. `git status --porcelain` empty before and after.

| Command | Result |
|---|---|
| `PYTHONPATH=src python3 -B -m unittest tests/test_ledger_concurrency.py` | 5 tests, 1.147s, **OK** (`EXIT_B:0`) |
| `PYTHONPATH=src python3 -O -B -m unittest tests/test_ledger_concurrency.py` | 5 tests, 1.346s, **OK** (`EXIT_O:0`) |
| Earlier `python3 -I -B -m unittest discover -s tests` | 67 tests, 4.124s, **OK** (2 skipped) |

The earlier `python3 -I -m unittest tests/test_ledger_concurrency.py` runs failed before collection (`No module named 'tests'`). `python3 -I` ignores `PYTHONPATH` and does not put the cwd on `sys.path`. That is a runner flag, and the suite itself is fine. `-O` did execute the five tests; `self.assertEqual` is a method call, so `-O` does not strip it.

`git diff --name-only origin/main..HEAD` is only `src/exo/ledger.py` and `tests/test_ledger_concurrency.py`. `gate.py` diff is empty. No `ast.Assert` nodes in either changed file (`tests/test_ledger_concurrency.py:172-175`); `src/exo/ledger.py` has no bare `assert`.

## Blocking

**1. Write or `fsync` failure publishes a torn tail and then wedges the file.** `src/exo/ledger.py:396-406`

On the success path the order is right: `_write_all_fd`, then `os.fsync(fd)` (`398`), then `_entries.append` and `_synced_size` (`399-400`), then `LOCK_UN` in `finally` (`402-404`). There is no `except` that `os.ftruncate`s back to `cur_size` (captured at `379`) and `fsync`s that truncation before unlock.

`_write_all_fd` (`36-44`) correctly loops on short counts and rejects `n <= 0`. On CPython 3.14, `os.write` already retries `EINTR` (PEP 475) and returns a short count, which this loop handles. If `os.write` or `os.fsync` raises after any byte has hit the fd, those bytes stay in the file, the `finally` drops `LOCK_EX`, and other processes can read them. Memory is left unchanged, which is the right half of the protocol.

The next `append` sees `cur_size != self._synced_size` (`380-383`) and reparses the whole file. A mid-object tear makes `_parse_jsonl_bytes` raise `ValueError` (`241-242`). That assignment never lands, so every later append fails the same way. The ledger is unwritable. A tear that includes the JSON object and misses only the trailing `\n` parses as a real record (`splitlines` keeps a final non-terminated line, `236`). The following append then `lseek(SEEK_END)` (`396`) and glues the next record onto that line. In-memory state has two entries; the next process cannot load the file.

Same hole for `SIGKILL` after `write` and before `fsync`: recovery never truncates back to the last `\n`.

**2. Resync is not a tail read, and shrink-to-mid-line has no repair.** `src/exo/ledger.py:379-383`, `230-246`, `396`

Growth and shrink both take the `!=` branch and replace `_entries` from a full read. A shrink to a valid prefix is consistent. A shrink that cuts a record hits finding 1 and stays poisoned. The committed size is `cur_size + len(line_bytes)` (`400`) after a seek to EOF, so a non-terminated tail is preserved rather than overwritten from the last newline. `_synced_size = len(raw_bytes)` (`383`) is then discarded in favor of the earlier `st_size`, which matches only when nothing else wrote the inode.

**3. Other instances do not observe a committed tail.** `src/exo/ledger.py:287-293`, `408-414`, `379-383`

`append` is the only resync. `entries()` and `head_sha256` take the same per-path `RLock` and then return that instance’s `_entries`. After `a.append(...)` returns, `b.entries()` and `b.head_sha256` on a second `AppendOnlyLedger` for the same path are still the old snapshot, including in one thread with no race. `verify_chain` (`424-428`) reloads under `LOCK_SH` but does not update `self._entries`. The new test never checks this: `tests/test_ledger_concurrency.py:113-115` builds a fresh ledger after the writers join.

## Locking (this part holds)

`_path_lock_for` (`26-33`) resolves `os.path.realpath` once, inserts the `RLock` under `_PATH_LOCKS_GUARD`, and releases that guard before the caller acquires the `RLock`. For a path that does not exist yet, `realpath` still canonicalizes the parent and leaves the final component, so the key matches the later `O_CREAT` file. Two names for one path share one `RLock`. Map publication is race-free.

Write order is `RLock` then `flock(LOCK_EX)` (`368-377`). `__init__` (`227-228`) holds the `RLock` and then `LOCK_SH` inside `_load_from_disk_with_size` (`270-276`). `verify_chain` takes `LOCK_SH` without the `RLock` and never takes the `RLock` while that `flock` is held, so there is no inversion deadlock on the current call graph. Threads in one process serialize on the `RLock` before they flock, so they do not self-deadlock on a second open-file description. `flock` is per open-file description on Linux: a future same-thread call that opens the file again and flocks while `append` still holds `LOCK_EX` would block forever. Nothing in this diff does that.

Hard links do not collapse to one `RLock` (`realpath` is path-based). `flock` still serializes those writers by inode, and neither waits for the other’s `RLock`, so that is safe. A final-component symlink is locked under the target’s realpath, then `os.open(self.path, O_RDWR|O_CREAT|O_NOFOLLOW)` (`370-371`) fails with `ELOOP`. Fail-closed, and `tests/test_ledger_concurrency.py:135-143` covers it. `S_ISREG` is checked on `fstat(fd)` after open (`373-375`, `267-269`), not on a prior `stat`.

The key is not `(st_dev, st_ino)` of the fd actually opened. A parent-directory swap between `realpath` (`27`) and `open` (`371`) can lock one path and write another. `mkdir` (`369`) runs under the `RLock` and before `LOCK_EX`.

## What the green tests do not show

`tests/test_ledger_concurrency.py:37-115` is 20 threads on one object and 8 threads each with their own object, all in one process. The shared `RLock` alone produces that result if `flock` is a no-op. Nothing forks a second process, injects a partial line, shrinks the file, or fails `os.fsync`. `117-133` only checks that `os.fsync` was called twice.

## Also fix, not sufficient alone

No `fsync` of the parent directory after the first `O_CREAT`, so a crash can lose the new directory entry. The fd is opened without `O_CLOEXEC` (`371`); a `fork` while it is held inherits the `flock`. If `fcntl` is missing (`17-20`), cross-process exclusion disappears and `lseek` + `write` is no longer atomic.

## Required before approval

- On any exception after the file offset moves, `ftruncate` back to the pre-write size, `fsync` that, then unlock, and leave `_entries` / `_synced_size` unchanged.
- Resync by consuming only bytes through the last `\n`. Overwrite a torn tail from that offset (do not `SEEK_END` past it). A mid-line shrink must not permanently poison `append`.
- `entries()` and `head_sha256` on a file-backed ledger need the same `fstat` tail check under `RLock` plus `LOCK_SH`, or the API must stop taking the path lock while serving a private cache.
- Add tests for `fsync`/`write` failure rollback, a truncated last line, a shrunk file, a live second instance’s `entries()` after the first instance’s `append`, and two processes.
