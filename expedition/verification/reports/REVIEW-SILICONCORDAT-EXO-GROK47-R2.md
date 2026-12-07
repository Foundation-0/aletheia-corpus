# REVIEW-SILICONCORDAT-EXO-GROK47-R2 — Cross-Family R2 POSIX Durability & Concurrency Sign-Off of `siliconcordat/exo`

- **Review ID:** `REVIEW-SILICONCORDAT-EXO-GROK47-R2`
- **Timestamp:** `2026-11-25T10:15Z`
- **Reviewer Provenance:** xAI **Grok 4.7** (`grok-4.7`, `--reasoning-effort medium`, via `grok 1.0.92`, `--no-subagents --disallowed-tools search_replace`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Repository & Target Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliconcordat-exo-ledger-hardening/` — branch `fix/ledger-locked-fsync-append` @ `d064bedeb207dc31e7174464ec49ba193ef44b4f` vs `origin/main` (`37def77`, `2 files, +733/-38`, `src/exo/gate.py` 0 diff lines)
- **Post-Review Repo Hygiene:** `git status --porcelain` verified empty (`HEAD d064bedeb207dc31e7174464ec49ba193ef44b4f` untouched)
- **Verdict:** **`APPROVE`** (**DUAL CROSS-FAMILY `APPROVE` COMPLETE** alongside `REVIEW-SILICONCORDAT-EXO-GLMFLASH.md` — ready for public Ready PR push!)

---

## Independent Verbatim Reviewer Output

**APPROVE.** The three R1 blockers and the hygiene items are closed in `d064bede` against `origin/main` (`37def77`). `src/exo/gate.py` has an empty diff. The tree stayed clean.

### Receipts

| Check | Result |
|---|---|
| `git show --stat d064bede` | 2 files, `src/exo/ledger.py` + `tests/test_ledger_concurrency.py`, +733/−38 |
| `git diff origin/main..HEAD -- src/exo/gate.py` | no lines (`--numstat` empty) |
| `PYTHONPATH=src python3 -B -m unittest discover -s tests` | Ran 71 in 4.527s, OK (skipped=2; sibling vertical-stack skips in `tests/test_vertical_stack.py`) |
| `python3 -I -B tests/test_ledger_concurrency.py` | Ran 9, OK |
| `python3 -I -O -B tests/test_ledger_concurrency.py` | Ran 9, OK |
| `python3 -I -B -W error tests/test_ledger_concurrency.py` | Ran 9, OK |
| `git status --porcelain` before and after | empty |
| Bare `assert` in the new test file | 0 (`ast.Assert` walk at `tests/test_ledger_concurrency.py:387-390`) |

`python3 -I` ignores `PYTHONPATH`. The module still imports because `tests/test_ledger_concurrency.py:32-36` inserts the repo root and `src` from `__file__`. The two-process child does the same with `sys.path.insert(0, sys.argv[1])` at line 272 and is launched with `python3 -I -B`.

### Blocker 1 — write / `fsync` rollback

Closed. `append()` snapshots `_entries`, `_synced_size`, `_synced_id`, and `_synced_mtime_ns` at `src/exo/ledger.py:515-518`, then mutates only inside the `LOCK_EX` region (`512-513`).

`_write_all_fd` (`36-44`) treats a short write as progress and raises `OSError` on `n <= 0`, so a zero-length `os.write` cannot spin or commit a partial record. Any `BaseException` after the file is positioned or truncated (`534-556`) does `os.ftruncate(fd, committed_offset)` and `os.fsync(fd)` before the memory restore and before `LOCK_UN` (`563-565`). A partial write is cut back to the committed newline offset, not left appended.

If rollback itself raises `OSError`, that error is swallowed (`550-551`), the pre-call cache is still restored, the original write/`fsync` error is re-raised, and the exclusive lock is released only in the `finally`. A non-`OSError` from `ftruncate`/`fsync` (for example `KeyboardInterrupt`) skips the memory restore. That path is outside normal POSIX `OSError` failures.

Covered by `tests/test_ledger_concurrency.py:147-212` (fsync EIO, then a 16-byte partial write plus `ENOSPC`, then a clean `seq == 2` append).

### Blocker 2 — newline framing and O(delta) resync

Closed for cooperating appenders.

`_parse_committed_prefix` (`284-291`) commits only through the last `\n` (`rfind` + 1). Bytes after that are a torn tail. An empty prefix stays at offset 0.

`_resync_fd_locked` (`303-347`):

- Same `(st_dev, st_ino)`, same size, and same `st_mtime_ns` returns the cached offset.
- Same inode and `st_size > _synced_size` reads only from `_synced_size` and accepts the tail when it is empty or when the first new record’s `seq` and `prev_sha256` continue the cache.
- Shrink, inode change, first load, parse failure, or a tail that does not chain falls through to a full read from offset 0.

`append()` (`536-541`) truncates a torn tail to `committed_offset`, then `lseek`s there and writes one `canonical_json_bytes(...) + b"\n"` record. A mid-object tear, a complete object missing its trailing `\n`, or a mid-line shrink cannot be glued onto the next object.

`verify_chain()` reloads with `strict_newline=True` (`415-416`, `264-266`) and returns the unterminated-tail `ValueError` (`594-596`).

Covered by `tests/test_ledger_concurrency.py:214-259`.

Same-inode prefix rewrite is detected only when the tail no longer chains, the size shrinks, or the inode changes. A growth whose unread prefix was rewritten and whose tail is blank or still chains keeps the cached prefix. Ledger writers do not do that; they extend under `LOCK_EX`.

### Blocker 3 — live second instance

Closed. `head_sha256` (`420-430`) and `entries()` (`569-580`) take `_path_lock_for` (an `RLock` keyed by `realpath`, `26-33`) and then `_resync_from_disk_shared_locked` (`350-387`): `O_RDONLY | O_NOFOLLOW | O_CLOEXEC`, `LOCK_SH`, `fstat` again, then the size/inode/mtime resync. `append()` uses the same `RLock` and then `LOCK_EX`. Lock order is path lock, then `flock`, so a reader does not deadlock against an appender. The append holds `LOCK_EX` until after `fsync` and the cache update, so the next shared lock observes the new tail.

Covered by `tests/test_ledger_concurrency.py:123-145` and by the two-process HMAC run at `261-329`.

### Hygiene

- `O_NOFOLLOW | O_CLOEXEC` on create, reopen, and read (`62-72`, `354`, `392`). Symlink append raises `OSError` (`331-358`).
- Parent-directory `fsync` after the first successful file `fsync` when `O_CREAT|O_EXCL` created the file (`47-59`, `543-544`). The durability test requires at least three `fsync` calls across create plus a second append.
- Real two-process `subprocess` append with HMAC (`261-329`), run under `-I -B`.
- No bare asserts in `src/exo/ledger.py` or the new test.
- `src/exo/gate.py` unchanged. Spend-boundary checks still pass (`360-385`).

Residual, non-blocking: the fifth open in `_open_ledger_rw` (`76`) can create the file with `O_CREAT` and still return `created=False`, so that rare `EEXIST`/`ENOENT` race skips the directory `fsync`. A missing file with a warm cache (`357-362`) leaves the old list in place until a later successful open.
