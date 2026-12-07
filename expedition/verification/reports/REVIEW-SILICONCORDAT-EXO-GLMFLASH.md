# External Code/Concurrency/R4 PR Review Report: `siliconcordat/exo` (`HEAD 17c80e82`)

- **Report ID:** `REVIEW-SILICONCORDAT-EXO-GLMFLASH`
- **Date (UTC):** `2026-11-25T09:47Z`
- **Reviewer Provenance:** Zhipu **GLM 5.3 Flash** (`zai-glm-5-3-flash` via Mistral Vibe CLI `3.1.4`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliconcordat-exo-ledger-hardening` (`HEAD 17c80e821784488a519aa03d5db0dbf484f5fc1d` vs `origin/main`, `2 files, +351/-37`)
- **Cross-Family Status:** Leg 1 (`APPROVE`) — awaiting POSIX-locking/durability leg `REVIEW-SILICONCORDAT-EXO-GROK47.md`
- **Verdict:** **`APPROVE`**
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

## Verdict: APPROVE

All evidence gathered in 3 bash calls + direct file reads; `git status --porcelain` empty throughout, no files created or edited.

### Verification results

| Check | Result |
|---|---|
| `tests/test_ledger_concurrency.py` under `-I -B`, `-I -O -B`, `-I -B -W error` | 5/5 OK, all three modes |
| `unittest discover -s tests` under all three modes | 67/67 OK (2 pre-existing skips), no warnings |
| Bare `assert` scan (`grep -nE '^\s*assert\b'`) | none; enforced by AST meta-test `tests/test_ledger_concurrency.py:172-175` (passes under `-O`, confirmed by the `-I -O -B` run) |
| `git status --porcelain` | clean |

### Concurrency & durability review (HEAD 17c80e8, `src/exo/ledger.py`)

- **Per-path RLock** — `ledger.py:22-33`: realpath-normalized key under a short-lived guard lock; `RLock` permits safe re-entry for same-file aliases (symlink → realpath). Lock order is strictly RLock → flock, and intra-process flock between separate open file descriptions still serializes, so the multi-instance test (`tests:80-115`, 20 threads `tests:37-78`) is genuinely exercised, not just declared.
- **flock** — `ledger.py:377-378` (EX, appends) and `:271` (SH, loads); guaranteed `LOCK_UN` in `finally` (`ledger.py:403-404`), `os.close` in outer `finally`.
- **O_NOFOLLOW + S_ISREG fail-closed** — `ledger.py:370` on open, verified via `fstat` at `:373-375` and `:267-269`; symlink attack is rejected with OSError (covered by `tests:134-143`).
- **fstat tail resync** — `ledger.py:379-383`: size mismatch re-reads and reparses under the exclusive flock, so external writers are absorbed before seq/prev derivation; multi-instance staleness is handled per-instance via `_synced_size`.
- **fsync + short-write safety** — `ledger.py:396-398` with full-write loop `_write_all_fd` (`:38-43`) that rejects zero-byte writes; memory commit happens only after fsync succeeds (`:399-400`).
- **Exception/rollback safety** — if `_write_all_fd`/`os.fsync` raises, `_entries` and `_synced_size` are untouched (they're mutated only after fsync), locks release, fd closes, and a torn line causes the *next* append to fail-closed with `ValueError` on malformed JSONL (`ledger.py:241-242`) rather than silently corrupting the chain.

### Non-blocking observations

1. No disk-side rollback (`ftruncate` to `cur_size`) after a failed write/fsync — the caller sees an error yet the entry may still be durable on disk, so a retry produces a valid at-least-once duplicate; a torn line makes the file permanently unwritable until manual repair (`ledger.py:380-383` resync raises). Reasonable fail-closed stance for an audit ledger, but worth a docstring note.
2. `_PATH_LOCKS` (`ledger.py:23,32`) grows unboundedly per distinct path over process lifetime — negligible for this workload.
