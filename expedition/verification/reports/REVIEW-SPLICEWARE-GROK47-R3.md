# REVIEW-SPLICEWARE-GROK47-R3 — Cross-Family R3 C11/Rust Concurrency Sign-Off of `Moissanite-Labs/spliceware`

- **Review ID:** `REVIEW-SPLICEWARE-GROK47-R3`
- **Timestamp:** `2026-11-25T10:15Z`
- **Reviewer Provenance:** xAI **Grok 4.7 Build Fast** (`grok-4.7-build-fast`, `--reasoning-effort medium`, via `grok 1.0.92`, `--no-subagents --disallowed-tools search_replace`, strictly read-only on repo; builds executed strictly out-of-tree in `/tmp` and deleted, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Repository & Target Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/moissanite-spliceware-c11-rust-hardening/` — branch `fix/c11-ub-uninit-oob-and-rust-dashmap-deadlock` @ `d128e39470e22221daa564a2b00b0a3f3f79b600` vs `origin/main` (`10 files, +1971/-218`)
- **Post-Review Repo Hygiene:** `git status --porcelain` verified empty; `substrates/extiroh/target` & `Cargo.lock` absent; `/tmp/splice_r3_*` deleted cleanly; `substrates/mithrax` diff = 0 lines
- **Verdict:** **`APPROVE`** (**UNANIMOUS DUAL CROSS-FAMILY `APPROVE` COMPLETE** alongside `REVIEW-SPLICEWARE-CLAUDE-R2.md` — ready for public Ready PR push!)

---

## Independent Verbatim Reviewer Output

**APPROVE.** The R2 concurrency blocker is closed: shard guards stay held through capacity reservation and the failing import, nothing is inserted or deleted on that path, and the lock order cannot invert or self-deadlock. Mithrax is untouched, and the out-of-tree C11 and Rust suites passed.

### Receipts

HEAD `d128e39470e22221daa564a2b00b0a3f3f79b600` matches `git show --stat`: 10 files, `+1971/-218`. `git diff origin/main..HEAD -- substrates/mithrax` is 0 lines. After the run, `git status --porcelain` was empty, and `substrates/extiroh/target` and `Cargo.lock` were absent.

Copied `substrates/` to `/tmp/splice_r3_check_1392284` with `CARGO_TARGET_DIR=/tmp/splice_r3_target_1392284`, then removed both trees.

- `make -C …/c11 test` exit 0. ASAN/UBSAN: `PASS` v1 (S2, S3, S4), v2 (S2, S3), v3 (S1, S2), v4 (S3).
- `RUSTFLAGS="-D warnings" cargo test --offline` exit 0. **10 passed, 0 failed**, including `test_s5_failed_import_never_publishes_or_deletes_concurrent_put_blob`, in 0.02s.

### Lock hierarchy

The order is `causal_state` → `blob_store` shard write → `warm_cells` shard write. Nothing takes those locks in reverse, and nothing takes two keys on one map.

| Path | Locks actually nested | Inversion |
|---|---|---|
| `splice_capability` | `causal_state` at `runtime_loop.rs:244-247`, then `blob_store.entry` at `:261`, then `warm_cells.entry` at `:270`, held through `import` at `:279` | No |
| `put_blob` | Only `blob_store.entry` at `:110-118` | Cannot wait on `causal_state` or `warm_cells` |
| `dispatch` | `causal_state` only inside the block at `:123-136`, dropped before `run_hash` | No |
| `run_hash` | `warm_cells.get` (`:145`), `blob_store.get` (`:151-155`), and `warm_cells.entry` (`:176`) are separate statements; each guard ends with the statement. `plugin.lock` is at `:199`, after the shard guards drop | No nested warm→blob |

`DashMap::entry` holds the shard `RwLock` write until the `Entry` drops (`triad_shim.rs:102-112`, guards in `:141-165`). `std::sync::RwLock` is not reentrant, but each call locks one key on one map. There is no `old_hash` acquisition. Two `splice_capability` calls cannot ABBA: the second blocks on `causal_state` before either shard lock. Same-shard `put_blob` or `run_hash` only waits on a lock the splice already holds and will drop; those paths do not need `causal_state` while sitting on a shard. `remove_if` (`triad_shim.rs:84-93`) runs only after a failed plugin lock, with no shard guard held (`runtime_loop.rs:199-210`).

### Publication and rollback

`vacant.insert` runs only after `live_doc.import` returns `Ok` (`runtime_loop.rs:279-291`). The blob `CapacityReservation::try_new` (`:265`) runs under the blob guard alone; the warm `try_new` (`:274`) and `import` run with both guards still in scope. That matches the hierarchy.

- `try_new` fails: `?` returns before any insert. The warm failure drops `blob_res` via `CapacityReservation::drop` (`:53-58`), which `fetch_sub`s the slot.
- `import` returns `Err`: both `Entry` values and both reservations drop with no `insert` and no `remove`. An `Occupied` entry is left as it was (`:262-263`, `:271-272`).
- `import` panics: the same RAII drops run on unwind. The shim blocks inside `import` before mutating routes or returning the simulated error (`triad_shim.rs:472-480`).

A concurrent `put_blob` of the same hash blocks on that shard write. After the failed splice drops the vacant guard, `put_blob` inserts. The splice never publishes that key and has no `blob_store` remove, so it cannot delete the winner.

### The new test

`test_s5_failed_import_never_publishes_or_deletes_concurrent_put_blob` (`runtime_loop.rs:574-617`) does block inside the failing import. `set_import_gate` plus `set_fail_next_import` (`:580-583`) fires at `triad_shim.rs:474-480`, which is after both `entry` calls and before the error return. `entered_rx.recv_timeout` passed, then `put_blob` ran, the splice joined as `Err`, and the blob stayed runnable (`blob_count == 1`, `warm_cell_count` went 0 → 1 on `run_hash`). The 20ms sleep (`:601`) does not prove thread 2 was queued on the shard; the implementation closes that window anyway because the vacant write guard is held for the whole gate.

### Cleanup

`DashMap` has `remove_if` only. The only `.remove` is the test call-gate `HashMap` (`triad_shim.rs:340`). `substrates/c11/Makefile` has no `TEST_BINS`. `BINS` is the four genesis binaries (`:6`). `test` compiles into `mktemp -d` and deletes it (`:22-33`).
