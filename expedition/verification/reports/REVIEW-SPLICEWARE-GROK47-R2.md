# External R2 Bare-Metal C11/Rust Systems PR Review Report: `Moissanite-Labs/spliceware` (`HEAD e83c8a45`)

- **Report ID:** `REVIEW-SPLICEWARE-GROK47-R2`
- **Date (UTC):** `2026-11-25T10:01Z`
- **Reviewer Provenance:** xAI **Grok 4.7 Build Fast** (`grok-4.7-build-fast` via `grok 1.0.92`, `--no-subagents`, strictly read-only in repo, out-of-tree `/tmp` build cleaned, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/moissanite-spliceware-c11-rust-hardening` (`HEAD e83c8a458a1371fe1aceff55c44cdcde2e5f30a7` vs `origin/main @ 06368320`, `10 files, +1927/-220`)
- **Cross-Family Companion Review:** `REVIEW-SPLICEWARE-CLAUDE-R2.md` (`APPROVE`, flagged the exact same blob-rollback race as non-blocking nit #1!)
- **Verdict:** **`REQUEST_CHANGES`** (All 4 prior blockers verified closed live: `make test` `4/4` ASan/UBSan `-fno-sanitize-recover=all` PASS, `make all` & `-Werror` `v1..v4` PASS, `cargo check --all-targets --all-features` exit `0`, `cargo test --offline` `9/9 passed`; 1 subtle remaining concurrent blob-rollback interleaving at `runtime_loop.rs:258-305`)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty, `/tmp/spliceware_grok_r2*` removed

---

**REQUEST_CHANGES.** The four prior blockers are closed and the out-of-tree receipts match, but `splice_capability` still publishes a content-addressed blob before CRDT import and then deletes it on failure while a concurrent `put_blob`/`run_hash` can already have observed that entry.

## Prior blockers (closed)

| Item | Evidence |
|---|---|
| Sanitizer + temp cleanup | `substrates/c11/Makefile:5` `SANFLAGS` has `-Werror -fsanitize=address,undefined -fno-sanitize-recover=all`. `Makefile:25-26` uses `mktemp -d` and `trap 'rm -rf …' EXIT`. |
| v3 `*got_new_cell = false` | `substrates/c11/v3_evogenesis.c:195` clears the flag on entry. `:219-221` sets it only when `arena_put_status` reports `inserted`. Duplicate coverage is `substrates/c11/test_c11_hardening.c:391-398`. |
| v4 weight math | `substrates/c11/v4_unigenesis.c:396-400` adds in `int64_t` and clamps to `[10, 1000]`. Sampler clamps the same way at `:406-417`. `test_c11_hardening.c:542-552` drives `INT32_MAX` / `INT32_MIN`. |
| Rust shim + accounting | `Cargo.toml` is a 9-line zero-dependency lib (no `extiroh-real`). `runtime_loop.rs:1` is `#![forbid(unsafe_code)]`. `triad_shim.rs:51-54` is 16 `RwLock<HashMap<…>>` shards. `triad_shim.rs:23-26` implements `From<LoroError>`. `runtime_loop.rs:305` returns `Err(err.into())`. `CapacityReservation` (`runtime_loop.rs:25-57`) is an `AtomicUsize` CAS with `commit` / `Drop` `fetch_sub`. Poison eviction is `remove_if` + `Arc::ptr_eq` + `warm_count.fetch_sub` at `:204-210`. Trial splice builds a fresh `Plugin` at `:233-235` before either map insert. Rollback uses `Entry::Vacant`/`Occupied` and `Arc::ptr_eq` at `:258-305`. |

## Remaining defect

`splice_capability` holds `causal_state` across the publish, but the shard guards end when each `match` ends. Order in `substrates/extiroh/runtime_loop.rs`:

1. `:258-266` inserts a vacant blob and `commit`s `blob_count`, then drops the shard guard.
2. `:269-270` treats an occupied warm slot as `inserted_warm = None`.
3. `:280-282` (warm-cap failure) and `:302-304` (import failure) do `blob_store.remove(&new_hash)` plus `blob_count.fetch_sub` whenever `inserted_blob` is true.

`put_blob` (`:110-111`) returns `Ok(hash)` on `Entry::Occupied` and does not take its own reservation. A concurrent `put_blob` of the same bytes can return `Ok` in the window after step 1, and the rollback then removes that shared key. A concurrent `run_hash` (`:145-194`) can install a different `Arc<Mutex<Plugin>>` in that same window; step 2 then skips the `ptr_eq` decrement at `:293-300`, and step 3 still deletes the blob. The warm entry stays counted against `max_warm_cells` with no blob behind it.

Same-hash `splice_capability` calls are serialized by the `causal_state` mutex. `put_blob` and `run_hash` do not take that mutex. The 9/9 tests never assert this interleaving (`test_s5_concurrent_run_hash_and_splice_never_exceed_hard_caps` checks caps).

Hold the blob (and warm) shard write guards until `import` returns, or refcount the shared hash so a rollback cannot drop an entry another caller has already observed.

## Receipts

Out-of-tree copy only. `git status --porcelain` is empty. `/tmp/spliceware_grok_r2*` is gone. No `target/` or `v1`–`v4` binaries in the repo.

* `make -C /tmp/spliceware_grok_r2/c11 test` → exit 0. `PASS` v1 (S2, S3, S4), v2 (S2, S3), v3 (S1, S2), v4 (S3).
* `make all` → exit 0 (`-O3 -Wall -Wextra -std=c11`).
* Standalone rebuild `CFLAGS="-O3 -Wall -Wextra -Werror -std=c11"` → exit 0 for `v1`–`v4`. Default `all` still does not pass `-Werror` (`Makefile:4`); `SANFLAGS` does.
* `RUSTFLAGS="-D warnings" cargo check --offline --lib --all-targets --all-features` → exit 0, `Finished dev`.
* `cargo test --offline` → exit 0, **9 passed**, 0 failed.
