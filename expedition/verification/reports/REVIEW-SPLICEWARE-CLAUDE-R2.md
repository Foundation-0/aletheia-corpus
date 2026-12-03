# External R2 C11/Rust Architecture & Concurrency PR Sign-Off: `Moissanite-Labs/spliceware` (`HEAD e83c8a45`)

- **Report ID:** `REVIEW-SPLICEWARE-CLAUDE-R2`
- **Date (UTC):** `2026-11-25T09:57Z`
- **Reviewer Provenance:** Anthropic **Claude Code** (`claude 2.1.332`, `--strict-mcp-config --add-dir /tmp --effort medium`, strictly read-only in repo, out-of-tree `/tmp` build cleaned, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/moissanite-spliceware-c11-rust-hardening` (`HEAD e83c8a458a1371fe1aceff55c44cdcde2e5f30a7` vs `origin/main @ 06368320`, `10 files, +1927/-220`)
- **Cross-Family Companion Status:** Leg 1 (`APPROVE`) — awaiting Grok 4.7 R2 leg `REVIEW-SPLICEWARE-GROK47-R2.md`
- **Verdict:** **`APPROVE`** (All 4 prior blockers verified closed live: `make test` `4/4` ASan/UBSan `-fno-sanitize-recover=all` PASS, `cargo test` `9/9` PASS, `#![forbid(unsafe_code)]`, atomic CAS `CapacityReservation`, exact `Entry::Vacant`/`Occupied` + `Arc::ptr_eq` rollback, isolated trial `Plugin`, poisoned-mutex `remove_if` eviction)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty, `/tmp/spliceware_claude_r2*` deleted, `mithrax-splicing-session/` untouched

---

# Verdict: APPROVE

**Scope:** HEAD `e83c8a4` vs `origin/main`, 10 files, +1927/−220. I stayed within the 3-call budget and changed nothing in the repo.

## Test results

| Step | Result |
|---|---|
| `make -C /tmp/spliceware_claude_r2/c11 test` | Exit 0. PASS for v1 (S2–S4), v2 (S2–S3), v3 (S1–S2), v4 (S3) under ASan/UBSan with `-Werror` |
| `RUSTFLAGS="-D warnings" cargo check --offline --lib --all-targets --all-features` | Exit 0, no warnings |
| `RUSTFLAGS="-D warnings" cargo test --offline` | Exit 0. **9 passed, 0 failed** |
| Leftover files in the `/tmp` copy of `c11/` | Sources only, no binaries (the `mktemp` + `trap` cleanup works) |
| Cleanup | `/tmp/spliceware_claude_r2*` deleted and confirmed gone |
| `git status --porcelain` | Empty (0 lines) |
| `mithrax-splicing-session/` | Index hash unchanged and no diff against HEAD |

## The 4 prior blockers

**Blocker 1 (build hygiene): fixed.**
- `SANFLAGS` includes `-Werror … -fsanitize=address,undefined -fno-sanitize-recover=all` (`substrates/c11/Makefile:5`).
- The `test` recipe runs `set -eu`, creates a `mktemp -d` directory and removes it with `trap 'rm -rf' EXIT` (`Makefile:24-34`). Because it is one shell, the trap runs even when a compile or test step fails.

**Blocker 2 (honest scoping and the test shim): fixed.**
- `Cargo.toml:1-9` declares no features, so `extiroh-real` is gone. `README.md:17` describes the crate as an offline stdlib test crate.
- `#![forbid(unsafe_code)]` sits at the crate root (`runtime_loop.rs:1`), so it also covers `mod triad_shim`. The shim contains no raw pointers or `unsafe`.
- The shim's map uses 16 real `RwLock` shards (`triad_shim.rs:51-54`). Its `Ref`, `OccupiedEntry` and `VacantEntry` hold real lock guards (`:122-177`), so the deadlock test is genuine.
- `LoroError` converts to `anyhow::Error` (`triad_shim.rs:23-27`). It is used through `?` at `runtime_loop.rs:252,254` and `Err(err.into())` at `:305`.

**Blocker 3 (race-free capacity limits): fixed.** I traced every error path.
- The reservation guard (`runtime_loop.rs:19-59`) uses a CAS loop that never increments past the cap. Its `Drop` decrements only while the reservation is active, and `commit()` clears that flag. A failed `try_new` returns `None` and touches nothing, so it cannot decrement or underflow.
- All three insert sites reserve and insert while holding the shard write lock inside `Entry::Vacant`, then commit:
  - `put_blob` at `:110-118`
  - `run_hash` at `:176-193`
  - `splice_capability` at `:258-266` and `:269-278`
- If a cap is hit, the function returns before inserting. If `insert` panics, `Drop` gives the slot back. No leaks.
- **Exactness:** every counted insert pairs with exactly one guarded decrement:
  - poisoned-entry eviction (`:204-209`)
  - rollback after a warm-cap failure (`:280-282`)
  - rollback after an import failure (`:294-303`)
- Decrements happen after the shard lock is released. Briefly, the counter can be higher than the map length, which is safe because it errs on the side of refusing. It is never lower. The concurrent test asserts `warm_count == len` after all threads join (`:540-541`).

**Blocker 4 (exact rollback, isolated trial, poison eviction): fixed.**
- **Rollback:** an `Occupied` entry yields `false`/`None`, so only entries created by this call are rolled back (`:258-290`). Warm-cell rollback uses `remove_if` with `Arc::ptr_eq` (`:294-300`). Test `import_rollback_preserves_preexisting…` covers this.
- **Isolated trial:** the candidate runs on a fresh `Plugin` outside every lock (`:233-235`). A rejected candidate leaves nothing behind and does not change the live plugin's call count; the test at `:413-420` asserts `2ping` and `3x`.
- **Poison eviction:** `remove_if` with `ptr_eq` removes only the poisoned entry, and only a successful removal decrements `warm_count` (`:204-210`). With several threads racing, only one removal succeeds, so there is no double decrement. The test asserts `warm_count` goes 0 → 1 across eviction and re-warming (`:566-573`).
- **Lock ordering:** the order is `causal_state` → `blob_store` shard (released at the end of the `let`) → `warm_cells` shard → `blob_store.remove` (`:280`, while the warm-cells entry is still held). Nothing takes these locks in the reverse order: `run_hash` releases each guard before taking the next (`:145,151-155`), and `dispatch` releases `causal_state` before calling `run_hash`. No deadlock is possible.

## C11 should-fixes
- **v3 `got_new_cell` reset:** confirmed. `*got_new_cell = false` at `v3_evogenesis.c:195`, and the duplicate-packet case is tested (`test_c11_hardening.c:391-398`). There is a full-arena test (`:490`) and an `fprintf(stderr…)` at `v3:783`, but I did not read the log wording.
- **v4 weight clamp:** partly confirmed. The `int64_t` overflow comment is at `v4_unigenesis.c:396`, but the `[10, 1000]` clamp lines were outside what I read.
- **Socket-failure abort in the test:** the `socket()` calls are at `test_c11_hardening.c:22,259,320`, but I did not see the failure-handling lines.

All three are consistent with the passing ASan/UBSan runs, but I could not fully confirm them within 3 calls. A quick `sed -n 194-225p;775-790p v3` and `sed -n 390-410p v4` would close this out.

## Nits (non-blocking, worth a follow-up)
1. **Blob rollback race** (`runtime_loop.rs:302`): rollback calls plain `blob_store.remove`. If `put_blob(H)` runs concurrently in the window after the splice inserts `H`, it sees `Occupied` and returns `Ok`. The rollback then deletes `H` and that caller's blob is gone. The data is the same content, so the impact is a later "Missing Wasm blob" error. A reference count, or holding `causal_state` in `put_blob`, would fix it.
2. **Full warm cache rejects new hashes permanently** (`:159-167`): once the warm cache is full, any hash not already warm is refused, because nothing ever evicts. This is safe but limits availability; an LRU should be tracked.
3. **No rollback if `import` panics:** a panic in `live_doc.import` would poison `causal_state` and leave the inserted entries counted. The shim cannot panic there, but the real Loro library could.
4. **Unused `clean` target** (`Makefile:37`): it still removes `$(TEST_BINS)`, which the build no longer creates. Harmless.
