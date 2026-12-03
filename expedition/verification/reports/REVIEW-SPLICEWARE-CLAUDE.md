# External C11/Rust Architecture & Concurrency PR Review Report: `Moissanite-Labs/spliceware` (`HEAD 5e09330d`)

- **Report ID:** `REVIEW-SPLICEWARE-CLAUDE`
- **Date (UTC):** `2026-11-25T09:40Z`
- **Reviewer Provenance:** Anthropic **Claude Code** (`claude 2.1.332`, `--strict-mcp-config --effort medium`, `--tools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit"`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/moissanite-spliceware-c11-rust-hardening` (`HEAD 5e09330d1959c0301748235b46866e439a0b8493` vs `origin/main @ 06368320`, `10 files, +1630/-208`)
- **Cross-Family Companion Review:** `REVIEW-SPLICEWARE-GROK47.md` (in flight — running live ASan/UBSan + `cargo test` + `triad_shim.rs`)
- **Verdict:** **`REQUEST_CHANGES`** (4 genuine build/UBSan/Rust-concurrency blockers caught statically: missing `-fno-sanitize-recover=all`, broken `--features extiroh-real` + `err.into()`, TOCTOU soft-vs-hard cap race, and rollback deleting another caller's occupied entry)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files, `/tmp` clean)

---

# Verdict: REQUEST_CHANGES

## Test results: none

- **No live test results.** The batched build/test call (copy to `/tmp/spliceware_claude_ro`, `make test` with ASan/UBSan, `cargo test`, cleanup) was **denied by the permission mode**, so nothing was compiled or run. I didn't retry, because you capped this at 3 tool calls. Every finding below comes from reading the diff, not from running code.
- **Repo is still read-only clean.** The only command that ran was `git show` / `git diff`. Nothing was written and no `/tmp/spliceware_claude_*` was created. I could not run a final `git status --porcelain` because that was part of the denied call.
- **Part of the diff went unread.** The output was cut off at 1,900 lines, so I did not review `substrates/extiroh/triad_shim.rs` (+446) or the end of the Rust tests. Whether the shim's `DashMap` really models shard locking, which the deadlock test depends on, is **unverified**.
- **Scope checks:** `mithrax-splicing-session/` has an empty diff (untouched). No build artifacts are committed under `target/`, `build/`, `*.o`, `*.a`, `*.so` or `*.out`.

## Blocking

1. **The UBSan checks can't fail the build** — `substrates/c11/Makefile:5`. `SANFLAGS` has no `-fno-sanitize-recover=all` (or `=undefined`). UBSan reports problems on stderr but the binary still exits 0, so `make test` passes even if the S3 misalignment or overflow comes back. Add the flag.
2. **The `extiroh-real` feature can't build** — `substrates/extiroh/Cargo.toml:13`. `extiroh-real = []` turns on code that imports `anyhow`, `dashmap`, `extism`, `iroh_blobs` and `loro`, but none of them are declared as optional dependencies, so `--features extiroh-real` fails to compile. Also, `runtime_loop.rs:222` returns `Err(err)` where `err` is `loro`'s error type, but the function returns `anyhow::Result`. That needs `Err(err.into())` (it only compiles now because the shim's error type matches).
3. **The size limits are soft, not hard as the README says** — `runtime_loop.rs:108-113` and `183-191`.
   - `run_hash` checks `warm_cells.len() >= max` without holding any lock, compiles, then inserts at `:121-124`. N threads running at once can each pass the check and go over `max_warm_cells` by up to N-1.
   - The check inside `splice_capability` holds the `causal_state` lock, but `run_hash` never takes that lock, so the lock doesn't serialize the two paths.
   - `DashMap::len()` is not an atomic snapshot either.
   - Fix: count reservations with an `AtomicUsize` (`fetch_add` / rollback), or check `len()` inside a vacant `entry()`. Otherwise change `README.md:13` to stop calling the limits hard.
4. **Rollback can delete entries this call didn't insert** — `runtime_loop.rs:200-223`. `inserted_blob` and `inserted_warm` are set to `true` without checking. The code calls `entry().or_insert*` but doesn't check whether the slot was actually empty. If `run_hash` (which doesn't take the causal lock) or an outside `blob_store.insert` adds the same hash between `:180-181` and `:203/:208`, a failed import at `:215` removes the other caller's entry. Match on `Entry::Vacant` / `Entry::Occupied` to know whether this call inserted it.

## Should fix (not blocking)

- **The trial run mutates the live plugin** — `runtime_loop.rs:149-156`. When the hash is already warm, the candidate trial runs `faulting_payload` on the **shared live** plugin instance. Any guest state it changes survives a rejected splice, so "rejected candidates leave no residue" isn't fully true. Run the trial on a fresh `Plugin`.
- **A poisoned plugin lock is never removed** — `runtime_loop.rs:129-131`. It turns into an error correctly, but the poisoned `Arc<Mutex<Plugin>>` stays in `warm_cells`, so that hash fails on every call from then on. Remove it from `warm_cells` when the lock is found poisoned.
- **Lock ordering is sound.** `splice_capability` always takes `causal_state` and then shard locks. `dispatch` releases `causal_state` before calling `run_hash`, and `run_hash` never takes `causal_state`. I found no lock-order inversion, and shard guards are released before `plugin.call` (`:96`, `:105`, `:125`). This is the actual S5 fix and it looks right.
- **Programs now stop instead of evicting when the arena is full:**
  - `v1_genesis.c:312,327` and `v2_adaptive_loop.c:429,444` now `break` the main loop.
  - In `v3_evogenesis.c:761-780`, once the arena is full no new champion is ever crowned and evolution stops without any message.
  - Refusing to overwrite data is the right call, but there is no eviction or garbage collection. Log when this happens, or add one.
- **`sacred_splice` leaves partial results behind** — `v1_genesis.c:185-187`, `v2_adaptive_loop.c:267-269,300-302`. If `ca` is stored and then `cb` or the fork cell fails, `ca` stays in the arena with nothing referring to it. This is low impact because it only happens when the arena is already full. I also couldn't confirm that the other `arena_put` calls in v3 `sacred_splice` (outside the diff) check their return values.
- **Signed overflow from network input in v4 (pre-existing, but reachable over the network):**
  - `v4_unigenesis.c:396`: `get_hdr_i32(...) + delta` and `:406`: `sum += w` overflow if a migrant cell arrives with weights near `INT32_MAX`.
  - Incoming migrants are only checked with `verify_triangular_anchor` (`:520`).
  - Fix: clamp the weights after receiving, or do the math in `int64_t`.
- **Generation counter wrap** — `v4_unigenesis.c:441`. Converting a `uint32_t` above `INT32_MAX` back to `int32_t` is implementation-defined rather than UB. Acceptable, but say so in a comment.
- **Failed tests leave binaries in the source tree** — `Makefile:23-32`. `make test` builds the test binaries in `substrates/c11/`. The `rm -f $(TEST_BINS)` only runs if every test passes, so a failure leaves them in the working tree. Delete them in a trap or with `.DELETE_ON_ERROR`, or build into `$(TMPDIR)`.
- **Test gaps in `test_c11_hardening.c`:**
  - At `:88` and `:261`, a socket failure is recorded but the test keeps going and calls `flow(-1, ...)`.
  - The fill loops at `:164` and `:273` are O(N²) probing under ASan, which is slow but finite.

## Checked and OK

- **S3 (unaligned access):** every type-punned `*(uintN_t *)` read or write was replaced with a `memcpy` helper (`v1:33-47`, `v2:62-76`, `v4:41-49`). The `(const Cell *)(odd_buf+1)` casts in the tests are legal only because `Cell` is `__attribute__((packed))` (alignment 1). That is a GNU extension, so the code is GCC/Clang C11 rather than strict ISO C11, and that's fine if documented.
- **S2 (full arena):** `out_h` / `out_hash` are now written only on success (`v1:94`, `v2:123`, `v3:153,158`). The v3 eviction of the base slot when full is replaced with returning `-1` (`v3:163-165`). Probing is limited to `n < ARENA_CAP` and the index math wraps as `uint32_t` (`v1:77,89`), so the probe always terminates.
- **S1 (uninitialized read):** `v3:216-218` replaces the read of the uninitialized `h` in `arena_lookup` with a single `arena_put_status` call. `slen` is now reset each loop iteration (`v3:201`).
- **S4 (`arena[-1]` index):** `v1:264-271` returns early when `c_slot` or `b_slot` is below 0. `v1:317-320` guards the `resolve()` calls in `main`.
- **Endianness (behaviour unchanged, still a cross-platform risk):** `hash_slot_prefix` and `hash_cell` read words in native byte order, so peers with different endianness won't agree on content addresses.

**Minimum to approve:** fix blocking items 1–4. Then re-run the sandboxed `make test` (with `-fno-sanitize-recover=all`) and `RUSTFLAGS="-D warnings" cargo test` in `/tmp`, and have someone review `triad_shim.rs`, since I couldn't.
