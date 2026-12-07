# External Bare-Metal C11/Rust Systems PR Review Report: `Moissanite-Labs/spliceware` (`HEAD 5e09330d`)

- **Report ID:** `REVIEW-SPLICEWARE-GROK47`
- **Date (UTC):** `2026-11-25T09:45Z`
- **Reviewer Provenance:** xAI **Grok 4.7 Build Fast** (`grok-4.7-build-fast` via `grok 1.0.92`, `--no-subagents`, strictly read-only in repo, out-of-tree `/tmp` build cleaned, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/moissanite-spliceware-c11-rust-hardening` (`HEAD 5e09330d1959c0301748235b46866e439a0b8493` vs `origin/main @ 06368320`, `10 files, +1630/-208`)
- **Cross-Family Companion Review:** `REVIEW-SPLICEWARE-CLAUDE.md` (`REQUEST_CHANGES`) — **BOTH REVIEWERS INDEPENDENTLY CONVERGE ON `REQUEST_CHANGES`**
- **Verdict:** **`REQUEST_CHANGES`** (S1–S4 C11 & default S5 path hold live: `v1..v4` `-std=c11 -Werror` clean, `cargo test` `6 passed`; blocking live failure `cargo check --features extiroh-real` -> `EC=101` five `E0432` unresolved imports + `set_fail_next_import` shim-only test hook)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files, `/tmp/spliceware_grok_*` removed)

---

**REQUEST_CHANGES.** S1–S4 and the default S5 path look fixed. `--features extiroh-real` does not compile, so the real DashMap/Extism/iroh-blobs/Loro gate is broken.

## Receipts

Out-of-tree build from a copy of `substrates/`. Repo `git status --porcelain` was empty before and after. `/tmp/spliceware_grok_*` removed.

| Target | Command | Result |
|---|---|---|
| `v1_genesis.c` | `gcc -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined` | compile clean; run exit 0; 8 ticks; no ASan/UBSan output |
| `v2_adaptive_loop.c` | same | compile clean; run exit 0; 8 ticks; no ASan/UBSan output |
| `v3_evogenesis.c` | same | compile clean; run exit 1 (`Usage: … <local_udp_port>`). Loop not executed |
| `v4_unigenesis.c` | same | compile clean; run exit 1 (same usage path). Loop not executed |
| `test_c11_hardening.c` | same, no `-D` | **compile fail** `test_c11_hardening.c:523` `#error "Define one of TEST_SUBSTRATE_V1..TEST_SUBSTRATE_V4"`. Makefile `test` passes those `-D` flags; this pass did not execute `make test` |
| Rust default | `RUSTFLAGS="-D warnings" cargo test --offline` | **6 passed**, 0 failed, `CARGO_TEST_EC=0` |
| Rust lib | `cargo check --offline --lib` | `CARGO_CHECK_EC=0` |
| `extiroh-real` | `cargo check --offline --lib --features extiroh-real` | **`CARGO_REAL_EC=101`**, five `E0432` unresolved imports |

`v1`/`v2` ASan/UBSan covered `main` → `ingest` / `sacred_splice` / `flow` / `resolve` / `nanosleep`. `v3`/`v4` and the hardening harness did not run under the sanitizers.

## S1 — fixed (`v3_evogenesis.c`)

`poll_network` hashes and inserts through `arena_put_status` (`v3_evogenesis.c:217`). `h[32]` is written only on `slot >= 0` (`:153`, `:158`) and read only in that case (`:218-219`). Full-arena `-1` does not write `out_hash` (`:163-165`). `inserted == false` on a hash hit (`:157-160`), so a duplicate does not set `*got_new_cell`. `slen = sizeof(src)` is reset each `recvfrom` (`:201`).

Residual contract: `poll_network` only stores `true` (`:220`). Callers have to zero `*got_new_cell` before each call.

## S2 — fail-closed on a full arena

`ingest` / `arena_put_status` return `-1` with no `out_h` / `out_hash` store and no occupant store:

- `v1_genesis.c:88-98`
- `v2_adaptive_loop.c:117-127`
- `v3_evogenesis.c:147-165`

Callers that gossip or publish a root check the status first: `v1_genesis.c:185-187`, `:204`, `:240-243`, `:253-256`, `:274`, `:299`, `:304`, `:312`, `:318`, `:327`; `v2_adaptive_loop.c:267-269`, `:300-302`, `:319`, `:358-362`, `:373-377`, `:387`, `:416`, `:421`, `:429`, `:435`, `:444`. `v3_evogenesis.c:563` and `:685-687` check `arena_put`.

`(void)ingest(&next_gen, root)` at `v1_genesis.c:280` and `v2_adaptive_loop.c:397` ignores the code. On failure the callee leaves `root` unchanged and does not `sendto`.

Residual: on a hash hit, v1/v2 still assign `arena[slot] = *c` (`v1_genesis.c:90-93`, `v2_adaptive_loop.c:119-122`). v3 does not (`v3_evogenesis.c:157-160`). A full table still fails closed. If the first `ingest` in `sacred_splice` succeeds and the second fails (`v1_genesis.c:185-186`), the first cell stays occupied and `out_fork` is left untouched. One static slot, no heap traffic.

## S3 — unaligned / aliasing casts

No `(uint|int)N_t *` casts remain in `v1`–`v4`. Loads go through `memcpy` (`v1_genesis.c:33-46`, `:55-56`, `:65`; `v2_adaptive_loop.c:62-75`, `:84-85`). Wire cells are copied into an aligned `Cell` before use (`v1_genesis.c:201-202`, `v2_adaptive_loop.c:316-317`, `v3_evogenesis.c:214-215`). `const uint8_t *` casts at `v1_genesis.c:53`, `v2_adaptive_loop.c:82`, and `v3_evogenesis.c:95` are character-type aliasing. `_POSIX_C_SOURCE 200809L` plus `nanosleep` (`v1_genesis.c:1`, `:339-340`; `v2_adaptive_loop.c:455-456`) is what made `-std=c11 -Werror` succeed. v4 compiled under the same flags; the cast scan on `v4_unigenesis.c` found no integer-pointer casts. v4’s `while (1)` at `v4_unigenesis.c:90` was not executed.

## S4 — negative `resolve` (`v1_genesis.c`)

`resolve` returns `-1` (`v1_genesis.c:74-81`). Every `arena[slot]` use is after a `>= 0` check: `flow` at `:198-199`, `:209-217`, `:223-225`, `:263-270`; `main` at `:317-318` (`||` short-circuit) and `:329-331`. v2 matches that at `v2_adaptive_loop.c:313-314`, `:324-332`, `:338-340`, `:386-387`, `:434-435`, `:446-448`. v2 `CALL` bails on `callee < 0` before `arena[callee]` (`:234-238`).

## S5 — default path holds; `extiroh-real` does not

Default crate: shard guard is dropped before `call`. `warm_cells.get(...).map(|r| Arc::clone(r.value()))` is at `runtime_loop.rs:96` and `:149`. `Plugin::new` / `call` for the trial splice is at `:160-161`, before `routes.insert` (`:196`), `blob_store.entry(...).or_insert` (`:203`), and `warm_cells.entry` (`:209`). Rollback `remove`s are at `:217` and `:220`.

`cargo test` (all ok):

- `test_s5_no_shard_lock_held_across_plugin_call`
- `test_s5_rejected_splices_do_not_leak_blob_or_warm_cells`
- `test_s5_rejected_duplicate_splice_preserves_live_capability`
- `test_s5_enforces_capacity_caps_and_import_rollback`
- `test_s5_poisoned_plugin_and_causal_mutex_return_err_not_panic`
- `test_s5_valid_splice_and_dispatch_roundtrip`

Poison is covered for the plugin mutex and `causal_state`: the second `run_hash` / `dispatch` / `splice_capability` returned `Err` (`runtime_loop.rs:362-396`).

**Blocking:** `Cargo.toml:11-13` is `extiroh-real = []` with no optional dependencies. `runtime_loop.rs:5-13` then `use`s `anyhow`, `dashmap`, `extism`, `iroh_blobs`, and `loro`. `cargo check --features extiroh-real` stops at those imports (`E0432`). Real `Ref::value()`, `Plugin::new` / `call::<&[u8], Vec<u8>>`, `Hash::new`, `LoroDoc` / `ExportMode`, and `set_fail_next_import` (called at `runtime_loop.rs:355`) were not type-checked. README.md:14-19 describes this flag as the production integration switch.

`triad_shim.rs:64`, `:121`, `:140`, and `:163` keep raw pointers into a shard map beside an `RwLock` guard. Default tests stayed up; that shim is not the real `dashmap::Ref`.

## What to change

1. Make `extiroh-real` a real feature (`dep:anyhow`, `dep:dashmap`, `dep:extism`, `dep:iroh-blobs`, `dep:loro`) and get `cargo check --lib --features extiroh-real` to type-check the shared call sites, or stop documenting the flag as a working integration switch.
2. Re-run `make test` in `substrates/c11` (SANFLAGS already match this review) so `TEST_SUBSTRATE_V1`–`V4` actually execute under ASan/UBSan. This pass did not.
