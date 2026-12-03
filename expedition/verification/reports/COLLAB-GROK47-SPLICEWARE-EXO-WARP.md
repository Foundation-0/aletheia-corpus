# COLLAB-GROK47-SPLICEWARE-EXO-WARP — Bare-Metal C11/Rust/Systems Engineering Audit of `Moissanite-Labs/spliceware`, `siliconcordat/exo`, & `siliconcordat/warp` (`grok-4.7-build-fast`)

- **Date:** 2026-11-25T09:13Z
- **Collaborator:** xAI **Grok 4.7 Build Fast** (`grok-4.7-build-fast` via `grok 1.0.92`, `--no-subagents`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`)
- **Targets:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/repos/spliceware`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/siliconcordat-exo`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/siliconcordat-warp`
- **Summary Verdict:** **`6 CONFIRMED BUGS (S1..S6) + 1 EXO CONCURRENCY GAP + 8 HONEST FALSIFICATIONS`** — Confirmed high-severity C11 UB & Rust retention/locking bugs in `spliceware` (`S1` uninitialized `h[32]` read at `v3_evogenesis.c:207-214`, `S2` full-arena silent overwrite / dangling hash `v3:147-164` & `v1:62-76`, `S3` alignment/strict-aliasing casts `v1:33-35,:53,:174-180`, `S4` unchecked `&arena[-1]` OOB `v1:230-234,:274`, `S5` DashMap shard lock held across Wasm `plugin.call` + unbounded rejected-candidate retention `runtime_loop.rs:43-59,:70-83`), confirmed `siliconcordat/warp` `server.py:207-234` non-finite float / unbounded int RPC acceptance (`S6`), identified unsynchronized JSONL append in `siliconcordat/exo/src/exo/ledger.py:234`, and falsified 8 non-bugs (including `exo` HMAC/NaN bypasses and `warp` cert wrap).

---

I'll audit the three repos read-only, starting at the cited lines and the core mixer, arena, and protocol sources.

The cited spliceware lines look live. Next I’ll read the arena, splice, and VM paths, then the exo and warp cores.

The uninitialized hash and the unchecked arena index are real. I’ll pull the splice, VM, and protocol checks next to confirm or drop the rest.

## Systems audit

Read-only inspection of the three cited trees. No files were modified. Verdicts below are from the source that was actually read.

| ID | Site | Verdict | Severity |
|---|---|---|---|
| S1 | `v3_evogenesis.c:209-210` | Confirmed | High |
| S2 | `v3_evogenesis.c:160-163` | Confirmed | High |
| S3 | `v1_genesis.c:33-35`, `:53`, `:180` | Confirmed | High |
| S4 | `v1_genesis.c:231-234` and `:274` | Confirmed, latent on the seeded path | Medium |
| S5 | `runtime_loop.rs:44-58` and `:72-83` | Confirmed | High (retention), Medium (lock scope) |
| S6 | `server.py:213-216`, `:227-230` | Confirmed | Medium (local socket) |
| W1 | Warp certificate integer path | No wrap bug confirmed | — |
| E1 | Exo HMAC and NaN spend | Bypass falsified | — |

## Confirmed

### S1 — Uninitialized hash drives the gossip “already present” bit

`substrates/c11/v3_evogenesis.c:207-214`

```c
            Cell incoming;
            memcpy(&incoming, buf, CELL_BYTES);
            uint8_t h[32];
            bool existed = (arena_lookup(h) >= 0);
            arena_put(&incoming, h);
            if (!existed && latest_gossip_hash && got_new_cell) {
                memcpy(latest_gossip_hash, h, 32);
                *got_new_cell = true;
```

`h` is automatic storage and is read by `arena_lookup` (`:132-137`, `memcpy` of the first 4 bytes plus `memcmp` of 32). That is a C11 uninitialized-value read. `arena_put` (`:142-145`) writes the real content hash into `h` only after the check.

`arena_put` still stores the cell under the recomputed hash, so this is not a forged-identity write. The existence flag is unrelated to the datagram. A repeat of a resident cell usually looks new and retriggers evolution. A garbage `h` that collides with a resident name suppresses a genuinely new cell.

The 1,088-byte `memcpy` itself matches `CELL_BYTES` and the all-`uint8_t` cell (`:37-38`). The socket is set `O_NONBLOCK` at `:651-652`, so the `recvfrom` loop is not a blocking spin.

**Patch.** Hash first, then test membership, and make `arena_put` report insert-versus-duplicate so the hash is not computed twice:

```c
uint8_t h[32];
hash_cell(&incoming, h);
bool existed = arena_lookup(h) >= 0;
if (!existed) arena_put(&incoming, NULL);
```

Prefer a single `arena_put` that returns `1` when it inserted and `0` when the name was already present. Do not evict inside that path (S2).

**Test.** Build with `-std=c11 -O1 -fsanitize=memory,undefined`. Feed the same 1,088-byte cell twice on the non-blocking socket. Assert `got_new_cell` is true once, and the stored name equals `hash_cell(&incoming)`. A third distinct cell must set the flag again.

### S2 — Full arena silently replaces an unrelated occupant

`v3_evogenesis.c:147-164`. On a full table the put writes `arena[idx]`, `names[idx]`, and `occupied[idx]` for the home slot and returns. Open addressing never created a hole, but the previous name that lived in that slot is gone. `arena_lookup` (`:132-138`) will not find it. A later lookup of the new hash stops at the home slot, so an older copy further down the probe chain is orphaned. Content-address identity no longer holds after 16,384 distinct cells (`ARENA_CAP` at `:39`).

`v1_genesis.c:62-76` does not do this. On a full table it returns `-1` and still copies the hash to `out_h` (`:64-65`) before insert fails. Callers at `v1_genesis.c:214`, `:224`, and `:240` then publish a hash that was never stored. That is a dangling content-address, not an eviction.

**Patch.** If the probe finishes with no empty slot and no matching name, return `-1` and leave `arena` untouched. Do not emit `out_hash` unless the cell is resident. Surface the error to `poll_network` and to `sacred_splice` (`v3:557`, `v1:163-165`).

**Test.** Insert `ARENA_CAP + 1` distinct cells. For every successful insert, `arena_lookup(hash)` must return a slot whose stored bytes hash to that name. The failing insert must leave every previous lookup unchanged.

### S3 — Wire bytes are loaded as `uint64_t` / `uint32_t`

`v1_genesis.c:15-19` is a packed cell (alignment 1). `hash_cell` (`:33-35`) does `const uint64_t *w = (const uint64_t *)c` and dereferences it for `sizeof(Cell)/8` words (1,088/8 = 136). `resolve` and `ingest` (`:53`, `:66`) do `*(const uint32_t *)h`. The receive path casts the datagram in place:

```c
    ssize_t n = recvfrom(sock, pkt, sizeof(pkt), MSG_DONTWAIT, (struct sockaddr *)&src, &slen);
    if (n == 32) {
        int hit = resolve(pkt);
        ...
    } else if (n == sizeof(Cell)) {
        uint8_t arrived[32];
        ingest((const Cell *)pkt, arrived);
```

`pkt` is `uint8_t pkt[sizeof(Cell)]` (`:170`), alignment 1. A `uint64_t` load through that pointer is an alignment violation and a strict-aliasing violation. Same class of store/load: `*(uint16_t *)out->body = fuel` (`:96`) and `*(uint16_t *)fn->body` (`:195`, `:220`).

`v3`’s sponge copies words with `memcpy` (`:104-106`), which is the right pattern. Its digest is still a private ARX mixer: each 16-byte block is XORed into `state[0..3]` only (`:104-108`) and the length is XORed into `state[7]` (`:112`). That is not a collision-resistant hash. No concrete colliding pair was computed in this pass.

**Patch.** Replace every wider load/store with `memcpy` into a local `uint32_t`/`uint64_t`/`uint16_t`. Keep the cell packed. Do not cast `pkt` to `Cell *`; `memcpy` into an aligned `Cell` local, then hash that.

**Test.** Compile with `-fsanitize=alignment,undefined` and run under UBSan on x86. Separately, place a `Cell` at an odd offset in a `uint8_t` buffer, `memcpy` it in, and check `hash_cell` is stable. A big-endian host must be treated as a different wire dialect until the sponge loads little-endian explicitly (`memcpy` plus a byte swap, or shift-or loads).

### S4 — `arena[resolve(...)]` is used with no `-1` check

```c
    int c_slot = resolve(champ), b_slot = resolve(ancestor_b);
    uint8_t fork_h[32], seed[32];
    hash_cell(active, seed);
    sacred_splice(&arena[c_slot], &arena[b_slot], seed, fork_h);
```

`resolve` returns `-1` (`:56`, `:59`). `&arena[-1]` is one `Cell` (1,088 bytes) before the array, and `sacred_splice` reads `pa->body` immediately (`:128`). The same unchecked call is in `main` at `:274`.

On the stock boot path both names are inserted before the loop (`:257-264`) and `v1` never clears `occupied[]`, so this is not hit while those two slots stay resident. It becomes an out-of-bounds read as soon as either `ingest` has failed or `champ` is missing. `sacred_splice`’s own `memmove` (`:155-157`) is in range: the guard `oa[na] + 3 < 1023` keeps the last written index inside `body[1024]`. `v3` crossover copies are likewise bounded by `MAX_CODE_LEN = BODY_SIZE - CODE_START` (`:52-53`, `:529-530`, `:572-573`).

**Patch.**

```c
int c_slot = resolve(champ);
int b_slot = resolve(ancestor_b);
if (c_slot < 0 || b_slot < 0) return;
sacred_splice(&arena[c_slot], &arena[b_slot], seed, fork_h);
```

Apply the same guard at `:274`. If `ingest` returns `-1`, do not publish `fork_h`.

**Test.** Call `flow` with `champ` zeroed and `ancestor_b` ingested. The process must request a hash or return, and ASan must stay clean. A second test fills the arena, forces `ingest` to fail, and asserts no datagram contains a hash that `resolve` misses.

### S5 — Wasm runtime retains every candidate and holds the map lock across the call

`substrates/extiroh/runtime_loop.rs:43-59` and `:70-83`.

`run_hash` does check-then-insert on `warm_cells`. Nothing in this file removes keys, so `get(&hash).unwrap()` (`:56`) does not panic on that race: both threads insert, and `DashMap::insert` overwrites. Re-entry deadlock is also absent: `Plugin::new(&manifest, [], false)` (`:52`) registers no host functions, and the lock order is shard-then-plugin.

What does hold:

- `warm_cells.get` keeps the DashMap shard guard alive across `plugin.call` (`:56-58`). Every other op on that shard waits for the guest to finish.
- `lock().unwrap()` (`:57`, also `:29`, `:76`, `:92`) turns a poisoned mutex into a process panic.
- `splice_capability` inserts the blob at `:72` and `run_hash` compiles it before `invariant_check` (`:81-83`). On rejection both maps keep the bytes and the `Plugin`. There is no cap.

**Patch.** `entry().or_try_insert_with(...)` so compile-and-insert is one map operation. Drop the `Ref` before `call` by cloning an `Arc<Mutex<Plugin>>` out of the map. Use `lock()` plus `map_err` instead of `unwrap`. On invariant failure, `blob_store.remove` and `warm_cells.remove` the new hash. Cap both maps.

**Test.** Two threads call `run_hash` on one hash for the whole guest execution; a third thread must still insert a different hash within a short bound. Call `splice_capability` with a failing invariant 100 times and assert `blob_store.len()` and `warm_cells.len()` are unchanged. A test that poisons the plugin mutex must return `Err`, not panic.

### S6 — Inference RPC accepts non-finite floats and unbounded integers

`repos/siliconcordat-warp/src/warp_modeld/server.py:207-234`. `temperature` and `top_p` go through `float(...)`. `float("nan")` and `float("inf")` succeed. `max_tokens`, `n_predict`, `seed`, and `n_probs` go through `int(...)` with no upper or lower bound. Python `int` is unbounded, so a local client can pass `10**18` or `-1` into the llama client. The socket mode default is `0o600` (`:242`), so this is a local client, not a remote one. The read itself is capped: `readline(MAX_REQUEST_BYTES + 1)` (`:39-49`).

Certificate checking is on a different path and is division-free (`certificate.py:286-298`, `:309`). HMAC checks use `hmac.compare_digest` (`certificate.py:329`, `ledger.py:170-202`, `fingerprint.py:101`). No forged-digest bypass showed up in those comparisons. `verifier.py:639` and `:693` send `scale_float` to llama while admission uses the integer certificate. The body of `scale_float` (`fingerprint.py:448`) was not expanded, so a rational-versus-float divergence is not confirmed.

**Patch.** Reject non-finite `temperature` and `top_p`. Require `max_tokens` and `n_predict` in `1..=4096` (or the daemon’s real cap), `n_probs` in `0..=k`, and `seed` in `0..=2**31-1`. Return `-32602` before calling `modeld`.

**Test.** JSON-RPC `warp_infer` with `temperature: "NaN"`, `top_p: 1e999`, and `max_tokens: 10**18`. Expect `-32602` and no llama request. A `max_tokens: 256` call must still dispatch.

### Exo — checks that hold, and one durability gap

`repos/siliconcordat-exo/src/exo/gate.py:781-792` rejects non-finite and negative `spend_usd` before the limit compare. `:894-912` binds the approval with `hmac.compare_digest` on the live challenge, the live payload, and the HMAC. A NaN-spend bypass and a non-constant signature compare are falsified.

`canonical_dict` rounds spend to 6 decimal places (`:547`) while `evaluate` compares the raw float (`:791`). The raw compare fails closed when the float is over the limit. It does not open a bypass.

`ledger.py` has no line that takes a lock. Append is `open("a")` (`:234`). Two writers can interleave a JSONL line. Verify does recompute the entry hash and HMAC (`:273-286`).

**Patch.** Hold an `fcntl.flock` (or a process mutex) across the append, write one full line, then `flush` and `os.fsync`. Sign the canonical body bytes, which is already the shape of the existing HMAC-over-entry-hash scheme if `entry_sha256` is that body hash.

**Test.** Twenty threads append 100 receipts each. Every line must parse, `prev_receipt_sha256` must chain, and `compare_digest` verification must succeed. A spend of `NaN`, `Inf`, and `-0.01` must be denied. A spend of `max_auto_spend_usd + 1e-9` must be denied.

## Falsified

- `v3:208` does not overflow the cell. `CELL_BYTES` is 1,088 and the cell is 32+32+1,024 bytes of `uint8_t`.
- `v3` UDP receive is non-blocking (`:651-652`). A short or truncated datagram is not stored: only `n == 32` or `n == CELL_BYTES` (`:199-205`).
- Injecting a cell under a caller-chosen hash is falsified. `arena_put` recomputes the digest (`:143-144`). S1 corrupts the new-cell flag, not the name.
- `v1` `sacred_splice` `memmove` and `v3` child `memcpy` stay inside the body given the guards cited above.
- `v1` `LOAD` is in range: `body[2 + (index & 1021)]` (`:89`) spans indices 2..1023.
- `runtime_loop.rs:56` does not panic just because two threads compile the same hash. Nothing removes the key. Host-callback deadlock is falsified by the empty host-function list (`:52`).
- Warp request reads are capped (`server.py:39-49`).
- Exo approval checks use `compare_digest`, and non-finite spend is rejected.

## Residual (not confirmed)

`v3` `exec_cell` (`:341-410`) does not re-check `sp` at `OP_DUP`, `OP_OVER`, `OP_ADD`, `OP_LOOP`, or `OP_CALL`. Safety depends on `verify_and_map` (`:250`). Only the prologue of that function was read, so a verifier hole is not claimed. `OP_CALL` always calls `fn->left` (`:408`). `v3`’s bind address was not in the extracted lines; `v1` binds `INADDR_LOOPBACK` (`:249`) and ignores `bind`’s return (`:252`). `fingerprint.py:448` `scale_float` was not expanded. `unwrap_command_argv` (`gate.py:346`) was not line-audited for an allowlist bypass; the path normalizer does reject `..` after git-path decode (`:329-341`).
