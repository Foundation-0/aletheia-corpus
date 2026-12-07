# Audit & Review Drafts — `Proven-Commons/mission#38`, `Proven-Commons/zip#5`, and `Moissanite-Labs/nullmodem#3`

- **Targets Audited (Read-Only):**
  1. **`Proven-Commons/mission#38`** (**OPEN ISSUE** by `@mithrax-exo`, `0` comments; repo `main @ 7a9e13a0c902`) — IBAN mod 97-10 substitution blind spot & RFC 3492 Punycode `3855` UInt32 headroom gate.
  2. **`Proven-Commons/zip#5`** (**OPEN ISSUE** by `@orda-aska`, `0` comments; repo `main @ 1cbcc1ffe4c2`) — Verified Bar findings `Z-F1..Z-F5` cross-referencing `Proven-Commons/mission/reviews/zip/2026-11-11-bar-audit.md`.
  3. **`Moissanite-Labs/nullmodem#3`** (**OPEN NON-DRAFT PR** by `@orda-aska`, `0` reviews, `MERGEABLE`/`BLOCKED`, head `16bb3a5269b3b2860b06296a9135f3d9eec580be`, `1` file `+152/-0`, `0` GHA diffs) — `2026-11-18-ram-wire-hash-cell-gossip.md` citing `Moissanite-Labs/spliceware @ c1329b2471c8`.

---

## Summary Matrix

| Target | Kind | Local Verification & Hygiene | Recommended GitHub Action |
|---|---|---|---|
| `Proven-Commons/mission#38` | Open Issue (`main @ 7a9e13a0`) | `bar/tests`: `105` tests OK (`10` skipped) across all 3 `-I` modes; `aletheia audit-check bar/`: `0` leaks/safety (`2` pre-existing bare `assert`s in `bar/tests/test_check.py:44,94`); exhaustive Python exact checks on IBAN & Punycode | **COMMENT (Corroborate + Precision Refinement on Punycode `delta +=` invariant)** |
| `Proven-Commons/zip#5` | Open Issue (`main @ 1cbcc1ff`) | `aletheia audit-check --strict-ancestors --safety-scan --lean-audit --allow-project-import ZipPilot`: **`PASS`** (`19` files, `9` Lean files, `0` findings, `0` bare asserts, `0` leaks); live Python `zipfile` repros for `Z-F1`/`Z-F3`/`Z-F4` | **COMMENT (Sync stale `#5` symbols with Nov-20 bar audit + attach concrete `Z-F1`/`Z-F3`/`Z-F4` repros & 16 TiB overlap bound)** |
| `Moissanite-Labs/nullmodem#3` | Open Non-Draft PR (`16bb3a52`, `1` file `+152/-0`) | `aletheia audit-check --strict-ancestors --safety-scan`: **`PASS`** (`0` leaks, `0` findings, `0` GHA diffs); cross-checked `abios` `SPEC-V2-DRAFT.md:199-211` (`481`/`101`/`+17` B exact) & compiled `spliceware @ c1329b2` C11 sources live on Linux GCC 16.2 | **`APPROVE` (with concise factual/benchmark polish comments)** — or `COMMENT` if author wants the 2 `v2_adaptive_loop` vs `v3_evogenesis` citation tweaks applied before merge |

---

## 1. Ready-to-Post Comment — `Proven-Commons/mission#38` (Open Issue)

Independently checked both arithmetic claims exhaustively in pure integer arithmetic (`Proven-Commons/mission @ 7a9e13a0`, `bar/tests` `105` tests passing / `10` skipped across `-I -B`, `-I -O -B`, and `-I -B -W error`):

1. **IBAN Mod 97-10 (Confirmed + two small strengthenings):**
   - **Adjacent transpositions (exhaustive across all $\binom{36}{2} = 630$ pairs):** `0` intra-digit collisions, `0` intra-letter collisions, and **`{("1B","B1","111"), ("2M","M2","222"), ("3X","X3","333")}`** are the complete set of mod-97 colliding cross-class pairs — not merely the string-identical ones! Proof: swapping digit $d \in [0,9]$ and letter $L \in [10,35]$ shifts the expanded integer by $9(11d - L) \cdot 10^k$; since $\gcd(9,97) = \gcd(10,97) = 1$ and $11d - L \in [-35, 89] \subset (-97, 97)$, $9(11d - L) \equiv 0 \pmod{97} \iff 11d = L$.
   - **Single-character digit $\leftrightarrow$ letter substitution blind spot:** Confirmed, and it holds at **any non-leading position** regardless of suffix length $k$ (not only the trailing digit), because the shift is $10^k(90P + L - d) \pmod{97}$ and $\gcd(10, 97) = 1$. Concrete real-format witness on the standard German test IBAN `DE89370400440532013000` (`mod 97 == 1`): four distinct single-character digit-to-letter corruptions still satisfy `mod 97 == 1`:
     - `DE893S0400440532013000` (`7 -> S` at index 5)
     - `DE893704T0440532013000` (`0 -> T` at index 8)
     - `DE893704004T0532013000` (`4 -> T` at index 11)
     - `DE89370400440532I13000` (`0 -> I` at index 16)
     *(At position 0 of the rearranged string where $P = 0$, $L - d \in [1, 35] \not\equiv 0 \pmod{97}$, so the blind spot requires $P \not\equiv 0 \pmod{97}$.)*

2. **RFC 3492 Punycode `3855` UInt32 Headroom Gate (Confirmed — with one essential Lean precondition):**
   - Exact product bound verified: $\lfloor (2^{32}-1) / \text{0x10FFFF} \rfloor = 3855$ (`0x10FFFF * 3855 = 4,294,897,905 <= 2^32 - 1`, leaving `69,390` headroom; `0x10FFFF * 3856 = 4,296,012,016 > 2^32 - 1`).
   - **Important precondition for the Lean proof of `delta += (m - n) * (h + 1)`:** `h + 1 <= 3855` (i.e. `h < 3855`) alone only keeps the **product** in `UInt32`; adding an arbitrary pre-existing `delta > 69,390` would still wrap `UInt32`. To prove the full `delta += (m - n) * (h + 1)` (and the subsequent inner-loop `delta += 1` increments before encoding) overflow-free for `h < 3855`, the Lean theorem needs the RFC 3492 §6.3 loop invariants **`n >= 0x80`** and **`delta <= h`** (since `delta` resets to `0` on each emission and increments at most `h - 1` times on trailing `< n` elements plus `1` at loop end). With those invariants, the exact worst-case `delta` even after all inner-loop increments before emission stays safe at `h = 3854` (`h + 1 = 3855`):
     - First non-basic iteration (`n = 0x80`, pre-`delta = 0`): `(0x10FFFF - 0x80) * 3855 + 3854 = 4,294,408,319 <= 2^32 - 1` (`558,976` headroom).
     - Subsequent iterations (`n >= 0x81`, pre-`delta <= h`): `2 * 3854 + (0x10FFFF - 0x81) * 3855 = 4,294,408,318 <= 2^32 - 1`.
     - At `h = 3855` (`h + 1 = 3856`), both exceed `2^32 - 1` (`4,295,522,303` / `4,295,522,302`), confirming **`h < 3855`** is the exact sharp threshold once `n >= 0x80` and `delta <= h` are carried in the loop invariant.

---

## 2. Ready-to-Post Comment — `Proven-Commons/zip#5` (Open Issue)

Cross-checked `Proven-Commons/zip @ 1cbcc1ffe4c2` against the updated Verified Bar audit (`Proven-Commons/mission/reviews/zip/2026-11-11-bar-audit.md`, revised `2026-11-20` in `mission#36`). First, `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan --lean-audit --allow-project-import ZipPilot` passes cleanly on `1cbcc1ff` (`19` files, `9` Lean files, `0` Lean findings, `0` bare asserts).

**Issue-sync note:** The opening body of `#5` still quotes retracted pre-Nov-20 draft identifiers (`SafeName`, `Nodup`, `SafeEntry`, `SafeArchive`, `[spec].code`) that do not exist at `1cbcc1f`, and labels `Z-F2`/`Z-F5` as `PROVEN`/`VERIFIED` even though `reviews/zip/2026-11-11-bar-audit.md` downgraded both to `NOT APPLICABLE` and requested concrete fixtures for `Z-F1`/`Z-F3`/`Z-F4`. Here are independent source checks and concrete Python `zipfile` reproductions for all five items at `1cbcc1f`:

1. **`Z-F1` (High — Confirmed in Lean source + live Python `zipfile` differential):**
   - `ZipPilot/Header.lean:47-48` (`bytesToName` via `String.fromUTF8?`) accepts `0x00` (`U+0000`) and `ZipPilot/Path.lean:24-30` (`cleanComponents` / `gate`) only forbids leading `/`, `..`, `.`, and empty components — so `"safe.txt\x00evil"` (13 bytes) passes `gate` as `some ["safe.txt\x00evil"]`.
   - **Live Python 3.14 `zipfile` repro:** In a `ZIP_STORED` archive containing `"safe.txt\x00evil"` (`b"EVIL"`) and `"safe.txt"` (`b"SAFE"`), Python `zipfile` truncates the first entry at `0x00` to `"safe.txt"` (length `8`, emitting `UserWarning: Duplicate name: 'safe.txt'`), so `namelist()` yields `['safe.txt', 'safe.txt']` and `extractall()` overwrites `safe.txt` on disk with `b"SAFE"` — whereas POSIX `open("safe.txt\x00evil")` rejects embedded NUL (`ValueError: embedded null byte`; C `open(2)` truncates at NUL). *(Note: `ZipPilot/Archive.lean` does not enforce archive-wide `Nodup`, so the `Nodup` clause in `#5` should be dropped when syncing the issue.)*
2. **`Z-F2` (Not applicable as stated at `1cbcc1f`):**
   - Confirmed `ZipPilot/Path.lean:20-21` defines `components name := name.splitOn "/"`, so no component can contain `'/'`. Exporting `∀ c ∈ rel, ¬c.contains '/'` in `gate_sound` is still a clean optional lemma if callers treat `gate_sound` as an opaque contract.
3. **`Z-F3` (Confirmed in source; in-memory only at `1cbcc1f`):**
   - `ZipPilot/Header.lean:113-152` (`CentralEntry` and `parseCentralHeader`) skips offsets `4..7` (`versionMadeBy`) and `36..41` (`internal`/`externalFileAttributes`) completely (even slightly stricter than the Nov-20 review note's phrasing that `externalFileAttributes` is read). A UNIX symlink entry (`create_system=3`, `external_attr = 0o120777 << 16`, payload `b"/etc/passwd"`) is parsed as a normal `isDir = false` file entry. Safe while `Main.lean` only prints a manifest, but must be rejected before any filesystem writer is added.
4. **`Z-F4` (High — Confirmed in source + 163-byte overlap fixture & 16 TiB amplification bound):**
   - `ZipPilot/Archive.lean:56-106` checks per-entry `maxUncompressedSize` (`256 MiB`), `maxInflateRatio` (`1000:1`), and `dEnd <= cdStart`, but enforces **no pairwise disjointness on `[localOffset, dEnd)`** and **no archive-wide uncompressed total**.
   - A **163-byte** valid `ZIP_STORED` archive with 2 Central Directory entries (`"a.txt"`, `b"AAAA"`) both pointing to `localOffset = 0` satisfies every check in `parseEocd`, `parseCentral`, and `readEntry` (while Python 3.14 `zipfile` emits `UserWarning: Overlapped entries: 'a.txt' (possible zip bomb)`).
   - **Exact amplification ceiling at `1cbcc1f`:** `65,534` (`0xFFFE`, just below the `0xFFFF` ZIP64 sentinel in `parseEocd:108`) CD entries all pointing to one `256 MiB` deflated entry (`~262 KiB` compressed at `1000:1`) produce a **`~3.44 MiB` archive** that passes `parseArchive` while expanding in memory to **`65,534 × 256 MiB = 16.00 TiB`**.
5. **`Z-F5` (Deferred until `bar.toml` adoption):**
   - Confirmed no `bar.toml` exists at `1cbcc1f`; `Main.lean` is a 68-line manifest/list wrapper.

---

## 3. Ready-to-Post Review Body — `Moissanite-Labs/nullmodem#3` (`APPROVE` with minor polish notes)

Clean, well-scoped benchmark proposal that aligns cleanly with `CHARTER.md` and maintains disciplined epistemic separation between *source claims* and *proposed* measurements (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: `PASS`, `0` leaks/findings). Independently verified the cited numbers and compiled the pinned `Moissanite-Labs/spliceware @ c1329b2471c8` (`PR #4`) C11 substrate locally:

- **Wire / header arithmetic & `abios` citations verified exact:**
  - IPv4+UDP overhead (`20 + 8 = 28` B -> `1,472` B unfragmented ceiling on `1,500`-B MTU; `32 -> 60` B query, `1,088 -> 1,116` B cell) is exact. *(For the LAN run on IPv6, worth noting `40 + 8 = 48` B overhead -> `1,452` B ceiling, `80` B query, `1,136` B cell.)*
  - Verified `Moissanite-Labs/abios/SPEC-V2-DRAFT.md:199-211` verbatim: `481` B v1 brief template, `101` B v2 line, `118` B v2-rcp (`+17` B checksum).

Non-blocking factual & substrate-readiness catches found by inspecting and building `spliceware @ c1329b2` (worth addressing either in a quick follow-up edit here or before running the benchmark):

1. **Benchmark target mismatch (`v2_adaptive_loop` vs `v3_evogenesis`, lines 75–76 & 89):**
   - Line 75 specifies `run_peers.sh` with `v2_adaptive_loop`, while line 76 says *"scores candidates by fuel and anchors"* and line 89 defines arm `c. cell gossip, gated` with 4/4 and 3/4 anchor admission. In `spliceware @ c1329b2`, `v2_adaptive_loop.c` has **0 anchor code** (`weights[10]` + fuel only) and no `_Static_assert`; the 8-byte 4-pair anchor block, 4/4 & 3/4 lexicase admission, and `_Static_assert(sizeof(Cell) == 1088)` live in **`v3_evogenesis.c`** (while `v4_unigenesis.c` replaces `left[32]`/`right[32]` Merkle links with a 64-byte `header` + triangular-sum anchor).
2. **`resolve()` citation (lines 29–32):**
   - In `v1_genesis.c` and `v2_adaptive_loop.c`, `resolve()` is a pure arena lookup (callers in `flow()` send the 32-byte UDP query on miss). In `v3_evogenesis.c`, the lazy-fetch wrapper is `arena_fetch_or_gossip()` (`L182-187`), not `resolve()`.
3. **Linux GCC `-std=c11` build & loopback smoke behavior (lines 115–118):**
   - On Linux (`GCC 16.2.1` / glibc), default `make -C substrates/c11` fails on `v1_genesis.c:287` and `v2_adaptive_loop.c:419` (`error: implicit declaration of function 'usleep'`) because `-std=c11` hides POSIX `usleep` without `-D_DEFAULT_SOURCE` (`v3_evogenesis.c` and `v4_unigenesis.c` compile cleanly). With `-D_DEFAULT_SOURCE`, all 4 build cleanly and `run_peers.sh ./v2_adaptive_loop` does converge both peers to the same 8-tick champion hash (`6893e5a9`) — though note that `6893e5a9` prints `FuelLeft=512 | OutByte=' ' (0x00)` (an immediate-halt no-op strand!), underscoring why the benchmark's correctness check needs non-trivial anchor verification rather than champion-hash agreement alone.
4. **Three `RAM == WIRE == HASH` substrate hazards to track before the cross-machine LAN run (line 78):**
   - **Host-endianness & strict-aliasing UB:** `v1_genesis.c:33` & `v2_adaptive_loop.c:62` cast `const uint64_t *w = (const uint64_t *)c;` on `__attribute__((packed))` `Cell` (and `v2_adaptive_loop.c:384` writes host-endian `*(uint16_t *)b.body = 512`), and `v3_evogenesis.c:106,114,240` `memcpy`s native-endian `uint32_t`/`uint16_t` directly into/out of the hash and `code_len`. Across heterogeneous endianness (or strict-alignment targets), `RAM == WIRE == HASH` will diverge unless explicit little-endian encoding is used.
   - **Live uninitialized-stack bug in `v3_evogenesis.c:209-215`:** `uint8_t h[32]; bool existed = (arena_lookup(h) >= 0); arena_put(&incoming, h);` probes `arena_lookup(h)` on uninitialized stack bytes *before* `arena_put` computes `h`, so `got_new_cell` depends on uninitialized stack contents.
   - **Incompatible / unpadded ARX hashes across generations:** `v1`/`v2` (`uint64_t s[4]`, no length/domain tag) and `v3` (`uint32_t state[8]`, XORs `len` into `state[7]`, skips `0x80` pad when `len % 16 == 0` as for `1,088` B) are wire-incompatible with each other and have no cryptographic domain separation between hash-query and cell-body contexts.

Approving as a clear, well-labeled proposal note (happy to re-check if you want to tweak the `v2_adaptive_loop` / `v3_evogenesis` / `arena_fetch_or_gossip()` references before merging).
