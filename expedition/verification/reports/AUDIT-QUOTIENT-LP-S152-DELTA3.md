# External & Deterministic Delta-3 Audit — `quotient-lp-bounds` (`S152` Time-Cut LP Duality)

- **Target Repo:** `publish/quotient-lp-bounds-timecut-duality`
- **Branch / Commit:** `feat/cleanroom-timecut-lp-duality-lean4 @ 341cb8aa927765592450fa3a3678e9935945e3ae`
- **Upstream Mergeability:** `git merge-tree --write-tree origin/main HEAD -> RC=0` (`f9dd95470a6edbcabbdaa2bbbd4fa52a0618f7ae`, clean working tree)
- **Snapshot Integrity:** `9/9` clean `timecut_duality/` files matched manifest SHA-256 digests in read-only `/dev/shm` staging prior to external dispatch.
- **Disjoint External Provenance:** Mistral Vibe `mistral-large-4-0` (`vibe 3.1.4`, strict read-only `--enabled-tools read_file`, all `9` files read in full; initial `6,722 B` run continued via `-c` `RC=0` `5,524 B`).
- **Final Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 6`; all `5` prior Delta-2 blockers `F1`–`F5` CLOSED)

---

## 1. Disjoint External Audit Summary (`mistral-large-4-0`)

### Closure of Delta-2 Blockers (`F1`–`F5`)
- **F1 — `type(...)` / indirect `ast.Call` bypass in `verify_pure_q_source_ast` (`CLOSED`):** `type`, `getattr`, `eval`, `pow`, and `float` are banned in `FORBIDDEN_BARE_NAMES` (`verify_timecut_duality.py:105`); any `ast.Call` whose callee is not an `ast.Name` or `ast.Attribute` is rejected as `"indirect call target forbidden"` (`:636`); `fractions.Fraction` is pinned to 2-argument integer calls via `_is_valid_fraction_ref` (`:512,641`) and runtime-checked in `q_frac` (`:271`). Regression coverage pinned in `test_timecut_duality_r5.py:109,143,151,195-197,228`.
- **F2 — `json.loads` float / constant bypasses (`CLOSED`):** `strict_json_loads` (`:335`) binds `parse_float=_reject_json_float` (`:294,343`), `parse_constant=_reject_json_constant` (`:299`), `64`-char bounded `parse_int` (`:304`), duplicate-key `object_pairs_hook` (`:285`), and depth `<= 32` pre-check (`:311`). `_validate_json_call` (`:472`) requires all four hooks on `json.loads` calls and `allow_nan=False` on `json.dumps` (`test_timecut_duality_r5.py:202-218`).
- **F3 — Ancestor/leaf symlink, FIFO, & TOCTOU (`CLOSED`):** Opens use `O_NOFOLLOW | O_NONBLOCK` (`:51-53`); `_open_dir_nofollow` traverses each path segment via `dir_fd` rejecting `ELOOP`/`ENOTDIR` (`:360,375`); `_read_fd_bounded` and `_write_fd_nofollow` require `stat.S_ISREG` on the opened file descriptor (`:388-403,434-444`), tested against leaf/grandparent symlinks and `mkfifo` (`test_timecut_duality_r5.py:722,1249,1335-1352`).
- **F4 — Bounded reads / `MemoryError` / oversize `RC=2` (`CLOSED`):** `MAX_FILE_BYTES = 1 MiB` (`:50`) enforced via both `st_size` and streaming byte count (`:404,411-412`); `main()` maps `ValueError` and `(OSError, RecursionError, MemoryError, subprocess.SubprocessError)` to structured JSON on stderr and `RC=2` (`:1926-1942`; tests `:1241-1245,1320,1399-1404`).
- **F5 — `--live-lean` subprocess & non-UTF-8 failure hygiene (`CLOSED`):** `_run_lean_cmd` (`:1370,1386-1387`) catches `SubprocessError` (including `TimeoutExpired`), `text=True` (`:1382,1398`) turns malformed stdout/stderr into `UnicodeDecodeError -> RC=2`, and missing toolchain binaries fail closed (`:1432-1438,1932`) with zero tracebacks (tests `:971,987,996,1320,1399-1404`).

### Cross-Checks & Non-Blocking Notes (`LOW 6`)
- Verified `30`-theorem parity across `EXPECTED_30_THEOREMS` (`:164`), `CleanRoomTimeCutDuality.lean`, `AxiomAudit.lean`, and `README.md`; all `5` Lean file SHA-256 digests pinned in `timecut_duality_certificate.json`; `_write_stream` cleanly absorbs `BrokenPipeError` (`:1861-1871`, preventing `RC=120`).
- **L1 (`verify_timecut_duality.py:472-491`):** Extra kwargs such as `object_hook=` on `json.loads` are not explicitly rejected; non-exploitable because `parse_float` is pinned and float construction is blocked by the AST guard.
- **L2 (`:375-378`):** Non-`ELOOP`/`ENOTDIR` `OSError` wording says `"directory not found"` while still failing closed with `RC=2`.
- **L3 (`README.md:57-69`):** Documents `timecut_duality/` relative command prefixes whereas standalone archives place scripts at archive root; runtime path resolution uses `SCRIPT_DIR` (`:44-47`).
- **L4 (`:1407-1419`), L5, L6 (informational):** Fallback elan path lookup is gated downstream by `is_file()` and `--version`; `p4` C1P interval check is tautological as documented; non-Lean Python/README files rely on the self-AST check rather than certificate SHA-256 pins.

---

## 2. Deterministic, Live CLI, Probe, & Mutation Verification

| Check | Result | Details |
|---|---|---|
| `aletheia audit-check` (`timecut_duality/`) | **`PASS`** | `9` files, `2/2` R4 scripts passed, `2` Lean files (`CleanRoomTimeCutDuality` allowlisted), `0` findings |
| `3x -I` `--check` | **`PASS`** | `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical `SHA-256 = a6fd627cc4d926ab529ec48a8706ce45b9de626aaef2c8fecdf9acb74f62866e` |
| `3x -I -B` `test_timecut_duality_r5.py` | **`11/11 OK ×3`** | `Ran 11 tests` in `7.276s`, `6.878s`, `7.161s` (`OK`) |
| `--live-lean` (`Lean 4.36.0`) | **`RC=0`** | `PASS_LEAN436 theorems=30 leanchecker=CleanRoomTimeCutDuality,AxiomAudit certificate_sha256=253ad3c6755031964b3051a47b183bfeb30538a0b531d5cc7c3dbefd2bd84296` |
| Live AST bypass probes (`verify_pure_q_source_ast`) | **`6/6` pure-Q vectors `BLOCKED`** | `TYPE_CALL`, `TYPE_CHAIN`, `JSON_FLOAT_DEFAULT`, `JSON_FLOAT_NONE`, `JSON_PARSE_CONSTANT`, `MOD_FMT` all `BLOCKED` (`ValueError`) |
| Live adversarial filesystem & pipe probes | **`PASS`** | Grandparent symlink `--cert-path -> RC=2`; `c.fifo` `--cert-path -> RC=2`; closed-stdout `--check` (`EPIPE`) -> `RC=0` |
| `aletheia mutate` (default guards) | **`267/267 (100.0%)`** | `0` survived (`verify_timecut_duality.py`) |
| `aletheia mutate` (`--guards require_ok`) | **`267/267 (100.0%)`** | `0` survived (`verify_timecut_duality.py`) |
| Whole-file AST `BoolOp` flip sweep | **`50/50 (100.0%)`** | `0` survived (`And <-> Or` across `verify_timecut_duality.py`) |
