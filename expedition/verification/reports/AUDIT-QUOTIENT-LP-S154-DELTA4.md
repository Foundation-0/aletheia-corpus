# External & Deterministic Delta-4 Audit — `quotient-lp-bounds` (`S154` Exact Farkas & Delsarte)

- **Target Repo:** `publish/quotient-lp-bounds-exact-farkas-delsarte`
- **Branch / Commit:** `feat/exact-farkas-delsarte-certificate-bench @ a5245bd7f065553eda6e25fff73d46d922311e7b`
- **Upstream Mergeability:** `git merge-tree --write-tree origin/main HEAD -> RC=0` (`4bf0982aac5695f1c332920f25196e2fb030f71e`)
- **Snapshot Integrity:** `7/7` clean archived files matched manifest SHA-256 digests in read-only `/dev/shm` Staging prior to external dispatch.
- **Disjoint External Provenance:** Mistral Vibe `mistral-large-4-0` (`vibe 3.1.4`, strict read-only `--enabled-tools read_file`, all `7` files read in full, `RC=0`, `6,540 B`).
- **Final Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 3`; prior blocking `MED-1` CLOSED)

---

## 1. Disjoint External Audit Summary (`mistral-large-4-0`)

### Prior Blocker Closure (`MED-1`: Fail-Closed `--write` FIFO / Directory Handling)
- **Non-blocking & nofollow write open (`verify_exact_farkas_delsarte.py:42,565-573`):** `_WRITE_NOFOLLOW_FLAGS` now includes `os.O_NONBLOCK` (`os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW | os.O_NONBLOCK`), preventing hangs on unread FIFOs.
- **Minimal AST-allowlisted `errno` imports (`:18,104`):** `from errno import EISDIR, ENXIO` is explicitly allowlisted via `ALLOWED_FROM_IMPORTS["errno"] = frozenset({"EISDIR", "ENXIO"})`.
- **Fail-closed inode & error mapping (`:567-573,1671,1701-1703`):** `write_regular_bytes_nofollow` maps `ENXIO` (unread FIFO) and `EISDIR` (directory) to `CertVerifyError("NOT_REGULAR_FILE")`, immediately checks `stat.S_ISREG(os.fstat(fd).st_mode)` on the pinned fd before any `os.write` (rejecting reader-open FIFOs and device nodes such as `/dev/null`), and `main()` emits `FAIL_CLOSED: NOT_REGULAR_FILE` with `RC=2` and zero traceback.
- **Regression suite parity (`test_exact_farkas_delsarte_r5.py`):** Explicitly asserts `_WRITE_NOFOLLOW_FLAGS & os.O_NONBLOCK` (`:435-436`), unit refusal on FIFOs, reader-open FIFOs, directories, `/dev/null`, and mocked I/O errors (`:443-478`), `errno` import AST allow/reject boundaries (`:134,208-210`), and live subprocess CLI `--write out.fifo` (`:852-862`) / `--write <dir>` (`:864-872`) returning `RC=2`.
- **`REPORT.md` / artifact parity:** Verified exact alignment of `MAX_JSON_DEPTH = 32`, `MAX_INT_DIGITS = 1024`, `135 + 1 = 136` AST violation checks, `93` bad / `54` clean energy payloads, pinned certificate/benchmark digests (`2b6193...` / `9e6aab...`), and integer nanosecond receipt sums (`497,382,822 + 64,974,476 = 562,357,298 ns`).

### Remaining Non-Blocking Notes (`LOW 3`)
1. **L1 (`REPORT.md:75-76`):** External mutation counts and CI workflow references sit outside a static 7-file read-only scope (independently verified live in Section 2 below).
2. **L2 (`verify_exact_farkas_delsarte.py:1701`):** `main()` catches `(CertVerifyError, OSError)`; all reachable adversarial inputs raise within these two classes and exit `RC=2`.
3. **L3 (`verify_exact_farkas_delsarte.py:42`):** `_WRITE_NOFOLLOW_FLAGS` includes `O_TRUNC`, which could truncate an overwritten destination on a mid-write `OSError` (after full in-memory validation); any subsequent `--check` remains fail-closed.

---

## 2. Deterministic, Live CLI, & Mutation Verification

| Check | Result | Details |
|---|---|---|
| `aletheia audit-check` (study & root) | **`PASS`** | Study `6` files (`2/2` R4, `0` findings); Root `19` files (`8` `.py`, `3` `.json`, `0` findings) |
| `3x -I` `--check --require-pinned` | **`PASS`** | `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical `SHA-256 = a4e10a0204d4e85ca532f72a8558afc01e47974e77153ae699f050e6f007cab1` |
| `3x -I` `--check-bench` | **`PASS`** | `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical `SHA-256 = 7d7368fa7b9c6852622f9293144fd9d812aeac77576c874352a5948458ecf5cc` |
| `3x -I` `test_exact_farkas_delsarte_r5.py` | **`7/7 OK ×3`** | `-I -B` (`4.351s`), `-I -O -B` (`3.925s`), `-I -B -W error` (`4.378s`) |
| `unittest discover -s tests -v` (`-I -B`) | **`27/27 OK`** | `Ran 27 tests in 5.300s OK` |
| Live FIFO & dir `--write` probes | **`RC=2` ×2** | `--write w.fifo -> FAIL_CLOSED: NOT_REGULAR_FILE (RC=2)`; `--write wdir -> FAIL_CLOSED: NOT_REGULAR_FILE (RC=2)` |
| `aletheia mutate` (default guards) | **`288/288 (100.0%)`** | `0` survived (`verify_exact_farkas_delsarte.py`) |
| `aletheia mutate` (`--guards require_ok`) | **`288/288 (100.0%)`** | `0` survived (`verify_exact_farkas_delsarte.py`) |
| Whole-file AST `BoolOp` flip sweep | **`66/66 (100.0%)`** | `0` survived (`And <-> Or` across `verify_exact_farkas_delsarte.py`) |
