# External & Deterministic Delta Audit Report — `AUDIT-CONTINUUM-ISSUE11-DELTA`

- **Audit ID / Queue Item:** `AUDIT-CONTINUUM-ISSUE11-DELTA` (`#4013`)
- **Repository / Branch / Commit:** `publish/continuum-issue11-ast-followups` (`fix/issue-11-ast-guard-followups`, `HEAD = 545128a390c54c76cd68de166bcb817f4e9bbaf6`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T18:08:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via **`hermes v0.23.4` (`-t file --ignore-rules --source tool --max-turns 20`)** (`6,003 B`), with every finding cross-checked against `periodic-table-invariants/verify_periodic_table_invariants.py`, `periodic-table-invariants/README.md`, `README.md`, `.github/workflows/verify-periodic-table.yml`, plus live `3× -I` parity, `test_periodic_table_invariants.py`, `aletheia audit-check`, live FIFO hang reproduction, and `PYTHONINTMAXSTRDIGITS=0` large-int probe (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`6` Files)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify-periodic-table.yml` | `160144ce001247e7172ab8c5cde9a0cbb707bec8fb8ee14c078fc77b68962641` |
| `periodic-table-invariants/README.md` | `898fea8b079ad8d62918673c24a1336510ee73c4e6e32087215a4eab82c4a99d` |
| `periodic-table-invariants/periodic_table_certificate.json` | `f80ad219548fa9f6cfa9be7f75d7bdb9dfe562d8f7bf86bcd2f09262d298a4a8` |
| `periodic-table-invariants/periodic_table_of_invariants.json` | `c57c0f19f71c3e68db63f66e2210c76555e0c91c72cc12a19e4424c07eb318ff` |
| `periodic-table-invariants/test_periodic_table_invariants.py` | `b19d8792d147fa1c4eac9c7f55e0b146dd4cfcd1bbc42ab57b5682a42cea22c3` |
| `periodic-table-invariants/verify_periodic_table_invariants.py` | `41d1c836c04086b33c8dbf7571c425570be227b2d14c80da7e27055af55d515a` |

---

## 2. Deterministic & Security Gate Results

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `verify_periodic_table_invariants.py --check` produced bit-identical stdout (`SHA-256 = b1ffabab39b87f6a4c9b0694fa56655ce8f6a45358a1f938c0b5d6cb0965ef93`, `CONT_CHECK_RC=0`, `result_sha256 = d6f8c023e4f399c1d48d96f8100e542a4692faeee1d7760ac64a6d53abd4896b`); `--json` matched `f80ad219548fa9f6cfa9be7f75d7bdb9dfe562d8f7bf86bcd2f09262d298a4a8` (`periodic_table_certificate.json`).
- **Tests (`python3 -I -B periodic-table-invariants/test_periodic_table_invariants.py`):** Exited `RC=0` with `0` stdout bytes.
- **Hygiene & Safety Scan (`aletheia audit-check . --safety-scan --strict-unseeded --scripts ...`):** `PASS`.
- **Verified Positives:** Symlink refusal (`is_symlink()` + `O_NOFOLLOW` + `fstat` `S_ISREG` at `:341-350`), UTF-8 BOM/CRLF refusal (`:362-369`), `parse_float`/`parse_constant`/duplicate-key/depth-64 checks (`:290-336`), AST purity allowlist across both `verify` and `test` files, workflow SHA-pinning & `cmp -s` 3-mode byte parity, and `README.md` <-> JSON count parity (`54 + 13 + 15 = 82`, `16` entries, `5` families, `1806/430/688` bits) all verified cleanly.

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (MED): Unbounded File Reads — Zero File-Size / `st.st_size` Cap Despite Documented Oversized-JSON Rejection
- **Locations:** `periodic-table-invariants/verify_periodic_table_invariants.py:339-359`; `.github/workflows/verify-periodic-table.yml:81`; `periodic-table-invariants/README.md:45`
- **Details:** `_read_regular_file_bytes_nofollow` (`:339-359`) loops `os_read(fd, 65536)` unboundedly with no byte counter or `st.st_size` limit despite `st = fstat(fd)` (`:349`) already being available, guarding both Python sources (`:2658`) and both committed JSON artifacts (`:3097-3098`). Similarly, CI's recursive cleanliness step (`.github/workflows/verify-periodic-table.yml:81`) calls `p.read_bytes()` unboundedly. `periodic-table-invariants/README.md:45` cites `"oversized-JSON rejections"`, whereas tests only cover `4400`-digit integers and depth `65` rather than a document byte-size limit.

### Finding 2 (MED): Missing `O_NONBLOCK` Causes Live FIFO Hang Before `S_ISREG`, Plus Uncaught `OSError` in `main()`
- **Locations:** `periodic-table-invariants/verify_periodic_table_invariants.py:341-359, :372-384, :3198`
- **Live Reproduction & Mechanics:**
  1. `_read_regular_file_bytes_nofollow` (`:343`) and `_write_regular_file_bytes_nofollow` (`:376`) call `os_open(..., O_RDONLY | O_NOFOLLOW)` / `O_WRONLY | ... | O_NOFOLLOW` **without `O_NONBLOCK`**, checking `S_ISREG(st.st_mode)` only post-open (`:350`).
  2. **Live reproduction:** Placing a named FIFO at `periodic_table_certificate.json` and running `verify_periodic_table_invariants.py --check --artifact-dir <tmp>` **blocked inside `os_open()` until the 2-second subprocess timeout expired** instead of failing closed (`RC=2`).
  3. `main()` (`:3198`) catches `(ValueError, KeyError, TypeError, UnicodeDecodeError)` without `OSError`, so I/O failures from `os_read`/`os_write`/`os_close` propagate as raw tracebacks (`RC=1`) rather than `FAIL ...` (`RC=2`).

### Finding 3 (LOW): Implicit `parse_int` Digit Limit (`PYTHONINTMAXSTRDIGITS`), Root Stub README, & Unpinned Verifier Self-Digest
- **Locations:** `periodic-table-invariants/verify_periodic_table_invariants.py:322-336, :2931, :3045-3048`; `README.md:1-2`
- **Details:**
  1. `loads_strict_no_float_json` (`:327`) omits an explicit `parse_int` hook, delegating the 4,300-digit gate to CPython's global `PYTHONINTMAXSTRDIGITS`: running live with `PYTHONINTMAXSTRDIGITS=0` parsed a **`4,400`-digit integer** inside `loads_strict_no_float_json` before downstream checks fail closed.
  2. Root `README.md:1-2` is a two-line stub while parity tables live under `periodic-table-invariants/README.md`, and `verify_periodic_table_invariants.py` / `test_periodic_table_invariants.py` hashes are not bound inside the certificate (inherent to the `"zero unbound external digests"` design; relies on git/CI integrity).
