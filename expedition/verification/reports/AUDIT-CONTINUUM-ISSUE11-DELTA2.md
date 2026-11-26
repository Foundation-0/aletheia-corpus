# External & Deterministic Delta-2 Audit — `Foundation-0/continuum` Periodic Table (`#11`)

- **Audit ID / Queue Item:** `AUDIT-CONTINUUM-ISSUE11-DELTA2` (`#4061`, closing `3` remaining surviving mutants & CI pin drift from `AUDIT-CONTINUUM-ISSUE11-DELTA`)
- **Timestamp (UTC):** `2026-11-26T21:44:00Z`
- **Target Repo / Branch / Commit:** `publish/continuum-issue11-ast-followups` (`fix/issue-11-ast-guard-followups @ 0e01bce58f28bac547a9716415ec442e05785bb8`, `ahead 2` over `origin/main`, `TREE = 9f3665e45a9b40f7021101523d43db6127096fe4`)
- **Mergeability & Hygiene:** `git merge-tree --write-tree origin/main HEAD` -> `RC=0` (`DIRTY=0`, `PYC=0`, `7/7` archive SHAs verified)
- **External Auditor Provenance:** `vibe` (`mistral-large-4-0 --thinking medium`, disjoint from EXT `claude 2.1.332` and D1 `hermes v0.23.4`; zero model/harness identity inside external prompts) -> **`Verdict: PASS`** (`8,172 B`, `HIGH 0 · MED 0 · LOW 1` leaf-only symlink design note).
- **Deterministic Environment:** `CUDA_VISIBLE_DEVICES=""` `PYTHONDONTWRITEBYTECODE=1` `OPENBLAS_NUM_THREADS=1`
- **Verdict:** **`PASS`** (All Delta-1 findings + `3/3` former mutation survivors closed; `[ship-approved]` ready for upstream PR.)

---

## 1. Audited `7`-File Manifest (`0e01bce58f28bac547a9716415ec442e05785bb8`)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify-periodic-table.yml` | `be52799d7eb7f98ab44fc09fb765338e41144aa1ee4c4191fd210bd0fe85ba1f` |
| `README.md` | `e66022b31770edb2c2b9ebf36a057e30f4fde81ceb997f784434be492247edac` |
| `periodic-table-invariants/README.md` | `8f70a0375b1ca6fc3c6052f1a407cc6cd40dbd464a70931f480372cce7d10881` |
| `periodic-table-invariants/periodic_table_certificate.json` | `f80ad219548fa9f6cfa9be7f75d7bdb9dfe562d8f7bf86bcd2f09262d298a4a8` |
| `periodic-table-invariants/periodic_table_of_invariants.json` | `c57c0f19f71c3e68db63f66e2210c76555e0c91c72cc12a19e4424c07eb318ff` |
| `periodic-table-invariants/test_periodic_table_invariants.py` | `d5f46fe6c19365673c17d28560dc2174a00b1cedd32088c176ba74d6b53997bb` |
| `periodic-table-invariants/verify_periodic_table_invariants.py` | `6bfd6a83add46178ced79a0a8d66ae279879eddd6c060c5bd37eb6270a606ede` |

- Workflow `PINNED_VERIFIER_SHA256` & `PINNED_TEST_SHA256` (`.github/workflows/verify-periodic-table.yml:44-45`) match `sha256sum --check --strict` byte-for-byte.

---

## 2. Closure of All `3/3` Surviving Mutants (`test_periodic_table_invariants.py`)

1. **`M359` (`verify_periodic_table_invariants.py:3191`, pre-write `artifact_dir.is_symlink()` check):** Previously `verify_committed_artifacts` caught the symlink post-write; patched `test_periodic_table_invariants.py` (`~line 711`) to assert `not real_sub.joinpath(...).exists()` so symlinked `artifact_dir` write attempts fail pre-write.
2. **`M046` (`:442`, `S_ISREG(fstat(fd).st_mode)` in `_write_regular_file_bytes_nofollow`):** Previously tested only via CLI where readback hid the write guard; patched (`~line 1132`) to call `_write_regular_file_bytes_nofollow` directly against an open FIFO.
3. **`M034` (`:402`, `except OSError` open refusal in `_read_regular_file_bytes_nofollow`):** Patched (`~line 1157`) with patched `os_open` raising `OSError(13, ...)` -> `ValueError`.

---

## 3. Deterministic, Mutation, & Hygiene Gates (Verified Post-Final Amend)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| `aletheia audit-check` | `audit-check . --strict-ancestors --safety-scan --strict-unseeded --scripts periodic-table-invariants/verify_periodic_table_invariants.py periodic-table-invariants/test_periodic_table_invariants.py` | **`PASS`** (`7` files, `2/2` R4, `0` leaks, `0` `.pyc`, `0` safety findings) |
| CI SHA Pin Check | `sha256sum --check --strict` against `.github/workflows/verify-periodic-table.yml:44-45` | **`OK`** (`6bfd6a83...`, `d5f46fe6...`) |
| `3× -I` `--check` | `-I -B`, `-I -O -B`, `-I -B -W error` `verify_periodic_table_invariants.py --check` | **Bit-identical** (`result_sha256=d6f8c023e4f399c1d48d96f8100e542a4692faeee1d7760ac64a6d53abd4896b` ×3) |
| `3× -I` Silent R5 Suite | `-I -B`, `-I -O -B`, `-I -B -W error` `test_periodic_table_invariants.py` | **`RC=0`, `0` stdout bytes ×3** |
| Dual `aletheia mutate` | `default` & `--guards require_ok` (`verify_periodic_table_invariants.py`, `--max-mutants 0`) | **`360/360 = 100.0%` KILLED** (`0` survived, `default`) & **`360/360 = 100.0%` KILLED** (`0` survived, `--guards require_ok`) |
| Whole-File `ast.BoolOp` | `and <-> or` flip sweep across `verify_periodic_table_invariants.py` | **`5/5 = 100.0%` KILLED** (`0` survived) |

---

## 4. Final Verdict

**`PASS`** — Disjoint external review (`vibe` `mistral-large-4-0`: `HIGH 0 · MED 0 · LOW 1`), pinned CI SHA verification (`6bfd6a83...` / `d5f46fe6...`), `3× -I` parity, `360/360 = 100.0%` dual mutation testing, `5/5` AST `BoolOp` flips, and `audit-check PASS` confirm clean ship readiness.
