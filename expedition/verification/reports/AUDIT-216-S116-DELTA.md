# External Pre-PR Delta Audit — `Foundation-0/aletheia` Track S116 (`feat/evidence-track-s116-holosphere-cellop @ a8c82d56`)

- **Audit Scope & Role:** SOP-11 read-only external delta verification following [`AUDIT-216-S116-EXT.md`](AUDIT-216-S116-EXT.md) (`d34759a8` -> `a8c82d56`, verifying `B1(a)` + `B1(b)` + `B2` closure).
- **Repository & Commit:** `Foundation-0/aletheia` (`isPrivate: false`, no push performed)
  - Branch / Commit: `feat/evidence-track-s116-holosphere-cellop @ a8c82d56d76e94b32768cd2b07d9890b98241b23` (`+1` DCO commit off `origin/main @ 00e83534d0f9ad25dc411295d515ce0b58934237`, `28` additive files)
  - Merge-tree & Cleanliness: `git merge-tree --write-tree origin/main HEAD -> RC=0` (`1ebfc0a9...`), DCO `Signed-off-by` exact match, `28/28` `PRE == POST SHA-256 OK`, `DIRTY_COUNT=0`, `0` `__pycache__`/`.pyc` files on disk, `0` bare asserts across all `4` `.py` files.
- **External & Local Provenance (SOP-11 Zero-Model-Pollution Prompts):**
  - External Forensic Reviewer: `claude 2.1.332` (`--strict-mcp-config --tools Read,Grep,Glob,Bash --permission-mode dontAsk --effort medium`, `timeout 300`, `RC=0`, `4,626 B` -> **`NEEDS_FIX`** `Medium` + `2 Low`)
  - Local Verification Harness (`@council-router`): `tests/run_all.py` **`188/188 OK ×3 -I`** (`DEVOPENS=0 ×3`), `aletheia audit-check --lean-audit` (`28` files, `4/4` R4, `1` Lean), **`92/92 = 100.0%`** `aletheia mutate --guards require_ok --workers 8`, `env -i HOME=/nonexistent` elan-proxy (`RC=0` & `6/6 OK`), absent-Lean (`OK (skipped=2)`), all `8/8` `_verify_ptxas` bool/float probes, re-signed Zone-B swap attack (`RC=2`), and direct `PYC_MANIFEST_ROWS` inspection.
- **Locked Verdict:** **`NEEDS_FIX`** (Prior `B1(a)`/`B1(b)`/`B2` closures are ALL GREEN; hold PR strictly to delete `4` accidental `__pycache__/*.pyc` rows from `REPORT_S116_CELLOP_EVAL.md:137-138, 141-142` and regenerate `s116_cellop_certificate.json`).

---

## 1. Prior `B1`–`B2` & Full-Repo Gate Verification (`a8c82d56`)

- **`B1(a)` Closed (`env -i HOME=/nonexistent` Elan Proxy):** Live `env -i PATH="$HOME/.elan/bin:/usr/bin:/bin" HOME=/nonexistent LEAN_PATH=/tmp/poison ELAN_TOOLCHAIN=poison python3 -I -B` on `lean/verify_cellop_lean.py --verify-lean` -> **`RC=0`** (`CELLOP_LEAN_OK theorems=5 sha256=78c8e3ba... bent4_const_warps=0/2048`), and `lean/test_cellop_lean_r5.py` -> **`6/6 OK` (`0` skips)** across all `3` `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`). Missing/non-ELF/truncated-ELF/non-exec/dir/`false`/`true` `ALETHEIA_LEAN_BIN` values all return `RC=2` with typed errors (`LEAN_EXEC_ERROR` / `LEAN_VERSION_MISMATCH`).
- **`B1(b)` Closed (Absent-Lean CI Portability):** `env -i PATH=/usr/bin:/bin HOME=/nonexistent python3 -I -B lean/test_cellop_lean_r5.py` -> **`Ran 6 tests ... OK (skipped=2)` (`RC=0`)**, while `verify_cellop_lean.py --verify-lean` fails closed `RC=2` (`[LEAN_BINARY_UNAVAILABLE]`).
- **`B2` Closed (`_verify_ptxas` Typed Integer Validation):** All `8/8` boolean/float probes (`kernel_count=False`, `spill_loads_bytes=False`, `spill_stores_bytes=False`, `stack_frame_bytes=False`, `registers=True`, `registers=75.0`, `IMMA.16832=True`, `HMMA.16816=False`) raise typed `S116AuditError(BAD_INT)` directly in `build_certificate()`.
- **Full Repo Suite, Mutation & Tamper Probes:** `tests/run_all.py` **`188/188 OK` + `13/13` mutate ×3 `-I`** (`DEVOPENS=0 ×3`); `aletheia audit-check --lean-audit` **`PASS`** (`28` files, `4/4` R4, `1` Lean, `leak=0`, `safety=0`); **`aletheia mutate s116_cellop_audit.py --guards require_ok` `92/92 = 100.0%`** (`survived=0`, `truncated=False`); re-signed Zone-B swap fails `RC=2` (`[RECEIPT_RESULT_BIND]`); `cert_sha256 = b9efcf06096f7463fbc015f8ddf511e6e3247eb2d0c67af2304a0c53bc31000a` matches `s116_cellop_certificate.json` across `-I -B` / `-I -O -B` / `-I -B -W error`.

---

## 2. Surfaced Blocker (`B1` Medium + `N1`/`N2` Low)

1. **`B1` (`MEDIUM`, blocker) — `REPORT_S116_CELLOP_EVAL.md:137-138, 141-142` lists `4` non-existent `__pycache__/*.pyc` files in §6 Manifest:**
   - Verified directly in `REPORT_S116_CELLOP_EVAL.md` lines `137`, `138`, `141`, and `142`:
     - `__pycache__/s116_cellop_audit.cpython-314.pyc`
     - `__pycache__/test_s116_cellop_audit_r5.cpython-314.pyc`
     - `lean/__pycache__/test_cellop_lean_r5.cpython-314.pyc`
     - `lean/__pycache__/verify_cellop_lean.cpython-314.pyc`
   - None of these `4` bytecode files are committed (`28` files committed vs `30` non-self rows in §6), contradicting `README.md:24` ("All shipped files are pure text ... Complete manifest") and `.pyc` exclusion rules.
   - **Fix:** Remove lines `137-138` and `141-142` (build §6 strictly from `git ls-files`), run `python3 -I -B s116_cellop_audit.py --write` to update `report_sha256` & `cert_sha256` cleanly with `PYTHONDONTWRITEBYTECODE=1`, and keep `0` `.pyc` artifacts.
2. **`N1` / `N2` (`LOW`, recommended while editing):**
   - Check in `_check_directory_hygiene` / `REPORT` binding that §6 manifest contains zero `__pycache__`/`.pyc` entries (and all listed paths match committed files), and catch `subprocess.TimeoutExpired` alongside `OSError` at `lean/verify_cellop_lean.py:286, 320, 330` so hanging `ALETHEIA_LEAN_BIN` raises typed `CellOpLeanError`.
