## Summary

Hardens `results/track-1-flexure/verify.py` against `DATE_ECHO_FORGERY`, `NaN`-swallowing in the debonding-cap check, checker-import/lock shadowing, and Zone-B certificate/JSON/symlink bypasses and raw-traceback crashes, **without modifying the hash-locked checker (`src/flexure440.py`), committed inputs/expected files, or committed certificate (`results/track-1-flexure/certificate.json`)**.

All claims below are **VERIFIED** by finite deterministic tests (`tests/test_verify_zoneb.py` and `make verify`); this PR strengthens replay/certificate integrity only and does not alter `src/flexure440.py` or resolve open checker-physics issues (`#4`, `#8`).

## What Changed

1. **`results/track-1-flexure/verify.py`:**
   - **Hash-before-exec locked checker loading (`load_locked_checker`):** Removes `sys.path.insert` / `import flexure440` and instead reads `src/flexure440.py` as a verified regular non-symlink file, compares its SHA-256 against the track lock **before execution**, and compiles/executes directly from those hashed bytes into a fresh module object (eliminating `src/flexure440/` package shadowing, forged `.pyc` shadowing, and execution of tampered checker files).
   - **Unique `## Checker` section lock (`locked_checker_hash`, `#10` item 6):** Requires an exact count of `1` `^## Checker` section in `tracks/track-1-flexure-example.md` containing an exact count of `1` `sha256:` digest (blocking prepended fake `## Checker` sections as well as duplicate/missing digests).
   - **Closes `DATE_ECHO_FORGERY` & binds `commitment/ROOT` (`#10` item 11):**
     - Validates `saved["date"]` strictly as an ISO-8601 `YYYY-MM-DD` calendar date via `validate_iso_date()` (`\A[0-9]{4}-[0-9]{2}-[0-9]{2}\Z` + `date.fromisoformat`, rejecting `"9999-99-99"`, `"2026-02-30"`, `"20261025"`, `"2026-W43-7"`, trailing newlines, and non-strings).
     - Verifies `commitment/SHA256SUMS` SHA-256 against `commitment/ROOT` and binds the raw `certificate.json` SHA-256 against `commitment/SHA256SUMS` (`committed_cert_hash()`), catching forged valid-ISO dates and tampered `SHA256SUMS` files alike.
     - In `--write` mode, preserves `saved["date"]` **only** when the existing certificate matches the committed `SHA256SUMS`/`ROOT` digest and replays canonically; forged/unverified dates are never echoed and are replaced with `date.today().isoformat()`.
   - **Closes `NaN`-swallowing in `min()` & output validation:** Replaces built-in `min(out["efd_uncapped"], cap)` with `strict_finite_min()`, validates all numeric checker/expected outputs with `strict_finite()`, and wraps `checker_mod.run(inp)` and output extraction in fail-closed `VerificationError` handling (`RESULT: FAIL`, exit code `1`, zero raw tracebacks).
   - **Closes Zone-B certificate/JSON/symlink bypasses & raw crashes (`#10` items 8, 10):**
     - Walks every ancestor component of `os.path.abspath(path)` to reject symlinks at any depth, enforces `S_ISREG` + `MAX_FILE_BYTES`, and compares canonical LF UTF-8 bytes via `hmac.compare_digest(raw_cert, expected_bytes)` (closing `true`->`1`, duplicate keys, `60.0`->`60`, CRLF, symlinks, directories, missing/oversized files).
     - Wraps all JSON/file I/O in fail-closed `read_regular_bytes()` and `parse_strict_json_bytes()` (rejecting duplicate keys, `NaN`/`Infinity`, overflow floats like `1e999`, >100-digit integers, invalid UTF-8, and truncated JSON cleanly without tracebacks).
     - Rejects unknown CLI flags fail-closed, writes strictly LF bytes (`#10` item 8), and allows `--write` to rebuild an unparseable regular certificate while refusing symlinks/directories (`#10` item 10).
2. **`tests/test_verify_zoneb.py` (additive, stdlib-only, zero bare `assert`s):**
   - Auto-discovered by `make verify` (`python3 -m unittest discover -s tests -v`).
   - Covers 3-mode isolated `-I` parity, idempotent `--write`, non-echoing `--write` date policy, `DATE_ECHO_FORGERY` (`"9999-99-99"` and forged `"2099-01-01"`), `commitment/ROOT` tamper rejection, `src/flexure440/` package shadowing, non-execution of tampered `src/flexure440.py`, prepended `## Checker` rejection, `1e999` overflow float rejection, deep ancestor symlink rejection, `NaN` injection into `design_material.efu`, wrapped checker crash handling, and all Zone-B certificate controls.

## Scope & Open-PR Coordination

- Touches **only** `results/track-1-flexure/verify.py` and additive `tests/test_verify_zoneb.py`.
- `src/flexure440.py`, `tracks/*`, `results/track-1-flexure/certificate.json`, `certificates/*`, `commitment/*`, `Makefile`, and `tests/test_track1.py` are untouched (`0` overlapping files with open PRs `#7` and `#17`; `git merge-tree --write-tree RC=0` against `origin/main @ 3f68cccf` and `#17 @ ed620112`; note `#7` has a pre-existing `NOTICE`/`tracks/track-1-flexure-example.md` conflict with `origin/main` unrelated to this PR).

## Reproduction & Verification Receipts

```bash
python3 -I -B results/track-1-flexure/verify.py
python3 -I -O -B results/track-1-flexure/verify.py
python3 -I -B -W error results/track-1-flexure/verify.py
python3 -I -O -B -W error tests/test_verify_zoneb.py
make verify
```

- **3-mode `-I` parity:** `results/track-1-flexure/verify.py` stdout is bit-identical across `-I -B`, `-I -O -B`, and `-I -B -W error` (`sha256: 22d5f4ee3e6f598c8f43b4d321928d935adbb85b9523f5c54fdad6a66f11f0d9`); `tests/test_verify_zoneb.py` passes `4/4` across all 3 modes.
- **`make verify`:** `PASS` (`10/10` unit tests OK, `verify.py` `RESULT: PASS`, `diff`, `certificates/SHA256SUMS`, `commitment/SHA256SUMS`, and `commitment/ROOT` all `OK`).
- **R5 mutation & `BoolOp` isolation (`-I -O -B -W error`):** `aletheia mutate results/track-1-flexure/verify.py --max-mutants 0` -> **`32/32` (`100.0%`, `survived=0`, `truncated=False`) KILLED**; exhaustive AST `BoolOp` sweep -> **`5/5` (`100.0%`) KILLED**.

---

*AI disclosure (per `CONTRIBUTING.md`): Authored with AI assistance (Antigravity agentic workflow with human oversight). Independent review requested prior to merge.*
