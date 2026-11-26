# External & Deterministic Hygiene Audit Report — `AUDIT-SILISENSE-HYGIENE`

- **Audit ID / Queue Item:** `AUDIT-SILISENSE-HYGIENE` (`#4036`)
- **Repository / Branch / Commit:** `publish/silisense-issue3-7-9-hygiene` (`fix/issue-3-7-9-hygiene-and-pins`, `HEAD = cf0165d2b4b87bbf5b7f7621a6f70a515ce675e3`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T18:03:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via **`claude 2.1.332` (`--strict-mcp-config --tools "Read,Grep,Glob" --effort high`)** (`7,636 B`), with every finding cross-checked against `silisense/readme_pins.py`, `README.md`, `Makefile`, `tests/test_readme_receipt_pins_r5.py`, plus live deterministic `3× -I`, `aletheia audit-check`, `37/37` `aletheia mutate`, live companion `--silikernels-root` check, symlink tamper, large-int, and digit-mutation probes (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`3` Changed Files)

| File | SHA-256 |
|---|---|
| `README.md` | `937e61bc6cbc2d7f725b590dc515bd2f2bcb160f82948d74bafd7b3ef557ca81` |
| `silisense/readme_pins.py` | `ef1d893e27a7338c941ee1a8a12e8ba4e67a861f9409a9b616436abc25b3333c` |
| `tests/test_readme_receipt_pins_r5.py` | `9d7ef7e169aee4ba5f155c9e3c144cb2ca7b81081da147a638cb379baafd6fc0` |

---

## 2. Deterministic & Mutation Gate Results

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `tests/run_all.py` produced bit-identical output (`SHA-256 = a8ff0574f9b1f3405738939730e7e3951be78d48487c8d19b3a66b1423dd6bb8`).
- **Tests (`python3 -I -B tests/test_readme_receipt_pins_r5.py`):** `Ran 3 tests in 0.594s — OK`.
- **Self-Check & Companion Live Check:**
  - `silisense/readme_pins.py --json`: `status = PASS`, `pins_checked = 8`, `summary_sha256 = 2ae89d74af0d42a50e7f36bb96f8a129432dfb1caca0533493f78126ecf85da0`.
  - `silisense/readme_pins.py --silikernels-root ... --json` against staged `silikernels` receipts: `status = PASS`, `silikernels_receipts_read = true`, `summary_sha256 = 6709ebd4d49ee248c1e303facc50fc1e2cdde93d03a4c1ed4f0a8255fb32063e`.
- **Hygiene & Safety Scan (`aletheia audit-check`):** `PASS` (`leak_count = 0`, `safety_findings_count = 0`, `r4_scripts_passed = 2`; also `PASS` under `--strict-ancestors` on the publish checkout).
- **Mutation Testing (`aletheia mutate silisense/readme_pins.py --max-mutants 0`):** **`37 / 37` killed** (`100.0%`, `0` survived, `null_mutant = passed`, `truncated = false`).
- **Hand Arithmetic Parity:** `249.3671 -> 249.37`, `26.2082 -> 26.21`, `27.4079 -> 27.41`, `20.5038 -> 20.50`, `21.5184 -> 21.52`, and `249.3671 / 27.4079 -> 9.098` all match `README.md:57-59`.

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (HIGH): Substring-Only Pin Check Allows Silent Digit Appends/Prepends & Cross-Section Swaps
- **Locations:** `silisense/readme_pins.py:265-282`; `tests/test_readme_receipt_pins_r5.py:159-161`
- **Live Reproduction & Mechanics:**
  1. `verify_readme_pins` checks all `14` `required_tokens` using raw substring membership (`tok in readme_text` at `:282`) with zero word/numeric boundary anchors or section binding.
  2. Mutating `README.md` in live probes by prepending/appending digits or swapping V2/V3 rounded metrics returned **`status = PASS`** on every probe:
     - `'= 27.4079'` -> `'= 27.40791'` -> **`PASS`**
     - `'249.37 us/tok'` -> `'1249.37 us/tok'` -> **`PASS`**
     - `'9.098×'` -> `'19.098×'` -> **`PASS`**
     - Swapping `'26.21 us/tok'` and `'20.50 us/tok'` between V2 and V3 bullets -> **`PASS`**
  3. `test_readme_receipt_pins_r5.py:159` only tests a fixed-length digit substitution (`27.4079` -> `27.4080`), leaving digit insertions and prefix swaps untested.

### Finding 2 (MED): `--silikernels-root` Does Not Verify Commit `b3712675` or Parent Dir Symlinks, & Mock Fixtures Mirror Constants
- **Locations:** `silisense/readme_pins.py:88, :165-219`; `tests/test_readme_receipt_pins_r5.py:26-64, :184-188`
- **Details:**
  1. `load_silikernels_receipt_pins` (`:165-203`) verifies `mlos_zone_b_*.json` `receipt_sha256` equality as a string (`:185-188`) without recomputing Zone-B digests or verifying that `--silikernels-root` is at `PINNED_SILIKERNELS_COMMIT` (`b37126752e948a2dbf5d6275d52c2a5200ec65db`).
  2. `_read_regular_file_bytes_nofollow` (`:88`) applies `O_NOFOLLOW` only to the leaf filename, so a symlinked `--silikernels-root` or `receipts/` parent directory is followed silently; `test_readme_receipt_pins_r5.py:240` comments "on both receipt and README" but tests only README symlinks.
  3. Because the mock fixture in `_write_mock_silikernels_receipts` (`:26-64`) copies the same constants as `PINNED_RECEIPT_VALUES`, `--silikernels-root` failure on real schema mismatches / non-decimal strings (`ERR_RECEIPT_FIELD`, `ERR_RECEIPT_SHA`, missing single file) is under-exercised.

### Finding 3 (MED): Uncaught Exceptions Bypass Structured `{"status": "ERROR"}` / Exit Code `2`
- **Locations:** `silisense/readme_pins.py:88-103, :118, :130, :322-324`
- **Live Reproduction & Mechanics:**
  1. Passing `'1' * 4400` to `decimal_str_to_q` (`:130`) raises an uncaught raw `ValueError` (`Exceeds the limit (4300 digits) for integer string conversion` — reproduced live) instead of `SiliSenseError` (note: CLI JSON receipt parsing catches `ValueError` at `:118`, leaving `4400`-digit `pins=` calls unguarded).
  2. `os.fstat` / `fh.read` errors (`OSError` at `:96, :99`) occur outside the `os.open` `try/except OSError` block (`:89-94`), escaping `main()`'s `except SiliSenseError` handler (`:322`) as raw tracebacks (`RC=1`).
  3. `_read_regular_file_bytes_nofollow` (`:88-97`) opens device nodes before `stat.S_ISREG` runs and falls back to `0` if `os.O_NOFOLLOW` is absent (`getattr(os, "O_NOFOLLOW", 0)`).

### Finding 4 (LOW): Narrow Energy Blocklist, `249.32/27.4079` Rounding Note, & `Makefile` Coverage
- **Locations:** `silisense/readme_pins.py:67-70, :244`; `README.md:58`; `Makefile:26-27`
- **Details:**
  1. `_FORBIDDEN_README_ENERGY_RE` (`:67-70`) matches only `mJ/tok`, `mJ·ms/tok`, `90/141 W`, and 8 hardcoded numbers; live checks confirmed `'90 watts'`, `'95 W'`, `'mW'`, `'J/tok'`, and `'millijoules'` all return `False`.
  2. `README.md:58` notes `speedup_vs_v1_249_32us = 9.0967` divides `249.32 us/tok`, whereas exact `249.32 / 27.4079` rounds at 4 dp to `9.0966` (verified live — the receipt figure reflects the unrounded E2E denominator, permitted by `:244`'s `1e-4` tolerance).
  3. `Makefile:26-27` (`audit-hygiene`) runs `tests/test_repo_hygiene_r5.py` without invoking `silisense/readme_pins.py` or `tests/test_readme_receipt_pins_r5.py`.
