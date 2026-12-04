# Blinded External Security Audit Report (R1): `EXP-GVISOR-NOFOLLOW-HARDEN`

- **Target Scope:** `$HOME/Projects/expedition/studies/gvisor_oracle_harden/` (`2` files, `1,153` lines) + `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/` (`4` patched `aletheia/` modules + `4` patched `tests/` suites, `9,930` lines; **`10` files, `11,083` total lines**).
- **Audit Round:** `R1` (Independent Blinded Cross-Architecture External Security Audit, `SOP-11` / `H4` `0` Claude, CPU-only / `0` local GPU usage / `0` edits to target source files)
- **Timestamp (UTC):** `2026-12-03T21:55Z`
- **Audit Verdict:** **`PASS`** (**`P0 = 0 | P1 = 0 | P2 = 6`** — `4` external reviewer `P2` findings verified against exact line ranges + `2` router hardening `P2` findings)

---

## 1. External Reviewer Provenance & Snapshot Isolation

- **External CLI / Model:** **`vibe`** (`v3.1.4`, `$HOME/.local/bin/vibe`, `$0.00` credits, `0` Claude per `H4`) running **`mistral-large-4-0`** with `--thinking low --read-only` (`--enabled-tools read_file --trust --auto-approve --output json --max-turns 48 --time-limit 360` via `ext_worker_run.py`).
- **Invocation & Telemetry:**
  `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360 --cwd $HOME/.cache/aletheia-snaps/gvisor_harden_r1_audit/r1 --prompt $HOME/.cache/aletheia-snaps/gvisor_harden_r1_audit/PROMPT_R1.md --log $HOME/.cache/aletheia-snaps/gvisor_harden_r1_audit/EXT_R1.log`
  - **Outcome:** `rc=0`, `elapsed=98.3s`, `327,510 B` log (`9` messages / `8` assistant turns, `29` `file_system.read_file` tool calls, `0` tool errors, `0` bash/write calls), `homing=ORBITING p_fail=0.27 score=+0.46 (1.2ms)`.
  - **External Verdict:** **`VERDICT: PASS`**, **`COUNTS: P0=0 | P1=0 | P2=4`**.
- **Prompt Blindness:** `PROMPT_R1.md` (`59` lines, `8,739 B`, `sha256:da6b9ae56bf72c1e02f84b313584ffb06a5cc7273b553b179d782a5d099d453a`) verified `BLINDNESS_CLEAN=1` (`0` model/vendor/tier/CLI/internal-worker names, `0` host paths) and `aletheia audit-check --safety-scan --include-host-hygiene` **`PASS` (`0` findings)**.
- **Snapshot Isolation & Cleanup:** Executed over isolated read-only snapshot `$HOME/.cache/aletheia-snaps/gvisor_harden_r1_audit/r1/` (`chmod -R a-w`, `10` files, `PRE_RO_SNAP_PARITY_RC=0`, `POST_RO_SNAP_PARITY_RC=0`). Raw external critique archived verbatim at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_GVISOR_HARDEN_R1.md` (`42` lines, `5,258 B`, `sha256:39e827601468b946f2991935daa91dfa03fe6f83f475365ef14f59211c2fb356`, `audit-check --safety-scan --include-host-hygiene` **`PASS` `0` findings**). Snapshot directory and parent deleted post-verdict (**`SNAP_GONE=1`**, `studies/gvisor_oracle_harden/` **`PYCACHE=0`**).

---

## 2. Audited Target SHA-256 Manifest (`10` Files, `11,083` Lines)

| File | Lines | SHA-256 |
|---|---:|---|
| `$HOME/Projects/expedition/studies/gvisor_oracle_harden/oracle_lock_fs.py` | 517 | `e3450d6bfe7b72235e5e969d0c05a2c9a59e1e4947f842dd6e7388e2643d068d` |
| `$HOME/Projects/expedition/studies/gvisor_oracle_harden/test_oracle_lock_fs.py` | 636 | `d4391425c1b69470788ab31afb58a704d19d520ac79b0b321505b09b08216d2c` |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/zone_b_fuzzer.py` | 1,563 | `772742760c579914468d539b76de78631d9f6efeb4b37d3985fbce78f164f79a` |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/claim_witness.py` | 1,522 | `4f3645fc85521388aa918d176bbaed2136771f055bd324ddf4a9a44e8eaf5d20` |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/flow_audit.py` | 956 | `fa5ee56a8120245f28cfce2e389f8028e0ae73695a2ce80f4df10155dba8da86` |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/magnetic_field_v21.py` | 1,110 | `3ced0c9e83607a7be7b15b15403acd5db0bc1f806e89c798642c22f59f0521b2` |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/tests/test_v21_zone_b_fuzzer.py` | 1,684 | `945e156eca9bd9ed9198cc4758f33a4aef544e935440e907d5ad77c45caf` |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/tests/test_v21_claim_witness.py` | 1,442 | `ce2200a61920f76c96176d0c2dbd3857434255218832b733b07e46ac6eaaf6a8` |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/tests/test_continual_toroid_flow_r5.py` | 712 | `3928452ee2d93174831a603414fe06e3b6914d95fd860455f7a73287e164228b` |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/tests/test_v21_magnetic_field.py` | 941 | `795efb67799941346fbe2e985899c66e2f4dada0d99a079cb297859293e41362` |

Note: `$HOME/Projects/expedition/scratch/GVISOR_HARDEN_RECEIPT.md` SHA-256 entries for `oracle_lock_fs.py`, `test_oracle_lock_fs.py`, and all `4` `aletheia/*.py` modules match disk bytes identically (`6/6`).

---

## 3. Independent Deterministic Host Verification Receipts (CPU-Only)

All deterministic checks executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` under `$HOME/.venvs/aletheia-gpu/bin/python3` and `$HOME/.venvs/aletheia-gpu/bin/pytest`:

| Check | Scope / Command | Observed Result |
|---|---|---|
| **Study `3x -I -B` (`studies/gvisor_oracle_harden/`)** | `PYTHONPATH=... python3 {-I -B, -I -O -B, -I -B -W error} test_oracle_lock_fs.py` | **`3/3` PASS (`rc=0`, `5/5` tests)**; stdout JSON bit-identical across all 3 modes (`sha256:dffa79eccf3afbe1fd5dee2b6df86e16f7c68fb6a1671b5ea3c496954a47d42a`, `{"errors": 0, "failures": 0, "passed": true, "schema": "gvisor_oracle_harden_r5.v1", "tests_run": 5}`) |
| **Study `pytest`** | `pytest -p no:cacheprovider -q test_oracle_lock_fs.py` | **`5 passed in 0.04s`** |
| **Mutation Testing (`aletheia mutate`)** | `python3 -B -m aletheia mutate oracle_lock_fs.py --work-root ... --test-cmd "$PY -I -B test_oracle_lock_fs.py" --workers 4 --max-mutants 0` | **`74/74` killed (`100.0%`, `0` survived, `null_mutant="passed"`, `truncated=False`)** |
| **Study Hygiene (`aletheia audit-check`)** | `python3 -B -m aletheia audit-check studies/gvisor_oracle_harden --safety-scan --include-host-hygiene --strict-ancestors --scripts test_oracle_lock_fs.py` | **`PASS` (`0` findings)**: `files=2`, `r4_scripts=1/1`, `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`, `safety_findings=0`, `ancestor_findings=0` |
| **Patched `aletheia` Test Suites (`3x -I -B`)** | `PYTHONPATH=... python3 {-I -B, -I -O -B, -I -B -W error}` across `test_v21_zone_b_fuzzer.py`, `test_v21_claim_witness.py`, `test_continual_toroid_flow_r5.py`, `test_v21_magnetic_field.py` | **`12/12` runs `rc=0` PASS** (stderr SHA varies only on `unittest` wall-clock `in X.XXXs` timing) |
| **Patched `aletheia` Test Suites (`pytest`)** | `pytest -p no:cacheprovider -q` on the `4` patched test suites | **`47 passed in 8.24s`** |
| **`aletheia` Modules `--self-test --json` (`3x -I -B`)** | `{-I -B, -I -O -B, -I -B -W error}` on `zone_b_fuzzer.py`, `claim_witness.py`, `flow_audit.py`, `magnetic_field_v21.py` | **`4/4` bit-identical (`rc=0`)**: `zone_b_fuzzer` `7c9519c0...`, `claim_witness` `bbfef838...`, `flow_audit` `e707c02a...`, `magnetic_field_v21` `e627278e...` |
| **`aletheia` Per-File `audit-check`** | `python3 -B -m aletheia audit-check <file> --safety-scan --include-host-hygiene` across all `8` patched `aletheia/` + `tests/` files | **`8/8 PASS` (`0` findings)** |

---

## 4. Security Cross-Module Parity & Verified Findings (`P0 = 0 | P1 = 0 | P2 = 6`)

### Cross-Module Parity Matrix (Verified by External Audit + Targeted Router Inspection)

| Hardening Property | `oracle_lock_fs.py` | `zone_b_fuzzer.py` | `claim_witness.py` | `flow_audit.py` | `magnetic_field_v21.py` |
|---|---|---|---|---|---|
| Pre-open `os.lstat(dir_fd=...)` (`not S_ISLNK`, `S_ISDIR`/`S_ISREG`) | Yes (`L105-114`, `L320-329`) | Yes (`L254-266`, `L400-408`) | Yes (`L324-336`, `L447-455`) | Yes (`L152-162`, `L244-251`) | Yes (`L329-341`, `L452-460`) |
| `O_NOFOLLOW` `openat` (ancestor dirs + regular leaf w/ `O_NONBLOCK`) | Yes (`L116-124`, `L333-341`) | Yes (`L267-277`, `L410-416`) | Yes (`L337-347`, `L457-463`) | Yes (`L145,164`, `L253-259`) | Yes (`L342-352`, `L462-468`) |
| Post-open `os.fstat(fd)` `(st_dev, st_ino)` + mode parity | Yes (`L88-95,127-134,343-347`) | Yes (`L279-286,418-422`) | Yes (`L349-356,465-469`) | Yes (`L173-180,260-263`) | Yes (`L354-361,470-474`) |
| Post-read `os.fstat(fd)` drift check | Yes (`L382-389`) | No (`P2-1`) | No (`P2-1`) | No (`P2-1`) | No (`P2-1`) |
| `$PWD` symlink ancestor check (relative paths) | Full walk (`L141-160`) | Full walk (`L293-317`) | Full walk (`L363-383`) | `stat` identity + `getcwd()` walk (`P2-3`) | Full walk (`L368-388`) |
| `dir_fd` / `fd` cleanup on exception paths | Clean | Clean | Clean | Clean (`read`/`fstat` untyped, `P2-2`) | Clean |
| Atomic write hardening (`O_EXCL\|O_NOFOLLOW`, `fsync`, `replace`, dir `fsync`) | Full (`L418-490`, `P2-5`) | Full (`L1444-1500`, `P2-5`) | Read-only N/A | Read-only N/A | Read-only N/A |

### `[P0]` Critical — `none`

Zero gVisor `O_DIRECTORY | O_NOFOLLOW` symlink-traversal bypasses, zero ancestor/leaf symlink escapes, zero `openat` `dir_fd`/`fd` leaks on error paths, zero FIFO/special-file hangs or escapes, and zero root-containment bypasses.

### `[P1]` Significant — `none`

Zero active TOCTOU vulnerabilities defeating `(st_dev, st_ino)` + `lstat`/`O_NOFOLLOW`/`fstat` protection, zero unhandled special-file crashes in primary read paths, and zero missing gVisor regression coverage across the `5` test suites.

### `[P2]` Minor / Non-Blocking Hardening (`6` Verified Observations)

1. **`P2-1` (External `P2-1` — Missing Post-Read `os.fstat(fd)` Identity Check in `aletheia` Readers):**
   - **Location:** `aletheia/zone_b_fuzzer.py:423-436` (`_read_regular_bytes_atomic`), `aletheia/claim_witness.py:470-483` (`read_strict_utf8_file`), `aletheia/flow_audit.py:264-273` (`_read_regular_text_safe`), `aletheia/magnetic_field_v21.py:475-488` (`_read_strict_utf8_file`).
   - **Evidence & Nuance:** `studies/gvisor_oracle_harden/oracle_lock_fs.py:382-389` re-runs `st_post = os.fstat(fd)` after the read loop (`FILE_IDENTITY_DRIFT`), whereas the four `aletheia/` modules return directly after the read loop. Note that on Linux/POSIX, replacing a directory entry (`renameat2`) does not alter `(st_dev, st_ino)` of an already-open `fd` (pre-open `lstat` + post-open `fstat` already catch the directory/symlink swap, and bounded stream caps prevent unbounded reads); checking `st_post` (`st_dev`, `st_ino`, `st_size == total`, `st_mtime_ns`) would also catch in-place truncation/append mid-read.
   - **Fix:** Add a post-loop `os.fstat(fd)` check matching `oracle_lock_fs.py:382-389` (optionally also checking `st_size == total`).

2. **`P2-2` (External `P2-2` — Untyped `OSError` on `os.read(fd)` / `os.fstat(fd)` in `flow_audit.py`):**
   - **Location:** `aletheia/flow_audit.py:260,267` (`_read_regular_text_safe`; external review cited `:287-291`).
   - **Evidence:** Unlike `oracle_lock_fs.py:373-376`, `zone_b_fuzzer.py:426-429`, `claim_witness.py:473-476`, and `magnetic_field_v21.py:478-481`, `flow_audit.py:267` calls `os.read(fd, _READ_CHUNK_BYTES)` without `try/except OSError`. Empirically confirmed via mocked `os.read` `OSError(EIO)` raising raw `OSError` instead of `AletheiaError("FILE_READ_ERROR", ...)` (which bypasses `_try_optional_file` at `L456-462`, though `finally` still closes `fd` and `dfd` cleanly).
   - **Fix:** Wrap `os.fstat(fd)` and `os.read(fd, ...)` in `try/except OSError` raising `AletheiaError("FILE_READ_ERROR", ...)`.

3. **`P2-3` (External `P2-3` — Conditional `$PWD` Walk in `flow_audit.py`):**
   - **Location:** `aletheia/flow_audit.py:190-216` (`_verify_logical_pwd_no_symlinks`, `_split_clean_parts`; external review cited `:207-216`).
   - **Evidence:** `_verify_logical_pwd_no_symlinks` walks `$PWD` only when `(st_pwd.st_dev, st_pwd.st_ino) == (st_cwd.st_dev, st_cwd.st_ino)` and silently returns when `$PWD` points elsewhere or `os.stat` fails. Empirically confirmed: setting `$PWD` to a symlink pointing to a different directory is allowed by `flow_audit._open_verified_dir(Path("."))`, whereas `oracle_lock_fs.py`, `zone_b_fuzzer.py`, `claim_witness.py`, and `magnetic_field_v21.py` reject it with `SYMLINK_ANCESTOR_FORBIDDEN`. Mitigated because `_split_clean_parts` resolves relative paths against `os.getcwd()` and walks all segments from `/` via `_open_dir_chain` (`test_continual_toroid_flow_r5.py:525-536`). Also note `os.stat(pwd)` at `L195` does not catch `ValueError`/`UnicodeEncodeError` under surrogate-escaped non-UTF-8 locales.
   - **Fix:** Validate `$PWD` for UTF-8/NUL and walk `$PWD` unconditionally whenever `$PWD` is absolute (matching `_check_pwd_no_symlinks` in the other 4 modules).

4. **`P2-4` (External `P2-4` — Unhardened Scratch I/O in `zone_b_fuzzer.py` Attack Corpus Materialization):**
   - **Location:** `aletheia/zone_b_fuzzer.py:706,786-788` (`build_cli_attack_cases`), plus `L1303` (`build_self_certification_payload`) and `aletheia/flow_audit.py:798-844` (`run_self_test`).
   - **Evidence:** Uses `Path.write_bytes` / `mkdir` after `require_no_symlink_path(work_dir)` (`L694`) to materialize ephemeral fuzzer test files inside scratch `TemporaryDirectory` paths. Confined to temporary test/fuzz fixtures and non-blocking.
   - **Fix:** Optional — route regular-file writes in `build_cli_attack_cases` through `_atomic_write_bytes_0600`.

5. **`P2-5` (Router Hardening — Untyped Write `OSError` in Atomic Writers & `zone_b_fuzzer` Zero-Byte Write Guard):**
   - **Location:** `studies/gvisor_oracle_harden/oracle_lock_fs.py:471-480` (`atomic_write_bytes_hardened`) and `aletheia/zone_b_fuzzer.py:1469,1481-1493` (`_atomic_write_bytes_0600`).
   - **Evidence:** Neither atomic writer wraps `os.write`, `os.fsync`, or `os.replace` in `try/except OSError`; empirically confirmed on `oracle_lock_fs.py` where mocked `os.write(ENOSPC)` and `os.replace(EIO)` raise raw `OSError` instead of `OracleLockFSError("FILE_WRITE_ERROR", ...)` (cleanup in `finally` still unlinks `.tmp` and closes `fd`/`dfd` with `0` leaks). Additionally, `zone_b_fuzzer.py:1469,1484-1485` omits `os.O_CLOEXEC` (while passing `O_NONBLOCK` on temp file open) and lacks a `n <= 0` zero-byte write guard (`SHORT_WRITE`, present in `oracle_lock_fs.py:473`).
   - **Fix:** Wrap write/fsync/replace calls in typed `FILE_WRITE_ERROR` handlers; add `os.O_CLOEXEC` and `if n <= 0: raise ZoneBFuzzError("SHORT_WRITE", ...)` in `_atomic_write_bytes_0600`.

6. **`P2-6` (Router Hardening — Trailing-Slash `Path` Leaf Normalization & `..` Segment Parity):**
   - **Location:** `studies/gvisor_oracle_harden/oracle_lock_fs.py:54-71`, `aletheia/zone_b_fuzzer.py:360-363`, `aletheia/claim_witness.py:420-423`, `aletheia/flow_audit.py:217-223`, `aletheia/magnetic_field_v21.py:426-429`.
   - **Evidence:** Because `pathlib.Path("reg.txt/")` strips trailing slashes in `.parts`, all `5` modules accept a trailing slash on a regular file path (`str(reg) + "/"` in `oracle_lock_fs` and `Path(str(reg) + "/")` in all `4` `aletheia/` modules empirically succeeded). Separately, `zone_b_fuzzer.py:361`, `claim_witness.py:421`, and `magnetic_field_v21.py:427` reject `parts[-1] == ".."` rather than rejecting intermediate `..` upfront like `oracle_lock_fs.py:67` (`DOTDOT_FORBIDDEN`) and `flow_audit.py:221` (`PARENT_TRAVERSAL_FORBIDDEN`) (non-escaping because every stepped segment undergoes `lstat + O_NOFOLLOW + fstat`).
   - **Fix:** Reject `raw_s.endswith("/")` (when `raw_s != "/"`) in regular-file openers if POSIX directory-suffix semantics are desired, and reject any `".."` component across all `5` modules consistently.

---

## 5. Final Sign-Off Decision

- **Verdict:** **`PASS`** (**`P0 = 0 | P1 = 0 | P2 = 6`**)
- **Summary:** Blinded external `vibe` (`mistral-large-4-0`, `$0` credits, `0` Claude, `98.3s`, `29` RO `read_file` calls) and independent host verification (`5/5` study tests `3x -I -B` bit-identical, `47/47` `aletheia` tests `3x -I -B` + `4/4` `--self-test --json` bit-identical, `74/74` `100.0%` `aletheia mutate`, `9/9` `aletheia audit-check` `0` findings, `POST_RO_SNAP_PARITY_RC=0`, `SNAP_GONE=1`, `PYCACHE=0`) confirm `EXP-GVISOR-NOFOLLOW-HARDEN` closes the gVisor `O_DIRECTORY | O_NOFOLLOW` bypass without regressions, fd leaks, or TOCTOU escapes.
