# External & Adversarial Security Audit — `Foundation-0/aletheion#16`

- **Target Repository:** `Foundation-0/aletheion` (`isPrivate == false`, PR `#16` / branch `fix/issue-16-path-guards`)
- **Commit Reviewed:** `76f2a974f1281195f6be5cb3496a8db81158bb94`
- **External Provenance:** Dual external security/pure-Q reviews (`claude 2.1.332` `sonnet`, `vibe 3.1.4` `deepseek-v4-1-flash-1017`) + deterministic `/dev/shm` verification + live Python `-I` reproducers
- **Verdict:** **`NEEDS-FIX`**

---

## 1. 4-File Delta SHA-256 Manifest

| File | Lines | SHA-256 |
|---|---:|---|
| `bin/aletheion_hysteresis_governor.py` | 581 | `f11a39cdf1cceea2426f407a8aa2491b7b7e203333787f5bf0b8cd2252122f00` |
| `bin/hyperspheric-hud.py` | 718 | `bebbd53661f0d9ec45ef512054b35be076176b3853db2592acaa33aacc4ccfe2` |
| `bin/aletheion_exoskeleton_plugins.py` | 576 | `167899ff2b60ab4941ac6247feedf28d9b3d193f1ab95739b98090ae122bb89b` |
| `tests/test_hyperspheric_exoskeleton_r5.py` | 1317 | `41e025cec19bd36c086e81b7c599429d3a955cb917030c5fb9708915125763c0` |

---

## 2. Deterministic Baseline Gates (`PASS`)

- **Mergeability:** `git merge-tree --write-tree HEAD origin/main` exits `RC=0`.
- **Isolated `3× -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `bin/aletheion_hysteresis_governor.py --standalone`: identical SHA-256 `9440dda153cc30c3b78d97800946ff9ca7b58be8b29b0a8cb4c7c53057fbd454` (`×3`).
  - `bin/hyperspheric-hud.py --json`: identical SHA-256 `7889114f73e8b9925c016f379ae4b2f1c6b6c8dc9897793f4d7d5be2a11a3228` (`×3`).
  - `bin/aletheion_exoskeleton_plugins.py --json`: identical SHA-256 `917bfefaf4d532f08bc5b173ecdde4eb1133f176d6bda0b1b5df580197ca5753` (`×3`).
  - `tests/test_hyperspheric_exoskeleton_r5.py`: **`7 / 7 OK`** (`0.767s–0.787s`, `×3`).
- **Mutation & `BoolOp` Coverage:**
  - `aletheia mutate` (`bin/aletheion_hysteresis_governor.py`): **`59 / 59 = 100.0%`** killed (`0` survived).
  - Whole-file `ast.BoolOp` (`and`/`or`) inversion: **`22 / 22 = 100.0%`** killed (`bin/aletheion_hysteresis_governor.py`) and **`25 / 25 = 100.0%`** killed (`bin/aletheion_exoskeleton_plugins.py`).
- **Scoped Audit-Check:** `aletheia audit-check` on `tests/test_hyperspheric_exoskeleton_r5.py` returned `status=PASS` (`leak_count=0`, `bare_assert_count=0`, `r4_scripts_passed=1`); running on `bin/` passed all 3 PR scripts (`r4_scripts_passed=3`, `leak_count=0`, `bare_assert_count=0`) with 1 pre-existing finding outside the diff (`bin/restore-and-verify.sh:141` `find_delete`) and `ancestor_permission_findings_count=1` on the local checkout parent directory.

---

## 3. Blocking Findings (Live-Reproduced)

1. **`HIGH` — Leading `//` Bypasses `_is_forbidden_system_path` Across All 3 Modules:**
   - **Locations:** `bin/aletheion_hysteresis_governor.py:482-497`, `bin/hyperspheric-hud.py:251-265`, `bin/aletheion_exoskeleton_plugins.py:522-536`.
   - **Cause:** `os.path.abspath(raw)` (`posixpath.normpath`) intentionally preserves an initial two-slash `//` prefix per POSIX, while Linux resolves `//etc/passwd` identically to `/etc/passwd`. `_is_forbidden_system_path('//etc/passwd')` checks equality/prefix against `/etc` and returns `False`.
   - **Live Reproduction:** Calling `_check_safe_path(Path('//etc/passwd'), 'test_lbl')` in all three modules returned `PosixPath('//etc/passwd')` instead of raising `UNSAFE_PATH`.
   - **Fix:** Normalize with `os.path.realpath` and/or explicitly reject `raw.startswith('//')` before checking `_FORBIDDEN_SYS_PREFIXES`.

2. **`HIGH` — `os.open(..., O_RDONLY | O_NOFOLLOW)` Without `O_NONBLOCK` Deadlocks on FIFOs Across All 3 Modules:**
   - **Locations:** `bin/aletheion_hysteresis_governor.py:504`, `bin/hyperspheric-hud.py` (`_read_text_safe` and `inspect_rag_sqlite_hook`), `bin/aletheion_exoskeleton_plugins.py:543`.
   - **Cause:** Opening a FIFO with blocking `O_RDONLY | O_NOFOLLOW` suspends indefinitely waiting for a writer before `os.fstat(fd)` / `stat.S_ISREG(st.st_mode)` can reject it.
   - **Live Reproduction:** Passing a `/tmp` FIFO path to `gov._read_text_safe(fifo, 'lbl')`, `hud._read_text_safe(fifo, 'lbl', 'CODE')`, and `plg._load_json(fifo)` timed out (`subprocess.TimeoutExpired > 1.0s`) on all three modules.
   - **Fix:** Open with `os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK` (plus `os.O_CLOEXEC` / `os.O_NOCTTY` where applicable), validate `stat.S_ISREG(os.fstat(fd).st_mode)` and file size, then clear `O_NONBLOCK` via `os.set_blocking(fd, True)` if reading blocking streams.

3. **`HIGH` — SQLite URI Injection (`?`/`#`) & Open-Close-Connect TOCTOU in `inspect_rag_sqlite_hook`:**
   - **Location:** `bin/hyperspheric-hud.py` (`inspect_rag_sqlite_hook`).
   - **Cause:** `safe_db` is opened with `O_NOFOLLOW`, `fstat`-checked, and immediately **closed** before `sqlite3.connect(f"file:{safe_db}?mode=ro", uri=True)` re-opens the path without URL percent-encoding `?`, `#`, or `%`.
   - **Live Reproduction:** Calling `hud.inspect_rag_sqlite_hook(Path('/tmp/.../x?mode=rwc#'))` with an existing dummy file `x?mode=rwc#` caused SQLite URI parsing of `file:.../x?mode=rwc#?mode=ro` to treat `?mode=ro` as the URI fragment and **create a new SQLite file `x` on disk**.
   - **Fix:** Encode path components via `urllib.parse.quote` / `Path.as_uri()` with `?mode=ro`, verify `st_dev`/`st_ino` identity or copy validated fd bytes to a private temp file (with `PRAGMA query_only=ON`), and reject `?`/`#`/`%` in SQLite DB paths.

4. **`MED` — `_write_text_safe` Applies `O_TRUNC` Before `fstat` / `S_ISREG`:**
   - **Location:** `bin/aletheion_hysteresis_governor.py:524-526`.
   - **Cause:** `os.open(str(safe), os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW, 0o644)` truncates existing target data before `os.fstat(fd)` / `stat.S_ISREG` runs.
   - **Fix:** Write via same-directory `tempfile.mkstemp` (`0o644`) + `os.fsync` + `os.replace`, or open without `O_TRUNC`, check `S_ISREG`, then `os.ftruncate(fd, 0)`.

5. **`MED` — Asymmetric Energy/Power Telemetry Value Bypasses (`_FORBIDDEN_VALUE_RE`):**
   - **Live Reproduction (`gov._FORBIDDEN_VALUE_RE`):** `_FORBIDDEN_VALUE_RE.search(_normalize_policy_text(...))` returned **`False`** for `"W/token"`, `"millijoules per token"`, `"intel_rapl"`, `"nvidia_smi"`, and `"energy per token"` (while returning `True` for `"1.2 J/token"` and `"2.5 tokens/J"`), due to `\b` boundaries allowing `_`-joined telemetry tokens and missing bare `j`/`w` + SI-prefix symmetry in the unit-first branch.
   - **Fix:** Replace `\b` with `(?<![a-z0-9])` / `(?![a-z0-9])` around `rapl`/`nvml`/`nvidia[-_ ]?smi` and normalize unit-first vs token-first branches symmetrically.

---

## 4. Non-Blocking Notes & Verified Non-Issues

- **Verified Non-Issue (`trace_c` empty check):** While `simulate_hysteresis_vs_bangbang` (`bin/aletheion_hysteresis_governor.py:318`) removed `and len(trace_c) >= 1` from line 318, line 320 immediately calls `petra_stepped_filter_q(raw)` (`bin/aletheion_hysteresis_governor.py:260`), which still raises `ThermalGovError [EMPTY_TRACE]` on `[]` (verified live). Adding `len(trace_c) >= 1` back at line 318 keeps error location and message consistent.
- **Type & Size Hygiene:** `hud._check_safe_path` and `plg._check_safe_path` omit `isinstance(path, Path)` (causing raw `AttributeError` on `str`), `fh.read()` has no `st_size` upper bound, `json.loads` omits `parse_float`/`parse_constant`/`object_pairs_hook` at parse time, and the `_check_safe_path` helper is triplicated across 3 files.
- **`-I` Import Safety:** New imports (`os`, `stat`) are stdlib only and load cleanly under `python3 -I -B`.
