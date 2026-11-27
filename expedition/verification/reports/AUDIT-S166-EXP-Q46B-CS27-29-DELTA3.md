# External Verification Report — Track S166 Delta-3 (`EXP-Q46b` / `CS-27..CS-29`, `ThinCoordInterpose.lean`)

**Target Directory:** `track-s166-aletheia-cs27-cs29-hardening/` (`18` files, `318,037` B total; `0` `.lake/`, `0` `__pycache__/`, `0` symlinks)  
**Prior Audits:** Round-1 `AUDIT-S166-EXP-Q46B-CS27-29.md` (`mistral-large-4-0`), Round-2 `AUDIT-S166-EXP-Q46B-CS27-29-DELTA2.md` (`muse-wonder-full-1.0`)  
**Delta-3 External Auditor:** Non-Gemini `claude` (`2.1.332` Opus default) on strict read-only snapshot (cleaned post-audit; vendor-blind prompt; `PYTHONDONTWRITEBYTECODE=1`) + local deterministic/live verification  
**Verdict:** **`NEEDS-FIX`** (`HIGH: 2 · MED: 7 · LOW: 8`)

---

## 1. Independent Cross-Check & Gate Summary

| Verification Gate | Result | Verified Details |
|---|---|---|
| Manifest & Snapshot Hygiene | **PASS** | `18/18` file sizes (`318,037` B) and SHA-256 digests match `REPORT.md`, `evidence/track-s166-aletheia-cs27-cs29-hardening/REPORT.md`, and handoff manifest verbatim; `0` `.lake/` / `__pycache__/` / symlinks. |
| `aletheia audit-check` | **PASS** | Ran `publish/aletheia-s160-wave21-operators` with `--lean-audit --strict-ancestors --safety-scan --strict-unseeded --no-isolated --scripts verify_s166_cs27_cs29.py s166_cs27_cs29_audit.py`: `passed=True`, `2/2` R4 scripts bit-identical (`eaab0b8e2fe6033d553012f4135e60633f1b1b04ef4fac761e04f4a41b308652`), `ancestor_permissions` passed, `safety_scan.clean=True` (`0` leaks, `0` findings). |
| `3× -I` Suite Parity | **PASS** | `tests/test_cs27_cs29_hardening_r5.py` (`8/8 OK ×3`: `-I -B`, `-I -O -B`, `-I -B -W error`); `evidence/track-s166-aletheia-cs27-cs29-hardening/test_s166_cs27_cs29_r5.py` (`3/3 OK ×3`). |
| Live Lean 4.36.0 RW + RO `--check --live-lean` | **PASS** | Bit-identical stdout SHA-256 `53243be278fc90e8b80c44b81091f3ddd80fb40e2f6f551b2f0c71b0366540d3`; `12/12` pure-`Init` theorems (`propext`, `Quot.sound` only, `0` `sorryAx` / `Classical.choice` / `ofReduceBool`); RO snapshot left `0` `.lake/` / `__pycache__` / symlink residue. |
| Zone-B & Adversarial Regression Probes | **PASS** | Rejects symlinked dir `--write` (`WRITE_IO_ERROR`, `rc=2`), symlink leaf (`WRITE_TARGET_NOT_REGULAR`, `rc=2`), preserves hardlink target on atomic replace (`rc=0`), rejects `bool`-for-`int` (`CERT_KEY_MISMATCH`, `rc=2`), forged `payload_sha256` (`rc=2`), static `LIVE_LEAN_4_36_0_PASS` (`rc=2`), `lean_root=None` escapes, uncheckpointed WAL SQLite read-only, `GENERIC` list `tool_result` (`ALERT 389 1`). |
| Uncapped Dual `aletheia mutate --max-mutants 0` | **FAIL** | **`668/674` (`99.11%`)** (`334/337` single pass) under `publish/aletheia-s160-wave21-operators`, vs `608/608` (`100.0%`) reported in `REPORT.md:19`: `_strict_zone_b.py` `26/26` x2, `portfolio_dag.py` `60/60` x2, `thin_coordinator.py` `14/14` x2, `portal_interpose.py` **`18/19` (`94.74%`)** x2 (`M008`), `lean_audit_hardening.py` **`85/86` (`98.84%`)** x2 (`M015`), `verify_s166_cs27_cs29.py` **`131/132` (`99.24%`)** x2 (`M089`). |

---

## 2. Round-2 Closure Disposition

- **Closed:** `MED-1` (multiline `@[\nextern\n]`), `MED-3` (`LIVE_LEAN_4_36_0_PASS` static rejection + theorem identity), `MED-4` (SHA-256 Python source binding & live `exp_q46b` execution — modulo `MED-2` ordering/`__init__.py`), `MED-6` (vacuous `0/0/0` audit log + partial decls), `MED-7` (`lean_root=None` comparator root + challenge import), `MED-9` (uncheckpointed SQLite WAL/SHM & URI percent-encoding — test mock gap tracked in `MED-1`), `MED-11` (`GENERIC` list `tool_result` recursion), `MED-12` (Theorems 8–12 non-vacuity & `0 <= num`), plus Round-2 `LOW` fixes (`/--/`, `sorry'`, `ALL-OWNED-JSON ` anchoring, non-`str` `require.name`, trailing LF + toolchain exact match, empirical arithmetic `90,489,292 / 119,546,762 = 45244646/59773381`, and safety-scan cleanliness).
- **Partially Closed / Residual Issues:** `HIGH-1` -> **`HIGH-1`** (`!s!"..."` residual), `MED-2` -> **`MED-3`**, `MED-8` -> **`MED-5`**, `MED-5` -> **`MED-6`**, `MED-10` -> **`LOW-1`**.

---

## 3. Verified Findings (`HIGH: 2 · MED: 7 · LOW: 8`)

### `HIGH-1` (Residual Round-2 `HIGH-1`) — Interpolated Strings After `!` Desynchronize Both Scanners and Hide `sorry`
- **Locations:** `aletheia/lean_audit_hardening.py:159,345`; `evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py:342,510`
- **Mechanism:** Both scanners keep `in_ident=True` across `_ ' ! ?` (`ch in "_'!?"`). Writing `!s!"{ "/-" }"` causes `_find_interp_open_quote` to reject `s!` as part of an identifier, mis-parsing `"{ "` as a closed string literal and opening a `/-` block comment until `!s!"{ "-/" }"`.
- **Verified Evidence (Live `Lean 4.36.0` + Both Scanners):**
  ```lean
  def badPrefix : Bool := !s!"{ "/-" }".isEmpty
  theorem bad_nh1 : False := sorry
  def badPrefix2 : Bool := !s!"{ "-/" }".isEmpty
  ```
  Both `audit_lean4_source_hardened(...)["clean"]` and `verify_lean_source_clean(...)` pass (`clean=True`), while live `lean --stdin` compiles with `rc=0` and reports `'bad_nh1' depends on axioms: [sorryAx]`.

### `HIGH-2` — Static Lean 4 Bypasses (`by stop skip`, `_root_.sorryAx`, `decide +native`) Evade Both Static Audits
- **Locations:** `aletheia/lean_audit_hardening.py:73-91`; `evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py:97-116`
- **Mechanism & Verified Live Evidence (`Lean 4.36.0` `rc=0` + Both Scanners Pass Static Clean):**
  1. `theorem t_stop : False := by stop skip` (`stop` expands to `repeat sorry`; `'t_stop' depends on axioms: [sorryAx]`).
  2. `theorem t_rs : False := _root_.sorryAx False true` (and `_root_.«sorryAx» False true`; lookbehind `(?<![A-Za-z0-9_'.])sorryAx` skips `.`-qualified names; `'t_rs' depends on axioms: [sorryAx]`).
  3. `theorem t_dn : 1 + 1 = 2 := by decide +native` (emits native kernel axiom `t_dn._native.decide.ax_1_1` without using the `native_decide` token).
- **Impact:** All three return clean in `audit_lean4_project_hardened`, `validate_comparator_config_hardened`, and `verify_s166_cs27_cs29.py` static checks; only `--live-lean` `#print axioms` catches them.

### `MED-1` — R5 Dual Mutation Suite Fails (`668/674`, `99.11%`) and Sidecar `os.lstat` Test Mock Never Reaches `_verify_sqlite_sidecars`
- **Locations:** `aletheia/portal_interpose.py:269`; `aletheia/lean_audit_hardening.py:471`; `evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py:831`; `tests/test_cs27_cs29_hardening_r5.py:570`; `REPORT.md:19`; `evidence/track-s166-aletheia-cs27-cs29-hardening/REPORT.md:82-89`
- **Details:** Uncapped dual `aletheia mutate --max-mutants 0` via `publish/aletheia-s160-wave21-operators` yields `3` distinct `guard_except_reject` survivors (`6` across default + `--guards` modes):
  1. `portal_interpose.py:269` (`18/19`, `94.74%`, `M008`: `except OSError:` -> `pass` in `_verify_sqlite_sidecars`). Live spy tracing proves `tests/test_cs27_cs29_hardening_r5.py:570` (`mock.patch("os.lstat", side_effect=[os.lstat(sym_wal_err), OSError("lstat fail")])`) throws `OSError` on the 2nd parent-dir `os.lstat` inside `_strict_zone_b._read_fd_or_resolve:192`, never reaching `_verify_sqlite_sidecars`. Under `M008`, if `-wal` exists as a regular file and `-shm` fails `os.lstat`, `st` stays bound to `-wal` and permits SQLite open.
  2. `lean_audit_hardening.py:471` (`85/86`, `98.84%`, `M015`: `except OSError:` -> `pass` in `_safe_subdir_no_symlink`). Live check confirms missing/inaccessible `lakefile.toml` `srcDir = "sub/missing"` is untested (`M015` leaks `sub`'s `stat_result` or raises `UnboundLocalError`).
  3. `verify_s166_cs27_cs29.py:831` (`131/132`, `99.24%`, `M089`: `except OSError:` -> `pass` in `_audit_track_dir_tree`).

### `MED-2` — Unhashed `aletheia/__init__.py` Executes Before `PYTHON_HASH_MISMATCH` Check
- **Locations:** `evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py:75-82,904-908,975-991,1025,1077,1110`
- **Details:** `_find_repo_root` takes `track_dir.parent.parent` (`/tmp` for staged test bundles at `/tmp/tmp*/bundle`), `CORE_PY_FILES` omits `aletheia/__init__.py`, and `verify_certificate_file` calls `build_certificate` (`:1077`) which invokes `runpy.run_module('aletheia.lean_audit_hardening')` (`:981`) **before** `:1110` checks `python_source_sha256`. Verified live: adding side-effect code to `aletheia/__init__.py` in a staged root executes (`marker_exists=True`) during `--check` prior to `PYTHON_HASH_MISMATCH` (`rc=2`).

### `MED-3` (Residual `MED-2`) — Lakefile `roots` Reaches Skipped `venv/` Directories and `lakefile.lean` `srcDir` Is Unparsed
- **Locations:** `aletheia/lean_audit_hardening.py:59,426,442-455,490-492,542-559`; `tests/test_cs27_cs29_hardening_r5.py:890-891`
- **Details:** Verified live: `lakefile.toml` with `roots = ["venv.Evil"]` alongside `venv/Evil.lean` (`theorem bad : False := sorry`) returns `clean=True` (`findings=[]`) because `_SKIP_DIRS` skips `venv/` unconditionally; `lakefile.lean` `srcDir` is also never parsed despite docstring claims at `:490-492`.

### `MED-4` — Unsafe Lake/Lean Build Options Permitted in Static Project Audit and Verifier
- **Locations:** `aletheia/lean_audit_hardening.py:536-621`; `evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py:835-849`
- **Details:** Verified live: `leanOptions = { "debug.byAsSorry" = true }` in `lakefile.toml` passes `audit_lean4_project_hardened` (`clean=True`), `moreLeanArgs = ["-Ddebug.byAsSorry=true"]` passes `_verify_lakefile_toml` (reaching `lake build` in `--live-lean`), and live `lean -Ddebug.byAsSorry=true` compiles `theorem bad : False := by simp` (`rc=0`, `sorryAx`). `precompileModules` and `[[lean_exe]]` are likewise unchecked by `audit_lean4_project_hardened`.

### `MED-5` (Residual `MED-8`) — Comparator Transitive BFS Silently Continues on Unreadable or Symlinked Imports
- **Locations:** `aletheia/lean_audit_hardening.py:633-640,707-713`
- **Details:** `_read_module_source_no_resolve` collapses every `LeanAuditHardeningError` into `MISSING_MODULE:<mod>`, and the BFS silently `continue`s for non-root modules. Verified live: `Solution.lean` with `import Helper` where `Helper.lean` is a symlink to a file containing `sorry` yields **`passed=True, errors=[]`**.

### `MED-6` (Residual `MED-5`) — `audit_target_audit_source` Only Checks Token Presence
- **Locations:** `aletheia/lean_audit_hardening.py:741-751`
- **Details:** Verified live: unrelated dead definitions mentioning `withImportModules`, `loadExts := false`, `.constNames`, and `collectAxioms` alongside `{loadExts := (true)}` return `passed=True, errors=[]`.

### `MED-7` — Comparator Mode Leaves `throwErrorAt` / `trace[...]` Interp Prefixes Unhandled
- **Locations:** `aletheia/lean_audit_hardening.py:61-71,165,700,715`
- **Details:** In comparator mode (`allow_non_init_imports=True`), `_INTERP_PREFIXES` rejects `throwErrorAt` (`line 165` boundary check). Verified live: `import Lean.Exception` + `throwErrorAt stx "{ "/-" }"` hides `theorem bad_m6 : False := sorry` (`clean=True, findings=[]`).

### `LOW` Findings (`8`)
1. **`LOW-1` (Residual `MED-10`):** Blacklist Law-5 negation guard still accepts `"a = b does not hold"` and `"refuted: x = y"` as `EXACT_OPERATOR_VERIFIED` (`aletheia/portal_interpose.py:56-62,358-363`); `verify_s166_cs27_cs29.py:722` uses a narrower regex and also accepts `"a = b does not hold"` (`True` live).
2. **`LOW-2`:** Path TOCTOU windows: `default_live_lean_runner` re-reads Lean files after validation (`verify_s166_cs27_cs29.py:757`); `query_sqlite_archive` verifies path/sidecars then opens by URI string (`portal_interpose.py:284-301`).
3. **`LOW-3`:** `verify_s166_cs27_cs29.py:906,916` calls `.is_file()` unguarded against `OSError`/`PermissionError` (risking traceback `RC=1`), and `:916` silently falls back to `here / fname` if a file is missing from staged `track_dir`.
4. **`LOW-4`:** `"4.36.0" in str(version_output)` (`verify_s166_cs27_cs29.py:784`) accepts `Lean (version 4.36.0-rc1, ...)` (`12` axioms accepted live).
5. **`LOW-5`:** `ThinCoordInterpose.lean:260-274` (`cs27_strict_depth_dag_acyclic_obstruction`) only rules out cycles traversing a strictly increasing edge (`depth u < depth v`), allowing equal-depth cycles; Theorem 11 (`:354-363`) checks abstract booleans rather than modeling Python's `buzz_hits < 2` rule.
6. **`LOW-6`:** `evaluate_portfolio_coverage` (`aletheia/portfolio_dag.py:339,364-373`) awards `github_coverage_q = '1/1'` when `expected_public_repos=0` without requiring a disambiguation query or branch/PR check (verified live), unlike Hugging Face (`zero_hf_disambiguation_query`).
7. **`LOW-7`:** `analyze_transcript_bloat_lines` (`aletheia/thin_coordinator.py:268-272,284-285`) drops `other_chunks` when a message mixes text and `tool_result` blocks, inflating `inline_tool_output_ratio_q` (verified live: 500 text + 40 tool bytes -> `total_content_bytes=40`, ratio `1/1`, `WARNING`). Also uses `str.splitlines()` (`:330,419`) which splits `\x0b`/`\u2028`.
8. **`LOW-8`:** `audit_target_audit_log` (`aletheia/lean_audit_hardening.py:816-821`) lacks `list`/`tuple`/`set` type guards on `expected_modules` / `required_decls`: verified live iterating `"AB"` into `{"A","B"}` and raising `TypeError` on `None`.

---

## 4. Required Closures Before Sign-Off

1. Fix `in_ident` / token-boundary handling (`!s!"..."`) and cover `stop`, `_root_.sorryAx` (prefix-qualified names), and `decide +native` in both scanners (`HIGH-1`, `HIGH-2`).
2. Fix the `mock.patch("os.lstat")` sidecar test (`tests/test_cs27_cs29_hardening_r5.py:570`), add missing-`srcDir` and bundle-`scandir` `OSError` tests, and reconcile mutation counts to `100.0%` under `aletheia-s160-wave21-operators` (`MED-1`).
3. Hash `aletheia/__init__.py` and validate all Python hashes before running `aletheia.lean_audit_hardening` subprocesses (`MED-2`).
4. Close `lakefile.toml` `roots` vs `_SKIP_DIRS` / `leanOptions` / `moreLeanArgs` (`MED-3`, `MED-4`), fail closed on unreadable transitive comparator imports (`MED-5`), strengthen `audit_target_audit_source` beyond bare token existence (`MED-6`), and handle `throwErrorAt` / `trace[...]` in comparator mode (`MED-7`).
