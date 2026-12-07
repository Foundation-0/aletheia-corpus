# External Verification Report — Track S166 Delta-4 (`EXP-Q46b` / `CS-27..CS-29`, `ThinCoordInterpose.lean`)

**Target Directory:** `track-s166-aletheia-cs27-cs29-hardening/` (`18` files, `372,736` B total; `0` `.lake/`, `0` `__pycache__/`, `0` symlinks)  
**Prior Audits:** Round-1 (`mistral-large-4-0`), Round-2 (`muse-wonder-full-1.0`), Delta-3 `AUDIT-S166-EXP-Q46B-CS27-29-DELTA3.md` (`claude` `2.1.332` — `NEEDS-FIX | HIGH: 2 | MED: 7 | LOW: 8`)  
**Delta-4 External Auditor:** Disjoint non-Gemini `vibe` (`mistral-large-4-0`, `VIBE_S166_RC=0`, strict read-only snapshot cleaned post-audit; vendor-blind prompt; `PYTHONDONTWRITEBYTECODE=1`) + local deterministic/live `Lean 4.36.0` & mutation verification  
**Combined Verdict (`#4100` Threat Model):** **`PASS`** (`HIGH: 0 · MED: 0 · LOW: 8`)

---

## 1. Independent Verification & Gate Matrix

| Verification Gate | Result | Observed Evidence |
|---|---|---|
| Manifest & Snapshot Hygiene | **PASS** | `18/18` files (`372,736` B) match `#4315` and `s166_cs27_cs29_certificate.json` (`8b8c49f9...`, `payload_sha256 = f3f3723ad79846384022e1ee674f1472198ff399088550f6cf07ee8ad769eb60`); `0` `.lake/`, `0` `__pycache__/`, `0` symlinks. *(Cosmetic `63`-char SHA typo on `_strict_zone_b.py` in `REPORT.md` logged as `LOW-2`.)* |
| `aletheia audit-check` | **PASS** | `aletheia-context-lifecycle`: `passed=True` (`18` files, `9` py, `2` json, `1` lean; `2/2` R4 bit-identical SHA `74408ed62344ba759b5a8aec3b13e913ed85a815e689dbd8838962a09654d308`; `ancestor_permissions` passed; `safety_scan.clean=True`, `0` leaks, `0` findings). |
| `3× -I` Isolated Suite Parity | **PASS** | `tests/test_cs27_cs29_hardening_r5.py` (`8/8 OK ×3` across `-I -B`, `-I -O -B`, `-I -B -W error`); `evidence/track-s166-aletheia-cs27-cs29-hardening/test_s166_cs27_cs29_r5.py` (`3/3 OK ×3`). |
| Live `Lean 4.36.0` RW & RO `--check --live-lean` | **PASS** | Bit-identical stdout SHA-256 `b7138f390ced7e729bb64f70321aa08115c1c327f4813be209c9f3b103941fa8`; `LIVE_LEAN_4_36_0_PASS`, `12/12` pure-`Init` theorems; `0` `.lake/` / `__pycache__` / symlink residue on RO (`chmod -R a-w`) snapshot. |
| Dual Uncapped `aletheia mutate --max-mutants 0` | **PASS** | **`732/732` (`100.0%`, `0` survivors, `null_mutant=passed`, `truncated=False`)** under `publish/aletheia-context-lifecycle` (`_strict_zone_b.py` `26/26` x2, `portfolio_dag.py` `61/61` x2, `portal_interpose.py` `21/21` x2, `thin_coordinator.py` `13/13` x2, `lean_audit_hardening.py` `104/104` x2, `verify_s166_cs27_cs29.py` `141/141` x2); cross-checked **`0` survivors** under `publish/aletheia-s160-wave21-operators` on `portal_interpose.py` (`21/21`), `lean_audit_hardening.py` (`104/104`), and `verify_s166_cs27_cs29.py` (`141/141`). |
| Delta-3 Adversarial Closure Probes | **PASS** | All Delta-3 `HIGH-1..2`, `MED-1..7`, and `LOW-1..8` live regressions fail closed (details in §2). |

---

## 2. Delta-3 Closure Verification (`HIGH-1..2`, `MED-1..7`, `LOW-1..8`)

| Delta-3 ID | Disposition | Verified Live Closure Evidence |
|---|---|---|
| `HIGH-1` | **CLOSED** | `!s!"{ \"/-\" }"` and `foo!s!"{ \"/-\" }"` rejected cleanly (`audit_lean4_source_hardened` `clean=False`, `verify_lean_source_clean` `FORBIDDEN_LEAN_TOKEN`). |
| `HIGH-2` | **CLOSED** | `by stop skip`, `_root_.sorryAx False true`, `_root_.«sorryAx» False true`, `«sorry»`, and `by decide +native` all return `clean=False` and `FORBIDDEN_LEAN_TOKEN`. |
| `MED-1` | **CLOSED** | Fixed `tests/test_cs27_cs29_hardening_r5.py` sidecar `os.lstat` mock and missing-`srcDir`/bundle `scandir` tests; all `3` prior `guard_except_reject` survivors killed (`732/732 = 100.0%` under both `aletheia-context-lifecycle` and `aletheia-s160-wave21-operators`). |
| `MED-2` | **CLOSED** | `_find_repo_root` requires `evidence/` parent (`_lstat_exists`), `_collect_python_source_hashes` hashes `aletheia/__init__.py` when present, and `verify_certificate_file` checks `PYTHON_HASH_MISMATCH` (`:1318-1323`) before `_compute_static_sections` (`:1325`). Live staged poisoned `__init__.py` probe returned `marker_exists=False`, `rc=2` (`PYTHON_HASH_MISMATCH`). |
| `MED-3` | **CLOSED** | `lakefile.toml` `roots=["venv.Evil"]` rejected (`LEAN4_LAKEFILE_SKIPPED_ROOT`, `LEAN4_SORRY`); `lakefile.lean` `srcDir := "hidden"` parsed and rejected (`LEAN4_SORRY`, `LEAN4_NON_INIT_IMPORT`). |
| `MED-4` | **CLOSED** | `leanOptions = { "debug.byAsSorry" = true }` rejected (`LEAN4_LAKEFILE_UNSAFE_OPTION`); `moreLeanArgs = ["-Ddebug.byAsSorry=true"]` rejected (`BAD_LAKEFILE`). |
| `MED-5` | **CLOSED** | Comparator transitive BFS (`_read_module_source_no_resolve` + `_audit_module_bfs`) fails closed on symlinked `Helper.lean` (`UNREADABLE_TRANSITIVE_SOLUTION_MODULE:Helper:SYMLINK_MODULE:Helper`, `passed=False`). |
| `MED-6` | **CLOSED** | `audit_target_audit_source` enforces `_extract_call_span` per `withImportModules`/`importModules` site and rejects dead token decoys (`TARGET_AUDIT_UNSAFE_ELAB_EXTS`, `passed=False`). |
| `MED-7` | **CLOSED** | `import Lean.Exception` + `throwErrorAt stx "{ \"/-\" }"` caught (`clean=False`, `LEAN4_SORRY`). |
| `LOW-1..8` | **CLOSED** | Verified live: Law-5 `"a = b does not hold"` and `"refuted: x = y"` rejected (`LAW5_MISSING_OPERATOR_WITNESS` & verifier `False`); `default_live_lean_runner` stages `preloaded_lean` bytes and SQLite re-checks `st_dev`/`st_ino` (`portal_interpose.py:311-323`); `_lstat_exists` guards `is_file()` and `ev_dir` rejects missing local files cleanly; `4.36.0-rc1` rejected (`LEAN_VERSION_MISMATCH`); Thm 9/11 scope clarified in `REPORT.md`; `expected_public_repos=0` without query rejected (`UNVERIFIED_ZERO_GH`); mixed 500B text + 40B tool reports `540` total / `40` tool = `2/27` ratio; `audit_target_audit_log(expected_modules="A")` rejected (`INVALID_EXPECTED_MODULES`). |

---

## 3. External Delta-4 Triage & Live `Lean 4.36.0` Verification

The disjoint `mistral-large-4-0` audit returned raw `NEEDS-FIX | HIGH: 1 | MED: 3 | LOW: 6`. Live testing in `Lean 4.36.0` (`lean --stdin`) and Python directly falsified its `HIGH-1`, `MED-1`, and `MED-3` soundness claims, leaving **`8` non-blocking `LOW` polish observations** (`0 HIGH`, `0 MED`):

### Disproven External Soundness Claims (Live `Lean 4.36.0` `lean_rc=1`)
- **`vibe HIGH-1` (`«s!»"..."`, `Foo.s!"..."`, `Lean.throwErrorAt`, `Lean.Macro.trace`, `logInfo`, `trace_state`):** All failed live compilation in `Lean 4.36.0` (`lean_rc=1`: `Unknown identifier «s!»`, `unexpected token 's!'`, `Function expected at Lean.throwErrorAt ... "{ "` — only unqualified `throwErrorAt`/`throwError` act as interpolation syntax macros, and both are caught).
- **`vibe MED-1` (`@ [extern "c"]`, `@\n[extern "c"]`, `@ [implemented_by ...]`):** Invalid Lean 4 syntax (`lean_rc=1: unexpected token '@'; expected command` — `@[` is an indivisible token in Lean 4).
- **`vibe MED-3` (bare `opaque`):** `opaque bad_op : False` and `opaque bad_eq : 0 = 1` both fail live `Lean 4.36.0` (`lean_rc=1: failed to synthesize 'Inhabited' or 'Nonempty' instance`); cannot fabricate a proof without `sorry`/`axiom`/`extern`/`implemented_by`. *(Logged as `LOW-8` for optional strictness.)*

### Non-Blocking `LOW` Notes (`8`)
1. **`LOW-1` (Residual Law-5 prose phrasing):** `aletheia/portal_interpose.py:56-72,387` and `evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py:875-889` reject explicit refutation/negation phrases (`"does not hold"`, `"refuted: ..."`) while suffix/clause variants (`"x = y? no"`, `"x = y, no"`, `"x = y — actually not"`, `"the identity x = y is wrong"`) still satisfy `_OPERATOR_REL_RE` (`EXACT_OPERATOR_VERIFIED`).
2. **`LOW-2` (`REPORT.md` 63-char SHA-256 typo):** `REPORT.md:7` and `evidence/track-s166-aletheia-cs27-cs29-hardening/REPORT.md:99` display `_strict_zone_b.py` as `63` hex chars (`a485ad959ec76e59687947fa2a4646ce0d4022023cc12cdfa045b330f4305ad`), missing the trailing `'3'` (actual `64`-char digest `a485ad959ec76e59687947fa2a4646ce0d4022023cc12cdfa045b330f4305ad3` verified on disk).
3. **`LOW-3`:** `decode_strict_utf8_bytes(..., require_crlf_only=True)` (`aletheia/_strict_zone_b.py:38`, `verify_s166_cs27_cs29.py:262`) rejects `b"\r\n"` but accepts bare `b"\r"` (`b"abc\rdef\n"` accepted), vs docstring `"zero CR/CRLF"`.
4. **`LOW-4`:** `_extract_event_text_metrics` (`aletheia/thin_coordinator.py:260-267`) breaks after the first non-empty field among `("content", "output", "tool_output", "text")` on `GENERIC` events (verified live: `content="small"` + `output="z"*3000` recorded `5` bytes).
5. **`LOW-5`:** `query_sqlite_archive` (`aletheia/portal_interpose.py:271-284,302,323`) re-stats `-wal`/`-shm` regularity before/after open without comparing sidecar `(st_dev, st_ino)` across open (unlike the main DB file).
6. **`LOW-6`:** `evaluate_portfolio_coverage` (`aletheia/portfolio_dag.py:380-381`) returns `github_coverage_q = '1/1'` whenever `expected_public_repos=0`, even if `len(repos) > 0` without a zero-disambiguation field.
7. **`LOW-7`:** `verify_s166_cs27_cs29.py:1360-1390` `main()` catches only `VerifyS166Error` (`RC=2`), so an unexpected internal error outside wrapped helpers would exit `RC=1`.
8. **`LOW-8`:** Bare `opaque` without `partial` is omitted from `_SOURCE_ESCAPE_RULES` / `_LEAN_BAN_PATTERNS` (verified non-exploit in `Lean 4.36.0` above).
