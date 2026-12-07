# AUDIT-AL-LEANGATES-R14 — External Delta & Bypass Audit of `publish/aletheia-fix-lean-gates-v2 @ cfaeaddd73bb`

- **Report ID:** `AUDIT-AL-LEANGATES-R14`
- **Date:** 2026-11-25
- **Target:** `publish/aletheia-fix-lean-gates-v2/` (`fix/lean4-rawstr-decide-native-and-gates-v2-canon` at `cfaeaddd73bbd22f4fea164a0682209365cceda7`, parent `bb594dd1daed8a9106a1cc03f0770bd582bac92c`, merge-base `c719d1bc`) + staged PR body `notes/pr34_refreshed_body.md`
- **External Collaborator Provenance:** Anthropic Claude Opus 5.5 (`claude-opus-5-5`, Claude Code `2.1.332`, session `870edf53-6ccc-4131-ab5b-2d9542be6504`, resumed cleanly after initial `480s` run paused on completed `tool_result` line 147, `--strict-mcp-config --effort medium`, strict read-only `--tools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit"`, CPU-only `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`NEEDS_FIX`** (`1` confirmed live-compiling `sorry` bypass in `aletheia/audit_check.py:1181` + `3` minor DCO/`twin-check`/style nits)

---

## 1. Confirmed Blocking Finding (`1` Real Live-Compiling `sorry` Bypass)

### Finding B1 (Blocking): Number Literal Immediately Preceding `sorry`/`admit` Compiles Under Lean `4.36.0` Yet Passes `--lean-audit` as `clean=True`
- **Exploit Witness (Verified Live via `lean --stdin`, Lean `4.36.0`):**
  ```lean
  theorem t : False := by iterate 1sorry
  ```
  - Live `lean --stdin`: **`rc=0`**, emits only warning `declaration uses 'sorry'`, `#print axioms t` reports `[sorryAx]`.
  - Also reproduces cleanly with `by iterate 1admit` and `by iterate 0x1sorry` (`rc=0`, `[sorryAx]`).
  - Static-clean false negatives without space: `1sorry`, `1e3sorry`, `0x1sorry`, `0b1sorry`, `0o7sorry`, `1.5sorry`, `1_0sorry`, `1admit`, `1native_decide`, `2sorryAx`, `1.0e3sorry` (`1Lean.ofReduceBool` is still caught). *(By contrast, term position `f 1sorry` fails to compile `rc=1`, and Unicode digits `١sorry` / `1١sorry` / `1e²sorry` fail `lean --stdin` `rc=1`.)*
- **Root Cause (`aletheia/audit_check.py:1157-1183`, specifically line `1181`):**
  - `_strip_lean4_with_report` emits numeric literals verbatim via `out.append(source[i:num_end])`. Because ASCII digits `0-9` and exponent/hex letters match `\w`, copying `1` (or `0x1`, `1.0e3`) directly adjacent to `sorry` prevents downstream `\bsorry\b` regex word boundaries from matching `sorry`/`admit`.
- **Origin & Why It Blocks PR `#34`:** Already reproducible on `c719d1bc` and `bb594dd1daed`, so it was not newly introduced by `cfaeaddd73bb`, **but** PR `#34` explicitly claims hard-fail detection of `sorry`/`admit` and clean separation of numeric/scientific literals from identifiers.
- **Recommended Fix:** Replace emitted numeric literals with spaces of the same length (`out.append(" " * (num_end - i))`) — or insert a separator space whenever `num_end < n` — and add static + live `lean --stdin` tests in `tests/test_lean_and_gates_hardening.py` (`test_02d`) covering `by iterate 1sorry`, `by iterate 0x1sorry`, `by iterate 1admit`, and `1e3sorry` (preserving clean controls `x'1e3'`, `p.1`, `h'.1`).

---

## 2. Scientific-Exponent Fix & `SkipTest` Delta Checks (`PASS`)

- **Diff & Git Integrity:**
  - `git status --short` empty pre & post (`0` `__pycache__` dirs pre & post).
  - `bb594dd1..cfaeaddd`: strictly `2` files changed, **`+70/-8`** (`aletheia/audit_check.py +20/-5`, `tests/test_lean_and_gates_hardening.py +50/-3`); `c719d1bc..cfaeaddd`: `4` files changed, **`+2,197/-81`**.
  - `DCO=1` on `HEAD` (`Signed-off-by` present); `git merge-tree --write-tree HEAD origin/main` = **`rc=0`**.
- **Malformed & Desync Exponent Probes (`all PASS`):**
  - Caught `LEAN4_SORRY`: `1e+sorry`, `1e-sorry`, `1.e sorry`, `1e_3 sorry`, `1.5.e3 sorry`, `1e+ sorry`, `1.e+sorry`, `1.sorry`, `1..sorry`, `2.sorry`, `1e3.sorry`, `1_e3 sorry`.
  - Scientific/hex + `'"'` `Char` desync probes followed by `sorry`: `0x1e3`, `1.5e3`, `1.e3`, `1_0.2_5e1_0`, `1e3`, `1E+3`, `1e-5` all report `LEAN4_SORRY` (`1e-5'"' sorry` also flags `LEAN4_UNTERMINATED_STRING`); `1.0e" sorry`, `x'1e3'"' sorry`, `x.1e3"sorry` fail closed cleanly.
  - Zero false positives on valid Lean 4 controls (`x'1e3'`, `x'0x1'`, `x'1.5e3'`, `p.1`, `1.0 + 2.0`, `1e-5`, `0x1e3`, `1.5e3`, `1.e3`, `1_0.2_5e1_0`, `1.0E+3`, `x'`, `('"', 1e3)`, `a1e3`, `h'.1`).
- **Explicit `SkipTest` & 3-Mode R4 Suites:**
  - `tests/test_lean_and_gates_hardening.py:1136-1138` uses `self.skipTest("lean binary not on PATH")` when `shutil.which("lean") is None`; lines `1130-1132` mock `which` and assert `SkipTest`.
  - With `lean` on `PATH`: **`9/9 OK ×3`** across `-I -B`, `-I -O -B`, `-I -B -W error` (`rc=0`).
  - With `lean` removed from `PATH` via `run_r4_script_check`: **`passed=True, skip_parity=True, all_exit_zero=True, stdout_bit_identical=True`** (`9` ran, `1` skipped across all 3 modes).
  - `tests/run_all.py -I -B`: **`rc=0` (`178/178 OK`, `bare_asserts=0`)**.
  - Isolated `aletheia audit-check <file> --strict-ancestors --safety-scan` across all `4` PR files: **`rc=0 ×4`** (`aletheia/audit_check.py` full JSON checked `status=PASS, 0` findings).

---

## 3. Secondary Findings & PR Body Alignment Nits (`3` Nits)

1. **`notes/pr34_refreshed_body.md` Overstates `sorry`/`admit` Closure & `twin-check` Exit:**
   - Must not claim hard-fail `sorry`/`admit` detection until Finding B1 (`by iterate 1sorry`) is fixed.
   - `aletheia twin-check` reports `aletheia.cites_known_audits OK` (with `44` stale pending declarations), **but exits `rc=1` overall (`OK=4, DRIFT=5`)** due to external `cave-expedition` repo drift (`cave.audit_ids_contiguous`, `cave.n2_set_matches`, `cave.seam_count_consistent`, `twin.license_verbatim`, `twin.ci_present`); the PR body should state `aletheia.cites_known_audits OK` without implying `rc=0` overall.
   - Standalone `aletheia safety-scan .` / full-repo `audit-check . --lean-audit --strict-ancestors --safety-scan` exits `rc=1` solely on `48` pre-existing untouched safety findings (incl. `5` undecodable media files in `captures/`); diff-files isolated `audit-check` passes `4/4` `rc=0`, and repo `audit-check . --lean-audit --scripts ...` (without `--safety-scan`) timed out (`137`) inside the external session.
2. **DCO Commit History Nit:** `16/17` commits across `c719d1bc..HEAD` carry `Signed-off-by`; only the historical merge commit `b782d1d` ("Merge remote-tracking branch 'origin/main'…") lacks a trailer (may trigger strict DCO checks depending on bot settings).
3. **Formatting Nit:** `tests/test_lean_and_gates_hardening.py:1139` `probes = (` tuple is over-indented relative to line `1138`.

---

## 4. R14b Delta Sign-Off (`publish/aletheia-fix-lean-gates-v2 @ 86a4e1386651`, Zero-Day Bypass Closure) — **`VERIFIED_WITH_NITS`** (`0` Code Defects)

- **Provenance (`AUDIT-AL-LEANGATES-R14B`):** Anthropic Claude Opus 5.5 (`claude-opus-5-5`, Claude Code `2.1.332`, session `f3cbb8de-b0b4-47c8-a6e5-70c2fd8dddba`, resumed cleanly post-460s timeout after resolved-path clarification on `run_r4_script_check`, `--strict-mcp-config --effort medium`, strict read-only CPU-only `CUDA_VISIBLE_DEVICES=""`, zero-model-pollution clean-room prompt per `SOP-11`).
- **Git, Delta & PR Body Integrity (`PASS`):** `git status --short` empty pre, between, & post; `HEAD == 86a4e1386651d5823bbcd75971dae1af9c1e1396` (parent `cfaeaddd73bb`, merge-base `c719d1bc`); `Signed-off-by` count `1` on `HEAD`; `__pycache__` `0` pre & post. Diff `cfaeaddd..86a4e138`: `2` files, `+214/-174` (`aletheia/audit_check.py +9/-2`, `tests/test_lean_and_gates_hardening.py +205/-172`, `probes = (` indentation nit at lines `1125–1155` fixed). Full diff `c719d1bc..86a4e138`: `4` files, `+2,237/-81` (`+562/-63`, `+41/-16`, `+87/-2`, `+1547/-0`), matching `notes/pr34_refreshed_body.md`.
- **Static & Live `Lean 4.36.0` Bypass Battery (`PASS`, `0` Bypass Escapes):**
  - `_strip_lean4_with_report` blanks standalone numeric literals to `' ' * (num_end - i)` and narrows `0b`/`0B` to `[01_]` and `0o`/`0O` to `[0-7_]`.
  - **All `14` static probes flagged (`0` clean):** `1sorry`, `0x1sorry`, `0b1sorry`, `0o7sorry`, `1e3sorry`, `1.0e3sorry`, `1.5sorry`, `1_0sorry` -> `LEAN4_SORRY`; `1admit`, `0b1admit`, `0o1admit` -> `LEAN4_ADMIT`; `1native_decide` -> `LEAN4_NATIVE_DECIDE`; `1decide +native` -> `LEAN4_DECIDE_NATIVE`; `2sorryAx` -> `LEAN4_SORRY_AX`.
  - **Live `lean --stdin` (`Lean 4.36.0`) cross-check:** `by iterate 1sorry`, `1admit`, `0x1sorry`, `0b1admit`, and `0o1admit` compile (`rc=0`, `sorry`) and are **ALL flagged**; **`by iterate 0x1admit`** fails `Lean 4.36.0` (`rc=1`, `error: unknown tactic` — Lean lexes `0x1ad` hex + `mit`) and is clean (`0` escape); `0x1p1sorry` fails Lean (`rc=1`), clean; `1_sorry`, `0x1_sorry`, `1.sorry`, `0b12sorry`, `(1)sorry`, `-1sorry`, `1.e3sorry`, `p.1sorry`, `h'.1sorry`, `p.2sorryAx` all fail Lean (`rc=1`) and are flagged safely.
  - **Zero False Positives:** `x'1e3'`, `x'0x1'`, `p.1 + h'.1`, `0x1a + 0b101 + 0o17 + 1_000`, `1.` all clean and compile (`rc=0`); all **`39/39`** `origin/main` (`214cff65`) `evidence/` `.lean` files checked via `git show` clean (`0` findings).
- **Test Suites & Gates (`PASS`):** `tests/test_lean_and_gates_hardening.py` **`9/9 OK ×3 -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `rc=0 ×3`); `run_r4_script_check(Path(...).resolve())` with `lean` removed from `PATH` -> **`passed=True, all_exit_zero=True, stdout_bit_identical=True, skip_parity=True`** (`rc 0, 9 ran, 1 skipped` across all 3 modes); **`tests/run_all.py` `178/178 OK ×3 -I`** (`rc=0 ×3`, `aletheia_pkg_bare_asserts=0`, `tests_bare_asserts=0`); `audit-check . --lean-audit --scripts <3 scripts>` `rc=0` + `audit-check . --lean-audit --json` `status=PASS, rc=0` + `4/4` isolated `--strict-ancestors --safety-scan rc=0`; `twin-check` confirms `aletheia.cites_known_audits OK` (overall `rc=1` `OK=4/DRIFT=5` strictly pre-existing `cave.*`/`twin.*` drift); `git merge-tree --write-tree HEAD origin/main` = **`rc=0`**.
- **Scope/Execution Nits (`0` Defects):** (1) `evidence/` is absent on `HEAD`, so corpus `39/39` non-FP was checked over `origin/main` `git show` objects; (2) `234/234` `gates_v2.py` mutate and `4`-PR `merge-tree` runs were not duplicated inside this delta pass; (3) conservative over-flagging on invalid `1_sorry`/`0x1_sorry`/`1.sorry` (`rc=1` in Lean) errs safely; (4) `/tmp` gained `10` entries during earlier `exit 137` kill / concurrent host activity (`aletheia_*` host temp entries reviewed outside PR delta).

