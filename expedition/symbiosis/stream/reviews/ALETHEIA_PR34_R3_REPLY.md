Thanks `@orda-aska` for the sharp R2 review — every must-fix item, both optional nits, the pre-existing plain-string line-continuation bug, and the post-`#46`/`#49` merge conflict on `aletheia/audit_check.py` are now resolved in commits `e90a825d` (merge of `main @ e750006f` preserving `#46`/`#49`'s `run_audit_check` docstring alongside `#34`'s target-root `lstat` checks), `dfd46630` (R3 review closures & tests), `5e87c179` (R4 `DecideConfig` linear-time scanning and non-`false` `(native := <expr>)`), `24ef5523` (R5 permanent single-pass $O(n)$ arbitrary-depth balanced-paren `decide` scanner closing zero-space `decide+native` / `decide-revert+native` and depth-`>= 2` nested parenthesized options), and `3b0ff8ea` (R6 French-guillemet identifier normalization, fail-closed plain-record-literal allowlist on `(config := <expr>)`, field-punning & custom `:`/`, ` operator hardening, and $O(n)$ finding-cursor scaling).

### Review Item Closures

1. **Must-Fix #1 (`aletheia/audit_check.py` — interpolated string prefix check):**
   - Restricted interpolated-string openings to standalone `s`, `m`, or `f` immediately preceding `!"` using full Lean 4 identifier characters (`_LEAN4_IDENT_EXTRA = "_.'!?"`, checking `i >= 1 and source[i - 1] in "smf" and (i == 1 or not (source[i - 2].isalnum() or source[i - 2] in _LEAN4_IDENT_EXTRA))`).
   - Verified directly against Lean `4.36.0`: `panic!"bad {sorry} state"` compiles with zero `sorry` warning (plain string, not interpolated), whereas `panic!"{"` followed by `theorem t : False := sorry` and `def b := "}"` compiles with `warning: declaration uses 'sorry'` on line 2, and `s!"{(sorry : Nat)}"`, `f!"{(sorry : Nat)}"`, and `m!"{(sorry : Nat)}"` (under `import Lean`) all report `sorry`.
   - Regression tests in `tests/test_lean_and_gates_hardening.py` cover `foo!"{"`, `panic!"{"`, `foos!"{"`, `Foo.s!"{"`, col-0 `!"{"`, `f!"{sorry}"`, and clean controls `panic!"bad {sorry} state"`, `s "hello {sorry}"`, `s!x`, and `x!"bad {sorry} state"`.

2. **Must-Fix #2 (`aletheia/audit_check.py` — `r"` raw-string boundary check):**
   - Extended the preceding-character guard on `r"` / `r#..."` from `isalnum() or "_"` to `isalnum() or ch in _LEAN4_IDENT_EXTRA` (`_.'!?`), preventing lexer desync on `Foo.r"\""`, `foo'r"\""`, `foo!r"\""`, and `foo?r"\""`.
   - Regression test confirms `def a := Foo.r"\""\ntheorem t : False := sorry\ndef b := "\""` reports `LEAN4_SORRY` on line 3.

3. **Must-Fix #3 (`aletheia/audit_check.py` — `LEAN4_DECIDE_NATIVE` config & flag syntax):**
   - Replaced the regex-based `decide` option scanner with a permanent single-pass $O(n)$ balanced-delimiter scanner (`_scan_lean4_decide_native` + `_is_lean4_safe_config_span` + `_is_lean4_native_rhs_false_span`), French-guillemet ASCII identifier normalization (`_LEAN4_GUILLEMET_IDENT_RE` run after comment/string stripping, preserving line counts identically), and `_LEAN4_DECIDE_CONFIG_BIND_RE` (flat `[^}{]*` record scans deduplicated against inline `decide` spans), catching:
     - `decide +native`, `decide+native`, `decide-revert+native`, `decide +revert +native`, `decide -revert +native`, `decide (kernel := false) +native`, zero-space flag chains (`decide (kernel := false)+native`, `decide +revert+native`), and French-guillemet escaped variants (`decide +«native»`, `decide («native» := true)`, `decide (config := { «native» := true })`, `decide («config» := { native := true })`)
     - Any `(native := <expr>)` of **arbitrary parenthesis nesting depth** whose RHS is not strictly `false` or `Bool.false` (modulo balanced outer parens), including `(native := true)`, `(native := Bool.true)`, `(native := ((true)))`, `(native := !false)`, `(native := (false || (true)))`, `(native := false) +native`, and nested `(kernel := (by decide+native))`
     - Any `(config := <expr>)` fail-closed outside plain `{ ... }` record literals (unwrapping balanced whitespace & matched `(...)`, rejecting inner `{` / `}`, `\bwith\b` record updates, positional/anonymous/dot/qualified constructors `⟨false, true, false, false⟩` / `.mk` / `DecideConfig.mk`, indirect variable references `config := c`, field punning `{ native }`, and custom `:` / `,` infix operators like `{ native := false :+ false }` or `{ native := false ,+ false }`), requiring every `native` field inside `{ ... }` to satisfy `_is_lean4_native_rhs_false_span` and terminate cleanly at `}` or `, <next_field> :=` / trailing `,`
     - Bound/ascribed `DecideConfig` / `Decide.Config` records (`def cfg : DecideConfig := { native := true }`, `def c : DecideConfig := { native := (true : Bool) }`, `({ native := true } : Lean.Elab.Tactic.DecideConfig)`, `{ native := !false : DecideConfig }`)
   - Verified directly against Lean `4.36.0` with `#print axioms`: all `12/12` native-enabling escape variants tested in R6 (all `4` guillemet escapes, all `5` positional/constructor/indirect-variable/`with` escapes, field-punning `{ native }`, and custom `:+` / `,+` infix escapes) compile with `rc=0`, add `t._native.decide.ax_1_1`, and are flagged `LEAN4_DECIDE_NATIVE`, whereas all clean controls (`decide`, `decide +kernel`, `(native := false)`, `(native := ((Bool.false)))`, `(config := {})`, `(config := { kernel := true })`, `(config := { native := false, })`, `(config := (({ native := ((Bool.false)) })))`, `(config := { «native» := «Bool».«false» })`, and `def f (decide : Nat) : Nat := decide+1`) report zero axioms and stay clean (`0` FP).
   - Replaced quadratic `cleaned[:ds].count("\n")` finding-line computation with a strictly monotonic $O(n)$ line cursor + bounded excerpt slice (`27.9×` speedup on `nested_cfg_6000`: `1,923 ms -> 61.71 ms`). Linear-time stress checks confirm `brace_20000` (`17.50 ms`), `native_false_8000` (`168.66 ms`), `deep_parens_5000` (`7.12 ms`), `deep_cfg_parens_5000` (`5.27 ms`), `nested_cfg_6000` (`61.71 ms`), `nested_cfg_paren_4000` (`44.13 ms`), and `nested_cfg_brace_4000` (`47.19 ms`) all run cleanly in `< 200 ms`.

4. **Optional Nit #1 (`aletheia/audit_check.py` — mode-000 root directory):**
   - After `lstat`/`stat` confirms a directory root, `run_audit_check` opens `os.scandir(root)` under `try/except OSError` and raises `AletheiaError("TARGET_UNREADABLE", ...)` instead of leaking a raw `PermissionError`. Covered in `test_03_audit_check_target_root_symlink_fifo_and_unreadable`.

5. **Optional Nit #2 (`aletheia/gates_v2.py` — canonical rational unit denominators):**
   - Non-ASCII Unicode digits were already rejected via `_is_clean_ascii` (`32 <= ord(ch) <= 126` + `_ASCII_DIGITS`).
   - Added `if den == 1: raise ValueError("RATIONAL_UNIT_DENOMINATOR")` in `_parse_exact_rational` so `"3/1"`, `"0/1"`, and `"-5/1"` are rejected, making `_parse_exact_rational` bijective with `_fmt_q` and `domains/computer-science-and-systems.md:36`.
   - Updated the sole `"-5/1"` test literal in `tests/test_gates_v2_r5.py` to `"-5"` and added `test_12_canonical_rationals_strict_types_and_depth_bounds` so CI's `tests.test_gates_v2_r5`-only mutation gate covers every guard in `aletheia/gates_v2.py`.

6. **Pre-existing bug (`aletheia/audit_check.py` — plain-string backslash-newline line drift):**
   - Fixed the plain-string `in_str` escape branch (`out.append(" \n" if nxt == "\n" else "  ")`), matching the interpolated-string branch so findings after `'def x := "\\\n"'` report accurate line numbers (verified valid in Lean `4.36.0`).

### Verification Summary (`3b0ff8ea`)

- **CI-exact `aletheia mutate aletheia/gates_v2.py`** (`--test-cmd "python3 -B -m unittest tests.test_gates_v2_r5" --work-root . --add-cwd --max-mutants 0`): **`234/234` (`100.0%`, `survived=0`, `truncated=False`, `verdict=PASS`)**.
- **`aletheia mutate aletheia/audit_check.py`** (`--max-mutants 0`): **`0` diff-line survivors** (`132` mutants, `truncated=False`).
- **Exhaustive diff-line AST `BoolOp` + `Compare` sweep:**
  - `aletheia/audit_check.py` (R6 diff `3b0ff8ea` vs `24ef5523`): **`15/15` `BoolOp` + `9/9` `Compare`** (`0` survivors); R5 (`16/16` + `28/28`) and R4 cumulative lines preserved (`0` survivors).
  - `aletheia/gates_v2.py`: **`26/26` `BoolOp` + `21/21` `Compare`** (`0` survivors, untouched from `5e87c179`).
- **4-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `tests/test_lean_and_gates_hardening.py`: `7/7 OK` ×4
  - `tests/test_gates_v2_r5.py`: `12/12 OK` ×4
  - `tests/run_all.py`: **`176/176 OK` ×4**, bit-identical stdout (`sha256=76504c3da61d0401d4340b2ce4c95a0c18618c98ab507b01f4e0d6be0664cc2a`), `mutation_self_check_r5` `13/13`, `self_audit_r1_r4` `PASS` (`0` bare `assert`s)
  - `examples/worked_resonance_cycle/run_demo.py`: bit-identical stdout ×4 (`sha256=0d34af2f39fb19fea39fc3c2b01b980141428bec404118cb75febe944bc1c3be`)
- **`aletheia audit-check . --strict-ancestors --scripts tests/run_all.py examples/worked_resonance_cycle/run_demo.py`**: **`PASS`** (`136` files, `2/2` R4, `0` failures); isolated 4-file `--strict-ancestors --safety-scan`: **`PASS`** (`4` files, `0` findings).
- **Clean merge:** `git merge-tree --write-tree` `RC=0` against `origin/main @ e750006f`, `origin/pr/31 @ adc0645f`, `origin/pr/32 @ 8b1e49c1`, PR `#35` R6 (`3f9e86ed`), PR `#57` (`f4745ec9`), and PR `#58` (`0ea4e576`).
