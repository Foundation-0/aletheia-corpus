Thanks `@orda-aska` for the sharp R2 review — every must-fix item, both optional nits, the pre-existing plain-string line-continuation bug, and the post-`#46`/`#49` merge conflict on `aletheia/audit_check.py` are now resolved in commits `e90a825d` (merge of `main @ e750006f` preserving `#46`/`#49`'s `run_audit_check` docstring alongside `#34`'s target-root `lstat` checks), `dfd46630` (R3 review closures & tests), and `5e87c179` (R4 hardening for zero-space `decide` flag chaining, non-`false` `(native := <expr>)`, and flat `{ ... }` `DecideConfig` linear-time scanning).

### Review Item Closures

1. **Must-Fix #1 (`aletheia/audit_check.py` — interpolated string prefix check):**
   - Restricted interpolated-string openings to standalone `s`, `m`, or `f` immediately preceding `!"` using full Lean 4 identifier characters (`_LEAN4_IDENT_EXTRA = "_.'!?"`, checking `i >= 1 and source[i - 1] in "smf" and (i == 1 or not (source[i - 2].isalnum() or source[i - 2] in _LEAN4_IDENT_EXTRA))`).
   - Verified directly against Lean `4.36.0`: `panic!"bad {sorry} state"` compiles with zero `sorry` warning (plain string, not interpolated), whereas `panic!"{"` followed by `theorem t : False := sorry` and `def b := "}"` compiles with `warning: declaration uses 'sorry'` on line 2, and `s!"{(sorry : Nat)}"`, `f!"{(sorry : Nat)}"`, and `m!"{(sorry : Nat)}"` (under `import Lean`) all report `sorry`.
   - Regression tests in `tests/test_lean_and_gates_hardening.py` cover `foo!"{"`, `panic!"{"`, `foos!"{"`, `Foo.s!"{"`, col-0 `!"{"`, `f!"{sorry}"`, and clean controls `panic!"bad {sorry} state"`, `s "hello {sorry}"`, `s!x`, and `x!"bad {sorry} state"`.

2. **Must-Fix #2 (`aletheia/audit_check.py` — `r"` raw-string boundary check):**
   - Extended the preceding-character guard on `r"` / `r#..."` from `isalnum() or "_"` to `isalnum() or ch in _LEAN4_IDENT_EXTRA` (`_.'!?`), preventing lexer desync on `Foo.r"\""`, `foo'r"\""`, `foo!r"\""`, and `foo?r"\""`.
   - Regression test confirms `def a := Foo.r"\""\ntheorem t : False := sorry\ndef b := "\""` reports `LEAN4_SORRY` on line 3.

3. **Must-Fix #3 (`aletheia/audit_check.py` — `LEAN4_DECIDE_NATIVE` config & flag syntax):**
   - Replaced the single-shape regex with a linear-time two-stage detector (`_LEAN4_DECIDE_RUN_RE` + `_LEAN4_DECIDE_NATIVE_ITEM_RE` + `_is_lean4_native_rhs_false`) plus `_LEAN4_DECIDE_CONFIG_BIND_RE` (using flat `[^}{]*` record scans and deduplicated against inline `decide` spans), catching:
     - `decide +native`, `decide +revert +native`, `decide -revert +native`, `decide (kernel := false) +native`, and zero-space flag chains (`decide (kernel := false)+native`, `decide +revert+native`)
     - Any `(native := <expr>)` or `{ ... native := <expr> ... }` whose RHS is not strictly `false` or `Bool.false` (modulo balanced outer parens), including `(native := true)`, `(native := Bool.true)`, `(native := (true))`, `(native := !false)`, `(native := false || true)`, `(config := { native := Bool.true })`, and `(native := false) +native`
     - Bound/ascribed `DecideConfig` / `Decide.Config` records (`def cfg : DecideConfig := { native := true }`, `({ native := true } : Lean.Elab.Tactic.DecideConfig)`, `{ native := !false : DecideConfig }`)
   - Verified directly against Lean `4.36.0` with `#print axioms`: all native-enabling forms add the `t._native.decide.ax_1_1` trust axiom, whereas `decide`, `decide +kernel`, `decide (native := false)`, `decide (native := Bool.false)`, and `decide (native := (false))` report `'t' does not depend on any axioms` and stay clean in the scanner.
   - Linear-time ReDoS timing regression tests verify `"{ " * 5000` (`~5 ms`), `"{ native := false " * 2000` (`~22 ms`), and `"DecideConfig " * 2000` (`~13 ms`) all finish well under `50 ms`.

4. **Optional Nit #1 (`aletheia/audit_check.py` — mode-000 root directory):**
   - After `lstat`/`stat` confirms a directory root, `run_audit_check` opens `os.scandir(root)` under `try/except OSError` and raises `AletheiaError("TARGET_UNREADABLE", ...)` instead of leaking a raw `PermissionError`. Covered in `test_03_audit_check_target_root_symlink_fifo_and_unreadable`.

5. **Optional Nit #2 (`aletheia/gates_v2.py` — canonical rational unit denominators):**
   - Non-ASCII Unicode digits were already rejected via `_is_clean_ascii` (`32 <= ord(ch) <= 126` + `_ASCII_DIGITS`).
   - Added `if den == 1: raise ValueError("RATIONAL_UNIT_DENOMINATOR")` in `_parse_exact_rational` so `"3/1"`, `"0/1"`, and `"-5/1"` are rejected, making `_parse_exact_rational` bijective with `_fmt_q` and `domains/computer-science-and-systems.md:36`.
   - Updated the sole `"-5/1"` test literal in `tests/test_gates_v2_r5.py` to `"-5"` and added `test_12_canonical_rationals_strict_types_and_depth_bounds` so CI's `tests.test_gates_v2_r5`-only mutation gate covers every guard in `aletheia/gates_v2.py`.

6. **Pre-existing bug (`aletheia/audit_check.py` — plain-string backslash-newline line drift):**
   - Fixed the plain-string `in_str` escape branch (`out.append(" \n" if nxt == "\n" else "  ")`), matching the interpolated-string branch so findings after `'def x := "\\\n"'` report accurate line numbers (verified valid in Lean `4.36.0`).

### Verification Summary (`5e87c179`)

- **CI-exact `aletheia mutate aletheia/gates_v2.py`** (`--test-cmd "python3 -B -m unittest tests.test_gates_v2_r5" --work-root . --add-cwd --max-mutants 0`): **`234/234` (`100.0%`, `survived=0`, `truncated=False`, `verdict=PASS`)**.
- **`aletheia mutate aletheia/audit_check.py`** (`--max-mutants 0`): **`0` diff-line survivors** (`truncated=False`).
- **Exhaustive diff-line AST `BoolOp` + `Compare` sweep:**
  - `aletheia/audit_check.py`: **`38/38` `BoolOp` + `29/29` `Compare`** (`0` survivors).
  - `aletheia/gates_v2.py`: **`26/26` `BoolOp` + `21/21` `Compare`** (`0` survivors).
- **4-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `tests/test_lean_and_gates_hardening.py`: `7/7 OK` ×4
  - `tests/test_gates_v2_r5.py`: `12/12 OK` ×4
  - `tests/run_all.py`: **`176/176 OK` ×4**, bit-identical stdout (`sha256=76504c3da61d0401d4340b2ce4c95a0c18618c98ab507b01f4e0d6be0664cc2a`), `mutation_self_check_r5` `13/13`, `self_audit_r1_r4` `PASS` (`0` bare `assert`s)
  - `examples/worked_resonance_cycle/run_demo.py`: bit-identical stdout ×4 (`sha256=0d34af2f39fb19fea39fc3c2b01b980141428bec404118cb75febe944bc1c3be`)
- **`aletheia audit-check . --scripts tests/run_all.py examples/worked_resonance_cycle/run_demo.py`**: **`PASS`** (`136` files, `2/2` R4, `0` findings); isolated 4-file `--strict-ancestors --safety-scan`: **`PASS`** (`0` findings).
- **Clean merge:** `git merge-tree --write-tree` `RC=0` against `main @ e750006f`.
