Refs #13.

## Summary

Hardens `aletheia/audit_check.py` and `aletheia/gates_v2.py` (`4` files, `+2237/-81` vs merge-base `c719d1bc`: `aletheia/audit_check.py` (`+562/-63`), `aletheia/gates_v2.py` (`+41/-16`), `tests/test_gates_v2_r5.py` (`+87/-2`), `tests/test_lean_and_gates_hardening.py` (`+1547/-0`); zero workflow edits) while maintaining strict 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`):

1. **Lean 4 Static Audit Hardening (`aletheia/audit_check.py`):**
   - Exact Lean 4.36.0 `Lean.isIdFirst` (`935` codepoints) and `Lean.isIdRest` (`981` codepoints) token-state (`in_ident`) lexing.
   - Exact per-base numeric and scientific literal lexing (`0b`/`0B` binary `[01_]`, `0o`/`0O` octal `[0-7_]`, `0x`/`0X` hex `[0-9a-fA-F_]`, decimal & scientific `[eE][+-]?[0-9][0-9_]*` including `1.e3`), blanking standalone numeric literals to spaces so line/column offsets are preserved AND immediately adjacent forbidden tokens (`by iterate 1sorry`, `1admit`, `0x1sorry`, `0b1admit`, `0o1admit`, `1e3sorry`, `1native_decide`, `1decide +native`, `2sorryAx`) always preserve word boundaries, while malformed exponents (`1e+sorry`, `1e_3`, `1.5.e3`) fail closed and projections / prime identifiers (`p.1`, `h'.1`, `x'1e3'`, `x'0x1'`) stay clean.
   - 0-hash and `#`-delimited raw string lexing (`r"..."`, `r#"..."#`), stack-based interpolated string lexing (`s!"..."`, `f!"..."`, `m!"..."`, `println!`, `dbg_trace`, `throwError`, `Macro.trace[...]`), fail-closed `LEAN4_UNKNOWN_BANG_STRING` for unknown `ident!"..."`, exact `Char` literal lexing (including literal-LF `'\n'`, `'\x27'`, `'\u0027'`, `'"'`), and exact newline preservation on multiline string escapes.
   - Single-pass `O(n)` balanced-paren `LEAN4_DECIDE_NATIVE` scanner covering `decide +native`, multi-flag `[+-]` variants, `(native := true)`, and `(config := { ... })` records while keeping plain `decide`, `decide +kernel`, `decide -revert`, and `native := false` clean.
   - Hard-fail detection for `sorry`, `admit`, `sorryAx`, `mkSorry`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`, `debug.skipKernelTC`/`byAsSorry`/`proofAsSorry`/`terminalTacticsAsSorry`, output-spoofing/early-exit commands (`#eval`, `#eval!`, `#reduce`, `#guard_msgs`, non-`axioms` `#print`, `#exit`, `run_cmd`, `run_meta`, `initialize`, `builtin_initialize`), FFI/IO escapes (`dbgTrace*`, `dbgSleep`, `dbgStackTrace`, `panic!`, `unreachable!`, `@[export]`, `@[init]`, `@[builtin_init]`, `opaque`), and meta/syntax/elaborator escapes (`syntax`, `declare_syntax_cat`, `macro`, `notation`, `prefix`/`infix`/`postfix`, `@[term_elab|command_elab|tactic|macro]`).
2. **Audit Target-Root Fail-Closed Checks (`aletheia/audit_check.py` — Refs #13):**
   - Explicitly refuses symlinked target roots (`TARGET_IS_SYMLINK`) and unreadable target roots including mode-`000` directories (`TARGET_UNREADABLE`, never raw `PermissionError`), while preserving `TARGET_NOT_FOUND` and `TARGET_NOT_REGULAR` (FIFOs, devices).
3. **Strict `gates_v2` Typing, Canonical Rationals & Bounded-Depth Float Walk (`aletheia/gates_v2.py` — Refs #13):**
   - Tightened `_is_strict_int` to strict `type(value) is int` (blocking `bool`, `IntEnum`, and `int` subclasses) and `_is_clean_ascii` / `_is_lower_hex` to strict `type(value) is str` (blocking `str` subclasses).
   - Enforced strict canonical reduced ASCII rationals in `_parse_exact_rational` (bijective with `_fmt_q`: rejects `2/4`, `01`, `-0`, `-0/1`, `0/2`, `1/02`, `3/1`, `0/1`, `-5/1`, `> 1000`-digit components, and subclasses; updated `tests/test_gates_v2_r5.py` fixtures accordingly).
   - Replaced recursive float checking with iterative bounded-depth `_verify_no_floats` (`MAX_CONTAINER_DEPTH = 64` raising typed `AletheiaError("MAX_DEPTH_EXCEEDED")`, zero raw `RecursionError`), also enforced in `_parse_strict_json_bytes`.
4. **Regression & Live-Compiler Suite (`tests/test_lean_and_gates_hardening.py`):**
   - Added zero-bare-assert regression, anti-ReDoS (`process_time()`), target-root, `gates_v2`, and live `Lean 4.36.0` compiler-witness tests (`test_02d_live_lean4_compiler_witnesses`, explicitly calling `self.skipTest("lean binary not on PATH")` when `lean` is not installed so skips are loud and 3-mode R4 skip-count parity holds).

## Reproducible Verification (Head `86a4e1386651`)

All commands below were executed directly against head `86a4e1386651`:

- **3-Mode Isolated R4 Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `python3 <flags> tests/test_lean_and_gates_hardening.py`: **`9/9 OK ×3`** with `Lean 4.36.0` on `PATH`; with `lean` removed from `PATH`, `run_r4_script_check` reports `passed=true, skip_parity=true` (`9` ran, `1` uniform skip across all 3 modes).
  - `python3 <flags> tests/run_all.py`: **`178/178 OK ×3`** (`0`-byte stdout diff, `test_28_r4_is_three_modes_everywhere_it_is_stated ... ok`, `mutation_self_check_r5: 13/13 (100.0%)`, `aletheia_pkg_passed=true`, `tests_passed=true`, `bare_asserts=0`).
- **Full Mutation Suite (`aletheia/gates_v2.py`):**
  - `python3 -B -W error -m aletheia mutate aletheia/gates_v2.py --test-cmd "python3 -B -m unittest tests.test_gates_v2_r5" --work-root . --add-cwd --max-mutants 0`: **`234/234` killed (`100.0%`, `0` survived, `null_mutant=passed`)**.
  - *(Note: Earlier revision notes referenced ad-hoc diff-line `BoolOp`/`Compare` mutation scripts outside this repository; those external scripts are not part of the reproducible receipt set above.)*
- **Audit, Corpus Non-FP & Twin-Coherence:**
  - `python3 -B -W error -m aletheia audit-check . --lean-audit --scripts tests/run_all.py tests/test_lean_and_gates_hardening.py examples/worked_resonance_cycle/run_demo.py`: **`PASS`** (`files_scanned=136`, `r4_scripts_passed=3/3`, `bare_assert=0`, `leak=0`, `crlf=0`, `pycache=0`).
  - `python3 -B -W error -m aletheia audit-check <file> --strict-ancestors --safety-scan` on all `4` modified files: **`PASS ×4`** (`0` findings).
  - Zero-FP check of `audit_lean4_directory` over current `origin/main` (`214cff65`) `evidence/` `.lean` tracks: **`0` findings**.
  - `python3 -B -W error -m aletheia twin-check`: `aletheia.cites_known_audits` **`OK`** (`cited_distinct=69`, `known=69`, `pending=0`, `unknown=0`; overall `twin-check` exits `rc=1` against a stale local sibling `cave-expedition` checkout where `cave.*`/`twin.*` checks show pre-existing sibling drift unrelated to this PR).
- **Mergeability (`git merge-tree --write-tree`):** exits **`0`** cleanly against `origin/main` (`214cff65`) and open PRs `#31`, `#32`, `#35`, and `#58`.
