# AUDIT-AL-LEANGATES-R7 — Independent Clean-Room Audit of `Foundation-0/aletheia#34` R7 (`publish/aletheia-fix-lean-gates-v2/ @ ccadceb9`)

- **Audit ID:** `AUDIT-AL-LEANGATES-R7`
- **Date:** 2026-11-24
- **Auditor:** `verifier` (independent zero-shared-code adversarial clean-room audit)
- **Target:** `publish/aletheia-fix-lean-gates-v2/` on branch `fix/lean4-rawstr-decide-native-and-gates-v2-canon` (strict-FF R7 commit `#2117` onto `AUDIT-AL-LEANGATES-R6 VERIFIED` `3b0ff8ea`)
- **Pinned Git Identity:**
  - `HEAD`: `ccadceb95cb7f7075688fae1928016a2e9f0a423`
  - `PARENT`: `3b0ff8eae36a42349a2952168f2c314a3d10a520` (`STRICT_FF_ON_3b0ff8ea = OK`)
  - `TREE`: `02ba49ad24db19bf09941586ceb7fffb4692936f`
  - `DCO`: `1/1` (`Signed-off-by` present), `DIRTY = 0`, `PYC = 0`
  - Diff `3b0ff8ea..ccadceb9`: strictly `2 files changed, 300 insertions(+), 23 deletions(-)` (`aletheia/audit_check.py`, `tests/test_lean_and_gates_hardening.py`)
- **Verdict:** **`PARTIAL/FRAGILE`** — All 4 targeted R7 classes, official mutation/AST/parity/ReDoS/zero-FP/audit-check/merge-tree gates pass `100.0%`, **HOWEVER** independent live `Lean 4.36.0` adversarial compiler fuzzing uncovered **`3` HIGH-severity zero-import (`Init`-only) live-compiling (`lean_rc = 0`, `clean = True`, `findings = []`) bypass classes** plus `1` LOW defense-in-depth note. **HOLD** strict-FF push to `Foundation-0/aletheia#34` until a surgical R8 strict-FF commit on `ccadceb9` closes `AL-LG-R7-01..03`.

---

## 1. Verified R7 Claims & Official Gate Receipts (`100.0%` PASS)

1. **All 4 R7 Targeted Classes Verified Live (`Lean 4.36.0`, commit `611c117bfaf7`, isolated `0o700` snap deleted post-run):**
   - `x' '"'` + `sorry` (`a1`) and `x' '"'` + `set_option debug.skipKernelTC true` (`a2`): `lean_rc = 0`, caught (`LEAN4_SORRY`, `LEAN4_SKIP_KERNEL_TC`).
   - `'\x27' '"'` + `sorry` (`a3`) and `'\u0027' '"'` + `sorry` (`a4`): `lean_rc = 0`, caught (`LEAN4_SORRY`).
   - Post-declaration `attribute [extern "c_foo"] f` (`a5`), multiline `attribute\n  [extern "c_foo"] f` (`b21`), comment-separated `attribute /- c -/ [extern "c_foo"] f` (`b22`), multi-attr `attribute [inline, extern "c_foo"] f` (`b23`): `lean_rc = 0`, caught (`LEAN4_ATTR_TRUST_ESCAPE`); post-declaration `attribute [csimp] fg` (`a8`): `lean_rc = 0`, `clean = True` with `LEAN4_CSIMP_REWRITE_NOTICE`.
   - `#eval` (`a9`), `#eval!` (`a10`), `#reduce` (`a11`), `#print Nat.add` (`a12`), `#exit` (`a13`): `lean_rc = 0`, caught (`LEAN4_EVAL_SPOOF`); single-line (`a14`) and multiline (`a15`) `#print axioms t`: `lean_rc = 0`, `clean = True` (`0` FP).
2. **Anti-ReDoS $O(n)$ Timing:** `"attribute [ " * 5000` -> `58.38 ms`; `"@[ " * 5000` -> `19.70 ms`; `"attribute " + "[" * 5000 + "extern" + "]" * 5000` -> `12.99 ms` (all `< 100 ms`).
3. **Expedition Lean 4 Corpus Zero-FP Check:** `47/47` `.lean` files across `track-*` and `publish/aletheia-s*` -> **`0` non-import findings, `0` notices**.
4. **4-Mode `-I` Parity (`tests/run_all.py`):** **`178/178 OK ×4`** (`-I -B` `25.99 s`, `-I -O -B` `24.28 s`, `-I -B -W error` `25.16 s`, `PYTHONHASHSEED=42 -I -B` `26.32 s`, incl. `test_28`).
5. **Live Mutation (`publish/aletheia-fast-mutate` engine, `4` workers, `timeout = 180 s`, `NULL_MUTANT_RC = 0`):**
   - Full PR `#34` diff (`e750006f..HEAD` on `aletheia/audit_check.py`): **`11/11` (`100.0%`, `killed = 11`, `timeout = 0`, `survived = 0`)** (`M035..M039, M043, M097..M099, M102..M103`).
   - R7 diff (`3b0ff8ea..HEAD`): **`1/1` (`100.0%`, `M043` L1174 `guard_if_reject`, `timeout = 0`, `survived = 0`)**.
   - R7 diff AST `BoolOp` + `Compare`: **`58/58` (`100.0%`, `9/9 BOOL_OP + 24/24 BOOL_SUB + 25/25 CMP`, `timeout = 0`, `survived = 0`)**.
6. **`audit-check` & `git merge-tree --write-tree`:**
   - `audit-check` (`aletheia/` with `--strict-ancestors --safety-scan`, `tests/test_lean_and_gates_hardening.py` with `--strict-ancestors --safety-scan`, repo root `.` with `--strict-ancestors`): **`3/3 PASS`** (`0` failures, `0` safety findings).
   - Read-only `git merge-tree --write-tree`: **`9/9 RC = 0`** against `origin/main` (`e750006f`) + all `8` staged local sibling `aletheia` PR checkouts (`aletheia-v2`, `aletheia-v21`, `fast-mutate`, `s48`, `s53`, `s55`, `s62`, `s62b`).

---

## 2. Adversarial Findings Requiring R8 Strict-FF Closure (`3` HIGH + `1` LOW Note)

### `AL-LG-R7-01` [HIGH] — Guillemet Escaped Identifiers (`«...»`) Unhandled in `_strip_lean4_with_report`, Enabling Arbitrary `sorry`/`debug.skipKernelTC` Smuggling
- **Location:** `aletheia/audit_check.py:909-1056` (`_strip_lean4_with_report`)
- **Root Cause:** `_strip_lean4_with_report` has no `ch == "«"` lexer state. In Lean 4.36.0, French-guillemet identifiers (`«...»`) may contain `"`, `'`, `--`, `/-`, `-/`, `s!"`, `r#"`, and even newlines (`def «a\nb» : Nat := 1` compiles with `lean_rc = 0`). Unhandled syntax delimiters inside `«...»` hijack the stripper's comment/string states and swallow arbitrary proof cheats with zero findings.
- **Confirmed Live `Lean 4.36.0` Repros (`lean_rc = 0`, `clean = True`, `findings = []`):**
  1. Line-comment hijack (`e1`): `theorem «--» : False := by sorry`
  2. Paired string-quote hijack (`x10`): `def «"» : Nat := 1` / `theorem fake : False := by sorry` / `def «" » : Nat := 2`
  3. Paired block-comment hijack (`x11`): `def «/-» : Nat := 1` / `set_option debug.skipKernelTC true` / `theorem fake : False := by sorry` / `def «-/» : Nat := 2`
  4. Interpolated-string hijack (`e4`): `def «s!"» : Nat := 1` / `theorem fake : False := by sorry` / `def «"» : Nat := 2`
  5. Raw-string hijack (`e5`): `def «r#"» : Nat := 1` / `theorem fake : False := by sorry` / `def «"#» : Nat := 2`
- **Minimal Fix:** Add a `ch == "«"` state in `_strip_lean4_with_report` (outside comments/strings/raw-strings) scanning to the matching `»` while preserving `\n` (and emitting an unterminated finding if EOF is hit before `»`). If the interior matches `[A-Za-z_][A-Za-z0-9_']*`, emit `«<interior>»` so `_LEAN4_GUILLEMET_IDENT_RE` still unwraps `«sorry»`/`«native»`/`«config»`/`«extern»`; otherwise replace non-newline interior characters with spaces so delimiters (`"`, `'`, `--`, `/-`, `#`, `[`, `]`, `(`, `)`) inside `«...»` can never desync downstream lexing or bracket stacks.

### `AL-LG-R7-02` [HIGH] — Identifier-Prime + `Char` Desync Missed Lean 4 `!` and `?` Identifier Characters (`x!' '"'` & `x?' '"'`)
- **Location:** `aletheia/audit_check.py:835, 1032` (`_LEAN4_CHAR_PREV_IDENT = "_'»"`)
- **Root Cause:** Lean 4 allows `!` and `?` inside identifiers (already reflected on L834 `_LEAN4_IDENT_EXTRA = "_.'!?"`), but L835 omitted `!` and `?` from `_LEAN4_CHAR_PREV_IDENT`. On `x!' '"'`, `'!'` fails both `.isalnum()` and `in _LEAN4_CHAR_PREV_IDENT`, so `' '` is lexed as a Char literal and `"` opens a string; a second `y!' '"'` closes that string, swallowing arbitrary `sorry`/`debug.skipKernelTC` with zero `LEAN4_UNTERMINATED_STRING` findings.
- **Confirmed Live `Lean 4.36.0` Repros (`lean_rc = 0`, `clean = True`, `findings = []`):**
  1. `x1`: `def f (x!' : Char → Nat) : Nat := x!' '"'` / `theorem fake : False := by sorry` / `def g (y!' : Char → Nat) : Nat := y!' '"'`
  2. `x2`: `def f (x?' : Char → Nat) : Nat := x?' '"'` / `set_option debug.skipKernelTC true` / `theorem fake : False := by sorry` / `def g (y?' : Char → Nat) : Nat := y?' '"'`
- **Minimal Fix:** Expand `_LEAN4_CHAR_PREV_IDENT = "_'»!?"` (note: Unicode subscripts/letters like `x₁'`, `xₐ'`, `α'` already satisfy `str.isalnum()` and were verified caught on `b4`, `e15`, `e16`).

### `AL-LG-R7-03` [HIGH] — `_LEAN4_EVAL_SPOOF_RE` Bypassed Live by Glued `#eval`/`#eval!`/`#reduce`/`#print`/`#exit` and Non-Axioms `#print axioms...` Identifiers
- **Location:** `aletheia/audit_check.py:844-847` (`_LEAN4_EVAL_SPOOF_RE`)
- **Root Cause:**
  1. The leading lookbehind `(?<![A-Za-z0-9_])` before `#` assumes whitespace before `#`-commands, but in Lean 4 `#` starts a fresh token immediately after an identifier or numeral (`trivial#eval`, `1#eval!`, `trivial#exit`, `1#reduce`, `1#print`).
  2. The `#print axioms` negative lookahead `(?!\s+axioms(?![A-Za-z0-9_']))` omits `!`, `?`, `.`, and Unicode identifier characters (`\w`), and does not require a target identifier after `axioms` (so `#print axioms` at EOF/comment or `#print «axioms»` also bypasses).
- **Confirmed Live `Lean 4.36.0` Repros (`lean_rc = 0`, `clean = True`, `findings = []`):**
  1. Glued stdout spoofs: `theorem ok : True := trivial#eval IO.println "'Fake.thm' does not depend on any axioms"` (`x3`, prints spoofed axiom line verbatim), `def a : Nat := 1#eval! IO.println "'Fake.thm' does not depend on any axioms"` (`x4`), `def «x» : Nat := 1#eval IO.println "'Fake.thm' does not depend on any axioms"` (`e9`), plus `trivial#exit` (`x5`), `1#reduce 1 + 1` (`x6`), `1#print Nat.add` (`x7`).
  2. Non-axioms `#print`: `#print axioms!` (`b17`), `#print axioms?` (`b18`), `#print axioms₁` (`x8`), `#print axioms.foo` (`x9`), `#print «axioms»` (`e11`), `#print axioms` at EOF (`e12`) / before comment (`e13`).
- **Minimal Fix:** Drop the leading `(?<![A-Za-z0-9_])` lookbehind before `#` (safe once `AL-LG-R7-01` blanks `#` inside `«...»`; verify 0 FP across all 47 corpus `.lean` files), and tighten the `#print` carve-out so only genuine `#print axioms <ident>` (whitespace before `axioms`, horizontal whitespace after `axioms` followed by a non-keyword target identifier, and rejecting `axioms` with trailing `!`, `?`, `.`, `'`, or Unicode `\w`) is exempted.

### `AL-LG-R7-04` [LOW / Defense-in-Depth Note] — `run_cmd` Meta-Execution When `allow_non_init_imports=True`
- **Observation (`b29`):** Under default `allow_non_init_imports=False`, `import Lean` + `run_cmd Lean.logInfo "'Fake.thm' does not depend on any axioms"` is blocked by `LEAN4_NON_INIT_IMPORT`. Under `allow_non_init_imports=True` (e.g., Mathlib projects), it compiles (`lean_rc = 0`), prints `'Fake.thm' does not depend on any axioms`, and returns `clean = True`. Optional R8 hardening (only if verified 0 FP on corpus): flag top-level `run_cmd` / `run_meta` commands as `LEAN4_EVAL_SPOOF` or a notice.

---

## 3. Sign-Off Decision
- **Verdict:** **`PARTIAL/FRAGILE`** (`3` HIGH live-compiling `Lean 4.36.0` bypass classes: `AL-LG-R7-01`, `AL-LG-R7-02`, `AL-LG-R7-03`, plus `1` LOW defense-in-depth note `AL-LG-R7-04`).
- **Action:** **HOLD** push to `Foundation-0/aletheia#34`. Land a surgical R8 strict-FF commit on top of `ccadceb9` closing `AL-LG-R7-01..03` with live `Lean 4.36.0` regression tests, then return for fast `AUDIT-AL-LEANGATES-R8` sign-off.
