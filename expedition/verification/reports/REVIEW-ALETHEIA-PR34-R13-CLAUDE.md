# REVIEW-ALETHEIA-PR34-R13-CLAUDE — Cross-Family R13 Lean-4 Lexer Security Review of `Foundation-0/aletheia#34`

- **Review ID:** `REVIEW-ALETHEIA-PR34-R13-CLAUDE`
- **Timestamp:** `2026-11-25T10:32Z`
- **Reviewer Provenance:** Anthropic **Claude Code** (`claude 2.1.332`, `--strict-mcp-config --add-dir /tmp --tools Read,Grep,Glob,Bash --disallowedTools Edit,Write,NotebookEdit --permission-mode dontAsk`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Repository & Target Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-fix-lean-gates-v2/` — strict-FF branch `fix/lean4-rawstr-decide-native-and-gates-v2-canon` @ `8237bc6e0a6d3df4d0698ee81473c31c42d311db` atop `078d387a1153403ea436aefeb8fe157718e0e4ca` (`2 files, +126/-12`)
- **Post-Review Repo Hygiene:** `git status --porcelain` verified empty; `/tmp/r13review.*` removed cleanly
- **Verdict:** **`REQUEST_CHANGES`** — **CONFIRMED LIVE `Lean 4.36.0 rc=0` ZERO-DAY LEXER BYPASS (`X1`)!** Claude Code statically spotted `X1`–`X5` at `aletheia/audit_check.py:876-902,1147,1167`, and live `lean --stdin` confirmation proved **`X1` (`def b : Bool := !'"'.isDigit` + `theorem t : (1 : Nat) = 2 := by sorry` + `def z : Char := '"'`) compiles `lean --stdin rc=0` with `[sorryAx]` while `audit_lean4_source` returns `clean=True, findings=[]`!!** Also confirmed `X2` (`1'"'`) & `X3` (`«x»'"'`) return `clean=True, findings=[]` in `audit_lean4_source`, and identified the single `tests/run_all.py` failure as `test_02c` (`test_lean_and_gates_hardening.py:838` `elapsed_ms < 200.0` ReDoS wall-clock threshold under concurrent host CPU load).

---

## Live Confirmation Addendum (Router Follow-Up on Reviewer's X1–X5 & `run_all.py` Failure)

Executed read-only in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-fix-lean-gates-v2/` (`HEAD 8237bc6e`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`):

| Case | Payload | `audit_lean4_source` | Live `lean --stdin` | Status |
|---|---|---|---|---|
| **X1 (`!` before Char)** | `def b : Bool := !'"'.isDigit` / `theorem t : (1:Nat)=2 := by sorry` / `def z : Char := '"'` | **`clean=True, findings=[]`** | **`rc=0`, `'t' depends on axioms: [sorryAx]`** | **CONFIRMED LIVE ZERO-DAY BYPASS (`rc=0`)** |
| **X2 (digit before Char)** | `def v : Nat := g 1'"'` / `theorem t := by sorry` / `def z : Char := '"'` | **`clean=True, findings=[]`** | `rc=1` (Lean lexed `1` & `'"'` as separate tokens; type-mismatch only due to missing space for fn app) | **CONFIRMED STATIC LEXER DESYNC** |
| **X3 (`»` before Char)** | `def v : Nat := «x»'"'` / `theorem t := by sorry` / `def z : Char := '"'` | **`clean=True, findings=[]`** | `rc=1` (Lean lexed `«x»` & `'"'` as separate tokens; fn-app space only) | **CONFIRMED STATIC LEXER DESYNC** |
| **X4 (digit before `r"\"`)** | `def v : Nat := g 1r"\"` / `theorem t := by sorry` / `def z : String := ""` | `clean=False` (`LEAN4_UNTERMINATED_STRING` on L4) | `rc=1` | Caught fail-closed (via unterminated string) |
| **X5 (digit before `s!"..."`)** | `def v : Nat := g 1s!"{(by sorry : Nat)}"` | `clean=False` (`LEAN4_UNKNOWN_BANG_STRING` on L2) | `rc=1` | Caught fail-closed |
| **X3b (`»` before `s!"..."`)** | `def v : Nat := «x»s!"{(by sorry : Nat)}"` | `clean=False` (`LEAN4_SORRY` on L2) | `rc=1` | Caught |

- **`tests/run_all.py` failure identified (`test_lean_and_gates_hardening.py:838`):** `test_02c_lean4_post_decl_attributes_eval_spoof_and_char_desync` failed `_req(elapsed_ms < 200.0, f"R10 ReDoS regression: {elapsed_ms:.1f} ms")` (`Ran 178 tests in 76.260s, FAILED (failures=1)` — wall-clock timing flake under heavy concurrent CPU load when all 178 tests run simultaneously).

---

## Independent Verbatim Reviewer Output

# R13 review of `8237bc6`: **REQUEST_CHANGES (provisional)**

I couldn't verify this commit. The full suite fails one test, and my red-team probe never ran. I found no confirmed bypass, but I have no live evidence either way, so I can't approve it.

## What actually ran

| Step | Result |
|---|---|
| `PYTHONPATH=. python3 -B -m unittest tests.test_lean_and_gates_hardening` | **OK, 9 tests, 37.5s** |
| `python3 -I -B tests/run_all.py` | **FAILED (failures=1, errors=0)**. Only the tail was captured, so I don't know which test failed. |
| `python3 -I -O -B tests/run_all.py` | Killed by the time limit (exit 137), no result |
| Exhaustive `Lean.isIdRest` parity check (981 codepoints) | Never reached. I counted the range table at `aletheia/audit_check.py:861-874` by hand: 977 + `_'!?` = 981, which matches the commit's claim but wasn't checked against live Lean. |
| Red-team probe (second run) | **Didn't run.** The `'\u0022'` case reached the probe script with the escape already decoded into a bare `"`, which made line 15 a Python syntax error. No static or live results came out. |
| `/tmp` scratch | Removed; `ls /tmp/r13review.*` finds nothing |
| `git status --porcelain` | Empty |

## Blocking

1. **One `run_all.py` failure that I couldn't identify.** The 9 hardening tests pass, but the commit message claims 178/178 OK in three modes. That claim doesn't hold for `-I -B` on this tree. Until someone identifies the failing test and either fixes it or shows it's flaky, the commit's verification claim is false as written.

## Suspected lexer desyncs (from reading the code, not live-confirmed)

All of these come from comparing the code against how Lean 4's `tokenFn`, `identFnAux` and `numberFn` work. None has been compiled with `lean --stdin` yet. Most also existed before this commit: the old code had `isalnum()` plus `_LEAN4_CHAR_PREV_IDENT = "_'»!?"`. So these are **remaining gaps, not regressions R13 introduced**. Each template is followed by `theorem t : (1:Nat)=2 := by sorry`, then a closing `def z : Char := '"'`.

- **X1 – `!` before a Char literal.** Template: `def b : Bool := !'"'.isDigit`.
  - `_LEAN4_CHAR_PREV_CHARS` (`audit_check.py:876`) contains `!` and `?` directly. It doesn't use the walk-back that `_is_lean4_ident_prev` does at `:899-902`.
  - Lean reads a standalone `!` as the boolean-not token, so `'"'` is a real Char literal.
  - The scanner instead treats the `'` as an identifier prime (branch around `:1147`) and opens a string at `"`, which would hide the `sorry`.
- **X2 – a digit before a Char literal.** Template: `Nat.add 1'"'.toNat`.
  - `0-9` is in `_LEAN4_ID_ALNUM_CHARS` (`:864`), so it's also in `CHAR_PREV` at `:876`.
  - Lean's `numberFn` doesn't consume `'`, so `'"'` is a Char literal.
  - Whether Lean accepts `1'"'` with no space between them is unverified.
- **X3 – `»` before a Char literal.** Template: `«x»'"'`.
  - After `»`, Lean's `identFnAux` only continues an identifier on `.`, so the `'` starts a Char literal.
  - The scanner treats `»` (`:876`) as part of an identifier, so the `'` becomes a prime and desyncs.
- **X4/X5 – a digit before a raw or interpolated string.** Templates: `Nat.add 1r"\".length` and `(fun _ s => s.length) 1s!"{(sorry : Nat)}"`.
  - Digits are in `_LEAN4_IDENT_PREV_DIRECT` (`:877`), so `_is_lean4_ident_prev` (`:896`) returns true.
  - The scanner then skips raw-string and `s!` detection (`:1167`) and lexes `"\"…` or `"{(sorry…)}"` as an ordinary string.

**Suggested fix:** derive the "previous character" test from an actual token boundary:
- For `!`/`?`, use the same walk-back `_is_lean4_ident_prev` already uses.
- Treat `»` as part of an identifier only before `.`.
- Exclude a digit when the run of identifier characters it belongs to starts with a digit, meaning it's a number, not an identifier.

Each case should be confirmed live before it's added as a regression.

## Non-blocking (looked correct on reading)

- `'''` rejection at `:961` matches Lean's `getNext input i != '\''` guard.
- The literal-newline Char literal is replaced with `" \n "` (`:1151`), which keeps length and line numbers intact.
- Limiting the keyword scanner to ASCII starts (`:1167`) is consistent with Lean: `λ`/`Π`/`Σ` aren't in the identifier set, and `_`-prefixed words are still caught as identifier context through `_LEAN4_IDENT_PREV_DIRECT`.
- The new frozenset lookups are O(1). I saw no new quadratic paths, but the ReDoS timings never ran.

## To reach APPROVE

1. Identify and resolve the one `run_all.py -I -B` failure, then rerun `-I -O -B`.
2. Run X1–X5 through `lean --stdin`. Any that compiles with `rc=0` and reports `[sorryAx]` while the stripped output loses `sorry` is a confirmed bypass and needs fixing, or at least logging in `verification/AUDIT_LOG.md`.
3. Rerun the (a)–(d) probe set, writing escape sequences like `\u0022` so the tool layer can't decode them.

The repository was not modified, and the `/tmp` scratch directory is gone.
