# REVIEW-ALETHEIA-PR34-R13B-CLAUDE — Cross-Family R13b Lean-4 Lexer Sign-Off of `Foundation-0/aletheia#34`

- **Review ID:** `REVIEW-ALETHEIA-PR34-R13B-CLAUDE`
- **Timestamp:** `2026-11-25T10:54Z`
- **Reviewer Provenance:** Anthropic **Claude Code** (`claude 2.1.332`, `--strict-mcp-config --add-dir /tmp --tools Read,Grep,Glob,Bash --disallowedTools Edit,Write,NotebookEdit --permission-mode dontAsk --effort high`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Repository & Target Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-fix-lean-gates-v2/` — strict-FF branch `fix/lean4-rawstr-decide-native-and-gates-v2-canon` @ `bb594dd1daed8a9106a1cc03f0770bd582bac92c` atop `078d387a1153403ea436aefeb8fe157718e0e4ca` (`2 files, +213/-52`)
- **Post-Review Repo Hygiene:** `git status --porcelain` verified empty (`HEAD bb594dd1daed8a9106a1cc03f0770bd582bac92c` untouched; `/tmp/r13b_rt_*` removed cleanly)
- **Verdict:** **`APPROVE`** — Zero blocking issues. Verified `X1` (`!'"'`, `!!'"'`, `s!"{if !'}'...}"` live `rc=0` `[sorryAx]`) and `X2`–`X5` ALL closed cleanly by strictly `O(1)` `in_ident` state (`935` `isIdFirst`, `981` `isIdRest` exact Lean 4.36.0 parity), `178/178` `tests/run_all.py` OK (zero `test_02c` flake), `9/9` hardening tests OK, `0` new live `rc=0` bypasses, `0` FP on clean controls, linear-time scaling (`~112 ms` worst case at 20k repeats). Unlocks immediate strict-FF push to `Foundation-0/aletheia#34`!

---

## Independent Verbatim Reviewer Output

**Verdict: APPROVE.** I found no blocking issues. I found two weaker spots in the lexer, but I couldn't show either one compiling in Lean, so neither blocks this commit. I could not reproduce the commit message's claim that X2–X5 compile with `rc=0` (details below).

### What I checked
- **The diff:** Reviewed all changes in `aletheia/audit_check.py`:
  - identifier character sets at `:862-883`
  - `in_ident` set up at `:992` and cleared at each token break (`:1060-1135`, `:1175`)
  - `<ident>!"` check at `:1120`
  - Char literal check at `:1147`
  - number scanner at `~:1157-1168`
  - `ident_prev` at `:1169` and per-character state update at `:1215`
  Re-derived both counts from Lean's `isLetterLike` and `isSubScriptAlnum` definitions (935 and 981). The old backward-scanning helper `_is_lean4_ident_prev` is gone, so each character now costs O(1).
- **Tests:**
  - `PYTHONPATH=. python3 -B -m unittest tests.test_lean_and_gates_hardening`: 9 tests, OK.
  - `python3 -I -B tests/run_all.py`: **178 tests, OK**. `test_02c` passed and didn't flake.

### Live probes (Lean 4.36.0, `lean --stdin` plus `#print axioms`)

| Payload | Audit `clean` | Lean `rc` | `sorryAx` | Result |
|---|---|---|---|---|
| X1 `!'"'`, X1 `!!'"'`, X1 inside `s!"{if !'}'…}"` | False (`LEAN4_SORRY` L2/L2/L1) | **0** | True | Closed; these really compile |
| X2 `1'"'`, `0x1a'"'`, `1_000'"'` | False | 1 | True | Flagged |
| X3 `«x»'"'` | False | 1 | True | Flagged |
| X4 `1r"\"`, `0x1ar"\"` | False | 1 | True | Flagged |
| X5 `1s!"{…}"` | False | 1 | True | Flagged |
| N1–N3: scientific literals `1e5'"'`, `1E5'"'`, `2.5e3'"'` | **True** | 1 | True | Lexer disagrees with Lean, but no `rc=0` |
| N4: `1e5r"\"` | **True** | 1 | True | Same |
| N5: `s!"{… g 1e5'}'; …}"` | **True** | 1 | True | Same |
| N6: `0b1a'"'` (scanner eats too much) | **True** | 1 | True | Same |
| N7: `'''"'"` | True | 1 | False | Lean rejects it, so rejecting `'''` is correct |
| N8: `1.5'"'` | False | 1 | True | Flagged |

**No new bypass:** none of the new payloads got `rc=0` with `sorryAx` while also auditing clean.

**Clean controls:**
- No false positives on: `x' x!' x?' x1' x'1'` (`rc=0`), `«f».x' 'c'` (`rc=0`), and `!'"'.isDigit` with `0x1a + 1_000` (`rc=0`).
- `Foo.r"\""` audits clean.
- `Foo.s!"{"` is flagged as `LEAN4_UNKNOWN_BANG_STRING` (harmless; Lean rejects both glued forms).

**Linear time:** Measured CPU time at 5k and 20k repeats of each pattern; time grows ~3.7–5.9× for 4× input (worst case ~112 ms at 20k repeats).

**Clean-up:** `git status --porcelain` is empty, and `/tmp/r13b_rt_*` scratch directory was removed.

### Non-blocking findings
1. **Scientific literals (`:1157-1168`):** After `1`, `e5` is read as an identifier (`in_ident=True`), causing `clean=True` on N1–N5 (all `lean rc=1`, no proven bypass; optional follow-up: consume optional `.digits` and `[eE][+-]?digits`).
2. **`0b`/`0o` digit sets:** `_LEAN4_HEX_NUM_CHARS` is reused for binary/octal (`0b1a`/`0o9` swallowed; N6 `lean rc=1`, not proven exploitable; optional follow-up: `[01_]` / `[0-7_]`).
3. **Commit message R7 note:** Only X1 compiled `rc=0` in this harness; X2–X5 returned `rc=1` (all flagged by audit regardless). Optionally clarify static vs live `rc=0` scope in future commits.
