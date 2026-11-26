# AUDIT-ALETHEIA-R13B-DELTA2 — Cross-Architecture Verification Report (`aletheia` R13b DELTA2)

- **Target Branch / Commit:** `feat/r13b-bv-decide-and-manifest-hardening @ 3ace3678b9e8fab239160b6796dc9324d46dc3e4` (off `origin/main @ 794a5be`, DCO `Signed-off-by` present; `3 files changed, 1482 insertions(+), 28 deletions(-)`)
- **Timestamp (UTC):** `2026-11-26T09:46:30Z`
- **Verdict:** **`NEEDS_FIX`** (Unanimous `NEEDS_FIX` across both independent external reviews + live `Lean 4.36.0` exploit verification)
- **External Review Provenance (`SOP-11` zero-model/harness-pollution prompts, read-only):**
  1. **Mistral Vibe CLI (`vibe 3.1.4`, `--model deepseek-v4-1-flash-1017`):** Session `0e386e51-8f52-4b1d-3280-f9739afcaa0d` (resumed output `11,045 B`) -> **`NEEDS_FIX`**
  2. **Claude Code CLI (`claude 2.1.332`):** Session `f3649987-973f-4847-9f2d-9ea01247677d` (resumed output `10,285 B`) -> **`NEEDS_FIX`**

---

## 1. Executive Verdict & Blocking Findings (`B1`–`B4`)

The prior `N1`, `P1`, and `N2` reproducers are fixed, all `194/194` unit tests pass identically across all three `-I` execution modes, all `51` repo `.lean` files scan cleanly, and `git merge-tree --write-tree origin/main HEAD` returns `RC=0`. However, independent red-teaming against live `Lean 4.36.0` (and directly reproduced by the audit coordinator) identified **four concrete bypass families** where `audit_lean4_source` returns `clean=True` (`findings=[]`) on files that leak `[sorryAx]`, `_native.bv_decide.ax_1_*`, or `_native.decide.ax_1_1` — including a **complete end-to-end `bv_decide` exploit (`E1`)**.

### Blocker `B1` — Interpolated String Keyword List Fails Both Ways (`aletheia/audit_check.py:759-761, 898-916`, `aletheia/lean_r13b.py:86-129`)
- **False-Interpolation Escape (`B1` / `B2` / `B3`, reproduced live `lean_rc=0` with `[sorryAx]`, `clean=True`):**
  - Words in `_INTERP_KEYWORDS` / `LEAN4_INTERP_BANG_WORDS` (`m!`, `logInfo`, tactic `dbg_trace`) are treated as interpolated-string openers unconditionally, even in `Init`-only files where `def m!` or `def logInfo` or tactic `dbg_trace` takes an ordinary `str` literal. Passing `"{"` pushes onto `interp_stack`, causing the closing `"` to re-enter string mode and mask subsequent `sorry` / `bv_decide` declarations (hidden before `-- "}"`).
- **Missed Custom `interpolatedStr` Macros (`B4` / `B5` / `B6`, reproduced live `audit_lean4_source -> clean=True`; `lean_rc=0` `[sorryAx]` verified by external audits):**
  - `_CUSTOM_INTERP_MACRO_RE` (`aletheia/lean_r13b.py:86-88`) fails to capture:
    1. Multiline `macro\n  "q!" s:interpolatedStr(term)...` or 3-line `syntax (name := q3!)\n  "q3!"\n  interpolatedStr(term)...` definitions (`>=2` newlines or newline after `macro`/`syntax`).
    2. Question-mark / non-`!` suffix atoms like `macro "foo?" s:interpolatedStr(term)...` (`re` only accepts optional `!`).
    3. Multi-atom syntax patterns like `macro "foo" "bar" s:interpolatedStr(term)...`.
- **Required Fix:** Fail closed: whenever a string literal contains an unescaped `{`, scan both with plain-string and interpolated-string assumptions (or flag whenever projections differ), and flag custom `interpolatedStr` macro syntax directly unless explicitly allowlisted.

### Blocker `B2` — `import` Whitespace Assumption Leaks `bv_decide` & Non-`Init` Modules (`aletheia/audit_check.py:731-734`)
- **Mechanism (`C3` / `E2` / `E3` / `E1`, reproduced live):** `_LEAN4_IMPORT_FULL_RE` requires whitespace after `import` (`\bimport\s+`), whereas `Lean 4.36.0` accepts French-quoted module names immediately after `import` without whitespace: `import«Std»`, `import«Lean».Elab`, and `import«Std».Tactic.BVDecide` all compile cleanly (`lean_rc=0`) while `audit_lean4_source` reports `imports=[]` and `clean=True`!
- **Combined `E1` Full `bv_decide` Exploit (Reproduced Live: `lean_rc=0`, `clean=True`, `findings=[]`):**
  - Combining `import«Std».Tactic.BVDecide` with `def m!` + `m! "{"` + `theorem evil_bv (x y : BitVec 8) : x * y = y * x := by bv_decide` + `-- "}"` passes `audit_lean4_source` (`clean=True, imports=[], findings=[]`) while `Lean 4.36.0` accepts it with axioms `[propext, Classical.choice, Quot.sound, evil_bv._native.bv_decide.ax_1_5]`.
- **Required Fix:** Update `_LEAN4_IMPORT_FULL_RE` to allow optional whitespace before `«` (e.g., `\bimport(?:\s+|(?=«))` and similarly after `all` if applicable).

### Blocker `B3` — Ambiguous `#cmd` + Identifier Lexing Without Token Table (`A1'` / `A2'` / `A3'`, reproduced live `lean_rc=0` with `[sorryAx]`, `clean=True`)
- **Mechanism:** Under `syntax "#k" ident str : command`, inputs `#kx'"'+"`, `#kxr"\"  "`, or `#kα'"'+"` lex in `Lean 4.36.0` as token `#k`, identifier `x'`/`xr`/`α'`, then string literal, whereas the stripper sees identifier `#kx` followed by `'"'` char literal / raw string `r"\"`, mis-synchronizing quotes so `theorem ... := sorry` is stripped before `-- "`.
- **Required Fix:** Reject ambiguous `#<word>` prefixes directly followed by `'`, `r"`, `r#"`, or `"` without whitespace (`LEAN4_AMBIGUOUS_LEXING`) fail-closed.

### Blocker `B4` (Pre-Existing Scope Gap) — `decide +native` & `decide (config := {native := true})` (`D1` / `D2`, reproduced live `lean_rc=0` with `._native.decide.ax_1_1`, `clean=True`)
- **Mechanism:** Both `by decide +native` and `by decide (config := {native := true})` compile cleanly in pure `Init` (`Lean 4.36.0`), emitting `_native.decide.ax_1_1` (`native_decide` is a synonym per `Init/Tactics.lean:1518`), while `audit_lean4_source` reports `clean=True`. Axiom rules also match `_native.bv_decide` specifically rather than general `._native.*.ax_` and `Lean.Elab.Tactic.Grind.BVDecide` / `Lean.Meta.Tactic.Grind.BVDecide` umbrella paths.
- **Required Fix:** Detect `\bdecide\s*\+\s*native\b`, `native\s*:=\s*true`, and widen `_native.<tactic>.ax_*` patterns.

---

## 2. Non-Blocking Advisories

- **`A1` (Weak Mutation Coverage on `audit_check.py` Lean Rules):** Running `aletheia mutate aletheia/audit_check.py` against `tests/test_lean_r13b_r5.py` killed only `5/122` mutants overall, with Lean import guard mutants **`M036` (`audit_check.py:1060`)** and **`M037` (`audit_check.py:1069`)** surviving, and `0` mutants generated inside `_strip_lean4_with_report`; `aletheia mutate aletheia/lean_r13b.py` killed `16/16` guard mutants across `590` lines.
- **`A2` (`lake-manifest.json` & Axiom Log Replay):** Repository walk contains `0` `lake-manifest.json` files and `0` axiom logs, so manifest/log paths are covered only via unit tests.
- **`A3` (Minor Harmless Over-Flags):** `«bv_decide»` and `import Init; import ...` fail Lean parsing yet still trigger findings.

---

## 3. Deterministic Gate Matrix (`714/714 PRE == POST` Zero-Drift Verified)

| Gate / Check | Command / Scope | Result |
|---|---|---|
| Snapshot & Repo Integrity | `714` tracked files `PRE == POST`, `DIRTY=0`, `PYC=0`, `ELF=0` | **PASS** (`0` diff) |
| Full Suite (3-mode `-I`) | `tests/run_all.py` ×3 (`-I -B`, `-I -O -B`, `-I -B -W error`) | **PASS** (`194/194 OK` ×3, `0` skipped; identical stdout `SHA-256 = 623f7d454d5bd08553f97b8ea6ef688f656307f1cd1179381214b3333e7248b2`; `mutation_self_check_r5 = 13/13`) |
| Mutation (`lean_r13b.py`) | `aletheia mutate aletheia/lean_r13b.py` (`test_lean_r13b_r5.py`) | **PASS** (`16/16 = 100.0%`, guard-only scope) |
| Mutation (`audit_check.py`) | `aletheia mutate aletheia/audit_check.py` (`test_lean_r13b_r5.py`) | `5/122` (`M036` line `1060` & `M037` line `1069` survived) |
| Scoped Audit Check (`aletheia/`) | `aletheia audit-check aletheia/ --lean-audit --strict-ancestors --safety-scan --strict-unseeded` | **PASS** (`19` files, `0` safety/leak findings) |
| Scoped Audit Check (R5 test) | `aletheia audit-check tests/test_lean_r13b_r5.py --safety-scan --strict-unseeded` | **PASS** (`1` file, `0` findings) |
| Repo Lean Audit | `aletheia audit-check . --lean-audit --strict-ancestors` *(note: repo-wide `--safety-scan` hits 48 intentional red-team fixtures inside `tests/`)* | **PASS** (`715` files, `51` `.lean`, `0` Lean findings) |
| Merge Conflict Check | `git merge-tree --write-tree origin/main HEAD` | **PASS** (`RC=0`, `67e586b2ae0f34ad0900d1c34b1aa16984f4acc3`) |
