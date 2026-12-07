# External & Deterministic Audit — `Foundation-0/aletheia#122` (Delta2)

- **Target:** `Foundation-0/aletheia#122` (`fix/issue-122-lakefile-unmanifested-require`, `isPrivate == false`)
- **Commit Reviewed:** `2d3c7c87875987e0aaebf8fc6046c24c6d690368`
- **Auditor Provenance:** External deterministic suite (`tests/run_all.py`, `aletheia mutate`, live `Lean 4.36.0` + Python `-I` probes) + external review (`claude 2.1.332` `sonnet`) with all claims verified live in `Lean 4.36.0` and Python
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Delta File SHA-256 Manifest

| File | SHA-256 |
|---|---|
| `aletheia/lean_r13b.py` | `e39edd111b40dbde7ccd215aae0fcb626efc918c45a4205e57ec95d8f917086b` |
| `aletheia/audit_check.py` | `ad8d25db72a2d93d91a4483877866de1fa3bf2adfdd4ce786607c910e27dfab1` |
| `tests/test_lean_r13b_r5.py` | `bf19b6216a0484faced1fd2c5ce3d65a0a9b6034a6afe0021809fcbc2fde6757` |

---

## 2. Deterministic Checks (`PASS`)

- **Mergeability:** `git merge-tree --write-tree RC=0` vs `origin/main`.
- **Isolated R5 & Full Suite:** `tests/test_lean_r13b_r5.py` passes `10 / 10` across `3× -I` modes (`0.165s–0.182s`); full `tests/run_all.py` passes `265 / 265` (`50.530s`).
- **Mutation Gate:** `aletheia mutate` reaches `51 / 51 = 100.0%` killed.
- **Prior Bypass Probes (`18 / 18` Closed):** `/--/ " -/`, `/-!/ " -/`, `/- /--/ -/`, `infixl` fake comments, `Foo.fun`, `1.`, `#eval`, `#run_cmd`, `run_meta`, `@[term_elab]`, `«attribute»`, `«a»'"'`, `g!'"'`, `([1)]`, `require 123`, `s! /- c -/ "..."`, and `OSError` scandir fail-closed guard (`audit-check` fail-closed at `aletheia/lean_r13b.py:1357-1367`).

---

## 3. Blocking Finding (`HIGH` — Live-Confirmed Valid Lean 4.36.0 `require` Bypass)

- **Location:** [`aletheia/lean_r13b.py`](aletheia/lean_r13b.py#L1021-L1039) (`_tokenize_lakefile_lean`) + [`aletheia/lean_r13b.py`](aletheia/lean_r13b.py#L1193-L1198) (`prev_is_decl_kw`).
- **Root Cause:** In Lean 4 (`isIdRest`), `!`, `?`, and `'` are valid anywhere inside an identifier (`a!def`, `a!open`, `a?def`), whereas `_tokenize_lakefile_lean` breaks an `IDENT` immediately after the first trailing `!` or `?` and sets `in_ident = word[-1] not in "!?"` (line `1037`). Consequently, valid Lean identifier `a!def` is split into two `IDENT` tokens: `"a!"` followed by `"def"`. Because `prev_is_decl_kw` (line `1193`) checks only whether `tokens[idx - 1]` is in `_LEAN_DECL_BEFORE_REQUIRE` regardless of newlines, a preceding `a!def` (or `a!open`, `a?def`, etc.) exempts a subsequent top-level `require evil` command.
- **Minimal Live-Verified Reproducer:**

```lean
import Lake
open Lake DSL
def a!def := 1
def x := a!def
require evil
```

  - **Live `Lean 4.36.0` verification:** `def a!def := 1` / `def x := a!def` / `#check x` compiles cleanly with exit code `0` (`x : Nat`).
  - **Live `parse_lakefile_lean_requires(...)` output (`2d3c7c8`):**
    `{'valid': True, 'requires': [], 'findings': []}`
  - **Confirmed variants (`valid=True, requires=[], findings=[]`):** replacing `a!def` with `a!open` or `a?def` (and analogously for any keyword in `_LEAN_DECL_BEFORE_REQUIRE`).
- **False-Positive / Out-of-Scope Rejection:** An alternative reproducer (`def x := f!'"'"` / `def x := a!r"\""` without whitespace before `"`) was tested directly in `Lean 4.36.0` and rejected (`error: unexpected token; expected command`), whereas `a!def` / `a!open` / `a?def` compiles cleanly in `Lean 4.36.0` and hits the exact same `in_ident` word-splitting bug.

### Required Fix

1. Allow `!` and `?` inside `is_lean4_word_cont` (matching Lean 4's `isIdRest`) so `a!def`, `a!open`, `a?def`, `f!'a`, and `a!r` scan as single maximal `IDENT` tokens, and trigger `pending_interp` (`s!`, `f!`, `m!`) ONLY when the complete maximal `IDENT` equals an exact reserved `<prefix>!` token. Keep `in_ident = True` for all `IDENT` tokens.
2. Restrict `prev_is_decl_kw` (`line 1193`) so declaration keywords only exempt `require` as a declared identifier on the **same line** (`tokens[idx - 1][2] == line`) and excluding block/scope openers (`open`, `import`, `instance`, `variable`, `namespace` or non-binder contexts) where a standalone keyword before `require` cannot legitimately name a binding `require`.
3. Add R5 tests for `def a!def := 1\ndef x := a!def\nrequire evil`, `a!open`, and `a?def`.
