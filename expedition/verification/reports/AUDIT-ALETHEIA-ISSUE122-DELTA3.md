# External & Deterministic Delta3 Audit — `Foundation-0/aletheia#122` (`5f30025d`)

- **Target Repository:** `Foundation-0/aletheia` (`isPrivate == false`, branch `fix/issue-122-lakefile-unmanifested-require`, `Refs #122`)
- **Commit Audited:** `5f30025d804ba8579a46fe1f94e9f0800e40efd5`
- **External Provenance:** Dual read-only external reviews (`claude 2.1.332` `sonnet`, `hermes v0.23.4`) + live `Lean 4.36.0` (`lean --stdin`) compiler validation, isolated `3× -I` test parity, mutation sweep, and full-suite `BoolOp` verification in `/dev/shm`
- **Verdict:** **`PASS`**

---

## 1. Core Delta SHA-256 Manifest (`5f30025d804b`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `aletheia/lean_r13b.py` | 1431 | 57184 | `1f2f89c90ae7bc8522bfb5a5f1b04a6d6c421c79ff4fb6c3003e514a02ab46b6` |
| `aletheia/audit_check.py` | — | — | `ad8d25db72a2d93d91a4483877866de1fa3bf2adfdd4ce786607c910e27dfab1` |
| `tests/test_lean_r13b_r5.py` | 1578 | 82741 | `a9f6ff15c4b1ac1dcc76938b323dbf121c796483e42fe2a03ce15412a7f1daed` |

*(Plus `studies/tracks_s121_s124_s127/` bundle & `tests/test_tracks_s121_s124_s127.py`, `39` files total vs `origin/main`.)*

---

## 2. Deterministic & Live `Lean 4.36.0` Verification (`PASS`)

- **Mergeability:** `git merge-tree --write-tree HEAD origin/main` exits `RC=0`.
- **3-Mode Isolated Test Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `tests/test_lean_r13b_r5.py -f`: **`10 / 10 OK` ×3** (`0` skipped).
  - Full repository suite `tests/run_all.py`: **`265 / 265 OK` ×3** (`tests_passed: true`, `0` bare asserts, `0` skipped).
- **Mutation & Full-Suite `BoolOp` Coverage (`100.0%`):**
  - `aletheia mutate` on `aletheia/lean_r13b.py`: **`51 / 51 = 100.0%` KILLED**.
  - AST `BoolOp` conjunct sweep across `aletheia/lean_r13b.py` (`79` total `BoolOp` nodes): **`79 / 79 = 100.0%` KILLED** (`10` test-only survivors all killed when executed against `tests/run_all.py`).
  - `aletheia safety-scan`: `clean: true` on `aletheia/lean_r13b.py` and `tests/test_lean_r13b_r5.py`.
- **Live `Lean 4.36.0` Disproof of False-Positive Bypass Claim (`lean --stdin`):**
  - One external review asserted that `"..."` immediately attached to an identifier without whitespace (such as `f"hello"`, `g!"hello"`, `g?"hello"`, `(g!')"hello"`, `g!'"'"`, `g?'"'"`, `a!'"'"`) could close character/interpolated scanning and desynchronize `require evil`. Live `Lean 4.36.0` compilation proved all such unspaced forms are syntax errors (`RC=1`, `<stdin>:2:12: error: unexpected token; expected command`), whereas valid spaced Lean forms (`g!' "'"`, `g! '"'`, `f! '"'`, `!'"'`, `x!'a'`, `a!?!b`, `g'!`) compile (`RC=0`) and are handled accurately by `parse_lakefile_lean_requires`.
- **Zero Security Bypasses Confirmed:** Both external reviews (`claude` and `hermes`) found zero valid `lakefile.lean` cases capable of hiding `require evil` or compile-time execution across the tokenizer and declaration-keyword hardening.

---

## 3. Non-Blocking Observation (Strictness vs. Benign Multi-Line Declarations Named `require`)

- Restricting `_LEAN_DECL_BEFORE_REQUIRE` exemptions to same-line tokens (`tokens[idx - 1][2] == line`) and removing `instance`, `namespace`, `open`, `import`, and `variable` closes all prior cross-line/block suppression evasions fail-closed (`valid=True` never returned on hostile `def\nrequire evil`).
- Live checks confirmed that pathological clean inputs declaring an identifier literally named `require` on a new line after `def` (`def\n  require := 1`, `Lean 4.36.0 RC=0`), `namespace require\nend require` (`RC=0`), or `instance require : C := ...` (`RC=0`) fail closed as `LEAN4_LAKEFILE_INVALID` (`py_valid=False`). Real `lakefile.lean` files do not declare namespaces/instances/functions literally named `require`; if ever desired in a follow-up, exempting `require` only when immediately followed by name-definition punctuation (`:=`, `:`, `=>`) closes these artificial cases while keeping cross-line `def` / `open` evasion blocked.
