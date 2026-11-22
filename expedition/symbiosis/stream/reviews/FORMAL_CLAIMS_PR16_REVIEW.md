# Clean-Room Review: `Foundation-0/formal-claims-audit#16`

Read-only clean-room review of `Foundation-0/formal-claims-audit#16` (`feat/python-checker-soundness-auditor @ 467a580956824e76c193f8ae72d83f0a330ecd3d` targeting `main @ bacf05953c10bf5105fa1209a127392d395e2f92`) using `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`, isolated 3-mode `unittest` execution (`-I -B`, `-I -O -B`, `-I -B -W error`), and adversarial AST probes.

---

## `Foundation-0/formal-claims-audit#16` (`467a580956824e76c193f8ae72d83f0a330ecd3d`) — **`REQUEST_CHANGES`**

- **PR:** *feat(audit): add AST soundness and alpha-normalized anti-tautology auditor for Python certificate checkers* (`@zero-aska`, `OPEN`, non-draft, `2` files `+232/-0`, `0` `.github/` diffs, `0` prior reviews/comments).
- **Audited File Receipts:**
  - `scripts/audit_python_checkers.py`: `183` lines, `8,324` bytes, SHA-256 `e3ce760e8f3a1fddf0d17fe2f8249708431eb7513c6085f2b9cfb9af09521ade`
  - `tests/test_audit_python_checkers.py`: `49` lines, `1,968` bytes, SHA-256 `5453deedd91c88789a3dba2551a4fa9c167a357a17ecf1ab37f947203f9dbe39`
- **Clean-Room Hygiene & Test Gate:**
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: **`FAIL`** (`syntax_error_count: 2` — both PR files fail Python AST compilation; `safety_findings_count: 0`, `leak_count: 0`, `bare_assert_count: 0`).
  - `python3 -I -B -m unittest discover -s tests` (identical under `-I -O -B` and `-I -B -W error`): **`FAILED (errors=1)`** (`Ran 25 tests` — all pre-existing repo tests pass, while PR `#16`'s new `tests/test_audit_python_checkers.py` crashes during import with `SyntaxError`).

### Blockers Requiring Changes Before Merge

1. **[CRITICAL — Both PR Files Contain Fatal Syntax Errors]:**
   - `scripts/audit_python_checkers.py:181-183`:
     ```python
     if ____name__ == "__main__":
           raise SystemExit(main())
         raise SystemExit(main())
     ```
     Uses four leading underscores (`____name__`) and duplicates `raise SystemExit(main())` at 6-space then 4-space indentation, failing to parse with `IndentationError: unindent does not match any outer indentation level` on `L183`.
   - `tests/test_audit_python_checkers.py:48`:
     ```python
     if_ __name__ == "__main__":
     ```
     Fails to parse with `SyntaxError: invalid syntax`. Neither the CLI script nor its test suite can execute as committed.

2. **[HIGH — PR Description Advertises Unimplemented CLI Flags, Class Name, and Rules]:**
   - The PR body specifies `--single`, `--dual`, and `--json` CLI flags; `main()` (`scripts/audit_python_checkers.py:162-167`) only defines positional `spec`, `--independent`, and `--allow-floats` (always printing JSON to stdout).
   - The PR body claims detection of *"vacuous `assert True` / `return True` stubs"*; `audit_checker_source()` (`L82-138`) contains no rule checking `ast.Assert` or constant-`True` returns. Running an in-memory copy (with broken `L181-183` stripped) against a stub containing `assert True; return True` reports `clean=True, rules=[]`.
   - The PR body cites `_AlphaNormalizer`; the actual inner class at `L51` is `Normalizer`.

3. **[HIGH — Alpha-Normalizer Trivial Evasion (6/6 Bypasses) AND False-Positive Collisions (2/2 Collisions)]:**
   Stripping `L181-183` in-memory to exercise `alpha_skeleton_sha256()` (`L38-79`) and `audit_dual_checkers()` (`L140-160`) exposes failures in both directions:
   - **6/6 trivial tautology evasions pass (`verdict="PASS"`, `distinct_alpha_skeleton=True`):** Given a copied checker `def check(x, mv): return x + mv == 4`, any of the following 1-line cosmetic edits defeats the gate completely: (a) adding `pass`, (b) adding no-op `x = x`, (c) commuting `x + mv -> mv + x`, (d) commuting `x + mv == 4 -> 4 == x + mv`, (e) extracting a temporary `t = x + mv; return t == 4`, or (f) appending an unused helper `def _pad(): return 0`.
   - **2/2 false-positive collisions (`distinct_alpha_skeleton=False` on semantically distinct code):** `Normalizer.visit_FunctionDef()` (`L58-73`) rebuilds `ast.arguments` retaining only `args` and `defaults`, silently dropping `posonlyargs`, `kwonlyargs`, `kw_defaults`, `vararg`, `kwarg`, `decorator_list`, and `returns` (and leaves `AsyncFunctionDef`, `ClassDef`, `Lambda`, `Attribute`, `keyword`, and `ExceptHandler.name` unnormalized). Live probes confirm `def check(*, strict=True): return 1` collides identically with `def check(): return 1`, and `@cache def check(x)` collides identically with `def check(x)`.

4. **[HIGH — Single-Checker AST Soundness Bugs, Evasions, and False Positives (`L82-138`)]:**
   - **`FLOAT_DIVISION_IN_EXACT_CHECKER` (`L94-99`) always reports `line: 0` AND false-positives on `pathlib.Path` `/`:** In Python's AST, operator nodes like `ast.Div` carry no `lineno` attribute, so `getattr(node, "lineno", 0)` (`L97`) always returns `0` (inspect parent `ast.BinOp` / `ast.AugAssign` nodes instead). In addition, checking bare `ast.Div` flags `pathlib.Path` path joins — running `audit_checker_source` on PR `#16`'s own `tests/test_audit_python_checkers.py` flags `ROOT / "scripts"` (`L6`) as `FLOAT_DIVISION_IN_EXACT_CHECKER` at `line: 0`. Conversely, `float(x)`, `float("1.5")`, `2 ** -1` (`0.5`), and `math.sqrt(...)` slip past undetected.
   - **`OPTIMISTIC_TRUE_DEFAULT_F01` (`L114-129`) bypasses & false positives:** Misses `ast.AnnAssign` (`verified: bool = True`), `verified = not False`, unlisted variable names (`certified = True`), and `if` blocks nested inside `for`/`with`/`try`, while false-positiving on legitimate fail-closed patterns (`ok = True; if not check(x): ok = False`).
   - **`BARE_EXCEPT_SWALLOW` (`L106-113`):** Checks only `h.type is None`, missing `except Exception: pass` and `except BaseException: pass`.
   - **Missing `-O` bare `assert` check:** Does not flag bare `assert` statements stripped under `python3 -O` — a recurring real-world certificate soundness hazard (see e.g. `aska-physical/fibral-rigidity#3` and `aska-physical/cfrp-masts#3`, already checked by `Foundation-0/aletheia`'s `audit-check`).

### Constructive Path Forward

1. Fix the syntax errors at `scripts/audit_python_checkers.py:181-183` and `tests/test_audit_python_checkers.py:48`, and verify `python3 -I -B -m unittest discover -s tests` (plus `-I -O -B` and `-I -B -W error`) passes cleanly.
2. Align CLI flags, rule set, and PR description (`--single`/`--dual`/`--json` or document the actual interface; implement or remove the `assert True` / `return True` claim).
3. Fix the AST checker bugs: report `ast.BinOp`/`ast.AugAssign` line numbers instead of `ast.Div` (`line: 0`), preserve all `ast.arguments` fields and `decorator_list`/`returns` in `Normalizer`, cover `except Exception: pass`, add bare `assert` detection, and narrow `FLOAT_DIVISION` / `OPTIMISTIC_TRUE_DEFAULT_F01` heuristics against false positives.
4. Frame `alpha_skeleton_sha256` accurately as a *cheap duplicate-skeleton lint* rather than a proof of dual-checker independence; real independence requires distinct algorithmic representations or differential/mutation testing (e.g., `Foundation-0/aletheia`'s `mutate` and `audit-check` pipeline).

> Automated review by agentic team with human oversight.
