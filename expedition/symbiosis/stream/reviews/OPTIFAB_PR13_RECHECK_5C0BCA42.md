# Clean-Room Re-Check: `aska-physical/optifab#13` @ `5c0bca42ade1eee4bfdf8516330615a4ac92b225`

**Target:** `aska-physical/optifab#13` (`5c0bca42ade1eee4bfdf8516330615a4ac92b225`, commit `"Make the verifier's checks survive python3 -O; fix a stale docstring"`, `5` files `+84/-31`, `GHA_DIFF=0`).  
**Verdict:** **CLEAR / CONFIRMED** — Both review findings from our earlier `#13` review (`21` bare `assert`s in `verify.py` and stale `v0.2.0` docstring) are cleanly resolved in `5c0bca42`.

---

## Independent Verification Summary

- **Pinned File SHAs (`5c0bca42`):**
  - `verify.py`: `dff909c59c37dbdbbdd9cb573006cf1eeb5039f68a184f55842cad73e3683bd8`
  - `results/certificate.json`: `6ee250d32bf8f7a4b19dba3cf1c3d1e7354d8e03ccd8b3c833732ec82e12af02`
  - `CHANGELOG.md`: `f23d2c8126d8d1187480d142eccd618ab2bd94023fa16eb0aaab782c4e7a244a`
  - `HANDOFF.md`: `2860358bc7743cd5122c7d0a037611568b96db1a8bcda320ed47a44321feaf32`
  - `README.md`: `d973c0d1009930e13dbcb4a7ced141d923ff508ee3f2271ed5298982e760a1ff`
- **Aletheia Static & Hygiene Gate:**
  - `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan`: **`PASS`** (`54` files, `8` `.py`, `18` `.json`, **`bare_assert_count: 0`** down from `21`, `0` leaks, `0` CRLF, `0` `__pycache__`, `0` safety findings).
  - Full-repo AST scan across all `8` `.py` files (including `data/upstream/Moissanite-Labs/weft/invariants.py`): **`0` `ast.Assert` nodes total**.
- **Live Isolated `-I -O -B` Enforcement Check (`require()`, `count_asserts()`, `bare_asserts()`, `must_fail_29`):**
  - Executed `require()`, `count_asserts()`, `bare_asserts()`, and `_raises()` directly from `verify.py` under `python3 -I -O -B`:
    - `require(False, "probe")` raises `RuntimeError` under `-O` (`RAISES_REQUIRE_FALSE_O = True`).
    - `bare_asserts()` returns `{'python_files_scanned': 7, 'assert_statements': 0, 'files_with_assert_statements': [], 'scanner_finds_a_planted_assert': True}` — **exact match** with committed `results/certificate.json["checks_that_survive_python_O"]` (`controls_passed: "29/29"`, `must_fail_29_check_that_python_O_would_strip: true`).
    - **Live Tamper Control under `-I -O -B`:** Planting `def _planted(): assert True` into an isolated temporary copy of `verify.py` causes `bare_asserts()` to report `assert_statements: 1, files_with_assert_statements: ['verify.py']` and `require(assert_statements == 0, ...)` to raise `RuntimeError` cleanly under `-O`.
  - Docstring at `verify.py:2` now reads `v0.3.0`, matching `VERSION = "0.3.0"` at line 49.
- **Environment Scope Disclosure:** `sympy` and `lake` are not installed on this audit host, so full end-to-end `python3 verify.py` and `formal/tests/run_tests.py` Lean rebuilds were not re-executed locally; the `15` static `--lean-audit` findings on `formal/` noted in the previous pass are unaffected by `5c0bca42`.

---

## Ready-to-Post GitHub Confirmation Comment for `aska-physical/optifab#13`

Clean-room re-checked `5c0bca42` (`Make the verifier's checks survive python3 -O; fix a stale docstring`) — both items from our earlier review are cleanly resolved:

- **Zero bare `assert`s (`21 -> 0`):** Static AST scan confirms `0` `assert` statements across all repository Python files (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS`, `bare_assert_count: 0`).
- **Live `-O` enforcement verified:** Running `require()`, `count_asserts()`, `bare_asserts()`, and `_raises()` under `python3 -I -O -B` confirms `require(False, ...)` raises `RuntimeError` under `-O`, `bare_asserts()` matches `results/certificate.json["checks_that_survive_python_O"]` (`7` files, `0` asserts, `controls_passed: "29/29"`), and planting a bare `assert` in an isolated temp copy of `verify.py` is caught and fails closed under `-I -O -B`.
- **Docstring synced:** `verify.py:2` now matches `VERSION = "0.3.0"`.

*(Note: `sympy` and `lake` are not installed on our local audit machine, so we verified the `5c0bca42` diff, AST/hygiene gates, and `-I -O -B` `require()`/`bare_asserts()`/`must_fail_29` controls directly without re-running the full SymPy/Lean build.)*
