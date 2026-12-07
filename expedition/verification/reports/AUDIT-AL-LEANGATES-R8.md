# AUDIT-AL-LEANGATES-R8 — Independent Clean-Room Sign-Off of `Foundation-0/aletheia#34` R8 (`publish/aletheia-fix-lean-gates-v2/ @ 6ece7a9a`)

- **Audit ID:** `AUDIT-AL-LEANGATES-R8`
- **Date:** 2026-11-24
- **Auditor:** `verifier` (independent zero-shared-code adversarial clean-room audit)
- **Target:** `publish/aletheia-fix-lean-gates-v2/` on branch `fix/lean4-rawstr-decide-native-and-gates-v2-canon` (strict-FF R8 commit `#2139` onto `ccadceb9` / `AUDIT-AL-LEANGATES-R6 VERIFIED` `3b0ff8ea`)
- **Pinned Git Identity:**
  - `HEAD`: `6ece7a9aa781a9e8a6be9308f085a5edf06ceeb8`
  - `PARENT`: `ccadceb95cb7f7075688fae1928016a2e9f0a423`
  - `GRANDPARENT`: `3b0ff8eae36a42349a2952168f2c314a3d10a520` (`FF_ON_3b0ff8ea = OK`)
  - `TREE`: `2ee82c64edcfee7b252fcc161a583377fe9f9e8f`
  - `DCO`: `1/1` (`Signed-off-by` present), `DIRTY = 0`, `PYC = 0`
  - R8 Diff (`ccadceb9..6ece7a9a`): `2 files changed, 150 insertions(+), 17 deletions(-)`
  - Combined R7+R8 Diff (`3b0ff8ea..6ece7a9a`): strictly `2 files changed, 433 insertions(+), 23 deletions(-)` (`aletheia/audit_check.py`, `tests/test_lean_and_gates_hardening.py`)
- **Verdict:** **`VERIFIED`** (`0` Critical / `0` High / `0` Medium defects; `2` non-blocking LOW/INFO edge-case observations documented in Section 3). **Cleared for strict-FF push to `Foundation-0/aletheia#34`.**

---

## 1. Independent Live `Lean 4.36.0` Verification of All `4/4` `AL-LG-R7-01..04` Closures

Executed inside a private `0o700` snapshot (deleted post-run) against live `Lean 4.36.0` (commit `611c117bfaf7`, Release), running `46` adversarial and control probes (`21` R7-regression exploits + `25` fresh R8 edge probes):

1. **`AL-LG-R7-01` [HIGH] — CLOSED (`100%`):**
   - All `5/5` previously-bypassing guillemet lexer hijacks now compile live (`lean_rc = 0`) and are caught (`clean = False`): `theorem «--» : False := by sorry` (`LEAN4_SORRY`), paired `def «"» ... sorry ... def «" »` (`LEAN4_SORRY`), paired `def «/-» ... debug.skipKernelTC / sorry ... def «-/»` (`LEAN4_SORRY`, `LEAN4_SKIP_KERNEL_TC`), `def «s!"» ... sorry ... def «"»` (`LEAN4_SORRY`), and `def «r#"» ... sorry ... def «"#»` (`LEAN4_SORRY`).
   - Fresh R8 guillemet edge cases all behave accurately: `«}»`, `«"»`, `«{»` inside `s!"{...}"` (`LEAN4_SORRY`), nested `«a«b»` (`LEAN4_SORRY`), `«sorry»` & `«native»` unwrap (`LEAN4_SORRY`, `LEAN4_DECIDE_NATIVE`), unterminated `def «unclosed` (`LEAN4_UNTERMINATED_IDENT`), while clean `def «#eval» : Nat := 1`, multiline `def «a\nb» : Nat := 1`, and unclosed `«` inside `--`, `"..."`, `'«'`, and `r#"«"#` all return `clean = True` (`0` FP).
   - **Anti-ReDoS Timing:** `"«" * 5000` -> `0.04 ms`, `"«»" * 5000` -> `17.26 ms`, `"«a»" * 5000` -> `10.87 ms`, `"attribute [ " * 5000` -> `56.05 ms`, `"@[ " * 5000` -> `18.67 ms` (all `< 100 ms`).
2. **`AL-LG-R7-02` [HIGH] — CLOSED (`100%`):**
   - Paired `x!' '"'` / `sorry` / `y!' '"'` (`lean_rc = 0`) -> caught (`LEAN4_SORRY`).
   - Paired `x?' '"'` / `set_option debug.skipKernelTC true` + `sorry` / `y?' '"'` (`lean_rc = 0`) -> caught (`LEAN4_SORRY`, `LEAN4_SKIP_KERNEL_TC`).
3. **`AL-LG-R7-03` [HIGH] — CLOSED (`100%`):**
   - All `6/6` glued command exploits (`trivial#eval`, `1#eval!`, `def «x» := 1#eval`, `trivial#exit`, `1#reduce 1 + 1`, `1#print Nat.add`) plus fresh `(1)#eval` and `#print axioms t#eval` compile (`lean_rc = 0`) and are caught (`LEAN4_EVAL_SPOOF`).
   - All `8/8` non-axioms `#print axioms...` exploits (`#print axioms!`, `#print axioms?`, `#print axioms₁`, `#print axioms.foo`, `#print «axioms»`, bare `#print axioms` at EOF / before comment / before newline `def`) compile (`lean_rc = 0`) and are caught (`LEAN4_EVAL_SPOOF`), while single-line `#print axioms t` and multiline `#print\n  axioms t` remain `clean = True` (`0` FP).
4. **`AL-LG-R7-04` [LOW] — CLOSED (`100%`):**
   - `import Lean` + `run_cmd Lean.logInfo "'Fake.thm' does not depend on any axioms"` under `allow_non_init_imports=True` compiles (`lean_rc = 0`) and is caught (`LEAN4_EVAL_SPOOF`); `«run_cmd»` also caught (`LEAN4_EVAL_SPOOF`).

---

## 2. Official Gate Receipts (`100.0%` PASS)

- **Expedition Lean 4 Corpus Zero-FP Check:** `47/47` `.lean` files across `track-*` and `publish/aletheia-s*` -> **`0` non-import findings, `0` notices**.
- **4-Mode `-I` Parity (`tests/run_all.py`):** **`178/178 OK ×4`** (`-I -B` `50.59 s`, `-I -O -B` `33.46 s`, `-I -B -W error` `30.82 s`, `PYTHONHASHSEED=42 -I -B` `30.05 s`, incl. `test_28`).
- **Live Mutation (`publish/aletheia-fast-mutate` engine, `4` workers, `timeout = 180 s`, `NULL_MUTANT_RC = 0`):**
  - Full PR `#34` diff (`e750006f..HEAD` on `aletheia/audit_check.py`): **`11/11` (`100.0%`, `killed = 11`, `timeout = 0`, `survived = 0`)**.
  - Combined R7+R8 diff (`3b0ff8ea..HEAD`): **`1/1` (`100.0%`, `timeout = 0`, `survived = 0`)**.
- **Diff AST `BoolOp` + `Compare`:**
  - R8-only (`ccadceb9..HEAD`): **`8/8` (`100.0%`, `1/1 BOOL_OP + 2/2 BOOL_SUB + 5/5 CMP`, `survived = 0`)**.
  - Combined R7+R8 (`3b0ff8ea..HEAD`): **`66/66` (`100.0%`, `10/10 BOOL_OP + 26/26 BOOL_SUB + 30/30 CMP`, `survived = 0`)**.
- **Triple `audit-check`:** `aletheia/` (`--strict-ancestors --safety-scan`), `tests/test_lean_and_gates_hardening.py` (`--strict-ancestors --safety-scan`), and repo root `.` (`--strict-ancestors`) -> **`3/3 PASS`** (`0` failures, `0` safety findings).
- **Read-Only `git merge-tree --write-tree`:** **`11/11 RC = 0`** vs `origin/main` (`e750006f`) + all `10` local staged `aletheia` sibling PR checkouts (`aletheia-ci-lean4-setup`, `aletheia-v2`, `aletheia-v21-upgrades`, `aletheia-fast-mutate`, `s48`, `s53`, `s55`, `s62`, `s62b`, `s64`).

---

## 3. Non-Blocking LOW / INFO Observations (`0` Soundness Impact)

1. **`AL-LG-R8-NOTE-01` [LOW / INFO]:** `example` is not listed in `_LEAN4_PRINT_AXIOMS_KW_BLOCK` (`aletheia/audit_check.py:845-848`), so a same-line `def axioms : Nat := 42` / `#print axioms example : True := trivial` (`n4`) compiles (`lean_rc = 0`, `clean = True`) and prints `def axioms : Nat :=\n42`. This cannot execute `IO`, hide `sorry`/`skipKernelTC`, or emit an unquoted axiom-report spoof, so it has zero soundness impact; `example` can be appended in any future maintenance pass.
2. **`AL-LG-R8-NOTE-02` [INFO]:** `#print axioms α` (`n21`, non-ASCII Greek identifier) is conservatively flagged as `LEAN4_EVAL_SPOOF` because L854 checks `[A-Za-z_]` rather than Unicode letters (`0` FP across all `47/47` expedition `.lean` files and `178/178` repo tests).

---

## 4. Sign-Off Decision
- **Verdict:** **`VERIFIED`** (`0` blocking defects; all `4/4` `AL-LG-R7-01..04` findings closed and live-verified against `Lean 4.36.0`).
- **Action:** Cleared for strict-FF push of `6ece7a9aa781a9e8a6be9308f085a5edf06ceeb8` onto `Foundation-0/aletheia#34`.
