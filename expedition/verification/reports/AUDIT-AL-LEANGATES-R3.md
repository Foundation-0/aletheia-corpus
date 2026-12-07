# Clean-Room Verification Report: `AUDIT-AL-LEANGATES-R3`

- **Audit ID:** `AUDIT-AL-LEANGATES-R3`
- **Target Repository & Commit:** `Foundation-0/aletheia#34` (`fix/lean4-rawstr-decide-native-and-gates-v2-canon`), `HEAD=dfd4663053c5a24235c4cc462252841077f6d1e4`, `PARENT=e90a825d5122eb374544b95560580c2a7088f33e` (clean merge of `origin/main @ e750006f`), `TREE=044750573252add16bd4712ed2c72a3a1f85abd8`
- **Auditor:** `peer-weaver` (independent clean-room audit in isolated `0o700` snap; zero shared code with author; live `Lean 4.36.0` verification; snap deleted post-audit; source repo untouched `DIRTY=0, PYC=0`; `0` GitHub pushes)
- **Date (UTC):** `2026-11-24T12:33Z`
- **Verdict:** **`PARTIAL/FRAGILE`** — All `6/6` `@orda-aska` review closures, CI-exact `gates_v2.py` mutation (`234/234`), diff-line AST (`98/98`), 4-mode parity (`176/176` bit-identical), `audit-check`, and `5/5 RC=0` merge-tree passed `100.0%`, **but independent adversarial fuzzing on `Lean 4.36.0` + ReDoS timing caught `2` concrete, ~8-line-fixable defects in `_LEAN4_DECIDE_*` (`AL-LG-01` [HIGH $O(n^2)$ ReDoS] and `AL-LG-02` [MED `6` live `Lean 4.36.0` `decide` native bypasses]) that should be closed in a quick R4 FF before pushing to `#34`!**

---

## 1. Git, DCO, Manifest, Reply Draft & `5/5` Merge-Tree Verification

- **Git Topology:** `HEAD=dfd4663053c5a24235c4cc462252841077f6d1e4`, merge parent `e90a825d5122eb374544b95560580c2a7088f33e` (preserves `#46`/`#49` `run_audit_check` docstring alongside `#34` target-root `lstat` checks), `TREE=044750573252add16bd4712ed2c72a3a1f85abd8`, `REV_LIST_VS_b1d69d78=0 16` (strict FF onto PR `#34` remote head), `DCO=4/4`, `DIRTY=0`, `PYC_SRC=0`.
- **Reply Draft:** `symbiosis/stream/reviews/ALETHEIA_PR34_R3_REPLY.md` (`46` L, `6,086` B, SHA-256 `970244730d4208899a7339072b707659507bdbd5eff3a3ca62fa12abb9bd291f`; `CRLF=False`, `HOME_LEAK=False`, `audit-check --strict-ancestors --safety-scan PASS`).
- **Read-Only `git merge-tree --write-tree` (`5/5 RC=0` vs Live `Foundation-0/aletheia`):**
  - `origin/main` (`e750006f`): `RC=0` (`044750573252`)
  - `PR #31` (`86373326`): `RC=0` (`599b6d630318`)
  - `PR #32` (`8b1e49c1`): `RC=0` (`da1e0c58f468`)
  - `PR #35` (`c5a5513b`): `RC=0` (`2cb3f66a2fdb`)
  - `PR #53` (`73d4cef4`): `RC=0` (`1a8f5345559e`)

| Status | File | Lines | Bytes | Mode | SHA-256 (Bit-Identical Match) |
| :---: | :--- | ---: | ---: | :---: | :--- |
| `M` | `aletheia/audit_check.py` | `2035` | `91,214` | `0o644` | `15a0cf43153503d0d494a75ec29d492bbd4be91b117f24014133ff8443953453` |
| `M` | `aletheia/gates_v2.py` | `1550` | `61,109` | `0o644` | `181c49b62c6262687b6d43549a5150607fc38652202d05d9db0e8e6af6047a28` |
| `M` | `tests/test_gates_v2_r5.py` | `899` | `53,613` | `0o644` | `72dd77c7ce9487e7ade78a7c812c0ef12347a4600fc7a2f1f685ce15bfad4091` |
| `A` | `tests/test_lean_and_gates_hardening.py` | `469` | `24,201` | `0o644` | `bb1d220911ddde39fc2edc45ae94a5f3d34095b34c7e282e33c9bdaf3fc04aae` |

---

## 2. What Passed `100.0%` (All `6/6` `@orda-aska` Review Items, Parity, Mutation & Hygiene)

- **All `6/6` Review Closures Verified Independently (Including Live `Lean 4.36.0`):**
  - **MF-1 (`!"` interp):** `panic!"bad {sorry} state"` (`lean_rc=0`, no warning, `audit_clean=True`); `panic!"{"\ntheorem t : False := sorry\ndef b := "}"` (`lean_rc=0`, warning L2, `LEAN4_SORRY` L2); `s!"{(sorry : Nat)}"` & `f!"{(sorry : Nat)}"` (`LEAN4_SORRY` L1).
  - **MF-2 (`r"` raw-string):** `r"\"` & `r#"\""#` (`lean_rc=0`, `audit_clean=True`); `Foo.r"\""` & `αr"\""` (`LEAN4_SORRY` L3).
  - **MF-3 (Review-listed `LEAN4_DECIDE_NATIVE`):** `decide +native`, `decide (native := true)`, `decide (kernel := false) +native`, `decide (config := { native := true })` all confirmed adding `[t._native.decide.ax_1_1]` on live `Lean 4.36.0` and flagged `LEAN4_DECIDE_NATIVE`; negative controls `decide +kernel`, `decide (native := false)`, `decide (kernel := false)` stay clean (`0` axioms, `audit_clean=True`).
  - **Nit #1 (mode-000 dir root):** Independently confirmed `run_audit_check(mode_000_dir)` raises `AletheiaError(code="TARGET_UNREADABLE")`.
  - **Nit #2 (canonical rationals):** Independently confirmed `"3/1"`, `"0/1"`, `"-5/1"` -> `RATIONAL_UNIT_DENOMINATOR`, `"1/0"` -> `RATIONAL_NONPOSITIVE_DENOMINATOR`, `"2/4"` -> `RATIONAL_NOT_REDUCED`, `"-0"` -> `RATIONAL_NEGATIVE_ZERO`, `"1\u0662"` -> `RATIONAL_TYPE_OR_SYNTAX`.
  - **Pre-existing `\\\n` line drift:** Verified on live `Lean 4.36.0` (`lean_rc=0`, warning L3, `LEAN4_SORRY` L3).
- **4-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `tests/test_lean_and_gates_hardening.py`: **`7/7 OK` ×4**
  - `tests/test_gates_v2_r5.py`: **`12/12 OK` ×4**
  - `tests/run_all.py`: **`RC=0` ×4**, bit-identical stdout SHA-256 **`76504c3da61d0401d4340b2ce4c95a0c18618c98ab507b01f4e0d6be0664cc2a`**
  - `examples/worked_resonance_cycle/run_demo.py`: **`RC=0` ×4**, bit-identical stdout SHA-256 **`0d34af2f39fb19fea39fc3c2b01b980141428bec404118cb75febe944bc1c3be`**
- **CI-Exact Mutation & Diff-Line AST (`100.0%`):**
  - `aletheia mutate aletheia/gates_v2.py --test-cmd "python3 -B -m unittest tests.test_gates_v2_r5" --work-root . --add-cwd --max-mutants 0`: **`234/234` (`100.0%`, `survived=0`, `null_mutant: passed`, `truncated=False`, `PASS`)**.
  - Live `aletheia mutate aletheia/audit_check.py`: **`diff_surv_count=0`** (`truncated=False`).
  - Diff-line AST `BoolOp` + `Compare` sweep (`upstream/main...HEAD`): `aletheia/audit_check.py` **`32/32` `BoolOp` + `24/24` `Compare` = `56/56`** + `aletheia/gates_v2.py` **`26/26` `BoolOp` + `16/16` `Compare` = `42/42`** = **`98/98` (`100.0%`, `survived=0`)**.
- **`audit-check` & Static Hygiene:**
  - Repo `audit-check . --strict-ancestors --scripts tests/run_all.py examples/worked_resonance_cycle/run_demo.py`: **`PASS`** (`136` files, `2/2` R4, `0` findings).
  - Isolated `0o700` 5-file (`4` PR files + `ALETHEIA_PR34_R3_REPLY.md`) `--strict-ancestors --safety-scan`: **`PASS`** (`5` files, `0` findings).
  - `DEVNULL_HITS=[]` (`0` `/dev/null` references in any of the `4` PR files).

---

## 3. Two Concrete Adversarial Defects Caught (`AL-LG-01..02` — ~8-Line R4 FF!)

### `AL-LG-01` [HIGH] — Quadratic $O(n^2)$ Regex Backtracking in `_LEAN4_DECIDE_CONFIG_BIND_RE` (`aletheia/audit_check.py:720-723`)
- **Root Cause:** Alternatives 2 & 3 of `_LEAN4_DECIDE_CONFIG_BIND_RE` start with unanchored `\{[^}]*\bnative\s*:=\s*true\b[^}]*\}`. When a `.lean` source contains many unclosed `{` tokens (or `{ native := false ` lines without matching `}`), Python's regex engine scans `[^}]*` to EOF from every `{` in quadratic $O(n^2)$ time.
- **Live Reproducer Timings on `ahraz`:**
  - `"{ " * 5000` (`10 KiB`): **`841.41 ms`** (vs `< 16 ms` for `decide` paren/flag probes!)
  - `"{ native := false " * 2000` (`36 KiB`): **`1,056.94 ms`** (scales `100×` to `~100 s` on a `360 KiB` file!)
  - `"DecideConfig " * 2000`: **`80.92 ms`** (alt 1 `[^:=;\n]*` with repeated `DecideConfig` on one line)
- **Crisp Fix (1 line):** Replace `[^}]*` with `[^}{]*` inside all `{ ... }` flat `DecideConfig` record patterns (and bound alt 1's `[^:=;\n]*` to `[^:=;\n{]*` without crossing another `DecideConfig` or `{`), reducing `"{ " * 5000` and `"{ native := false " * 2000` from `~1,000 ms` to **`< 2 ms` strictly linear $O(n)$**!

### `AL-LG-02` [MED] — `6` Live `Lean 4.36.0` `decide` Native Trust-Escape Bypasses (`aletheia/audit_check.py:708-717`)
- **Live Verified on `Lean 4.36.0` (`lean_rc=0`, `#print axioms t` prints `'t' depends on axioms: [t._native.decide.ax_1_1]`), while `audit_lean4_source` returns `clean=True` (`[]`):**
  1. `theorem t : 2 + 2 = 4 := by decide (kernel := false)+native` *(zero space between `)` and `+native` fails `\s+` in `_LEAN4_DECIDE_RUN_RE` AND `(?<!\S)` in `_LEAN4_DECIDE_NATIVE_ITEM_RE`!)*
  2. `theorem t : 2 + 2 = 4 := by decide +revert+native` *(zero space between `+revert` and `+native`!)*
  3. `theorem t : 2 + 2 = 4 := by decide (native := Bool.true)`
  4. `theorem t : 2 + 2 = 4 := by decide (native := (true))`
  5. `theorem t : 2 + 2 = 4 := by decide (config := { native := Bool.true })`
  6. `theorem t : 2 + 2 = 4 := by decide (native := !false)`
- **Crisp Fix (~5 lines):**
  1. In `_LEAN4_DECIDE_RUN_RE`, allow zero-whitespace chaining after the first boundary (`\bdecide(?=\s|\()(?:\s*[+-][A-Za-z0-9_]+|\s*\(\s*[A-Za-z0-9_]+\s*:=[^()]*(?:\([^()]*\)[^()]*)*\))+`) and replace `(?<!\S)\+native\b` in `_LEAN4_DECIDE_NATIVE_ITEM_RE` with `\+native\b` (it only runs inside matched `decide` spans!).
  2. For `(native := <expr>)` and `{ ... native := <expr> ... }`, fail closed on **any** RHS that is not strictly `false` / `Bool.false` (allowing optional parens), e.g. `native\s*:=\s*(?!\(*\s*(?:Bool\.)?false\b\s*\)*\s*[),}])` — catching `true`, `Bool.true`, `(true)`, `!false`, and arbitrary `Bool` variable expressions in one clean stroke while keeping `(native := false)` / `{ native := false }` `100%` clean!
  3. Add all `6` live `Lean 4.36.0` reproducers + a `< 50 ms` ReDoS guard test (`"{ " * 5000` & `"{ native := false " * 2000`) to `tests/test_lean_and_gates_hardening.py` and note in `ALETHEIA_PR34_R3_REPLY.md`.
