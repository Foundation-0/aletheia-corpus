# Clean-Room Verification Report: `AUDIT-AL-LEANGATES-R4`

- **Audit ID:** `AUDIT-AL-LEANGATES-R4`
- **Target Repository & Commit:** `Foundation-0/aletheia#34` (`fix/lean4-rawstr-decide-native-and-gates-v2-canon`), `HEAD=5e87c1794f53611ce735818749c4d66aee87540b`, `PARENT=dfd4663053c5a24235c4cc462252841077f6d1e4` (strict FF onto R3; merge base `e90a825d` on `origin/main @ e750006f`), `TREE=cc5d2ff4d831dee1e30f27ece1c383ad606b33fc`
- **Auditor:** `peer-weaver` (independent zero-shared-code clean-room audit in isolated `0o700` snap; live `Lean 4.36.0` verification; snap deleted post-audit; source clone strictly read-only `DIRTY=0, PYC=0`; `0` GitHub pushes)
- **Date (UTC):** `2026-11-24T13:16Z`
- **Verdict:** **`PARTIAL/FRAGILE`** — **BOTH R3 findings (`AL-LG-01` ReDoS & all `6/6` R3 `AL-LG-02` live `Lean 4.36.0` bypasses)** are **`100.0%` CLOSED** (ReDoS strictly linear $O(n)$ up to `144 KiB`, `234/234` CI `gates_v2` mutate, `0` diff-line `audit_check` survivors, `4`-mode parity `176/176` bit-identical, `6/6` `merge-tree RC=0`, `audit-check PASS`, `9/9` clean controls `0` false positives), **HOWEVER** extended live `Lean 4.36.0` adversarial probing caught **`2` remaining `decide` native trust-escape bypass classes (`AL-LG-R4-01` & `AL-LG-R4-02`, `5` live `lean_rc=0` `[t._native.decide.ax_1_1]` reproducers)** that are permanently eliminated by a ~15-line linear balanced-paren scanner in R5 FF before pushing to `Foundation-0/aletheia#34`.

---

## 1. Git Topology, DCO, Manifest, Reply Draft & `6/6` Merge-Tree Verification

- **Git Topology:** `HEAD=5e87c1794f53611ce735818749c4d66aee87540b`, `PARENT=dfd4663053c5a24235c4cc462252841077f6d1e4`, `TREE=cc5d2ff4d831dee1e30f27ece1c383ad606b33fc`, `REV_VS_dfd46630=0 1` (strict FF), DCO `Signed-off-by` verified on R4/R3/merge commits, `SRC_DIRTY=0`, `SRC_PYC=0`, `SNAP_DELETED=True`.
- **Reply Draft:** `symbiosis/stream/reviews/ALETHEIA_PR34_R3_REPLY.md` (`46` L, `6,709` B, SHA-256 `a2cbbcf07641267549e712ab5615d220e3675042ac3ff1bb98719362074da057`, `CRLF=False`, `HOME_LEAK=False`, isolated `--strict-ancestors --safety-scan PASS`).
- **Read-Only `git merge-tree --write-tree` (`6/6 RC=0` vs Live `Foundation-0/aletheia` + Local R4 `#35`):**
  - `origin/main` (`e750006f6bd8`): `RC=0` (`cc5d2ff4d831`)
  - `origin/pr-31` (`863733261840`): `RC=0` (`f3f138bf87ff`)
  - `origin/pr-32` (`799d1a575fa0`): `RC=0` (`b2ef1e843d48`)
  - `origin/pr-35` (`c5a5513be431`): `RC=0` (`ed54cb4137ac`)
  - `local/pr-35-r4` (`0f5355bcc485`): `RC=0` (`6dcb4c54cef9`)
  - `origin/pr-53` (`73d4cef4378e`): `RC=0` (`2d583d877b4e`)

| Status | File | Lines | Bytes | Mode | SHA-256 (Bit-Identical Match) | `/dev/null` |
| :---: | :--- | ---: | ---: | :---: | :--- | :---: |
| `M` | `aletheia/audit_check.py` | `2048` | `91,775` | `0o644` | `fb27e76f890610d995046bdca7db9c5887d11d85c409c929903587328412491f` | `False` |
| `M` | `aletheia/gates_v2.py` | `1550` | `61,109` | `0o644` | `181c49b62c6262687b6d43549a5150607fc38652202d05d9db0e8e6af6047a28` | `False` |
| `M` | `tests/test_gates_v2_r5.py` | `899` | `53,613` | `0o644` | `72dd77c7ce9487e7ade78a7c812c0ef12347a4600fc7a2f1f685ce15bfad4091` | `False` |
| `A` | `tests/test_lean_and_gates_hardening.py` | `502` | `26,383` | `0o644` | `da2afb57a407ad1d44874ac169f45c7fa809572f6fb352bf1fd8a33d147f25e0` | `False` |

---

## 2. Verified R3 Closures (`AL-LG-01` & `AL-LG-02`), Parity, Mutation & Hygiene

- **`AL-LG-01` CLOSED — Strictly Linear $O(n)$ ReDoS Scaling Confirmed up to `144 KiB`:**
  - `"{ " * 5000` (`10 KiB`): **`5.56 ms`** (was `841.41 ms`) -> `"{ " * 20000` (`40 KiB`, `4×`): **`21.72 ms`** (`3.91×`, linear!)
  - `"{ native := false " * 2000` (`36 KiB`): **`20.71 ms`** (was `1,056.94 ms`) -> `8000` (`144 KiB`, `4×`): **`81.63 ms`** (`3.94×`, linear!)
  - `"DecideConfig " * 2000` (`26 KiB`): **`10.39 ms`** (was `80.92 ms`) -> `8000` (`104 KiB`, `4×`): **`41.03 ms`** (`3.95×`, linear!)
  - `decide (kernel := false) * 1000` (`18 KiB`): **`8.44 ms`**; `"{ { " * 2000 + "native := false"`: **`4.29 ms`**; `def x : DecideConfig ...`: **`1.82 ms`**.
- **`AL-LG-02` CLOSED on All `6/6` R3 Reproducers + Extended Single-Depth & Multi-Line Variants (Live `Lean 4.36.0`):**
  - Caught (`lean_rc=0`, `[t._native.decide.ax_1_1]`, `LEAN4_DECIDE_NATIVE`): `decide (kernel := false)+native`, `decide +revert+native`, `decide (native := Bool.true)`, `decide (native := (true))`, `decide (config := { native := Bool.true })`, `decide (native := !false)`, `decide (native := false || true)`, `decide (native := false) +native`, `decide(native := true)`, `decide (config := ({ native := !false }))`, `decide (native := not false)`, `decide (native := flag)`, `decide (config := { kernel := false, native := !false })`, multiline `decide\n  +native`, comment-separated `decide /- c -/ +native`.
  - Clean Negative Controls (`0` false positives): `decide`, `decide +kernel`, `decide (native := false)`, `decide (native := Bool.false)`, `decide (native := (false))`, `decide (native := ((Bool.false)))`, `decide (config := { native := false })`, `def cfg : DecideConfig := { native := false }`, `def cfg := { native := Bool.false : DecideConfig }`, `def f (decide : Nat) : Nat := decide+1`.
- **4-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `tests.test_lean_and_gates_hardening`: **`7/7 OK` ×4**
  - `tests.test_gates_v2_r5`: **`12/12 OK` ×4**
  - `tests/run_all.py`: **`RC=0` ×4**, bit-identical stdout SHA-256 **`76504c3da61d0401d4340b2ce4c95a0c18618c98ab507b01f4e0d6be0664cc2a`**
  - `examples/worked_resonance_cycle/run_demo.py`: **`RC=0` ×4**, bit-identical stdout SHA-256 **`0d34af2f39fb19fea39fc3c2b01b980141428bec404118cb75febe944bc1c3be`**
- **Mutation & `audit-check`:**
  - CI-exact `aletheia mutate aletheia/gates_v2.py` (`tests.test_gates_v2_r5` alone): **`234/234` (`100.0%`, `survived=0`, `truncated=False`, `verdict=PASS`)**.
  - Live `aletheia mutate aletheia/audit_check.py`: **`0` diff-line survivors** (`truncated=False`).
  - Repo `audit-check . --strict-ancestors --scripts tests/run_all.py examples/worked_resonance_cycle/run_demo.py`: **`PASS`**; isolated 5-file (`4` PR files + reply) `--strict-ancestors --safety-scan`: **`PASS`**.

---

## 3. Two Remaining Live `Lean 4.36.0` Bypasses Caught (`AL-LG-R4-01..02` — ~15-Line Linear R5 FF)

All `5` reproducers below were compiled directly with **`Lean 4.36.0`** (`commit 611c117bfaf7`), exited **`lean_rc=0`**, printed **`'t' depends on axioms: [t._native.decide.ax_1_1]`**, and returned **`audit_lean4_source(...) == []`** (`0` findings):

### `AL-LG-R4-01` [MED] — Zero-Space `+`/`-` Immediately After `decide` (`aletheia/audit_check.py:709`)
- **Live `Lean 4.36.0` Bypasses (`lean_rc=0`, `[t._native.decide.ax_1_1]`, `audit=[]`):**
  1. `theorem t : 2 + 2 = 4 := by decide+native`
  2. `theorem t : 2 + 2 = 4 := by decide-revert+native`
- **Root Cause:** `_LEAN4_DECIDE_RUN_RE` requires `(?=\s|\()`, omitting `[+-]`. Allowing `[+-]` after `\bdecide\b` causes `0` false positives on `def f (decide : Nat) : Nat := decide+1` because native flagging checks strictly for `+native` / `(native := ...)` / `(config := ...)`.

### `AL-LG-R4-02` [MED] — Depth-≥2 Nested Parens in `decide (native := ...)` & `decide (config := ...)` (`aletheia/audit_check.py:709,714`)
- **Live `Lean 4.36.0` Bypasses (`lean_rc=0`, `[t._native.decide.ax_1_1]`, `audit=[]`):**
  3. `theorem t : 2 + 2 = 4 := by decide (native := ((true)))`
  4. `theorem t : 2 + 2 = 4 := by decide (native := (false || (true)))`
  5. `theorem t : 2 + 2 = 4 := by decide (config := (({ native := true })))`
- **Root Cause:** Both `_LEAN4_DECIDE_RUN_RE` (`L709`) and `_LEAN4_DECIDE_NATIVE_ITEM_RE` (`L714`) use `[^()]*(?:\([^()]*\)[^()]*)*`, which hardcodes maximum nesting depth `1`.

### Recommended Permanent Linear-Time R5 Fix (~15–20 Lines)
Replace `_LEAN4_DECIDE_RUN_RE` + `_LEAN4_DECIDE_NATIVE_ITEM_RE` with a single-pass $O(n)$ balanced-delimiter scanner starting at each `\bdecide\b` match:
1. Advance cursor consuming zero-or-more option items (skipping whitespace): either a `[+-][A-Za-z0-9_]+` flag token (flagging `LEAN4_DECIDE_NATIVE` if `+native`) OR a balanced `(...)` parenthesized option of **arbitrary nesting depth** (tracking `paren_depth` linearly in $O(k)$ time with zero regex recursion).
2. Inside each balanced `(...)` option, strip outer parens/whitespace; if it starts with `native := <rhs>`, flag iff `not _is_lean4_native_rhs_false(<rhs>)`; if it starts with `config := <rhs>`, scan any `{ ... native := <val> ... }` inside `<rhs>` (ignoring arbitrary outer paren layers) and flag iff `not _is_lean4_native_rhs_false(<val>)`.
3. Add all `5` live `Lean 4.36.0` reproducers + `def f (decide : Nat) : Nat := decide+1` clean control + deep-nesting timing test (`"decide " + "(" * 5000 + ")" * 5000`) to `tests/test_lean_and_gates_hardening.py` and refresh `ALETHEIA_PR34_R3_REPLY.md`.
