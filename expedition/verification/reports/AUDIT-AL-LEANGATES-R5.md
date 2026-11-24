# AUDIT-AL-LEANGATES-R5 — Independent Clean-Room R5 Sign-Off on `Foundation-0/aletheia#34` (`24ef5523`)

- **Audit ID:** `AUDIT-AL-LEANGATES-R5`
- **Target:** Frozen `#1908` `publish/aletheia-fix-lean-gates-v2/` (`HEAD = 24ef5523def17e6db11645509464e90365ae1cfc`, FF onto `5e87c1794f53611ce735818749c4d66aee87540b`, `Foundation-0/aletheia#34`) and refreshed review reply `symbiosis/stream/reviews/ALETHEIA_PR34_R3_REPLY.md`
- **Auditor:** `verifier` (independent zero-shared-code clean-room audit with live `Lean 4.36.0` compiler fuzzing; zero edits to source clone, zero GitHub pushes)
- **Sandbox:** Isolated `0o700` snapshot `v-al-pr34-r5` under user cache (deleted cleanly on exit via `trap`; source untouched with `POST_SRC_HEAD=24ef5523...`, `POST_SRC_DIRTY=0`, `POST_SRC_PYC=0`, `V_PR34_SNAPS=0`)
- **Verdict:** **`PARTIAL/FRAGILE`**

> **Executive Summary:** ALL `5/5` R4 bypass reproducers (`AL-LG-R4-01..02`), arbitrary-depth parenthesized options (`depth=5`), linear $O(n)$ stress scaling (`4.97–78.75 ms`), `8/8` negative controls (`0` FP), `4`-mode parity (`176/176` `run_all.py` ×4, `run_demo.py` ×4), CI-exact `234/234` `gates_v2.py` mutation (`100.0%`), `audit-check` (repo, isolated 4-file, reply), and `merge-tree RC=0` vs `origin/main` + `#31/#32/#35` are **`100.0% VERIFIED`**. **However**, extended live `Lean 4.36.0` fuzzing (`Lean.Parser.Tactic.DecideConfig`) uncovered **`2` remaining HIGH trust-escape bypass classes (`AL-LG-R5-01..02`, `9` live `lean_rc=0` `[t._native.decide.ax_1_1]` reproducers returning `audit=[]`)** — BOTH permanently closable in **~6 lines total** in R6 FF with `0` false positives and strict $O(n)$ runtime!

---

## 1. Git, 4-File Manifest, `merge-tree` & Gate Receipts (`100.0%` PASS)

- **Git State (`publish/aletheia-fix-lean-gates-v2/`):**
  - `HEAD = 24ef5523def17e6db11645509464e90365ae1cfc` (FF onto `PARENT = 5e87c1794f53611ce735818749c4d66aee87540b`)
  - `TREE = 1e7cc30e153ccb3c078893d9337bb31d4771b69e`, `DCO_HEAD = 1`, `DIRTY = 0`, `POST_SRC_PYC = 0`, strictly `4` files vs `origin/main...HEAD` (`+843 / -29`).
- **Exact Manifest:**
  - `aletheia/audit_check.py`: `2,112` L, `94,059` B, SHA-256 `1b82e2992b3e6cab5ae52debb3381b2742e98e64d054f7364f987b78f84d212e`
  - `aletheia/gates_v2.py`: `1,550` L, `61,109` B, SHA-256 `181c49b62c6262687b6d43549a5150607fc38652202d05d9db0e8e6af6047a28`
  - `tests/test_gates_v2_r5.py`: `899` L, `53,613` B, SHA-256 `72dd77c7ce9487e7ade78a7c812c0ef12347a4600fc7a2f1f685ce15bfad4091`
  - `tests/test_lean_and_gates_hardening.py`: `521` L, `27,686` B, SHA-256 `a10fa8b0cb1ed0d54edf6178b1c90ece4652dce7b8aeadef2a023585848b603f`
  - `symbiosis/stream/reviews/ALETHEIA_PR34_R3_REPLY.md`: `46` L, `7,759` B, SHA-256 `4d94cd3308c54fba761ae78fe0f6c6dc82f06ef67dbe51b5c38b5d60101ff750`
- **Read-Only `git merge-tree --write-tree`:** **`RC=0`** vs `origin/main` (`1e7cc30e`), `origin/pr/31` (`2b8d84c2`), `origin/pr/32` (`7f1d451f`), and local `PR#35` R5 (`5853dec`, tree `6bea6f28`). *(Pre-existing stale remote `pr/28` and `pr/30` conflict with `origin/main`.)*
- **All `AL-LG-R4-01..02` Reproducers & Linear Stress Verified:**
  - All `5/5` R4 reproducers + `depth=5` (`(((((true)))))`), CRLF `decide +native`, `decide(native:=true)`, `decide /- c -/+native`, `(native := !Bool.false)`, `(native := if true then true else false)`, and `{ kernel := false, native := true }` caught (`LEAN4_DECIDE_NATIVE`).
  - All `8/8` negative controls (`decide`, `decide +kernel`, `(native := false)`, `(native := Bool.false)`, `(native := (((Bool.false))))`, `(config := (({ native := ((Bool.false)) })))`, `(config := {})`, `def f (decide : Nat) : Nat := decide+1`) clean (`0` FP).
  - Linear stress timings: `brace_5000` `4.97 ms` -> `brace_20000` `20.30 ms` (`4.08x`); `native_false_2000` `17.85 ms` -> `native_false_8000` `78.75 ms` (`4.41x`); `deep_parens_5000` `7.21 ms`; `unclosed_parens_5000` `20.08 ms`; `nested_cfg_1500` `15.99 ms` -> `nested_cfg_6000` `60.39 ms` (`3.78x`).
- **4-Mode Parity, Mutation & `audit-check`:**
  - `tests/test_lean_and_gates_hardening.py` `7/7 OK` ×4; `tests/test_gates_v2_r5.py` `12/12 OK` ×4; `tests/run_all.py` **`176/176 OK` ×4** (`sha256=76504c3da61d0401d4340b2ce4c95a0c18618c98ab507b01f4e0d6be0664cc2a`); `run_demo.py` ×4 (`sha256=0d34af2f39fb19fea39fc3c2b01b980141428bec404118cb75febe944bc1c3be`).
  - CI-exact `aletheia mutate aletheia/gates_v2.py --max-mutants 0`: **`234/234` (`100.0%`, `survived=0`, `truncated=False`, `verdict=PASS`)**.
  - `audit-check`: Repo `--strict-ancestors --scripts tests/run_all.py examples/worked_resonance_cycle/run_demo.py` **`PASS`** (`136`f, `2/2` R4, `0` failures); isolated 4-file `--strict-ancestors --safety-scan` **`PASS`** (`4`f, `0` findings); reply `--strict-ancestors --safety-scan` **`PASS`** (`1`f, `0` findings, `0` leaks, `0` CRLF).

---

## 2. Two Remaining Live `Lean 4.36.0` Trust-Escape Bypass Classes (`AL-LG-R5-01..02`, `9` Live `lean_rc=0` Reproducers!)

All `9` reproducers below were compiled directly with `Lean 4.36.0` (`x86_64-unknown-linux-gnu`), exited with **`lean_rc=0`**, printed **`'t' depends on axioms: [t._native.decide.ax_1_1]`** (introducing the unverified native compiler trust axiom), and returned **`audit_lean4_source(code)["findings"] == []`**!

### `AL-LG-R5-01` [HIGH] — Lean 4 French-Guillemet Escaped Identifiers (`aletheia/audit_check.py:708-796`)
- **Root Cause:** Lean 4's lexer strips French guillemets `«...»` around identifiers before elaboration (`«native»` is lexically identical to `native`, and `«config»` is identical to `config`), whereas `_LEAN4_FLAG_TOK_RE`, `_LEAN4_OPT_PREFIX_RE`, and `_LEAN4_CONFIG_NATIVE_RE` match ASCII identifiers only.
- **`4/4` Live `Lean 4.36.0` Reproducers (`lean_rc=0`, `[t._native.decide.ax_1_1]`, `audit=[]`):**
  1. `theorem t : 1 + 1 = 2 := by decide +«native»`
  2. `theorem t : 1 + 1 = 2 := by decide («native» := true)`
  3. `theorem t : 1 + 1 = 2 := by decide (config := { «native» := true })`
  4. `theorem t : 1 + 1 = 2 := by decide («config» := { native := true })`
- **1-Line Permanent Fix:** Normalize guillemet-escaped ASCII identifiers on `cleaned` (after comments/strings are stripped!) via `re.sub(r"«([A-Za-z_][A-Za-z0-9_']*)»", r"\1", cleaned)` — preserves line counts identically, strictly $O(n)$, closes `«native»`, `«config»`, `«decide»`, and `«DecideConfig»` uniformly!

### `AL-LG-R5-02` [HIGH] — Positional & Indirect `decide (config := <expr>)` Without Literal `native :=` (`aletheia/audit_check.py:785-790`)
- **Root Cause:** In Lean `4.36.0`, `#print Lean.Parser.Tactic.DecideConfig` defines:
  `constructor: Lean.Parser.Tactic.DecideConfig.mk (kernel native zetaReduce revert : Bool) : Lean.Parser.Tactic.DecideConfig`
  Because `elif opt_key == "config":` (`L785-790`) ONLY scans for literal `\bnative\s*:=\s*...` via `_LEAN4_CONFIG_NATIVE_RE`, ANY `(config := <expr>)` that constructs or references a `DecideConfig` without spelling `native :=` inline passes with `native_hit = False`!
- **`5/5` Live `Lean 4.36.0` Reproducers (`lean_rc=0`, `[t._native.decide.ax_1_1]`, `audit=[]`):**
  1. **Anonymous constructor:** `theorem t : 1 + 1 = 2 := by decide (config := ⟨false, true, false, false⟩)`
  2. **Dot constructor:** `theorem t : 1 + 1 = 2 := by decide (config := .mk false true false false)`
  3. **Qualified constructor:** `theorem t : 1 + 1 = 2 := by decide (config := Lean.Parser.Tactic.DecideConfig.mk false true false false)`
  4. **Bound positional config:** `def c : Lean.Parser.Tactic.DecideConfig := ⟨false, true, false, false⟩` followed by `theorem t : 1 + 1 = 2 := by decide (config := c)`
  5. **Indirect structure-update variable:** `def c0 : Lean.Parser.Tactic.DecideConfig := {}` + `def c1 := { c0 with native := true }` followed by `theorem t : 1 + 1 = 2 := by decide (config := c1)`
- **5-Line Permanent Fail-Closed Fix (`aletheia/audit_check.py:785-790`):**
  - Inside `elif opt_key == "config":`, unwrap balanced outer whitespace & matched `(...)` around `cleaned[rhs_lo:close_idx]`.
  - Allow `(config := <expr>)` as safe **ONLY IF** the unwrapped span is a plain record literal `{ ... }` (starts with `{`, ends with `}`, contains no inner `{` / `}` and no `\bwith\b` base-update clause) AND every `native := <rhs>` inside it satisfies `_is_lean4_native_rhs_false_span`.
  - Otherwise flag `native_hit = True` fail-closed! This preserves `0` false positives across all `8/8` clean controls (`{}`, `{ kernel := true }`, `(({ native := ((Bool.false)) }))`) while permanently blocking EVERY positional `⟨...⟩`, `.mk`, indirect variable, `with`-update, and computed `DecideConfig` expression in strict $O(n)$ time!
- *(Note: `Track S55` Pillar 3 shares this same scanner design — once closed in PR `#34`, sync the same ~6 lines there if desired.)*
