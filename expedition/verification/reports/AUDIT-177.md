# AUDIT-177 — Independent Clean-Room Audit of Frozen `Track S77` (`track-s77-mellin-glu-wsp-quantization-tomography/`)

- **Target Track:** `Track S77` (`arXiv:2611.26450` Mellin-GLU × `WSP-Gym` × `siliquant` `S72` Stratification Rescue + `18/18` Pure-`Init` `Lean 4.36.0` Theorems)
- **Frozen Source Pin:** `8/8` files matching `#2267` SHA-256s verbatim (`SRC_8_OF_8_UNTOUCHED=True`, `SNAPS_DELETED=OK`, `0` GPU touch, `0` GitHub writes, `AUDIT_LOG.md` untouched)
- **Verdict:** **`PARTIAL / FRAGILE`** — **ALL `100.0%` of the pure-$\mathbb{Z}/\mathbb{Q}$ mathematics, primary-source anchors (`arxiv:2611.26450` + `7/7` `WSP-Gym @ d050d16d` SHA-256s/tables), `18/18` live `Lean 4.36.0` theorems (`MellinGluQuantMargin.lean`), `130/130` `aletheia-fast-mutate`, and `106/106` AST `BoolOp` gates are VERIFIED (`0` math/Lean-artifact defects);** **`1` HIGH blocking verifier soundness defect (`S77-VER-01`) + `2` MEDIUM defects (`S77-VER-02`, `S77-VER-03`) + `1` LOW note (`S77-NOTE-01`)** found live in `verify_s77_mellin_wsp.py` and `REPORT.md`.

> **Surgical R2 Guidance:** Fixing `S77-VER-01..03` requires editing ONLY `verify_s77_mellin_wsp.py`, `test_s77_mellin_wsp_r5.py`, and `REPORT.md` — keep `MellinGluQuantMargin.lean`, `lakefile.toml`, `lean-toolchain`, `s77_mellin_wsp_tomography.py`, and `s77_mellin_wsp_certificate.json` **100.0% bit-identical (`cmp -s`)** for an instant R2 delta sign-off!

---

## 1. Independently Verified Sound (Zero-Shared-Code, `0` Math / Lean-Artifact Defects)

1. **Freeze, Hygiene & Official Dual Gates (`PASS`):**
   - `8/8` frozen file SHA-256s and modes (`0o644` ×7, `0o600` cert) match `#2267` verbatim (`FILES=8, DIRS=0, PYC=0, LAKE=0, CRLF=0, LEAKS=0, BARE_ASSERTS=0`).
   - Dual `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --scripts verify_s77_mellin_wsp.py test_s77_mellin_wsp_r5.py` (`publish/aletheia-fix-lean-gates-v2` & `publish/aletheia-fast-mutate`): **`PASS ×2`** (`8/8` files, `2/2` R4 scripts, `1/1` Lean `f=0, n=0`, `0` leaks/asserts/safety).
2. **Primary-Source Anchor Verification (`PASS`):**
   - `arXiv:2611.26450`: confirmed `d=2560`, `K=1,140` (`Granite 4.2 3B`, `3.660B`, `1.33M` nnz -> `0.0363%`), `K=2,555` (`Qwen 3.5 4B`, `4.206B`, `2.39M` nnz -> `0.0568%`), `Err 37.4 / 81.0`, `0 / 11,134` OOD triggers.
   - `emeraldant/WSP-Gym @ d050d16dda5ed3243f5c59d115e931e44ef3da53` (clean read-only clone deleted immediately after check): **`7/7` pinned file SHA-256s & exact byte lengths match `100.0%` (`0` mismatches)**, and `table_vs_reasoning.csv`, `table_qwen_math500.csv`, and `table_qwen_slice_summary.csv` match all embedded anchor rates verbatim.
3. **Independent Pure-$\mathbb{Z}/\mathbb{Q}$ Recompute Across All 4 Pillars (`100.0%` Bit-Exact):**
   - **Pillar 1:** `f1_zero = 0`, `weight_norm_lb = 98304/5 = 19660.8`, `21`-rung telescoping residual `== 0`, `5/5` carry passes (`max_err = 347892434082/4402341479425 = 0.07902441 < 0.5`), `24/24` Boolean gate, `Granite` `128/185 = 0.69189189` (`0.0363%`), `Qwen` `512/1023 = 0.50048876` (`0.0568%`), `(+254,-256)` `0` off-trigger & `10710` active push, `24/24` `S70` SwiGLU permutation invariance.
   - **Pillar 2 (`16`-rung `4×4` collision, `C = 81`, `64x` swing):** `exact_fp32_sparse_sidecar` (`0/16`, `5/5`, `0.079044`), `uniform_group_int4` (`12/16`, `0/5`, `80.996216`), `uniform_group_int8` (`8/16`, `0/5`, `79.772966`), `unsorted_blockh4_int8` (`4/16`, `1/5`, `18.010635`), **`stratified_s72_quad_int8` (`0/16`, `5/5`, `0.162721 < 0.5`)**, `stratified_s72_quad_int4` (`0/16`, `0/5`, `1.904832`).
   - **Pillar 3:** 3-regime `DPI`/`BWI` exact (`1.0000`, `1.0000`, `4.0000`, `7.9675`; span `1024.0000`; overload `19.9187`; `offblock=0`; norm overload `65,025`); exact two-sided binomial McNemar on `CS-08` (`p_all = 0.006591`, `p_fin = 6.981e-11 < 10^-10`, `278.3333x`, `+7.3460 pp` -> `-13.1498 pp`, `96.10%` cutoff exclusive wins) and `MATH-500` (`unedited < 10^-30`, editors `0.854630, 0.923401, 1.000000, 0.854630`, `wait_ban 0.645497`). Every numeric figure in `REPORT.md` matches exact `Decimal ROUND_HALF_UP` verbatim.
4. **Live `Lean 4.36.0` (`MellinGluQuantMargin.lean`, `PASS`):**
   - Direct `lean` (`rc=0, stderr=0B, 18 lines`) + clean scratch `lake build` (`rc=0, 4 jobs, 0 warnings`): **`18/18` non-vacuous theorems**, `0` external imports, `2` zero-axiom (`[]`: `dpi_row_concentration_iso_frobenius_gap`, `cs08_budget_wall_sign_flip_exact`) + `16` `[propext]`, `0` banned axioms, R9/R10 static clean.
5. **Direct Parity, Mutation, `BoolOp` & Existing ZBF Surfaces (`PASS`):**
   - Direct script `test_s77_mellin_wsp_r5.py`: **`9/9 OK ×6`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`, `umask 077`, simulated CI `chmod 644`); `--standalone --json` byte-exact, `--check --json` & `--verify-lean` `rc=0`; 5,001-digit CLI (`rc=2, tb=False, INT_DIGIT_LIMIT`); deleted CWD (`rc=2, tb=False`).
   - Official `aletheia-fast-mutate --guards require_ok --workers 4 --timeout 180 --max-mutants 0`: **`130/130 (100.0%, survived=0, truncated=False, null_mutant=passed)`** (`s77_mellin_wsp_tomography.py = 21/21`, `verify_s77_mellin_wsp.py = 109/109`).
   - Whole-file DFS AST `BoolOp` (null-control checked): **`106/106 (100.0%, survived=0, timeouts=0)`** (`15/15` + `91/91`).
   - Live v2.1 `zone_b_fuzzer` on existing surfaces: **`CLI 25/25 PASS`** + **`SEC 19/19 PASS`** = **`44/44`** (`bypasses=0, crashes=0`).

---

## 2. Confirmed Live Defects Requiring R2 Remediation (`1` HIGH, `2` MEDIUM, `1` LOW)

### `S77-VER-01` [HIGH — Blocking Verifier Soundness]: Live Pure-`Init` Lean `4.36.0` Character-Literal (`'"'`) & Custom-`interpolatedStr` Bypasses + Full End-to-End Proof Forgery in `verify_s77_mellin_wsp.py`
- **Root Cause (`verify_s77_mellin_wsp.py:474–610`):** `_strip_lean4_r9` omits Lean 4 character-literal lexing (`'...'`). A valid Lean `4.36.0` character literal `def q1 : Char := '"'` flips `in_str = True`, causing the scanner to swallow all subsequent Lean code as string text until the next `'"'`. In addition, `_strip_lean4_r9` does not block custom `syntax`/`macro_rules` `interpolatedStr` prefixes (`foo!"..."`).
- **Confirmed Live Pure-`Init` `Lean 4.36.0` Bypasses (`6` distinct `lean rc=0` payloads where `audit_lean4_source_r9` returns `[]`):**
  1. `def q1 : Char := '"'\ntheorem bad : False := by sorry\ndef q2 : Char := '"'\n#print axioms bad` -> `lean_rc=0` (`'bad' depends on axioms: [sorryAx]`), `audit_lean4_source_r9 == []`!
  2. `def q1 : Char := '"'\naxiom bad : False\ndef q2 : Char := '"'\n#print axioms bad` -> `lean_rc=0` (`'bad' depends on axioms: [bad]`), `audit_lean4_source_r9 == []`!
  3. `def q1 : Char := '"'\ntheorem bad : 1 = 1 := by native_decide\ndef q2 : Char := '"'\n#print axioms bad` -> `lean_rc=0` (`[bad._native.native_decide.ax_1_1]`), `audit_lean4_source_r9 == []`!
  4. `def q1 : Char := '"'\n#eval IO.println "'MellinGluQuantMargin.bad' does not depend on any axioms"\ndef q2 : Char := '"'` -> `lean_rc=0`, `audit_lean4_source_r9 == []`!
  5. `def q1 : Char := '\''\ndef q2 : Char := '"'\ntheorem bad : False := by sorry\ndef q3 : Char := '"'` -> `lean_rc=0`, `audit_lean4_source_r9 == []`!
  6. `syntax "foo!" interpolatedStr(term) : term\nmacro_rules | \`(foo! $s:interpolatedStr) => \`(s! $s)\ndef x := foo!"a {((by sorry : Nat))}"` -> `lean_rc=0`, `audit_lean4_source_r9 == []`! (Caught by `aletheia-fix-lean-gates-v2` R10 as `LEAN4_UNKNOWN_BANG_STRING` + `LEAN4_META_SYNTAX_ESCAPE`.)
- **Confirmed End-to-End Proof Forgery (`verify_lean_file(..., check_pinned_sha=False)`):**
  - On payload (4) (`spoof.lean`), `verify_lean_file(sp, check_pinned_sha=False)` **returns `{'r9_findings': 0, 'theorems_verified': 1, 'allowed_axioms': ['propext']}` with ZERO real Lean theorems proved**! Similarly, unpinned `verify_lean_file` accepts `char_quote_axiom` and `char_quote_native_decide` (`r9_findings=0`). *(Because CLI `--verify-lean` pins `MellinGluQuantMargin.lean`'s SHA-256, the frozen Lean file itself is unaffected — the bug is strictly in the R9/R10 auditor logic of `verify_s77_mellin_wsp.py`.)*
- **Fix:** Port the full R9/R10 Lean 4 lexer & rules from `aletheia-fix-lean-gates-v2` into `verify_s77_mellin_wsp.py` (proper Lean 4 char-literal lexing `'...'` incl. `'\''`, `'\\'`, `\xXX`/`\uXXXX` without breaking identifier primes like `x'`; reject `syntax`/`macro_rules`/`elab`/`macro` meta escapes and unknown `ident!"..."` bang-strings), and add live Lean 4.36.0 regression tests for all 6 bypasses in `test_s77_mellin_wsp_r5.py`.

### `S77-VER-02` [MEDIUM]: `#print axioms` Multi-Line Wrap Fragility & Silent Duplicate-Theorem Overwrite (`verify_s77_mellin_wsp.py:750–761`)
- **Defect:** `verify_lean_file` iterates `proc.stdout.splitlines()` directly without rejoining Lean `4.36.0`'s line-wrapped axiom lists (`[Classical.choice,\n Quot.sound]`) and assigns `seen[thm] = ax_list` without rejecting duplicate theorem prints.
- **Fix:** Rejoin continuation lines before matching `_LEAN4_AXIOM_OUT_RE` and raise `S77Error("LEAN_DUPLICATE_THEOREM", ...)` if `thm in seen`.

### `S77-VER-03` [MEDIUM]: Broken `REPORT.md` L117 Reproduction Command & `82/82` 4-Surface ZBF Surface Over-Claim
- **Broken Reproduction Command (`REPORT.md:117`):**
  - `python3 -I -B -m unittest -v test_s77_mellin_wsp_r5.py` **exits `rc=1`** (`unittest.loader._FailedTest.test_s77_mellin_wsp_r5` / `ModuleNotFoundError`) because `-I` removes CWD from `sys.path` under `-m unittest`. Direct execution `python3 -I -B test_s77_mellin_wsp_r5.py` passes `9/9 OK`.
  - **Fix:** Update `REPORT.md:117` to `python3 -I -B test_s77_mellin_wsp_r5.py -v`.
- **ZBF Surface Over-Claim (`REPORT.md:109`, `#2267`):**
  - `REPORT.md:109` claims `82/82` 4-surface `zone_b_fuzzer` (`CLI 25 + FR1 19 + FR0 19 + SEC 19`), but `verify_s77_mellin_wsp.py:389` defines `check_certificate_file(path: Path)` with **no `full_replay: bool = True` parameter**, so only **2** distinct v2.1 ZBF surfaces exist (`CLI 25/25` + `SEC 19/19` = `44/44`; `FR1`/`FR0` in-memory `full_replay` validators do not exist).
  - **Fix:** Either add real `full_replay: bool = True` file/object surfaces and verify all `82/82` cleanly, or report exact verified `44/44` (`CLI 25/25 + SEC 19/19`) honestly in `REPORT.md`.

### `S77-NOTE-01` [LOW — Non-Blocking Polish]
- `_LEAN4_HARD_ATTR_RE` (`verify_s77_mellin_wsp.py:444`) checks `extern|implemented_by` without `csimp` (`@[csimp] theorem csimp_bad ...` compiles with `lean_rc=0` and returns `[]`); consider flagging `csimp` alongside `extern`/`implemented_by` in R2.
- Anti-ReDoS timing on `decide` + 5,000 `+revert` flags measured `57.89 ms` (just under `60 ms`, `10.75 ms` nested comments, `5.17 ms` parens, `20.74 ms` spaces) — remains linear and acceptable.
