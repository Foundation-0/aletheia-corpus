# Round-3 Final Adversarial & Formal Audit — `GLGaugeTheory` (`arm4_gl_gauge_theory`)

**Audit Verdict: `PASS`** — **P0: 0 | P1: 0 | P2: 4**

Headline outcome **stands**: 315/315 explicit declarations, 220 theorems, 44 core theorems, axioms ⊆ `{propext, Quot.sound}`, 0 `sorryAx` / `Classical.choice` / `ofReduceBool` / `trustCompiler`, 657 compiled-env constants with 0 unaudited and 0 forbidden, all exact-`Q` oracle values independently re-derived, 27/27 negative-tamper controls present and target-specific. All four remaining items are non-blocking hardening / release-labeling nits.

**Execution constraint honored:** only `read_file`, `grep_search`, `glob` against `…/q129_arm4_r3_audit/src/`. No shell, no writes, no delegation. Consequently: SHA-256 values were cross-checked for *inter-artifact consistency* but **not recomputed**; `lake build RC=0`, the 657-constant env census, and the runtime pass of T1–T27 are **attested by the artifact, not re-executed here**. I verified the code paths that produce them are sound and fail-closed.

---

## 1. Coverage Manifest (15/15 files, 9,409 lines, every slice read)

| # | File | Slices read | OK |
|---|---|---|---|
| 1 | `LICENSE` | 1–202 | ✔ |
| 2 | `PREREG_Q129_ARM4_GL.md` | 1–42 | ✔ |
| 3 | `README.md` | 1–59 | ✔ |
| 4 | `STAGE1_REPORT.md` | 1–74 | ✔ |
| 5 | `STAGE1_VERDICT.json` | 1–210 | ✔ |
| 6 | `lean/lean-toolchain` | 1–1 | ✔ |
| 7 | `lean/lake-manifest.json` | 1–6 | ✔ |
| 8 | `lean/lakefile.toml` | 1–9 | ✔ |
| 9 | `lean/GLGaugeTheory.lean` | 1–7 | ✔ |
| 10 | `lean/VerifyAxioms.lean` | 1–332 | ✔ |
| 11 | `lean/GLGaugeTheory/FieldQ.lean` | 1–450, 451–900, 901–1350, 1351–1735 | ✔ |
| 12 | `…/BilinearGLGaugeObstruction.lean` | 1–450, 451–900, 901–1199 | ✔ |
| 13 | `…/HankelRankLowerBound.lean` | 1–450, 451–900, 901–961 | ✔ |
| 14 | `…/KroneckerWalshSpectral.lean` | 1–450, 451–900, 901–1350, 1351–1563 | ✔ |
| 15 | `verify_gl_gauge.py` | 1–450, 451–900, 901–1350, 1351–1800, 1801–2250, 2251–2700, 2701–3014 | ✔ |

---

## 2. R2 Closure Matrix (8/8)

| R2 ID | Status | Exact verification evidence |
|---|---|---|
| **R2-P1-01** command-prefix / modifier extractor bypass + full-env coverage | **CLOSED** | `verify_gl_gauge.py:110-162` bans `open/partial/scoped/local/mutual/private/protected/noncomputable/unsafe/lemma/example/class/universe/deriving/infix*/prefix/postfix/initialize/macro*/elab/syntax/variable/include/omit/attribute/export/notation/set_option/axiom/opaque/sorry/sorryAx/admit/native_decide/grind/simp/dsimp`. Lexer `:565-749` handles nested `/- -/`, `r#"…"#`, recursive `s!"{…}"` via `lex_code(stop_on_rbrace=True)`, char literals; guillemets rejected `:1022`, hidden-Unicode `:1021`. `where` restricted to header-only, no `:=`, exactly one token `:1063-1074`; non-leading decl keyword `:1075-1082`; malformed header `:1119-1170`; `;`-chained decls `:1055`; `theorem` token/leading parity `:982-988`. Live: probe `:1351-1377` emits kind + 6 flags + `collectAxioms` for **every** constant of `GLGaugeTheory*`; gates `:1548-1585` (`axiom/opaque/none` kinds, axiom-subset, `pub_set ⊆ env`, 0 unaudited). Accounting `:1389-1422` requires a **public** strict owner (`:1380-1386`) and only accepts ctor/proj/rec/auxrec/noConf, `_STRUCT_AUX_TAILS`/`eq_def`, or `is_internal∨is_matcher` **and** `_COMPILER_INTERNAL_TAIL_RE` (`:1345-1349`). **T26 `:2864-2884`** is target-specific: 8 static probes each assert their own code (`LEAN_FORBIDDEN_TOKEN` ×5, `LEAN_FORBIDDEN_WHERE` ×2, `LEAN_NON_LEADING_DECL` ×1 + span probe), and the live arm injects `open Nat in theorem sneakyOpenDecl` into a `/tmp` copy and asserts **`LIVE_LEAN_UNAUDITED_ENV_CONST`** — I traced it: `rfl` proof ⇒ 0 forbidden axioms, name not in `pub_set`, `_longest_strict_owner_in` finds no public owner (`GLGaugeTheory` ∉ `pub_set`) ⇒ `unaudited_consts` non-empty ⇒ that exact code. No residual bypass found: any hidden constant carrying `sorryAx`/`Classical.choice` is caught by the axiom-subset gate **independently** of accounting. |
| **R2-P2-01** dir-fd leak / read-write TOCTOU | **CLOSED** | `:276-298`: `cur_fd` opened at `/`, `handed_off` flag, `except OSError` → typed error, **`finally: if not handed_off and cur_fd >= 0: os.close(cur_fd)`** — `require()` raises `VerificationError` (a `RuntimeError`, `:256-260`), which skips `except OSError` but still hits `finally`, so no leak on `PATH_BAD_SEGMENT`. Every ancestor uses `O_RDONLY\|O_DIRECTORY\|O_NOFOLLOW\|O_CLOEXEC` (`:280`), `..`/`.` rejected (`:284`). `:301-311` post-read `S_ISREG` + `st_ino`/`st_dev`/`st_size==total`/`st_mtime_ns`. `:313-343` `O_NOFOLLOW` leaf, pre/post `fstat`, 16 MiB cap, `finally` closes both fds. `:362-398` `O_EXCL\|O_NOFOLLOW` temp + `fsync` + `renameat` via dirfds, `created` flag drives temp unlink. **T27 `:2886-2892`** counts `/proc/self/fd` before/after a `PATH_BAD_SEGMENT` failure; **T20 `:2776-2790`** exercises size, `mtime_ns`, and short-read mismatch. |
| **R2-P2-02** Python self-AST hardening | **CLOSED** (residual alias gap → R3-P2-01) | `:173-174` `ALLOWED_MATH_ATTRS={isfinite,copysign}`, `ALLOWED_SYS_ATTRS={argv,executable,stderr,stdout,write}`; `:175-190` dynamic-root allowlist; `:192-226` `BANNED_DUNDER_ATTRS` incl. `modules/_getframe/_current_frames/f_globals/f_builtins/f_locals/f_back/gi_frame/cr_frame/ag_frame/func_globals/__truediv__/__float__/__globals__/__subclasses__`. `:2021-2030` root resolution walks `Attribute` chains to a `Name`/`Subscript`/`Call`. `:2056-2111` bans `Assert`, float/complex `Constant`, `BinOp Div`, `AugAssign Div/Pow`, `banned_imports`, relative/star imports, `banned_calls` **references** (not just calls), dynamic-root attrs, dynamic call targets. `:2114-2118` pure-Q `math` ban over all 16 `PURE_Q_FUNCTION_NAMES` (`:228-245`). **T24 `:2833-2848`**: 14 probes, each asserting its own code — I confirmed BFS visit order makes `sys.modules["math"].sqrt(2)` fire `HYGIENE_BANNED_DYNAMIC_ATTR_ROOT` (outer `.sqrt` on `Subscript` root visited before inner `.modules`), and `sys._getframe().f_globals` fire `HYGIENE_BANNED_DUNDER_ATTR`. `AnnAssign`/`NamedExpr`/`Lambda` bodies are covered by `ast.walk`. |
| **R2-P2-03** `#check`/`#reduce`/`#synth` prose vs enforcement | **CLOSED** | `:1047-1055` comment now matches code exactly: `#eval`, `#check`, `#reduce`, `#synth`, `Grind.BVDecide`, `\bdecide\s*\(\s*config\s*:=`, `@[`, `;\s*(theorem\|def\|abbrev\|structure\|inductive)`. All operate on `cleaned` (post-lexer), so comments/strings are masked. **T27 `:2894-2896`** asserts `#check Nat` → `LEAN_FORBIDDEN_TOKEN` **and** `-- #check Nat` → accepted with `decls == ["GLGaugeTheory.okCommentCheck"]` (no false positive). |
| **R2-P2-04** `repeated_node_hankel_rank_le_one` `lam = 0` docstring | **CLOSED** | `HankelRankLowerBound.lean:612-617` now states rank ≤ 1, exact rank 1 iff `m ≥ 1 ∧ finSum ≠ 0` **including `lam = 0`** (`F.pow 0 0 = F.one` ⇒ `H(0,0) = finSum ≠ 0`), rank 0 iff `m = 0 ∨ finSum = 0`. Mathematically correct: `FieldQ.lean:47-49` defines `pow x 0 = F.one`; the witness `L i = wSum·lam^i`, `R j = lam^j` (`:622`) gives `H(0,0) = wSum`. Prose parity confirmed at `PREREG_Q129_ARM4_GL.md:33`, `README.md:11`, `STAGE1_REPORT.md:36`, and the renderer `verify_gl_gauge.py:2367-2486`. |
| **R2-P2-05** `_remove_tmp_tree` symlink guard | **CLOSED** | `:523-555`: root `is_symlink()` → `TMP_DELETE_SYMLINK` (`:524`); `_is_under_tmpdir` (`:481-487`, resolve + `relative_to`); `resolved_dst != tmp_root` (`:528`); ancestor symlink walk (`:529-533`); `os.walk(topdown=False, followlinks=False)` with `dp.is_symlink() → os.unlink` else `os.rmdir` (`:538-546`); `ignore_os_errors` suppresses only `OSError` (`:547-550`). All `finally` callers pass `ignore_os_errors=failed` (`:1606`, `:2545`, `:2925`). **T27 `:2898-2905`** asserts `TMP_DELETE_SYMLINK` on a symlinked root **and** that the sentinel file inside the target survives. |
| **R2-P2-06** `lakefile.toml` strict key/value validation | **CLOSED** | `:1180-1262`: section-scoped whitelists (`top_allowed` / `lib_allowed`), exactly one `[[lean_lib]]`, duplicate-key rejection, any other `[section]` rejected, values parsed by `parse_json_strict`. **Unconditional** value gates: `name == "GLGaugeTheory"`, `version ~ ^\d+\.\d+\.\d+$`, **`license == "Apache-2.0"`**, `defaultTargets == ["GLGaugeTheory"]`, lib `name`, `globs == ["GLGaugeTheory","GLGaugeTheory.*"]`. Actual file `lean/lakefile.toml:1-9` satisfies all. **T8 `:2610-2615`** (`moreLeanArgs` → `LAKEFILE_FORBIDDEN_KEY`) + **T27 `:2907-2910`** (missing license, bad version, bad targets, bad globs — each its own code). |
| **R2-P2-07** `r5_scientific_passed` derivation / strict `pass is True` | **CLOSED** | `:2237-2238` `sum(1 for c … if isinstance(c,dict) and "pass" in c and c["pass"] is True)` — identity, not truthiness. `:2488-2526` requires `type(overall_pass) is bool` and `type(cobj["pass"]) is bool` for every R5 control, then payload-SHA self-check and `strict_json_eq` + canonical-byte parity. `:457-475` `type(a) is not type(b) → False` (rejects `True == 1`), finite-float branch with `copysign` zero-sign comparison. `:400-416` `MAX_INT_DIGITS=1000` + ASCII-digit guard; overflow → `JSON_NON_FINITE_FLOAT`, underflow → digit-string check, `-0.0` → `JSON_NEG_ZERO`. `:423-429` `_no_dup_pairs` (str keys, no dups). **T27 `:2912-2920`**: `{True,1,"true",False}` ⇒ count **1**; `overall_pass = 1` on disk ⇒ `VERDICT_BAD_BOOL_TYPE`. **T11 `:2630-2636`** covers NaN/1e999/1e-999/-0.0/bool-vs-int. |

---

## 3. Module & Verifier Check Matrix (1 line per row)

| Target | Assessment |
|---|---|
| `LICENSE` (1–202) | Verbatim Apache-2.0 text + appendix boilerplate; matches `lakefile.toml:4` and `README.md:59`; no SPDX line in the license file itself (canonical). |
| `PREREG_Q129_ARM4_GL.md` (1–42) | `N0` locked, `CPU_ONLY`, KG_4_1..5 requirements match implementation; anchor SHAs `:14-15` == `verify_gl_gauge.py:41-42` == verdict `:27-28`; host-layout disclosure → R3-P2-04. |
| `README.md` (1–59) | 315/220/44 counts, 4-module scope, `--static-lean` ⇒ `overall_pass=false` + exit 1 disclosure (`:26`) all match code; Apache-2.0 + SPDX claim consistent. |
| `STAGE1_REPORT.md` (1–74) | Byte-for-byte consistent with `render_stage1_report` (`:2367-2486`) for expedition mode; all 13 ledger SHAs (`:62-74`) identical to verdict `:191-208`. |
| `STAGE1_VERDICT.json` (1–210) | `overall_pass: true` (expedition/live); 185+23+1+106 = 315; 169+37+40+69 = 315; 127+22+26+45 = 220; 657/0/0 env; hygiene 13 files / 23004 nodes / 0 leaks — all internally consistent. |
| `lean/lean-toolchain` (1) | `leanprover/lean4:v4.36.0` == `EXPECTED_TOOLCHAIN` (`:40`); runtime version unasserted → R3-P2-02. |
| `lean/lake-manifest.json` (1–6) | `packages: []` ⇒ 0 Mathlib; `fixedToolchain: false` (toolchain pinned by file instead). |
| `lean/lakefile.toml` (1–9) | Exactly the 6 whitelisted keys, `license = "Apache-2.0"`, `globs = ["GLGaugeTheory","GLGaugeTheory.*"]`; no `moreLeanArgs`/`leanOptions`/plugins. |
| `lean/GLGaugeTheory.lean` (1–7) | SPDX header + 4 module imports only; no `import Lean`, no declarations. |
| `lean/VerifyAxioms.lean` (1–332) | **315** `#print axioms` lines (grep-confirmed), sectioned 169/37/40/69 at `:15-183`, `:185-221`, `:223-262`, `:264-332`; exact 1-to-1 with source decls; all 44 `EXPECTED_CORE_THEOREMS` (`:47-93`) present. |
| `FieldQ.lean` (1735) | 169 decls / 127 theorems (42 non-theorems counted independently). `OrderedCharZeroField` is a 24-field Prop-bundle (`:14-38`) — no axiom, no `Classical`; `QFrac`/`Quot` model (`:590-874`) with `qrat_exact` (`:826-834`) via `Quot.lift`+`propext`; `qField` (`:877-1136`) proves satisfiability constructively; `finSum`/`kronDelta`/`Mat` algebra (`:1146-1735`) sound, `Fin.elim0` used only on genuinely empty indices. |
| `BilinearGLGaugeObstruction.lean` (1199) | 37 decls / 22 theorems. GL(d) dual invariance (`:67-96`), left-acting variant (`:114-172`), Gram PSD vs indefinite obstruction (`:174-208`), diagonal balance ⇔ O(d) (`:210-288`), column expansion + signed Procrustes bounds (`:290-491`), SVD lift + strict positivity (`:493-611`), oblique/whitened zero-error (`:613-668`), 1-NN inversion (`:854-957`), concrete `qField` separation witness (`:996-1197`) — all hypotheses satisfiable and witnessed. |
| `HankelRankLowerBound.lean` (961) | 40 decls / 26 theorems. Constructive dichotomy (`:29-47`), pivot/skip machinery (`:49-186`), zero-choice rank-nullity (`:188-289`), `m ≤ d` (`:291-324`), Vandermonde + polynomial deflation (`:326-549`), exponential Hankel (`:551-610`), repeated-node sharpness (`:612-627`), periodic mod-P (`:634-739`), block direct-sum (`:741-895`), `qField` rank-3 witness (`:907-961`). |
| `KroneckerWalshSpectral.lean` (1563) | 69 decls / 45 theorems. Cube/Walsh orthogonality-inversion-Parseval, binary-spin factorization, `J_attr`/`K_attr` spectra, Kronecker Fourier×Walsh orthogonality (`:838-875`) + Parseval (`:877-944`), combined PMI diagonalization (`:966-1116`), `fourier4` orthogonality/Parseval (`:1166-1385`), `circ4` eigenbasis (`:1412-1503`), Thm 5 instantiation (`:1512-1561`) — eigenvalue formula matches the Python oracle term-for-term. |
| `verify_gl_gauge.py` §1 safe I/O + JSON (276–475) | `O_NOFOLLOW` ancestor walk, pre/post `fstat`, atomic LF-UTF8 write, strict JSON (dup keys, NaN/Inf, overflow/underflow/-0.0, int-digit cap, bool≠int). |
| §2 tmp helpers (481–555) | Resolve-based tmp containment, symlink root/ancestor rejection, `followlinks=False`, error-masking only in `finally`. |
| §3 lexer + static audit (557–1342) | Full nested-comment/raw-string/interpolation lexer; token blacklist; `where`/non-leading/malformed guards; theorem-signature `let/have/suffices/open` ban; vacuity screen; namespace-stack decl extraction; lakefile/manifest/toolchain/file-set gates; VerifyAxioms 1-to-1 parity. |
| §4 live audit (1345–1606) | Isolated `/tmp` copy, `CUDA_VISIBLE_DEVICES=""`, 180 s timeouts, strict output parsers, axiom-subset gate, full-env `collectAxioms` census + accounting; `ignore_os_errors=failed` cleanup. |
| §5 exact-`Q` oracles (1611–1964) | `_q` requires `type is int`; `q_div` cross-multiplies `Fraction` fields (no `/`); Gauss-Jordan inverse/rank exact. **Independently re-derived:** GL(3) err 0, oblique err 0, tight min **9** at `s=5/2, t=0, sign=+1`, grid **9×2×8=144**, 1-NN `[1,4]→[16,4]`, W3 err **4**, `e1ᵀM3e1 = −1`; ranks 3/5/4/8/12; dim 32, 1024 inner products, Parseval energy **40840** (recomputed by hand: 560+4932+12720+22628), `circ4(5,2,1)` eigs `[10,4,4,2]`, **7** nonzero principal + **25** structural zeros. |
| §6 R5 scientific controls (1966–2013) | S1 rotation `(3/5,−4/5;4/5,3/5)` ⇒ 0 error, dists 1/4; S2 `diag(4,1)` balance defect `(255/16)² = 65025/256` vs `diag(1,−1)` ⇒ 0; S3 `3·2^(i+j)` ⇒ rank 1; S4 perturbed row `[1,1,−1,0]` ⇒ `37 − 39 = −2 ≠ 0`. All four domain-valid, all `Fraction`/`int`. |
| §7 hygiene + anchors (2123–2235) | 13 source files (15 − 2 generated), symlink/`.lake`/`__pycache__`/ELF/CRLF/banned-ext/UTF-8/needle gates; `lexists`-based anchor detection, `PREREG_ANCHOR_PARTIAL` / `_MISSING` / `_MISMATCH` fail-closed, explicit standalone disclosure. |
| §8 verdict/report/parity (2237–2526) | Strict `pass is True`; KG_4_1 requires live + 315 parity + 0 unaudited + 0 forbidden; static ⇒ `UNVERIFIED_STATIC_ONLY` + `overall_pass=false`; payload SHA over key-sorted canonical JSON; report re-render equality. |
| §9 T1–T27 (2537–2927) | **27** controls, each asserting a *specific* error code (no incidental failures): T1–T8 static tamper, T9 live `sorryAx`, T10–T11 strict JSON, T12 CRLF, T13 symlink, T14 static disclosure, T15/T16 verdict/report tamper, T17 ELF, T18 CLI exit 1, T19 anchor modes, T20 fstat, T21 vacuity, T22 namespace stack, T23 interpolation lexer, T24 AST, T25 UTF-8, T26 prefix+full-env, T27 R2-P2 bundle. |
| §10 CLI (2934–3013) | Unknown-arg and conflicting-flag rejection; `--static-lean --check` ⇒ `check_pass=False` ⇒ **exit 1**; `VerificationError` ⇒ exit 2; `--generate` exits 1 on `overall_pass=False`. |

**Zero-float / zero-vacuity confirmation:** the only `math.*` uses in the whole script are `:411`, `:413`, `:470`, `:472` — JSON finiteness/sign guards, none inside a `PURE_Q_FUNCTION_NAMES` function. Grep over `lean/` for `sorry|Classical|native_decide|ofReduceBool|trustCompiler|^axiom|^opaque|^instance|\bopen\b|\bpartial\b|\bmutual\b|\bwhere\b` returns **16 hits, all in comments/docstrings except exactly three legitimate `where` headers**: `FieldQ.lean:14`, `:590`, `:877`. No `Fin 0`/`Empty`/`PEmpty`/`False` binder occurs in any of the 220 theorem signatures.

---

## 4. New / Remaining Findings

### P0 — **None**
### P1 — **None**

### P2 (4)

**R3-P2-01 — Self-AST module allowlists are identifier-spelling-based; aliased / `from`-imports bypass them.**
- **File:Lines:** `verify_gl_gauge.py:2067-2077` (Import/ImportFrom), `:2036-2040` + `:2078-2079` (Name banlist), `:2083-2089` (allowlist keyed on literal root id), `:2114-2118` (pure-Q ban), `:173-174`, `:228-245`; T24 `:2833-2848`.
- **Evidence:** `ast.Import` only checks `alias.name.split(".")[0] not in banned_imports`, and `math`/`sys` are deliberately not banned. `ast.ImportFrom` only checks the module top and `alias.name != "*"`. Hence `from math import sqrt` binds the Name `sqrt`, which is absent from `banned_calls`, so `sqrt(2)` is a Name-rooted call and **no** attribute allowlist applies. Symmetrically, `import math as m` makes `_attr_root_name` return `"m"`, so neither the `math` nor the `sys` branch at `:2086-2089` fires, and the pure-Q guard at `:2117` only matches `sub.id == "math"`. `from sys import exit` likewise evades `ALLOWED_SYS_ATTRS`. T24 probes only the canonical `import math` / `import sys` spellings.
- **Impact:** A future edit could introduce IEEE-754 arithmetic inside an exact-`Q` oracle without tripping `HYGIENE_BANNED_MATH_ATTR`, `HYGIENE_MATH_IN_PURE_Q`, or `HYGIENE_FLOAT_CONST`, silently weakening the 0-float gate. **No such code exists in this snapshot** (all oracle arithmetic is `Fraction`/`int`, `:1611-2013`), so this is a control gap, not a present contamination.
- **Fix:** build an alias→canonical-module map during the walk (`ast.Import`: `asname or name`; `ast.ImportFrom`: `alias.name → node.module`), resolve `_attr_root_name` through it, and apply the math/sys allowlists and the pure-Q ban to *resolved* names; restrict `from math import …` to `{isfinite, copysign}` and `from sys import …` to `ALLOWED_SYS_ATTRS`. Add T28 probes for the three forms above.

**R3-P2-02 — Lean toolchain pinned by file text only; the compiler actually invoked is never version-asserted.**
- **File:Lines:** `verify_gl_gauge.py:1266-1267`, `:1430-1431`, `:1433-1446`, `:1449-1462`, `:1529-1546`, `:1588-1604`; `lean/lean-toolchain:1`; `lean/lake-manifest.json:6`; claims at `STAGE1_VERDICT.json:59` and `STAGE1_REPORT.md:31-32`.
- **Evidence:** `static_audit_lean_tree` compares the *contents* of `lean-toolchain` to `EXPECTED_TOOLCHAIN` (`:40`). `run_live_lean_verification` then shells out to whatever `lake`/`lean` resolve on `PATH` with `env = dict(os.environ)`; there is no `lean --version` / `lake --version` probe and no compiler-version field in the returned `live_info`. The manifest sets `"fixedToolchain": false`.
- **Impact:** The `Lean 4.36.0` provenance claim rests on the toolchain file plus ambient elan behaviour rather than an observed compiler identity. On a host without elan, a different `lake` could yield `RC=0` and a green KG_4_1 under a different kernel. The axiom-subset conclusion is version-robust, so this is provenance hardening, not an integrity break.
- **Fix:** run `lean --version` and `lake --version` in `tmp_dir` before `lake build`, `require` the `4.36.0` substring, and record both strings in `lean_live_audit` (and the report) so the payload parity hash covers them.

**R3-P2-03 — Vacuity screen does not cover contradictory numeric/equality hypotheses.**
- **File:Lines:** `verify_gl_gauge.py:899-900`, `:926-933`, `:1108-1117`; T21 probes `:2792-2801`.
- **Evidence:** `_has_vacuous_domain_binder` matches only `:\s*(?:_root_\.)?(?:False|Empty|PEmpty|Fin\s+0)\b`, and the arrow-premise test at `:930` uses the same four-way tuple. A binder such as `(h : 0 = 1)`, `(h : Nat.succ n = 0)`, or `(h : x ≠ x)` is not recognised, so `theorem bad (h : 0 = 1) : 1 = 2` would pass the static vacuity gate. T21 covers only `True ∧ True`, `… ∨ (show … from True)`, `∃ c : Nat, True`, and `(x : Fin 0)`.
- **Impact:** Low. Such a theorem is unprovable without `sorry`/`axiom`, both banned at `:110-162` and caught live at `:1518-1525` / `:1583-1584`; and none of the 220 shipped theorems has a contradictory binder (every hypothesis is satisfiable and concretely witnessed, e.g. `BilinearGLGaugeObstruction.lean:996-1023`, `HankelRankLowerBound.lean:907-961`). Residual incompleteness in the "zero vacuous hypotheses" screen only.
- **Fix:** extend the premise/binder test with a decidable-contradiction probe (`0 = n+1`, `n+1 = 0`, `x ≠ x`, `Not True`), or discharge closed numeric premises through the live kernel audit; add a T21 probe.

**R3-P2-04 — Standalone public bundle ships `$HOME`-rooted host project layout and an internal audit-report path.**
- **File:Lines:** `PREREG_Q129_ARM4_GL.md:4`, `:14-15`, `:21`, `:39-42`; `verify_gl_gauge.py:249-253` (`LEAK_NEEDLES`) and `:2158-2161` (leak scan); `README.md:3`, `:59`; `STAGE1_VERDICT.json:181-190`.
- **Evidence:** the addendum names `$HOME/Projects/expedition/track-s261-transverse-interpretability/PREREG_Q129.md` and `…/PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`:14-15`), the internal Round-1 report `verification/reports/AUDIT_S261_Q129_ARM4_R1.md` with its SHA (`:4`), and internal governance identifiers (`SOP-12`, `Law 4`). `LEAK_NEEDLES` covers only `"/home/"`, `"/Users/"`, `"backward("`, so `$HOME/…` passes and `leaks: 0` is reported.
- **Impact:** `README.md:3` advertises a self-contained standalone package, yet the bundled addendum discloses the author's private directory layout and internal expedition/track structure. Documentation / release-hygiene only — no credential, no absolute host path, no effect on any kill gate.
- **Fix:** either exclude `PREREG_Q129_ARM4_GL.md` from the standalone release bundle (it is expedition-only by its own §4), or ship a standalone-safe variant with `$HOME/Projects/…` replaced by neutral relative descriptions; optionally add `"$HOME/"` and `"Projects/expedition"` to `LEAK_NEEDLES`.

---

## 5. Public Release Readiness Assessment

**`READY_WITH_MINOR_NOTES`** — mathematically sound, axiom-clean, verifier fail-closed, artifacts mutually consistent. Before a public standalone release: apply R3-P2-04 (strip or neutralize the expedition addendum's host layout), and preferably R3-P2-01/02/03 as cheap hardening. None of the four blocks release or invalidates any kill gate.

**Reproducibility caveat for this snapshot:** `STAGE1_VERDICT.json` is `anchor_mode: "expedition"` (`:9`, `:24-30`), which requires the sealed `PREREG_Q129.md` / `PRIOR_ART_AND_GAP_AUDIT_Q129.md` adjacent to the package. The flattened audit snapshot does not carry them, so an in-place `--check` cannot reproduce the shipped verdict and will fail closed by design (`PREREG_ANCHOR_PARTIAL`/`_MISSING` or `VERDICT_PARITY_MISMATCH`); `--standalone --static-lean --check` correctly exits 1. This is expected relocation behaviour, not a defect.
