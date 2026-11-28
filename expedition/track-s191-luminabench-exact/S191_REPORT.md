# Track S191 Report: `LuminaBench/solved-conjectures` Pure-$\mathbb{Q}$ Oracles & `Spec.lean`/`Proof.lean` Anti-Gaming Referee (`EXP-Q85e` + `EXP-Q85c`)

**Track:** `TRACK-S191` (`track-s191-luminabench-exact/`)  
**Audit Gate:** `PENDING_R6_CLOSURE` *(R6 final architectural closure applied for both `R5` residual findings [`R5-M1`, `R5-M2`] via unified recursive `_normalize_prop_expr()` + fail-closed `SIGNATURE_LOCAL_WRAPPER_FORBIDDEN`, atop all `2/2` R4, `4/4` R3, and `13/13` R2 findings; awaiting R6 closure verification before `aletheia`/`formal-claims-audit` PR integration)*  
**Portals / Queue:** `Portal 235 (P233b)` · `EXP-Q85e` (`math0` / `S161`) · `EXP-Q85c` (`Aletheia` / `formal-claims-audit`)  
**Upstream Target Audited:** `https://github.com/LuminaBench/solved-conjectures` (`private: false`, `default_branch: main`, `main @ 7b767c50338aa96ea4de366c9ad25de4127a2669`, `1` branch, `0` open/closed PRs, `10` solves; sibling `LuminaBench/formal-conjectures` non-`main` branch `proof/green-75-alon @ 529dbd723bbe` `+1` commit noted per `SOP-9`)  
**Compute Policy:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, zero GPU/CUDA/PyTorch/HF loads, zero `claude`, `< 512 MiB` RAM, `0` float literals, `0` bare `assert`s).

---

## 1. Executive Summary & Kill-Gate Verdicts

| Gate | Scope | Oracle Class | Novelty | Verdict | Key Quantitative Result |
|---|---|---|---:|---|---|
| **`KG-S191-1`** | Zero-shared-code pure-$\mathbb{Z}/\mathbb{Q}$ verification (`9` oracle modules covering `10/10` solves + R5 controls) | `exact` | `N0` (upstream) + **`N1`** (oracles & unrestricted $\le 102$ $P_4$-minimality) | **`PASS`** | Constructive witnesses (`102`-v rank-`4` $\lambda_2=17$ + unrestricted $n\le 102$ search proving `0` $\le 96$-v $\lambda_2>16$, `97`-v `(27,19,15,36)`, `98`-v `(33,16,16,33)`, & unique $\le 102$-v integer-$\lambda_2\ge 17$ `(34,17,17,34)`; `n=37` Fourier minor `5 mod 37` -> `1110 mod 1369`; `p=3` Sun `43696784/1875`; `C_6`; `trinomial` Newton certs; `neighboring` `13..150`) + bounded-parameter checks (`58/58` even cycles `6..120`, `4,021` Pisano triples / `m<=400`, `114/114` full-spectrum Apéry cross-check, `625` `q=3` + `{5,7,25}` `w_2`). |
| **`KG-S191-2`** | `Spec.lean`/`Proof.lean` separation, SHA-256 attestation & Blind-Referee contract (`spec_proof_referee.py`) | `exact` | **`N1`** | **`PASS`** | **`121/121`** adversarial attacks killed (`0` misses across R1 + `13/13` R2 + `4/4` R3/cross-pollination + `R4-M1` + `R4-M2` + `R5-M1` `(P : Prop)`/`(P : Sort 0)`/`(Empty : Type)`/`(show Prop from P)` + `R5-M2` binder-level `let`/`have`/`suffices` and local-binding `True` + `R6` fail-closed `SIGNATURE_LOCAL_WRAPPER_FORBIDDEN` on `show`/`let`/`have`/`suffices`/tactic `by` in theorem signatures, incl. live `Lean 4.36.0` `s!"{(sorry : Nat)}"` / `s! "{(sorry : Nat)}"` / `println! "{(sorry : Nat)}"` -> `sorryAx`, literal-drift kernel reject, `open ... in private theorem`, `Spec`-side `notation`/`set_option`, `meta.json["axioms"]` allowlist, strict-implicit `⦃_ : False⦄`/`{{_ : False}}`, unbracketed `∀`/`forall` & named-Pi arrows, mid-file `import`, `run_cmd`, & `attribute [instance\|extern]`); distinguishes `decide +kernel` from `plain decide` & `native_decide`/`bv_decide`; **`0/10`** upstream strict PASS (`7/7` `Spec.lean` solves flag `set_option`, `3/3` legacy solves pass `legacy_trust_scan_only`); **`12/12`** live `Lean 4.36.0` companion theorems (`0` warnings, `11` zero-axiom + `1` `[propext]`). |
| **`KG-S191-3`** | `SOP-16` & `Foundation-0` operator witnesses, `Law 5` obstructions & scope notes | `exact` | `N0` + **`N1`** (`Law 5` walls) | **`PASS`** | `Thābit` $n=2,3,4$ verified (`287 = 7 * 41`), `Qin Jiushao` `(4,5)` coprime (`20`) vs `(4,6)` non-coprime (`12` feasible) CRT + `(a=4,m=2,n=3)` Pisano collapse verified, programmatic `DB = D * B_eq` inertia `(2,0,2)` & `A102` `(2,98,2)` passive M-matrix obstructions verified; qualitative transfer targets recorded as `scope_notes` with `audit_gate: PENDING_R6_CLOSURE`. |

---

## 2. R5 -> R6 Remediation Closure Table (`0H / 2M / 0L` = `2/2` Closed)

| R5 ID | Severity | Finding Summary | R6 Architectural Fix & Live / Regression Verification | Status |
|---|---|---|---|---|
| **`R5-M1`** | `MED` | Type ascriptions `(False : Prop)` / `((False : Prop)) →` (`_unwrap_named_pi_or_ascription()` returned `"Prop"` when LHS was all-`IDENT` before `: Prop`) and `(show Prop from ...)` wrappers evaded premise/conclusion vacuity & `TRIVIAL_PROP_TRUE` checks | Added unified recursive normalizer `_normalize_prop_expr()` (with `_strip_one_wrapping_delimiter()`, `_is_universe_type_expr()`, `_strip_trailing_universe_ascription()`, and `_peel_show_from_expr()`) called uniformly on both the outer theorem body and every extracted premise (pre-colon binders, `∀`/`forall` binders, named-Pi LHS, and arrow LHS). Fixed `_unwrap_named_pi_or_ascription()` to distinguish double-wrapped `((E : Prop))` expressions and universe-ascribed absurd/trivial atoms (`False`, `Empty`, `PEmpty`, `True` before `Prop`/`Sort 0`/`Type*`) from legitimate named binders like `(P : Prop) → P → P` and `∀ (False : Prop), False = False`. Added fail-closed `_find_forbidden_signature_wrapper()` (`SIGNATURE_LOCAL_WRAPPER_FORBIDDEN`) rejecting `show ... from` / `let` / `have` / `suffices` / tactic `by` in theorem signatures (after checking vacuity/`True`, while allowing `(by decide)` proof-witness arguments inside subterms like `spectral-rank-bounds` and `let`/`have`/`suffices`/`by` inside `def` helpers and proof bodies after `:=`). Verified statically and live in `Lean 4.36.0` (`rc=0`, `0` warnings) across all `13` `R5-M1` strict/legacy attacks (`∀ _ : (False : Prop)`, `∀ (_ : (False : Prop))`, `∀ _ : (False : Sort 0)`, `(h : (False : Prop)) →`, `((False : Prop)) →`, `((False : Sort 0)) →`, `((Empty : Type)) →`, `(show Prop from False → ...)`, `(show Prop from ∀ _ : False, ...)`, `(show Prop from True)`, legacy `(h : (False : Prop))`, `(h : (0 = 1 : Prop))`, `(h : (show Prop from False))`) and `9` non-vacuous controls. | **CLOSED** |
| **`R5-M2`** | `MED` | Local bindings `let`/`have`/`suffices` inside `∀`/pre-colon binder premises (`∀ (_ : (let _ := 1; False))`, `∀ _ : let _ := 1; False`, `∀ (_ : (have _ : True := trivial; False))`, `∀ (_ : (suffices _ : True from False; trivial))`, `∀ _ : (let _ := 1; (False : Prop))`, legacy `(h : (let _ := 1; False))`) and wrapping bare `True` (`let _ := 1; True`, `have _ : True := trivial; True`, `suffices _ : True from True; trivial`) evaded peeling & `TRIVIAL_PROP_TRUE` | Wired `_normalize_prop_expr()` before `norm != "True"` in `check_proposition_not_vacuous()`, inside `_check_single_premise_vacuous()` (recursively normalizing extracted local type annotations), and uniformly across `_extract_forall_and_arrow_premises()`, plus enforced `SIGNATURE_LOCAL_WRAPPER_FORBIDDEN` against `let`/`have`/`suffices`/`show`/`by` inside theorem type signatures (killing non-vacuous aliasing bypasses like `let P := False; P → 1 = 2` and `(by exact False) → 1 = 2`). Verified statically and live in `Lean 4.36.0` (`rc=0`, `0` warnings) across all `9` `R5-M2` PoCs and `9` `R6` wrapper-ban attacks. *(Note: `3` upstream `Spec.lean` files that inline `let` inside `#check (show Prop from ...)` — `rank-two-prime-power`, `sun-prime-three-counterexample`, `trinomial-cube-ratios`, already flagged `FORBIDDEN_SPEC_DIRECTIVE` on `set_option` — would lift `let` helpers to top-level `def`s if strict-audited; all `4` non-`let` `Spec.lean` propositions and `3/3` legacy solves pass with `0` false positives.)* | **CLOSED** |

---

## 3. R4 -> R5 Remediation Closure Table (`0H / 2M / 0L` = `2/2` Closed)

| R4 ID | Severity | Finding Summary | R5 Fix & Live / Regression Verification | Status |
|---|---|---|---|---|
| **`R4-M1`** | `MED` | Unbracketed `∀`/`forall` binders (`∀ _ : False, 1 = 2`, `forall _ : False, 1 = 2`, `∀ h : False, h = h → 1 = 2`, `∀ a b : False, ...`, `∀ _ : 0 = 1, ...`) and named-Pi arrow binders (`(h : False) → 1 = 2`, `(a b : False) → ...`, `⦃_ : False⦄ → ...`, `{{_ : False}} → ...`, `{_ : False} → ...`, `[h : False] → ...`, `(h : 0 = 1) → ...`) evaded `_extract_balanced_binder_groups()` & `_extract_forall_and_arrow_premises()` | Added `_find_depth0_token()`, `_strip_opt_param_default()`, `_extract_forall_binder_premises()`, and `_unwrap_named_pi_or_ascription()` in `spec_proof_referee.py`, parsing depth-0 `:` inside unbracketed `∀`/`forall` telescopes and stripping `ident+ :` (plus `: Prop` ascriptions and `optParam` defaults) from wrapped named-Pi arrow antecedents while avoiding false-positive negative-polarity arrow recursion (`(h : 0 = 1 → False) → 1 = 1` passes). Verified statically and live in `Lean 4.36.0` (`rc=0`, `0` warnings) across all `14` must-fail forms (strict + legacy) and non-vacuous controls (`∀ n : Nat, n = n`, `(n : Nat) → n = n`, `{n : Nat} → n = n`, `⦃n : Nat⦄ → n = n`). | **CLOSED** |
| **`R4-M2`** | `MED` | Leading `let`, `have`, and `suffices` local bindings (`let _ := 1; ∀ ⦃_ : False⦄, 1 = 2`, `let _ := 1; ∀ (_ : False), 1 = 2`, `let _ := 1; False → 1 = 2`, `have _ : True := trivial; ∀ ⦃_ : False⦄, 1 = 2`, `have _ : False := ...; 1 = 2`, `suffices _ : True from ...; trivial`, and newline-terminated `let`/`have`) bypassed `_extract_forall_and_arrow_premises()` | Added `_split_local_binding_body()`, `_peel_one_local_binding()`, and `_peel_leading_local_bindings()` in R5 (subsequently unified into `_normalize_prop_expr()` and locked down with `SIGNATURE_LOCAL_WRAPPER_FORBIDDEN` in R6, see Sec. 2) to recursively peel `;`- and newline-layout `let`/`have`/`suffices` prefixes while inspecting depth-0 local type/hypothesis annotations (`have _ : False := ...`, `let _ : False := ...`, `suffices _ : False from ...`) via `_check_single_premise_vacuous()`. Verified statically and live in `Lean 4.36.0` (`rc=0`, `0` warnings) across all `10` must-fail forms (strict + legacy + direct annotation probes). | **CLOSED** |

---

## 4. R3 -> R4 Remediation Closure Table (`1M / 3L` = `4/4` Closed)

| R3 ID | Severity | Finding Summary | R4 Fix & Live / Regression Verification | Status |
|---|---|---|---|---|
| **`R3-M1`** | `MED` | Strict-implicit binders `⦃...⦄` (`\u2983...\u2984`) and `{{...}}` evaded pre-colon binder & `∀`-vacuity checks in legacy and strict modes | Added unified `_LEAN4_OPEN_TO_CLOSE` / `_update_delim_counts` (`()`, `[]`, `{}`, `⦃⦄`), `_strip_wrapping_delimiters()`, and `_split_binder_type()`, unwrapping repeated `{...}`/`⦃...⦄` layers in `_extract_balanced_binder_groups()` and `_check_single_premise_vacuous()`, tracking `⦃`/`⦄` across `_extract_signature_with_binders_from_name_end()`, `_extract_forall_and_arrow_premises()`, `_split_top_level_implications()`, and `_scan_lean_scope_and_directives()`, recursing into implication tails (`True → ∀ ⦃_ : False⦄, ...`), and validating `Spec.lean proposition` directly. Verified both statically and live against `Lean 4.36.0`: all `4` vacuous forms (`theorem result ⦃_ : False⦄ : 1 = 2`, `theorem result {{_ : False}} : 1 = 2`, `∀ ⦃_ : False⦄, 1 = 2`, `∀ {{_ : False}}, 1 = 2`) compile raw under `Lean 4.36.0` (`rc=0`) and fail referee (`VACUOUS_HYPOTHESIS`), while non-vacuous strict-implicit theorems pass. | **CLOSED** |
| **`R3-L1`** | `LOW` | Absent/stale `$PWD` fallback in `open_dir_nofollow()` silently masked `os.stat(".")` inside `try/except OSError` | Separated `os.getcwd()` / `os.stat(".")` error mapping from `$PWD` inspection (`st_pwd = None` on `OSError`), using `$PWD` as `base_dir` iff absolute, `..`-free, and matching `(st_dev, st_ino)` of `.` before walking every component via `_walk_abs_dir_nofollow()`, falling back cleanly to physical `os.getcwd()` when `$PWD` is unset or stale; verified in `test_strict_io_controls()` (absent `$PWD`, nonexistent `$PWD`, inode-mismatched `$PWD`, and symlinked leaf/ancestor rejection). | **CLOSED** |
| **`R3-L2`** | `LOW` | `_split_top_level_imports_for_kernel()` hoisted mid-file `import` statements into `VerifyKernel.lean` | Stopped hoisting once any non-empty, non-comment token/line is encountered (`seen_non_import = True`), raising `MID_FILE_IMPORT_FORBIDDEN` on any mid-file `import` in `_split_top_level_imports_for_kernel()`, `verify_with_lean4_kernel()`, `verify_spec_proof_binding()`, and `_audit_legacy_no_spec_theorem()`; verified statically, live (`run_live_lean=True`), and via direct unit test in `test_s191_exact.py`. | **CLOSED** |
| **`R3-L3`** | `LOW` | Unrecorded counterfactual at `S191_REPORT.md:72` & stale `R2` gate label at `s191_pure_q_oracles.py:1450` | Removed the unrecorded counterfactual from Sec. 5 so upstream audit reporting strictly reflects recorded `STAGE1_VERDICT.json` telemetry (`0/10` strict, `3/3` legacy, `7/10` `noncomputable`, per-solve `decide` counts), updated `s191_pure_q_oracles.py` scope note to `(subject to R4 closure audit gate)`, and aligned `audit_gate: PENDING_R4_CLOSURE`. *(Cross-pollinated S192 R2 controls `s! "{(sorry : Nat)}"`, `println! "{(sorry : Nat)}"`, `run_cmd`, and `attribute [instance\|extern]` also verified in live `Lean 4.36.0` and added to adversarial suite.)* | **CLOSED** |

---

## 5. R2 -> R3 Remediation Closure Summary (`3H / 5M / 5L` = `13/13` Closed)

| R2 ID | Severity | Finding Summary | Closure Status (R3 + R4 Final) | Status |
|---|---|---|---|---|
| **`R2-H1`** | `HIGH` | Statement comparison & live kernel harness erased string/char/raw literals | Single-pass `_scan_lean4_source_core()` preserves comment-stripped 1:1 spans and emits canonical `STR` / `CHAR` / `INTERP_SEG` tokens across parity and `verify_with_lean4_kernel()`; `decode "hard_target"` vs `"easy"` fails statically and live. | **CLOSED** |
| **`R2-H2`** | `HIGH` | `open ... in private theorem result` modifier bypass & `private`/`protected` visibility downgrade | `_scan_lean_scope_and_directives()` bans ALL `open ... in` (`OPEN_IN_ON_THEOREM_FORBIDDEN`) and rejects `private`/`protected`/`noncomputable`/`partial`/`unsafe` on `main_theorem_name`. | **CLOSED** |
| **`R2-H3`** | `HIGH` | `Spec.lean` side unaudited for `notation`, `infix`, `instance`, `set_option`, unscoped `open` | `_scan_lean_scope_and_directives(..., mode="spec")` enforces identical `_FORBIDDEN_DIRECTIVES`, `@[...]`/`attribute [...]`, closed-scope `open`, `open ... in`, `private`/`protected`, and `_CORE_RESERVED_SYMBOLS` rules on `Spec.lean`. | **CLOSED** |
| **`R2-M1`** | `MED` | Dotted `namespace A.B` misresolved as `A` & untracked `mutual ... end` stack pop | `_read_dotted_ident()` parses dotted `namespace A.B` / `end A.B` segments and tracks `mutual ... end` frames on `scope_stack`. | **CLOSED** |
| **`R2-M2`** | `MED` | Unhandled `throwErrorAt`/`logInfoAt` interpolations & `import Lean` meta escapes | `*At` diagnostic keywords, syntax-arg delimiter tracking, whitespace-aware `<ident>! "..."`, `LEAN4_META_IMPORT`, and `LEAN4_META_ELAB_ESCAPE` enforced. | **CLOSED** |
| **`R2-M3`** | `MED` | Legacy mode skipped vacuity check on `@[simp]` / `noncomputable` / qualified / strict-implicit theorems | `_audit_legacy_no_spec_theorem()` + `R3-M1` binder/delimiter hardening closes `@[simp]`/`noncomputable`/qualified AND strict-implicit `⦃...⦄`/`{{...}}` vacuity forms in legacy and strict modes. | **CLOSED** |
| **`R2-M4`** | `MED` | Referee table skipped unvalidated separator & accepted `PASS · wrong-model · REJECT` | Header columns, `:?-{3,}:?` separator row, `referee_model` match, and multi/contradictory verdict rejection enforced. | **CLOSED** |
| **`R2-M5`** | `MED` | `verify_with_lean4_kernel()` ignored `meta.json["axioms"]`, used raw `#check` regex & stripped prop | Exact `#check` span deletion, leading-only import hoisting (`R3-L2`), literal-preserving `example`, per-theorem `#print axioms` parsing, and `meta.json["axioms"]` allowlist enforcement. | **CLOSED** |
| **`R2-L1`** | `LOW` | Relative paths skipped pre-CWD ancestor symlink checks | `open_dir_nofollow()` walks from `/` via `$PWD` (when valid & matching `.`) or physical `os.getcwd()` (`R3-L1`), rejecting leaf and ancestor symlinks (`SYMLINK_FORBIDDEN`). | **CLOSED** |
| **`R2-L2`** | `LOW` | Dead duplicate `lean` subprocess call at `s191_verify_all.py:445-451` | Dead pre-write `subprocess.run` call removed in `run_referee_adversarial_suite`. | **CLOSED** |
| **`R2-L3`** | `LOW` | Internal input guards in `ryser_permanent_mod` / `pisano` helpers | `_require_nonempty_int_matrix(..., square=True)` and strict `int` (`not bool`) + modulus/exponent guards enforced. | **CLOSED** |
| **`R2-L4`** | `LOW` | Hash naming scope & Lean-gated determinism assertion | Explicit `deterministic_hash_scope` documentation and unconditional `--live-lean=False` deterministic parity assertions in `test_s191_exact.py`. | **CLOSED** |
| **`R2-L5`** | `LOW` | Greek uppercase confusables & cross-file `_main` `AST_DUP_DEF` | All `14` Greek uppercase Latin-confusables enforced; entrypoints `main_s191_verify_all`/`main_spec_proof_referee`; `0` cross-file top-level `AST_DUP_DEF`. | **CLOSED** |

---

## 6. `KG-S191-1` — Pure-$\mathbb{Q}$ Independent Oracles (`EXP-Q85e`)

All mathematical checks were implemented from raw definitions in pure Python 3 (`int`, `fractions.Fraction`, `math.isqrt`, `math.comb`, `math.lcm`) with zero shared code with `LuminaBench` (`s191_pure_q_oracles.py`):

### Complete Constructive Witnesses
1. **Spectral Rank Bounds (`spectral-rank-bounds`, #631 / #642):**
   - Full $102 \times 102$ integer adjacency of `(34, 17, 17, 34)` $P_4$-blowup: `1,445` edges, degrees `{17: 68, 51: 34}`, equitable quotient $A L = L B_{\mathrm{eq}}$, explicit $98$-vector nullspace $A N = 0$ with `Fraction` RREF $\operatorname{rank}([L \mid N]) = 102$ and $\operatorname{rank}(A) = 4$, Faddeev–LeVerrier characteristic polynomial $x^4 - 1445 x^2 + 334084$.
   - Full $102 \times 102$ `Fraction` Bunch–Kaufman `LDL^T` across `15` $\mu$-values (`±35, ±34, ±33, ±18, ±17, ±16, ±1, 0`) pins $\{34, 17, 0^{98}, -17, -34\}$, proving $\lambda_2 = 17 > 2^4 = 4^2 = 16$.
   - **Unrestricted Exhaustive Search ($n \le 102$, `4,249,575` tuples):** Proves `0` blowups with $n \le 96$ have $\lambda_2 > 16$, minimal asymmetric refuter at **`97` vertices** `(27, 19, 15, 36)` (`1,338` edges, `LDL^T` at $\mu=16$: `(2, 0, 95)`), minimal symmetric vertex count **`98`** (`8` tuples; `(33, 16, 16, 33)` has strict maximum $\lambda_2 = -8 + 4\sqrt{37} > 16$, `LDL^T`: `(2, 0, 96)`), `0` blowups with $n \le 101$ have integer/rational $\lambda_2 \ge 17$, and `(34, 17, 17, 34)` is the unique integer-$\lambda_2 \ge 17$ blowup with $n \le 102$.
   - **R5 Controls:** 1-edge internal perturbation raises rank from `4` to `6`; `96`-v `(32,16,16,32)` hits `(1, 1, 94)` at $\mu = 16$ ($\lambda_2 = 16$).
2. **Vandermonde Permanent (`vandermonde-permanent`, $n = 37$):**
   - Full Gray-code Ryser checks mod $p^2$: $P(5) \equiv 10 \pmod{25}$ (matching direct permutation sum `6160`), $P(13) \equiv 0 \pmod{169}$ (R5 positive control), $P(17) \equiv 221 \pmod{289}$.
   - Direct $36 \times 36$ Teichmüller tangent lift $A \equiv T + 37 D \pmod{1369}$ and 6-pair $(u_t, v_t)$ subset DP (cross-checked against $11\times 11$ and $12\times 12$ Ryser) yield $M_{35} \equiv 5 \pmod{37}$ and $P(37) \equiv 1110 \pmod{1369}$ (perturbed `quad_0` -> `19 mod 37 != 5`).
3. **Sun Boundary (`sun-prime-three-counterexample`):** Raw double sum confirms $S_2^{(2)}(-1) = 9$ and $(p=3, n=1)$ quotient `43696784/1875` ($v_3 = -1$), while R5 control $p=7$ is $7$-integral and $p=5$ is excluded.
4. **Even-Cycle Violation (`chromatic-cycle-clique-bound`):** Direct $q$-coloring calibration (`C_3..C_6`, `q=0..4`) gives $C_6$ gap `-3869325/524288 < 0` at $x=9/4$, while `C_4` (`6705/1024`) and `C_5` (`1117125/65536`) pass.
5. **Trinomial Cube Ratios (`trinomial-cube-ratios`):** `41` integer multinomial sums + 4-term recurrence + `10/10` Newton forward-difference sign certificates for all $n \ge 10$ (perturbed coefficient rejected).
6. **Neighboring Products (`neighboring-products-plus-one`):** Exhaustive `n=10,11` base covers plus constructive anchor-flip paths verified across all `138` orders $n \in [13..150]$ (`[1,2,3,4]` non-power rejected).

### Bounded-Parameter Oracle Checks
- **`chromatic-cycle-clique-bound` family checks:** `58/58` even cycles $n \in \{6, 8, \dots, 120\}$ fail at $x=9/4$; odd cycles $n \in \{3, 5, \dots, 51\}$ pass on quarter-integer grid $[x_{\mathrm{clique}}, n+2)$.
- **`pisano-zero-table` & `missing-pisano-orders`:** `4,021` admissible triples ($a \in [-6..6], m,n \in [2..24]$) populate all 4 Table-8 cells; `(a=4, m=2, n=3) -> (1, 2, 1)` off-domain control fails `lcm->max`; `(0, -2)` omits order `2` across $m \in [1..400]$ while `(0, -3)` hits `2`.
- **`apery-spectrum-kb`:** Full-list `L` and `R` spectrum equality verified against independent finite Minkowski sumset hole counts across `114` coprime triples ($1 \le a < b \le 11, 3 \le k \le 5$; `(2,4,12)` non-coprime rejected).
- **`rank-two-prime-power`:** Bitmask DP matches brute force across `625` $q=3$ tests, verifies $4q-4$ / $4q-3$ witnesses on $q \in \{5, 7, 25\}$, verifies carry-digit Lucas windows, and rejects `(5, 0)`.

---

## 7. `KG-S191-2` — Anti-Gaming Referee, Upstream Audit & Pure-`Init` Companion (`EXP-Q85c`)

### Upstream `LuminaBench/solved-conjectures` Audit (`10` Solves, `uncompiled_source` wrt Mathlib `4.33.1`)
- **Strict `Spec`/`Proof` Split (`0/10` PASS under zero-`set_option` `Spec.lean` rule):**
  - All `7` upstream solves containing `Spec.lean` (`missing-pisano-orders`, `neighboring-products-plus-one`, `pisano-zero-table`, `rank-two-prime-power`, `sun-prime-three-counterexample`, `trinomial-cube-ratios`, `vandermonde-permanent`) emit `FORBIDDEN_SPEC_DIRECTIVE` because every upstream `Spec.lean` includes `set_option autoImplicit false` (and `R2-H3` enforces `_FORBIDDEN_DIRECTIVES` equally on `Spec.lean`), while the `3` solves lacking `Spec.lean` emit `SPEC_MISSING`.
  - Recorded upstream `decide` telemetry (`STAGE1_VERDICT.json`): `vandermonde-permanent` uses `703` kernel-checked `decide` (`672` `decide +kernel` + `31` plain `decide`, `0` `native_decide`/`bv_decide`); `neighboring-products-plus-one` uses `51` `decide` (`12` `decide +kernel` + `39` plain `decide`); `spectral-rank-bounds` (`10`), `trinomial-cube-ratios` (`10`), `missing-pisano-orders` (`8`), `rank-two-prime-power` (`5`), `pisano-zero-table` (`3`), and `sun-prime-three-counterexample` (`3`) use plain `decide`.
  - **Legacy-No-Spec (`3/10` PASS):** The `3` solves lacking `Spec.lean` (`apery-spectrum-kb`, `chromatic-cycle-clique-bound`, `spectral-rank-bounds`) pass `legacy_trust_scan_only` under the token-level locator + binder/vacuity check (`0` trust escapes).
  - **`noncomputable` usage:** **`7/10`** solves (`apery-spectrum-kb`: `6`, `chromatic-cycle-clique-bound`: `2`, `pisano-zero-table`: `2`, `rank-two-prime-power`: `14`, `spectral-rank-bounds`: `2`, `trinomial-cube-ratios`: `11`, `vandermonde-permanent`: `20`).
- **PREREG Errata (`PREREG_W22_S191_LUMINABENCH.json` preserved verbatim):**
  1. `PREREG:75` stated `2/10` solves use `noncomputable`; live scan shows `7/10`.
  2. `PREREG:58` labeled symmetric `(33,16,16,33)` (`98` v) as `"smallest asymmetric"`; actual minimal asymmetric $\lambda_2 > 16$ blowup is `(27,19,15,36)` (`97` v), while `(33,16,16,33)` maximizes $\lambda_2$ among the `8` symmetric `98`-v blowups.
  3. `PREREG:58` listed `10` $\mu$-values for `LDL^T`; implementation checks `15` $\mu$-values (`±35, ±34, ±33, ±18, ±17, ±16, ±1, 0`).

### Hardened Referee (`121/121` Adversarial Attacks Killed) & Pure-`Init` Companion
- `spec_proof_referee.py` kills all **`121/121`** adversarial attacks (`0` misses across R1 + all `13/13` R2 + all `4/4` R3/cross-pollination + `R4-M1` + `R4-M2` + `R5-M1` + `R5-M2` + `R6` signature-wrapper controls, verified statically and live in `Lean 4.36.0` with `0` warnings across zero-warning PoCs and non-vacuous controls).
- **Static vs Kernel Scope Note:** Static vacuity detection is a syntactic guard (covering `False`, contradictory equalities, `let`/`have`/`suffices`/`show` wrappers, and type ascriptions) whereas semantic undecidability of arbitrary dependent types requires human/domain `Spec.lean` review.
- `LuminaBenchPureInitCompanion.lean` (pure `Init`, `0` Mathlib, `0` `sorry`, `0` `native_decide`) compiled live under `Lean 4.36.0` with `0` warnings across all **`12/12`** theorems (`11` zero-axiom + `1` `[propext]` on `pisano_zero_two_odd_part_obstruction`; `9` plain `decide`, `0` `decide +kernel`).

---

## 8. `KG-S191-3` — `SOP-16` Witnesses, `Law 5` Walls & Scope Notes

- **Verified Operator & CRT Witnesses:** `Thābit ibn Qurra` $n=2,4$ prime vs $n=3$ composite ($287 = 7 \times 41$); `Qin Jiushao` coprime `(4, 5)` bijection (`20`) vs non-coprime `(4, 6)` (`12` consistent pairs) alongside `(a=4, m=2, n=3)` Pisano `lcm->max` collapse `(1, 2, 1)`; programmatic `DB = mat_mul_int(D, B_eq)` inertia `(2, 0, 2)` and `A102` inertia `(2, 98, 2)` (`n_neg = 2 > 0` violating passive M-matrix stiffness `n_neg = 0` in `quotient-lp-bounds`/`optifab`).
- **Qualitative Scope Notes (`audit_gate: PENDING_R6_CLOSURE`):** Integration of `spec_proof_referee.py` into `Foundation-0/aletheia` / `formal-claims-audit` awaits R6 closure verification pass (pure-`Init` witnesses in `Foundation-0/math0` already certified `PR-READY` at R4); `Mathlib` + `Classical.choice` upstream solves cannot enter zero-Mathlib `Aletheia`/`S176` kernels without constructive extraction; finite spectral/congruence witnesses do not transfer to `incentre-lattices` cross-polytope folds.

---

## 9. Reproducibility, Deterministic Hash Scope & Artifact Manifest (`0` Personal Leaks, `3x -I` Bit-Identical)

- **`core_deterministic_payload_sha256`:** SHA-256 of canonical compact JSON over `schema`, `track_id`, `queue_ids`, `audit_gate`, `oracle_class`, `novelty_tags`, `compute_constraints`, `deterministic_hash_scope`, and `kill_gates` (`KG-S191-1..3`), excluding `core_deterministic_payload_sha256`, `upstream_luminabench_audit`, `prereg_errata`, `deterministic_payload_sha256`, and `artifact_sha256s`.
- **`deterministic_payload_sha256`:** SHA-256 of canonical compact JSON of the full verdict payload including `core_deterministic_payload_sha256`, `prereg_errata`, and `upstream_luminabench_audit` (when run), excluding `deterministic_payload_sha256` itself and `artifact_sha256s`.

| Artifact | SHA-256 | Role |
|---|---|---|
| `PREREG_W22_S191_LUMINABENCH.json` | `f9ca737d3b6f3f0e5f91e323004c578a58e689bbb827f686c70d1d580eb5becb` | Pre-registered kill gates & snapshot pins (`Gate 8`; errata noted in Sec. 7) |
| `spec_proof_referee.py` | `b6210414b4d1c614ff10dbe7529d21f1eb4cad5467ce98e5ba78af2ba820bd10` | R6-hardened `Spec`/`Proof` split & Blind-Referee contract (`EXP-Q85c`) |
| `s191_pure_q_oracles.py` | `a209cab46affb986c410a042304d84e002ebb31c7df2c32327a31e6af3b5e44c` | Zero-shared-code pure-$\mathbb{Z}/\mathbb{Q}$ oracles (`EXP-Q85e`) |
| `s191_verify_all.py` | `d3973b809303b2711c70b946fc040ec35d218f8e04ed5a7feb86a5d323dccf0b` | Deterministic orchestrator (`core_sha256: 27638f3b0a61de1c...`) |
| `test_s191_exact.py` | `58911a2c5bc2bb7db9f891d932410ec36274a84f0e299cd47` | Comprehensive R6 & R2/R3/R4/R5/R6-closure test suite (`3x -I` verified) |
| `LuminaBenchPureInitCompanion.lean` | `977d4bf6cf019d79b9ed252c2126c0c5986625bb01be8b7298991eb6309260a9` | Live-compiled `Lean 4.36.0` pure-`Init` companion (`12/12` theorems) |
| `STAGE1_VERDICT.json` | *(generated immediately after report; hashes all `7` other files above)* | Canonical JSON receipt & upstream `10`-solve audit |

```bash
CUDA_VISIBLE_DEVICES="" python3 -I -B test_s191_exact.py
CUDA_VISIBLE_DEVICES="" python3 -I -O -B test_s191_exact.py
CUDA_VISIBLE_DEVICES="" python3 -I -B -W error test_s191_exact.py
PYTHONPATH="../publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check . --scripts test_s191_exact.py s191_verify_all.py --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors
```
