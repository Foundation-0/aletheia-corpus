# SOP-11 R3 Final External Closure Audit Report — Track S191 (`LuminaBench/solved-conjectures` Exact Oracles & `Spec`/`Proof` Referee)

- **Audit Target:** `$HOME/Projects/expedition/track-s191-luminabench-exact/` (`EXP-Q85e` + `EXP-Q85c`, `8` files, `7,389` lines; `LuminaBenchPureInitCompanion.lean` `977d4bf6cf019d79b9ed252c2126c0c5986625bb01be8b7298991eb6309260a9`, `PREREG_W22_S191_LUMINABENCH.json` `f9ca737d3b6f3f0e5f91e323004c578a58e689bbb827f686c70d1d580eb5becb`, `s191_pure_q_oracles.py` `da4953f422d54e59b06820869db2f9421e29a903bc7291396eaefe19adf550dc`, `S191_REPORT.md` `2f1c0f123dd1e7759b938e733b6c34f654617858606533db85ec455fd155f9a5`, `s191_verify_all.py` `74413cb6ead0d2d48abcb7d99f00d0b0d5168a77ef3304f1007fa08de3055199`, `spec_proof_referee.py` `bcbcc052d81d9e020b4e36ed75e81bedbbfbb9fc70d456392e10e6de17506129`, `STAGE1_VERDICT.json` `e497c7d1ccc9a0b271969ebd4a7d80c5c910ce3647c2abc9f18684c9aadd5c61`, `test_s191_exact.py` `a7ee6677d6684c57d8e6010204bf76b19c8f244ecbccaabb500ea09c87a31abe`)
- **Prior R2 Baseline:** `AUDIT-S191-LUMINABENCH-R2.md` (`5d9cc431faf702464f94de5705ffeee8ad29257dc24230c9e780170d9fe6c261` — `NEEDS-FIX | HIGH=3, MED=5, LOW=5`)
- **Date:** `2026-11-28` (`19:05:36Z`–`19:13:10Z`)
- **Execution Constraint:** Strictly CPU-only read-only final closure audit (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` GPU/PyTorch/HF loads, `0` Claude models/CLIs, `track-s190`/`track-s192`/`track-s193` and `epistemic_rag.sqlite` untouched, target directory bit-identical `TARGET_PARITY_OK=1`)
- **Joint Adjudicated R3 Disposition:** **`NEEDS-FIX | HIGH=0, MED=1, LOW=3`** (`12/13` R2 findings fully **`CLOSED`**, `1/13` **`PARTIAL`** [`R2-M3`], `0` regressions; **`SNAP_DELETED=1`**)
  - **PR Readiness Verdict:**
    - **`Foundation-0/math0` (`s191_pure_q_oracles.py` + `LuminaBenchPureInitCompanion.lean`):** **`READY` for PR transfer.** Pure-$\mathbb{Z}/\mathbb{Q}$ exact oracles (`10/10` solves, `4,249,575`-tuple unrestricted $P_4$-minimality search, `R2-L3` input guards), `KG-S191-3` operator witnesses, and `12/12` `Lean 4.36.0` pure-`Init` companion theorems (`0` warnings, `11` zero-axiom + `1` `[propext]`) cleared both external reviewers with `0` defects (`R3-L3` notes only a stale `"subject to R2 audit gate"` comment string at `s191_pure_q_oracles.py:1450`).
    - **`Foundation-0/aletheia` & `Foundation-0/formal-claims-audit` (`spec_proof_referee.py`):** **HOLD PR merge for 1 targeted fix (`R3-M1`).** All `3/3` R2 `HIGH` blockers (`R2-H1..H3`), `4/5` R2 `MED` findings (`R2-M1..M2, M4..M5`), `5/5` R2 `LOW` findings (`R2-L1..L5`), and `54/54` adversarial attacks are verified closed; only `R3-M1` (live-verified `⦃_ : False⦄` and `{{_ : False}}` strict-implicit binder vacuity bypass in both legacy and strict modes) plus `3` minor `LOW` items (`R3-L1..L3`) remain before upstream PR integration.
  - **Muse (`muse 1.4.25-R9361.1` / `muse-wonder-full-1.0`):** `NEEDS-FIX | HIGH=0, MED=1, LOW=4` *(after live `Lean 4.36.0` adjudication: `MED-1` confirmed & extended to `{{...}}`; `LOW-1` `Term.throwErrorAt` interpolation claim falsified in live `Lean 4.36.0`; `LOW-2..4` confirmed as `R3-L1..L3`)*
  - **Vibe (`vibe 3.1.4` / `mistral-large-4-0`):** `PASS | HIGH=0, MED=0, LOW=0`

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17` / `SOP-20`)

Both non-Claude external audits received clean blind prompts (`BLIND_PROMPT_OK=1`: `0` hits across model, vendor, tier, CLI, and host-username patterns via `rg -in`) with a full `wc -l`/`rg -n` section map over one read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/s191_audit/r3/` containing all `8` target files (`SNAPSHOT_MANIFEST_SHA256=891a877b5d026cc274a76dd53f9a66761fe58793d02b59e2ab9038a257bbacb4`). Immediately following deterministic verification and live `Lean 4.36.0` probe adjudication, `$HOME/.cache/aletheia-snaps/s191_audit/` was recursively unlocked and deleted (`chmod -R u+w` + `rm -rf`; **`SNAP_DELETED=1`**), and `sha256sum` comparison confirmed the target directory remained completely unmodified (**`TARGET_PARITY_OK=1`**, `0` `__pycache__`).

| CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`8` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 muse exec --model muse-wonder-full-1.0 --prompt-file /tmp/s191_r3_prompt_muse.txt --workspace $HOME/.cache/aletheia-snaps/s191_audit/r3 --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `891a877b5d026cc274a76dd53f9a66761fe58793d02b59e2ab9038a257bbacb4` | `RC=0` (`8` model calls, `0` cancelled/failed; `19` `tool.read_file` + `8` `tool.search` [`1` regex look-around search error], `0` delegation calls; `844,456` in / `711,456` cached / `16,635` out / `10,659` reasoning tok; `1,371,125 B` JSONL) | **`NEEDS-FIX \| HIGH=0, MED=1, LOW=4`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $HOME/.local/bin/vibe --model mistral-large-4-0 --workdir $HOME/.cache/aletheia-snaps/s191_audit/r3 --prompt-file /tmp/s191_r3_prompt_vibe.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `891a877b5d026cc274a76dd53f9a66761fe58793d02b59e2ab9038a257bbacb4` | `RC=0` (`2,474 B` stdout, `180 B` stderr; parallel `read_file`-only batches) | **`PASS \| HIGH=0, MED=0, LOW=0`** |

---

## 2. Deterministic CPU, Lean, & Parity Verification Observed Results (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch)

1. **`test_s191_exact.py` (`3x -I` Parity: `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`3/3 PASS`** (`Ran 8 tests in 25.273s`, `OK`; normalized stdout SHA-256 `5eca559e2b49d072c6f59215d1469dafc2c082a9ec65306dff1082d6751da63d`; raw SHAs `af1fdff6...`, `7a6f84fd...`, `91f7a8e7...`).
2. **`s191_verify_all.py` (`3x -I` Parity):**
   - `--json`: **`3/3` bit-identical `PASS`** (`RC=0`, stdout SHA-256 `e758411f9d30063c9f6a419faa9966686e735e80e09820372d660b5d391e1f5a`).
   - `--json --live-lean`: **`3/3` bit-identical `PASS`** (`RC=0`, stdout SHA-256 `5ca30bf496c56b7562a4878d7d603cfb896f2c876778b113d7998da7c7bd957e`).
   - Live output matches `STAGE1_VERDICT.json` (`e497c7d1...`) across `core_deterministic_payload_sha256` (`7f1e4672e5953791a201117ac5daefe61730f69ed214ea94d07af60507ba43aa`), `KG-S191-1..3`, `prereg_errata`, and `deterministic_hash_scope`. Independent recomputation over `STAGE1_VERDICT.json` matches `core_deterministic_payload_sha256` (`7f1e4672...`), `deterministic_payload_sha256` (`3886c235a5a01b98a9e103bacf590515770f3bfdf0d1010e383738f028077157`), and all `7/7` non-self digests in `artifact_sha256s` (including `S191_REPORT.md` `2f1c0f12...`) identically.
3. **Live `Lean 4.36.0` Compilation (`LuminaBenchPureInitCompanion.lean`):**
   - `lean <SNAP>/LuminaBenchPureInitCompanion.lean` exited `0` (`0` warnings) printing all **`12/12`** `#print axioms` lines (`11` zero-axiom + `1` `[propext]` on `LuminaBenchPureInit.pisano_zero_two_odd_part_obstruction`).
4. **Aletheia `audit-check` & Independent AST Hygiene:**
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s191-luminabench-exact --scripts test_s191_exact.py s191_verify_all.py --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors`: **`PASS`** (`files_scanned=8`, `py_files_scanned=4`, `json_files_scanned=2`, `r4_scripts_checked=2`, `r4_scripts_passed=2`, `lean_files_checked=1`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `symlink_count=0`, `path_findings_count=0`).
   - Independent AST walk over all `4` `.py` files: `AST_FLOATS=[]`, `AST_BARE_ASSERTS=[]`, `AST_INTRA_DUPS=[]`, `AST_CROSS_DUPS=[]` (`0` cross-file top-level `AST_DUP_DEF`).
5. **Cross-Doc Numeric & Upstream Accounting Parity (`STAGE1_VERDICT.json` `e497c7d1...` vs `S191_REPORT.md` `2f1c0f12...`):**
   - Exact parity verified across all `KG-S191-1..3` counts (`10` solves / `9` oracle modules, `1,445` edges, rank `4`, $\lambda_2=17$, `4,249,575` $P_4$ tuples, `0` $\le 96\text{v}$, `276` `97v` w/ `(27,19,15,36)`, `8` `98v` sym w/ `(33,16,16,33)`, `0` $\le 101\text{v}$ int $\ge 17$, `5`/`222`/`1110`/`19`, `43696784/1875`, `-3869325/524288`, `58/58` even cycles, `4,021` Pisano triples, `114` Apéry, `41`/`10` trinomial, `138` neighboring orders, `625`/`[5,7,25]` rank-2, `287=7*41`, `(2,0,2)`/`(2,98,2)`, `20`/`12`/`[1,2,1]`, `54/54` adversarial attacks, `12/12` companion theorems, `7/10` `noncomputable` `[6,2,2,14,2,11,20]`, `703=672+31` `decide`, `0/10` strict PASS under `R2-H3` [`7/7` `Spec.lean` `FORBIDDEN_SPEC_DIRECTIVE` on `set_option autoImplicit false`, `3/3` `SPEC_MISSING`], `3/3` legacy-no-spec PASS, and `3` PREREG errata; counterfactual note logged as `R3-L3`).

---

## 3. R2 -> R3 Remediation Closure Table (`12/13 CLOSED`, `1/13 PARTIAL`)

| R2 ID | R2 Sev | R3 Closure Verification Summary (Verified Live + Statically) | R3 Status |
|---|---|---|---|
| **`R2-H1`** | `HIGH` | `_scan_lean4_source_core()` (`spec_proof_referee.py:574-1053`) preserves 1:1 comment-stripped spans and emits canonical `STR`/`CHAR`/`INTERP_SEG`/`NUM` tokens consumed by `_normalize_lean_tokens()` (`:1346`), `_extract_check_prop_common()` (`:1384`), `_extract_signature_with_binders_from_name_end()` (`:2063`), and `verify_with_lean4_kernel()` (`:2255-2299`). Verified live: `decode "hard_target" = 11` & `cval 'a' = 1 ∧ r#"hard"# = "hard"` compile cleanly (`axioms: []`), while `decode "hard_target"` vs `"easy"`, `r##"hard"##` vs `r##"easy"##`, `'a'` vs `'b'`, and `s!"hard {1}"` vs `s!"easy {1}"` all fail closed (`THEOREM_STATEMENT_MISMATCH` / `LEAN_KERNEL_COMPILE_FAIL`). | **CLOSED** |
| **`R2-H2`** | `HIGH` | `_scan_lean_scope_and_directives()` (`:1847-1911, 1973-1987`) bans all `open ... in` (`OPEN_IN_ON_THEOREM_FORBIDDEN`), tracks `_DECL_MODIFIERS`, rejects `private`/`protected` (`MAIN_THEOREM_VISIBILITY_FORBIDDEN`) and `noncomputable`/`partial`/`unsafe` (`MAIN_THEOREM_MODIFIER_FORBIDDEN`) on `main_theorem_name`, and bans `@[`/`attribute [` (`:1780`). Verified live/statically: `open Nat in private theorem`, `open Nat\nin private theorem`, `noncomputable theorem`, `private`/`protected` theorem, and `theorem result.{u}` all fail closed. | **CLOSED** |
| **`R2-H3`** | `HIGH` | `_scan_lean_scope_and_directives(..., mode="spec")` (`:1736-2017`) enforces symmetric `_FORBIDDEN_DIRECTIVES`, `@[`/`attribute [`, closed-scope `open`, `open ... in`, `private`/`protected`, and `_CORE_RESERVED_SYMBOLS` on `Spec.lean`. Verified live/statically: `notation`, `infixl`, `@[simp]`, `variable`, `set_option`, `local instance`, and unscoped `open` in `Spec.lean` are all killed. Upstream `STAGE1_VERDICT.json:734-1123` honestly flags `0/10` strict PASS (`7/7` `Spec.lean` solves hit `FORBIDDEN_SPEC_DIRECTIVE` on `set_option autoImplicit false`, `3/3` legacy solves hit `SPEC_MISSING`). | **CLOSED** |
| **`R2-M1`** | `MED` | `_read_dotted_ident()` (`:1659`) parses full `namespace A.B` / `end A.B` frames (`:1794-1837`) and tracks `mutual ... end` frames (`:1788-1792, 1838-1844`). Valid `A.B.result` and `namespace Foo\nmutual ... end\ntheorem result` pass live `Lean 4.36.0`; wrong target `A.result` and `end B.A` fail (`THEOREM_COUNT_INVALID`, `UNBALANCED_END_SCOPE`). | **CLOSED** |
| **`R2-M2`** | `MED` | Added `*At` diagnostic interpolation keywords (`:72-89`), syntax-arg delimiter tracking (`:1006-1014`), conservative `<ident>!"..."` scanning (`:954-969`), `LEAN4_META_IMPORT` (`:1278` on `import Lean`/`Lean.*`), and `LEAN4_META_ELAB_ESCAPE` (`:1132-1139`). *(Adjudication note: live `Lean 4.36.0` proved `muse`'s `Term.throwErrorAt` PoC does not resolve [`rc=1`, `Unknown identifier`], and `Lean.throwErrorAt`/`Lean.logInfoAt` are plain `MessageData` functions without `{...}` interpolation [`sorryAx=False`].)* | **CLOSED** |
| **`R2-M3`** | `MED` | `_audit_legacy_no_spec_theorem()` (`:2187-2214`) closes `@[simp]`/`noncomputable`/qualified `(h : False)` theorems — **HOWEVER**, strict-implicit binders `⦃_ : False⦄` and `{{_ : False}}` evade delimiter/vacuity extraction in BOTH legacy and strict modes (`R3-M1`, live-verified). | **PARTIAL** |
| **`R2-M4`** | `MED` | `verify_attestation_and_referee()` (`:2585-2623`) enforces exact header columns, `:?-{3,}:?` Markdown separator validation (`| -- |` rejected), multi-row verdict checking, `referee_model` matching, and contradictory-tag rejection (`_validate_referee_verdict_cell`, `:2466`). | **CLOSED** |
| **`R2-M5`** | `MED` | `verify_with_lean4_kernel()` (`:2255-2332`) deletes only exact `#check` span `[spec_check_start:spec_check_end]`, preserves literals in `example : (...) := @{thm}`, parses per-theorem `#print axioms` (`:2234`), and enforces `meta.json["axioms"]` allowlists (`axioms: []` and `["propext"]` both reject `Classical.em` live; minor mid-file import hoisting logged as `R3-L2`). | **CLOSED** |
| **`R2-L1`** | `LOW` | `open_dir_nofollow()` (`:265-292`) walks relative paths from `/` via `os.getcwd()` and checks `$PWD` when matching `(st_dev, st_ino)` (absent/stale `$PWD` fallback noted as `R3-L1`). | **CLOSED** |
| **`R2-L2`** | `LOW` | Dead pre-write `lean` subprocess call removed (`s191_verify_all.py:865-873`). | **CLOSED** |
| **`R2-L3`** | `LOW` | `_require_nonempty_int_matrix(..., square=True)` and strict `int` (`not bool`) + modulus/exponent guards enforced across `ryser_permanent_mod`, `companion_mat_pow`, `pisano_b_minus1_zeros`, and `eventual_pisano_zero_count` (`s191_pure_q_oracles.py:449-456, 914-990`; tested `test_s191_exact.py:142-167`). | **CLOSED** |
| **`R2-L4`** | `LOW` | `deterministic_hash_scope` documented (`STAGE1_VERDICT.json:21-24`, `s191_verify_all.py:1056-1068`, `S191_REPORT.md:95-96`) and unconditional `--live-lean=False` parity assertions added (`test_s191_exact.py:382-397`). | **CLOSED** |
| **`R2-L5`** | `LOW` | All `14` Greek uppercase Latin-confusables (`_GREEK_UPPER_CONFUSABLES`, `:91-93, 455`) enforced, entrypoints renamed (`main_s191_verify_all`, `main_spec_proof_referee`), `0` cross-file top-level `AST_DUP_DEF`, `0` bare `assert`, `0` float literals verified (`test_s191_exact.py:304-325` + independent AST scan). | **CLOSED** |

---

## 4. Adjudicated R3 Residual Findings (`HIGH=0, MED=1, LOW=3` — Live-Verified)

### HIGH (`0`)
- None.

### MED (`1`)

1. **`R3-M1` — Strict-Implicit Binders `⦃...⦄` (`U+2983`/`U+2984`) and `{{...}}` Evade Pre-Colon Binder & `∀`-Vacuity Checks (`spec_proof_referee.py:1466-1480, 1581-1621, 2063-2125`).** *(Reported by Muse for `⦃...⦄`; live-verified in `Lean 4.36.0` and extended to `{{...}}`)*
   - *Mechanism:*
     - `_extract_signature_with_binders_from_name_end()` (`:2088-2108`), `_extract_balanced_binder_groups()` (`:1470`), and `_extract_forall_and_arrow_premises()` (`:1584-1613`) track only `()`, `[]`, and `{}` delimiters. For `⦃_ : False⦄`, the colon inside `⦃...⦄` is treated as depth-0, producing `binders_raw="⦃_"` (`0` extracted binder groups) and `sig_raw="False⦄ : 1 = 2"` in legacy mode, while `∀ ⦃_ : False⦄, 1 = 2` in strict mode produces `0` extracted premises.
     - For ASCII double-brace strict-implicit `{{_ : False}}`, `_extract_balanced_binder_groups()` (`:1478`) strips only one outer brace pair, yielding `grp = "{_ : False}"` and `ty = "False}"`, which fails to match `"False"` in `_check_single_premise_vacuous()` (`:1537`).
   - *Live-Verified Triggers (`run_live_lean=True`, `Lean 4.36.0`):*
     - Legacy mode (`require_spec_split=False, require_blind_referee=False`): `theorem result ⦃_ : False⦄ : 1 = 2 := by contradiction` and `theorem result {{_ : False}} : 1 = 2 := by contradiction` both return **`passed=True`**.
     - Strict `import Spec` mode: `Spec.lean` `#check (show Prop from ∀ ⦃_ : False⦄, 1 = 2)` / `∀ {{_ : False}}, 1 = 2` paired with matching `Proof.lean` both return **`passed=True, findings=[]`**.
   - *Fix:* Track `⦃`/`⦄` alongside `()`/`[]`/`{}` in delimiter-depth scans and binder extraction, and strip repeated outer `{...}` / `⦃...⦄` layers in `_extract_balanced_binder_groups()` and `_check_single_premise_vacuous()`.

### LOW (`3`)

2. **`R3-L1` — Absent/Stale `$PWD` Falls Back to Physical `getcwd()` Without Rejecting Logical Symlink Ancestry (`spec_proof_referee.py:278-292`).** *(Reported by Muse)*
   - When `PWD` is unset or `os.stat(pwd_path)` fails (`:289`), `open_dir_nofollow(Path("solve"))` walks physical `os.getcwd()` from `/` using `O_DIRECTORY|O_NOFOLLOW`. Every open remains TOCTOU-safe against symlinks, but logical symlink ancestry enforcement is bypassed when `$PWD` is absent/stale.
3. **`R3-L2` — `_split_top_level_imports_for_kernel()` Hoists Mid-File `import` Statements (`spec_proof_referee.py:2216-2231, 2276-2289`).** *(Reported by Muse; live-verified)*
   - Collecting any line matching `_IMPORT_RE` anywhere in `Spec.lean`/`Proof.lean` and hoisting it to the top of `VerifyKernel.lean` allowed a `Proof.lean` containing a mid-file `import Init` (which fails standalone `lean` with `rc=1`) to return **`passed=True, findings=[]`** under `run_live_lean=True`. Fix: cease hoisting once any non-import, non-comment token is reached.
4. **`R3-L3` — Unrecorded Upstream Counterfactual & Stale R2 Label in Artifacts (`S191_REPORT.md:72`, `s191_pure_q_oracles.py:1450`).** *(Reported by Muse + cross-checked)*
   - `S191_REPORT.md:72` reports a counterfactual (`6/7` Spec solves passing binding + `missing-pisano-orders` failing `UNSCOPED_OPEN_IN_PROOF (open Function)` when `set_option autoImplicit false` is removed) that is not recorded in `STAGE1_VERDICT.json:734-1123` (and upstream sources are outside this workspace), and `s191_pure_q_oracles.py:1450` still reads `(subject to R2 audit gate)` instead of `R3`.

*(Adjudication of `muse` `LOW-1`: live `Lean 4.36.0` confirmed `Term.throwErrorAt` and `Elab.throwErrorAt` are unknown identifiers [`rc=1`], while `Lean.throwErrorAt`/`Lean.logInfoAt` take plain `MessageData` without `{...}` interpolation [`sorryAx=False`], so no interpolation bypass exists; optionally dropping `(?<!\.)` on `throwError*`/`log*` in `_HARD_TRUST_PATTERNS` is cosmetic only.)*

---

## 5. Post-Audit Hygiene Summary

1. `$HOME/.cache/aletheia-snaps/s191_audit/` unlocked and deleted (`SNAP_DELETED=1`).
2. `$HOME/Projects/expedition/track-s191-luminabench-exact/` verified bit-identical to pre-audit manifest (`TARGET_PARITY_OK=1`, `0` `__pycache__`, `0` edits).
3. Zero GPU, zero PyTorch/HF loads, zero Claude invocations, and `track-s190` / `track-s192` / `track-s193` / `epistemic_rag.sqlite` untouched.
