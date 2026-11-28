# SOP-11 R2 External Adversarial Closure Audit Report — Track S191 (`LuminaBench/solved-conjectures` Exact Oracles & `Spec`/`Proof` Referee)

- **Audit Target:** `$HOME/Projects/expedition/track-s191-luminabench-exact/` (`EXP-Q85e` + `EXP-Q85c`, `8` files, `6,016` lines; `PREREG_W22_S191_LUMINABENCH.json` `f9ca737d3b6f3f0e5f91e323004c578a58e689bbb827f686c70d1d580eb5becb`, `STAGE1_VERDICT.json` `582a1766a920a819bae2067a8183990e3a7b4a5ecb536275c4d247dca4eecd26`, `S191_REPORT.md` `8d4ddb54f92553fae9d2adb06c8eca411258f4dcce17342634f2c60757427c05`, `s191_pure_q_oracles.py` `6e21563cd44b9361f588e48a015fef4078039e3c63f945d0e8236dc882bbf52b`, `spec_proof_referee.py` `40c60ddd14b8b7b249ea9930c6891de59511facab8767c59f6425cd73d5d3e58`, `s191_verify_all.py` `721695d60b26d6cf2a6448792408abfa26fdd929cf0faa39d9706d747224049f`, `test_s191_exact.py` `58e1a40810f871c34ed820f1ec15cca3bee949e46d856813a5b77e92aaaef590`, `LuminaBenchPureInitCompanion.lean` `977d4bf6cf019d79b9ed252c2126c0c5986625bb01be8b7298991eb6309260a9`)
- **Date:** `2026-11-28` (`18:34:05Z`–`18:43:04Z`)
- **Execution Constraint:** Strictly CPU-only read-only closure audit (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` PyTorch/HF loads, `0` Claude models/CLIs, `track-s190-cellular-es-actquant/` and `track-s192-p231-exact-math/` untouched, target directory unmodified)
- **Joint Adjudicated R2 Disposition:** **`NEEDS-FIX | HIGH=3, MED=5, LOW=5`** (`12/16` R1 findings fully `CLOSED`, `4/16` R1 findings `PARTIAL` due to newly exposed live-verified referee bypasses; pure-$\mathbb{Q}$ oracles and `LuminaBenchPureInitCompanion.lean` are verified clean with only minor API input-guard polish `R2-L3`, while `spec_proof_referee.py` still requires R3 hardening before `Foundation-0/aletheia` / `formal-claims-audit` integration; **`SNAP_DELETED=1`**)
  - **Muse (`muse 1.4.25-R9361.1` / `muse-wonder-full-1.0`):** `NEEDS-FIX | HIGH=3, MED=5, LOW=4`
  - **Vibe (`vibe 3.1.4` / `mistral-large-4-0`):** `PASS | HIGH=0, MED=0, LOW=2`

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17` / `SOP-20`)

Both non-Claude external audits received clean blind prompts (`BLIND_PROMPT_OK=1`: `0` model, vendor, tier, CLI, or host-username strings inside prompts) with a full `wc -l`/`rg -n` section map over one read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/s191_audit/r2/` containing all `8` target files (`SNAPSHOT_MANIFEST_SHA256=c37d2bee58f503f6a56b198211ae3a30ef149413a5514680452a0a05bdaabfc3`). After deterministic execution and live bypass verification, the entire `$HOME/.cache/aletheia-snaps/s191_audit/` workspace was removed (`chmod -R u+w` + `rm -rf`; `SNAP_DELETED=1`), and target SHA-256 parity (`diff` against manifest) confirmed the target directory remained completely unmodified.

| CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`8` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 muse exec --model muse-wonder-full-1.0 --prompt-file /tmp/s191_r2_prompt_muse.txt --workspace $HOME/.cache/aletheia-snaps/s191_audit/r2 --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `c37d2bee58f503f6a56b198211ae3a30ef149413a5514680452a0a05bdaabfc3` | `RC=0` (`6` model calls, `15` `tool.read_file`, `0` cancelled/failed, `0` delegation calls; `516,607` in / `411,448` cached / `16,851` out / `11,150` reasoning tok; `1,239,378 B` JSONL) | **`NEEDS-FIX \| HIGH=3, MED=5, LOW=4`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $HOME/.local/bin/vibe --model mistral-large-4-0 --workdir $HOME/.cache/aletheia-snaps/s191_audit/r2 --prompt-file /tmp/s191_r2_prompt_vibe.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `c37d2bee58f503f6a56b198211ae3a30ef149413a5514680452a0a05bdaabfc3` | `RC=0` (`4,702 B` stdout, `180 B` stderr; parallel `read_file`-only batches) | **`PASS \| HIGH=0, MED=0, LOW=2`** |

---

## 2. Deterministic CPU, Lean, & Parity Verification Observed Results (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch)

1. **`test_s191_exact.py -v` (`3x -I` Parity: `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`3/3 PASS`** (`Ran 7 tests`, `OK`; normalized output SHA-256 `9b5ae62da4ed41db3e327de55ab3d47f0e3b79c484ce946e67f223bc1fd8b44f`, `1,044 B`; raw SHAs `81c63339...`, `fd0d1432...`, `54e234f8...`).
2. **`s191_verify_all.py` (`3x -I` Parity):**
   - `--json`: **`3/3` bit-identical `PASS`** (`RC=0`, stdout SHA-256 `79d68ae41c0200cfb1171ae3bd4e9464965566b65e325f68942b0638f920020e`).
   - `--json --live-lean`: **`3/3` bit-identical `PASS`** (`RC=0`, stdout SHA-256 `84f4ef9080a5e98580e5782d7d0d9500bb45bf88372cd4e78ec83bfd9ae9984e`).
   - `core_deterministic_payload_sha256` from `--json --live-lean` equals `e235521fbe42f48420b44f6b535cf95be943858812f2e6d58296c4bd8400c07c` — **exact match** to `STAGE1_VERDICT.json`. Recomputing `deterministic_payload_sha256` over `STAGE1_VERDICT.json` (excluding `artifact_sha256s` and `deterministic_payload_sha256`) yields `e113dc5e4a511a3ad2c795440113b5995dbeb15cdd8755294e9a631798f99d1b` — **exact match** to `STAGE1_VERDICT.json`.
3. **Live `Lean 4.36.0` Compilation (`LuminaBenchPureInitCompanion.lean`):**
   - `lean <SNAP>/LuminaBenchPureInitCompanion.lean` exited `0` (`0` warnings) with all **`12/12`** `#print axioms` outputs (`11` zero-axiom + `1` `[propext]` on `LuminaBenchPureInit.pisano_zero_two_odd_part_obstruction`).
4. **Aletheia `audit-check` & AST/Manifest Hygiene:**
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s191-luminabench-exact --scripts test_s191_exact.py s191_verify_all.py --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors`: **`PASS`** (`files_scanned=8`, `py_files_scanned=4`, `json_files_scanned=2`, `r4_scripts_checked=2`, `r4_scripts_passed=2`, `lean_files_checked=1`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `symlink_count=0`).
   - Independent AST walk across all `4` `.py` files: `floats=[]`, `bare_asserts=[]`, `0` intra-file duplicates, `0` non-`_main` cross-file duplicates (`_main` appears as CLI entrypoint in `s191_verify_all.py:643` and `spec_proof_referee.py:2170`).
   - All `7/7` non-self digests in `STAGE1_VERDICT.json["artifact_sha256s"]` (now including `S191_REPORT.md` `8d4ddb54...`) match disk bytes identically.
5. **Cross-Doc Numeric & Errata Parity (`STAGE1_VERDICT.json` vs `S191_REPORT.md` vs `PREREG_W22_S191_LUMINABENCH.json`):**
   - Verified exact numeric agreement across all `KG-S191-1..3` metrics (`9` oracle modules / `10` solves, `4,249,575` $P_4$ tuples, `0` `<=96v`, `276` `97v` w/ `(27,19,15,36)`, `8` `98v` sym w/ `(33,16,16,33)`, `0` `<=101v` int $\ge 17$, `5/222/1110/19`, `43696784/1875`, `-3869325/524288`, `58/58` even cycles, `4,021` Pisano triples, `114` Apéry, `41/10` trinomial, `138` neighboring orders, `625`/`[5,7,25]` rank-2, `34/34` adversarial attacks, `12/11/9/0/9` companion, `287=7*41`, `(2,0,2)`/`(2,98,2)`, `6/10` strict upstream pass / `4/10` fail / `9/10` legacy / `7/10` `noncomputable` `[6,2,2,14,2,11,20]`, `703=672+31` `decide`, and `3` PREREG errata).

---

## 3. R1 -> R2 Remediation Closure Table (`12/16 CLOSED`, `4/16 PARTIAL`)

| R1 ID | R1 Sev | R2 Closure Verification Summary | R2 Status |
|---|---|---|---|
| **`R1-H1`** | `HIGH` | `_extract_signature_from_name_end()` (`spec_proof_referee.py:1613-1622`) rejects any pre-colon binder (`THEOREM_BINDERS_FORBIDDEN`), universe params `.{u}`, and missing `:` (`THEOREM_MISSING_TYPE`); `5` binder attacks killed. | **CLOSED** |
| **`R1-H2`** | `HIGH` | `_strip_leading_headers()` deleted; exact `Spec` prefix required (`:1806`); `_FORBIDDEN_DIRECTIVES`, `namespace`/`section`/`end` stack, `SHADOWED_SPEC_SYMBOL`, `CORE_SYMBOL_SHADOWING`, and same-line `open ... in theorem` closed — **HOWEVER** `open ... in private theorem` bypasses `OPEN_IN_ON_THEOREM_FORBIDDEN` (`R2-H2`), `Spec`-side `notation`/`open`/`instance`/`set_option` are unaudited (`R2-H3`), and dotted `namespace A.B` misresolves as `A` (`R2-M1`). | **PARTIAL** |
| **`R1-H3`** | `HIGH` | Brace-depth `s!`/`f!`/`m!`/`println!`/`dbg_trace` lexer (`:479-750`), nested `/- ... -/`, `r#"..."#`, `«...»`, `Cf`/BiDi/Cyrillic/Cherokee/Armenian checks, and live `Lean 4.36.0` `s!"{(sorry : Nat)}"` test all work — **HOWEVER** unqualified `throwErrorAt` / `logInfoAt` under `import Lean` emit `sorryAx` undetected (`R2-M2`) and Greek uppercase confusables pass (`R2-L5`). | **PARTIAL** |
| **`R1-M1`** | `MED` | `open_dir_nofollow()` (`:207-250`) walks every path component with `O_RDONLY \| O_DIRECTORY \| O_NOFOLLOW` + `read_regular_utf8_from_dirfd()` (`:280-303`) with zero `.exists()` pre-checks; leaf, solve-dir, and ancestor symlinks killed (relative-path CWD ancestry noted as `R2-L1`). | **CLOSED** |
| **`R1-M2`** | `MED` | `"BYPASS"`, `"DOES NOT PASS"`, `SELF_REFEREE_CONFLICT`, and null/missing `driver_model`/`referee_model` are killed (`:1875-1954`) — **HOWEVER** separator line `hdr_idx + 1` is skipped unvalidated and `"PASS · wrong-model · REJECT"` skips model/trailing checks (`R2-M4`). | **PARTIAL** |
| **`R1-M3`** | `MED` | Unrestricted `4,249,575`-tuple `a+b+c+d <= 102` search (`s191_pure_q_oracles.py:348-406`) confirms `0` `<=96v`, `97v` `(27,19,15,36)`, `98v` max sym `(33,16,16,33)`, `0` `<=101v` int $\ge 17$, and unique `(34,17,17,34)`. | **CLOSED** |
| **`R1-M4`** | `MED` | `LuminaBenchPureInitCompanion.lean` (`167` lines) uses `cellCount`, `bEqCharPoly`, `orbitSum37`, raw `sunWeightedCleared` (no `x+0=x`), and `pisanoIter`; `12/12` theorems have `#print axioms` (`0` warn, `11` zero-ax + `1` `[propext]`) and dynamic counts in `s191_verify_all.py:490-528`. | **CLOSED** |
| **`R1-M5`** | `MED` | `verify_sop16_and_obstructions()` (`:1341-1419`) computes `DB = mat_mul_int(D, B_eq)` `(2,0,2)`, `A102` `(2,98,2)`, Qin Jiushao `(4,5)`/`(4,6)` CRT, and `(a=4,m=2,n=3)` collapse; `scope_notes` labeled `qualitative_scope_note`; `audit_gate: PENDING_R2_CLOSURE`. | **CLOSED** |
| **`R1-M6`** | `MED` | `SPEC_TRAILING_CONTENT` (`:1106`), `legacy_trust_scan_only` (`:2015`), `#print axioms` namespace resolution, Unicode tokenizer, and structural vacuity checker added — **HOWEVER** legacy mode skips vacuity when `@[simp]`/`noncomputable`/qualified names produce `!= 1` regex match (`R2-M3`), and dotted namespaces misresolve (`R2-M1`). | **PARTIAL** |
| **`R1-M7`** | `MED` | `decide_count`, `decide_plus_kernel_count`, and `plain_decide_count` accurately separated across referee, orchestrator, tests, verdict JSON, and report. | **CLOSED** |
| **`R1-M8`** | `MED` | `noncomputable` aligned at `7/10`; `apery_spectrum_kb` cross-checks full `beta == l_vals` / `gamma == r_vals` across `114` triples; all `3` PREREG errata and complete-vs-bounded scopes documented. | **CLOSED** |
| **`R1-L1`** | `LOW` | `even_count = 58` computed dynamically (`s191_pure_q_oracles.py:879-882`). | **CLOSED** |
| **`R1-L2`** | `LOW` | `attacks_killed` (`34`), `oracle_modules_passed` (`9`), and `lambda2` (`17` from `LDL^T` + `cp_b`) derived dynamically. | **CLOSED** |
| **`R1-L3`** | `LOW` | `_to_exact_fraction()`, `_require_nonempty_int_matrix()`, empty/ragged/`bool`/`float`, and `m >= 2` guards verified in `test_s191_exact.py:96-136` (remaining internal helper edges logged as `R2-L3`). | **CLOSED** |
| **`R1-L4`** | `LOW` | Added `1`-edge `102v` test, LA edge tests, live-compiling `Nat.lt_succ_self` fixture, and exact `core_deterministic_payload_sha256` assertion in `test_s191_exact.py:80-137, 290-307`. | **CLOSED** |
| **`R1-L5`** | `LOW` | Relative paths in `S191_REPORT.md`, `7/8` manifest in `STAGE1_VERDICT.json`, and balanced `_iter_attr_escape_hits()` + standalone `extern` check (`spec_proof_referee.py:784, 819-839`). | **CLOSED** |

---

## 4. Adjudicated R2 Residual Findings (`HIGH=3, MED=5, LOW=5` — All Live-Verified)

### HIGH (`3`)

1. **`R2-H1` — Statement Comparison & Live Kernel Harness Erase String/Char Literals (`spec_proof_referee.py:479, 752, 1708-1718, 1804-1839`).** *(Reported by Muse; live-verified)*
   - *Mechanism:* `_strip_lean4_projection()` replaces plain string literals, raw strings (`r#"..."#`), and char literals with whitespace, and `verify_spec_proof_binding()` performs `SPEC_PREFIX_DRIFT`, `SPEC_PROP_DRIFT`, and `THEOREM_STATEMENT_MISMATCH` checks exclusively on those stripped texts. In static/`Mathlib` mode (`non_init_imports` present or `run_live_lean=False`), any difference inside string/char literals in `#check` or `theorem result` vanishes. Furthermore, under `run_live_lean=True` on `Init` solves containing string literals, `verify_with_lean4_kernel()` builds `example : ({spec_prop_raw}) := @{main_theorem_name}` from `spec_clean`, injecting spaces where the string literal stood and causing a false compile error.
   - *Live-Verified Triggers:*
     - Static/`Mathlib`: `Spec.lean` with `#check (show Prop from decode "hard_target" = 4)` paired with `Proof.lean` proving `theorem result : decode "easy" = 4 := rfl` returns **`passed=True, findings=[]`**.
     - `Init` + `run_live_lean=True`: valid `Spec.lean` with `decode "hard_target" = 4` fails with `LEAN_KERNEL_COMPILE_FAIL` (`OfNat (String → Nat) 4`).
   - *Fix:* Compare a second literal-preserving tokenization (retaining canonical string/char/raw-string contents while stripping comments only) for Spec-prefix, theorem-signature, and `verify_with_lean4_kernel` proposition extraction.

2. **`R2-H2` — `open ... in` Modifier Bypass & `private theorem` Visibility (`spec_proof_referee.py:1448-1511`).** *(Independently discovered & reported by Muse; live-verified)*
   - *Mechanism:* `_scan_proof_scope_and_binding()` (`:1473`) raises `OPEN_IN_ON_THEOREM_FORBIDDEN` only when the token immediately after `in` is literally `theorem` or `lemma`. Because `:1490` later matches `theorem`/`lemma` regardless of preceding modifiers (`private`, `protected`, `noncomputable`), `open <Ns> in private theorem result : ...` bypasses `OPEN_IN_ON_THEOREM_FORBIDDEN` while altering name resolution inside `result`'s statement. In addition, `private theorem result` makes `result` unimportable by downstream Lean files (`import Proof`) yet passes both static and `run_live_lean=True` checks (`example : ... := @result` compiles inside the same file).
   - *Live-Verified Trigger:* `import Spec\nopen Nat in\nprivate theorem result : ∀ n : Nat, f n > n := fun n => Nat.lt_succ_self n` returns **`passed=True, findings=[]`** under `audit_solve_directory(..., run_live_lean=True)`.
   - *Fix:* Ban `open ... in` completely in `Proof.lean` (or skip attributes/modifiers after `in` before checking `theorem`/`lemma`/`def`), and forbid `private`/`protected` on `main_theorem_name`.

3. **`R2-H3` — Unaudited `Spec.lean` Directives (`notation`/`infix`/`instance`/`set_option`/Unscoped `open`) (`spec_proof_referee.py:761-799, 1784-1829`).** *(Reported by Muse; live-verified)*
   - *Mechanism:* `Spec.lean` is checked only by `scan_lean4_trust_surface()` (which bans `macro`/`syntax`/`elab` but permits `notation`, `infix`/`prefix`/`postfix`, `instance`, `set_option`, and unscoped `open`) and token-level `check_proposition_not_vacuous()`. In `inline_spec_prefix` mode, `Spec` lines precede `scan_start_offset` so `_scan_proof_scope_and_binding()` skips them; in `import Spec` mode, non-`scoped` `notation`/`instance` in `Spec.lean` export into `Proof.lean` while unscoped `open` in `Spec.lean` does not carry across `import Spec`.
   - *Live-Verified Triggers:* `Spec.lean` with `notation "hard_claim" => True\n#check (show Prop from hard_claim)` paired with `theorem result : hard_claim := trivial` returns **`passed=True, findings=[]`** under `run_live_lean=True` in both `import Spec` and `inline_spec_prefix` modes.
   - *Fix:* Apply `_FORBIDDEN_DIRECTIVES` and closed-scope rules to `Spec.lean` (or restrict `Spec.lean` strictly to `import`/`def`/`abbrev`/`structure`/`inductive`/`theorem check_*`/`#check (show Prop from ...)`).

### MED (`5`)

4. **`R2-M1` — Dotted `namespace A.B` Misresolution & `mutual ... end` Stack Pop (`spec_proof_referee.py:1408-1445, 1505, 1545`).** *(Independently discovered & reported by Muse; live-verified)*
   - *Mechanism:* `namespace` (`:1414`) and `end` (`:1433`) read only a single `IDENT` token (`A`), discarding `.B`. Consequently, `namespace A.B\ntheorem result ...\n#print axioms result\nend A.B` resolves to `A.result` instead of `A.B.result`, accepting wrong `main_theorem_name="A.result"` and rejecting valid `"A.B.result"` (`THEOREM_COUNT_INVALID`). Likewise, `mutual ... end` is untracked, so `end` pops an enclosing `namespace`/`section` (`UNBALANCED_END_SCOPE` even on valid Lean `4.36.0` `namespace Foo\nmutual\ndef g : Nat := 1\nend\n...\nend Foo`).
   - *Fix:* Parse full dotted namespace/end identifiers and track `mutual ... end` frames on `scope_stack`.

5. **`R2-M2` — Unhandled `throwErrorAt` / `logInfoAt` Interpolation Macros Under `import Lean`/`Mathlib` (`spec_proof_referee.py:68-79, 466-477, 698-726`).** *(Reported by Muse; refined by live `Lean 4.36.0`)*
   - *Mechanism:* `_strip_lean4_projection()` enumerates only `s!`, `f!`, `m!`, `v!`, `println!`, `report*Issue!`, `dbg_trace`, `throwError`, `logInfo`, `logError`, `logWarning`, and `trace`/`trace_goal`. Unqualified `throwErrorAt` / `logInfoAt` (and `logErrorAt` / `logWarningAt`) under `import Lean` (`open Lean Elab Command`) fall through to plain-string stripping, hiding `{...}`. *(Adjudication note: live `Lean 4.36.0` proved `muse`'s `panic! "{(sorry : Nat)}"` PoC false — `panic!` takes a plain `String`, `sorryAx=False` — whereas `throwErrorAt stx "{(sorry : Nat)}"` compiles with `rc=0`, emits `sorryAx`, and yields `[]` from `scan_lean4_trust_surface`.)*
   - *Fix:* Add `*At` diagnostic/error interpolation keywords (and scan braces on unrecognized `<ident>!"..."` / `<ident> "..."` diagnostic forms conservatively when brace-balanced).

6. **`R2-M3` — Legacy Mode Skips Vacuity Check on Decorated/Qualified Theorems (`spec_proof_referee.py:1676-1691`).** *(Reported by Muse; live-verified)*
   - *Mechanism:* `_audit_legacy_no_spec_theorem()` runs `check_proposition_not_vacuous()` only when a line-initial regex without `@[...]` or `noncomputable` matches `len(matches) == 1`. Decorated (`@[simp]`), `noncomputable`, or qualified theorems produce `0` matches and skip vacuity entirely.
   - *Live-Verified Trigger:* `@[simp] theorem result (h : False) : True := trivial` (no `Spec.lean`, `require_spec_split=False, require_blind_referee=False`) returns **`passed=True`**.
   - *Fix:* Reuse token-level theorem locating in legacy mode and fail closed when `main_theorem_name` cannot be uniquely resolved.

7. **`R2-M4` — Blind-Referee Table Skips Unvalidated Separator Line & Bypasses Model Check on Leading `PASS` (`spec_proof_referee.py:1875-1901, 1971-1991`).** *(Reported by Muse; live-verified)*
   - *Mechanism:* Table extraction slices `lines[hdr_idx + 2 :]` without verifying `lines[hdr_idx + 1]` is a Markdown separator row (`| --- | ...`), and `_validate_referee_verdict_cell()` skips `referee_model` matching and ignores trailing segments whenever `segs[0].upper() == "PASS"`.
   - *Live-Verified Trigger:* Omitting the `| --- |` separator, placing a `FAIL · rejected` row on `hdr_idx + 1`, and placing `PASS · wrong-model · REJECT` on `hdr_idx + 2` returns **`passed=True, findings=[]`**.
   - *Fix:* Validate the `| --- |` separator line, enforce exact `<referee_model> · PASS · <rationale>` (or unambiguous single-token `PASS` without contradictory segments), and always verify `referee_model`.

8. **`R2-M5` — `verify_with_lean4_kernel` Ignores `meta.json["axioms"]` & Uses Raw Regex + Stripped `spec_clean` (`spec_proof_referee.py:1707-1748`).** *(Reported by both Muse & Vibe; live-verified)*
   - *Mechanism:* (a) `verify_with_lean4_kernel()` checks `#print axioms` stdout only for `("sorryAx", "ofReduceBool", "ofReduceNat", "trustCompiler", "_native.")` without comparing printed axioms against `meta.json["axioms"]`. (b) `re.sub(r"#check\s*\(\s*show\s+Prop\s+from[\s\S]*\)\s*$", "", spec_text)` operates on raw `spec_text`. (c) `spec_prop_raw` comes from `spec_clean` (overlapping `R2-H1`).
   - *Live-Verified Trigger:* `meta.json` declaring `"axioms": []` alongside a proof using `Classical.em` (`Classical.choice`) returns **`passed=True, findings=[]`** under `run_live_lean=True`.
   - *Fix:* Parse full `#print axioms` brackets and validate against `meta.json["axioms"]` (when present), and use literal-preserving spans to strip `#check` and build the `example` harness.

### LOW (`5`)

9. **`R2-L1` — Relative Paths Bypass Pre-CWD Ancestor Symlink Checks (`spec_proof_referee.py:219-225`).** *(Reported by Muse; live-verified)*
   - `open_dir_nofollow(Path("solve"))` starts at `os.open(".", dir_flags)`, skipping symlink checks on ancestors of CWD (verified live inside a symlinked CWD). *Fix:* Compute an absolute lexical path (normalizing `.` without following symlinks) and walk from `/`.
10. **`R2-L2` — Dead Duplicate `lean` Invocation in Live Interpolation Test (`s191_verify_all.py:445-451`).** *(Reported by Muse)*
    - `run_referee_adversarial_suite(run_live_lean=True)` runs `lean leak_check.lean` before writing `leak_check.lean` at `:453`, discarding its output before running it cleanly at `:454-460`. *Fix:* Remove the dead first `subprocess.run` call.
11. **`R2-L3` — Remaining Internal Pure-$\mathbb{Q}$ Helper Input-Validation Edges (`s191_pure_q_oracles.py:449, 929, 948`).** *(Reported by Muse; live-verified)*
    - `ryser_permanent_mod([], 5)` returns `0` without matrix/modulus guards, `pisano_b_minus1_zeros(True, 2)` accepts `bool` `a`, and `eventual_pisano_zero_count(0, -2, -5)` returns `0` on negative modulus. *Fix:* Apply `_require_nonempty_int_matrix` and strict `int` (`not bool`) + `m >= 2` / `m >= 1` guards consistently.
12. **`R2-L4` — Deterministic Hash Naming Scope & Lean-Gated Test Assertion (`s191_verify_all.py:626, 638, 652`, `test_s191_exact.py:302-310`).** *(Reported by Muse)*
    - `core_deterministic_payload_sha256` hashes pre-`upstream`/`prereg_errata` payload and `deterministic_payload_sha256` omits `artifact_sha256s`; `test_s191_exact.py:303` only asserts `STAGE1_VERDICT.json` parity when `lean` is present. *Fix:* Document/align naming and also assert `--live-lean=False` deterministic fields unconditionally.
13. **`R2-L5` — Greek Uppercase Confusable Coverage & Cross-File `_main` (`spec_proof_referee.py:412, 2170`, `s191_verify_all.py:643`).** *(Reported by Vibe; AST-verified)*
    - `check_lean4_unicode_hygiene()` screens Cyrillic/Cherokee/Armenian (`0` hits) while Greek identifiers (`α, β` idiomatic; uppercase Latin-confusables `Α` U+0391 etc.) are unscreened; cross-file AST scan shows `_main` in both `s191_verify_all.py` and `spec_proof_referee.py` (`0` intra-file duplicates, `0` non-`_main` duplicates).

---

## 5. Checklist Verification Summary

1. **Pure-$\mathbb{Q}$ Oracles & Lean Companion (`KG-S191-1` / `KG-S191-3`):** **Sound & verified.** All `10` solves, unrestricted `4,249,575`-tuple $P_4$-blowup search, `SOP-16` / `Law 5` programmatic checks, `12/12` `Lean 4.36.0` companion theorems, `3x -I` `7/7` tests, and `aletheia audit-check` pass cleanly (`R2-L3` is minor internal helper polish only).
2. **`Spec`/`Proof` Anti-Gaming Referee (`KG-S191-2`):** `12/16` R1 items closed and `34/34` suite attacks killed, **but `NEEDS-FIX` (`3H/5M/5L`)** due to `R2-H1` (literal erasure), `R2-H2` (`open ... in private theorem`), `R2-H3` (`Spec`-side `notation`/`open`/`instance`/`set_option`), `R2-M1..M5`, and `R2-L1..L2, L4..L5`; hold `Foundation-0/aletheia` / `formal-claims-audit` PR transfer until R3 closes `R2-H1..H3` and `R2-M1..M5`.
3. **Post-Audit Hygiene:** `$HOME/.cache/aletheia-snaps/s191_audit/` removed (`SNAP_DELETED=1`), target directory verified bit-identical to pre-audit manifest (`0` `__pycache__`, `0` edits), `0` GPU/PyTorch/Claude invocations.
