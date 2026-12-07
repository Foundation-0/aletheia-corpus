# SOP-17 / SOP-11 R6 Final External Closure Audit Report — Track S191 (`LuminaBench/solved-conjectures` Exact Oracles & `Spec`/`Proof` Referee)

- **Audit Target:** `$HOME/Projects/expedition/track-s191-luminabench-exact/` (`EXP-Q85e` + `EXP-Q85c`, `8` files, `9,420` lines; `LuminaBenchPureInitCompanion.lean` `977d4bf6cf019d79b9ed252c2126c0c5986625bb01be8b7298991eb6309260a9`, `PREREG_W22_S191_LUMINABENCH.json` `f9ca737d3b6f3f0e5f91e323004c578a58e689bbb827f686c70d1d580eb5becb`, `s191_pure_q_oracles.py` `a209cab46affb986c410a042304d84e002ebb31c7df2c32327a31e6af3b5e44c`, `S191_REPORT.md` `ab4cd1108e396344de55c8d4015b81b4f0e9893ad8776af55b8760c79c8e8a0a`, `s191_verify_all.py` `d3973b809303b2711c70b946fc040ec35d218f8e04ed5a7feb86a5d323dccf0b`, `spec_proof_referee.py` `b6210414b4d1c614ff10dbe7529d21f1eb4cad5467ce98e5ba78af2ba820bd10`, `STAGE1_VERDICT.json` `2596d61cec8db113d74c813bf0352d5eefc8dcb98d880f54d4fa7c6cb1ebb106`, `test_s191_exact.py` `58911a2c5bc2bb7db9f891d2c33d7e4418711d932410ec36274a84f0e299cd47`)
- **Prior R5 Baseline:** `AUDIT-S191-LUMINABENCH-R5.md` (`001f085e31daa4c0095a6686a2636f2cc833b367cf35431b8f1ff86fba7d9621` — `NEEDS-FIX | HIGH=0, MED=2, LOW=0`)
- **Date:** `2026-11-28` (`20:34Z`–`20:46Z`)
- **Execution Constraint:** Strictly CPU-only read-only final closure audit (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `0` GPU/PyTorch/HF loads, `0` Claude models/CLIs, `track-s190`/`track-s192`/`track-s193`/`track-s194`/`track-s195`/`track-s196` and `epistemic_rag.sqlite` untouched, target directory bit-identical **`TARGET_PARITY_OK=1`**)
- **Joint Adjudicated R6 Disposition:** **`NEEDS-FIX | HIGH=0, MED=4, LOW=3`** (`2/2` R5 enumerated attack sets [`13` `R5-M1` + `9` `R5-M2` + `9` R6 wrapper-ban PoCs] **`CLOSED`** with `0` regressions across `R2`–`R5`, `121/121` adversarial attacks killed, `test_s191_exact.py` `11/11 OK` `3x -I`; however, `4` residual `MED` bypasses [`R6-M1`: `letI`/`haveI` local-instance wrappers; `R6-M2`: nested universe ascriptions `(False : (Prop : Type 0))` / `(True : (Prop : Type 0))` + `_root_.False`/`_root_.True`; `R6-M3`: expression-level `open ... in` at depth `>= 1` or legacy mode; `R6-M4`: conjunctive absurd premises `((False : Prop) ∧ 0 = 0)`] and `3` `LOW` defects [`R6-L1`: false positives on `∀ ... (h : ... := by decide)` auto-params & `⟨..., by decide⟩` constructors; `R6-L2`: `49`-hex truncated SHA-256 at `S191_REPORT.md:134`; `R6-L3`: constant beta/match/if reductions in `Prop` position] were all live-verified in `Lean 4.36.0` with `0` warnings and `0` axioms; **`SNAP_DELETED=1`**)
  - **PR Readiness Verdict:**
    - **`Foundation-0/math0` (`s191_pure_q_oracles.py` + `LuminaBenchPureInitCompanion.lean`):** **`READY` / `CLEAN`** (`0` defects across R3–R6; `9/9` pure-$\mathbb{Z}/\mathbb{Q}$ oracle modules + R5 controls `PASS`; `12/12` `Lean 4.36.0` pure-`Init` companion theorems compile with `0` warnings, `11` zero-axiom + `1` `[propext]`).
    - **`Foundation-0/aletheia` & `Foundation-0/formal-claims-audit` (`spec_proof_referee.py`):** **HOLD PR merge for surgical R7 closure patch (`R6-M1`–`R6-M4`, `R6-L1`–`R6-L2`).** Unified `_normalize_prop_expr()` + `_find_forbidden_signature_wrapper()` close all `31` R5/R6 enumerated forms cleanly, leaving only `letI`/`haveI`, `(Prop : Type 0)`/`_root_.`, term `open ... in`, `∧` conjunct recursion, and `by decide` binder/constructor syntax edge cases.
  - **Muse (`muse 1.4.25-R9361.1` / `muse-wonder-full-1.0`):** `NEEDS-FIX | HIGH=0, MED=2, LOW=2` *(identified `fun`/`match`/`if` beta-reductions `R6-M1` [adjudicated `LOW` as `R6-L3`], conjunctive `False` premises `R6-M2` [confirmed `MED` `R6-M4`], strict `:= by decide` auto-param false positive `R6-L1` [confirmed `LOW` + extended with `⟨..., by decide⟩`], and `S191_REPORT.md:134` truncated SHA-256 `R6-L2` [confirmed `LOW`, `49` hex chars])*
  - **Vibe (`vibe 3.1.4` / `mistral-large-4-0`):** `NEEDS-FIX | HIGH=0, MED=1, LOW=1` *(identified `letI`/`haveI` local-instance bypass `MED-1` [confirmed `MED` `R6-M1`]; `LOW-1` untyped `(h := by decide)` refuted as invalid Lean 4 and valid typed legacy `(n : Nat) (_h : 2 ≤ n := by decide)` confirmed passing)*

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17` / `SOP-20`)

Both non-Claude external audits received clean blind prompts (`BLIND_PROMPT_OK=1`: `0` hits across model, vendor, tier, CLI, and host-username/path patterns via `rg -in`) with a full `wc -l`/`rg -n` section map over one read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/s191_audit/r6/` containing all `8` target files (`SNAPSHOT_MANIFEST_SHA256=645b775b5ab90d591a95605943d2b7e00a879ec8ce466d48dcb06bac88df7b3d`). Immediately after deterministic verification, live `Lean 4.36.0` probes, and target parity checks, `$HOME/.cache/aletheia-snaps/s191_audit/` was unlocked and deleted (`chmod -R u+w` + `rm -rf`; **`SNAP_DELETED=1`**), and `sha256sum` comparison confirmed `$HOME/Projects/expedition/track-s191-luminabench-exact/` remained bit-identical (**`TARGET_PARITY_OK=1`**, `0` `__pycache__`).

| CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`8` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 360 muse exec --model muse-wonder-full-1.0 --prompt-file <META>/r6_prompt_muse.txt --workspace $HOME/.cache/aletheia-snaps/s191_audit/r6 --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `645b775b5ab90d591a95605943d2b7e00a879ec8ce466d48dcb06bac88df7b3d` | `RC=0` (`6` model calls, `0` cancelled/failed; `11` `tool:read_file` + `6` `tool:search`, `17/17` ok, `0` delegation; `389,035` in / `311,736` cached / `9,376` out / `6,292` reasoning tok; `673,537 B` JSONL, `370 B` stderr) | **`NEEDS-FIX \| HIGH=0, MED=2, LOW=2`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 360 $HOME/.local/bin/vibe --model mistral-large-4-0 --workdir $HOME/.cache/aletheia-snaps/s191_audit/r6 --prompt-file <META>/r6_prompt_vibe.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `645b775b5ab90d591a95605943d2b7e00a879ec8ce466d48dcb06bac88df7b3d` | `RC=0` (`3,518 B` stdout, `180 B` stderr; parallel `read_file`-only) | **`NEEDS-FIX \| HIGH=0, MED=1, LOW=1`** |

---

## 2. Deterministic CPU, Lean, & Parity Verification Observed Results (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch)

1. **`test_s191_exact.py` (`3x -I` Parity: `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`3/3 PASS`** (`Ran 11 tests in 57.483s / 67.850s / 63.226s`, `OK`; normalized stdout SHA-256 via `sed -E 's/Ran ([0-9]+) tests in [0-9.]+s/Ran \1 tests in <TIME>/'`: **`7efa973d23ba8b42702bf019b25fbca16e8853240af3b3673b01539375ed69cb`** across all `3` runs; raw SHAs `757fee0a25dbce4875a6744e3d0ee420c46ee141c8b4fc301f33bd5fb894b890`, `9e54d8f5b9b59389ed22c178029bb69387c0ac81b34ce23e7db9efc0f709c599`, `5b350468cc444589b32d4e69febeaacc78c6d5e84338cdc31a943af8ce0bdac1`).
2. **`s191_verify_all.py` (`3x -I` Parity):**
   - `--json`: **`3/3` bit-identical `PASS`** (`RC=0`, `0 B` stderr, `22,328 B`, `120` non-live attacks killed, stdout SHA-256 **`4da5ff8d496eacff04838af6f3404e7dda2bc25030045574358aaef23aa46dbc`**).
   - `--json --live-lean`: **`3/3` bit-identical `PASS`** (`RC=0`, `0 B` stderr, `22,944 B`, **`121/121`** attacks killed, stdout SHA-256 **`ee8e5076f5c91e3bc712aef33acf68bacbe2cd14a57f9adc1a25747aec8508bf`**, `core_deterministic_payload_sha256` **`27638f3b0a61de1cbd3fb955e67ab183aa442ae0dddfc99f75dba3526530bec0`**).
   - Live `--json --live-lean` output matches `STAGE1_VERDICT.json` (`2596d61c...`) identically across `core_deterministic_payload_sha256` (`27638f3b...`), `KG-S191-1`, `KG-S191-2`, `KG-S191-3`, and `prereg_errata`. Independent recomputation over `STAGE1_VERDICT.json` matches `core_deterministic_payload_sha256` (`27638f3b...`), `deterministic_payload_sha256` (`2dffb5964d984c62cbbc63f75bdc542566d455c1e31f79a46c85046d398c07c5`), and all `7/7` non-self digests in `artifact_sha256s` (note: `S191_REPORT.md:134` truncates `test_s191_exact.py`'s SHA-256 to `49` hex digits, logged as `R6-L2`).
3. **Live `Lean 4.36.0` Compilation (`LuminaBenchPureInitCompanion.lean`):**
   - `lean LuminaBenchPureInitCompanion.lean` exited `0` (`915 B` stdout, `0 B` stderr, `0` warnings) printing all **`12/12`** `#print axioms` lines (`11` zero-axiom + `1` `[propext]` on `LuminaBenchPureInit.pisano_zero_two_odd_part_obstruction`).
4. **Aletheia `audit-check` & Independent AST Hygiene:**
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s191-luminabench-exact --scripts test_s191_exact.py s191_verify_all.py --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors`: **`PASS`** (`RC=0`, `files_scanned=8`, `py_files_scanned=4`, `json_files_scanned=2`, `r4_scripts_checked=2`, `r4_scripts_passed=2`, `lean_files_checked=1`, `lean_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `symlink_count=0`, `path_findings_count=0`).
   - Independent AST walk over all `4` `.py` files: `AST_FLOATS=[]`, `AST_BARE_ASSERTS=[]`, `AST_INTRA_DUPS={}`, `AST_CROSS_DUPS={}`.

---

## 3. R5 -> R6 Closure Table (`31` Enumerated R5/R6 Forms Verified; Zero Prior Regressions)

| Target ID | Source / Sev | R6 Verification Summary (Verified Statically + Live in `Lean 4.36.0`) | R6 Status |
|---|---|---|---|
| **`R5-M1` (enumerated)** | R5 `MED` | Added `_normalize_prop_expr()` (`spec_proof_referee.py:1860-1906`), `_is_universe_type_expr()` (`:1811-1816`), `_strip_trailing_universe_ascription()` (`:1819-1844`), `_peel_show_from_expr()` (`:1846-1857`), and fixed `_unwrap_named_pi_or_ascription()` (`:1959-1985`). Kills all `13/13` enumerated `(False : Prop)` / `(False : Sort 0)` / `(Empty : Type)` / `((False : Prop)) →` / `(show Prop from ...)` strict and legacy triggers (`test_s191_exact.py:804-816`), while keeping `(P : Prop) → P → P` passing. *(Residual gaps `(False : (Prop : Type 0))`, `_root_.False`/`True`, and `(False : Prop) ∧ 0 = 0` logged as `R6-M2` & `R6-M4`.)* | **CLOSED for enumerated forms** *(class bypasses `R6-M2`, `R6-M4` remain)* |
| **`R5-M2` (enumerated)** | R5 `MED` | Wired `_normalize_prop_expr()` before `norm != "True"` (`:2133-2135`), inside `_check_single_premise_vacuous()` (`:1617`), and across `_extract_forall_and_arrow_premises()` (`:2074, :2094, :2098, :2109`), plus added `_find_forbidden_signature_wrapper()` (`:1937-1956`, `SIGNATURE_LOCAL_WRAPPER_FORBIDDEN`) preserving subterm `(by decide)` witnesses. Kills all `9/9` enumerated `let`/`have`/`suffices` binder/pre-`True` PoCs plus `9/9` R6 wrapper-ban PoCs (`test_s191_exact.py:817-836`) and passes `pickTwo 5 (by decide) = 5`. *(Residual gaps `letI`/`haveI`, term `open ... in`, and `(by decide)` auto-param/constructor FPs logged as `R6-M1`, `R6-M3`, `R6-L1`.)* | **CLOSED for enumerated forms** *(class bypasses `R6-M1`, `R6-M3` remain)* |
| **Prior R2–R4 & `#4847`** | R2–R4 | Zero regressions across all `R4-M1`, `R4-M2`, `R3-M1`, `R3-L1..L3`, `R2-H1..H3`, `R2-M1..M5`, `R2-L1..L5`, and `#4847` controls (`121/121` attacks killed under `--live-lean`; `test_s191_exact.py` `11/11 OK`). | **CLOSED (`0` regressions)** |

---

## 4. Adjudicated R6 Residual Findings (`HIGH=0, MED=4, LOW=3` — All Live-Verified in `Lean 4.36.0`)

### HIGH (`0`)
- None.

### MED (`4`)

1. **`R6-M1` — `letI` / `haveI` Core `Init` Local-Instance Bindings Bypass `_peel_one_local_binding()` & `_FORBIDDEN_SIG_WRAPPER_WORDS` (`spec_proof_referee.py:1808, 2009, 2021, 2032-2055, 2640`).** *(Reported by Vibe as `MED-1`; live-verified in `Lean 4.36.0`)*
   - *Mechanism:* Lean 4's core `Init` defines `letI` and `haveI` local-instance bindings alongside `let` and `have`. `_FORBIDDEN_SIG_WRAPPER_WORDS` (`:1808`) lists only `{"let", "have", "suffices", "by", "show"}`, `_peel_one_local_binding()` (`:2040`) matches only `("let", "have")` / `"suffices"`, and `pending_let_assign` (`:2640`) skips only `("let", "have")`. Thus parenthesized or binder-embedded `letI`/`haveI` bindings are never peeled and never raise `SIGNATURE_LOCAL_WRAPPER_FORBIDDEN`.
   - *Live-Verified Triggers (`Lean 4.36.0`, `import Init`, `rc=0`, `0` warnings, `0` axioms; `stat=True`, `live=True`):*
     - Strict `import Spec`: `(letI _ := 1; True) := trivial`, `(haveI _ : True := trivial; True) := trivial`, `∀ (_ : (letI _ := 1; False)), 1 = 2 := fun h => False.elim h`, `∀ (_ : (haveI _ : True := trivial; False)), 1 = 2 := fun h => False.elim h`
     - Legacy: `theorem result (h : (letI _ := 1; False)) : 1 = 2 := False.elim h`
   - *Fix:* Add `"letI"` and `"haveI"` to `_FORBIDDEN_SIG_WRAPPER_WORDS` (`:1808`), `_peel_one_local_binding()` (`:2040`), `_split_local_binding_body()` (`:2009, :2021`), `_INCOMPLETE_RHS_END_WORDS` (`:1714`), and `pending_let_assign` (`:2640`).

2. **`R6-M2` — Nested Universe Ascriptions `(P : (Prop : Type 0))` Bypass `_is_universe_type_expr()` & `_unwrap_named_pi_or_ascription()`, Plus `_root_.False` / `_root_.True` Bypass Atom Checks (`spec_proof_referee.py:1622, 1811-1816, 1840, 1980-1984, 2135`).** *(Discovered by council audit; live-verified in `Lean 4.36.0`)*
   - *Mechanism:*
     - `_is_universe_type_expr(rhs_txt)` (`:1811-1816`) checks `_normalize_lean_tokens(_strip_outer_parens(rhs_txt))` directly against `"Prop"`, `"Type"`, `"Type *"`, `Sort ...`, `Type ...` without normalizing `rhs_txt` via `_normalize_prop_expr()` first. Because `(Prop : Type 0)` is a valid Lean 4 type expression for `Prop`, `_is_universe_type_expr("(Prop : Type 0)")` returns `False`, causing `_strip_trailing_universe_ascription()` (`:1840`) and `_unwrap_named_pi_or_ascription()` (`:1980`) to leave `(False : (Prop : Type 0))` and `(True : (Prop : Type 0))` unstripped.
     - Atom comparisons at `:1622`, `:1807`, and `:2135` do not strip `_root_.` prefixes, allowing `_root_.False` and `_root_.True` to evade vacuity and bare-`True` checks.
   - *Live-Verified Triggers (`Lean 4.36.0`, `rc=0`, `0` warnings, `0` axioms; `stat=True`, `live=True`):*
     - Strict `import Spec`: `((False : (Prop : Type 0))) → 1 = 2 := fun h => False.elim h`, `∀ _ : (False : (Prop : Type 0)), 1 = 2 := fun h => False.elim h`, `(True : (Prop : Type 0)) := trivial`, `(_root_.False) → 1 = 2 := fun h => False.elim h`, `_root_.True := trivial`
     - Legacy: `theorem result (h : (False : (Prop : Type 0))) : 1 = 2 := False.elim h`
   - *Fix:* Normalize `rhs_txt` with `_normalize_prop_expr(rhs_txt, strip_binder_delims=False)[0]` inside `_is_universe_type_expr()`, and strip `_root_.` prefixes in `_normalize_prop_expr()` / atom checks.

3. **`R6-M3` — Expression-Level `open ... in` Evades Depth-0 `OPEN_IN_ON_THEOREM_FORBIDDEN`, Legacy Scanning, & `_normalize_prop_expr()` (`spec_proof_referee.py:1808, 1860-1906, 2291, 2361-2409`).** *(Discovered by council audit; live-verified in `Lean 4.36.0`)*
   - *Mechanism:* `_scan_lean_scope_and_directives()` (`:2291, :2361-2409`) enforces `OPEN_IN_ON_THEOREM_FORBIDDEN` only when `not any(scope_counts)` (delimiter depth `0`) and `is_strict=True`. Placing `open Nat in ...` inside parentheses puts it at depth `1`, bypassing `OPEN_IN_ON_THEOREM_FORBIDDEN` in strict `Spec.lean`/`Proof.lean` (while legacy mode skips `open ... in` even at depth `0`), and `_normalize_prop_expr()` never peels `open ... in`.
   - *Live-Verified Triggers (`Lean 4.36.0`, `rc=0`, `0` warnings, `0` axioms; `stat=True`, `live=True`):*
     - Strict `import Spec`: `(open Nat in False) → 1 = 2 := fun h => False.elim h`, `(open Nat in True) := trivial`
     - Legacy: `open Nat in False → 1 = 2 := fun h => False.elim h`
   - *Fix:* Peel `open <ident>+ in <expr>` inside `_normalize_prop_expr()` (and reject or normalize expression-level `open ... in` in signatures across all delimiter depths).

4. **`R6-M4` — Conjunctive Premises Containing an Absurd Conjunct (`(False : Prop) ∧ 0 = 0`, `False ∧ 0 = 0`) Evade `_check_single_premise_vacuous()` (`spec_proof_referee.py:1659-1667`).** *(Reported by Muse as `R6-M2`; live-verified in `Lean 4.36.0`)*
   - *Mechanism:* `_check_single_premise_vacuous()` (`:1659-1667`) splits `norm` on `∧` solely to test `P ∧ ¬P` / `¬P ∧ P`, never recursively calling `_check_single_premise_vacuous()` on the conjuncts (and never handling ASCII `/\` or prefix `And`). Thus an absurd conjunct paired with any consistent conjunct bypasses `VACUOUS_HYPOTHESIS`.
   - *Live-Verified Triggers (`Lean 4.36.0`, `rc=0`, `0` warnings, `0` axioms; `stat=True`, `live=True`):*
     - Strict `import Spec`: `((False : Prop) ∧ 0 = 0) → 1 = 2 := fun h => False.elim h.1`, `(False ∧ 0 = 0) → 1 = 2 := fun h => False.elim h.1`, `∀ _ : ((False : Prop) ∧ 0 = 0), 1 = 2 := fun h => False.elim h.1`
     - Legacy: `theorem result (h : ((False : Prop) ∧ 0 = 0)) : 1 = 2 := False.elim h.1`
   - *Fix:* Split top-level depth-0 `∧` / `/\` conjunctions in `_check_single_premise_vacuous()` and recursively validate every conjunct.

### LOW (`3`)

1. **`R6-L1` — False Positives on Valid Auto-Parameter `∀ (... := by decide)` Binders & Anonymous Constructor `⟨..., by decide⟩` Witnesses (`spec_proof_referee.py:1908-1927, 1953`).** *(Reported by Muse as `R6-L1`, extended by council probe; live-verified in `Lean 4.36.0`)*
   - `_is_bare_paren_by_decide()` (`:1908-1927`) requires `(` immediately before `by`, rejecting valid auto-parameters `theorem result : ∀ (n : Nat) (_h : 2 ≤ n := by decide), n = n := fun _ _ => rfl` (`lean=True`, `0` warnings) and anonymous constructor arguments `theorem result : pickPair ⟨5, by decide⟩ = 5 := rfl` (`lean=True`, `0` warnings) with `SIGNATURE_LOCAL_WRAPPER_FORBIDDEN`. *(Note: Vibe's `LOW-1` untyped `(h := by decide)` failed `Lean 4.36.0` compilation `rc=1`, and valid typed legacy `(n : Nat) (_h : 2 ≤ n := by decide)` already passes `stat=True`, `live=True`.)*

2. **`R6-L2` — Truncated `49`-Hex-Digit SHA-256 for `test_s191_exact.py` at `S191_REPORT.md:134`.** *(Reported by Muse as `R6-L2`; confirmed on disk)*
   - `S191_REPORT.md:134` records `` `58911a2c5bc2bb7db9f891d932410ec36274a84f0e299cd47` `` (`49` hex chars, missing middle `15` hex chars `2c33d7e4418711d`), whereas disk and `STAGE1_VERDICT.json:9` match `58911a2c5bc2bb7db9f891d2c33d7e4418711d932410ec36274a84f0e299cd47` (`64` hex chars).

3. **`R6-L3` — Constant Beta-Redex / `match` / `if` Reductions in `Prop` Position (`spec_proof_referee.py:1616, 2128-2135`).** *(Reported by Muse as `R6-M1`, adjudicated `LOW`; live-verified in `Lean 4.36.0`)*
   - `((fun _ : Nat => False) 0) → 1 = 2`, `(match true with | true => False | false => True) → 1 = 2`, `(if true then False else True) → 1 = 2`, and `((fun _ : Nat => True) 0)` compile with `0` warnings and pass `audit_solve_directory`. Adjudicated `LOW` (rather than `MED`) because `fun`/`match`/`if` are legitimate mathematical syntax that cannot be banned via `_FORBIDDEN_SIG_WRAPPER_WORDS` and fall within the documented syntactic-vs-semantic boundary (`:2128-2131`) backed by Blind Referee `Spec.lean` review; optionally normalize literal `if true/false` and constant beta-redexes `(fun _ => body) arg`.

---

## 5. Post-Audit Hygiene Summary

1. `$HOME/.cache/aletheia-snaps/s191_audit/` unlocked and deleted (**`SNAP_DELETED=1`**).
2. `$HOME/Projects/expedition/track-s191-luminabench-exact/` verified bit-identical to pre-audit manifest (`645b775b5ab90d591a95605943d2b7e00a879ec8ce466d48dcb06bac88df7b3d`, **`TARGET_PARITY_OK=1`**, `0` `__pycache__`, `0` edits).
3. Zero GPU, zero PyTorch/HF loads, zero Claude invocations, and `track-s190` / `track-s192` / `track-s193` / `track-s194` / `track-s195` / `track-s196` / `epistemic_rag.sqlite` untouched.
