# SOP-17 / SOP-11 R5 Final External Closure Audit Report — Track S191 (`LuminaBench/solved-conjectures` Exact Oracles & `Spec`/`Proof` Referee)

- **Audit Target:** `$HOME/Projects/expedition/track-s191-luminabench-exact/` (`EXP-Q85e` + `EXP-Q85c`, `8` files, `8,637` lines; `LuminaBenchPureInitCompanion.lean` `977d4bf6cf019d79b9ed252c2126c0c5986625bb01be8b7298991eb6309260a9`, `PREREG_W22_S191_LUMINABENCH.json` `f9ca737d3b6f3f0e5f91e323004c578a58e689bbb827f686c70d1d580eb5becb`, `s191_pure_q_oracles.py` `4edab69380159e82789a72a45192ae9f48ae72b6c276a4c7506f3fd64561ea81`, `S191_REPORT.md` `7bac5ccbbcc8ec1f7c1a914a369afae1461a9cb58a9883dcd1aadab45240d944`, `s191_verify_all.py` `4846a0fa9ffdd4e3a5fd7b11d13a0acbbd4661379ef2f1d61e3044904c2829eb`, `spec_proof_referee.py` `2ecba913eaac063e970cc0ecce3f1380ccb9bde6989cbb92466bad4968657390`, `STAGE1_VERDICT.json` `275d47db624c167fafcd630d7c92f38dee54f1a70bba1e005e6fce8cb01ba114`, `test_s191_exact.py` `79fd58f6d17e35b304ea66a068b7131c8f5df96a0312821c63779aa5fd8a4d7c`)
- **Prior R4 Baseline:** `AUDIT-S191-LUMINABENCH-R4.md` (`ce95ad56f7ca0d106068b6febf7375c8567bfe6e097c809dc49d5ad793594454` — `NEEDS-FIX | HIGH=0, MED=2, LOW=0`)
- **Date:** `2026-11-28` (`19:59Z`–`20:07Z`)
- **Execution Constraint:** Strictly CPU-only read-only final closure audit (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `0` GPU/PyTorch/HF loads, `0` Claude models/CLIs, `track-s190`/`track-s192`/`track-s193`/`track-s194` and `epistemic_rag.sqlite` untouched, target directory bit-identical **`TARGET_PARITY_OK=1`**)
- **Joint Adjudicated R5 Disposition:** **`NEEDS-FIX | HIGH=0, MED=2, LOW=0`** (`2/2` R4 enumerated surfaces [`R4-M1`, `R4-M2`] **`CLOSED`** with `0` regressions across `R3`/`R2`/`#4847`/`KG-S191-1..3`, `90/90` adversarial attacks killed; `2` residual `MED` vacuity-extractor bypasses `R5-M1` [type ascription `(P : Prop)` & `(show Prop from P)`] and `R5-M2` [`let`/`have`/`suffices` inside binder types & before `True`] discovered jointly and live-verified in `Lean 4.36.0` with `0` warnings and `0` axioms; **`SNAP_DELETED=1`**)
  - **PR Readiness Verdict:**
    - **`Foundation-0/math0` (`s191_pure_q_oracles.py` + `LuminaBenchPureInitCompanion.lean`):** **`READY` for PR transfer.** (`0` defects across R3–R5; `9/9` pure-$\mathbb{Z}/\mathbb{Q}$ oracle modules + R5 controls `PASS`; `12/12` `Lean 4.36.0` pure-`Init` companion theorems compile with `0` warnings, `11` zero-axiom + `1` `[propext]`.)
    - **`Foundation-0/aletheia` & `Foundation-0/formal-claims-audit` (`spec_proof_referee.py`):** **HOLD PR merge for 1 tiny surgical patch (`R5-M1` + `R5-M2`).** Base `R4-M1` (unbracketed `∀`/`forall` & named-Pi arrows) and `R4-M2` (`;` / newline `let`/`have`/`suffices` prefixes & local type annotations) and all `90/90` prior attacks pass; only `(P : Prop)` ascriptions / `(show Prop from P)` wrappers (`R5-M1`) and `let`/`have`/`suffices` inside `∀`/pre-colon binder premises or wrapping `True` (`R5-M2`) remain unnormalized in `_check_single_premise_vacuous()` / `_unwrap_named_pi_or_ascription()` / `check_proposition_not_vacuous()`.
  - **Muse (`muse 1.4.25-R9361.1` / `muse-wonder-full-1.0`):** `NEEDS-FIX | HIGH=0, MED=2, LOW=0` *(discovered `(P : Prop)` ascription + `((False : Prop)) →` `"Prop"` precedence bug `R5-1` and binder-type `let`/`have` unpeeled `R5-2`; independent live `Lean 4.36.0` probing verified both cleanly and broadened them with `(show Prop from ...)` and `let`/`have`/`suffices ...; True`)*
  - **Vibe (`vibe 3.1.4` / `mistral-large-4-0`):** `PASS | HIGH=0, MED=0, LOW=0`

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17` / `SOP-20`)

Both non-Claude external audits received clean blind prompts (`BLIND_PROMPT_MUSE_OK=1`, `BLIND_PROMPT_VIBE_OK=1`: `0` hits across model, vendor, tier, CLI, and host-username/path patterns via `rg -in`) with a full `wc -l`/`rg -n` section map over one read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/s191_audit/r5/` containing all `8` target files (`SNAPSHOT_MANIFEST_SHA256=cf8fe37543885f38d24c692f0238f25ad52b131146a8c4a1cea1b4982351261a`). Immediately after deterministic verification, live `Lean 4.36.0` probes, and target parity checks, `$HOME/.cache/aletheia-snaps/s191_audit/` was unlocked and deleted (`chmod -R u+w` + `rm -rf`; **`SNAP_DELETED=1`**), and `sha256sum` comparison confirmed `$HOME/Projects/expedition/track-s191-luminabench-exact/` remained bit-identical (**`TARGET_PARITY_OK=1`**, `0` `__pycache__`).

| CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`8` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 360 muse exec --model muse-wonder-full-1.0 --prompt-file <SCRATCH>/r5_prompt_muse.txt --workspace $HOME/.cache/aletheia-snaps/s191_audit/r5 --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `cf8fe37543885f38d24c692f0238f25ad52b131146a8c4a1cea1b4982351261a` | `RC=0` (`6` model calls, `0` cancelled/failed; `10` `read_file` + `6` `search`, `16/16` success, `0` delegation; `338,863` in / `283,832` cached / `9,572` out / `4,821` reasoning tok; `690,107 B` JSONL, `370 B` stderr) | **`NEEDS-FIX \| HIGH=0, MED=2, LOW=0`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 360 $HOME/.local/bin/vibe --model mistral-large-4-0 --workdir $HOME/.cache/aletheia-snaps/s191_audit/r5 --prompt-file <SCRATCH>/r5_prompt_vibe.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `cf8fe37543885f38d24c692f0238f25ad52b131146a8c4a1cea1b4982351261a` | `RC=0` (`3,400 B` stdout, `180 B` stderr; parallel `read_file`-only) | **`PASS \| HIGH=0, MED=0, LOW=0`** |

---

## 2. Deterministic CPU, Lean, & Parity Verification Observed Results (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch)

1. **`test_s191_exact.py` (`3x -I` Parity: `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`3/3 PASS`** (`Ran 10 tests in 35.613s / 34.676s / 34.466s`, `OK`; normalized stdout SHA-256 via `sed -E 's/Ran ([0-9]+) tests in [0-9.]+s/Ran \1 tests in <TIME>/'`: **`6105bb59a99a55b1c9c9e798df961466ba560e3500b8c30acb8d5fc9dda1dcf1`** across all `3` runs; raw SHAs `59da36d7...`, `afe3427a...`, `38c1e8b7...`).
2. **`s191_verify_all.py` (`3x -I` Parity):**
   - `--json`: **`3/3` bit-identical `PASS`** (`RC=0`, `0 B` stderr, `89` non-live attacks killed, stdout SHA-256 **`c765b0c160bf5b02695fbd1371ce907be1bd8c259cb16abcbfc7dac95aee802a`**, `deterministic_payload_sha256` `49c69230fdaaf7f64f0a781a2f872dd64e2b162747c6e2aa3d2ec6288aa04ace`).
   - `--json --live-lean`: **`3/3` bit-identical `PASS`** (`RC=0`, `0 B` stderr, **`90/90`** attacks killed, stdout SHA-256 **`0ea42a01b13947c5bd9644d372db759d62ded6c2d5a93777c1390648b68ca4e0`**, `core_deterministic_payload_sha256` **`c16e40f6e02e6ac15d2a495d738eb03457b438be1e70b89b969740f902ba50ef`**, `deterministic_payload_sha256` `28a2fbac4f0369a6afd1d5bb5311836599574a22430ae36b07054924bc2b6a93`).
   - Live `--json --live-lean` output matches `STAGE1_VERDICT.json` (`275d47db...`) identically across `core_deterministic_payload_sha256` (`c16e40f6...`), `KG-S191-1`, `KG-S191-2`, `KG-S191-3`, and `prereg_errata`. Independent recomputation over `STAGE1_VERDICT.json` matches `core_deterministic_payload_sha256` (`c16e40f6...`), full `--upstream-dir` `deterministic_payload_sha256` (`9ebd5886dc964f868ce7e62d51c2e51ddab7e1bfade2cf39ac45ecdff0ec8fcb`), and all `7/7` non-self digests in `artifact_sha256s` (including `S191_REPORT.md` `7bac5ccb...`).
3. **Live `Lean 4.36.0` Compilation (`LuminaBenchPureInitCompanion.lean`):**
   - `lean LuminaBenchPureInitCompanion.lean` exited `0` (`0` warnings) printing all **`12/12`** `#print axioms` lines (`11` zero-axiom + `1` `[propext]` on `LuminaBenchPureInit.pisano_zero_two_odd_part_obstruction`).
4. **Aletheia `audit-check` & Independent AST Hygiene:**
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s191-luminabench-exact --scripts test_s191_exact.py s191_verify_all.py --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors`: **`PASS`** (`files_scanned=8`, `py_files_scanned=4`, `json_files_scanned=2`, `r4_scripts_checked=2`, `r4_scripts_passed=2`, `lean_files_checked=1`, `lean_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `symlink_count=0`, `path_findings_count=0`).
   - Independent AST walk over all `4` `.py` files: `AST_FLOATS=[]`, `AST_BARE_ASSERTS=[]`, `AST_INTRA_DUPS={}`, `AST_CROSS_DUPS={}`.
5. **Cross-Artifact Numeric & Report Parity (`STAGE1_VERDICT.json` `275d47db...` vs `S191_REPORT.md` `7bac5ccb...`):**
   - Exact parity verified across `audit_gate: PENDING_R5_CLOSURE`, `KG-S191-1` (`9` oracle modules / `10` solves, `102`-v rank-`4` $\lambda_2=17$, `97`-v `(27,19,15,36)` / `276` tuples, `98`-v `(33,16,16,33)` / `8` sym tuples, `M_35=5 mod 37`, `P(37)=1110 mod 1369`, `43696784/1875`, `-3869325/524288`, `58/58` even cycles, `4,021` Pisano triples, `114` Apéry triples, `41`/`10` trinomial, `138` neighboring orders `13..150`, `625` / `{5,7,25}` rank-2), `KG-S191-2` (`90/90` attacks killed, `12/12` companion theorems [`9` plain `decide`], `0/10` strict / `3/3` legacy, `7/10` `noncomputable`, `3` PREREG errata), `KG-S191-3` (`287=7*41`, `20`/`12`/`[1,2,1]`, `(2,0,2)`/`(2,98,2)`), and all `7/7` manifest SHA-256 digests.

---

## 3. R4 -> R5 Closure Table (`2/2` Enumerated R4 Items Closed; Zero Regressions on Prior R3/R2 Items)

| Target ID | Source / Sev | R5 Verification Summary (Verified Statically + Live in `Lean 4.36.0`) | R5 Status |
|---|---|---|---|
| **`R4-M1`** | R4 `MED` | Added `_find_depth0_token()` (`spec_proof_referee.py:1525-1542`), `_strip_opt_param_default()` (`:1545-1553`), `_extract_forall_binder_premises()` (`:1770-1781`), and `_unwrap_named_pi_or_ascription()` (`:1784-1800`) wired into `_extract_forall_and_arrow_premises()` (`:1901-1939`) and `_audit_legacy_no_spec_theorem()` (`:2473-2500`). Kills all `14` enumerated unbracketed `∀`/`forall` (`∀ _ : False`, `forall _ : False`, `∀ h : False, h = h →`, `∀ a b : False`, `∀ _ : 0 = 1`) and named-Pi (`(h : False) →`, `(a b : False) →`, `⦃_ : False⦄ →`, `{{_ : False}} →`, `{_ : False} →`, `[h : False] →`, `(h : 0 = 1) →`) attacks across strict and legacy modes (`VACUOUS_HYPOTHESIS`), while passing all non-vacuous controls (`∀ n : Nat, n = n`, `(n : Nat) → n = n`, `{n : Nat} → n = n`, `⦃n : Nat⦄ → n = n`, `(h : 0 = 1 → False) → 1 = 1`). *(Note: `(P : Prop)` ascriptions inside binders/`((False : Prop)) →` and `(show Prop from P)` wrappers evade normalization and are logged separately as `R5-M1`.)* | **CLOSED** *(for all unbracketed `∀`/`forall` & named-Pi forms)* |
| **`R4-M2`** | R4 `MED` | Added `_line_indent_at_offset()` (`:1741-1749`), `_can_end_rhs_tok()`/`_can_start_body_tok()` (`:1752-1767`), `_split_local_binding_body()` (`:1803-1844`), `_peel_one_local_binding()` (`:1847-1883`), `_peel_leading_local_bindings()` (`:1886-1898`), and `pending_let_assign` in `_extract_signature_with_binders_from_name_end()` (`:2423-2440`). Recursively peels `;`- and newline-layout `let`/`have`/`suffices` prefixes (incl. anonymous `have : P := ...` and `suffices P from ...`) and flags vacuous local type annotations (`have _ : False := ...`, `let _ : False := ...`, `suffices _ : False from ...`) across strict and legacy modes (`VACUOUS_HYPOTHESIS`) without breaking multi-line RHS continuations or non-vacuous controls. *(Note: `let`/`have`/`suffices` inside `∀`/pre-colon binder premises and before `True` evade checking and are logged separately as `R5-M2`.)* | **CLOSED** *(for leading `let`/`have`/`suffices` prefixes & direct local annotations)* |
| **Prior R2/R3 & `#4847`** | R2/R3/`#4847` | Zero regressions across all `R3-M1`, `R3-L1..L3`, `R2-H1..H3`, `R2-M1..M5`, `R2-L1..L5`, and `#4847` controls (`90/90` attacks killed under `--live-lean`; `test_s191_exact.py` `10/10 OK`). | **CLOSED (`0` regressions)** |

---

## 4. Adjudicated R5 Residual Findings (`HIGH=0, MED=2, LOW=0` — All Live-Verified in `Lean 4.36.0`)

### HIGH (`0`)
- None.

### MED (`2`)

1. **`R5-M1` — Type Ascription `(P : Prop)` & `(show Prop from P)` Wrappers Evade Vacuity Extraction & Premise Checking (`spec_proof_referee.py:1603-1645, 1784-1800, 1901-1975, 2408-2420`).** *(Reported by Muse as `R5-1`; live-verified in `Lean 4.36.0` and broadened with `(show Prop from P)` wrappers)*
   - *Mechanism:*
     - `_check_single_premise_vacuous()` (`:1603-1645`) strips only balanced outer `()`, `{}`, `⦃⦄` delimiters (`:1604`) before pattern matching (`:1608-1644`), leaving trailing `: Prop` ascriptions intact.
     - `_unwrap_named_pi_or_ascription()` (`:1784-1800`) is invoked **only** on top-level `→` arrow antecedents (`:1935`), never on `∀`-binder premises (`:1770-1781, :1922`), legacy pre-colon binder premises (`:2408-2420, :1957`), or local `let`/`have`/`suffices` annotations (`:1896`).
     - Inside `_unwrap_named_pi_or_ascription()` (`:1796-1799`), the named-binder check (`if lhs_toks and all(k == "IDENT" ...)`) executes **before** `if lhs_toks and rhs_txt == "Prop":`. Because `False`, `Empty`, and `PEmpty` are single `IDENT` tokens, `((False : Prop)) → 1 = 2` hits the binder branch first and unwraps to **`"Prop"`** instead of `"False"` (making the `: Prop` branch unreachable for identifier absurdities).
     - `_extract_forall_and_arrow_premises()` (`:1901-1940`) also never strips a leading `(show Prop from <P>)` wrapper (definitionally equal to `<P>` of type `Prop`).
   - *Live-Verified Triggers (`Lean 4.36.0`, `rc=0`, `0` warnings, `0` axioms; both `run_live_lean=False` and `run_live_lean=True` return **`passed=True`** with `[]` in strict mode and `['SPEC_MISSING']` in legacy mode):*
     - Strict `import Spec` & legacy:
       - `theorem result : ∀ _ : (False : Prop), 1 = 2 := fun h => False.elim h`
       - `theorem result : ∀ (_ : (False : Prop)), 1 = 2 := fun h => False.elim h`
       - `theorem result : (h : (False : Prop)) → 1 = 2 := fun h => False.elim h`
       - `theorem result : ((False : Prop)) → 1 = 2 := fun h => False.elim h` *(unwraps to `"Prop"`)*
       - `theorem result : (show Prop from False → 1 = 2) := fun h => False.elim h`
       - `theorem result : (show Prop from ∀ _ : False, 1 = 2) := fun h => False.elim h`
       - `theorem result : (show Prop from True) := trivial`
     - Legacy pre-colon:
       - `theorem result (h : (False : Prop)) : 1 = 2 := False.elim h`
       - `theorem result (h : (0 = 1 : Prop)) : 1 = 2 := False.elim (Nat.zero_ne_one h)`
     - *(Adjudication note: single-paren `(False : Prop) → 1 = 2` fails `Lean 4.36.0` compilation with `rc=1` because Lean parses `(False : Prop)` as a binder named `False`, whereas double-paren `((False : Prop)) → 1 = 2` compiles cleanly with `rc=0, 0 warnings`; negative-polarity `(h : (0 = 1 → False : Prop)) → 1 = 1` continues to pass.)*
   - *Fix:* In `_unwrap_named_pi_or_ascription()`, check `rhs_txt == "Prop"` before the all-`IDENT` binder rule whenever `lhs` is a known `Prop`/absurdity (or strip `: Prop` ascriptions inside a shared premise normalizer before `_check_single_premise_vacuous()`), and strip leading `show Prop from` in `_extract_forall_and_arrow_premises()`.

2. **`R5-M2` — `let` / `have` / `suffices` Bindings Inside Binder Premises & Before `True` Evade Local-Binding Peeling (`spec_proof_referee.py:1545-1563, 1603-1645, 1770-1782, 1886-1962, 2408-2420`).** *(Reported by Muse as `R5-2`; live-verified in `Lean 4.36.0` and expanded with `suffices` inside binders and `let`/`have`/`suffices` wrapping `True`)*
   - *Mechanism:*
     - `_peel_leading_local_bindings()` (`:1886-1898`) runs only at top level (`:1926`) and on arrow antecedents (`:1936`). Premises coming from `∀` binders (`:1770-1781, :1922`), legacy pre-colon binders (`:2408-2420, :1957`), and local `let`/`have`/`suffices` annotations (`:1896`) pass straight to `_check_single_premise_vacuous()` (`:1961`) without peeling inner `let`/`have`/`suffices` prefixes (and `_strip_opt_param_default()` at `:1548-1549` returns `ty_text` unchanged whenever `let`/`have`/`suffices` is present).
     - Furthermore, `check_proposition_not_vacuous()` (`:1950`) evaluates `norm != "True"` on the raw `prop_text` **before** peeling leading `let`/`have`/`suffices` (or `show Prop from`), so `let _ := 1; True`, `have _ : True := trivial; True`, and `suffices _ : True from True; trivial` evade `TRIVIAL_PROP_TRUE`.
   - *Live-Verified Triggers (`Lean 4.36.0`, `rc=0`, `0` warnings, `0` axioms; both `run_live_lean=False` and `run_live_lean=True` return **`passed=True`**):*
     - Strict `import Spec` & legacy:
       - `theorem result : ∀ (_ : (let _ := 1; False)), 1 = 2 := fun h => False.elim h`
       - `theorem result : ∀ _ : let _ := 1; False, 1 = 2 := fun h => False.elim h`
       - `theorem result : ∀ (_ : (have _ : True := trivial; False)), 1 = 2 := fun h => False.elim h`
       - `theorem result : ∀ (_ : (suffices _ : True from False; trivial)), 1 = 2 := fun h => False.elim h`
       - `theorem result : ∀ _ : (let _ := 1; (False : Prop)), 1 = 2 := fun h => False.elim h` *(composed `R5-M1` + `R5-M2`)*
       - `theorem result : let _ := 1; True := trivial` *(evades `TRIVIAL_PROP_TRUE`)*
       - `theorem result : have _ : True := trivial; True := trivial` *(evades `TRIVIAL_PROP_TRUE`)*
       - `theorem result : suffices _ : True from True; trivial := trivial` *(evades `TRIVIAL_PROP_TRUE`)*
     - Legacy pre-colon:
       - `theorem result (h : (let _ := 1; False)) : 1 = 2 := False.elim h`
     - *(Adjudication note: live probing confirmed `(h : (have _ : True := trivial; False)) → 1 = 2` is ALREADY caught [`VACUOUS_HYPOTHESIS`] via arrow-antecedent peeling at `:1936`; the bypass occurs specifically in `∀`-binder premises, legacy pre-colon binders, local annotations, and `let`/`have`/`suffices ...; True`.)*
   - *Fix:* Peel leading `let`/`have`/`suffices` + `: Prop` / `show Prop from` inside `_check_single_premise_vacuous()` (recursively checking extracted local annotations too), and check `norm != "True"` after stripping leading `let`/`have`/`suffices`/`show Prop from` wrappers in `check_proposition_not_vacuous()`.

### LOW (`0`)
- None.

---

## 5. Post-Audit Hygiene Summary

1. `$HOME/.cache/aletheia-snaps/s191_audit/` unlocked and deleted (**`SNAP_DELETED=1`**).
2. `$HOME/Projects/expedition/track-s191-luminabench-exact/` verified bit-identical to pre-audit manifest (`cf8fe37543885f38d24c692f0238f25ad52b131146a8c4a1cea1b4982351261a`, **`TARGET_PARITY_OK=1`**, `0` `__pycache__`, `0` edits).
3. Zero GPU, zero PyTorch/HF loads, zero Claude invocations, and `track-s190` / `track-s192` / `track-s193` / `track-s194` / `epistemic_rag.sqlite` untouched.
