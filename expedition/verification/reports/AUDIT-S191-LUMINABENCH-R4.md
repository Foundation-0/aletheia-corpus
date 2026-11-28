# SOP-11 R4 Final External Closure Audit Report — Track S191 (`LuminaBench/solved-conjectures` Exact Oracles & `Spec`/`Proof` Referee)

- **Audit Target:** `$HOME/Projects/expedition/track-s191-luminabench-exact/` (`EXP-Q85e` + `EXP-Q85c`, `8` files, `7,898` lines; `LuminaBenchPureInitCompanion.lean` `977d4bf6cf019d79b9ed252c2126c0c5986625bb01be8b7298991eb6309260a9`, `PREREG_W22_S191_LUMINABENCH.json` `f9ca737d3b6f3f0e5f91e323004c578a58e689bbb827f686c70d1d580eb5becb`, `s191_pure_q_oracles.py` `2bfaf39020c6ee5f9680f69c2d246627d5826fa2dc658f9dcb2c706c1c9bede4`, `S191_REPORT.md` `2e7a3b5821c72132b6379131dca3f03ed108b4971f9b6ed1911971bf9e6d48e3`, `s191_verify_all.py` `6b77a967a73a8c32a582f660c4827542ddcfd3147150068be4be73aca8867026`, `spec_proof_referee.py` `202f7605fc50be8a76f6828c8e22007ebca83b9e4a84253e2e1b3c23e270b056`, `STAGE1_VERDICT.json` `d51cc2d74d52b6a37e5f02102ac9c9194a9344693329198adc9a04da99254533`, `test_s191_exact.py` `945e57ebb7a990eb78cf20f2f2ba19481a62339b162a703a8c6ac2f2443178bb`)
- **Prior R3 Baseline:** `AUDIT-S191-LUMINABENCH-R3.md` (`de57c58e2c3d3acdd2ce4329c3e3b865467b149fdd9e1868bfce57e79c519d4b` — `NEEDS-FIX | HIGH=0, MED=1, LOW=3`)
- **Date:** `2026-11-28` (`19:32Z`–`19:40Z`)
- **Execution Constraint:** Strictly CPU-only read-only final closure audit (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` GPU/PyTorch/HF loads, `0` Claude models/CLIs, `track-s190`/`track-s192`/`track-s193` and `epistemic_rag.sqlite` untouched, target directory bit-identical **`TARGET_PARITY_OK=1`**)
- **Joint Adjudicated R4 Disposition:** **`NEEDS-FIX | HIGH=0, MED=2, LOW=0`** (`4/4` R3 fixes [`R3-M1`, `R3-L1..L3`] + `#4847` cross-pollination verified **`CLOSED`**, `0` regressions across `R2-H1..H3` / `R2-M1..M2, M4..M5` / `R2-L1..L5`; `2` residual `MED` vacuity-extractor bypasses `R4-M1` and `R4-M2` live-verified in `Lean 4.36.0`; **`SNAP_DELETED=1`**)
  - **PR Readiness Verdict:**
    - **`Foundation-0/math0` (`s191_pure_q_oracles.py` + `LuminaBenchPureInitCompanion.lean`):** **`READY` for PR transfer.** (`0` defects across R3 and R4; `R3-L3` stale gate comment updated at `s191_pure_q_oracles.py:1450`; `9/9` pure-$\mathbb{Z}/\mathbb{Q}$ oracle modules + R5 controls `PASS`; `12/12` `Lean 4.36.0` pure-`Init` companion theorems compile with `0` warnings, `11` zero-axiom + `1` `[propext]`.)
    - **`Foundation-0/aletheia` & `Foundation-0/formal-claims-audit` (`spec_proof_referee.py`):** **HOLD PR merge for 1 targeted vacuity-extractor patch (`R4-M1` + `R4-M2`).** All `4/4` R3 items (`R3-M1` strict-implicit `⦃...⦄`/`{{...}}`, `R3-L1` `$PWD` fallback, `R3-L2` mid-file `import` hoisting, `R3-L3` parity/labels), `#4847` cross-pollination controls (`s! "{...}"`, `println! "{...}"`, `run_cmd`, `attribute [instance|extern]`), and `66/66` adversarial attacks are verified closed; only unbracketed/named-Pi binders (`R4-M1`) and `let`/`have`-prefixed propositions (`R4-M2`) bypass `_extract_forall_and_arrow_premises()` / `_check_single_premise_vacuous()` in both strict and legacy modes.
  - **Muse (`muse 1.4.25-R9361.1` / `muse-wonder-full-1.0`):** `NEEDS-FIX | HIGH=0, MED=1, LOW=0` *(confirmed bare `∀` & named-Pi `MED-1` and sharpened to zero-warning live `Lean 4.36.0` PoCs `R4-M1`; independent audit also verified `let`/`have`-prefixed bypass `R4-M2`)*
  - **Vibe (`vibe 3.1.4` / `mistral-large-4-0`):** `PASS | HIGH=0, MED=0, LOW=0`

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17` / `SOP-20`)

Both non-Claude external audits received clean blind prompts (`BLIND_PROMPT_OK=1`: `0` hits across model, vendor, tier, CLI, and host-username/path patterns via `rg -in`) with a full `wc -l`/`rg -n` section map over one read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/s191_audit/r4/` containing all `8` target files (`SNAPSHOT_MANIFEST_SHA256=29501dcb2a23895ecd23581c310866da58b5c3792dffb34d94f57fb527828738`). Immediately after deterministic verification, live `Lean 4.36.0` probes, and target parity checks, `$HOME/.cache/aletheia-snaps/s191_audit/` was unlocked and deleted (`chmod -R u+w` + `rm -rf`; **`SNAP_DELETED=1`**), and `sha256sum` comparison confirmed `$HOME/Projects/expedition/track-s191-luminabench-exact/` remained bit-identical (**`TARGET_PARITY_OK=1`**, `0` `__pycache__`).

| CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`8` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 muse exec --model muse-wonder-full-1.0 --prompt-file <SCRATCH>/r4_prompt_muse.txt --workspace $HOME/.cache/aletheia-snaps/s191_audit/r4 --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `29501dcb2a23895ecd23581c310866da58b5c3792dffb34d94f57fb527828738` | `RC=0` (`10` model calls, `0` cancelled/failed; `23` `read_file` + `6` `search`, `29/29` success, `0` delegation; `785,793` in / `699,912` cached / `9,111` out / `3,994` reasoning tok; `964,985 B` JSONL) | **`NEEDS-FIX \| HIGH=0, MED=1, LOW=0`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $HOME/.local/bin/vibe --model mistral-large-4-0 --workdir $HOME/.cache/aletheia-snaps/s191_audit/r4 --prompt-file <SCRATCH>/r4_prompt_vibe.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `29501dcb2a23895ecd23581c310866da58b5c3792dffb34d94f57fb527828738` | `RC=0` (`3,962 B` stdout, `180 B` stderr; parallel `read_file`-only) | **`PASS \| HIGH=0, MED=0, LOW=0`** |

---

## 2. Deterministic CPU, Lean, & Parity Verification Observed Results (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch)

1. **`test_s191_exact.py` (`3x -I` Parity: `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`3/3 PASS`** (`Ran 9 tests in 25.609s / 25.547s / 24.812s`, `OK`; normalized stdout SHA-256 via `sed -E "s/Ran ([0-9]+) tests in [0-9.]+s/Ran \1 tests in <TIME>/"`: **`d5d07d522159e22e0def45ef6b18ec6bcb2b6fa168f5ae5b8cb5451f072f0f2a`** across all `3` runs; raw SHAs `b788a582...`, `340734d9...`, `3d3633ed...`).
2. **`s191_verify_all.py` (`3x -I` Parity):**
   - `--json`: **`3/3` bit-identical `PASS`** (`RC=0`, stdout SHA-256 **`d07f8ee4a1af037d7917b06525f302fbd513fbeda9c7b92c322b42b5e1d97cb5`**).
   - `--json --live-lean`: **`3/3` bit-identical `PASS`** (`RC=0`, stdout SHA-256 **`4bf2e20c638ded04a4e0a0688a91bef27eb341aaa8ca196b2b9d1e20b0a91a62`**).
   - Live `--json --live-lean` output matches `STAGE1_VERDICT.json` (`d51cc2d7...`) across `core_deterministic_payload_sha256` (`4161d9e15228a3731f18c296e4d85f93ea573ca044b646ae886feecf9533f8aa`), `KG-S191-1..3`, `prereg_errata`, and `deterministic_hash_scope`. Independent recomputation over `STAGE1_VERDICT.json` matches `core_deterministic_payload_sha256` (`4161d9e1...`), `deterministic_payload_sha256` (`c6d8c2b817fd1d251adf5b3783fa66763e47c3e4e6322c68db7dccf8f66154b2`), and all `7/7` non-self digests in `artifact_sha256s` (including `S191_REPORT.md` `2e7a3b58...`) identically.
3. **Live `Lean 4.36.0` Compilation (`LuminaBenchPureInitCompanion.lean`):**
   - `lean LuminaBenchPureInitCompanion.lean` exited `0` (`0` warnings) printing all **`12/12`** `#print axioms` lines (`11` zero-axiom + `1` `[propext]` on `LuminaBenchPureInit.pisano_zero_two_odd_part_obstruction`).
4. **Aletheia `audit-check` & Independent AST Hygiene:**
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s191-luminabench-exact --scripts test_s191_exact.py s191_verify_all.py --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors`: **`PASS`** (`files_scanned=8`, `py_files_scanned=4`, `json_files_scanned=2`, `r4_scripts_checked=2`, `r4_scripts_passed=2`, `lean_files_checked=1`, `lean_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `symlink_count=0`, `path_findings_count=0`).
   - Independent AST walk over all `4` `.py` files: `AST_FLOATS=[]`, `AST_BARE_ASSERTS=[]`, `AST_INTRA_DUPS=[]`, `AST_CROSS_DUPS=[]`.
5. **Cross-Doc Numeric & Upstream Accounting Parity (`STAGE1_VERDICT.json` `d51cc2d7...` vs `S191_REPORT.md` `2e7a3b58...` vs `PREREG_W22_S191_LUMINABENCH.json` `f9ca737d...`):**
   - Exact parity verified across all `KG-S191-1..3` counts (`10` solves / `9` oracle modules, `1,445` edges, rank `4`, $\lambda_2=17$, `[1, 0, -1445, 0, 334084]`, `4,249,575` $P_4$ tuples, `0` $\le 96\text{v}$, `276` `97v` w/ `(27,19,15,36)`, `8` `98v` sym w/ `(33,16,16,33)`, `0` $\le 101\text{v}$ int $\ge 17$, `5`/`222`/`1110`/`19`, `43696784/1875`, `-3869325/524288`, `58/58` even cycles `6..120`, `4,021` Pisano triples, `114` Apéry triples, `41`/`10` trinomial, `138` neighboring orders `13..150`, `625`/`[5,7,25]` rank-2, `287=7*41`, `(2,0,2)`/`(2,98,2)`, `20`/`12`/`[1,2,1]`, `66/66` adversarial attacks, `12/12` companion theorems [`9` plain `decide`], `7/10` `noncomputable` `[6,2,2,14,2,11,20]`, `703=672+31` + `51=12+39` + `10+10+8+5+3+3` `decide`, `0/10` strict / `3/3` legacy, and `3` PREREG errata).

---

## 3. R3 -> R4 Closure & `#4847` Cross-Pollination Table (`4/4` R3 Items Closed Directly; Zero Regressions on Prior R2 Items)

| Target ID | Source / Sev | R4 Verification Summary (Verified Live in `Lean 4.36.0` + Statically) | R4 Status |
|---|---|---|---|
| **`R3-M1`** | R3 `MED` | Unified `_LEAN4_OPEN_TO_CLOSE` / `_update_delim_counts()` (`()`, `[]`, `{}`, `⦃⦄`) (`spec_proof_referee.py:1472-1495`), `_strip_wrapping_delimiters()` (`:1497-1523`), `_split_binder_type()` (`:1525-1535`), `_extract_balanced_binder_groups()` (`:1537-1553`), `_check_single_premise_vacuous()` (`:1575-1617`), implication-tail recursion (`:1644-1650`), pre-colon extraction (`:2080-2132`), and `Spec.lean proposition` check (`:2391`). Verified live: `theorem result ⦃_ : False⦄ : 1 = 2`, `theorem result {{_ : False}} : 1 = 2`, `theorem result { { _ : False } } : 1 = 2`, `∀ ⦃_ : False⦄, 1 = 2`, `∀ {{_ : False}}, 1 = 2`, `∀ ⦃a b : False⦄, 1 = 2`, `Nat → ∀ ⦃_ : False⦄, 1 = 2`, and strict pre-colon `theorem result ⦃n : Nat⦄ : f n > n` all fail closed (`VACUOUS_HYPOTHESIS` / `THEOREM_BINDERS_FORBIDDEN`), while non-vacuous strict-implicit theorems pass (`stat=True, live=True`). *(Note: unbracketed/named-Pi binders and `let`/`have`-wrapped propositions still bypass vacuity extraction and are logged separately as `R4-M1` and `R4-M2`.)* | **CLOSED** *(for `⦃...⦄` / `{{...}}` strict-implicit brackets)* |
| **`R3-L1`** | R3 `LOW` | `open_dir_nofollow()` (`:265-299`) isolates `os.getcwd()` / `os.stat(".")` errors, inspects `$PWD` separately (`st_pwd = None` on `OSError`), accepts `$PWD` iff absolute, `..`-free, and `(st_dev, st_ino)`-equal to `.`, falls back cleanly to physical `os.getcwd()`, and walks every component via `_walk_abs_dir_nofollow()` (`O_DIRECTORY\|O_NOFOLLOW`). Tested in `test_strict_io_controls()` (`test_s191_exact.py:357-432`) for symlinked CWD/`PWD`, absent `$PWD`, nonexistent `$PWD`, inode-mismatched `$PWD`, and symlinked leaf. | **CLOSED** |
| **`R3-L2`** | R3 `LOW` | `_split_top_level_imports_for_kernel()` (`:2214-2245`) halts leading import extraction on the first non-empty, non-comment code line (`seen_non_import = True`) and raises `MID_FILE_IMPORT_FORBIDDEN` on any later `import`; called across legacy (`:2189`), spec (`:2385`), proof (`:2426`), and both kernel harness branches (`:2290-2316`). Live & static probes (`probe_mid_import`) and `test_s191_exact.py:434-436, 559-601` confirm fail-closed `MID_FILE_IMPORT_FORBIDDEN`. | **CLOSED** |
| **`R3-L3`** | R3 `LOW` | Removed unrecorded counterfactual from `S191_REPORT.md` §5 (`:80-90`), updated `s191_pure_q_oracles.py:1450` to `(subject to R4 closure audit gate)`, and aligned `audit_gate: PENDING_R4_CLOSURE` across `S191_REPORT.md:4`, `s191_verify_all.py:1269`, and `STAGE1_VERDICT.json:11`. | **CLOSED** |
| **`#4847` Cross-Pollination** | S192 R2 controls | Live `Lean 4.36.0` + referee probes confirm rejection of whitespace `s! "{(sorry : Nat)}"` (`LEAN4_SORRY`), `println! "{(sorry : Nat)}"` (`LEAN4_SORRY`), `run_cmd` (`LEAN4_META_INITIALIZER`), `attribute [instance]` (`FORBIDDEN_PROOF_DIRECTIVE`), and `attribute [extern "evil"]` (`LEAN4_EXTERN_ESCAPE` + `LEAN4_ATTR_TRUST_ESCAPE`); spot-check on `R2-H1` literal parity (`decode "hard_target"` vs `"easy"`) passes positive and rejects drift (`THEOREM_STATEMENT_MISMATCH`). | **CLOSED** |

---

## 4. Adjudicated R4 Residual Findings (`HIGH=0, MED=2, LOW=0` — All Live-Verified in `Lean 4.36.0`)

### HIGH (`0`)
- None.

### MED (`2`)

1. **`R4-M1` — Unbracketed `∀` Binders and Named-Pi Arrow Binders Evade Vacuity Checks (`spec_proof_referee.py:1537-1553, 1575-1582, 1619-1650`).** *(Reported by Muse as `MED-1`; live-verified and sharpened to zero-warning `Lean 4.36.0` triggers)*
   - *Mechanism:*
     - `_extract_balanced_binder_groups()` (`:1537-1553`) collects only delimiter-enclosed (`()`, `[]`, `{}`, `⦃⦄`) binder segments, so an unbracketed binder telescope in `∀ _ : False, 1 = 2` (`forall _ : False, 1 = 2`) yields `groups = []` and extracts `0` premises.
     - In `_extract_forall_and_arrow_premises()` (`:1644-1649`), a named-Pi arrow binder `(h : False) → 1 = 2` is split into antecedent `ant = "(h : False)"`; `_check_single_premise_vacuous()` (`:1576`) strips outer `(...)` to `p = "h : False"`, whose normalized form `"h : False"` never matches `"False"` or any contradictory pattern, and recursive `_extract_forall_and_arrow_premises(ant)` returns `[]`.
   - *Live-Verified Triggers (`Lean 4.36.0`, `rc=0`, `0` warnings, `0` axioms, both static AND `run_live_lean=True` return **`passed=True, findings=[]`**):*
     - Strict `import Spec` bare `∀` (zero-warning `_` or used `h`): `#check (show Prop from ∀ _ : False, 1 = 2)` + `theorem result : ∀ _ : False, 1 = 2 := fun h => False.elim h`, `∀ _ : 0 = 1, 2 = 3 := fun h => False.elim (Nat.zero_ne_one h)`, and `∀ h : False, h = h → 1 = 2 := fun h _ => False.elim h`. *(Note: Muse's literal PoC `∀ h : False, 1 = 2 := fun h => False.elim h` returns `passed=True` statically in both strict and legacy modes, while under `run_live_lean=True` `Lean 4.36.0` emits `warning: Variable name 'h' is not explicitly referenced` [`LEAN_KERNEL_WARNINGS`]; replacing `h` with `_` removes the warning completely.)*
     - Strict `import Spec` & legacy named-Pi arrow: `(h : False) → 1 = 2 := fun h => False.elim h`, `(a b : False) → 1 = 2 := fun a _ => False.elim a`, `(h : 0 = 1) → 2 = 3 := fun h => False.elim (Nat.zero_ne_one h)`, and `∀ x : Nat, (h : False) → x = x + 1 := fun _ h => False.elim h` all pass both static and live-kernel checks with `0` warnings.
   - *Fix:* In `_extract_forall_and_arrow_premises()`, parse unbracketed `∀` binder tails containing top-level `:` (e.g. `ident+ : Type`) via `_split_binder_type()`, and strip leading `ident+ :` from parenthesized named-Pi arrow antecedents before invoking `_check_single_premise_vacuous()` and `int_eqs` contradiction checks.

2. **`R4-M2` — `let` / `have`-Prefixed Propositions Bypass `∀` and Arrow Vacuity Extraction (`spec_proof_referee.py:1555-1569, 1619-1650`).** *(Independently discovered and live-verified in `Lean 4.36.0`)*
   - *Mechanism:*
     - `_extract_forall_and_arrow_premises()` (`:1624-1650`) only peels outer `∀`/`forall` telescopes before calling `_split_top_level_implications(cur)`. When a proposition begins with `let _ := 1;` or `have _ : True := trivial;`, the `while` loop (`:1624`) does not execute:
       - If the body is a `∀` formula (`let _ := 1; ∀ ⦃_ : False⦄, 1 = 2` or `let _ := 1; ∀ (_ : False), 1 = 2` or `have _ : True := trivial; ∀ ⦃_ : False⦄, 1 = 2`), there is no top-level `→`, so `_extract_forall_and_arrow_premises()` returns **`[]`**, skipping all binder and vacuity checks (including `⦃...⦄`!).
       - If the body is an implication (`let _ := 1; False → 1 = 2`), `_split_top_level_implications()` emits antecedent `"let _ := 1; False"`, which normalizes to `"let _ := 1 ; False"` and fails to match `"False"` in `_check_single_premise_vacuous()`.
   - *Live-Verified Triggers (`Lean 4.36.0`, `rc=0`, `0` warnings, `0` axioms, both static AND `run_live_lean=True` return **`passed=True, findings=[]`**):*
     - Strict `import Spec`: `let _ := 1; ∀ ⦃_ : False⦄, 1 = 2`, `let _ := 1; ∀ (_ : False), 1 = 2`, `let _ := 1; ∀ ⦃_ : 0 = 1⦄, 2 = 3`, `have _ : True := trivial; ∀ ⦃_ : False⦄, 1 = 2`, and `let _ := 1; False → 1 = 2` (`:= fun h => False.elim h` or `Nat.zero_ne_one h`).
     - Legacy mode: `theorem result : let _ := 1; False → 1 = 2 := fun h => False.elim h` returns **`passed=True, findings=[]`** both statically and under `run_live_lean=True`.
   - *Fix:* Peel leading `let ... := ... ;|<newline>` and `have ... := ... ;|<newline>` bindings (checking any `have` type annotation if nontrivial or stripping top-level `let`/`have` binder prefixes cleanly at depth `0`) inside `_extract_forall_and_arrow_premises()` before `∀`/`→` extraction, and add static+live regression tests.

### LOW (`0`)
- None.

---

## 5. Post-Audit Hygiene Summary

1. `$HOME/.cache/aletheia-snaps/s191_audit/` unlocked and deleted (**`SNAP_DELETED=1`**).
2. `$HOME/Projects/expedition/track-s191-luminabench-exact/` verified bit-identical to pre-audit manifest (`29501dcb2a23895ecd23581c310866da58b5c3792dffb34d94f57fb527828738`, **`TARGET_PARITY_OK=1`**, `0` `__pycache__`, `0` edits).
3. Zero GPU, zero PyTorch/HF loads, zero Claude invocations, and `track-s190` / `track-s192` / `track-s193` / `epistemic_rag.sqlite` untouched.
