# SOP-17 / SOP-11 R4 Final External Adversarial Closure Audit Report — Track S192 (`EXP-Q84c`: Portals 231–233 `ultrametrica` + `kenwu-lab` + `oaM`)

- **Audit Target:** `$HOME/Projects/expedition/track-s192-p231-exact-math/` (`EXP-Q84c`, `10` files, `7,647` lines, `MANIFEST_SHA256=a7e2a9b410ef0e71988b81e24ffabf781eb3730d2ac0269630ad721aa62c7ad4`: `PREREG_W22_S192_P231_MATH.json` `03e879211afb496c35d2ad5693ee3aef2eb4b43293da67c198e22b3c1afcbdaf` [`10,628 B`, `151 L`], `STAGE1_VERDICT.json` `59ba70e1736d1d9410964482556993d9a9cff319e731d174802eef8911f0d34a` [`28,166 B`, `897 L`], `S192_REPORT.md` `c62ff6882af5561a1c0fd7cc9e8ab366b215ef943a2133d2103ae1a1abf29e8d` [`15,760 B`, `96 L`], `s192_safe_io.py` `7e777216cc442ec89715a40966e91bb7cfd37f1149ff4742c58be1d47f72f5c7` [`12,378 B`, `317 L`], `lean_public_coverage_auditor.py` `fc9cc9aeec5278761f610ccf622b07bb409019f7f0d8751ceb6c32874b632777` [`111,945 B`, `2,680 L`], `cs09_small_index_detector.py` `6d60498e2dbbc8afdb538d17d83203a0cbeab01287ddf376197720cfc1b501c4` [`26,628 B`, `648 L`], `s192_exact_oracles.py` `b08bdf20b62660ed2501f5d9ac81cf5f12cd9631e5725412b847b48e200ad588` [`58,834 B`, `1,292 L`], `s192_verify_all.py` `836676ffa7b1b2ec7c68f017c4fcb0c75beccf10490f3cc70c3f2c2c75c4bbd1` [`20,496 B`, `446 L`], `test_s192_exact.py` `d2850d0745fc68699ad459d1df001bdb442d05a6076866f0bb97a984495c5cbe` [`31,861 B`, `604 L`], `S192ExactCompanion.lean` `294d1d5b9616c4db2b68648bd268d03fe23cfdfd45603a316ea801e8f1ca3b8c` [`23,871 B`, `516 L`])
- **Date:** `2026-11-28` (`20:36:29Z`–`20:50:06Z`)
- **Execution Constraint:** Strictly CPU-only read-only closure audit (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`, `0` PyTorch/GPU/HF loads, `0` Claude models/CLIs, `epistemic_rag.sqlite` & `track-s190/s191/s193/s194/s195/s196` untouched, target directory bit-identical before & after)
- **Joint Adjudicated R4 Disposition:** **`NEEDS-FIX | HIGH=1, MED=2, LOW=1`** (`7/8` R3 findings `CLOSED`, `1/8` R3 finding `PARTIAL` [`R3-M2`], `0/8` `OPEN`; `0` R1–R3 regressions. **Pure-$\mathbb{Z}/\mathbb{Q}$ math oracles, `CS-09` detector + `AG(4, 2)` 7-spread brute-force anchor, `s192_safe_io.py`, `S192_REPORT.md` / `STAGE1_VERDICT.json`, and zero-`Classical.choice` `S192ExactCompanion.lean` are verified sound and PR-ready for `Foundation-0/math0`, `quotient-lp-bounds`, and `incentre-lattices`**; **hold `Foundation-0/aletheia` PR transfer for `lean_public_coverage_auditor.py`** until one surgical R5 patch closes live-verified `R4-H1` and `R4-M1..M2`. **`SNAP_DELETED=1`, `TARGET_PARITY_OK=1`, `BLIND_PROMPT_OK=1`**)
  - **Muse (`1.4.25-R9361.1` / `muse-wonder-full-1.0`):** `NEEDS-FIX | HIGH=1, MED=1, LOW=1` (`7/8` R3 `CLOSED`, `R3-M2` `PARTIAL`)
  - **Vibe (`3.1.4` / `mistral-large-4-0`):** `PASS | HIGH=0, MED=0, LOW=0` (`8/8` R3 `CLOSED`)

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17` / `SOP-20`)

Both non-Claude external audits received clean blind prompts (`BLIND_PROMPT_OK=1`: `0` model, vendor, tier, CLI, or host-username strings inside prompts, verified via regex gate prior to launch) with an explicit `wc -l`/symbol section guide over one read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/s192_audit/r4/` containing all `10` target files (`SNAPSHOT_MANIFEST_SHA256=a7e2a9b410ef0e71988b81e24ffabf781eb3730d2ac0269630ad721aa62c7ad4`). After deterministic verification and live `Lean 4.36.0` + Python probe adjudication, `$HOME/.cache/aletheia-snaps/s192_audit/` was restored writable (`chmod -R u+w`) and deleted (`SNAP_DELETED=1`), and target SHA-256 parity (`TARGET_MANIFEST_AFTER=a7e2a9b410ef0e71988b81e24ffabf781eb3730d2ac0269630ad721aa62c7ad4`, `TARGET_PARITY_OK=1`, `PYCACHE_COUNT=0`) confirmed zero modifications.

| CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`10` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 timeout 360 muse exec --model muse-wonder-full-1.0 --prompt-file <SCRATCH>/prompt_muse.txt --workspace $HOME/.cache/aletheia-snaps/s192_audit/r4 --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `a7e2a9b410ef0e71988b81e24ffabf781eb3730d2ac0269630ad721aa62c7ad4` | `RC=0` (`7` model calls, `0` cancelled/failed, `21` `tool.result` read calls, `0` delegation hits; `710,662` in / `563,372` cached / `16,949` out / `13,302` reasoning tok; `1,178,706 B` JSONL) | **`NEEDS-FIX \| HIGH=1, MED=1, LOW=1`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 timeout 360 $HOME/.local/bin/vibe --model mistral-large-4-0 --workdir $HOME/.cache/aletheia-snaps/s192_audit/r4 --prompt-file <SCRATCH>/prompt_vibe.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `a7e2a9b410ef0e71988b81e24ffabf781eb3730d2ac0269630ad721aa62c7ad4` | `RC=0` (`3,986 B` / `22` lines stdout, `180 B` stderr; parallel `read_file`-only) | **`PASS \| HIGH=0, MED=0, LOW=0`** |

---

## 2. Deterministic CPU, Lean, & Parity Verification Observed Results (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch)

1. **`test_s192_exact.py -v` (`3x -I` Parity: `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`3/3 PASS`** (`Ran 7 tests`, `OK`; `66.036s` `-I -B`, `58.386s` `-I -O -B`, `44.948s` `-I -B -W error` — all comfortably under `120s`; normalized stderr SHA-256 `c664ecef9008553eddca2b7ae79833c631b92b438a2d19092ec5249df2545b6e`; raw stderr SHA prefixes `5ed5a7cd07da`, `a87e147a4dc0`, `d027878a7d48`).
2. **`s192_verify_all.py` (`3x -I` Parity):**
   - `--json`: **`3/3` bit-identical `PASS`** (`rc=0`, `15,714 B`, `8.228s` / `9.753s` / `10.269s`, stdout SHA-256 `fd663e8be7ec05c26c8699dbd77081847baa67fc85b9be87ad6dc5d61794e01a`).
   - `--live-lean --json`: **`3/3` bit-identical `PASS`** (`rc=0`, `17,573 B`, `35.564s` / `32.096s` / `30.479s`, stdout SHA-256 `546755b9b258fd49cb3e3d27c046f199bd8aad7397382ef86a6a81d039e6d47e`).
   - Independent recomputation of `STAGE1_VERDICT.json`'s `deterministic_payload_sha256` (`21433743590719bd2cc40678659657bde123cce1c5666c7bf9156f84d479babe`) matched both `STAGE1_VERDICT.json` and `--live-lean --json` (`DET_PARITY=True`); all `8/8` `artifact_sha256s` matched disk bytes (`ARTIFACT_SHAS_OK=True`); `CORE_DIFFS=[]`.
3. **Standalone `Lean 4.36.0` Compilation (`S192ExactCompanion.lean`):**
   - `lean S192ExactCompanion.lean` exited `0` with `0` warnings (`stderr == ""`) and `12/12` `#print axioms` lines:
     - `1` zero-axiom (`[]`: `p231c_oam_rank_floor_and_w12_obs3_witnesses`),
     - `4` `[propext]` (`revBin_succ`, `revBin_lt`, `p231c_oam_rank_floor_dominates_quadratic`, `sop16_nafis_positive_schur`),
     - `7` `[propext, Quot.sound]` (`p231a_monna_involution_universal`, `p231a_monna_ball_contiguity_universal`, `p231a_tree_schur_elim_and_pivot_pos`, `p231b_gaogu_k2_2adic_impossibility`, `p231c_oam_rectangular_core_nonneg`, `p231c_cat0_tripod_vs_cat1_s3_wall`, `sop16_samawal_geom_series_exact`),
     - **`0` `Classical.choice`**, **`0` `sorryAx`**.
   - Isolated child peak RSS measured via `os.wait4`: **`546,212 KiB` (`533.410 MiB <= 1024 MiB`)**.
4. **Aletheia `audit-check` & Independent AST Scan:**
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s192-p231-exact-math --scripts cs09_small_index_detector.py lean_public_coverage_auditor.py s192_exact_oracles.py s192_safe_io.py s192_verify_all.py test_s192_exact.py --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors --timeout 300 --json`: **`PASS`** (`files_scanned=10`, `py_files_scanned=6`, `json_files_scanned=2`, `r4_scripts_checked=6`, `r4_scripts_passed=6`, `lean_files_checked=1`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare `assert`s, `0` safety/ancestor/symlink findings; `test_s192_exact.py` ran in `60.170s` / `43.793s` / `44.353s`).
   - Independent AST walk across all `6` `.py` files: `AST_FLOATS=[]`, `AST_BARE_ASSERTS=[]`, `AST_DUP_DEF={}`, `PYCACHE=[]`.
5. **Live `Lean 4.36.0` & Python Adjudication Probes (Temp Sandbox):**
   - Confirmed R3 closures: `R3-H1` (`r"\"` + `sorry` `RC=0` `[sorryAx]` -> `scan_clean=False`), `R3-M1` (same-line `instance` / `variable+include` / `export` `RC=0` -> `scan_clean=False`), `R3-M2` baseline (`open ... in` `def` swap & `match ... |` sig swap -> `passed=False`), `R3-M3` (`verify_live_lean=True` + `comparator_json_path=None` forged log -> `passed=False, kernel=False, status=LIVE_LEAN_VERIFICATION_FAILED`), `R3-M4` (`import Init.Data.Nat.Basic` + pre-import `/- /- nested -/ -/` -> `passed=True, kernel=True`), and `R3-L2` (dynamic fail propagation `ULTRAMETRICA_AUDIT_FAIL`).
   - Confirmed & sharpened R4 residual bypasses (`Lean 4.36.0` `RC=0`, `0` warnings, `0` axioms): `R4-H1` (`s!"{s!"open"}"`, `s!"{if true then "open" else "x"}"`, `s!"{s!":="}"`, `s!"{'"'}"` on `keep_literals=True` path; `muse` literal `f!"open"` rejected `RC=1` in pure-Init Lean 4, sharpened to valid `s!"..."`), `R4-M1` (unlisted transitive `Evil.lean` imported by `Spec.lean` or non-comparator `Solution.lean` passes both `verify_live_lean=False` and `verify_live_lean=True, kernel_verified=True`; editing `comparator.json` `permitted_axioms` post-signing leaves `audit_log_binding_status="VALID"`), `R4-M2` (`nomatch` inside `match` pushes `["await_with", None]` onto `alt_stack`, truncating `theorem_sigs` on the next `|`), and `R4-L1` (`catalan_brute_dyck(..., True)`, `laurent_mul` floats).

---

## 3. R3 -> R4 Remediation Closure Matrix (`7/8 CLOSED`, `1/8 PARTIAL`, `0/8 OPEN`)

| R3 ID | R3 Sev | R4 Closure Verification Summary | R4 Status |
|---|---|---|---|
| **`R3-H1`** | `HIGH` | Zero-hash raw strings `r"..."` accepted (`j >= i + 1` / `jh >= i + 1`, clearing `pending_diag_interp`) in both `strip_lean4_comments_and_strings()` (`lean_public_coverage_auditor.py:392-398`) and `_tokenize_lean_with_locs()` (`:505-515`); `M34` + live `Lean 4.36.0` check 11 + static `audit_lean_project_coverage` check pass (`scan_clean=False`). | **CLOSED** |
| **`R3-M1`** | `MED` | `_ALWAYS_FORBIDDEN_COMMANDS` (incl. `export`) and `_CONTEXT_DECL_COMMANDS` (`instance`, `variable`, `include`) enforced at depth 0 regardless of `at_cmd_head` (`:828-843`), including same-line `local`/`scoped` prefix check; `M35..M37` + live checks 12–14 pass. | **CLOSED** |
| **`R3-M2`** | `MED` | `_classify_open_at()` (`:937-982`) and `alt_stack`/`_is_pipe_operator_at()` (`:926-934, 1067-1096`) close non-interpolated term `open ... in` & `match ... \|` (`M38..M39`, `Control 5`) — **HOWEVER** `_tokenize_lean_with_locs()` (`:467-485`) still lacks interpolation-brace tracking on the `keep_literals=True` extraction path (`R4-H1`), and `nomatch` pushes `["await_with", None]` without a `with` (`R4-M2`). | **PARTIAL** |
| **`R3-M3`** | `MED` | `_run_live_lean_project_axiom_check()` (`:1510-1591`) compiles all project modules + `VerifyAxioms.lean` live when `verify_live_lean=True` without comparator (and checks non-comparator theorems when comparator is present), gating `LIVE_LEAN_VERIFIED` strictly on `kernel_verified=True` (`:2014-2019`); live check 15 passes. *(Transitive unlisted module scanning/binding gap tracked under `R4-M1`.)* | **CLOSED** |
| **`R3-M4`** | `MED` | `_is_builtin_lean_module()` (`:1371-1372`) + `_compile_local_module_tree()` (`:1375-1441`) exempt `Init`/`Init.*`, and `_hoist_imports_and_wrap_namespace()` (`:1444-1507`) advances cleanly past pre-import `--` and nested `/- ... -/` comments while keeping `/-- ... -/` docstrings inside the namespace; `Control 5` + live check pass. | **CLOSED** |
| **`R3-L1`** | `LOW` | `spfa_min_cost_flow_exact` (`s192_exact_oracles.py:123-140`) & `exact_boosting_game_value` (`:217-230`) enforce strict non-negative/type/shape/col-range/uniqueness guards; verified in `test_s192_exact.py:144-160`. *(4 remaining oracle helpers noted in `R4-L1`.)* | **CLOSED** |
| **`R3-L2`** | `LOW` | `audit_portal_checkouts()` (`s192_verify_all.py:237-282`) derives all booleans dynamically and surfaces `verification_mode`, `kernel_verified`, `non_kernel_static_only`, `audit_log_binding_status`, and `zero_mathlib`; both synthetic pass (`test_s192_exact.py:451-505`) and live fail control verified. | **CLOSED** |
| **`R3-L3`** | `LOW` | Redundant `or preceded_nl` disjunct removed (`:835-843`), `S192_REPORT.md:96` §4 digest note clarified, `STAGE1_VERDICT.json` parity exact, and `test_s192_exact.py` passes `3x -I` in `44.9–66.0s` (`< 120s` default `audit-check` timeout). | **CLOSED** |

---

## 4. Adjudicated R4 Residual Findings (`HIGH=1, MED=2, LOW=1` — All Lean Bypasses Live-Verified)

### HIGH (`1`)

1. **`R4-H1` — Interpolated-String Brace/Char Desync in `_tokenize_lean_with_locs()` (`keep_literals=True`) Truncates Comparator `non_theorem_defs` & `theorem_sigs` (`lean_public_coverage_auditor.py:467-485, 1073, 1136`).** *(Reported by `muse` `R4-1` & independent; sharpened & live-verified on `Lean 4.36.0`)*
   - *Mechanism:* Unlike `strip_lean4_comments_and_strings()` (`:283-359`), `_tokenize_lean_with_locs()` (`:467-485`) consumes `"` to the next unescaped `"` with no interpolation-brace `{...}` or nested-literal tracking. When `extract_public_decls_detailed()` runs on `keep_literals=True` output (`:1743, 1903-1904`), tokens inside `ident!"{...}"` leak out as depth-0 code tokens (`open`, `:=`, etc.), and a char literal `'"'` inside `s!"{'"'}"` flips quote polarity. *(Note: `muse`'s literal `f!"open"` PoC fails in pure-Init `Lean 4.36.0` `RC=1`; pure-Init `s!"..."` reproduces cleanly `RC=0` with `0` warnings.)*
   - *Live-Verified Triggers (`Lean 4.36.0` `RC=0`, `0` warnings, `0` axioms):*
     - **Def swap (`static_passed=True`):** Challenge `def g (s : String) : Prop := s!"{s!"open"}" = "open" ∧ s = "hard"` (or single-level `s!"{if true then "open" else "x"}"`) vs Solution `... ∧ s = s`, `theorem t_lit : g "hard" := ⟨rfl, rfl⟩` -> both extract `'Demo.g': 'def ( s : String ) : Prop := s! "{s!"'`, so static `audit_lean_project_coverage(..., verify_live_lean=False)` passes!
     - **Theorem sig truncation (`static_passed=True`):** Challenge `theorem t_sig : if s!"{s!":="}" = ":=" then False else False := by sorry` vs Solution `... then True else True := by\n  split <;> trivial` -> both extract `'Demo.t_sig': ': if s! "{s!"'`, passing static audit! *(Live `__sameType` rejects both when `verify_live_lean=True`.)*
   - *Fix:* Implement `interp_stack` + char-literal handling inside `_tokenize_lean_with_locs()` matching `strip_lean4_comments_and_strings()`, and add `M40..M41` regression mutants.

### MED (`2`)

2. **`R4-M1` — Incomplete Audited-Input Closure & Binding Coverage for Transitive Local Imports and `comparator.json` (`lean_public_coverage_auditor.py:1408-1411, 1797, 1955`).** *(Reported by `muse` `R4-2`; live-verified on `Lean 4.36.0`)*
   - *Mechanism:*
     1. `_compile_local_module_tree()` (`:1408-1411`) runs `scan_lean4_text(mod_txt, label=mod, require_zero_mathlib=False, allow_context_decls=True)` on transitively imported local modules, uses only `mod_scan["imports"]`, and discards `mod_scan["findings"]`. Neither static comparator mode (`:1894-1901`, checking `sol_imports` only) nor non-comparator mode validates transitive local imports against `proof_files`/`scan_only_files`.
     2. `manifest_files` at `:1797` binds `proof_files + scan_only_files + [verify_axioms_path]`, excluding `Challenge.lean`, `comparator.json`, and transitive local imports from cryptographic audit-log binding. *(Also, at `:1955`, if `proof_files` omits `Solution.lean` while `all_public == set(targets)`, live checking skips `proof_files`.)*
   - *Live-Verified Triggers (`Lean 4.36.0` `RC=0`):*
     - Comparator static + live bypass: Listed `Spec.lean` imports unlisted `Evil.lean` (`attribute [implemented_by evilImpl] evilFlag`, `macro "cheat_m" : term => \`(True)`, `axiom unused_evil : False`); `audit_lean_project_coverage` returns **`passed=True`** in static mode AND **`passed=True, kernel_verified=True, live_kernel_errors=[]`** with `verify_live_lean=True`.
     - Non-comparator live bypass: `Solution.lean` imports unlisted `Evil.lean` (`attribute [extern "c_evil"] evilVal`); `verify_live_lean=True` returns **`passed=True, kernel_verified=True`**.
     - Post-signing tamper: Editing `comparator.json` `permitted_axioms` (`[]` -> `["Classical.choice"]`) after `sign_lean_audit_log()` preserves `audit_log_binding_status="VALID"` and flips `passed` to `True`.
   - *Fix:* Recursively enforce `scan_lean4_text` cleanliness on all transitive non-`Init` local imports in both static and live modes, bind transitive modules + `Challenge.lean` + `comparator.json` into `manifest_files` when present, and ensure `proof_files` are always verified live when `verify_live_lean=True`.

3. **`R4-M2` — `nomatch` Inside `match` Corrupts `alt_stack` and Truncates `theorem_sigs` (`lean_public_coverage_auditor.py:1076-1078`).** *(Independent; live-verified on `Lean 4.36.0`)*
   - *Mechanism:* `extract_public_decls_detailed()` handles `if st in ("match", "nomatch"): alt_stack.append(["await_with", None])`, even though `nomatch a` takes no `with`. Inside a `match` branch, `nomatch a` leaves `"await_with"` atop `alt_stack`, causing the next enclosing `| ...` arm to hit `else: break` (`:1095-1096`) and truncate the extracted theorem signature.
   - *Live-Verified Trigger (`Lean 4.36.0` `RC=0`, `0` warnings, `0` axioms):*
     Challenge `theorem t_nm (a : Empty) (n : Nat) : match n with | 0 => nomatch a | _ => False := by sorry` vs Solution `... | _ => True` -> both extract `'( a : Empty ) ( n : Nat ) : match n with | 0 => nomatch a'`, returning **`static_passed=True`**.
   - *Fix:* Remove `"nomatch"` from the `"await_with"` branch (`if st == "match":`).

### LOW (`1`)

4. **`R4-L1` — Remaining Helper API-Surface Input Guards (`s192_exact_oracles.py:653, 672, 688, 724, 1147-1171`).** *(Reported by `muse` `R4-3`; verified)*
   - `catalan_brute_dyck`, `catalan_first_return`, `roller_coaster_t_dp`/`roller_coaster_t_brute`, and `laurent_norm`/`laurent_add`/`laurent_mul`/`laurent_val_0` lack `_require_true_int` / `_require_fraction` checks (`catalan_brute_dyck(lambda _h: 1, True) -> 1`, `laurent_mul({0: 1.5}, {0: 2}) -> {0: 3.0}`). All internal callers supply clean `int`/`Fraction` inputs.

---

## 5. Checklist Verification Summary & PR Readiness

1. **Exact Math Oracles, `CS-09` Detector, Safe I/O, Reports, & `S192ExactCompanion.lean`:** **PASS — PR-Ready for `Foundation-0/math0`, `quotient-lp-bounds`, & `incentre-lattices`** (`3x -I` `7/7` tests & `--json`/`--live-lean --json` bit-identical, `12/12` `Lean 4.36.0` companion theorems with `0` warnings / `0` `sorryAx` / `0` `Classical.choice`, `AG(4, 2)` 7-spread `8/8` brute-force anchor, `Tutte-Coxeter` `girth=8`, `8,008` `Had.16.3`, `2^16` `A_16`, `STAGE1_VERDICT.json` parity exact, `aletheia audit-check PASS`, `AST_DUP_DEF={}`), with `R4-L1` optional helper-guard polish only.
2. **Lean Public-Theorem Coverage Auditor (`lean_public_coverage_auditor.py`):** **HOLD `Foundation-0/aletheia` PR Transfer (`NEEDS-FIX`, `1H/2M`)** until R5 closes live-verified `R4-H1` (interpolated-string `_tokenize_lean_with_locs()` brace/char tracking), `R4-M1` (transitive local-import scan/binding & `comparator.json`/`Challenge.lean` binding), and `R4-M2` (`nomatch` `alt_stack` truncation).
3. **Post-Audit Hygiene:** `$HOME/.cache/aletheia-snaps/s192_audit/` deleted (`SNAP_DELETED=1`), target directory bit-identical (`a7e2a9b410ef0e71988b81e24ffabf781eb3730d2ac0269630ad721aa62c7ad4`, `TARGET_PARITY_OK=1`), `0` `__pycache__`, `0` GPU/PyTorch/Claude invocations.
