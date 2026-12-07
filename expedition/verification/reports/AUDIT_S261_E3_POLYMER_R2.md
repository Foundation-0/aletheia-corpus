# Blinded External Audit Report — Track S261 / EXP-Q129 Arm 4B (`PolymerLean`, Round 2)

- **Target:** `track-s261-transverse-interpretability/arm4b_polymer_lean/` (`Q129-Arm3-E / E3` `PolymerLean` Pure-`Init` Lean `4.36.0` Theorem Pack)
- **Prior Round:** `R1` (`NEEDS-FIX`, `P0: 0 | P1: 1 | P2: 8`, `verification/reports/AUDIT_S261_E3_POLYMER_R1.md`, `sha256:941aebd7f4985b6fc3ea512f9d2b1ae81a4a6e1b8d853a38d5e58ec1462008ad`)
- **Audit Round:** `R2` (Independent Blinded External Adversarial Re-Audit, `SOP-11` / `H4` Non-Claude, strictly CPU-only / `0` GPU / `0` model weights)
- **Timestamp (UTC):** `2026-12-02T23:16:17Z`
- **Auditor Harness / Model:** `opencode` / `opencode-go/glm-5.3` (invoked via `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli opencode --model opencode-go/glm-5.3 --prompt $HOME/.cache/aletheia-snaps/e3_polymer_r2_audit/r2/prompt.md --log $HOME/.cache/aletheia-snaps/e3_polymer_r2_audit/r2/ext.log --cwd $HOME/.cache/aletheia-snaps/e3_polymer_r2_audit/r2/snap --timeout 900 --scope pure-lean`; `rc=0`, `elapsed=761.6s`, `88` JSON events: `22` steps, `35` RO tool calls [`27` `read`, `8` `shell`], `9` text chunks, `homing=CONVERGING p_fail=0.09 score=+0.82`; `prompt_sha256=8302ad4069dc8e035f598ea51e7f09b5fafc46f44cc4046b86ad66a9dfd692f8`, `raw_log_bytes=1268763`, `raw_log_sha256=85bd10a5141d4d8fd7772a6a2dd7b7c46afc786d7e423bc11d7b208d81bb1ec2`, extracted disk critique `scratch/BLIND_AUDIT_S261_E3_POLYMER_R2.md` `45` lines / `14,521` B `sha256=aadfe4f4ceca93b6ec82d50bc2d4e6aac775cdb7698cc9ff407187f37c745aab`; isolated read-only snapshot `$HOME/.cache/aletheia-snaps/e3_polymer_r2_audit/r2/snap` `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt with `0` model/vendor/tier/CLI names)
- **Audit Verdict:** **`NEEDS-FIX`** (`P0: 0 | P1: 0 | P2: 2` — ALL `9/9` R1 findings [`P1-1` + `P2-1..8`] and the `outlierProtectedM` side-note are verified **CLOSED** mathematically and deterministically with `0 P0 | 0 P1`; all `400` Pure-`Init` Lean `4.36.0` decls / `266` thms, `640/640` full-env `Lean.collectAxioms`, `18/18` live kernel-pinned milestone types, `3x -I` bit-identical parity, isolated `/tmp` standalone export gates, and `aletheia audit-check` PASS. Blinded external R2 flagged `2` minor `P2` verifier-hygiene/defense-in-depth residuals verified on disk: `F1` residual internal `S263 R2` comment at `verify_polymer_lean.py:1840` & expedition label `"Arm 4B"` at `:2825,2834`, and `F2` standalone needle scan checking only `README.md`/`LICENSE`/`verify_polymer_lean.py`/`lean/**` rather than scanning `arm_dir` for leftover internal files.)

---

## 1. Audited Snapshot SHA-256 Manifest (`16` Files, `9,745` Lines, `0` `.lake` / `__pycache__` / ELF / Symlinks / CRLF)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `LICENSE` | 202 | 11,346 | `e440f1aac108d8ca7f86748bf9673be3d4a50b62e32a827e36938996b46dbf7a` |
| `PREREG_Q129_ARM4B_POLYMER.md` | 47 | 7,200 | `2f93a958039079681432d19763293a7872bcec5575af4a6049f0ffb3dbb86229` |
| `README.md` | 55 | 7,933 | `86e05db80cb922a449765a811de5ae44ba482c2309a5ddad89cb8dd2c7320f2c` |
| `STAGE1_REPORT.md` | 52 | 4,898 | `6788001c0769942314fa2a834d466c79def66433a61eb76f79c11bfba524699a` |
| `STAGE1_VERDICT.json` | 217 | 8,880 | `d3892f1bf6d0d10a6fcdc0d479b37d2e2e64ed09dbe1b8b9c1192a905771198c` |
| `lean/PolymerLean.lean` | 9 | 434 | `a1acba8d800a6842993477a0f12bd9bfa3d6f0a51fe92004ec68c9fc6cbf00e2` |
| `lean/PolymerLean/AffineBiasCollapse.lean` | 484 | 28,106 | `9eef0a9429cbca134b916720c1bd74e26976f09d3bacd7c84b9af1bb14d3e25a` |
| `lean/PolymerLean/FieldQ.lean` | 2,052 | 93,516 | `d9971f5fa09f03dd13a59a511064cda34d3cc37d0c8009c8c6cfd49a38d43064` |
| `lean/PolymerLean/NonergodicBeliefSimplex.lean` | 649 | 34,853 | `4a552ec3789b935accb2b6a35ec44ab6eefd328bde20590d737d353097f2a7ea` |
| `lean/PolymerLean/PeriodicHarmonicQuantizationWarp.lean` | 1,359 | 86,259 | `e5999ab64144f065e18c96b757191c15594d36fa55feb2b2fe294ada44f8bb30` |
| `lean/PolymerLean/PrefixAttentionBypass.lean` | 796 | 46,628 | `aa0805a38b72dc8b596dc1baa53b9d183c3344d576a3da1e9dfa4d02b8763fd5` |
| `lean/VerifyAxioms.lean` | 404 | 18,797 | `b96581e2665a714f77ea7e7983912da7fd981d927d71cd848342163840014b3d` |
| `lean/lake-manifest.json` | 6 | 143 | `0b55a9fe74311282e1c99739149160f8aee4eb684d7cc2bcad65280ab68edf64` |
| `lean/lakefile.toml` | 9 | 209 | `4bacb3e37d38394488657f04289253688e2cbcadd0b258698ae5b1e771ef8fae` |
| `lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `verify_polymer_lean.py` | 3,403 | 168,815 | `39e6981497cb3e5453b7aad43ccde5592521282562fcb16589c3067816690cde` |
| **Source vs. Snapshot Parity** | 16 | — | `EXACT_PARITY=True` (`16/16` exact byte parity) |

- **Sealed Parent Track Anchors (Verified Untouched):**
  - `track-s261-transverse-interpretability/PREREG_Q129.md`: `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55`
  - `track-s261-transverse-interpretability/PRIOR_ART_AND_GAP_AUDIT_Q129.md`: `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c`

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **3x Isolated Python Parity (`PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_polymer_lean.py --check --test`):**
  - **PASS (`RCs=0/0/0`, `STDERR_LEN=0`)**, **BIT-IDENTICAL** stdout (`sha256: 6dcb9415dc61759ed3dcaae0a9841106f4b24c81f70e63d3abe86f3bf69ba562`).
  - `check`: `anchor_mode="expedition"`, `axiom_verification_mode="live_lean_isolated_tmp"`, `decls=400`, `theorems=266`, `live_audited_decls=400`, `full_env_constants=640`, `milestone_pins=18`, `r5_scientific_passed=4`, `overall_pass=true`, `payload_sha256="dd557be7ba59669e8c853ebcd4c51adbdb99346d030063287862efe84ee25e50"`.
  - `test`: `negative_tamper_controls_passed=28` (`T1_TAMPER_SORRY_STATIC`..`T28_SCIENTIFIC_CONTROLS_4OF4`).
- **Live `/tmp` Lean `4.36.0` Kernel & AST Verification (executed inside `verify_polymer_lean.py`):**
  - Isolated `/tmp` `lake build` (`RC=0`, `0` warnings, `packages=[]`), `lake env lean VerifyAxioms.lean` (`RC=0`, `400/400` `<= [propext, Quot.sound]`: `278` zero-axiom, `36` `propext`-only, `2` `Quot.sound`-only, `84` `[propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`/`Lean.trustCompiler`), full-env `Lean.collectAxioms` (`640/640` constants, `0` unaudited, `0` forbidden), `18/18` live kernel-pinned milestone types (`STAGE1_VERDICT.json:128-145`).
  - `ast.walk(ast.parse(verify_polymer_lean.py))`: **`ast_nodes_audited=24708`**, **`pure_q_functions_audited=19`** (`STAGE1_VERDICT.json:88,91`).
- **Isolated `/tmp` Standalone Copy (`PREREG_Q129_ARM4B_POLYMER.md`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md` stripped):**
  - `--standalone --generate` -> **`RC=0`** (`anchor_mode="standalone"`, `decls=400`, `theorems=266`, `live_audited_decls=400`, `full_env_constants=640`, `milestone_pins=18`, `r5_scientific_passed=4`, `overall_pass=true`, `payload_sha256="71581231a26504025969a56e2e0d8c4e23d16b694b969a14ab4fe6ddd57b4052"`).
  - `--standalone --check --test` -> **`RC=0`** (`28/28` negative tamper controls + `4/4` R5 sci).
  - Standalone `README.md`, `LICENSE`, `lean/**`, and generated `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` contain `0` internal IDs (`EXP-Q129`, `Q129`, `Track S261`, `track-s261`, `arm4b_polymer_lean`, `aletheia`). *(Note: `verify_polymer_lean.py` itself retains only the expedition-mode parent anchor filenames `PREREG_Q129.md`/`PRIOR_ART_AND_GAP_AUDIT_Q129.md`/`PREREG_Q129_ARM4B_POLYMER.md` required when `expedition` mode runs, plus the residual `F1` strings noted below.)*
  - `--require-expedition-anchors --check` -> **`RC=2`** (`VERIFICATION_ERROR PREREG_ANCHOR_MISSING`).
  - `--static-lean --check` (vs live standalone verdict) -> **`RC=2`** (`VERDICT_PARITY_MISMATCH`); `--static-lean --generate --check` -> **`RC=1`** (`axiom_verification_mode="static_only_unverified_live"`, `overall_pass=False`).
  - `aletheia audit-check` on `/tmp` standalone copy (`--scripts verify_polymer_lean.py --lean-audit --allow-project-import PolymerLean --safety-scan --include-host-hygiene`) -> **`PASS`** (`15` files, `7` Lean, `r4=1/1`, `0` findings).
- **Expedition Target `aletheia audit-check` (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4b_polymer_lean --scripts verify_polymer_lean.py --lean-audit --allow-project-import PolymerLean --strict-ancestors --safety-scan --include-host-hygiene`):**
  - **`PASS`** (`passed=True`, `files_scanned=16`, `py_files_scanned=1`, `json_files_scanned=2`, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `lean_files_checked=7`, `lean_findings_count=0`, `lean_notices_count=0`, `ancestor_permission_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `crlf_count=0`, `pycache_count=0`, `symlink_count=0`).

---

## 3. Verification of Round 1 Findings Closure (`9/9` + Side-Note)

| Prior ID | Scope & R1 Defect | R2 Status | Cross-Checked Evidence (`file:lines`) |
| :--- | :--- | :---: | :--- |
| **`P1-1`** | `FP` conjunct in `full_mask_or_full_prefix_zero_conflict` used `F.sub_self _` on identical `v_pref_tgt` | **CLOSED** | `PrefixAttentionBypass.lean:60-76` defines `patchPrefixValues`, `fullPrefixPatchSet`, `IsPrefixTransportAligned`; `prefix_subset_patch_conflict_exact` (`:291-351`) & `prefix_subset_patch_zero_iff` (`:361-471`) prove exact decomposition and iff characterization; `full_mask_or_full_prefix_zero_conflict` (`:483-532`) derives the `FP` zero-conflict and readout-equality conjuncts from `hfp` via `prefix_subset_patch_conflict_exact` (`0` `F.sub_self` in `PrefixAttentionBypass.lean`). Witness `prefix_bypass_2anchor_witness_q` (`:599-794`) proves `twoAnchorVDonor ≠ twoAnchorVTgt` (`:658-665`, `(7, -5)` orthogonal coords) & `IsPrefixTransportAligned` (`:666-678`). Synced with `MILESTONE_TYPE_PINS` (`verify_polymer_lean.py:228-274`), exact-`Q` oracle (`:2112-2198`, incl. misaligned donor `1/3`), `README.md:12`, `PREREG_Q129_ARM4B_POLYMER.md:26,38`, `STAGE1_REPORT.md:30`, `STAGE1_VERDICT.json:39-50`. |
| **`P2-1`** | Inert expedition literals inside `verify_polymer_lean.py` | **CLOSED** *(w/ `F1`, `F2`)* | Fragmented `STANDALONE_INTERNAL_NEEDLES` (`:496-504`), dynamic `_parse_expedition_addendum_meta` (`:2571-2575`), and `T24` self-scan (`:3246-3248`) strip all needle strings (`Track S261`, `EXP-Q129`, `arm4b_polymer_lean`, `SOP-12`, `Portal 362`, `Projects/expedition`, `aletheia`). See `F1`/`F2` below for two residual `P2` hygiene/scope items. |
| **`P2-2`** | `ast.Constant` float literals not strictly rejected outside helpers | **CLOSED** | `_audit_python_source_ast` (`:2470-2503`) enforces `AST_FLOAT_LITERAL` outside `_check_finite_nonneg_zero_float` and `parse_json_strict_allow_finite_float`, plus `AST_COMPLEX_LITERAL` and `AST_BANNED_FLOAT_CALL`; `T18` covers all probes (`:3162-3177`). |
| **`P2-3`** | `ast.Pow` (`**`) not explicitly banned alongside `ast.Div` | **CLOSED** | `verify_polymer_lean.py:2496-2497` enforces `AST_BANNED_POW` on `ast.Pow`, alongside `ast.Div`, `AugAssign` `/=`/`**=`, banned `pow`/`__pow__`, and `T18`/`T19` probes (`:3162-3189`). |
| **`P2-4`** | Syntactic vacuity screen scope & contradictory constant coverage | **CLOSED** | `_has_vacuous_domain_binder` (`:1139-1174`) adds `F.lt x x`, `x < x`, `F.le F.one F.zero`, `F.zero = F.one`, `qZero = qOne`, `true = false`; `T12` expands to `11` probes (`:3075-3089`); docstrings (`:1140-1148,1177-1178`) scope static checks as syntactic with semantic non-vacuity anchored by `18` live pins + rational witnesses. |
| **`P2-5`** | `lex_clean_lean_source` checked `/-` before strings | **CLOSED** | `verify_polymer_lean.py:851-1048` orders `«...»` (`:874`), raw `r"..."`/`r#"..."#` (`:888`), interpolated `ident!"..."` w/ `interp_stack` (`:911`, hole resume `:1006-1041`), standard `"..."` (`:945`), and char literals (`:966`) before `--`/`/-`; `T4` tests all cases (`:2980-3008`). |
| **`P2-6`** | `LICENSE:189` unfilled copyright template line | **CLOSED** | `LICENSE:189` updated to `Copyright 2026 Moissanite Labs`; canonical Apache-2.0 text (`:1-202`) verified intact. |
| **`P2-7`** | Missing explicit standalone export note in `README.md` | **CLOSED** | `README.md:34-36` instructs public exporters to omit `PREREG_*.md` and regenerate `STAGE1_*` with `--standalone --generate` before `--standalone --check --test`. |
| **`P2-8`** | Symmetric regrouping oracle reduced `ORACLE_M1_REGROUP` to `0 == 0` | **CLOSED** | `verify_polymer_lean.py:1997-2034` tests non-product `P = [[1/10, 2/10], [3/10, 4/10]]`, `f = [[2, 1], [5, 4]]`: exact `Delta_between = -275/168 = Delta_within != 0` (`ORACLE_M1_REGROUP_NONZERO` + `ORACLE_M1_REGROUP`), matching `STAGE1_VERDICT.json:21-22` and `STAGE1_REPORT.md:28`. |
| **Side-note** | `outlierProtectedM` self-division in `PeriodicHarmonicQuantizationWarp.lean` | **CLOSED** | `PeriodicHarmonicQuantizationWarp.lean:1321-1357` factors out `def outlierProtectedM := qField.div (qOfInt 10) (qOfInt 10)` representing dynamic rescaling (`10/10 = 1`), proves `herr_ne ≠ 0` (`:1347-1351`), and preserves genuine `100x` vs. `1x` separation (`R5_S4`). |

---

## 4. Round 2 Enumerated Findings (`P0: 0 | P1: 0 | P2: 2`)

### `[P0]` Critical — 0 Findings
None. Live Lean `4.36.0` (`400/400` decls `<= [propext, Quot.sound]`, `640/640` full-env `Lean.collectAxioms`, `18/18` kernel-pinned milestone signatures, `packages=[]`), `3x -I` bit-identical parity, isolated `/tmp` standalone gates, `4/4` R5 scientific controls, `28/28` adversarial tamper controls, and `aletheia audit-check` all PASS cleanly.

### `[P1]` Significant — 0 Findings
None. All `9/9` R1 findings are verified closed in substance, proof structure, oracle math, AST enforcement, lexer ordering, and prose/report parity.

### `[P2]` Minor / Hygiene / Defense-in-Depth — 2 Findings

| ID | File:Lines | Cause & Evidence (Router Cross-Checked) | Impact | Recommended Fix |
| :--- | :--- | :--- | :--- | :--- |
| **F1** | `verify_polymer_lean.py:1840, 2825, 2834` | Residual internal track/arm strings inside `verify_polymer_lean.py`: comment `# Live kernel-pinned milestone signature verification (S263 R2 pattern)` (`:1840`) references cross-track ID `S263 R2`, and expedition-mode report templates hardcode `Arm 4B` (`:2825`) / `Arm-4B` (`:2834`). *(Anchor filenames `PREREG_Q129.md`, `PRIOR_ART_AND_GAP_AUDIT_Q129.md`, `PREREG_Q129_ARM4B_POLYMER.md` at `:2590-2621,2671` are functionally required in `expedition` mode and are NOT emitted in `standalone` mode.)* | Cosmetic/hygiene only: neither string appears in standalone `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` outputs, and all `STANDALONE_INTERNAL_NEEDLES` (`T24`) are absent. | Replace `(S263 R2 pattern)` at `:1840` with generic phrasing and replace `Arm 4B` / `Arm-4B` at `:2825,2834` with `{verdict['arm']}` / generic wording (plus optionally add `"S263"` to `STANDALONE_INTERNAL_NEEDLES` if desired). |
| **F2** | `verify_polymer_lean.py:2662-2668, 2539-2558`; `README.md:34-36` | In `standalone` mode, `verify_polymer_lean.py:2662-2668` scans only `README.md`, `LICENSE`, `verify_polymer_lean.py`, and `lean/**` against `STANDALONE_INTERNAL_NEEDLES`, whereas `audit_workspace_and_self_hygiene` (`:2539-2558`) scans all files in `arm_dir` only for `LEAK_NEEDLES` (`/home/`, `/Users/`, `backward(`). If a standalone exporter forgets to delete `PREREG_Q129_ARM4B_POLYMER.md` (or leaves a stray note in `arm_dir`), `--standalone --check` still passes. | Defense-in-depth packaging gap only: standalone *generated* `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` remain completely needle-free, and `README.md:36` explicitly documents manual removal. | In `anchor_mode == "standalone"`, also check all non-generated files in `arm_dir` (or explicitly fail if `PREREG_Q129_ARM4B_POLYMER.md` / any file containing `STANDALONE_INTERNAL_NEEDLES` remains present). |

---

## 5. Module-by-Module Status & External Provenance

| Component | Scope / Counts | R2 Status |
| :--- | :--- | :--- |
| **`lean/lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `PolymerLean.lean`** | `packages=[]`, `leanprover/lean4:v4.36.0`, Apache-2.0, Pure-`Init` imports only | **CLEAN** |
| **`lean/VerifyAxioms.lean`** | `400` `#print axioms` lines (`L5–404`); 1-to-1 match with `400` public decls; `0` forbidden axioms | **CLEAN** |
| **`lean/PolymerLean/FieldQ.lean`** | `228` decls / `181` thms | **CLEAN** |
| **`lean/PolymerLean/NonergodicBeliefSimplex.lean`** | `45` decls / `20` thms + asymmetric regrouping oracle (`-275/168 != 0`) | **CLEAN** |
| **`lean/PolymerLean/AffineBiasCollapse.lean`** | `24` decls / `13` thms | **CLEAN** |
| **`lean/PolymerLean/PrefixAttentionBypass.lean`** | `29` decls / `11` thms (`P1-1` closed via `patchPrefixValues`, `IsPrefixTransportAligned`, `prefix_subset_patch_conflict_exact`, `prefix_subset_patch_zero_iff`, non-tautological `full_mask_or_full_prefix_zero_conflict`, `twoAnchorVDonor ≠ twoAnchorVTgt`) | **CLEAN** |
| **`lean/PolymerLean/PeriodicHarmonicQuantizationWarp.lean`** | `74` decls / `41` thms (`outlierProtectedM` cleaned; `100x` vs `1x`) | **CLEAN** |
| **`verify_polymer_lean.py` (§1–§10)** | `3,403` lines, `24,708` AST nodes, `19` pure-`Q` funcs, `4/4` R5 sci, `28/28` neg/tamper controls, `3x -I` bit-identical (`6dcb9415...`), live `/tmp` Lean `400/400` + `640/640` full-env + `18/18` pins, `audit-check` PASS (`16` files, `0` findings) | **NEEDS-FIX (`F1`, `F2` — `P2` only)** |
| **Docs & Packaging (`README.md`, `LICENSE`, `STAGE1_*`, `PREREG_*`)** | All `16/16` file SHA-256s and numeric metrics exact-matched (`P2-6`, `P2-7` closed) | **CLEAN** |

- **External Critique Disk Artifact:** `scratch/BLIND_AUDIT_S261_E3_POLYMER_R2.md` (`45` lines, `14,521` B, `sha256:aadfe4f4ceca93b6ec82d50bc2d4e6aac775cdb7698cc9ff407187f37c745aab`, `aletheia audit-check --safety-scan --include-host-hygiene` `PASS`).
- **Router Disposition:** Zero `P0` and zero `P1` defects remain (`9/9` R1 findings verified closed). Pending coordinator decision, either apply the surgical `P2` cleanup for `F1`/`F2` in `verify_polymer_lean.py` (`+` quick re-verify) or record a coordinator waiver for the `2` minor `P2` hygiene/defense-in-depth items before Wave C3 shipment.
