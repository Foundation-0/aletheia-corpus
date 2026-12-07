# Blinded External Audit Report (R1): `EXP-PURE-INIT-AXIOM-TOMOGRAPHY`

- **Audit Round:** R1 (Independent Blinded Cross-Architecture Audit)
- **Target Study:** `$HOME/Projects/expedition/studies/pure_init_axiom_tomography/`
- **Date (UTC):** `2026-12-03`
- **Verdict:** **`FAIL` (`REVISE` — `P0 = 0 | P1 = 10 | P2 = 7`)**
- **Study Artifacts Audited (Unmodified):**
  - `STUDY_REPORT.md`: `sha256:b96c83a307d0a36dbdc2d4eebb2507767523725d3217932496e893197b052d3f`
  - `STAGE1_VERDICT.json`: `sha256:ea83b226eb82d715fb9a7e1d98ddf51e90627b9c0a65ae9e2e7d0dfa4e3b68fd`

---

## 1. External Reviewer Provenance & Snapshot Isolation

- **External CLI / Model:** `hermes` (`v0.23.4`, Nous Portal flat-rate subscription lane) running **`tencent/hy4`** (`HERMES_IGNORE_RULES=1`, zero Claude, zero paid API credits)
- **Wrapper Invocation:** `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model tencent/hy4 --prompt .../r1_prompt.md --log .../r1_hermes.log --cwd .../r1 --timeout 900`
- **External Run Outcome:** `rc = 0`, `elapsed = 883.5s`, `17,580 B` output (`session_id: local-3ac36e52568653ed9720707c55223418fa52fbbfa05fe09f0f2f83046665c6c1`), external counts `P0=0 P1=10 P2=7` (`VERDICT: FAIL`)
- **Blindness Check:** Prompt verified clean (`BLINDNESS_CLEAN=1`; zero vendor/model/tier/CLI names or internal workflow IDs)
- **Snapshot Isolation & Cleanup:** Executed over isolated read-only snapshot `$HOME/.cache/aletheia-snaps/pure_init_tomo_audit/r1/` (`PYTHONDONTWRITEBYTECODE=1`, `.lake/` and `__pycache__/` excluded, `chmod -R a-w`); raw critique archived to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PURE_INIT_TOMO_R1.md` and snapshot fully deleted (**`SNAP_GONE=1`**).

---

## 2. Independent Deterministic Verification Results

All deterministic gates were re-executed independently against `$HOME/Projects/expedition/studies/pure_init_axiom_tomography/` (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, isolated temporary Lake directory for Lean compilation):

| Deterministic Check | Command / Scope | Observed Result |
|---|---|---|
| **Lean 4.36.0 Toolchain** | `lean --version` | `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` |
| **Isolated `lake build` & Warnings** | `lake build` + `lake env lean -DwarningAsError=true PureInitTomo.lean` | `LAKE_BUILD_RC=0`, `WARN_AS_ERR_RC=0` |
| **All-Theorem `#print axioms`** | `lake env lean VerifyAxioms.lean` | `VAX_RC=0`, **`91/91`** `PureInitTomo.*` verified (`28` zero-axiom `[]`, `32` `[propext]`, `31` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`) |
| **Kernel Checker (`--fresh`)** | `lake env leanchecker --fresh PureInitTomo` & `VerifyAxioms` | `LC_FRESH_SPEC_RC=0`, `LC_FRESH_VAX_RC=0` |
| **`3x -I` Test Suite Parity** | `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `tests/test_pure_init_tomo.py` | `RC=0` across all 3 modes (`11/11` tests `OK`, `0` bare `assert`s) |
| **`3x -I` Verifier Parity** | `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `src/verify_study.py --check` | `RC=0` across all 3 modes (`CHECK_OK mode=static overall_pass=True`) |
| **Live-Lean Verifier Parity** | `python3 -I -B src/verify_study.py --live-lean --check` | `RC=0` (`CHECK_OK mode=live overall_pass=True`) |
| **Mutation Testing (`aletheia mutate`)** | `python3 -B -m aletheia mutate src/verify_study.py --work-root ... --test-cmd "python3 -I -B tests/test_pure_init_tomo.py" --max-mutants 0 --workers 4 --json` | **`165 / 165` (`100.0%`)** killed, `0` survivors, `truncated=false`, `null_mutant=passed` |
| **Hygiene & Static Lean Audit** | `aletheia audit-check ... --safety-scan --lean-audit --allow-project-import PureInitTomo --json` | `PASS` (`0` findings across `17` files, `6` `.py`, `6` `.json`, `2` `.lean`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare `assert`s) |
| **Artifact SHA-256 Anchors (`10/10`)** | All `10` digests in `STAGE1_VERDICT.json:72-83` | `10/10` exact byte match |
| **Raw JSON Cross-Derivation** | `data/*.json` vs `STAGE1_VERDICT.json` & `STUDY_REPORT.md` | Arm A `180` probes / `18` families (`125` clean: `48` `[]`, `18` `[propext]`, `59` `CLEAN_PURE_INIT`; `49` `Classical.choice`; `5` `native_decide`; `1` `sorryAx`; `10/10` R5 caught; `179/179` `--fresh RC=0`); Held-out 60 `56/57` rescued (`19` `[]`, `3/3` NC + `h14_03` refused); `wc-spec` R01–04 `0` choice-only across `5` files & Stage-4 `3,788` verdicts -> `15/15` `V4.had4` rescued; P395 MIT `3` baseline + `11/12` rescued (`14/15`, `6` `[]`, `su2_two_axis_det_zero` unrescued) |
| **Live Spot-Checks (`rescue_pure_init_proof` & Lean)** | Live re-run on `h02_01_and3_bare`, `h13_05_decide_list_mem_nat`, `h14_03_classical_propdec_nat`, `h16_01_nc_abstract_em`, `su2_axis_moment_pauli_weights`, `k3_lt_3_witness_certificate`, `su2_two_axis_det_zero`; live `#print axioms` on `Int.instLinearOrderPackage` & `BEq Int` | All 7 rewriter spot-checks reproduced exact saved status/rule/`leanchecker_rc=0`; Lean 4.36.0 confirmed `Int.instLinearOrderPackage` and `(x == y)` on `Int` depend on `[propext, Classical.choice, Quot.sound]` |

---

## 3. Verified Findings (`P0 = 0 | P1 = 10 | P2 = 7`)

Every external finding was independently verified against the source files, Lean files, and raw JSON data. No `P0` fabrication, mocked execution, statement-tampering escape inside the pipeline, or R5 escape was found (`0` R5 escapes). However, **`10` `P1`** material verification/claim discrepancies and **`7` `P2`** hardening/documentation gaps require revision before sign-off.

### `P1` Blocking Findings (`10`)

1. **`P1-1` — Hardcoded / Unimplemented Live GitHub API License Verification & Missing Raw P395 Source (`src/run_rewriter_benchmarks.py:592-601, 657-658`, `src/verify_study.py:307-316`, `STUDY_REPORT.md:6`):**
   - `run_rewriter_benchmarks.py:592-601` emits `license_spdx="MIT"`, `is_private=False`, `license_verified_live_gh_api=True`, `zero_null_license_repos_touched=True`, and `zero_agpl_repos_touched=True` as literal constants; `src/` contains zero HTTP/`gh`/GitHub API calls.
   - `run_rewriter_benchmarks.py:657-658` references `data/_p395_su2_ade_mit_source.lean`, which is absent from the study directory (silently skipped via `if mit_src.is_file():`), leaving `provenance.source_file_sha256` (`f241d483...`) unverifiable from shipped files (though all `15` `original_decl` strings are stored in `data/p395_mit_sample_audit.json`).
   - `STUDY_REPORT.md:6` overstates that the audit `"strictly verified license == 'MIT' (is_private == false) live via GitHub API"`.

2. **`P1-2` — `Int.instLinearOrderPackage` Claimed in `STUDY_REPORT.md` Without Dataset Backing (`STUDY_REPORT.md:23, 27`, `src/axiom_tomography.py:588-595`, `data/axiom_tomography_matrix.json`):**
   - `STUDY_REPORT.md:23` states live `#print axioms` confirmed `Int.instLinearOrderPackage` alongside `Nat.instLawfulEqOrd`, `Int.instLawfulEqOrd`, and `List.filter_eq_nil_iff`.
   - `src/axiom_tomography.py:588-595` (`init_root_names`) queries only `6` roots and omits `Int.instLinearOrderPackage`; `"Int.instLinearOrderPackage"` does not appear anywhere in `data/axiom_tomography_matrix.json` or `src/*.py`.
   - While independent live Lean 4.36.0 testing confirmed `Int.instLinearOrderPackage` and `BEq Int` indeed depend on `[propext, Classical.choice, Quot.sound]`, the study failed to record this probe in its tomography data.

3. **`P1-3` — `verify_study.py --check` Static Mode & `evaluate_study(run_live_lean=False)` Are Fail-Open (`src/verify_study.py:582-587, 646-654`, `STUDY_REPORT.md:105`):**
   - Without `--live-lean`, `verify_study.py --check` (`lines 652-653`) checks only `6` keys (`arm_a_tomography`, `arm_b_heldout_60`, `arm_b_wcspec_live`, `arm_b_p395_mit`, `arm_c_lean_static`, `artifact_sha256`), leaving `overall_pass`, `kill_gates`, `arm_c_lean_live`, `arm_d_hygiene`, `verification_scope`, `execution_envelope`, `experiment_id`, and `schema` unchecked against `STAGE1_VERDICT.json`.
   - Additionally, `evaluate_study(..., run_live_lean=False)` (`lines 582-587`) sets `overall_pass = True` while `kill_gates["KG4_lean_70plus_pure_init_fresh_certified"]` is `False` (violating `overall_pass == all(kill_gates.values())`).

4. **`P1-4` — `parse_finite_float` Underflow / `-0.0` & `JSONDecodeError` Domain Wrapping (`src/lean_kernel_utils.py:80-99`, `src/verify_study.py:62-74`):**
   - `parse_finite_float` docstring (`lean_kernel_utils.py:81`) explicitly promises rejecting `"non-zero underflow to 0.0"`, yet its body (`lines 82-84`) only checks `math.isfinite(val)`. Verified live: `parse_finite_float("1e-999")` returns `0.0`, `parse_finite_float("-0.0")` returns `-0.0`, and `strict_json_eq(-0.0, 0.0)` returns `True`.
   - `load_json_strict` (`lines 87-99`) does not wrap `json.JSONDecodeError` or `UnicodeDecodeError` in `GuardError` (note: current study JSONs contain no float literals, so dataset parity is unaffected).

5. **`P1-5` — `validate_wcspec_benchmark` Fail-Open Gaps & Unbacked R01–04 Hardcoded Summary (`src/verify_study.py:252-304`, `src/run_rewriter_benchmarks.py:305-494`):**
   - `validate_wcspec_benchmark` reads `r_choice` without enforcing `r_choice == 0`, never inspects `per_round` (`present is True`, `len(per_round) == rounds_scanned`), checks `s4_scanned >= 1000` (not `3788`), skips `leanchecker_fresh_rc == 0` if `s4_rescued == 0`, and line 281 uses `rec.get("output_axioms", [])` (defaulting a missing `output_axioms` field to `[]` instead of failing closed).
   - `rounds_01_to_04_eval_audit.honest_explanation` (`run_rewriter_benchmarks.py:473-477`) is a hardcoded string claiming `"All 120 wc-spec Round 01-04 unseen evaluation signatures contain 0 ∧, 0 ∨, 0 ↔, and Gemma-4-31B emitted 0 grind, 0 by_cases, 0 native_decide"` with no code in `src/` scanning those 120 signatures or R01–04 proof texts.

6. **`P1-6` — `validate_mit_audit` Skips Per-Lemma `leanchecker_rc == 0`, Defaults Missing `output_axioms`, & Skips Summary Cross-Checks (`src/verify_study.py:307-353`):**
   - Allows `1 <= len(lemmas) <= 15` (`line 318`) instead of `== 15`.
   - Rescued MIT lemmas are never required to have `leanchecker_rc == 0` (unlike held-out `:217-220` and `wc-spec` `:285-288`), and line 332 uses `lm.get("output_axioms", [])` (missing key defaults to `[]`).
   - Leaves `sample_size`, `baseline_choice_infected`, `post_tau_pure_init_clean`, `upgraded_to_zero_axioms`, `leanchecker_fresh_certified_count`, and `provenance.license_verified_live_gh_api` unchecked against raw rows.

7. **`P1-7` — `validate_tomography_matrix` & `validate_heldout_benchmark` Incomplete Raw-Row Enforcement (`src/verify_study.py:77-249`):**
   - `validate_tomography_matrix` (`77-183`) aggregates solely from `row["status"]` and `row["pure_init_clean"]` without verifying consistency against `row["axioms"]`, `row["forbidden_axioms"]`, `row["has_classical_choice"]`, `row["has_native_decide_axiom"]`, or per-probe `leanchecker_fresh_rc`; does not check `probe_count_certified == total - sorry_cnt`; does not check `init_choice_contagion_roots`; and checks `>= 150 / >= 15 / >= 10` rather than `180 / 18 / 10`.
   - `validate_heldout_benchmark` (`186-249`) verifies only `3` of `10` `summary` fields against raw rows and accepts `cons_rescued >= 50`.

8. **`P1-8` — `arm_c_lean_live` Distribution Unverifiable in Static Mode & `[Quot.sound]`-Only Mislabeling (`src/verify_study.py:390, 443-452`, `STAGE1_VERDICT.json:43-55`):**
   - `run_live_lean_certification:447-452` increments `propext_quot_theorems` (`quot_cnt`) for any non-`[]` non-`["propext"]` axiom list, mislabeling a `[Quot.sound]`-only theorem. (Actual live `VerifyAxioms.lean` output verified exact counts `28 []`, `32 [propext]`, `31 [propext, Quot.sound]`, `0` `[Quot.sound]`-only.)
   - `validate_lean_package_static:390` enforces only `>= 70` unindented `^theorem` declarations, and no static `data/` artifact stores the `91`-theorem axiom counts for static `--check` verification.

9. **`P1-9` — Overstated Formalization Claims for Section 2 Theorems (`lean/PureInitTomo.lean:269-476`, `STUDY_REPORT.md:75`):**
   - `PureInitTomo.lean:462-464` `statement_invariance_soundness` is `Eq` substitution (`h_inv ▸ h_cert`), and `:470-476` `tau_rescue_cert_sound` bundles it with `pure_init_no_*` lemmas over a standalone 6-constructor `AxiomKind` inductive (`lines 269-286`) disconnected from Python `verify_statement_preserved`, `pure_init_rewriter.py`, `#print axioms`, or `leanchecker`. `STUDY_REPORT.md:75` describes this without clarifying that it models only abstract rank/equality algebra.

10. **`P1-10` — `extract_theorem_header` / `verify_statement_preserved` Depth-0 `:=` Vulnerability (`src/lean_kernel_utils.py:258-312`):**
    - `extract_theorem_header` (`lines 274-298`) stops at the first depth-0 `:=` after `theorem|lemma <name>`. Verified live: `verify_statement_preserved("theorem bar : let x := 1; x = 1 := by rfl", "theorem bar : let x := 1; True := by trivial")` returns `True`.
    - No shipped theorem is affected because `rescue_pure_init_proof` (`src/pure_init_rewriter.py:501-505, 572`) reuses the original `header` verbatim and none of the shipped theorems use depth-0 `let ... :=` in their statement type, but the standalone guard is vulnerable to callers passing untrusted `candidate_src`.

### `P2` Minor / Hardening Findings (`7`)

1. **`P2-1` — Imprecise Axiom-Set Label in `STUDY_REPORT.md:13`:** Reports `59` `[propext, Quot.sound]` and `49` `Classical.choice`; raw `data/axiom_tomography_matrix.json` has `58` `[propext, Quot.sound]` + `1` `[Quot.sound]` (`p17_08_funext`), and `48` `[propext, Classical.choice, Quot.sound]` + `1` `[Classical.choice]` (`p18_01_r5_classical_choose`). Status counts (`125` clean, `59` `CLEAN_PURE_INIT`, `49` `LEAK_CLASSICAL_CHOICE`) are exact.
2. **`P2-2` — Stale Docstring Count in `lean/PureInitTomo.lean:7-10, 266`:** Comments state `"88 theorems across three sections (30 / 24 / 34)"` and `"24 Theorems"` in Section 2, whereas actual theorem count is `91` (`30 / 27 / 34`), matching `VerifyAxioms.lean`.
3. **`P2-3` — Lexer Edge Cases in `src/lean_kernel_utils.py:146-245`:** `strip_lean_comments_and_strings` does not parse interpolated strings `s!"{...}"` / `ident!"{...}"` (`scan_static_forbidden_tokens('s!"{sorry}"') == []`) and lacks a word boundary on raw string `r"` (`hr"x"` strips to `'h    '`).
4. **`P2-4` — Static Scan & Redundant Return Flag Hardening (`src/lean_kernel_utils.py:31-47`, `src/pure_init_rewriter.py:538, 560, 625, 645`):** `FORBIDDEN_STATIC_TOKENS` omits `Classical.*` and `native_decide`; tomography probes skip static token scanning (relying on `#print axioms`); `RewriteResult.statement_preserved` is hardcoded `True` at all 4 return sites (though `verify_statement_preserved` is strictly enforced via `require` at `:574` and `:602`).
5. **`P2-5` — Unit Test Coverage Gaps (`tests/test_pure_init_tomo.py`):** Missing tests for `1e-999` underflow, `-0.0`, `JSONDecodeError`, `s!"{...}"`, `let`-in-type `verify_statement_preserved`, non-`arm_a` tampering in static `--check`, and non-mocked `parse_print_axioms` on real `lean` output (`test_run_live_lean_certification_mocked_all_guards` mocks `cmd_runner`).
6. **`P2-6` — Incomplete SHA-256 Anchoring & Hygiene Receipt (`STAGE1_VERDICT.json:72-83`, `src/verify_study.py:475-509`):** `artifact_sha256` covers `10/17` files, omitting `src/verify_study.py`, `tests/test_pure_init_tomo.py`, `lean/{lakefile.toml,lake-manifest.json,lean-toolchain}`, `STAGE1_VERDICT.json`, and `STUDY_REPORT.md`; `validate_directory_hygiene` scans host-path needles without secret regexes.
7. **`P2-7` — Duplicate Stage-4 `task_id` / `theorem_name` Pairs & Model-Name Wording (`data/wcspec_live_rescue.json`, `STUDY_REPORT.md:64`):** `15` Stage-4 records cover `13` unique `task_id` / `theorem_name` values (`s4_had4_involution_scale_s214` ×2 and `s4_had4_involution_scale_s247` ×2 from distinct `_api_cache_*.jsonl` rollouts), unchecked for `(task_id, original_proof)` uniqueness in `validate_wcspec_benchmark`; `STUDY_REPORT.md:64` writes `"Gemma-31B"` while `run_rewriter_benchmarks.py:475` and `wcspec_live_rescue.json` write `"Gemma-4-31B"`.

---

## 4. Required Remediation to Pass R2

1. **Close `P1-1` & `P1-2`:** Add `Int.instLinearOrderPackage` (and a `(x == y)` `Int` type-level probe) to `src/axiom_tomography.py` and re-generate `data/axiom_tomography_matrix.json`, or qualify `STUDY_REPORT.md` to match what is recorded; either ship/verify the P395 MIT license & source snapshot via an explicit reproducible check or remove hardcoded `"live via GitHub API"` provenance assertions from `run_rewriter_benchmarks.py` and `STUDY_REPORT.md`.
2. **Close `P1-3`..`P1-8`:** Make `verify_study.py` fail closed end-to-end: enforce `overall_pass == all(kill_gates.values())` (distinguishing static partial pass from live `STAGE1` pass, and verifying all non-live keys in static `--check`), fix `parse_finite_float` non-zero underflow & `-0.0` + `JSONDecodeError` wrapping, tighten `validate_{tomography_matrix,heldout_benchmark,wcspec_benchmark,mit_audit,lean_package_static}` to cross-check raw `axioms`/`leanchecker_rc`/all `summary` fields without fail-open `.get(..., [])` defaults, fix `propext_quot_theorems` classification (`== ["propext", "Quot.sound"]`), and qualify or programmatically verify the R01–04 120-signature claim.
3. **Close `P1-9` & `P1-10`:** Clarify `STUDY_REPORT.md:75` that `PureInitTomo.lean` Section 2 models abstract rank/equality transport (not the Python syntax checker), and harden `extract_theorem_header` / `verify_statement_preserved` against depth-0 `:=` inside `let`/`have`/`match` type expressions and multi-declaration inputs.
4. **Close `P2-1`..`P2-7`:** Update `PureInitTomo.lean:7-10, 266`, `STUDY_REPORT.md:13, 64`, `strip_lean_comments_and_strings` (`s!"{...}"` + `r"` boundary), `artifact_sha256` coverage (`17/17` or code+tests+Lean manifests), and regression tests in `tests/test_pure_init_tomo.py`.
