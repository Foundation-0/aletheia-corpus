# Blinded External Critique (R1) — EXP-PURE-INIT-AXIOM-TOMOGRAPHY

All required reads and checks are complete. Below is the consolidated zero‑trust audit.

================================================================================
AUDIT SCOPE
================================================================================
Single agent, strictly read-only over the 17 files in the CWD. No file was created/modified/deleted (verified: file count stayed 17, no .olean/.ilean/.pyc artifacts). Claims in STUDY_REPORT.md and STAGE1_VERDICT.json were re-derived from raw rows, source code, and live calls to the study's own functions. `python3 -B -` (stdin, bytecode disabled) and `jq` were used; `lean --version` confirmed the exact toolchain Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release) at $HOME/.local/bin/lean. No Lean rebuild was attempted because `lean -` (stdin) is unsupported and building would write files.

================================================================================
VERIFIED CHECKS (no discrepancy — observed values)
================================================================================
Live execution / no mock: src/lean_kernel_utils.py:324-352 discover_lean_toolchain runs `lean --version` (regex ^Lean \(version 4\.36\.0,) + `--print-libdir`; :405-476 run_isolated_lean_probe runs `lean -R -o` then `leanchecker`; :479-519 run_batch_leanchecker_fresh runs `lean` + `leanchecker --fresh`. No cache/mock/fallback branch exists. src/axiom_tomography.py:85-526 builds 180 distinct ProbeSpec Lean sources; :536-694 executes all via ThreadPoolExecutor→run_isolated_lean_probe; all 180 probe_id and all 180 source_sha256 are distinct.

Matrix raw rows (data/axiom_tomography_matrix.json, jq recomputed): total_probes=180, families=18, lean_rc0=180, leanchecker_rc0=180, leanchecker_fresh_rc0=179 + 1 null (p18_08 sorry), pure_init_clean=125, status histogram 48/18/59/49/5/1, R5=10 caught/0 escaped. Declared `totals` and all 18 `family_summary` entries match recomputed rows exactly; STUDY_REPORT.md:35-53 18-family table matches exactly. batch_leanchecker_fresh: executed=true, parity=true, rc=0, probe_count_certified=179. grind 10/10 leak confirmed; omega ∧/↔/¬(P→Q) leaks and V4 single-`constructor <;> omega` n>=3 leaks (p02_04, p02_07, p16_06, p16_07, p18_10) confirmed from raw axioms; p16_08/p16_09 fixes are clean. R5 controls: 10, all expected_r5_rejected=true, all forbidden_axioms non-empty, all pure_init_clean=false (detection is axiom-based, axiom_tomography.py:584, sound); none escapes. p18_01 (trivial ∃ n, n=0 witness) and p18_08 (1=1 := by sorry) are trivial in content but genuine axiom leaks.

Rewriter datasets (jq recomputed from raw rows):
- heldout_60: 60 rows, 57 constructive, 56 rescued, 3 NC controls 0 rescued, 19 zero-axiom, 0 rescued forbidden axioms, 0 leanchecker_rc≠0, 0 statement_preserved≠true. Unrescued = h14_03 (statement-level Classical.propDecidable) + 3 H16 NC controls. by_family sums = 60/56/19.
- wcspec: rounds_scanned=5 (all present=true), choice_only=0; stage4 3788 scanned, 15 choice-only found, 15 matched, 15 rescued, fresh_rc=0, 0 forbidden axioms, 0 lc≠0.
- p395: 15 lemmas, 3 baseline clean, 12 infected, 11 rescued, 1 boundary (su2_two_axis_det_zero), 14/15 post-clean, 6 zero-axiom, 0 forbidden axioms, 0 lc≠0; provenance license_spdx=MIT, is_private=false.

Verifier parity (ran vs.validate_* on the real files with python3 -B -): all six blocks compared by --check recompute EXACTLY (arm_a_tomography, arm_b_heldout_60, arm_b_wcspec_live, arm_b_p395_mit, arm_c_lean_static, artifact_sha256 = MATCH). All 10 declared SHA-256 anchors match actual files (loop check = OK for each).

Lean package: lean/PureInitTomo.lean has 91 `theorem` lines, lean/VerifyAxioms.lean has 91 `#print axioms`, exact 1-to-1 name match (diff empty), 0 duplicate names, 0 forbidden tokens outside the header comment, 0 `import` in PureInitTomo; lake-manifest.json "packages": [], lean-toolchain = leanprover/lean4:v4.36.0. validate_lean_package_static theorem_count=91.

Hygiene: 17 files, 6 .py, 0 bare `assert` statements (all `assert*` are unittest methods; ast.Assert=0), 0 CRLF, 0 host-path needles, 0 secret-like patterns, 0 symlinks/banned artifacts. arm_d_hygiene values (17/6/0/0/0/0) match.

Strict-JSON guards that DO hold: duplicate keys → GuardError JSON_DUP_KEY; NaN/Infinity via parse_constant → JSON_NONFINITE_CONST; 1e999 → JSON_NONFINITE_FLOAT; bool vs int: strict_json_eq(True,1)=False and (1,1.0)=False.

================================================================================
FINDINGS
================================================================================

P1-1  Hardcoded / unimplemented "live GitHub API" MIT license verification.
  src/run_rewriter_benchmarks.py:592-601 emits provenance with license_spdx="MIT", is_private=False, license_verified_live_gh_api=True, zero_null_license_repos_touched=True, zero_agpl_repos_touched=True as literal constants. There is no HTTP/`gh`/requests/GitHub call anywhere in src/. src/verify_study.py:307-316 validate_mit_audit only re-asserts 4 of these self-declared fields and never checks license_verified_live_gh_api. STUDY_REPORT.md:6 ("strictly verified license == MIT ... live via GitHub API", "0 license:null / 0 AGPL") is therefore unsupported/tautological. The source file referenced at run_rewriter_benchmarks.py:657 (data/_p395_su2_ade_mit_source.lean) is NOT among the 17 shipped files, so provenance.source_file_sha256 = f241d483...af7baa3d7ab4a2f1b4d2605381ea7 cannot be recomputed; the whole P395 corpus is external/unverifiable.

P1-2  STUDY_REPORT.md:23 `Int.instLinearOrderPackage` contagion claim has no backing #print axioms.
  data/axiom_tomography_matrix.json init_choice_contagion_roots has exactly 6 keys: Int.instLawfulEqOrd, Lean.Grind.CommRing.Stepwise.imp_1eq, List.filter_eq_nil_iff, List.instDecidableMemOfLawfulBEq, Nat.beq_refl, Nat.instLawfulEqOrd. jq `has("Int.instLinearOrderPackage")` = false. The batch fresh module's init_root_names (src/axiom_tomography.py:588-595) also omits it. So "Live #print axioms ... confirmed Nat.instLawfulEqOrd, Int.instLawfulEqOrd, Int.instLinearOrderPackage, and List.filter_eq_nil_iff ALL depend on [propext, Classical.choice, Quot.sound]" is unsupported for one of the four named roots; no measurement for it is recorded anywhere.

P1-3  src/verify_study.py:646-654 `main --check` static mode is fail-open.
  Without --live-lean, --check compares only 6 keys (arm_a_tomography, arm_b_heldout_60, arm_b_wcspec_live, arm_b_p395_mit, arm_c_lean_static, artifact_sha256). It does NOT compare overall_pass (STAGE1_VERDICT.json:93), kill_gates (:86-92), arm_c_lean_live (:43-55), arm_d_hygiene (:64-71), verification_scope incl. in_script_mode="live_lean" (:95-102), execution_envelope, experiment_id, schema. evaluate_study(run_live_lean=False) (:538-552) necessarily yields arm_c_lean_live all None and KG4=False, i.e. those on-disk fields can never be parities-checked in static mode; a verdict with falsified overall_pass/kill_gates/arm_c_lean_live passes `--check`. STUDY_REPORT.md:105 cites plain `src/verify_study.py --check` as a passing gate.

P1-4  src/lean_kernel_utils.py:80-84 parse_finite_float underflow / -0.0 fail-open (docstring false).
  Docstring claims rejection of "non-zero underflow to 0.0", but the body only checks math.isfinite(float(s)). Direct execution: parse_finite_float("1e-999") -> 0.0 (no GuardError), parse_finite_float("-0.0") -> -0.0. src/verify_study.py:62-74 strict_json_eq(-0.0, 0.0) -> True. So load_json_strict (:87-99) accepts 1e-999 as 0.0; no test covers it (tests/test_pure_init_tomo.py:269-273 tests only 1e999). Also json.JSONDecodeError is not wrapped in GuardError ("domain-error wrapping" gap).

P1-5  src/verify_study.py:252-304 validate_wcspec_benchmark leaves the headline "0 choice-only / 5 files" unverified.
  r_choice is read/returned (:265-267, :299) but never required == 0; per_round[*].present is never required true (all 5 are present=true in this data, but absent files would still yield rounds_scanned=5, choice_only=0 and pass); s4_scanned only >=1000 (not 3788); leanchecker_fresh_rc checked only if s4_rescued>0 (:291-296). honest_explanation (run_rewriter_benchmarks.py:473-477 / dataset) is a hardcoded string asserting "All 120 ... signatures contain 0 ∧, 0 ∨, 0 ↔" with no signature-scanning code; report says "Gemma-31B" (STUDY_REPORT.md:64) vs "Gemma-4-31B" in code/data. R01-04 results.json and Stage-4 `_lean_verdict_cache.jsonl` / `_api_cache_*.jsonl` live outside the study dir (run_rewriter_benchmarks.py:307-308,371-372), so the 3,788 verdicts and 0 choice-only cannot be re-derived from the shipped artifacts.

P1-6  src/verify_study.py:307-353 validate_mit_audit incomplete / tautological.
  Sample size bound is `1 <= len(lemmas) <= 15` (:318), not ==15. summary fields sample_size, baseline_choice_infected, post_tau_pure_init_clean, upgraded_to_zero_axioms, leanchecker_fresh_certified_count are not cross-checked against raw rows (only baseline_pure_init_clean, rescued_by_tau_ladder, leanchecker_fresh_rc at :338-343). Rescued MIT lemmas are NOT required to have leanchecker_rc==0 (unlike heldout :217-220 and wcspec :285-288). License fields are self-declared constants (see P1-1); license_verified_live_gh_api never checked.

P1-7  src/verify_study.py:77-183 validate_tomography_matrix counts from `status` strings only.
  Never inspects raw `axioms`, `forbidden_axioms`, `has_classical_choice`, `has_native_decide_axiom`, or per-probe `leanchecker_fresh_rc`; does not check probe_count_certified==179==non-sorry probes; uses >= thresholds (:88 >=150, :140 >=15, :143 >=10) instead of 180/18/10; does not verify init_choice_contagion_roots contents. validate_heldout_benchmark (:230) likewise uses cons_rescued>=50 and only checks 3 of 8 summary fields. A matrix with tampered axiom arrays or a reduced probe count would pass. (The shipped data is self-consistent, but the guard does not enforce it.)

P1-8  STAGE1_VERDICT.json:43-55 arm_c_lean_live (28 [], 32 [propext], 31 [propext,Quot.sound], 91 verified, 0 forbidden) is unrecorded and unverifiable in static mode.
  These numbers exist only as runtime output of run_live_lean_certification (src/verify_study.py:407-472, requires --live-lean) and are stored in no data/*.json; --check static (P1-3) does not compare them. validate_lean_package_static:390 only requires theorem_count >= 70, not ==91. run_live_lean_certification:443-452 counts any axiom set that is not [] and not ["propext"] as "propext_quot_theorems" — a [Quot.sound]-only theorem would be mislabelled. STUDY_REPORT.md:74 asserts this distribution as verified.

P1-9  STUDY_REPORT.md:75 "Statement-Invariance Soundness" theorems are vacuous toy tautologies.
  lean/PureInitTomo.lean:462-464 statement_invariance_soundness (P Q : Prop) (h_inv : P = Q) (h_cert : Q) : P := h_inv ▸ h_cert is literally Eq substitution; :470-476 tau_rescue_cert_sound merely ANDs four lemmas over a toy `List AxiomKind` inductive (AxiomKind, isPureInitAxioms, :269-286) that has no connection to the Python verify_statement_preserved, live #print axioms, or leanchecker. The tau_ladder_* theorems (:420-460) operate on a toy ProbeStatus/runTauLadder model, not src/pure_init_rewriter.py. The report presents these as formal soundness certificates of the 650-line zero-LLM rewriter; they are abstract algebraic facts disconnected from the implementation.

P1-10  src/lean_kernel_utils.py:258-312 verify_statement_preserved is fooled by a depth-0 `:=` in the theorem TYPE.
  extract_theorem_header (:258-299) splits at the FIRST depth-0 `:=`. Direct execution: orig="theorem bar : let x := 1; x = 1 := by rfl", tampered="theorem bar : let x := 1; True := by trivial" → both headers = "theorem bar : let x", verify_statement_preserved = True even though the proposition changed from `x = 1` to `True`. Caveat (important): rescue_pure_init_proof builds every candidate from the verbatim original header (src/pure_init_rewriter.py:503-505, :572), so no rewritten proof actually escapes in this pipeline; the weakness is in the standalone guard and any external caller. Correctly caught: `open Classical in`, `_root_.` prefix, universe params, binder annotations, nested comment containing `:=` (all verified False/True as expected).

P2-1  STUDY_REPORT.md:13 clean breakdown "59 [propext, Quot.sound]" is off by one.
  Raw CLEAN_PURE_INIT=59 consists of 58 [propext, Quot.sound] + 1 [Quot.sound] only (p17_08_funext, family core_term_and_ac_tactics). classify_probe_axioms (lean_kernel_utils.py:378-396) labels any allowed-axiom subset that is not [] or ["propext"] as CLEAN_PURE_INIT, so the status count is right but the report's axiom-set breakdown is imprecise; likewise LEAK_CLASSICAL_CHOICE=49 = 48 [propext,Classical.choice,Quot.sound] + 1 [Classical.choice] (p18_01).

P2-2  lean/PureInitTomo.lean:7-10 header comment is stale: "88 theorems across three sections (30 / 24 / 34)". Actual = 91 theorems (30 / 27 / 34), matching VerifyAxioms.lean's 91 #print axioms. Comment-only, no compile effect.

P2-3  src/lean_kernel_utils.py:146-255 lexer edge cases.
  Interpolated strings s!"{...}" are not recognized: direct execution scan_static_forbidden_tokens('s!"{sorry}"') -> [] and ('s!"{axiom}"') -> [] (the `"..."` is blanked as a normal string, hiding tokens inside {...}). The raw-string `r` branch (:185) does not require a token boundary: `hr"x"` strips to 'h    ' (identifier `hr` mangled to `h`). Nested /- -/, -- comments, r#"..."#, char literals '"' ARE handled correctly (tests/test_pure_init_tomo.py:205-218). Live #print axioms still catches real axiom dependencies, so no end-to-end escape.

P2-4  Static-token / boolean hardening gaps.
  src/lean_kernel_utils.py:31-47 FORBIDDEN_STATIC_TOKENS omits `Classical.*` and `native_decide`: scan_static_forbidden_tokens("Classical.choice") -> [] and ("native_decide") -> [] (Lean.ofReduceBool/Lean.trustCompiler ARE caught). The 180 tomography probes are never passed through scan_static_forbidden_tokens (they rely solely on #print axioms). RewriteResult.statement_preserved is hardcoded True in all four return paths (src/pure_init_rewriter.py:538,560,625,645), making the wc-spec hook's `rescued.statement_preserved` check (STUDY_REPORT.md:93) tautological — though the require(verify_statement_preserved(...)) at :574/:602 does fail closed, so no false rescue escapes.

P2-5  tests/test_pure_init_tomo.py missing adversarial coverage.
  11 tests, 0 bare asserts (verified). No test for 1e-999/-0.0 (:251-273), no interpolated-string / _root_. / universe / `let`-in-type statement tests (:205-225), no static --check tamper test outside arm_a_tomography (:623-625). test_run_live_lean_certification_mocked_all_guards (:555-606) uses a fully mocked cmd_runner, so the real #print axioms parsing path is never exercised. All _make_valid_* fixtures (:32-172) are synthetic, not the real datasets.

P2-6  STAGE1_VERDICT.json:72-83 artifact_sha256 anchors only 10 of 17 files.
  Unanchored: STAGE1_VERDICT.json, STUDY_REPORT.md, src/verify_study.py, tests/test_pure_init_tomo.py, lean/lakefile.toml, lean/lake-manifest.json, lean/lean-toolchain — notably the verifier and test suite themselves. STUDY_REPORT.md:106-107 asserts mutation-testing 165/165 and aletheia audit-check PASS (0 findings/secrets/CRLF), but no mutation/audit report artifact is shipped (only listed as verification_scope.external_cli_gates_required at STAGE1_VERDICT.json:96-100). validate_directory_hygiene (verify_study.py:475-509) has no secret needle; "0 secrets" is an external claim (grep of all files found none).

P2-7  data/wcspec_live_rescue.json Stage-4 records contain duplicate theorem_name values (s4_had4_involution_scale_s214 ×2, s4_had4_involution_scale_s247 ×2) and validate_wcspec_benchmark does not check name uniqueness; STUDY_REPORT.md:64 says "Gemma-31B" while run_rewriter_benchmarks.py:475 / dataset say "Gemma-4-31B".

R5 escape assessment: 0 escapes found. The 10 controls are genuine (6 choice, 3 native_decide, 1 sorryAx) and are caught purely by pure_init_clean=False derived from live #print axioms (axiom_tomography.py:584-585, verify_study.py:133-138); `require(len(r5_rows) >= 10)` (:583) is only a lower bound. Because probes skip the static escape-hatch scan, an `implemented_by`/`opaque`-based control would depend entirely on #print axioms detection (P2-4); none of the shipped 10 uses such a construct.

================================================================================
CONCLUSION
================================================================================
The study's core experimental artifacts are internally consistent and the code genuinely drives live Lean 4.36.0 (no mock/cache path); all declared SHA-256 anchors, all six --check-parity blocks, and all headline row counts re-derive exactly. However, the report/verdict contain multiple unsupported claims (hardcoded license "live API" verification, an unmeasured Init root, vacuous soundness theorems, an unverifiable live-only axiom distribution) and the fail-closed verifier has real fail-open/incomplete gates (static --check skipping most verdict fields, parse_finite_float underflow, wcspec/mit/tomography validators that never inspect raw axiom arrays). These are material discrepancies and guard gaps, so the strict PASS condition is not met.

COUNTS: P0=0 P1=10 P2=7
VERDICT: FAIL

session_id: local-3ac36e52568653ed9720707c55223418fa52fbbfa05fe09f0f2f83046665c6c1
