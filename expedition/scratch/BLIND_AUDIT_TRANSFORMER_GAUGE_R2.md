VERDICT: PASS
COUNTS: P0=0 P1=0 P2=4

Method note: I read all 15 files completely (GaugeGroup.lean in 10 slices, all others in ≤450-line slices). `STAGE1_VERDICT.json` is a single 25,353-byte line that both `read_file` and `search_files` truncate at their display boundaries, so I verified its key fields with exact-substring presence searches (count=1/confirmed) and cross-checked every quoted number against the fully-read `STAGE1_REPORT.md`, `TRANSFORMER_GAUGE_GROUP_REPORT.md`, and the deterministic renderer `render_stage1_report` (verify_gauge.py:761-897). No P0/P1 defect was found; all 15 prior findings are genuinely closed from code/proof/report text, not merely asserted.

15-row closure table

ID   | Status | Evidence (exact lines)
B1   | CLOSED | bench_gauge.py:823-869 emits all 3 metrics (within-regime 836-838, direct w/ PASS/PARTIAL/FAIL 840-848, DiD 850-854, stored 856-869); verify_gauge.py:733-743 gates ONLY on within-regime 5/5 + DiD 5/5, emits direct status 741 + `KG-4b_direct_cross_regime_5of5_all_quantizers` 755 + status map 756; PREREGISTRATION.md:79 R1 amendment; STAGE1_REPORT.md:54-56,61; TRANSFORMER report:40-42; JSON confirmed `..._5of5_all_quantizers":false`, `direct_vs_nonuniform_status":"PARTIAL"`, `..._mean_db":0.0529`, `..._seed_wins":3`, no `...status":"FAIL"`. DiD `(pu_Full-pu_Id)-(nu_Full-nu_Id)` correctly removes the base-`Id` regime offset; gating is mathematically sound.
B2   | CLOSED | BlockEq = 9 fields GaugeGroup.lean:2679-2689; id law 3266-3318, inv 3322-3422, comp 3644-3739 each `refine ⟨?_×9⟩` with explicit field comments 1..9, no vacuous hypotheses; softmax corollary 3004-3037 (non-vacuous, uses `full_block_free_gauge_invariance`), `vo_gl_nonprop_implies_dim_ge_two` 4013-4025; VerifyAxioms.lean:121,134,135,138,142; oracle.py:832-848 `block_max_diff` covers all 9 fields, 916-921 id/inv/comp `== Q0`.
B3   | CLOSED | verify_gauge.py:900-961 `build_verdict(False)` still re-runs oracle:932 + bench:933 and recomputes `source_sha256`:946-954 / `preregistration_sha256`:935; static branch 1063-1124 checks top-level key set, 9 fields incl. novelty_claim/source_sha256/prereg/oracle_ast_purity/python_hygiene/exact_q_oracle/cpu_benchmark, lean 4 fields 1087-1092, mode 1093-1098, gate_verification_scope 1099-1108, kill_gates 1109-1119, report parity 1120-1124; canonical bytes 1046-1050; `check_expected_kill_gates` 1011-1032 + `run_check` 1127-1142 raise VerifyError→non-zero; test_gauge.py:493-561 static tamper controls.
N1   | CLOSED | bench_gauge.py:555-561 documents + justifies `Diag_only` (σ_ctx only) vs `Full_Free_GL` (σ_ctx+κ_α·v_var) `sigma_eff_h`.
N2   | CLOSED | oracle.py:207-208 `build_sylvester_h16_int` = Sylvester H_16/`Had_{16.1}`; `det_q` docstring 169-170 has no "fraction-free"/mislabeled class; PREREGISTRATION.md:65 discloses R1 precision fix; no `16.3` mislabel remains.
N3   | CLOSED | GaugeGroup.lean:2782-2787 (abstract normFn/alpha), 3004-3037 softmax corollary; oracle.py:850-853 `rat_norm_fn` = v/(1+‖v‖²); README:18; STAGE1_REPORT.md:63; TRANSFORMER report:23.
N4   | CLOSED | GaugeGroup.lean:24-27 component-wise scope, 3743-3748 U-neutrality, 4013-4025 n≥2, 4090-4105 sqrtEK/sqrtEQ; README:18; STAGE1_REPORT.md:63; TRANSFORMER:23.
N5   | CLOSED | verify_gauge.py:275-406 char-by-char lexer (nested `/- -/`, `--`, `"..."`, raw `r#...#`, chars incl. `'"'`/`'\''`/`\x`/`\u`, `s!"..."` with `{...}` exposed); test_gauge.py:257-284 R5-11 incl. 8 unclosed-literal negatives.
N6   | CLOSED | verify_gauge.py:76-97 (19 banned tokens incl. implemented_by, extern, partial, sorryAx, Lean.ofReduceNat, ofReduceBool, trustCompiler, admit, axiom, grind, native_decide, unsafe, opaque, elab, syntax, set_option, run_cmd, Classical.choice); test_gauge.py:285-295.
N7   | CLOSED | verify_gauge.py:581-638 constrains ImportFrom, aliased math (591-596,632-637), Div/Pow (604-605, also covers AugAssign op), forbidden names (41-75,624-631), eval/dynamic lookup; test_gauge.py:236-255 R5-10.
N8   | CLOSED | verify_gauge.py:107-121 exact 13-file `TRACKED_SHA_FILES`; 979-1008 rejects missing/extra/duplicate/CRLF/mismatch via `seen == expected_set`:1002-1007; test_gauge.py:452-491 R5-17.
N9   | CLOSED | verify_gauge.py:1011-1032 fails KG-2/3/4 and (static) forbids fake-live KG-1; test_gauge.py:416-423 both live and static.
N10  | CLOSED | bench_gauge.py:450-456 `runtime_extra_ops` genuinely computed from execution path, 743-761 `validate_strict_int` + declared==executed; verify_gauge.py:98-106 `EXPECTED_OBSTRUCTION_PROBES`, 688-690 exact set; test_gauge.py:426-438.
N11  | CLOSED | test_gauge.py:41-43 `_record_control`, :623 `r5_controls_passed = len(controls)` (20 dynamic), :563-599 R5-19 `_cvp_d16`/`_cvp_bw16_int`/`_safe_dstar`, :601-619 R5-20 pre-folding + wrong-inverse falsification.
N12  | CLOSED | PREREGISTRATION.md:35 (`λ>0`, `λ≠±1`), :40 (`λ≠0,λ≠1`), :80 (`mutate verify_gauge.py`); STAGE1_REPORT.md:18 ("mutate targets verify_gauge.py"), TRANSFORMER report:49.

Newly discovered findings (no P0, no P1)

P2-1 — Static `--static-lean` trusts unverifiable live-receipt subfields of `lean_verification`.
  file:line: verify_gauge.py:1085-1098, 1109-1121
  cause: the static branch validates only 4 `lean_verification` keys (toolchain, packages_count, theorem_count, verify_axioms_coverage) + `axiom_verification_mode` ∈ {live,static}; it does NOT enforce the exact key set nor check `live_verified`, `axiom_histogram`, `lake_build_warning_as_error_rc`, `leanchecker_fresh_*_rc`, `forbidden_axioms_count`. Because `kill_gates` (1109) and the report (1121) are re-derived from `disk_lean`/`disk_verdict` itself, a disk artifact carrying fabricated live receipts can pass. `check_expected_kill_gates` (1129) still uses the freshly re-derived static verdict, so the tool's OUTPUT never claims live KG-1 PASS, and any offline verifier is anyway defeatable by an attacker who also forges SHA256SUMS; the test suite explicitly allows static-checking a live artifact (test_gauge.py:508).
  impact: low — inherent offline-verification limitation, disclosed at verify_gauge.py:8; live `--check` unaffected.
  fix: in static mode also require `set(disk_lean.keys())` to equal the exact expected key set for the declared mode, and when mode=="static_only" require `live_verified is False` and absence of live RC/histogram keys.

P2-2 — Misleading JSON key names.
  file:line: bench_gauge.py:702, 894; STAGE1_VERDICT.json:1
  cause: `all_obstructed_gt_1e2` and `all_prequant_equiv_le_1e12` read as ">100" and "≤1e12", but the actual thresholds are 1e-2 and 1e-12 (verify_gauge.py:123-124, 689, 702). Values and gate logic are correct (both re-checked against raw numbers), so this is cosmetic.
  impact: a human reading the JSON could misread the thresholds.
  fix: rename to `..._gt_1e_minus2` / `..._le_1e_minus12` (or drop the redundant boolean keys).

P2-3 — `sigma_eff_h` arm-dependent tuning is disclosed only in a code comment.
  file:line: bench_gauge.py:555-561 vs STAGE1_REPORT.md:62-63, TRANSFORMER report:23
  cause: the `Diag_only` vs `Full_Free_GL` difference in the V→O objective (κ_α·v_var added only for GL arms) is documented/justified in the benchmark comment but absent from the reports' "Honest Sub-Arm & Modeling-Scope Disclosure" sections. N1's documentation requirement is met by code, but the study's human-facing disclosure surface omits it.
  impact: transparency only — pre-quantization equivalence is exact ≤1e-12 (bench_gauge.py:765-769), so validity is unaffected.
  fix: add one sentence to STAGE1_REPORT.md §4 disclosure noting the arm-specific `sigma_eff_h` objective.

P2-4 — Static Lean import guard assumes a literal space.
  file:line: verify_gauge.py:446-454
  cause: `s.startswith("import ")` only matches a space separator; a valid Lean `import\tMathlib` (tab) evades `LEAN_FORBIDDEN_IMPORT` because the whole guard is skipped, and "Mathlib" is not in `LEAN_BANNED_TOKENS`. The live `lake build` would still reject it, so this is a static-audit-only edge case.
  impact: narrow — only affects `--static-lean` against a tampered GaugeGroup.lean.
  fix: use `parts = s.split(); if parts and parts[0] == "import":` instead of the startswith check.

Confirmations

- `VerifyAxioms.lean` covers ALL public theorems: GaugeGroup.lean has 145 `theorem`/`private theorem` declarations, of which 2 are `private` (`ite_of_true`:35, `ite_of_false`:41) → 143 exported. VerifyAxioms.lean:3-145 has exactly 143 `#print axioms GaugeGroup.<name>` lines; I matched every name 1:1 (e.g. softmax corollary:121, three group laws:134/135/138, n≥2:142, dominance:143-145). `audit_lean_sources_static` (verify_gauge.py:456-472) independently enforces `set(printed) == set(theorems)` = 143/143. Coverage CONFIRMED 143/143.
- `TRANSFORMER_GAUGE_GROUP_REPORT.md` matches `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`: verified numbers — KG-4b within-regime/direct/DiD (+0.9800/+1.0445/+0.8343; +0.7126/+0.0529 PARTIAL 3-5/+0.6084; +1.8528/+1.4882/+1.7930) at TRANSFORMER:40-42 = STAGE1_REPORT:54-56 = JSON; no_qk_norm block SQNR tables (24.71, 19.27, 19.40, 23.91, 18.98, 19.15) at TRANSFORMER:34-36 = STAGE1_REPORT:43-48; oracle residuals (`vo_2ch_phi_dstar=64/1`, `vo_2ch_phi_r2=289/1`, `vo_4ch_phi_dstar=88209/1`, `vo_4ch_phi_r2=3790278/1`, `overshoot=107268/1`) at STAGE1_REPORT:32 reproduce exactly from oracle.py:925-953 and the render template verify_gauge.py:829-832; axiom histogram 5/16/122=143 at TRANSFORMER:46 = STAGE1_REPORT:25; file/line/byte counts (14 files, 8,218 lines, 463,339 B) at TRANSFORMER:3 recompute exactly from the 14 r2/ files; PREREGISTRATION/REPORT/VERDICT SHA-256s at TRANSFORMER:8-10 match SHA256SUMS:1,3,4. `render_stage1_report` is the deterministic generator of STAGE1_REPORT.md and both live/static checks enforce byte parity (verify_gauge.py:1057-1062, 1120-1124). Parity CONFIRMED.

One honesty caveat: I could not re-run `lake build`/`leanchecker`, the bench, or `aletheia` (read-only, no shell), so the live-build RC=0, mutation 99/99, and bit-identical determinism receipts are taken as reported and cross-checked for internal consistency rather than independently reproduced. The Lean proof bodies I inspected (group laws, Sylvester obstruction, Lagrange identity, strict-dominance witness) are non-vacuous and sound, and no `sorry`/`axiom`/`admit`/`grind`/`unsafe`/`partial` appears in executable code — the only occurrences of banned-token words are inside the stripped `/-! ... -/` doc comment at GaugeGroup.lean:29-30, which the lexer correctly removes before the `LEAN_BANNED_TOKENS` scan.

session_id: local-1108e5393f2ec0bac04dfb2400aa46f8556ac7ae8f8cc2f8ad5eb794919572e7
