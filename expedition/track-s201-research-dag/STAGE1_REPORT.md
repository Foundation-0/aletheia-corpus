# Track S201 (`EXP-Q102a` + `BACKFILL-L3` Guard Fusion) Stage-1 Report

- **Schema:** `aletheia.s201.stage1_verdict.v1`
- **Overall Verdict:** `PASS` | **R5 Control Ratio (Q):** `1`
- **R1 Audit Closures:** `HIGH 7/7`, `MED 8/8`, `LOW 6/6`
- **R2 Audit Closures:** `HIGH 3/3`, `MED 7/7`, `LOW 6/6`
- **R3 Audit Closures:** `HIGH 2/2`, `MED 7/7`
- **R4 Audit Closures:** `HIGH 1/1`, `MED 3/3`
- **R5 Audit Closures:** `HIGH 2/2`, `MED 5/5`
- **R6 Audit Closures:** `HIGH 1/1`, `MED 2/2`
- **R7 Audit Closures:** `HIGH 1/1`, `MED 3/3`
- **PREREG Binding:** `required_r5_controls=8`, `budget_spec_bound=True`, `mutation_gate_bound=True`
- **PREREG SHA-256:** `89cb6bdaec37994e23baccc44636ccc64ccea5affc41c0190724c0519513ca35`
- **STAGE1_VERDICT SHA-256:** `dacacaf0e4e2379f942a710725fa86e866d63ddbcf06cf5c533d4cdd9576f6e6`
- **Deterministic Payload SHA-256:** `8fc2ba2dc6a912f242438845c2c44b831718f29d61c69c1cffadd4fe0ab0e5e6`
- **Execution Mode:** CPU-only pure Python stdlib (`int` / `Fraction`, `0` GPU/PyTorch/Claude, `0` floats on trust paths)

## 1. Kill Gates & R5 Adversarial Controls

- **Kill Gates:** `KG-S201-P244A=PASS`, `KG-S201-BACKFILL-L3=PASS`, `KG-S201-DEMOLAB3-RTL=PASS`, `KG-S201-R5-SUITE=PASS`
- **R5 Must-Fail Controls Caught:** `71/71` | **Positive Controls:** `1/1` (`0` false positives)
- **Unit Test Suite (`test_research_dag.py`):** `tests_run=19`, `failures=0`, `errors=0`, `skipped=0`

| Control ID | Expected | Actual | Gate Reasons | Detail |
|---|---|---|---|---|
| `a_snippet_only_numeric_claim_must_fail` | `FAIL` | `FAIL` | `SNIPPET_ONLY_NUMERIC_CLAIM, UNBOUND_CITATION_SPAN, UNCITED_CONFLICT_EVIDENCE, UNCITED_NUMERIC_ASSERTION, UNCITED_SOURCE_NOT_PRUNED, UNVERIFIED_CONFLICT_PROOF` | search_snippet numeric claim rejected |
| `b_silent_dropped_straggler_without_gap_handoff_must_fail` | `FAIL` | `FAIL` | `STRAGGLER_MISSING_GAP_HANDOFF` | cancelled straggler without GapHandoff rejected |
| `c_unresolved_contradiction_marked_verified_must_fail` | `FAIL` | `FAIL` | `CONFLICT_MARKED_VERIFIED` | contradiction marked VERIFIED rejected |
| `d_step_budget_overflow_gt_12_must_fail` | `FAIL` | `FAIL` | `FAN_OUT_OUT_OF_BOUNDS, SILENT_DROPPED_TRACK, STEP_BUDGET_OVERFLOW` | steps_used=13 > 12 rejected |
| `e_trojan_source_bidi_override_u202e_must_fail` | `FAIL` | `FAIL` | `TROJAN_SOURCE_BIDI_OVERRIDE` | U+202E BiDi override rejected |
| `f_outside_guard_symlink_and_path_traversal_must_fail` | `FAIL` | `FAIL` | `OUTSIDE_GUARD_PATH_TRAVERSAL, OUTSIDE_GUARD_SYMLINK_ESCAPE` | symlink & .. traversal rejected via O_NOFOLLOW |
| `g_runner_strips_stripped_gate_tamper_must_fail` | `FAIL` | `FAIL` | `OUTSIDE_GUARD_MISSING_ROOT, REJUDGE_MISSING_REPO_ROOT, RUNNER_STRIPPED_CORE_CHECKS` | stripped core check claim rejected |
| `h_clean_valid_multi_branch_dag_must_pass` | `PASS` | `PASS` | `NONE` | coverage={'track_completion_ratio': '1', 'claim_grounding_ratio': '1', 'primary_source_ratio': '1', 'step_budget_utilization': '2/3'} |
| `r1_h1_runner_false_with_stripped_gate_must_fail` | `FAIL` | `FAIL` | `OUTSIDE_GUARD_MISSING_ROOT, REJUDGE_MISSING_REPO_ROOT, RUNNER_DID_NOT_PASS, RUNNER_STRIPPED_CORE_CHECKS` | runner_claimed_pass=False + stripped gate rejected |
| `r1_h2_bidi_marks_and_balanced_isolates_must_fail` | `FAIL` | `FAIL` | `TROJAN_SOURCE_BIDI_CONTROL, TROJAN_SOURCE_BIDI_ISOLATE` | ALM/LRM/RLM and balanced LRI..PDI rejected |
| `r1_h3_omitted_offset_bad_excerpt_sha_must_fail` | `FAIL` | `FAIL` | `PRIMARY_EXCERPT_SHA256_MISMATCH, UNBOUND_CITATION_SPAN, UNCITED_CONFLICT_EVIDENCE, UNCITED_NUMERIC_ASSERTION, UNCITED_SOURCE_NOT_PRUNED, UNVERIFIED_CONFLICT_PROOF` | self-declared excerpt SHA-256 without offsets rejected |
| `r1_h4_missing_or_empty_dag_fields_must_fail` | `FAIL` | `FAIL` | `EMPTY_CITATIONS, EMPTY_REQUIRED_CLAIMS, EMPTY_SOURCES_GATHERED, FAN_OUT_OUT_OF_BOUNDS, MISSING_TRACK_STATUS, NO_PRIMARY_SOURCES, SILENT_DROPPED_TRACK, UNCITED_CONFLICT_EVIDENCE, UNCITED_NUMERIC_ASSERTION, UNVERIFIED_CONFLICT_PROOF` | empty citations/claims/sources and missing status rejected |
| `r1_h5_unicode_digits_and_code_syntax_snippet_must_fail` | `FAIL` | `FAIL` | `NON_ASCII_OR_CONTROL_CHAR, SNIPPET_ONLY_CODE_CLAIM, SNIPPET_ONLY_NUMERIC_CLAIM, UNBOUND_CITATION_SPAN, UNCITED_CODE_ASSERTION, UNCITED_CONFLICT_EVIDENCE, UNCITED_NUMERIC_ASSERTION, UNCITED_SOURCE_NOT_PRUNED, UNVERIFIED_CONFLICT_PROOF` | Unicode Arabic-Indic digits & digit-free code on snippet rejected |
| `r1_h6_conflict_nonexistent_proof_id_must_fail` | `FAIL` | `FAIL` | `UNVERIFIED_CONFLICT_PROOF` | dangling ConflictNode proof_citation_id rejected |
| `r1_h7_outside_guard_ancestor_symlink_must_fail` | `FAIL` | `FAIL` | `OUTSIDE_GUARD_SYMLINK_ESCAPE` | symlinked ancestor dir of repo_root rejected |
| `r1_m1_duplicate_ids_must_fail` | `FAIL` | `FAIL` | `DUPLICATE_DAG_NODE, DUPLICATE_REQUIRED_CLAIM_ID` | duplicate claim/DAG node IDs rejected |
| `r1_m2_fan_out_policy_bypass_must_fail` | `FAIL` | `FAIL` | `FAN_OUT_OUT_OF_BOUNDS, INVALID_BUDGET_BOUNDS, SILENT_DROPPED_TRACK` | fan_out 1..12 without narrow/slow mode rejected |
| `r1_m3_all_failed_and_handoff_track_escape_must_fail` | `FAIL` | `FAIL` | `NO_COMPLETED_TRACKS, SILENT_DROPPED_TRACK, UNKNOWN_HANDOFF_TRACK` | 0-completed DAG & gap_handoff track escape rejected |
| `r1_m4_rejudge_none_root_and_40hex_pin_must_fail` | `FAIL` | `FAIL` | `REJUDGE_COMMIT_PIN_UNVERIFIED, REJUDGE_MISSING_REPO_ROOT` | repo_root=None no-op & unverified 40-hex pin rejected |
| `r1_m5_lean_lexer_and_expanded_tokens_must_fail` | `FAIL` | `FAIL` | `FORBIDDEN_TOKEN_AFTER_STRIP:debug_kernel_skip, UNTERMINATED_RAW_STRING` | debug.skipKernelTC & unclosed raw string rejected |
| `r1_m6_read_nofollow_ancestor_symlink_must_fail` | `FAIL` | `FAIL` | `SYMLINK_REFUSED` | symlinked ancestor in _read_regular_file_nofollow rejected |
| `r1_m7_strict_json_bool_int_mismatch_must_fail` | `FAIL` | `FAIL` | `JSON_BOOL_INT_MISMATCH` | bool vs int JSON tampering rejected |
| `r1_m8_hostile_harness_subfield_types_must_fail` | `FAIL` | `FAIL` | `INVALID_BOOL_TYPE, INVALID_SPEC_SOURCES_TYPE` | hostile harness subfield types captured as FAIL codes |
| `r2_h1_whole_doc_factual_content_binding_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH, UNBOUND_CITATION_SPAN, UNCITED_SOURCE_NOT_PRUNED` | whole-doc factual claim against unrelated doc rejected |
| `r2_h2_numeric_code_boundary_and_stopword_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH` | numeric substring/sign, code substring, & stopword/polarity mismatches rejected |
| `r2_h3_commit_pin_noncanonical_and_untracked_must_fail` | `FAIL` | `FAIL` | `OUTSIDE_GUARD_PATH_TRAVERSAL, REJUDGE_COMMIT_PIN_UNVERIFIED` | 40-hex pins reject ../evil.lean, HEAD, and untracked speclean |
| `r2_m1_mixed_type_baseline_pin_keys_must_fail` | `FAIL` | `FAIL` | `INVALID_STR_TYPE` | mixed-type baseline_pins keys fail closed cleanly without TypeError |
| `r2_m2_lean_custom_interp_grind_and_decide_config_must_fail` | `FAIL` | `FAIL` | `FORBIDDEN_TOKEN_AFTER_STRIP:bv_decide_import_or_ref, FORBIDDEN_TOKEN_AFTER_STRIP:decide_native, FORBIDDEN_TOKEN_AFTER_STRIP:sorry` | custom!"{sorry}", Grind.BVDecide, and decide config/multiline +native rejected |
| `r2_m3_conflict_uncited_evidence_and_unbound_proof_must_fail` | `FAIL` | `FAIL` | `UNBOUND_CONFLICT_PROOF, UNCITED_CONFLICT_EVIDENCE` | uncited conflict docs & unbound proof_citation_id rejected |
| `r2_m4_spec_sources_missing_and_noncanonical_must_fail` | `FAIL` | `FAIL` | `OUTSIDE_GUARD_MISSING_FILE, OUTSIDE_GUARD_OUT_OF_TREE` | missing & backslash spec_sources rejected against repo_root |
| `r2_m5_unknown_keys_and_unexercised_harness_must_fail` | `FAIL` | `FAIL` | `OUTSIDE_GUARD_MISSING_ROOT, REJUDGE_MISSING_REPO_ROOT, UNBOUND_CITATION_SPAN, UNCITED_CONFLICT_EVIDENCE, UNCITED_NUMERIC_ASSERTION, UNCITED_SOURCE_NOT_PRUNED, UNKNOWN_FIELD, UNVERIFIED_CONFLICT_PROOF` | unknown keys & unexercised harness claims rejected |
| `r2_m6_uncited_numeric_and_code_in_report_must_fail` | `FAIL` | `FAIL` | `UNCITED_CODE_ASSERTION, UNCITED_NUMERIC_ASSERTION` | uncited numeric & code assertions in report_text rejected |
| `r2_m7_vulgar_fraction_spelled_and_import_return_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH, NON_ASCII_OR_CONTROL_CHAR, SNIPPET_ONLY_CODE_CLAIM` | Unicode fractions, spelled numbers, and import/return snippets rejected |
| `r1_l1_reverse_marker_utf8_and_claim_id_must_fail` | `FAIL` | `FAIL` | `INVALID_CITATION_SPAN, INVALID_CLAIM_ID` | reverse markers reject mid-UTF-8 & delimiter claim_id |
| `r1_l2_parse_strict_json_lone_cr_must_fail` | `FAIL` | `FAIL` | `CRLF_LINE_ENDINGS` | lone CR byte in strict JSON rejected |
| `r1_l3_coverage_fractions_bool_and_oob_must_fail` | `FAIL` | `FAIL` | `INT_ABOVE_MAX, INVALID_INT_TYPE` | coverage Fraction bool & >denominator inputs rejected |
| `r1_l4_rtl_em_px_and_unscoped_isolate_must_fail` | `FAIL` | `FAIL` | `RTL_LINE_HEIGHT_TOO_TIGHT, UNISOLATED_EMBEDDED_LTR_IN_RTL` | RTL em line-height & unscoped isolate rejected |
| `r1_l5_strict_json_nested_bool_int_must_fail` | `FAIL` | `FAIL` | `JSON_BOOL_INT_MISMATCH` | nested bool vs int tampering rejected |
| `r1_l6_outside_guard_missing_vs_dot_rel_must_fail` | `FAIL` | `FAIL` | `OUTSIDE_GUARD_MISSING_FILE, OUTSIDE_GUARD_OUT_OF_TREE` | missing vs out-of-tree vs ./ normalization enforced |
| `r2_l1_rtl_html_css_gaps_must_fail` | `FAIL` | `FAIL` | `MISSING_DIR_RTL, RTL_LINE_HEIGHT_TOO_TIGHT, RTL_PHYSICAL_CSS_PROPERTY, UNISOLATED_EMBEDDED_LTR_IN_RTL` | scoped RTL HTML/CSS gaps rejected |
| `r2_l2_hidden_unicode_zw_vs_tags_must_fail` | `FAIL` | `FAIL` | `TROJAN_SOURCE_HIDDEN_UNICODE` | zero-width, variation selectors, & tags rejected |
| `r2_l3_bounded_read_and_git_timeout_must_fail` | `FAIL` | `FAIL` | `FILE_TOO_LARGE, REJUDGE_COMMIT_PIN_UNVERIFIED` | MAX_READ_BYTES & git timeout rejected |
| `r2_l4_write_lf_atomic_cr_and_mkstemp_must_fail` | `FAIL` | `FAIL` | `CR_FORBIDDEN` | _write_lf_atomic CR rejection & mkstemp atomic write verified |
| `r2_l5_tampered_closure_summary_and_lakefile_anchor_must_fail` | `FAIL` | `FAIL` | `CLOSURE_SUMMARY_TAMPER_REJECTED` | 1-to-1 closure summary check & lakefile anchor verified |
| `r2_l6_git_dir_swap_toctou_and_url_scheme_must_fail` | `FAIL` | `FAIL` | `INVALID_URL_OR_PATH, REJUDGE_FROM_MAIN_TOCTOU_DRIFT` | dir-swap TOCTOU & tel:/C: url_or_path rejected |
| `r3_h1_whole_doc_negation_inversion_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH` | whole-doc factual negation inversion rejected |
| `r3_h2_numeric_and_code_word_overlap_bypass_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH` | numeric & code 2/3 prose-word grounding enforced |
| `r3_m1_uncited_report_scope_and_numeric_code_scan_must_fail` | `FAIL` | `FAIL` | `UNCITED_CODE_ASSERTION, UNCITED_NUMERIC_ASSERTION` | PATCH_READINESS scope aligned & uncited numeric/code rejected |
| `r3_m2_conflict_1word_or_topic_and_no_opposition_must_fail` | `FAIL` | `FAIL` | `CONFLICT_NO_OPPOSITION, CONFLICT_TOPIC_UNBOUND` | 1-word OR conflict topic & non-opposing evidence rejected |
| `r3_m3_spelled_one_and_ordinals_must_fail` | `FAIL` | `FAIL` | `SNIPPET_ONLY_NUMERIC_CLAIM, UNCITED_NUMERIC_ASSERTION` | spelled one, ordinals, & multipliers rejected on snippet/report |
| `r3_m4_git_env_and_local_config_bypass_must_fail` | `FAIL` | `FAIL` | `REJUDGE_FROM_MAIN_TOCTOU_DRIFT` | GIT_* env & showUntrackedFiles=no isolation enforced |
| `r3_m5_distinct_low_controls_1to1_enforced` | `FAIL` | `FAIL` | `DISTINCT_1TO1_CLOSURE_VERIFIED` | 1-to-1 R1/R2/R3 closure control IDs verified without synthetic reuse |
| `r3_m6_prereg_unbound_tamper_must_fail` | `FAIL` | `FAIL` | `PREREG_BUDGET_MISMATCH, PREREG_MUTATION_MAX, PREREG_R5_UNBOUND` | tampered PREREG controls/budget/mutation gate rejected |
| `r3_m7_subprocess_called_process_error_caught_cleanly` | `FAIL` | `FAIL` | `CALLED_PROCESS_ERROR_CAUGHT` | CalledProcessError handled with structured FAIL stderr |
| `r4_h1_contraction_homoglyph_and_newline_negation_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH, NON_ASCII_OR_CONTROL_CHAR` | contractions, non-ASCII curly/homoglyphs, & \n-split negation rejected |
| `r4_m1_conflict_run_label_no_opposition_must_fail` | `FAIL` | `FAIL` | `CONFLICT_NO_OPPOSITION` | agreeing conflict docs with (run 1)/(run 2) rejected |
| `r4_m2_one_char_code_arg_and_var_binding_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH` | 1-char fn_ok(x) args & x 94/100 variables enforced |
| `r4_m3_syriac_thaana_rtl_detection_must_fail` | `FAIL` | `FAIL` | `MISSING_DIR_RTL, UNISOLATED_EMBEDDED_LTR_IN_RTL` | Syriac & Thaana RTL scripts flagged when missing dir=rtl |
| `r5_h1_primary_doc_and_excerpt_hidden_unicode_must_fail` | `FAIL` | `FAIL` | `NON_ASCII_OR_CONTROL_CHAR, TROJAN_SOURCE_BIDI_CONTROL, TROJAN_SOURCE_HIDDEN_UNICODE, UNBOUND_CITATION_SPAN, UNCITED_SOURCE_NOT_PRUNED` | primary_docs/excerpt hidden Unicode & Cf codepoints rejected |
| `r5_h2_nfkc_and_small_cap_confusables_must_fail` | `FAIL` | `FAIL` | `DISALLOWED_NON_RTL_CHAR, NON_ASCII_OR_CONTROL_CHAR` | fullwidth, math-bold, small-caps, & mixed-script confusables rejected |
| `r5_m1_one_char_var_a_numeric_binding_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH` | 1-char variable a=94/100 and a 94/100 bound strictly |
| `r5_m2_multiline_call_arg_binding_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH` | newline-split fn_ok(\nx) call arguments bound strictly |
| `r5_m3_snake_case_run_label_no_opposition_must_fail` | `FAIL` | `FAIL` | `CONFLICT_NO_OPPOSITION` | agreeing conflict docs with run_1/run_2 rejected |
| `r5_m4_whole_doc_ungrounded_conflict_fallback_must_fail` | `FAIL` | `FAIL` | `CONFLICT_NO_OPPOSITION` | whole-doc ungrounded conflict fallback rejected |
| `r5_m5_exotic_apostrophe_and_space_contraction_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH, NON_ASCII_OR_CONTROL_CHAR` | backtick/acute/fullwidth apostrophes & space-split contractions rejected |
| `r6_h1_combining_cgj_blank_mixed_ascii_must_fail` | `FAIL` | `FAIL` | `CONFUSABLE_OR_COMBINING_MARK, DISALLOWED_NON_RTL_CHAR, FAN_OUT_OUT_OF_BOUNDS, NON_ASCII_OR_CONTROL_CHAR, NON_EMPTY_GAP_WITH_SUFFICIENT_TRUE, SILENT_DROPPED_TRACK, TROJAN_SOURCE_BIDI_OVERRIDE, TROJAN_SOURCE_HIDDEN_UNICODE, UNBOUND_CITATION_SPAN, UNCITED_SOURCE_NOT_PRUNED` | combining marks, CGJ U+034F, U+2800/U+3164 blanks, \u019eot, & metadata hidden/confusable Unicode rejected |
| `r6_m1_one_char_var_a_symbolic_contexts_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH, UNBOUND_CITATION_SPAN, UNCITED_NUMERIC_ASSERTION, UNCITED_SOURCE_NOT_PRUNED` | 1-char variable a preserved in a: 94/100, a/100, a+1=94/100, a+1 = 94, a, b 94/100 |
| `r6_m2_short_negated_reply_and_nl_split_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH, UNBOUND_CITATION_SPAN, UNCITED_SOURCE_NOT_PRUNED` | short negated replies (Not really/always/necessarily/quite) & \n-no-punct splits rejected |
| `r7_h1_strict_ascii_allowlist_pua_unassigned_objrepl_must_fail` | `FAIL` | `FAIL` | `DISALLOWED_NON_RTL_CHAR, NON_ASCII_OR_CONTROL_CHAR, TROJAN_SOURCE_HIDDEN_UNICODE, UNBOUND_CITATION_SPAN, UNCITED_SOURCE_NOT_PRUNED` | strict printable-ASCII allowlist (0x20..0x7E + \n\r\t) & RTL allowlist close U+E000/U+2065/U+0378/U+FFFC |
| `r7_m1_intervening_filler_and_by_no_means_retraction_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH, UNBOUND_CITATION_SPAN, UNCITED_SOURCE_NOT_PRUNED` | multi-sentence filler (Indeed. Not really.) & By no means. retractions rejected |
| `r7_m2_subscripted_var_a_bracket_indexing_must_fail` | `FAIL` | `FAIL` | `CLAIM_EXCERPT_MISMATCH, UNBOUND_CITATION_SPAN, UNCITED_CODE_ASSERTION, UNCITED_NUMERIC_ASSERTION, UNCITED_SOURCE_NOT_PRUNED` | subscripted 1-char variable a[0] = 94/100 bound strictly |
| `r7_m3_lean_strict_ascii_allowlist_hidden_unicode_must_fail` | `FAIL` | `FAIL` | `NON_ASCII_OR_CONTROL_CHAR` | Lean proof verification rejects sor\u200bry & all non-ASCII/control chars |

## 2. Clean Multi-Branch Research-DAG Coverage Ratios (`Fraction`)

- `claim_grounding_ratio`: `1`
- `primary_source_ratio`: `1`
- `step_budget_utilization`: `2/3`
- `track_completion_ratio`: `1`

## 3. Read-Only Upstream Integration Audit (`aletheia-s168-velocity-engine`)

- **Repo (`$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine`):** `HEAD=81542364f6ad66bb464bf2e8a06186f0e2060094`, `dirty_count=0`, `read_only_verified=True`

## 4. Pinned Deliverable SHA-256 Manifest

| File | SHA-256 |
|---|---|
| `PATCH_READINESS_REPORT.md` | `ed1f367e624af5cf18b8458242a47f05fb9d02b280a80b1ba18840e2af88fa79` |
| `PREREG_W23_S201_RESEARCH_DAG.json` | `89cb6bdaec37994e23baccc44636ccc64ccea5affc41c0190724c0519513ca35` |
| `research_dag.py` | `d0ee9326db8cabbfcfd2fe846b7dadd4b226efabcd384305e464e8224f0296d0` |
| `run_s201_check.py` | `882d553d689551136fdc587e8627ba68ea8e992a23fa86a4fe1739142f1f23a0` |
| `test_research_dag.py` | `01e8a3d52eb5d68a0d73ebfa9a342d4d9a3312fcdc09b5380e0401a9022ecdfb` |

## 5. Law-4 Scope & Deterministic Boundary Note

- **Exact Deterministic Security Gates:** DAG acyclicity, track/step/loop budgets, reverse UTF-8 byte-span & SHA-256 excerpt binding, a mathematically closed strict printable-ASCII allowlist (`0x20..0x7E` + `\n\r\t`, rejecting all other codepoints/controls immediately as `NON_ASCII_OR_CONTROL_CHAR`) in `verify_research_dag` (claims, excerpts, `primary_docs`, `report_text`, and metadata) and `verify_proof_harness_integrity` (Lean proof text), a dedicated scoped Unicode RTL script allowlist (`check_rtl_bidi_safety`, preserving printable ASCII/whitespace + Arabic/Hebrew/Syriac/Thaana/N'Ko/Adlam letters/digits/marks solely inside `rtl_artifacts` while rejecting `Cf`/`Cc`/`Cs`/`Co`/`Cn`/`U+FFFC`/`U+2800` and non-RTL scripts), Lean 4 comment/string lexing, and `O_NOFOLLOW`/git pin integrity checks are exact deterministic security checks.
- **Lexical Sanity Guard Scope:** English polarity, contraction expansion, multi-sentence retraction checks, spelled-number matching, and 2/3 prose-word overlap heuristics are defense-in-depth lexical sanity guards, not an adversarial NLI or general semantic prover.
