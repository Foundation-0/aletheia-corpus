# Wave A Blinded External Audit Critiques (Raw Extracted Transcripts)

- **Audited Targets:** `Foundation-0/wc-opti@3f64fa7840f952bc76e24c0481797badb3af58b8` & `Foundation-0/wc-spec@502ee6d485a217c4780b7b500727233e732af4dd`

- **Note:** Recorded strictly after completion of blinded external runs; prompts contained zero model/vendor/tier/CLI names.


---

## T1 (Lean 4.36.0 + Inverse Psychophysics) — `vibe / mistral-large-4-0`
- **Log:** `VIBE_T1.log` (`sha256: 8375084ec616a4dc0f7db884d4dbdee963399d3cf9c35d0937668fb5dcd54690`)

All 5 batches inspected. Compiling the final audit report.

VERDICT: CONDITIONAL_PASS
COUNTS: P0=0 | P1=3 | P2=2

Findings:

[P1] `wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py:67-68` — Lean comment stripping uses naive non-nested regex `re.sub(r"/-.*?-/", "", ..., flags=re.DOTALL)` followed by line-comment strip; unlike the governance verifiers' depth-tracking lexer, this misparses nested `/- /- ... -/ -/` blocks and string literals containing `/-`. It happens to pass on the current file only because `QuasimetricHolonomy.lean` has no nested block comments. Remediation: port the nested-comment/string/char-aware `strip_lean_comments_and_literals` from `verify_sop12_formal.py`.

[P1] `wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py:48-57` — verifier only checks loose threshold inequalities on headline JSON fields (`curl_var_pct > 80`, `z > 35`, `beta ≈ 0.55`, `z > 36`); it never recomputes or cross-checks any probe calculation against `probe_psychophysics_residual.py`, so a fabricated results JSON within threshold bands passes. Remediation: recompute key statistics from raw cached inputs or assert exact equality to pinned SHA-256 of results plus recomputed spot values.

[P1] `wc-spec/experiments/dec04_inverse_psychophysics/INVERSE_PSYCHOPHYSICS_EXPEDITION.md:13-18,155,232` — broken host/scratch links (`file://$HOME/Projects/expedition/scratch/...`, `/tmp/lean_check/QuasimetricHolonomy.lean`) and a stale theorem-count/SHA mismatch: Section 3.2 claims "19 theorems, 266 LOC, sha256 7615a810..." while the shipped `lean/QuasimetricHolonomy.lean` has 25 public theorems over 373 lines (README correctly says 25). Remediation: replace host links with repo-relative paths and update the Lean receipt to 25 theorems / 373 LOC / current file SHA-256.

[P2] `wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py:53` — `CACHE_DIR = Path("/tmp/psychophysics_data")` uses ephemeral host scratch for cached inputs (README only fixed the output path to `Path(__file__).parent`). Remediation: anchor the cache under the experiment directory or a configurable env var.

[P2] `wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py:44-47` — `json.loads` accepts `NaN`/`Infinity` by default and no scan checks results JSON for `NaN`/`Inf`/`-0.0`. Remediation: parse with `parse_constant` raising on non-finite constants and scan for `-0.0`.

Clean areas: all three Lean packages are Pure-`Init` with zero `sorry`/`axiom`/`admit`/`unsafe`/`native_decide`/`Classical.choice`/`funext`; `VerifyAxioms.lean` files exactly match every public theorem (8, 11, 25); `decide` use in `c1Kink_jerk_pos`/`sympForm_not_tversky` is kernel-checked and legitimate; governance verifiers use proper nested-aware lexing, fail-closed `need()`, and must-fail self-tests; probe RNG is seeded throughout; `license: null` and NC/proprietary sources are quarantined, not ingested.

FILES_INSPECTED:
- wc-opti/lean/UniversalJerkConservation.lean (1-359)
- wc-opti/lean/VerifyUniversalJerkAxioms.lean (1-10)
- wc-opti/lean/lakefile.toml (1-15)
- wc-spec/experiments/dec04_formal_governance_lean/README.md (1-20)
- wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/UniversalJerkConservation.lean (1-359)
- wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/VerifyAxioms.lean (1-10)
- wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/Sop12ZeroDrop.lean (1-260, 261-501)
- wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/verify_sop12_formal.py (1-320, 321-624)
- wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/Law2bTransformRescue.lean (1-310, 311-611)
- wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/verify_law2b_formal.py (1-335, 336-661)
- wc-spec/experiments/dec04_inverse_psychophysics/README.md (1-18)
- wc-spec/experiments/dec04_inverse_psychophysics/lean/QuasimetricHolonomy.lean (1-373)
- wc-spec/experiments/dec04_inverse_psychophysics/lean/VerifyAxioms.lean (1-27)
- wc-spec/experiments/dec04_inverse_psychophysics/lean/lakefile.toml (1-9)
- wc-spec/experiments/dec04_inverse_psychophysics/lean/lean-toolchain (1-1)
- wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py (1-92)
- wc-spec/experiments/dec04_inverse_psychophysics/INVERSE_PSYCHOPHYSICS_EXPEDITION.md (1-347)
- wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py (1-470, 471-940, 941-1397)
- wc-spec/experiments/dec04_inverse_psychophysics/psychophysics_residual_results.json (1-360, 361-710)


---

## T1 (Lean 4.36.0 + Inverse Psychophysics) — `hermes / tencent/hy4`
- **Log:** `HERMES_T1.log` (`sha256: 6fe9adf9fb420aecf98a4a9aa6e190fbaf8443536b2be5c0cb2688927a3a7cb3`)

VERDICT: FAIL
COUNTS: P0=1 | P1=6 | P2=7

[P0]

1. wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/verify_sop12_formal.py:606-610; wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/verify_law2b_formal.py:643-647; wc-spec/experiments/dec04_formal_governance_lean/README.md:16-17 — `main()` uses `if args.self_test: out = run_self_test() else: out = verify_study(...)`. The README's "Local Live Lean 4.36.0 Verification" commands pass BOTH `--live-lean --self-test`, so they run only synthetic self-tests: the Lean source is never read, `lake build`/`leanchecker --fresh`/`#print axioms` never execute, yet the process exits 0 emitting `"self_test_passed": true`. Remediation: make `--self-test` additive (run `verify_study` too, or require `--live-lean` without `--self-test` for a pass); gate the output so a self-test-only run cannot emit a success/verification payload; correct README:16-17 to two separate commands and add a CI assertion that `verification_scope == "live_lean_4_36_0_kernel_and_static"` was reached.

[P1]

2. wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py:44-55,73-88 — The entire "verification" of the empirical package is six threshold comparisons on headline scalars (`curl_var_pct > 80/70`, two `z > 35/40`, `abs(beta-0.55)<1e-6`, `z > 36`). It never re-runs `probe_psychophysics_residual.py`, never recomputes any statistic, never checks `dataset_receipts` hashes, `elapsed_sec`, per-seed arrays, `chi2/df`↔`z` or LRT↔`z` consistency, and never compares the computed `lean_sha256`/`results_json_sha256` (:83-84) to any pinned digest. A fabricated JSON with six numbers just above thresholds passes. (The JSON itself contains no `NaN`/`Inf`/`-0.0`, and probe RNG is fully seeded at probe:229,297,585,730-752,764,837,845,918,1035,1145,1173 — those criteria PASS, but nothing enforces them.) Remediation: recompute each checked quantity from the shipped source, assert `math.isfinite` on every float, cross-check derived identities (`pearson_chi2/df`, `z_chi2`, `lrt → sqrt`), compare `dataset_receipts` and both file SHAs to pinned values in `SHA256SUMS`, and require a pinned `results_json_sha256`.

3. wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py:61-62 — `code_only = re.sub(r"/-.*?-/", "", lean_txt, flags=re.DOTALL)` then `re.sub(r"--[^\n]*", ...)` is the exact naive, non-nested, non-string-aware lexer the other two verifiers avoided (`verify_sop12_formal.py:147-259`). A `/-` occurring inside a string plus a later `-/` makes DOTALL `.*?` swallow intervening real code (e.g. a `sorry`), and `--` inside a string truncates a line; both the forbidden-token scan and `pub_thms` regex (:65-66) are corruptible. Remediation: port `strip_lean_comments_and_literals` from `verify_sop12_formal.py:147-259` verbatim and add a nested-comment/string self-test.

4. wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/verify_sop12_formal.py:281-304,520-527,590; wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/verify_law2b_formal.py:274-296,558-565,627 — The static auditor validates only theorem NAMES, namespace and forbidden tokens; it never inspects theorem STATEMENTS or proofs. Its own positive control (:523 / :561) passes a source where all 11 theorems are `theorem X : True := True.intro`. `lean_sha256` is reported but never compared to a pinned digest; `--live-lean` only checks the axiom profile (`#print axioms == []`), which says nothing about what was proved. The "independent" Python cross-checks (`verify_sop12_formal.py:361-428`, `verify_law2b_formal.py:366-467`) are hardcoded re-implementations whose edge tables (:371-377, :373-400) are authored to satisfy the very assertions (:393-394, :427-429, :443-458) — tautological. (No bare `assert` is used; `need()` raises `VerificationError`, so `-O` does not strip checks — PASS.) Remediation: pin and verify a golden SHA-256 of the Lean source and of each theorem statement, parse/compare statements against a spec, and either derive the Python model from the Lean AST or drop the "independent verification" claim.

5. wc-spec/experiments/dec04_inverse_psychophysics/INVERSE_PSYCHOPHYSICS_EXPEDITION.md:12,91,218,220,232,274-276; wc-spec/experiments/dec04_inverse_psychophysics/README.md:3,18; wc-spec/experiments/dec04_formal_governance_lean/README.md:3 — Stale counts/digests vs shipped files. The expedition repeatedly certifies a "19 theorems / 266 LOC" module with SHA `7615a810…` and presents "Complete Verified Source" (:232-278) that is a 44-line excerpt ending in `-- Full 19-theorem module … compiled cleanly` (:274-276). Shipped `lean/QuasimetricHolonomy.lean` is 373 lines with 25 public theorems, and `lean/VerifyAxioms.lean:3-27` lists 25. README:3 claims "19 domain + 6 listSum" but the file has 18 domain + 7 `listSum_*` public theorems (:154,163,172,187,197,206,218); the governance README inherits "49 domain + 6 listSum". Two mutually exclusive SHAs are asserted for the same file (`7615a810…` expedition vs `888410dc…` README:18). Remediation: regenerate every count and digest from the shipped artifacts, replace the truncated code block with a repo-relative link, delete conflicting SHAs, and add a CI gate that recomputes theorem counts and SHAs.

6. wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py:1128,1161,1254,1303-1305; INVERSE_PSYCHOPHYSICS_EXPEDITION.md:32,297,306-308 — Circular leakage in the "TRANSFER CONFIRMED" headline. Task A ground truth is generated as `-||x-y||^0.6 + grad + x^T J* y` (:1161) — exactly Arm 4's operator with `beta = 0.60` hardcoded (:1254) — while the empirical LANL optimum is `0.55` (psychophysics_residual_results.json:312). The `3.57×` gain is therefore partly baked into the synthetic task; `20.6×` compares against the worst baseline (Arm 3, `8.9253`, JSON:682-691) while Arm 1 reaches `0.0032` (:660-669). Remediation: generate ground truth with a held-out exponent and curl rank not matched to any arm, sweep β, report against the best baseline, and downgrade "transfer confirmed" to "in-distribution synthetic pilot".

7. wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py:52,91-111; INVERSE_PSYCHOPHYSICS_EXPEDITION.md:9-12,105-113,345,347 — `CACHE_DIR = Path("/tmp/psychophysics_data")` is volatile; `ensure_data()` computes SHA-256 of whatever is cached (:101-110) and NEVER compares it to the pinned receipts (:106-113 / JSON:550-598), silently accepting changed upstream data, and re-downloads over the network from GitHub if absent — the results are not reproducible from this read-only snapshot. All "Execution Artifacts" links use `file://$HOME/Projects/expedition/scratch/…` and `/tmp/lean_check/…`, which do not resolve here. Remediation: vendor raw data into a versioned in-repo location, assert each computed hash equals its pinned digest before use (fail-closed), and replace host/`/tmp/` links with repo-relative paths.

[P2]

8. wc-opti/lean/UniversalJerkConservation.lean:340-357; wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/UniversalJerkConservation.lean:340-357 — `parseval_whitenoise_obstruction` declares `_hpq : p < q` (:342) but the proof (:344-357) uses only `hp : 0 < p`; the conclusion reduces to `4*p^2 > 0` and holds for all q. The headline "Parseval White-Noise Obstruction for Proximal AdamW-Jerk vs Acc-Damp" and "alpha = p/q in (0,1)" (:340-341) formalize no stochastic process, no Parseval, no α. Both byte-identical copies affected. Remediation: either restate over `ℚ`/`ℝ` with a genuine divisional/expectation model that uses `p<q`, or rename to "integer inequality (q+p)^2 > (q-p)(q+3p)" and drop the physics framing.

9. wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/Sop12ZeroDrop.lean:231-237,243-251,256-266,293-308,437-442; wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/Law2bTransformRescue.lean:458-473 — Definition-level/tautological theorems and trivial models: `sop12_trace_all_banned` restates the `Sop12Trace.step` constructor; `confirmation_gate_banned_excludes_confirm` is `cases hban`; `sop12_no_confirm_stall_from_received` just instantiates Thm 2; the second conjunct of `unconstrained_confirm_gate_deadlocks_on_silence` is constructor disjointness; `sop12_scope_separation` is three `rfl`s. `oversimplification_action_requires_simplified_scope` (:462) takes `hscope : scopeAllowedWithoutObstruction sys scope`, which is definitionally `(isOversimplifiedSlice sys = true → scope = SimplifiedModelScope)` (:97-98) — it assumes its conclusion and never mentions `Law2bCompliant`. The "zero-drop"/"no-premature-close" properties are baked into `sop12Record`, `Transition.autoDispatch`, `ConfirmationGateBanned` and the absence of a `PrematureDismissal` constructor. Remediation: re-scope headlines to "properties of the abstract model", add discrimination tests against an independent spec, and replace conclusion-assuming hypotheses with `Law2bCompliant`-derived obligations.

10. wc-spec/experiments/dec04_inverse_psychophysics/INVERSE_PSYCHOPHYSICS_EXPEDITION.md:65,67; wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py:76-79,505; psychophysics_residual_results.json:581-585 — `license: null` ingestion. :67 quarantines `zdealveindy/anadat-r` for `license: null`, yet `cran/smacof` — whose GitHub API the doc itself reports as `license:null` (:65) — is `APPROVED & PROBED` and `smacof_morse2.rda` is a primary input; the probe verifies no license/DESCRIPTION file. Additionally :505 overwrites a raw Wish matrix cell with hardcoded `0.03` (`D_wish[T][V] = 0.03`), so the "unmodified" matrix is modified. Remediation: vendor and hash the upstream DESCRIPTION/license before ingest (or quarantine), and express the `0.03` restoration as an auditable documented transformation with before/after hashes.

11. wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py:1051-1057,1107-1118; psychophysics_residual_results.json:383-401 — The "umami hT1R1/T1R3 empirical" module has no dataset in `SOURCES`; every value derives from hardcoded literature EC50 constants (`[3.2,0.9,0.2]`, `[1.3,0.02]`), with `chimeric_affinity_boost_1mM_IMP: 16.0` and `wt_affinity_boost_1mM_IMP: 65.0` emitted as literals, and the cited Yamaguchi `y = u + 1218uv` law used only in a `source` string (:1108). Remediation: ingest the primary receptor data, or relabel as a "literature-parameter analytic model" rather than an empirical probe and remove the literal boost outputs.

12. wc-spec/experiments/dec04_inverse_psychophysics/lean/QuasimetricHolonomy.lean:9-12; INVERSE_PSYCHOPHYSICS_EXPEDITION.md:133-135 — Overstated formalization scope. The Lean header claims the module is "Distilled directly from bottom-up empirical human psychophysics residuals" (Rothkopf/Wish/LANL/Zhang) yet the file contains no data, no β=0.55 and no matrix. :133 says Tversky's set-theoretic contrast model is "proved in Lean" and :135 says the `Σ_{i<j<k}(δ1A)² = (n/2)||A_curl||²` identity is "proved in Lean"; neither is among the 25 theorems (the ratio 18.0/16.0 is only a numeric probe output, JSON:57-58,204-205). Remediation: restrict "proved in Lean" to the actual `VerifyAxioms.lean` theorem list, add the missing energy-identity theorem, and label empirical ratios as numerical observations.

13. wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py:41,63-66 — "zero host paths" checks only the obfuscated string `"/"+"home"+"/"` (not `/tmp/`, not `$HOME/…` in `.md`/`.json`), and the purity scan omits `Classical.choice`, `opaque`, `partial`, `set_option`, `elab`, `syntax`, `run_cmd`, `attribute`, `instance`, `simp`, `dsimp`, `decide`, `Lean.*` — while README:3 claims `0 Classical.choice` and the Lean header (:5-7) claims zero `partial`/`opaque`. `lean/VerifyAxioms.lean` is never cross-checked against the theorem list. (`VerifyAxioms.lean:3-27` and both UniversalJerk verify files DO match all public theorems — PASS — but no verifier enforces it.) Remediation: adopt the governance `FORBIDDEN_LEAN_KEYWORDS` set plus `Classical.choice`, scan `.md`/`.json` for `/tmp/` and `$HOME` paths, and assert `VerifyAxioms.lean` `#print axioms` names equal `pub_thms`.

14. wc-spec/experiments/dec04_inverse_psychophysics/INVERSE_PSYCHOPHYSICS_EXPEDITION.md:9,103,220,306,308,344,346 — Unverifiable/contradictory receipts: `44.33s` wall-time is hardcoded three times yet JSON:600 is a `time.monotonic()` measurement (non-reproducible); :306/:308 call β=0.60 "directly imported from LANL/Color" although the fitted optimum is 0.55 (JSON:312); :220 pins Lean commit `611c117…` and :344 pins "Python 3.14.8" with no evidence in the snapshot. Remediation: demote runtime/commit/interpreter version to environment metadata, align β with the empirical optimum or state it is a grid value, and remove duplicated hardcoded numbers from prose.

FILES_INSPECTED (all paths relative to CWD, all ranges verified via read_file only):
- wc-opti/lean/UniversalJerkConservation.lean:1-359
- wc-opti/lean/VerifyUniversalJerkAxioms.lean:1-10
- wc-opti/lean/lakefile.toml:1-15
- wc-spec/experiments/dec04_formal_governance_lean/README.md:1-20
- wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/UniversalJerkConservation.lean:1-359
- wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/VerifyAxioms.lean:1-10
- wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/Sop12ZeroDrop.lean:1-260,261-501
- wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/verify_sop12_formal.py:1-320,321-624
- wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/Law2bTransformRescue.lean:1-310,311-611
- wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/verify_law2b_formal.py:1-335,336-661
- wc-spec/experiments/dec04_inverse_psychophysics/README.md:1-18
- wc-spec/experiments/dec04_inverse_psychophysics/lean/QuasimetricHolonomy.lean:1-373
- wc-spec/experiments/dec04_inverse_psychophysics/lean/VerifyAxioms.lean:1-27
- wc-spec/experiments/dec04_inverse_psychophysics/lean/lakefile.toml:1-9
- wc-spec/experiments/dec04_inverse_psychophysics/lean/lean-toolchain:1-1
- wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py:1-92
- wc-spec/experiments/dec04_inverse_psychophysics/INVERSE_PSYCHOPHYSICS_EXPEDITION.md:1-347
- wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py:1-470,471-940,941-1397
- wc-spec/experiments/dec04_inverse_psychophysics/psychophysics_residual_results.json:1-360,361-710

session_id: local-a5b5d8578192ff56d22a1f949ed8ac17e4185cc3e34404abd9aefe68f6f0b34e


---

## T1 (Lean 4.36.0 + Inverse Psychophysics) — `qwen / qwen4-max (1200s)`
- **Log:** `QWEN_T1_1200.log` (`sha256: 615d46edf57909163f492dee0a206df5a35acdffa5144e0f5c77b4e05fe67cfd`)

VERDICT: CONDITIONAL_PASS

COUNTS: P0=0 | P1=10 | P2=20

---

## [P1]

**1. Documented verification command verifies nothing (`--self-test` short-circuits `--live-lean`).**
`wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/verify_sop12_formal.py:607` and `.../law2b_transform_rescue/verify_law2b_formal.py:644` both do `if args.self_test: out = run_self_test() else: out = verify_study(..., live_lean=...)`. `--live-lean` is silently discarded when `--self-test` is present. The README's own receipt commands (`wc-spec/experiments/dec04_formal_governance_lean/README.md:16-17`) pass **both** flags, so the published reproduction path never builds, never runs `leanchecker --fresh`, never runs `#print axioms`, and never opens the `.lean` file. No stored live-Lean/leanchecker output artifact exists anywhere in the snapshot (glob of both experiment trees: 17 + 11 files, zero result JSON/log for any Lean package). The `11/11 literal []` and `leanchecker --fresh RC=0` claims are therefore unsubstantiated by any shipped evidence.
*Remediation:* make the flags additive (`out = verify_study(...); if args.self_test: out["self_test"] = run_self_test()`), or split into `--self-test-only`; re-run and commit the JSON receipts (with `axioms_by_theorem`) for all four packages next to `SHA256SUMS`.

**2. Verifiers bind theorem *names* only — a file of 11 `True` stubs passes.**
`verify_sop12_formal.py:301` / `verify_law2b_formal.py:293` check `set(qualified) == set(EXPECTED_THEOREMS)`; nothing checks statements. The verifiers' own positive control is literally `theorem {name} : True := True.intro` for all 11 names (`verify_sop12_formal.py:523`, `verify_law2b_formal.py:561`) and `audit_lean_source` accepts it. `leanchecker` + `#print axioms []` would also accept it. Statement substitution / tautological downgrade is undetectable by the entire pipeline.
*Remediation:* pin a normalized statement digest per theorem (parse the type between `:` and `:=`, whitespace-normalize, SHA-256) into `EXPECTED_THEOREMS`, and add a must-fail self-test control that replaces one statement with `True`.

**3. `verify_inverse_psychophysics.py` checks six loose headline thresholds, not the probe.**
`wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py:50-55` asserts only `curl_var_pct>80`, `z_chi2>35`, `curl_var_pct>70`, `z>40`, `|beta-0.55|<1e-6`, `z>36`. It never re-derives any quantity, never checks the internal identities that the JSON actually satisfies (`grad_var_pct+curl_var_pct=100`, `norm_A_grad²+norm_A_curl²=norm_A²`, `hodge_cycle_energy_ratio=n/2`, `z=(obs-mean)/sd`, `chi2_per_df=chi2/df`, `lrt=2*(nll_riem-best_nll)`, `equiv_chi2_1_z=√lrt`, `rank2_energy_frac=2σ₁²/‖·‖²`, per-seed MSE means/SDs/win counts). It never runs Lean, never reads `lean/VerifyAxioms.lean`, and computes `lean_sha256`/`results_json_sha256` (lines 83-84) **without comparing them** to the pinned `888410dc…`/`ffd64612…` in `SHA256SUMS:3,9`. A hand-edited JSON with those six fields passes.
*Remediation:* recompute every derived field from the JSON's own primitives and assert equality to the stored rounding; assert the two digests against `SHA256SUMS`; add a `--live-lean` path mirroring the governance verifiers; add must-fail controls that perturb one derived field.

**4. Contradictory / stale Lean provenance receipt in the expedition document.**
`INVERSE_PSYCHOPHYSICS_EXPEDITION.md:12,218,220,232,276,347` certifies `/tmp/lean_check/QuasimetricHolonomy.lean`, **19 theorems**, **266 LOC**, `sha256 7615a810f339073b45628c13b4f7c76ed297293076b4d0bdd6b48e0d0ca879a4`, `LEAN_EXIT=0`. The shipped artifact is `lean/QuasimetricHolonomy.lean` = **374 lines, 25 public theorems**, pinned `888410dcf874dbdfcc1d5902bfd179fd283616a4052542ef67a397a34c803285` (`SHA256SUMS:3`, `README.md:18`). The block labelled "Complete Verified Pure-Init Lean 4.36.0 Source" (`:232-278`) contains only **6** theorems plus a comment asserting the other 13 compiled. `/tmp/lean_check/` is absent. Additionally `:9,10,11,103,297,327` link to `file://$HOME/Projects/expedition/scratch/…` (broken host links), and `INTERPOSE_INVERSE_PSYCHOPYSICS.json` / `tools/portal_ingest_interpose.py` are not in the snapshot.
*Remediation:* re-issue §3.2 against the shipped 25-theorem file with its real digest and line count; embed the full source or link the relative path; replace every `file://$HOME/...` and `/tmp/...` receipt with a snapshot-relative path or delete the claim.

**5. Headline χ² "sigma" values use an invalid far-tail normal approximation.**
`probe_psychophysics_residual.py:375` `z_chi2 = (chi2 - df_res)/math.sqrt(2.0*df_res)`. For Rothkopf (`chi2=1826.23, df=595`) this yields **35.69**, and for Wish (`1577.0, 465`) **36.46** — the values quoted in `README.md:11`, `INVERSE_PSYCHOPHYSICS_EXPEDITION.md:28,147` and locked in by `verify_inverse_psychophysics.py:51`. The CLT approximation is not valid this far into the tail: Wilson–Hilferty gives **z ≈ 23.47** (Rothkopf) and **z ≈ 23.01** (Wish). The reported significance is overstated by ~12–13σ (p ≈ 10⁻¹²¹ vs an implied ≈ 10⁻²⁷⁸).
*Remediation:* compute the χ² survival probability (regularized upper incomplete gamma, or Wilson–Hilferty) and report `-norm.isf(p)`; update the JSON, both READMEs, the expedition tables, and the verifier threshold.

**6. All binomial-null and χ² significance rests on hardcoded per-cell trial counts, plus a hardcoded data override.**
`probe_psychophysics_residual.py:479` passes `150` for Rothkopf and `:506` passes `100` for Wish; the `.rda` files contain only proportions (`parse_rda_xdr`, `:117-186`), so no count is ever read. `n_trials` sets the null SD (`:301-330`) and the residual variance (`:369`), so `z=+33.27/+41.49/+35.69/+36.46` scale as √N on an unverified assumption. `:505` `D_wish[names_w.index("T")][names_w.index("V")] = 0.03` mutates the ingested matrix to a literal (documented as "restoring" the upstream value, but no upstream receipt is shipped).
*Remediation:* derive per-cell N from the primary source (or ship the count matrix), propagate per-cell N into `var` and the null draws, and add a sensitivity table over N; move the `0.03` restoration into a documented, digest-pinned patch file with the upstream `fechner` commit hash.

**7. Module-5 "TRANSFER CONFIRMED" is true by construction, and the β provenance claim is false.**
`probe_psychophysics_residual.py:1161` generates Task A with `sym = -(dist ** 0.6)` plus a linear drift and a rank-4 skew term; `:1254` freezes Arm 4 at `beta = 0.60` with the comment "fixed from empirical LANL/Color diminishing-returns exponent!", and `:1139` repeats "beta=0.60 fixed from LANL!". Arm 4's head (`:1247-1290`) is *exactly* the generator's function class (power metric + linear gradient + skew bilinear), while Arms 1–3 are strict subsets that cannot represent it. The empirical LANL optimum is **β=0.55** (`psychophysics_residual_results.json:best_snowflake_beta`, `probe:577-583`), so `INVERSE_PSYCHOPHYSICS_EXPEDITION.md:308` ("directly imported from LANL/Color without tuning!") and `:32,306` ("TRANSFER CONFIRMED", "3.57×") are not supported: the gain measures model specification, not organism→NN transfer.
*Remediation:* set Arm 4's β from the fitted LANL value (0.55) or make it learnable, draw the generator exponent independently of every arm, add an arm-matched control (e.g. Arm 3 + skew + power term), and downgrade the verdict to "specification-matched sanity check" until the §4.3 benchmark runs.

**8. Executive-verdict empirical numbers with no code path and no JSON field.**
`INVERSE_PSYCHOPHYSICS_EXPEDITION.md:30` and `:184` report human similarity `38.44` for `(1,1)`, `24.88` for `(1,20)`, and `54.74` for `(30,30)`. `run_module_3_nonadditive_synergy` (`probe:1013-1122`) computes only `s_nmin = min(|A|,|B|)` and its permutation r/z; there is no cardinality-bucket aggregation anywhere in the probe, and `psychophysics_residual_results.json:363-382` contains no such fields. These three numbers are unreproducible from the shipped artifacts.
*Remediation:* either add the bucketed means to the probe and JSON (and re-pin `SHA256SUMS`), or strike the numbers from §2.4 and the summary matrix.

**9. `wc-opti/lean` is not buildable and is toolchain-unpinned.**
`wc-opti/lean/lakefile.toml:3` sets `defaultTargets = ["OptiEquiv", "VerifyAxioms", "UniversalJerkConservation", "VerifyUniversalJerkAxioms"]` and `:6,:9` declare `lean_lib` `OptiEquiv` and `VerifyAxioms`. Glob of `wc-opti/**` shows the directory contains only `lakefile.toml`, `UniversalJerkConservation.lean`, `VerifyUniversalJerkAxioms.lean` — `OptiEquiv.lean` and `VerifyAxioms.lean` do not exist, and there is **no `lean-toolchain`** and no `lake-manifest.json`. `lake build` fails on the missing modules and would not pin `v4.36.0`. The duplicate `UniversalJerkConservation.lean` is textually identical to the governed copy over lines 1-359 but carries no digest pin.
*Remediation:* drop the `OptiEquiv`/`VerifyAxioms` libs and targets (or restore those files), add `lean-toolchain` = `leanprover/lean4:v4.36.0` and a `packages: []` manifest, and add a `SHA256SUMS` entry asserting equality with `1eb0640394b4433d7b4ca91e4b8be6dc075284f8ab860e0bf4ef06cf00b41975`.

**10. Data ingestion is unpinned and mutable; hashes are post-hoc, never enforced.**
`probe_psychophysics_residual.py:52` `CACHE_DIR = Path("/tmp/psychophysics_data")`; `:55-88` `SOURCES` points at mutable `main`/`master` refs; `:91-113` `ensure_data()` downloads only if the file is missing/empty, then hashes and *records* — it never compares against an expected digest. A stale or silently-changed `/tmp` cache reproduces different headline numbers while `verify_inverse_psychophysics.py` still passes. The "Verified Input File SHA-256 Receipts" (`INVERSE_PSYCHOPHYSICS_EXPEDITION.md:105-114`) are therefore descriptive, not a control.
*Remediation:* add an `EXPECTED_SHA256` map keyed by filename, fail closed on mismatch, pin upstream commit SHAs in the URLs, and move the cache to a snapshot-relative or content-addressed directory.

---

## [P2]

**1.** `wc-opti/lean/UniversalJerkConservation.lean:342` (and `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/UniversalJerkConservation.lean:342`) — `(_hpq : p < q)` is never used; the goal reduces to `4*p*p > 0`, true for any `p ≠ 0` and any `q`. *Fix:* drop the binder or weaken to `p ≠ 0`, and correct the docstring's `alpha ∈ (0,1)` framing.

**2.** `wc-opti/lean/UniversalJerkConservation.lean:191` (both copies) — `have h1b : c ^ 2 * k = c ^ 2 * k := rfl` is a tautological, unused `have`. *Fix:* delete.

**3.** `wc-opti/lean/UniversalJerkConservation.lean:340-341` (both copies) — "Parseval White-Noise Obstruction for Proximal AdamW-Jerk vs Acc-Damp" names optimizer dynamics, Parseval, and white noise, none of which are formalized; the theorem is a cleared-denominator integer inequality. *Fix:* retitle to the algebraic content and move the AdamW interpretation to an explicitly informal remark.

**4.** `wc-spec/experiments/dec04_inverse_psychophysics/README.md:3` claims "19 domain theorems + 6 listSum lemmas"; `wc-spec/experiments/dec04_formal_governance_lean/README.md:3` claims "49 domain + 6 listSum". Actual: **7** public `listSum_*` theorems (`lean/QuasimetricHolonomy.lean:154,163,172,187,197,206,218`) + 1 private `listSum_congr:145`, and **18** domain theorems → 18+7=25 and 48+7=55. *Fix:* correct both splits to 18/7 and 48/7.

**5.** `verify_inverse_psychophysics.py:61-62` — `re.sub(r"/-.*?-/", "", lean_txt, flags=re.DOTALL)` is non-nested and non-greedy, and runs *before* the `--` line-comment strip, so a `/-` inside a `--` comment swallows real code up to the next `-/`; string literals are not handled at all. It happens to work on the current file only because it has no nested comments or strings. *Fix:* reuse the nested/string/char-aware `strip_lean_comments_and_literals` already implemented at `verify_sop12_formal.py:157-247`.

**6.** `verify_inverse_psychophysics.py:41` — `_require(("/" + "home" + "/") not in src, ...)` is string-split to avoid flagging itself, and only detects `/home/`. It passes `probe_psychophysics_residual.py:52`'s absolute `/tmp/psychophysics_data`, contradicting the module docstring's "zero host paths". *Fix:* scan for any absolute POSIX path literal (`/tmp/`, `/home/`, `/Users/`, `$HOME`) with an explicit allowlist, and exclude the verifier by filename rather than by obfuscation.

**7.** `verify_inverse_psychophysics.py:63` — forbidden list is only `import, sorry, admit, axiom, unsafe, native_decide, grind, funext`. It omits `Classical.choice` (claimed 0 in `README.md:3,8`), `partial`, `opaque`, `set_option`, `Lean.*`, `propext`, `Quot.sound`. *Fix:* extend the list to match the governance auditors plus `Classical.choice`/`partial`/`opaque`.

**8.** `verify_inverse_psychophysics.py:65-66` — `^theorem\s+` requires column 0 and only the *count* 25 is asserted; names are never compared to `lean/VerifyAxioms.lean` (which does correctly list all 25). *Fix:* assert set equality against an `EXPECTED_THEOREMS` tuple and against the `#print axioms` lines parsed from `VerifyAxioms.lean`.

**9.** `verify_sop12_formal.py:22` says "depth 4" but `:385` uses `depth >= 5`; `:23` says "`k = 0..5`" but `:393-397` runs a single `k=5` loop. `:416` builds `par_batch = [dispatch_one(e) for e in evs[:1]] + [dispatch_one(e) for e in evs[1:]]`, so `:419` `seq_batch == par_batch` is true by list-split identity — a tautological cross-check that cannot detect a divergence in the Lean `runSop12Batch` recursion. *Fix:* correct the docstrings, loop `k = 0..5`, and model the batch recursively (mirroring `Sop12ZeroDrop.lean:317-320`) with a non-trivial split point.

**10.** `probe_psychophysics_residual.py:224-247` — power iteration with rank-1 deflation and **no re-orthogonalization** against previously extracted vectors; observed uses `iters=65` (`:387`) while the permutation null uses `iters=45` (`:407`), giving asymmetric convergence bias in the `z_score`. *Fix:* re-orthogonalize (modified Gram–Schmidt) each new start vector and use identical iteration counts/tolerances for observed and null.

**11.** `probe_psychophysics_residual.py:418-419` — `n_perm=50` bounds the resolvable z and makes the SD estimate noisy; `:220` `mean_sd` uses the population SD (`/n`), inflating z by √(n/(n−1)) (≈1.01 at n=50). *Fix:* raise to ≥1000 permutations and use the sample SD (`/(n-1)`).

**12.** `probe_psychophysics_residual.py:338-352` — the 665/527-parameter Logistic-Tversky MLE runs a fixed 150 Gauss–Seidel sweeps with `S` clipped to ±10 and a `1e-6` ridge, with no convergence diagnostic; an unconverged fit inflates `chi2` and hence `z_chi2`. *Fix:* record the final max-|gradient| / ΔNLL and assert a tolerance, or run to convergence.

**13.** `probe_psychophysics_residual.py:587,597-598` — only **5** parametric-null datasets, each fit with `iters=22` versus `iters=38` for the observed data (`:572,577`); `:613` reports `√LRT` as a χ²₁ z despite β being selected over a 7-point sweep (`:576`) with β=1 on the boundary and 40 re-fitted knot parameters. *Fix:* equalize iteration budgets, raise to ≥200 null draws, and calibrate the LRT against the empirical null rather than √LRT.

**14.** `probe_psychophysics_residual.py:688` — the 20 descriptor means are divided by `ns` (count of "I smell something") while intensity/pleasantness use `cnts[st][20/21]`. Scale-invariant for `cos_dist`/`corr_dist`, but it distorts cross-molecule ranking on a single descriptor (e.g. `musky_top12` at `:919`). *Fix:* divide each descriptor by its own `cnts[st][i]`.

**15.** `probe_psychophysics_residual.py:887,954` — the "full-sample noise floor" is `sh_med * 0.5`; split-half noise scales as ~1/√2, not 1/2, so `est_full_sample_noise_floor_d_cos=0.0727` should be ≈0.1027 and the headline `DL-Phenylalanine` ratio `3.00×` becomes ≈2.12×. `INVERSE_PSYCHOPHYSICS_EXPEDITION.md:195` also says "across all 480 molecules" while the code filters to `nA>=5 and nB>=5` over one stimulus per CID and never reports the count. *Fix:* use the √2 correction (or bootstrap the full-sample floor), report the actual molecule count, and update `:30,195` and the JSON.

**16.** `probe_psychophysics_residual.py:872-889` — pairs are grouped by *identical* `CanonicalSMILES` and labelled "Exact 2D-identical stereoisomer pairs"; identical canonical SMILES means stereo is unresolved, not that the two CIDs are enantiomers. `"d_chem_2D": 0.0` (`:885`) is hardcoded and true by construction. *Fix:* rename to "stereo-unresolved identical-2D pairs", verify chirality from InChIKey/stereo flags before calling them stereoisomers, and compute the distance instead of asserting 0.0.

**17.** `probe_psychophysics_residual.py:1081` — `wt_max_syn` is computed and never used or emitted. *Fix:* delete or emit it.

**18.** `probe_psychophysics_residual.py:1056-1090` — Ax3's umami numbers come from a hardcoded Hill/EC50 model `u/(EC50(v)+u)` with literals `[3.2, 0.9, 0.2]` and `[1.3, 0.02]` transcribed from paper figures, not from any ingested corpus; the Lean axiom it is said to instantiate (`lean/QuasimetricHolonomy.lean:339-359`, `coopBilinear = u + gamma*u*v`) is a *different* functional form. `INVERSE_PSYCHOPHYSICS_EXPEDITION.md:185-188` presents this under "Verified Primary Open Dataset(s)". *Fix:* label it "published-parameter model evaluation (no raw data)", and either formalize the Hill form or state explicitly that the Lean theorem covers only the Yamaguchi bilinear limit.

**19.** `probe_psychophysics_residual.py:55-88` — licenses are asserted as string literals, never fetched. `INVERSE_PSYCHOPHYSICS_EXPEDITION.md:65` records that GitHub reports `license:null` for `cran/smacof` (overridden by `DESCRIPTION` GPL-3), while `:67` quarantines `anadat-r` for the same `license:null` signal; no `DESCRIPTION` receipt is shipped. *Fix:* fetch and digest-pin `DESCRIPTION`/`LICENSE` per source into `dataset_receipts`, and apply one consistent rule for `license:null`.

**20.** `INVERSE_PSYCHOPHYSICS_EXPEDITION.md:9` pins the probe at `sha256 3a0b392882072286fe94f462056263194aeecad89dc19c0e8b6fd66c1b14f9c0`, but `SHA256SUMS:8` pins the staged file at `48993ec91118b209539cbb7487e75fd8e2d485cd6d1f9feb21e63e233cc51e02` (the disclosed L53 edit at `README.md:18`). *Fix:* update the MD receipt to the staged digest and note the pre-edit upstream digest separately.

---

FILES_INSPECTED:

Read-only, single-agent; no shell/build/test execution was permitted, so **no Lean compile, `leanchecker`, `#print axioms`, or Python run was performed** — all soundness/purity conclusions below are from source inspection and hand-recomputation, and all digest claims are cross-referenced between documents rather than recomputed.

- `wc-opti/lean/UniversalJerkConservation.lean` 1-359 (of 360)
- `wc-opti/lean/VerifyUniversalJerkAxioms.lean` 1-10 (of 11)
- `wc-opti/lean/lakefile.toml` 1-15 (of 16)
- `wc-spec/experiments/dec04_formal_governance_lean/README.md` 1-20 (of 21)
- `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/UniversalJerkConservation.lean` 1-359 (of 360)
- `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/VerifyAxioms.lean` 1-10 (of 11)
- `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/Sop12ZeroDrop.lean` 1-260, 261-501 (of 502)
- `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/verify_sop12_formal.py` 1-320, 321-624 (of 625)
- `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/Law2bTransformRescue.lean` 1-310, 311-611 (of 612)
- `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/verify_law2b_formal.py` 1-335, 336-661 (of 662)
- `wc-spec/experiments/dec04_inverse_psychophysics/README.md` 1-18, 19 (of 19)
- `wc-spec/experiments/dec04_inverse_psychophysics/lean/QuasimetricHolonomy.lean` 1-373 (of 374)
- `wc-spec/experiments/dec04_inverse_psychophysics/lean/VerifyAxioms.lean` 1-27 (of 28)
- `wc-spec/experiments/dec04_inverse_psychophysics/lean/lakefile.toml` 1-9 (of 10)
- `wc-spec/experiments/dec04_inverse_psychophysics/lean/lean-toolchain` 1-1 (of 2)
- `wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py` 1-92 (of 93)
- `wc-spec/experiments/dec04_inverse_psychophysics/INVERSE_PSYCHOPHYSICS_EXPEDITION.md` 1-347 via 1-146 + 146-335 + 336-348 (of 348)
- `wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py` 1-470, 471-940, 941-1397 (of 1398)
- `wc-spec/experiments/dec04_inverse_psychophysics/psychophysics_residual_results.json` 1-360, 361-710 (of 711)
- `wc-spec/experiments/dec04_formal_governance_lean/SHA256SUMS` (full, 16 entries)
- `wc-spec/experiments/dec04_inverse_psychophysics/SHA256SUMS` (full, 10 entries)
- `wc-spec/experiments/dec04_formal_governance_lean/{sop12_zero_drop,law2b_transform_rescue,universal_jerk_conservation}/lakefile.toml` (full)
- `wc-spec/experiments/dec04_formal_governance_lean/{sop12_zero_drop,law2b_transform_rescue,universal_jerk_conservation}/lake-manifest.json` (full)
- `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/lean-toolchain` (full)
- `wc-spec/experiments/dec04_inverse_psychophysics/lean/lake-manifest.json` (full)
- Directory inventories: `wc-opti/**` (56 files), `wc-spec/experiments/dec04_formal_governance_lean/**` (17), `wc-spec/experiments/dec04_inverse_psychophysics/**` (11)

Clean bills confirmed by inspection (no finding raised): zero `sorry`/`admit`/`axiom`/`unsafe`/`opaque`/`partial`/`native_decide`/`grind`/`funext`/`Classical.*`/`set_option`/`Lean.*` in all four proof modules (repo-wide `*.lean` token scan; only `import` hits are the three `VerifyAxioms` drivers); `VerifyAxioms` coverage is complete and exact (8/8 UniversalJerk, 25/25 QuasimetricHolonomy, 11/11 Sop12 and 11/11 Law2b via `EXPECTED_THEOREMS`); no bare `assert` in any of the four Python modules (all use `need`/`_require`); all RNG is explicitly seeded (`random.Random(17/42/99/77/2026/100+i/200+i/300+i/500+sd/sd+1000/seed+101/seed+202)`); no `NaN`/`Infinity`/`-0.0` literals in the results JSON; no train/test leakage in Module 5 (test rows used only in eval, identical paired datasets across arms, 36 params/arm verified); hand-recomputation confirms the JSON is internally consistent with the probe (Hodge orthogonality and `n/2` cycle-energy identity verified analytically for n=3,4; `grad+curl=100%`; `‖A_grad‖²+‖A_curl‖²=‖A‖²`; all z-scores, χ²/df, df=595/465, β-sweep LRTs, √1357.64=36.85, Snitz R² ratio 6.6, umami 0.7793/8.06/0.5952, and all Module-5 means/SDs/win-counts); `discrete_euler_lagrange_impulse`, `d3_zero_implies_quad`, `sawtooth_amplification`, `c1Kink_jerk_pos`, `sympForm_holonomy_eq_twice_area`, `scaledCurl_div_free`, `scaledCurl_delta1`, `hodge_grad_curl_orthogonal`, `no_premature_close`, and `oversimplification_guard` were each re-derived and are genuine, non-vacuous, and load-bearing (both governance packages include explicit unconstrained counterfactual separation theorems).


---

## T2 (DetReduce Gate 0 + HALO RLVR/TSD) — `vibe / mistral-large-4-0`
- **Log:** `VIBE_T2.log` (`sha256: 296e27edaae8f03c0db7ac8baff167db51fdcda38f8f7781aa32d8509e31d149`)

All batches inspected. Compiling the audit verdict.

VERDICT: CONDITIONAL_PASS
COUNTS: P0=0 | P1=0 | P2=3

Findings:

1. [P2] `wc-opti/experiments/dec04_detreduce_gate0/probe_l20_wm_dnu.py:731-733` — `main()` resolves input data via `Path(os.path.expanduser("<HOME>/Projects/expedition/studies/halo_loom_creative_prime"))`, a host-relative path that contradicts the file's own "0 host paths" guardrail claim and evades `test_dec04_detreduce_gate0.py:57`'s hygiene scan, which only greps for the literal `"/home/"`. Remediation: inject the data dir via env var or CLI arg; extend the AST hygiene check to reject `os.path.expanduser`/`Path.home()` in probe scripts.

2. [P2] `wc-opti/experiments/dec04_detreduce_gate0/probe_detreduce_gate0.py:236-249` (`safe_radix_shift`) and `:185-191` (`ceil_pow2`) — no `NaN`/`Inf` guards: `math.frexp(float('nan'))`/`frexp(inf)` return `(nan/inf, 0)`, so `Q_safe` is computed as if finite and the `2^62` bound is silently unenforced for non-finite `max_term_abs`; `ceil_pow2(nan)` returns `1.0` via the `m == 0.5` fallthrough. The unit test (`:84-89`) only exercises finite positive values, so the `max_abs=0`/`-0.0` case is covered (returns 30) but `NaN`/`Inf`/subnormal-input paths are untested. Remediation: add `_require(math.isfinite(max_term_abs) and max_term_abs >= 0.0, ...)` in `safe_radix_shift` and an explicit finite check in `ceil_pow2`, plus negative test cases.

3. [P2] `wc-opti/experiments/dec04_detreduce_gate0/README.md:3-9` — headline "PASS GO sm_120a" and "Reproduces ... on hardware-faithful Blackwell NVFP4" could be misread as hardware-verified; the text does state CPU-only/`0 GPU spend`, so scoping is honest, but the "GO sm_120a" label front-runs the actual `sm_120a` runs gated behind Day-1/Day-3 in `NEO_LAB_ACQUISITION_MASTERPLAN.md`. Remediation: relabel to "CPU-sim PASS; sm_120a hardware gate pending".

Verified clean (no findings): `test_dec04_detreduce_gate0.py` uses `_require` exclusively (0 bare asserts, AST-enforced), seeded RNG (`20261204`), includes a working negative control (`dyn_ulp > 0`), and cross-checks the locked JSON's `deterministic_sha256` (`198a60fe...`) which matches `detreduce_gate0_results.json:2` and the README claim; exact-`Fraction` TSD derivations in `verify_apollo_rl_dynamics.py` (`1/(G-1)`, `(G-1)/G`, `(L-1)/L` KL dilution, Hodge holonomy identity `ΣH² = (n/2)||A_curl||²`) are internally consistent with `PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md`; the `wc-spec/.../verify_apollo_rl_dynamics.py` header (lines 1-120) is identical to the `wc-opti` copy; `license: null` repos (MoLT, leanncd, three-check-qutrit-codes) are quarantined as zero-copy in `PORTALS_DEC04_SYNTHESIS.md` §7 and killed in the masterplan; M4-Lite Zone-B `O_NOFOLLOW`/quarantine language in `HALO_DEC13_RLVR_CURE_SPEC.md` §3 is spec-level and consistent with the masterplan; no stale hashes or broken paths found beyond finding 1.

FILES_INSPECTED:
- wc-opti/experiments/dec04_detreduce_gate0/README.md (1-20)
- wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py (1-172)
- wc-opti/experiments/dec04_detreduce_gate0/detreduce_gate0_results.json (1-255)
- wc-opti/experiments/dec04_detreduce_gate0/HUNT_LIVE_PROBES.md (1-179)
- wc-opti/experiments/dec04_detreduce_gate0/NEO_LAB_ACQUISITION_MASTERPLAN.md (1-127)
- wc-opti/experiments/dec04_detreduce_gate0/probe_detreduce_gate0.py (1-350, 351-700, 701-1033)
- wc-opti/experiments/dec04_detreduce_gate0/probe_l20_wm_dnu.py (1-430, 431-857)
- wc-opti/experiments/dec04_detreduce_gate0/probe_fp4_cayley_bent4.py (1-400, 401-800, 801-1137)
- wc-opti/experiments/dec04_detreduce_gate0/PORTAL_SELENITE_QWEN4_EXCAVATION.md (1-60; directory listing confirms only remaining PORTAL file)
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/README.md (1-21)
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py (1-400, 401-800, 801-1189)
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md (1-222)
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/PORTAL_COMMIT_TINKLING_EXCAVATION.md (1-188)
- wc-spec/experiments/dec04_halo_rlvr_cure/README.md (1-20)
- wc-spec/experiments/dec04_halo_rlvr_cure/HALO_DEC13_RLVR_CURE_SPEC.md (1-57)
- wc-spec/experiments/dec04_halo_rlvr_cure/PORTALS_DEC04_SYNTHESIS.md (1-116)
- wc-spec/experiments/dec04_halo_rlvr_cure/verify_apollo_rl_dynamics.py (1-120, header consistency vs wc-opti copy)
- Directory listings: wc-opti/experiments/dec04_detreduce_gate0/, wc-spec/experiments/dec04_halo_rlvr_cure/ (remaining PORTAL_SELENITE_QWEN4_EXCAVATION.md in wc-spec is same-family doc; NEO_LAB copy not re-read)


---

## T2 (DetReduce Gate 0 + HALO RLVR/TSD) — `hermes / tencent/hy4`
- **Log:** `HERMES_T2.log` (`sha256: eb6346e0029178b5ec8426614371d0e4c0b6e3e575db22868ea4f0675b8af457`)

VERDICT: CONDITIONAL_PASS
COUNTS: P0=0 | P1=7 | P2=9

[P0]
None. The Gate-0 CPU oracle's Test-3 numbers are exactly reproducible from `probe_detreduce_gate0.py` (e.g. `fixA_Q_safe` 51/38/32/28/25 and `fixB_Q_static` 36/36/30/26/26 all match `detreduce_gate0_results.json:421-495`), the OCP E4M3 (127 finite values, max 448, min subnormal 2^-9)/E2M1 tables and int64 tree reduction are mathematically sound, and the Part-1 `Fraction` proofs (1/(G-1) unbiasedness, (G-1)/G attenuation, 1/L KL dilution, Hodge identity) are correct. No silent numerical corruption of the shipped results was found.

[P1]
1. `wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py:106-117` — Tautological primary test / data leakage. `batch_ab = np.concatenate([seq_a, seq_b_outlier], axis=0)` (L109), so `batch_ab[0:1]` (L113) is literally `seq_a`; `s_fix_b1` and `s_fix_b2` are therefore identical and `deq_a_b1`/`deq_a_b2` (L114-115) quantize the same array, making `fix_a_ulp == 0` (L117) true by construction. The 64× Seq-B outlier never enters Seq A's scale, so "Fix A batch-amax invariance" is never tested. Remediation: call `gate0.run_test1_batch_amax_leak([0])` and assert its FixA `unique_digests_of_4_max == 1` / `max_ulp_vs_b1 == 0` over B∈{1,2,8}; keep a paired negative control proving a single shared-batch scale drifts.

2. `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py:1161-1166,1181-1184` — `-O` output divergence. `report["env"]["python_optimize"] = sys.flags.optimize` is inside the printed `json.dumps(report,...)` (L1184) but excluded from `canonical_payload_sha256` (L1181). The documented `-I -O -B` run (`README.md:17`) prints optimize=1 vs 0 otherwise, so stdout is NOT bit-identical across the three modes; only the internal hash is. `README.md:5`, `PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:10,147,220`, `wc-spec/.../README.md:11` claim unqualified "3× -I bit-exact / bit-identical parity". (Both verifier copies are byte-identical per SHA256SUMS `74d5c0ec...`; `check_ast_hygiene` confirms 0 bare asserts, so `-O` does not strip logic — the divergence is purely the printed `env`.) Remediation: exclude `env` from printed output (emit only `canonical_payload_sha256`) or normalize `python_optimize`; restate the parity claim as hash-level.

3. `wc-opti/experiments/dec04_detreduce_gate0/README.md:1,3,6,8`; `wc-spec/experiments/dec04_halo_rlvr_cure/HALO_DEC13_RLVR_CURE_SPEC.md:15` — CPU-only oracle given silicon sign-off language. Every run is `CUDA_VISIBLE_DEVICES=""` numpy CPU simulation (README:13-17; `probe_detreduce_gate0.py:26`), yet docs assert "PASS GO sm_120a", "hardware-faithful Blackwell NVFP4", "0 extra HBM passes" (also `probe_detreduce_gate0.py:21`). No sm_120a kernel, SASS, or HBM measurement exists. `sm_120`/`sm_120a` also inconsistent: `NEO_LAB_ACQUISITION_MASTERPLAN.md:35` says block-scaled NVFP4 MMA needs `sm_120a` NOT `sm_120`, while `HUNT_LIVE_PROBES.md:179` and `PORTAL_SELENITE_QWEN4_EXCAVATION.md:21,25` say `sm_120`. Remediation: downgrade to "CPU-oracle PASS; sm_120a silicon validation pending" and normalize `sm_120a` for `kind::mxf4nvf4`.

4. `wc-opti/experiments/dec04_detreduce_gate0/probe_l20_wm_dnu.py:635-639` — Probe 1 unreproducible + host path. `os.path.expanduser("<HOME>/Projects/expedition/studies/halo_loom_creative_prime")` + `_require(handoff_path.is_file(), ...)` (L638). Glob checks show `h200_w2_truss_handoff.json` and `modal_h200_w2_receipt.json` are absent from the entire snapshot, so `main()` cannot run and all `HUNT_LIVE_PROBES.md` Probe-1 tables are unverifiable. The `<HOME>/Projects` path contradicts `HUNT_LIVE_PROBES.md:5` "0 host leaks", masterplan:117 "zero host paths", and the verifier docstring "0 host paths". Remediation: bundle the two frozen JSONs (or a deterministic generator) under the experiment dir and resolve via `Path(__file__).resolve().parent`; remove `expanduser`.

5. `wc-opti/experiments/dec04_detreduce_gate0/probe_fp4_cayley_bent4.py:41,268-279,294-295` — "int64" reduction is Python bigint, not int64. `_INT64_RADIX_BITS=30` is fixed; `int64_tree_sum_exact` sums unbounded Python `int` with no 2^63 guard, no wraparound model, no `Q_safe`. Probe 2 therefore cannot detect Gate-0's R3 `2^63` overflow detonator, yet `HUNT_LIVE_PROBES.md:16,127` and masterplan:24 cite its "int64 O(log|G|) PASS" as the surviving deterministic primitive; masterplan:33 itself flags fixed 2^30 as Detonator #1. Remediation: implement fixed-width `np.int64` with explicit `N*max|x|*2^Q < 2^63` pre-check and adopt adaptive `safe_radix_shift` from `probe_detreduce_gate0.py`; re-run the 20-perm oracle under Q=30 and Q_safe.

6. `wc-spec/experiments/dec04_halo_rlvr_cure/HALO_DEC13_RLVR_CURE_SPEC.md:36-42` (+ `README.md:10`, `NEO_LAB_ACQUISITION_MASTERPLAN.md:57,105-111`) — M4-Lite Zone-B PDF airlock / `O_NOFOLLOW` / quarantine is spec-only. Spec mandates `O_NOFOLLOW`, ≤10 MiB cap, isolated sandbox, fail-closed SHA-256 receipt; the README lists it as a verified "Key Artifact"; the masterplan budgets $34 and claims "0% ASR"/"gVisor Zone-B non-interference theorem". Glob checks: no `*airlock*`, no `*supervision*` file anywhere; `verify_apollo_rl_dynamics.py` has zero file I/O; `O_NOFOLLOW` appears only as a third-party Tinkling bug note (`PORTAL_COMMIT_TINKLING_EXCAVATION.md:146`) and in the spec. Remediation: land `supervision_airlock.py` with `os.open(..., O_NOFOLLOW|O_EXCL)`, byte cap and fail-closed JSON, pin its digest in SHA256SUMS; otherwise relabel all "verified/0% ASR" language as planned-unimplemented.

7. `wc-opti/experiments/dec04_detreduce_gate0/probe_detreduce_gate0.py:121-128,213-225,228-293` — No non-finite/edge-case guards. `ceil_pow2(inf)`/`ceil_pow2(nan)` both silently return `1.0` (`math.frexp` → `(inf|nan, 0)`, `ldexp(1,0)=1`, L124-128); `safe_radix_shift(inf|nan, N)` returns 52 with no guard (L220-225), then `np.rint(arr*scale)`→inf/nan→`.astype(np.int64)` (L270) raises under `-W error` or yields INT64_MIN; `N=0` crashes at `partials.append(cur[..., 0])` (L283, empty axis); subnormal scales are floored to 2^-100 (L123) and tiny products vanish under `min(52,...)`; `-0.0` becomes `+0.0` (L106). `max_abs=0`/`N=0`/subnormal/NaN/Inf/-0.0 are all untested (`test_...py:69-81` uses only 9 finite positives). Remediation: explicit `math.isfinite`/`>0`/`N>0` guards with defined semantics; add dedicated edge-case unit tests; document `-0.0` handling.

[P2]
1. `wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py:35,134-143` — Self-referential receipt check. `EXPECTED_DET_SHA256` (L35) is a hardcoded copy of the locked file's own `deterministic_sha256` field; the test never recomputes the canonical hash from `probe_detreduce_gate0.py:993-997` nor re-runs Test-1/Test-2, so any non-hash field can be edited while the test still passes. Remediation: recompute `sha256(json.dumps(payload, sort_keys=True, indent=2))` in the test and compare; re-run seeded probe functions against locked values.

2. `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py:257-259` — Tautological G=32 check. `Fraction(31,32)-Fraction(1) == Fraction(-1,32)` is a constant identity; the exhaustive `3^G` enumeration covers only G=2,3,4 (L178), so the headline "-3.125% at G=32" (`README.md:7`, spec:21, `PORTAL_APOLLO...:24`) is extrapolated not verified. Remediation: derive (G-1)/G symbolically for general G and remove the vacuous `_require`.

3. `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py:692,698-708,723-739` — "DetReduce-Core Fix A" bridge is assumption-as-result. L702 hardcodes "q == pi bit-for-bit, rho == 1, nuis == 0" and samples `z_pi` directly from `p_pi`; no DetReduce code is imported/called. "restores 100% ESS" (`README.md:8`, `PORTAL_APOLLO...:187`, spec:20) is asserted, never measured — `ess_fracs` is populated only for Capped-IS (L698-699). `spurious_zero_gap_no_is` (L692) is dead. Remediation: link to `probe_detreduce_gate0.py` or label the arm "ideal 0-drift baseline"; compute/report Fix A ESS/G; delete dead code.

4. `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py:28,42,409-1155` (+ `README.md:3`, spec:21) — "0-float / exact-Fraction" scope overclaim. Part 1 is genuinely `Fraction`-only, but Part 2 (2A-2D) is entirely numpy float64, including the "conformal/symplectic Hodge curl" (L803-900); the "Fisher gauge invariance <3e-16" claim is enforced only at `<1e-9` (L1007). Remediation: scope "0-float" to Part 1; state float64 tolerances; align `<3e-16` with the actual gate.

5. `wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py:52-64` — Incomplete host-path hygiene. `check_ast_hygiene` rejects only the literal `"/home/"` (L62); it misses `<HOME>/Projects/expedition/...` (`probe_l20_wm_dnu.py:635`), `$HOME/Projects/...`, `/Users/`, `/mnt/`. Remediation: regex for `<HOME>/`, `$HOME/`, `/home/`, `/Users/`, `/root/`, `/mnt/`, `/tmp`; also scan `.md` files, not just `*.py`.

6. Broken/scratch paths & unverifiable SHA-256 pins. `HUNT_LIVE_PROBES.md:7-8` pins `scratch/probe_l20_wm_dnu.py` / `scratch/probe_fp4_cayley_bent4.py` (hash values themselves match `SHA256SUMS:7-8`, but the `scratch/` location does not exist); `HUNT_LIVE_PROBES.md:9,27,80` cite `studies/halo_loom_creative_prime/data/*.json` and `src/modal_creative_prime_h200.py:1187-1188/:830`; `NEO_LAB_ACQUISITION_MASTERPLAN.md:11,15-17` pin `scratch/NEO_LAB_IC_DOSSIER.md` and `verification/reports/IC_REDTEAM_*.md`; `PORTAL_APOLLO...:12-14,219,221` and `PORTAL_COMMIT_TINKLING...:7-8,165` pin `scratch/INTERPOSE_*.json` / `tools/tavily_client.py`. Glob checks: all absent (0 hits). Remediation: snapshot-relative paths + bundled artifacts, or mark "external, not included" and drop digest/AST-node claims.

7. Host paths in markdown contradict "0 host paths". `wc-opti/.../PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:147` and `wc-spec/.../PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:147` use `$HOME/Projects/expedition/scratch/verify_apollo_rl_dynamics.py`; `wc-opti/.../PORTAL_SELENITE_QWEN4_EXCAVATION.md:9` and `wc-spec/.../PORTAL_SELENITE_QWEN4_EXCAVATION.md:9` use `$HOME/Projects/expedition/scratch/INTERPOSE_SELENITE_QWEN4.json`. Yet `PORTAL_APOLLO...:219,222` claims "0 host paths" via `aletheia audit-check --include-host-hygiene`; verifier docstring:28 says "0 host paths". Remediation: sanitize to `Path(__file__).resolve().parent / ...`; re-run audit-check on the sanitized docs.

8. `wc-opti/experiments/dec04_detreduce_gate0/probe_fp4_cayley_bent4.py:107-114` — Incorrect FP32 ULP ordering. `fp32_ulp_diff` maps negative patterns with `0x80000000 - ia` (L111-112) instead of the correct `-0x80000000 - ia` used at `probe_detreduce_gate0.py:204`; -0.0 maps to 2^32 while +0.0 maps to 0, so mixed-sign comparisons give spurious ULP distances. Remediation: use `-0x80000000 - ia` and add a mixed-sign regression test.

9. `wc-opti/experiments/dec04_detreduce_gate0/probe_detreduce_gate0.py:84,216,224-225` — Dead constant + conditional guarantee. `_INT64_SAFE_CAP = 1<<62` (L84) is never referenced; the bound is hard-coded as `62 - bits_n - e_max` (L224) and the overflow check uses `_INT64_MAX` (L251). The `max(-60, ...)` floor (L225) can violate the L216 docstring "strictly guarantees zero signed int64 overflow for ANY summation order": when `bits_n + e_max > 122`, Q floors at -60 and `N*max_abs*2^Q` can exceed 2^62 (caught only by the later overflow flag, not prevented). Remediation: use `_INT64_SAFE_CAP` in `safe_radix_shift`, drop/return-sentinel on the -60 floor, and assert the post-clamp bound.

FILES_INSPECTED:
- wc-opti/experiments/dec04_detreduce_gate0/README.md:1-20
- wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py:1-172
- wc-opti/experiments/dec04_detreduce_gate0/detreduce_gate0_results.json:1-255, 256-501
- wc-opti/experiments/dec04_detreduce_gate0/HUNT_LIVE_PROBES.md:1-179
- wc-opti/experiments/dec04_detreduce_gate0/NEO_LAB_ACQUISITION_MASTERPLAN.md:1-127
- wc-opti/experiments/dec04_detreduce_gate0/probe_detreduce_gate0.py:1-350, 351-700, 701-1033
- wc-opti/experiments/dec04_detreduce_gate0/probe_l20_wm_dnu.py:1-430, 431-857
- wc-opti/experiments/dec04_detreduce_gate0/probe_fp4_cayley_bent4.py:1-400, 401-800, 801-1137
- wc-opti/experiments/dec04_detreduce_gate0/PORTAL_SELENITE_QWEN4_EXCAVATION.md:1-283 (additional PORTAL_*.md)
- wc-opti/experiments/dec04_detreduce_gate0/SHA256SUMS:1-9
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/README.md:1-21
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py:1-400, 401-800, 801-1189
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:1-222
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/PORTAL_COMMIT_TINKLING_EXCAVATION.md:1-188
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/SHA256SUMS:1-4
- wc-spec/experiments/dec04_halo_rlvr_cure/README.md:1-20
- wc-spec/experiments/dec04_halo_rlvr_cure/HALO_DEC13_RLVR_CURE_SPEC.md:1-57
- wc-spec/experiments/dec04_halo_rlvr_cure/PORTALS_DEC04_SYNTHESIS.md:1-116
- wc-spec/experiments/dec04_halo_rlvr_cure/verify_apollo_rl_dynamics.py:1-120 (header identical to wc-opti copy; both pinned 74d5c0ec...)
- wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_SELENITE_QWEN4_EXCAVATION.md:1-283 (additional PORTAL_*.md)
- wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_COMMIT_TINKLING_EXCAVATION.md:1-188 (additional PORTAL_*.md)
- wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:1-222 (additional PORTAL_*.md)
- wc-spec/experiments/dec04_halo_rlvr_cure/SHA256SUMS:1-10
- Read-only glob/content existence checks only (single agent, no shell/write/subagents): PORTAL_*.md discovery; absent-artifact checks for SHA256SUMS, h200_w2_truss_handoff.json, modal_creative_prime_h200.py, IC_REDTEAM_*.md, loom_gate_v2.py, NEO_LAB_IC_DOSSIER.md, *airlock*, *supervision*; host-path and O_NOFOLLOW content scans; bare-`assert` scans in all three *.py directories (0 matches).

session_id: local-526188fa52ef9c374549cc651226316389ebf76599e9eeae1d654d83f267b67c


---

## T2 (DetReduce Gate 0 + HALO RLVR/TSD) — `qwen / qwen4-max`
- **Log:** `QWEN_T2.log` (`sha256: 0c072f44b68396980c36cb2724e8d693d666535d67f8e3877d88562ae468e7e5`)

VERDICT: CONDITIONAL_PASS
COUNTS: P0=0 | P1=3 | P2=8

[P0]
None. Core Fix A invariance math (pow2 per-sequence/per-row amax + block-intact E4M3 + exact int64 balanced tree), the OCP E4M3/E2M1 RTN tables (ties-to-even on code parity), and all exact-`Fraction` TSD derivations (sum rule, `1/(G-1)` unbiasedness, `(G-1)/G` attenuation, token-1 `1/L` KL dilution, Hodge orthogonality/holonomy identity, Fisher `W=0`, Adam `101×` counterfactual, stratified-variance `3.2877×`) were re-derived by hand and are correct. No bare `assert`s, no unseeded RNG, no `license: null` code copied (MoLT/ulg/qutrit siblings issue-only/quarantined; Apollo MIT; verifier zero-shared-code). No fabricated evidence: JSON/doc/code numbers are internally consistent.

[P1]
1. `wc-opti/experiments/dec04_detreduce_gate0/probe_detreduce_gate0.py:213-225` (+`:121-128`, `:245-270`) and `wc-spec/experiments/dec04_halo_rlvr_cure/HALO_DEC13_RLVR_CURE_SPEC.md:14` — Reduction safety envelope is not unconditional as documented. `safe_radix_shift` clamps `Q` to `[-60,52]`; for `N*max_abs > 2^122` the `-60` floor makes `N*max_abs*2^Q > 2^62`, contradicting the docstring/spec guarantee "`N*max_abs*2^Q_safe <= 2^62` (0 overflow across all splits/permutations)". Non-finite inputs violate "never silently wraps": `ceil_pow2(NaN/Inf)→1.0` silently; in `int64_tree_sum_checked`, `NaN` yields `overflow=False` (NaN comparisons) then `scaled.astype(int64)` (UB/`RuntimeWarning`, error under `-W error`); `Inf` reaches the wrap branch and `int(inf)` raises `OverflowError`. Spec formula also uses `ceil_log2` while code uses `frexp` exponent (off-by-one at exact powers of 2). Unit test (`test_...py:76-80`) only covers `max_abs ≤ 1e6`. Remediation: add `_require(math.isfinite(...))` fail-closed guards in `ceil_pow2`/`safe_radix_shift`/`int64_tree_sum_checked`; remove the unsafe `-60` floor (return flagged overflow/saturation instead); reconcile spec formula with `frexp`-based implementation; add edge tests for `0`, `-0.0`, subnormals, `NaN`, `±Inf`, `N=0`, and `>2^122` magnitudes.

2. `wc-opti/experiments/dec04_detreduce_gate0/probe_l20_wm_dnu.py:636-640` — Probe 1 is not reproducible from the snapshot and contradicts its hygiene claim. `main()` hardcodes `Path(os.path.expanduser("<HOME>/Projects/expedition/studies/halo_loom_creative_prime"))` and `_require`s two frozen H200 JSONs that are not shipped; `HUNT_LIVE_PROBES.md:5` claims "0 host leaks … verified with `python3 -W error -I -B`". The `expanduser("<HOME>/…")` form evades the test's literal `"/home/"` scan (`test_dec04_detreduce_gate0.py:61`). Remediation: ship the frozen inputs (or a receipt-pinned fixture) and resolve paths relative to `__file__`/env with a fail-closed skip receipt; extend the hygiene check to flag tilde/`expanduser`/`$HOME`; correct the "0 host leaks / verified" claim to scope Probe 1 as data-dependent.

3. `wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py:134-142` (+`:34`) — Locked-receipt verification is not content-binding (partially tautological). The suite checks `locked["deterministic_sha256"] == EXPECTED_DET_SHA256` (a hardcoded constant) and a few headline booleans, but never recomputes the SHA-256 from the JSON body, and never regenerates `test1`/`test2`. The probe computes the hash over the payload excluding `{deterministic_sha256, wall_sec}` (`probe_detreduce_gate0.py:993-997`), so altered `test2` numbers would still pass. Remediation: recompute `sha256(json.dumps({k:v for k,v in locked.items() if k not in ("deterministic_sha256","wall_sec")}, sort_keys=True, indent=2))` and compare; ideally re-run `probe.main()` into a temp path and diff the full payload against the locked receipt.

[P2]
1. `wc-opti/experiments/dec04_detreduce_gate0/probe_fp4_cayley_bent4.py:107-114` — `fp32_ulp_diff` sign-magnitude mapping is wrong in Python: `ia = 0x80000000 - ia` uses the positive literal `2^31`, shifting all negatives by `+2^32`; cross-sign pairs and `-0.0` vs `+0.0` report inflated ULP (e.g. `-0.0/+0.0 → 4294967296` instead of `0`). Inconsistent with the correct `max_ulp_diff_fp32` in `probe_detreduce_gate0.py:196-206`. Does not flip the int64 PASS (digest-based) but misreports baseline drift. Remediation: use `ia = -0x80000000 - ia` (as in the gate0 probe) or the unsigned `~u` mapping.

2. `wc-opti/experiments/dec04_detreduce_gate0/probe_fp4_cayley_bent4.py:268-279` (+`:41-42`) — `int64_tree_sum_exact` reduces unbounded Python `int` at fixed radix `2^30` with no int64 overflow guard; "int64" semantics are unenforced (the exact `2^63` detonator-#5 risk). Safe for the tested `B=32`, `|x|≤240` oracle, but the function itself provides no bound. Remediation: add an L1/`2^63` guard (mirror `int64_tree_sum_checked`) or document the fixed-radix precondition explicitly at the call sites.

3. `wc-opti/experiments/dec04_detreduce_gate0/README.md:1,6,8` and `wc-spec/.../HALO_DEC13_RLVR_CURE_SPEC.md:15` — CPU-vs-hardware scoping: "Key Verified Findings" lists "`0` extra HBM passes in Split-KV attention" and "`PASS GO sm_120a`", which are design-intent/go-no-go labels, not CPU-measurable facts (status line correctly says CPU-only oracle). Remediation: move the HBM-pass claim to "design intent (pending `sm_120a` measurement)" and label "GO `sm_120a`" as a spend decision gated on the CPU oracle, consistent with the masterplan's PP1/PP2 hardware gates.

4. `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/README.md:11` and `wc-spec/.../HALO_DEC13_RLVR_CURE_SPEC.md:32` — Headline arithmetic pairing mismatch: "`0.1651 -> 0.0032` (`-99.3%` vs Raw GARL)". `0.0032/0.1651 = -98.1%`; the `-99.3%` figure actually corresponds to hack+bloat `0.7786 → 0.0052` (portal §4.2). Remediation: pair `-99.3%` with `0.7786 → 0.0052` (vs A1) or recompute the steady-hack percentage (`-98.1%` vs A3, `-99.6%` vs A1 steady `0.7396`).

5. `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py:616-617,636,639` vs `:631,643,647,650` — Stale part2b docstring/comments contradict code: docstring `sigma_tok = 0.01` and `L ∈ {16,128,512,1024}` vs code `0.015`/`0.045` and `L` including `2048`; comment `delta_theta = u_true*0.05` vs code `0.10*u_true`; comment "mean +0.0008" vs code `alpha_l = 0.0010*L`. Code is self-consistent and matches portal tables; comments are misleading. Remediation: sync docstring/comments to the actual parameters.

6. `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py:590-607,722-740,803,1181-1183` and `README.md:5` — TSD headline magnitudes are under-guarded and not receipt-locked. part2a guards only directional inequalities (`>10×`, `>`, `<`), not "100% / `0.01536→0.00000` / `10/10→0/10`"; part2b guards `0.5×`/`5×`, not `117×–157×`/`6.83×–8.47×`; part2c guards `z>10`, not `2952/2230`; transverse `missed_fraction` is unguarded. Unlike Gate-0, no locked results JSON is shipped, so `a3bcd24dcee42ac6` is only re-checkable by re-running. Remediation: tighten guards to the claimed magnitudes (or report them as observed, not guaranteed) and emit a SHA-256-pinned locked receipt JSON for the TSD verifier.

7. `wc-opti/experiments/dec04_detreduce_gate0/HUNT_LIVE_PROBES.md:7-9`, `PORTAL_SELENITE_QWEN4_EXCAVATION.md:10`, `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:13-16,131,166`, `wc-spec/experiments/dec04_halo_rlvr_cure/PORTALS_DEC04_SYNTHESIS.md:7-9` — Stale `scratch/` and `$HOME/Projects/expedition/…` host paths reference artifacts (interposition JSONs, frozen H200 data, upstream verifier copy) not present in the snapshot; shipped probes live at the experiment root (SHA256SUMS hashes match, path labels do not). Remediation: rewrite provenance paths to the shipped relative locations or mark them explicitly as external/unshipped, and strip `$HOME` host paths from sanitized markdown.

8. `wc-opti/experiments/dec04_detreduce_gate0/probe_detreduce_gate0.py:37,84` and `probe_l20_wm_dnu.py:312,332-334` — Minor hygiene/precision: unused `import struct` and unused `_INT64_SAFE_CAP` (the `2^62` cap is hardcoded in `safe_radix_shift`); `numerical_range_diagnostics` is labeled "Exact numerical range" but `w(M)` is a 36-angle grid + golden-section search (approximate, may miss maxima between grid points), and the comment says "top-2 local maxima" while code takes `[:3]`. Remediation: remove dead import/constant; rename to "numerical-range enclosure (grid + golden-section)" and fix the top-2/top-3 comment; optionally add a convergence/negative control for the `w(M)` search.

FILES_INSPECTED:
- wc-opti/experiments/dec04_detreduce_gate0/README.md:1-20
- wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py:1-172
- wc-opti/experiments/dec04_detreduce_gate0/detreduce_gate0_results.json:1-255,256-501
- wc-opti/experiments/dec04_detreduce_gate0/HUNT_LIVE_PROBES.md:1-179,180
- wc-opti/experiments/dec04_detreduce_gate0/NEO_LAB_ACQUISITION_MASTERPLAN.md:1-126,126-128
- wc-opti/experiments/dec04_detreduce_gate0/probe_detreduce_gate0.py:1-350,351-700,701-1033,986-1010
- wc-opti/experiments/dec04_detreduce_gate0/probe_l20_wm_dnu.py:1-430,431-857,294-338
- wc-opti/experiments/dec04_detreduce_gate0/probe_fp4_cayley_bent4.py:1-400,401-800,801-1137,256-305
- wc-opti/experiments/dec04_detreduce_gate0/SHA256SUMS (full)
- wc-opti/experiments/dec04_detreduce_gate0/PORTAL_SELENITE_QWEN4_EXCAVATION.md:1-136,137-284
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/README.md:1-21
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py:1-400,401-800,801-1189,496-555,599-673,699-728,879-892,1126-1190
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:1-130,131-223
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/PORTAL_COMMIT_TINKLING_EXCAVATION.md:1-128,129-189
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/SHA256SUMS (full)
- wc-spec/experiments/dec04_halo_rlvr_cure/README.md:1-20
- wc-spec/experiments/dec04_halo_rlvr_cure/HALO_DEC13_RLVR_CURE_SPEC.md:1-57
- wc-spec/experiments/dec04_halo_rlvr_cure/PORTALS_DEC04_SYNTHESIS.md:1-97,98-117
- wc-spec/experiments/dec04_halo_rlvr_cure/verify_apollo_rl_dynamics.py:1-120 (header identical to wc-opti copy; both 1190 lines, SHA256SUMS pin 74d5c0ec…)
- wc-spec/experiments/dec04_halo_rlvr_cure/SHA256SUMS (full)
- wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_SELENITE_QWEN4_EXCAVATION.md:1-40 (identical to wc-opti; pin 66260c98…)
- wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:1-40 (identical header; pin d243f9e4…)
- wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_COMMIT_TINKLING_EXCAVATION.md:1-40 (identical header; pin 4fcae194…)
- wc-spec/experiments/dec04_halo_rlvr_cure/probe_universal_jerk.py:56-75 (L64 relative-path hygiene claim confirmed)
- Directory/glob verification: wc-opti/experiments/dec04_detreduce_gate0/* (10 files), wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/* (5 files), wc-spec/experiments/dec04_halo_rlvr_cure/** (11 files), wc-spec/experiments/dec04_formal_governance_lean/** and dec04_inverse_psychophysics/** (spec §4 `lake build`/`leanchecker` paths exist).
- Not executed (read-only audit): no scripts run; SHA-256 pins cross-checked for internal consistency only, not recomputed; `probe_universal_jerk.py`/`probe_flora_myco.py` bodies and Lean proofs outside the mandated Track-2 slices were not fully audited.


---

## T3 (Harmonic Gauge E8+H64 + Grand Convergence S5 Core) — `vibe / mistral-large-4-0`
- **Log:** `VIBE_T3.log` (`sha256: e1ce2a30e256dd75aee3701c9153f4a524dfafe249418d81146310aa03c64220`)

All slices read. Compiling the audit verdict.

VERDICT: CONDITIONAL_PASS
COUNTS: P0=0 | P1=2 | P2=3

Findings:

[P1] `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py:44-62` — The verifier only checks file count, zero bare asserts, host-path absence, and `len(per_seed)==5`; it never validates any quantitative claim (no check of `global_max_df0 < 1e-12`, `grad_check_max_rel_err < 1e-6`, per-arm win counts, or PTQ deltas), and `mol_geom_oracle_results.json` / `aesthetic_net_shape_results.json` are merely parsed, not checked. Substance is hash-pinning only, unlike its S5 sibling. Remediation: pin key invariants from each receipt (e.g., `meta.global_max_df0 == 6.217e-15`, AUROC 0.1692 for H1a composite, Arm-3 test_loss mean 1.850) with tolerance checks.

[P1] `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py:64-102` — Despite the docstring claiming verification of all 8 receipts' quantitative content, only `grand_convergence_fusion_results.json` and `grand_fusion_law2b_rescue_results.json` get invariant checks (det_sha256 pins, 5/5 blind wins, GMean 0.41972/0.38843, KN ordering). The other 6 JSONs (`bio_locomotion`, `wild_evo`, `dad_civil`, `jerk_aniso`, `universal_jerk`, `flora_myco`) are existence+SHA-256 only. Remediation: add per-receipt key invariants (e.g., W5 Cataglyphis T=1000 win counts, AdamW-JerkBrake 5/5 in 2A/2C, C3 -25.6%) as is done for the two fusion receipts.

[P2] `wc-opti/experiments/dec04_harmonic_gauge_e8/mol_geom_oracle_results.json:749-760` (Benzene) and CO/HCN blocks — JSON contains `-0.0` values (`"h_deg": -0.0`, `"h_orbit": -0.0`) from `-(0.0)` computations; harmless numerically but non-canonical and exactly the `-0.0` contamination class flagged in the criteria. Remediation: normalize `-0.0` to `0.0` via `+ 0.0` in `compute_invariants`.

[P2] `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_harmonic_gauge_fix.py:1445-1456` — `run_adaptation` returns `float("nan")` for diverged arms, and `main` writes `json.dumps(...)` which emits bare non-RFC-8259 `NaN` tokens; the shipped JSON was post-hoc normalized to `null` (confirmed at `harmonic_gauge_probe_results.json:6970-6990`), and the verifier's `json.loads` would silently accept `NaN` anyway. Remediation: emit `None` (→ `null`) directly in the diverged-return dict, or use `json.dumps(..., allow_nan=False)` so re-runs fail loudly instead of regenerating non-compliant JSON.

[P2] `wc-opti/experiments/dec04_harmonic_gauge_e8/HARMONIC_GAUGE_PROBE.md:4-5` and `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md:11-15`, `UNIVERSAL_JERK_PROBE.md:2-3` — Docs pin full-file SHA-256 digests (`5942699a...`, `b1a802bd...`, `397ef7c7...`) and use `file://$HOME/Projects/...` host-absolute links; the pinned results digest refers to the pre-normalization canonical, not the shipped (NaN→null-normalized) file, so digests are stale relative to the artifact in-repo and links are broken outside the original host. Remediation: re-pin digests of the shipped files (or reference `SHA256SUMS`), and replace `file://$HOME/...` with repo-relative links.

Cross-checks that passed: blind protocol is clean (calibration confined to seed 99; locked test seeds 0..4; untouched blind 10..14; Task-A-only calibration in the gauge probe); RNG is seeded throughout; verifier S5 numeric pins (0.41972120585465034 pre-rescue, 0.38843381488597606 post-rescue, 5/5 wins, PostTrain-KN<MidKN<NoKN) match README/INDEX claims; doc tables match JSON values (H1a AUROC 0.1692/p=0.0335, Fisher p=0.000700/0.000181, Arm-3 -36.1% test loss, `global_max_df0=6.217e-15`, grad err 1.807e-7); honest falsifications (Task A NVFP4-W4A4 1/5 loss, JerkProx, Heun-4) are disclosed rather than hidden.

FILES_INSPECTED:
- wc-opti/experiments/INDEX.md (1-15)
- wc-spec/experiments/INDEX.md (1-16)
- wc-opti/experiments/dec04_harmonic_gauge_e8/README.md (1-18)
- wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py (1-69)
- wc-opti/experiments/dec04_harmonic_gauge_e8/HARMONIC_GAUGE_PROBE.md (1-204)
- wc-opti/experiments/dec04_harmonic_gauge_e8/BEAUTY_MOL_NET_PROBE.md (1-157)
- wc-opti/experiments/dec04_harmonic_gauge_e8/probe_harmonic_gauge_fix.py (1-450, 451-900, 901-1350, 1351-1716)
- wc-opti/experiments/dec04_harmonic_gauge_e8/probe_aesthetic_net_shape.py (1-480, 481-947)
- wc-opti/experiments/dec04_harmonic_gauge_e8/probe_mol_geom_oracle.py (1-460, 461-920, 921-1356)
- wc-opti/experiments/dec04_harmonic_gauge_e8/harmonic_gauge_probe_results.json (1-180, 6950-7086)
- wc-opti/experiments/dec04_harmonic_gauge_e8/mol_geom_oracle_results.json (1-150, 660-760, 920-1047)
- wc-opti/experiments/dec04_harmonic_gauge_e8/aesthetic_net_shape_results.json (1-150, 900-1019)
- wc-opti/experiments/dec04_grand_convergence_s5/README.md (1-21)
- wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py (1-120)
- wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md (1-216)
- wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md (1-242)
- wc-opti/experiments/dec04_grand_convergence_s5/UNIVERSAL_JERK_PROBE.md (1-301)
- wc-opti/experiments/dec04_grand_convergence_s5/probe_grand_convergence_fusion.py (1-490, 491-980, 981-1470, 1471-1960, 1961-2470)
- wc-opti/experiments/dec04_grand_convergence_s5/probe_universal_jerk.py (1-495, 496-990, 991-1483)


---

## T3 (Harmonic Gauge E8+H64 + Grand Convergence S5 Core) — `hermes / tencent/hy4`
- **Log:** `HERMES_T3.log` (`sha256: caba8af3b4016757e8f6e0b4eb7f63b40ae2c83f5bcb212c9f98b219d45ce85c`)

VERDICT: FAIL
COUNTS: P0=1 | P1=5 | P2=8

[P0]

1. Blind-holdout leakage / post-hoc tuning on `blind_10_14` invalidates the Track-3 headline.
   Evidence: `wc-opti/experiments/dec04_grand_convergence_s5/probe_grand_convergence_fusion.py:2411-2420,2424-2457` — `run_law2b_rescue_suite` runs all 5 Law-2b arms on `[0,1,2,3,4,10,11,12,13,14]`, then computes `composite_gmean_vs_s0` for the `blind_10_14` split for every arm; the winner `5_PostTrainPrePTQ_KN_lr008` (the `0.388x` headline) is chosen from those blind numbers. `GRAND_CONVERGENCE_FUSION.md:131,133,135-145` admits the SharedMoE/`lr=0.008` choice and the 5-arm rescue were validated "on BOTH primary 0..4 AND blind 10..14" / "ALL 10 seeds". `verify_grand_convergence_s5.py:84-89` hardcodes the post-rescue blind GMean `0.38843381488597606` and the blind arm ordering, enshrining the selected winner. This directly contradicts `README.md:7` ("unseen blind seeds 10..14"), `GRAND_CONVERGENCE_FUSION.md:5` ("completely untouched blind holdout seeds [10..14]"), and `probe_grand_convergence_fusion.py:2070,2192` ("Completely Untouched Blind Holdout", "Zero Re-Tuning!"). (Scope note: the pre-rescue `0.420x` from `main()` `:2070-2094` is genuinely blinded; the contamination is in the post-rescue Law-2b arm selection that produces `0.388x`.)
   Remediation: freeze every arm and hyperparameter using seed 99 + primary `0..4` only; restrict `run_law2b_rescue_suite` to evaluate a single pre-selected arm on `10..14`, once; remove the hardcoded blind GMean/ordering constants from the verifier; relabel existing `0.388x`/`5/5 blind wins` as "10-seed in-sample combined" until a fresh blinded replication is run.

[P1]

2. `verify_harmonic_gauge_e8.py` is a rubber stamp, not a verifier of probe math (criterion 1).
   Evidence: `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py:28-65` checks only `len(py_files)>=4`, AST bare-assert count, `/home/` absence, JSON parseability, and two seed counts (`:52-53`). It never recomputes any probe quantity, never validates ` mol_geom_oracle_results.json` / `aesthetic_net_shape_results.json` contents (parsed only at `:49`), never checks `global_max_df0`, `grad_check_max_rel_err`, the `-54.2%` PTQ claim, or any cross-doc number, and never compares the computed `json_sha256` (`:48`) to a pinned expected digest / `SHA256SUMS`. `"passed": True` is set unconditionally at `:57`.
   Remediation: derive `passed` from real invariants — recompute `max|Δf_0|<1e-12`, grad-check `<1e-6`, the PTQ/win-rate claims from `per_seed`, validate all 3 receipts' schemas/ranges/non-finite tokens, assert cross-doc headline numbers, and compare `json_sha256` against `SHA256SUMS`.

3. `verify_grand_convergence_s5.py` also rubber-stamps (criterion 1).
   Evidence: `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py:57-101` — the `deterministic_sha256` checks (`:69,:80`) compare a hardcoded constant to a constant stored *inside* the JSON (self-referential; `probe_grand_convergence_fusion.py:2168-2170` writes it), not to file bytes; the 5 `wins==5` (`:73-74`), two GMean equalities (`:76,:85`) and dPTQ4 ordering (`:89`) all read values FROM the receipts rather than recomputing anything; 6 of the 8 `REQUIRED_JSONS` (`:24-33`) are parsed but never validated; `json_sha256` (`:64`) is computed but never compared to `SHA256SUMS` or `GRAND_CONVERGENCE_FUSION.md:11-14`. `"passed": True` unconditional (`:110`).
   Remediation: recompute invariants from `per_seed`/raw rows, validate all 8 receipts, verify file digests against pinned `SHA256SUMS`, and gate `passed` on the aggregate.

4. Stale/inconsistent SHA-256 claims; digests are never actually verified (criteria 1, 3).
   Evidence: `HARMONIC_GAUGE_PROBE.md:5` (`397ef7c7...` script) and `:6` (`5942699a...` JSON) cite canonical-upstream digests, but `README.md:18` admits the staged script (L1704/L1707) and JSON (NaN→null) were edited — confirmed at `probe_harmonic_gauge_fix.py:1704,1707` and `harmonic_gauge_probe_results.json:6998-7007`. `GRAND_CONVERGENCE_FUSION.md:10,13` cite `f5e52bf5...`/`7b19c298...` for scripts `README.md:21` admits were path-sanitized (`probe_grand_convergence_fusion.py:2173,2460`). Neither verifier compares against any of these. `README.md:18,21` defer to a `SHA256SUMS` that was not among assigned slices.
   Remediation: regenerate all staged digests, update docs and verifiers to compare computed `json_sha256`/script hashes against them, and make `SHA256SUMS` authoritative and machine-checked.

5. Cross-repo parity contradiction on `UniversalJerkConservation.lean` (criterion 3).
   Evidence: `wc-spec/experiments/INDEX.md:16` claims "`0` `sorry`/`axiom`/`native_decide`/`grind`" and "`grind` eliminated, `0` `Classical.choice`"; `wc-opti/experiments/INDEX.md:15` claims "`8/8` choice-free ... thms". But `UNIVERSAL_JERK_PROBE.md:205-287` embeds 8 theorems using `grind` in 7 of them (`:218,223,236-245,261,266,277,284`), and `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:17` explicitly logs `grind` axioms `[propext, Classical.choice, Quot.sound]`; `UNIVERSAL_JERK_PROBE.md:203` repeats that admission.
   Remediation: either rewrite the 7 `grind` proofs to be genuinely choice-free and re-run `leanchecker --fresh`, or correct both INDEXes to state the real axiom footprint.

6. "Exact significance" overstated: n=5 Wilcoxon floor is `p=0.0625 > 0.05` (criteria 2, 3).
   Evidence: `probe_grand_convergence_fusion.py:84-111` and `probe_universal_jerk.py:105-132` confirm the exact two-sided floor `2/2^5=0.0625`. Yet `GRAND_CONVERGENCE_FUSION.md:90-92`, `UNIVERSAL_JERK_PROBE.md:21-23,113,178`, `BEAUTY_MOL_NET_PROBE.md:119-131` label `5/5 (p=0.0625)` as "PASS"/"EXACT paired Wilcoxon significance"; `INDEX.md`/`README.md` omit the floor entirely. No inspected 5-seed result can reach `p<0.05`.
   Remediation: report paired effect sizes + intervals, drop "significant"/"exact significance" phrasing for `p=0.0625`, and surface the floor in both INDEXes and both READMEs.

[P2]

7. `NaN`→`null` normalization silently changes divergent-cell semantics (criterion 2).
   Evidence: `harmonic_gauge_probe_results.json:6998-7007` stores `final_val_b: null`, `c2_roughness: null`, `max_loss_spike: null`, `median_lipschitz: null`, `forgetting_a: null` for `B_ugly`/`D_rand_null` at LR `8.5e-01`; source is `probe_harmonic_gauge_fix.py:1483-1494` (`float("nan")` on divergence). `README.md:18` discloses the normalization, but `HARMONIC_GAUGE_PROBE.md:151-155` still tabulates "DIV (5/5)", and `verify_harmonic_gauge_e8.py:49` parses `null` without checking.
   Remediation: use an explicit `{"diverged":1.0,"metrics":null}` sentinel and assert in the verifier that `null` metrics occur only when `diverged==1.0`; document the normalization in every receipt header.

8. IEEE-754 `-0.0` contamination in a "strict JSON" receipt (criterion 2).
   Evidence: `mol_geom_oracle_results.json:669,707,747,748` contain `"h_deg": -0.0`, `"h_orbit": -0.0`; produced by `probe_mol_geom_oracle.py:741,767,707-709` (`round(-0.0, 4)`). `README.md:18` claims strict RFC-8259 hygiene.
   Remediation: normalize with `x + 0.0` before serialization; add a verifier scan rejecting negative zero, `NaN`, `Infinity`, and bare `Inf` tokens across all receipts.

9. Circular/leaky hand-coded labels behind the "dynamical kinetics" discovery (criterion 2).
   Evidence: `probe_mol_geom_oracle.py:780-1018` hardcodes `bio_class`, `kinetic_regime`, `host_self_clearing` per molecule (12/13 beneficial = Y, 0/5 harmful = Y). The "DOMINANT DISCRIMINATOR" Fisher results (`BEAUTY_MOL_NET_PROBE.md:17,84-85,118`; `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:118`) are computed against these author-assigned labels that encode the outcome — a 20-molecule hand-curated toy, not an independent measurement. Additionally `README.md:9` quotes only `p=0.000181` (20-molecule sensitivity that reclassifies THC→beneficial, MGO→harmful, `BEAUTY_MOL_NET_PROBE.md:68,85`) while the preregistered strict-N=18 primary is `p=0.000700` (`BEAUTY_MOL_NET_PROBE.md:17`) — top-level cherry-pick.
   Remediation: replace with a blinded/preregistered external kinetic assay; explicitly label the dataset as author-curated toy and the test as circular; quote the strict-N=18 primary p in README/INDEX with sensitivity as secondary.

10. Post-hoc re-measurement of Seed-4 Hessian `λ_max` upgrades `4/5`→`5/5` outside the receipts (criterion 2).
    Evidence: `HARMONIC_GAUGE_PROBE.md:81` substitutes eps=1e-6 / 1e-4 / full-val_B re-measurements (`3.88 vs 5.97`) for the logged eps=1e-5 raw value `7.625`; `probe_harmonic_gauge_fix.py:1310,1615` store only the eps=1e-5 values in `harmonic_gauge_probe_results.json`. `HARMONIC_GAUGE_PROBE.md:190` then claims "-35% ... 5/5 seeds true sharpness reduction".
    Remediation: keep the preregistered metric fixed and report `4/5` honestly, or log the re-measurement as a separately named secondary diagnostic inside the JSON.

11. Broken `file://$HOME/...` links and a false "zero host paths" governance claim (criterion 3).
    Evidence: `GRAND_CONVERGENCE_FUSION.md:10-14,33,151` and `UNIVERSAL_JERK_PROBE.md:4-5` use `file://$HOME/Projects/expedition/scratch/...`; `HARMONIC_GAUGE_PROBE.md:5-7` and `BEAUTY_MOL_NET_PROBE.md:7-8` use `$HOME/...` inline paths — none resolve against the staged `wc-opti/experiments/dec04_*/` tree. `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:5` claims "zero host paths" (and itself cites `$HOME/Documents/.../tavily.txt`). Both verifiers scan only `*.py` for `/home/` (`verify_harmonic_gauge_e8.py:39`, `verify_grand_convergence_s5.py:52`), never the `.md`.
    Remediation: rewrite all links to repo-relative paths and extend the hygiene scan to documentation files.

12. Toy/synthetic results framed as real-LLM evidence and used to unblock real GPU spend (criteria 2, 3).
    Evidence: `probe_harmonic_gauge_fix.py:1107-1212` is a 34,896-param 4-layer toy transformer with a synthetic teacher; `probe_grand_convergence_fusion.py:441-574` is a ~46k-param synthetic Zipf-domain net. Yet `HARMONIC_GAUGE_PROBE.md:17,124,203` invoke "real 10T-token LLMs" / "real 7B–31B LLMs", `GRAND_CONVERGENCE_FUSION.md:33` says "Rather than testing isolated toy arenas", and `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:20,25,212-242` extrapolates the CPU toy results into "`PASS` (`GO sm_120a`!)" unblocking `$89.72` Brev / `$141.06` committed spend. `README.md:7` and `wc-opti/experiments/INDEX.md:15` state results without scope.
    Remediation: label every headline as synthetic-toy in INDEX/README/compendium and gate any GPU spend on a real-model confirmation run.

13. Claimed stdout `payload_sha256` is not a digest of the emitted JSON (criterion 1).
    Evidence: `verify_harmonic_gauge_e8.py:63-65` and `verify_grand_convergence_s5.py:114-116` compute `payload_sha256` from `canon` (payload *before* the field is added), then print `json.dumps(payload...)` *with* the field — so the printed digest cannot be reproduced from the printed output.
    Remediation: hash the exact final printed bytes, or print only `canon` alongside its digest, and add a self-check.

14. Cross-doc metric-count mismatch on the headline GMean (criterion 3).
    Evidence: `wc-opti/experiments/INDEX.md:15` calls it "`0.388x` blind 8-metric GMean", but `probe_grand_convergence_fusion.py:1972-1980` defines `composite_gmean_vs_s0` over exactly 5 ratios (Macro, Rare, T400, Cat-5 Storm, Spike_Jump) and `verify_grand_convergence_s5.py:73-74` checks 5 metrics. `README.md:7` says only "composite GMean".
    Remediation: correct INDEX to "5-metric" (or list the 8 metrics actually used), and make the verifier assert the metric set.

FILES_INSPECTED:
  wc-opti/experiments/INDEX.md:1-15
  wc-spec/experiments/INDEX.md:1-16
  wc-opti/experiments/dec04_harmonic_gauge_e8/README.md:1-18
  wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py:1-69
  wc-opti/experiments/dec04_harmonic_gauge_e8/HARMONIC_GAUGE_PROBE.md:1-204
  wc-opti/experiments/dec04_harmonic_gauge_e8/BEAUTY_MOL_NET_PROBE.md:1-157
  wc-opti/experiments/dec04_harmonic_gauge_e8/probe_harmonic_gauge_fix.py:1-450,451-900,901-1350,1351-1716
  wc-opti/experiments/dec04_harmonic_gauge_e8/probe_aesthetic_net_shape.py:1-480,481-947
  wc-opti/experiments/dec04_harmonic_gauge_e8/probe_mol_geom_oracle.py:1-460,461-920,921-1356
  wc-opti/experiments/dec04_harmonic_gauge_e8/harmonic_gauge_probe_results.json:1-180,6950-7086
  wc-opti/experiments/dec04_harmonic_gauge_e8/mol_geom_oracle_results.json:1-150,660-760,920-1047
  wc-opti/experiments/dec04_harmonic_gauge_e8/aesthetic_net_shape_results.json:1-150,900-1019
  wc-opti/experiments/dec04_grand_convergence_s5/README.md:1-21
  wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py:1-120
  wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md:1-216
  wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:1-242
  wc-opti/experiments/dec04_grand_convergence_s5/UNIVERSAL_JERK_PROBE.md:1-301
  wc-opti/experiments/dec04_grand_convergence_s5/probe_grand_convergence_fusion.py:1-490,491-980,981-1470,1471-1960,1961-2470
  wc-opti/experiments/dec04_grand_convergence_s5/probe_universal_jerk.py:1-495,496-990,991-1483

Scope notes (read-only, single-agent, `read_file` only, 35 slices in 4–6-slice parallel batches):
  - The 8 grand-convergence JSON receipts (`verify_grand_convergence_s5.py:24-33`), `SHA256SUMS`, `UniversalJerkConservation.lean`, and `probe_detreduce_gate0.py`/`detreduce_gate0_results.json` were NOT among the assigned slices and were not inspected; findings about them are inferences from the verifiers, reports, and probe code only.
  - No literal `"license": null` field appears in any inspected JSON receipt; `license: null` occurs only as a Law-5 governance/quarantine label for external third-party repos in `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:5,58,61,81,100`. No repo-metadata contamination found within the assigned slices.
  - Positive checks: all five probes are deterministic (per-seed `default_rng`/`manual_seed`), use `_require` rather than bare `assert`, and no `Inf`/unseeded-RNG was found. `aesthetic_net_shape_results.json` head/tail and `harmonic_gauge_probe_results.json` head match their doc numbers (`2.893`, `323.97s`, `6.217e-15`, `280.6s`, `1.807e-7`).

session_id: local-e4c31cde6165f07c8ad37c508114d25654c6d5ff5b4ee81e0c36b99189f31efd


---

## T3 (Harmonic Gauge E8+H64 + Grand Convergence S5 Core) — `qwen / qwen4-max`
- **Log:** `QWEN_T3.log` (`sha256: e00c5c22cce3dafcc9794c6e99afe5be04e83befb042c23a4779c641bf2eb66a`)

VERDICT: CONDITIONAL_PASS
COUNTS: P0=0 | P1=4 | P2=14

[P0]
(none — no fabricated/falsified data found; all five probes are deterministically seeded, use `require()`/`_require()` instead of bare `assert`s, and their headline numbers reconcile with the staged JSON receipts.)

[P1]
1. `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py:31-58` — Rubber-stamp verifier. It only (a) compiles `.py` + AST-counts bare asserts + scans for `/home/`, (b) `json.loads` the 3 receipts, (c) checks `len(per_seed)==5` and `len(meta.seeds)==5`. It computes `hashlib.sha256` of each receipt (lines 47-49) but NEVER compares them to `SHA256SUMS` or the doc pins, and never validates any probe math (no `global_max_df0<1e-12`, no `-54.2%` PTQ, no mol/aesthetic content). A tampered receipt that still parses with 5 seeds passes. Remediation: recompute each file SHA-256 and assert equality against `SHA256SUMS`; assert `meta.global_max_df0<1e-12`, `grad_check_max_rel_err<1e-6`, the Task-B NVFP4-W4 C-vs-A mean cut and 4/5 win-rate, and key mol/aesthetic invariants; reject `null` in numeric metric fields.

2. `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py:6,56-103` — Docstring claims "exact quantitative invariants across all 8 locked result receipts", but only 2 of 8 (`grand_convergence_fusion_results.json`, `grand_fusion_law2b_rescue_results.json`) get invariants; the other 6 (bio_locomotion, wild_evo, dad_civil, jerk_aniso, universal_jerk, flora_myco) are parse-only (lines 60-66). `deterministic_sha256` is checked as a stored-string equality (lines 69-72, 81-84), NOT recomputed from the payload, and file hashes (line 64) are never compared to `SHA256SUMS` — so editing a number while leaving the stored `deterministic_sha256` field intact passes. Remediation: recompute `sha256(json.dumps(payload_minus_det_and_wall))` and assert it equals the stored field; bind all 8 file hashes to `SHA256SUMS`; add quantitative invariants for the other 6 receipts (e.g. JerkBrake `+28.2%/+51.8%`, M4 `E3≈0`); fix the docstring.

3. `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md:5,127,131,190-216` — Blind-holdout post-selection contradicts "completely untouched blind holdout seeds [10..14]" (line 5) and Table 1B "Completely Blind Fresh Holdout … Zero Re-Tuning!" (line 131). Line 127 admits "live spiked evaluation exposed that SharedMoE (lr_bio=0.008) cleanly outperformed PerExpert on BOTH 0..4 and blind 10..14", and §1.4 runs all 5 KN-placement rescue arms on all 10 seeds then headlines arm 5. The `0.388x` blind GMean (README:7, INDEX:15) is therefore a post-selection estimate, not a pristine holdout. (The LR value itself IS seed-99 calibrated — `calibration_seed99.lr_bio_v1=0.008` verified — and S0..S5 progressive folding is genuinely blind.) Remediation: restrict "untouched/Zero Re-Tuning" to the S0..S5 comparison; label the Law-2b `0.388x` blind headline as exploratory/post-selection or confirm arm 5 on fresh seeds (e.g. 15..19); propagate the caveat to README/INDEX.

4. `wc-opti/lean/lakefile.toml:7` (+ `wc-opti/lean/UniversalJerkConservation.lean:1-12`, `wc-opti/lean/VerifyUniversalJerkAxioms.lean:1-12`, `wc-opti/experiments/INDEX.md:15`) — `defaultTargets = ["OptiEquiv","VerifyAxioms","UniversalJerkConservation","VerifyUniversalJerkAxioms"]`, but `OptiEquiv.lean` and `VerifyAxioms.lean` do not exist in the snapshot (read_file → "File not found"), so `lake build` fails and the INDEX claim "8/8 choice-free … leanchecker --fresh RC=0" is not reproducible as staged. Additionally `VerifyUniversalJerkAxioms.lean` only `#print axioms` (no assertion), so "0 Classical.choice" is not machine-enforced. Remediation: remove the two stale targets (or stage the missing modules); add a `lean-toolchain` pin; make the axiom verifier fail on any axiom outside `{propext, Quot.sound}` (and `[]` for the `decide` theorem); attach the `leanchecker --fresh` receipt.

[P2]
5. `wc-opti/experiments/INDEX.md:15` — "0.388x blind **8-metric** GMean" is wrong: `probe_grand_convergence_fusion.py` computes the composite GMean over **5** ratios (macro, rare, traj_t400, cat5_storm, spike_jump); the "5/5 blind wins" are on a different 5-set (storm/lesion/spike/traj/rot). Remediation: change to "5-metric GMean" and list the win-set separately.

6. `wc-opti/experiments/dec04_grand_convergence_s5/README.md:10` + `wc-opti/experiments/INDEX.md:15` — "cutting blind dPTQ4 -41.2% vs NoKN (**-35.2% primary**)". Blind -41.2% is correct (arm5 0.00313443 vs arm2 0.00533449). But -35.2% is the **10-seed combined** figure (and itself rounded from +0.0071→+0.0046; exact combined cut = -35.7%); the **primary-only** cut is -32.3% (arm5 0.00603472 vs arm2 0.00891623, `grand_fusion_law2b_rescue_results.json`). Remediation: relabel as "10-seed combined -35.7% (primary-only -32.3%)" and compute from full-precision values.

7. `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md:209-216` + `grand_fusion_law2b_rescue_results.json` (blind_10_14) — "#1 Blind 10..14 GMean = 0.388x" attributed to arm5 PostTrainKN is false at full precision: NoKN arm2 = 0.38803830422760643 < arm5 = 0.38843381488597606. Arm2/arm5 blind macro are identical to 1.5e-9 (0.14441738855 vs 0.14441738706), so the macro/GMean gain vs S0 comes from SharedMoE+lr (Clash #2), not boundary KN; KN's isolated contribution is dPTQ4 + rot drift. Remediation: drop "#1 Blind GMean" for arm5 (or note NoKN is marginally lower); attribute macro/GMean gains to the optimizer/LR rescue and KN gains to dPTQ4/rot.

8. `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_harmonic_gauge_fix.py:188-209` + `HARMONIC_GAUGE_PROBE.md:70` — `make_bent4_matrix(32)` builds `signs=concat(signs16,-signs16)`; the doc calls `B_bent4,32` "exact Maiorana-McFarland RM(1,4) bent-signed". No bent function exists on 5 variables (odd); the 32D matrix is orthogonal+flat (verified `err<1e-14`) but is NOT bent. Remediation: rename to "bent-signed Hadamard / flat orthogonal" for n=32 (keep "bent" only for the genuine 16D RM(1,4) case); correct the doc.

9. `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_harmonic_gauge_fix.py:1490-1502,1712` + `README.md:18` — Diverged cells return `float("nan")` and `main()` writes `json.dumps(..., indent=2)` (default `allow_nan=True` → non-RFC-8259 `NaN` tokens). The staged receipt instead has `null` (verified at `harmonic_gauge_probe_results.json:6993-7027`), normalized externally (README discloses canonical upstream `5942699a…` vs staged `161e7cec…`). Re-running the staged probe does NOT reproduce the staged receipt bit-for-bit. Remediation: sanitize NaN→`None` in-probe and dump with `allow_nan=False`; have the verifier assert no `null` in numeric fields; document the normalization as a code step.

10. `wc-opti/experiments/dec04_harmonic_gauge_e8/HARMONIC_GAUGE_PROBE.md:118-122` — The seed-4 Hessian "independent verification" (C 3.892/3.838/3.878 vs A 5.998/5.951/5.973; "-35%, 5/5 true sharpness reduction") exists only in prose. The receipt stores only the raw eps=1e-5 value `C_harmonic.hessian_lambda_max_0=7.624554` (`harmonic_gauge_probe_results.json:5737`), so the 5/5 claim is not reproducible from the staged artifact. Remediation: add a multi-eps/full-val Hessian re-verification block to the JSON (or a `--hessian-recheck` flag) and cite it.

11. `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md:108` + `probe_grand_convergence_fusion.py` (spike injection) — "Injects exact identical 20× random-direction … spikes … seed-locked across every stage" overstates: the spike *schedule* (12% of steps) and 20×gn magnitude are matched, but random *directions* are drawn per-parameter via `torch.randn(p.shape, generator=gen_s)`, and parameter shapes differ across stages (S0 Std vs S1 Cayley vs S3 Cataglyphis), so realizations are not bit-identical. Remediation: say "distribution-matched (isotropic 20×) spikes on a seed-locked schedule"; if bit-identity is intended, draw directions in a fixed canonical shape space.

12. `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_aesthetic_net_shape.py:482-486,512` + `BEAUTY_MOL_NET_PROBE.md:30` — Arm3 "Depth max κ = 1.62 (-99.9%)" is computed on `effective_operator() = Q + 0.25·(res_scale·u_up@v_down)`, a linearized surrogate, whereas Arm1/2/4 use actual `layer.weight`; Arm3's κ≈1 is largely enforced by Cayley orthogonality (by construction), not emergent. Remediation: disclose the surrogate operator in the table header; report Arm3 κ on the same operator definition as other arms or label it "core-only κ"; note the orthogonality is a design constraint.

13. `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_mol_geom_oracle.py:700-1010,1300` + `BEAUTY_MOL_NET_PROBE.md:22` — The 20-molecule set is curated adversarially (4 symmetric toxins + 6 complex medicines chosen to invert H1a) with hand-assigned literature `bio_class`/`host_self_clearing` labels; exact p-values (Fisher 0.000700/0.000181, AUROC 0.1692) are valid only conditional on this curation. The executive verdict "Dynamical host self-clearing kinetics is the **dominant discriminator**" generalizes beyond the curated set. Remediation: scope the claim to "this adversarial 20-molecule set"; add a held-out/random-sample validation before asserting a general law; note labels are literature-annotated, not measured kinetics.

14. `wc-opti/experiments/dec04_harmonic_gauge_e8/mol_geom_oracle_results.json:668,700,745` — Negative-zero artifacts `"h_deg": -0.0` (HCN, CO, Benzene) and `"h_orbit": -0.0` (Benzene) from `-sum(...)` at zero, preserved through `round`. Valid JSON but cosmetically inconsistent (and the file is claimed bit-for-bit identical to upstream). Remediation: normalize `-0.0`→`0.0` (e.g. `x + 0.0` or `round(x,4) or 0.0`) in `compute_invariants`; re-pin upstream digest.

15. `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_harmonic_gauge_fix.py:1505,1521,1620-1640` + `HARMONIC_GAUGE_PROBE.md:130` — Gate-3 "Best Val B" uses `best_val_b=min(val_losses)` (early-stop on val_b) AND best-of-3-LR-grid selection per seed on the same val_b used for reporting — oracle model selection on the evaluation set inflates absolute numbers. Disclosed and applied uniformly (comparative win-rates fair), but the "PASS 5/5" gates should not be read as unbiased absolute performance. Remediation: report a fixed-LR (seed-99-calibrated) val_b alongside best-of-grid; label best-of-grid as oracle-selected.

16. `wc-opti/experiments/dec04_harmonic_gauge_e8/HARMONIC_GAUGE_PROBE.md:5-7`, `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md:11-17`, `wc-opti/experiments/dec04_grand_convergence_s5/UNIVERSAL_JERK_PROBE.md:5-10` — Artifact links use `file://$HOME/Projects/expedition/scratch/...` and `$HOME/.venvs/...`, non-resolvable in the staged snapshot; the verifiers scan only `.py` for `/home/`, not markdown. Remediation: replace with relative staged paths (e.g. `./probe_grand_convergence_fusion.py`); extend the hygiene scan to markdown host-path/`file://$HOME` patterns.

17. `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:30` — §1.1 lists UniversalJerk as "8 … `decide []`, `grind [propext, Classical.choice, Quot.sound]`", contradicting the staged `UniversalJerkConservation.lean` (header "zero grind, zero Classical.choice"; code uses `omega`/`decide`/`rw`, no `grind`) and both INDEXes ("grind eliminated, 0 Classical.choice"). Remediation: update the compendium row to the current grind-free axiom profile (`1×[] + 7×[propext, Quot.sound]`) or mark it as a historical snapshot.

18. `wc-opti/experiments/dec04_harmonic_gauge_e8/HARMONIC_GAUGE_PROBE.md:150-156` — PTQ interpretation frames Arm B as "mimicking real 10T-token LLMs" and quotes "-61% to -91% error reduction", but all numbers are on a 34,896-param FP64 synthetic mini-transformer with synthetic heavy-tailed inputs; no real-LLM measurement exists. Remediation: add an explicit scope qualifier ("synthetic 34.9k-param proxy; not measured on any real LLM") wherever the PTQ reductions are summarized (incl. INDEX `bent_4 (-54.2%)`).

FILES_INSPECTED:
- wc-opti/experiments/INDEX.md (1-15)
- wc-spec/experiments/INDEX.md (1-16)
- wc-opti/experiments/dec04_harmonic_gauge_e8/README.md (1-18)
- wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py (1-69/70)
- wc-opti/experiments/dec04_harmonic_gauge_e8/HARMONIC_GAUGE_PROBE.md (1-204)
- wc-opti/experiments/dec04_harmonic_gauge_e8/BEAUTY_MOL_NET_PROBE.md (1-157)
- wc-opti/experiments/dec04_harmonic_gauge_e8/probe_harmonic_gauge_fix.py (1-450, 451-900, 901-1350, 1351-1716)
- wc-opti/experiments/dec04_harmonic_gauge_e8/probe_aesthetic_net_shape.py (1-480, 481-947)
- wc-opti/experiments/dec04_harmonic_gauge_e8/probe_mol_geom_oracle.py (1-460, 461-920, 921-1356)
- wc-opti/experiments/dec04_harmonic_gauge_e8/harmonic_gauge_probe_results.json (1-180, 200-320, 5690-5920, 6950-7087)
- wc-opti/experiments/dec04_harmonic_gauge_e8/mol_geom_oracle_results.json (1-150, 150-280, 655-760)
- wc-opti/experiments/dec04_harmonic_gauge_e8/aesthetic_net_shape_results.json (1-150, 640-880, 870-1019)
- wc-opti/experiments/dec04_harmonic_gauge_e8/SHA256SUMS (1-12)
- wc-opti/experiments/dec04_grand_convergence_s5/README.md (1-22)
- wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py (1-120/121)
- wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md (1-130, 131-217)
- wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md (1-77)
- wc-opti/experiments/dec04_grand_convergence_s5/UNIVERSAL_JERK_PROBE.md (1-175)
- wc-opti/experiments/dec04_grand_convergence_s5/probe_grand_convergence_fusion.py (1-490, 491-980, 981-1470, 1471-1960, 1961-2470)
- wc-opti/experiments/dec04_grand_convergence_s5/probe_universal_jerk.py (1-495, 496-990, 991-1483)
- wc-opti/experiments/dec04_grand_convergence_s5/grand_convergence_fusion_results.json (1-180, 2140-2560, 6039-6360, 6680-6810, 6799-7183)
- wc-opti/experiments/dec04_grand_convergence_s5/grand_fusion_law2b_rescue_results.json (1-180, 180-500, 500-709)
- wc-opti/experiments/dec04_grand_convergence_s5/universal_jerk_probe_results.json (1-180, 180-480, 815-1030, 1030-1250, 1815-1900, 1900-2075, 2075-2350, 2350-2620, 4700-4950, 7600-7859)
- wc-opti/experiments/dec04_grand_convergence_s5/SHA256SUMS (1-19)
- wc-opti/lean/UniversalJerkConservation.lean (1-228)
- wc-opti/lean/VerifyUniversalJerkAxioms.lean (1-12)
- wc-opti/lean/lakefile.toml (1-12)
- wc-opti/lean/OptiEquiv.lean (attempted — File not found)
- wc-opti/lean/VerifyAxioms.lean (attempted — File not found)


---

## T4 (4-Kingdom Bio-Evo + SHA256SUMS) — `vibe / mistral-large-4-0`
- **Log:** `VIBE_T4.log` (`sha256: 02448fc19e62230f283ef21a83219c8318a5e91ccee3d6f104d7df238f90c852`)

All files inspected. Compiling the adversarial audit verdict.

**VERDICT: CONDITIONAL_PASS**

**COUNTS: P0=0 | P1=1 | P2=3**

**Findings:**

[P1] Report-vs-manifest SHA-256 mismatch class (claims vs evidence). Four reports cite probe-script hashes that do not match the directory's own `SHA256SUMS`:
1. `wc-opti/experiments/dec04_grand_convergence_s5/BIO_LOCOMOTION_CAVE.md:19` claims `probe_bio_locomotion_opt.py` = `f84851eca3b8...`, but `SHA256SUMS:20` lists `d3dc44e889...`. Remediation: recompute `sha256sum probe_bio_locomotion_opt.py` and reconcile report line 19 with the manifest (or vice versa).
2. `DAD_CIVIL_EVO_TOURNAMENT.md:8` claims `21069b1f...` vs `SHA256SUMS:21` = `4b596c6b...`. Remediation: same reconciliation.
3. `FLORA_MYCO_CAVE.md:12-14` claims `92398a3b...` vs `SHA256SUMS:22` = `faec276f...` (the latter also appears in `wc-spec/experiments/dec04_halo_rlvr_cure/SHA256SUMS:8`, confirming the manifest value is the canonical file). Remediation: update the report's artifact table.
4. `WILD_EVO_TOURNAMENT.md:10` claims `bdcf12dd...` vs `SHA256SUMS:25` = `d5ffaa2a...`. Remediation: update report header.
(Note: all five results-JSON hashes and the jerk probe hash do match the manifest cleanly, so this is a report-transcription defect, not evidence of tampered artifacts.)

[P2] findings:
1. `wc-opti/experiments/dec04_grand_convergence_s5/dad_civil_evo_results.json` (T3 block, ~line 2520): `"gain_vs_Z_dB": -0.0` for the `Z1` baseline — a signed-zero artifact exactly of the flagged form. Remediation: normalize `-0.0` to `0.0` in serialization (e.g. `x + 0.0`) in `probe_dad_civil_evo.py`'s `run_part0_invariants`.
2. Host-path leakage in reports: `FLORA_MYCO_CAVE.md:192-196` publishes `$HOME/Projects/expedition/scratch/...` absolute paths, and `WILD_EVO_TOURNAMENT.md:249-256` gives a `$HOME/.venvs/aletheia-gpu/bin/python3` invocation inside a "CPU-only K-06" reproducibility block. Remediation: use repo-relative paths and a generic `python3` in published receipts.
3. Verification coverage caveat: `verify_grand_convergence_s5.py` (SHA256SUMS:24) was not in the audit slice list, and only 3 of 8 result JSONs (`dad_civil_evo_results.json`, `grand_convergence_fusion_results.json`, `grand_fusion_law2b_rescue_results.json`) were line-inspected; the other JSONs were hash-matched to `SHA256SUMS` but not deep-checked. Additionally, `JERK_ANISO_PROBE.md:100-110` discloses that parity-split seeds 0..4 were inspected during `v1` forensics, so its 0..4 gate verdicts are partially non-blind (mitigated by the disclosed blind 10..14 holdout). Remediation: extend the verifier to all 8 JSONs and treat jerk 0..4 verdicts as exploratory, citing only 10..14 as confirmatory.

Positive confirmations: calibration seeds (100,101 / 99) are disjoint from test seeds (0..4) in all four probes with no leakage found; all RNG is seeded (`default_rng`/`manual_seed`); no bare `assert`s, no `torch.load`, no `/tmp` paths in any probe; claims in the five reports are internally consistent with the JSON numbers sampled (e.g. dad C1 storm `0.0547` Random_Skip matches `dad_civil_evo_results.json` head; T2/T4 invariant values match the JSON tail); cross-manifest duplicate hashes (e.g. `faec276f...`, `74d5c0ec...`) are identical-content reuse, with zero `license: null` strings observed in any inspected file.

**FILES_INSPECTED:**
- `wc-opti/experiments/dec04_grand_convergence_s5/BIO_LOCOMOTION_CAVE.md` (1-231)
- `wc-opti/experiments/dec04_grand_convergence_s5/DAD_CIVIL_EVO_TOURNAMENT.md` (1-222)
- `wc-opti/experiments/dec04_grand_convergence_s5/FLORA_MYCO_CAVE.md` (1-196)
- `wc-opti/experiments/dec04_grand_convergence_s5/JERK_ANISO_PROBE.md` (1-185)
- `wc-opti/experiments/dec04_grand_convergence_s5/WILD_EVO_TOURNAMENT.md` (1-256)
- `wc-opti/experiments/dec04_grand_convergence_s5/SHA256SUMS` (1-25)
- `wc-opti/experiments/dec04_grand_convergence_s5/probe_bio_locomotion_opt.py` (1-450, 451-900, 901-1308)
- `wc-opti/experiments/dec04_grand_convergence_s5/probe_dad_civil_evo.py` (1-450, 451-900, 901-1350, 1351-1773)
- `wc-opti/experiments/dec04_grand_convergence_s5/probe_flora_myco.py` (1-450, 451-900, 901-1350, 1351-1800, 1801-2050)
- `wc-opti/experiments/dec04_grand_convergence_s5/probe_jerk_aniso_opt.py` (1-490, 491-980, 981-1470, 1471-1933)
- `wc-opti/experiments/dec04_grand_convergence_s5/probe_wild_evo_tournament.py` (1-480, 481-960, 961-1440, 1441-1916)
- `wc-opti/experiments/dec04_grand_convergence_s5/grand_convergence_fusion_results.json` (1-180, 7000-7182)
- `wc-opti/experiments/dec04_grand_convergence_s5/grand_fusion_law2b_rescue_results.json` (1-180, 550-708)
- `wc-opti/experiments/dec04_grand_convergence_s5/dad_civil_evo_results.json` (1-120, 2440-2534)
- `wc-opti/experiments/dec04_detreduce_gate0/SHA256SUMS` (1-9)
- `wc-opti/experiments/dec04_harmonic_gauge_e8/SHA256SUMS` (1-10)
- `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/SHA256SUMS` (1-4)
- `wc-spec/experiments/dec04_formal_governance_lean/SHA256SUMS` (1-16)
- `wc-spec/experiments/dec04_halo_rlvr_cure/SHA256SUMS` (1-10)
- `wc-spec/experiments/dec04_inverse_psychophysics/SHA256SUMS` (1-10)


---

## T4 (4-Kingdom Bio-Evo + SHA256SUMS) — `hermes / tencent/hy4`
- **Log:** `HERMES_T4.log` (`sha256: eeeab13ef2e5a1f64ae4bc500fa0717a7e8b2f7198cd59bfe895c8ee74c7849d`)

VERDICT: CONDITIONAL_PASS
COUNTS: P0=1 | P1=7 | P2=5

[P0]

1. `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py:24-33,57-102` — The verifier declares 8 REQUIRED_JSONS and parses all 8 (`:60-65`), but `verify_receipts()` asserts invariants on only 2: `grand_convergence_fusion_results.json` (`:67-76`) and `grand_fusion_law2b_rescue_results.json` (`:78-90`). The other 6 (`bio_locomotion_opt_results.json`, `wild_evo_tournament_results.json`, `dad_civil_evo_results.json`, `jerk_aniso_opt_results.json`, `universal_jerk_probe_results.json`, `flora_myco_results.json`) get zero quantitative checks. `json_hashes` is computed at `:64` and returned at `:101` but NEVER compared to `SHA256SUMS`, so no manifest digest is actually validated; `:93` still reports `json_receipts_verified: 8` and the docstring at `:6` claims "exact quantitative invariants across all 8 locked result receipts". Remediation: add per-receipt schema/invariant assertions for all 8 JSONs and assert `hashlib.sha256(raw).hexdigest()` equals each `SHA256SUMS` entry; gate `passed` on those comparisons. (I confirmed the two existing deep checks are internally consistent with the law2b `blind_10_14` data at `grand_fusion_law2b_rescue_results.json:283-352` and `deterministic_sha256` at `:354`.)

[P1]

2. `wc-opti/experiments/dec04_grand_convergence_s5/BIO_LOCOMOTION_CAVE.md:230`, `DAD_CIVIL_EVO_TOURNAMENT.md:7`, `FLORA_MYCO_CAVE.md:8`, `WILD_EVO_TOURNAMENT.md:7` vs `SHA256SUMS:16,17,18,22` — Report-claimed probe-script digests disagree with the staged manifest: bio `f84851ec…` vs `d3dc44e8…`, dad `21069b1f…` vs `4b596c6b…`, flora `92398a3b…` vs `faec276f…`, wild `bdcf12dd…` vs `d5ffaa2a…` (only jerk `dde5491d…` matches `SHA256SUMS:20`; all five results-JSON digests do match). The scripts staged in this directory are therefore not the artifacts the reports say they SHA-verified. Remediation: regenerate every report manifest from the staged bytes (or stage the exact `scratch/` copies) and re-issue `SHA256SUMS` atomically.

3. `wc-opti/experiments/dec04_grand_convergence_s5/grand_convergence_fusion_results.json:7181`; `dad_civil_evo_results.json:15,2523,2533`; `probe_wild_evo_tournament.py:1901`; `probe_flora_myco.py:2026` — Wall-clock fields (`"wall_sec": 452.16`, `"elapsed_sec"`, `"total_elapsed_sec": 356.849`, `"total_wall_sec"`) are serialized inside the receipts, yet each is pinned to a fixed digest in `SHA256SUMS:11,13,25,12`. Re-running a probe cannot reproduce those digests; the "deterministic SHA-256 manifest" is a single-run artifact. Only `probe_bio_locomotion_opt.py:1259-1272` and `probe_jerk_aniso_opt.py:1862-1881` correctly keep runtime out of the payload. Remediation: remove all timing fields from serialized receipts (log them separately), then regenerate `SHA256SUMS` and re-verify.

4. `wc-opti/experiments/dec04_grand_convergence_s5/FLORA_MYCO_CAVE.md:9,195` — Two different digests are presented for one receipt: `deterministic_sha256: 65486381758d…` (`:9`) and file SHA `907bbde8255c…` (matching `SHA256SUMS:12`, `:195`), with `65486381…` repeated in the same row's note. The two-hash scheme (`probe_flora_myco.py:2019-2026`: `wall_sec` stripped only for the deterministic field) is never explained, so the report's "bit-identical deterministic SHA-256" claim is ambiguous and the pinned file hash is unreproducible (see #3). Remediation: document the stripped-payload vs file-byte distinction explicitly and eliminate the non-deterministic field.

5. `wc-opti/experiments/dec04_grand_convergence_s5/JERK_ANISO_PROBE.md:6,18-20,59-64` and `probe_jerk_aniso_opt.py:1505-1506,1574-1575,1858-1861,1927-1928` — The Law-2b v2 physics (minimum-jerk low-pass damping, noise-gated clothoid, `min(2.50, gain*thrust)` cap) was selected *after* inspecting seed 0..4 v1 results (`:59-63` explicitly: "seeds 0..4 were inspected during v1 forensics"). Nevertheless the primary scoreboard and Gate 1/2/3 verdicts are still computed on seeds 0..4 and labeled `PASS` (`:18-20`), and `evaluate_firm_landscape` reports both splits as co-primary. The blind holdout 10..14 does not de-contaminate the primary split because the method was designed on it. Remediation: reclassify 0..4 as development/exploratory, report all headline verdicts only on the untouched 10..14 holdout with calibration restricted to `(100,101)`/`99`.

6. `wc-opti/experiments/dec04_grand_convergence_s5/WILD_EVO_TOURNAMENT.md:10,88,94-100,107-114` vs `probe_wild_evo_tournament.py:97-106,473-578` — The report claims a "bit-exact 6-decimal parity verified" cross-check against `bio_locomotion_opt_results.json` and annotates Arena 1A/1B rows "Exact parity (…)", but the script only imports the sibling module and never loads/compares that JSON; no parity assertion exists. The report also states the import is from `scratch/probe_bio_locomotion_opt.py` (`:88`, `:246-247`) while `_load_pi_bio_module()` actually loads the same-directory `probe_bio_locomotion_opt.py` (`:99`). Remediation: implement an explicit numeric parity assertion against the receipt (or delete the "verified" claim) and correct the documented path.

7. `wc-opti/experiments/dec04_grand_convergence_s5/WILD_EVO_TOURNAMENT.md:245-251,254`; `FLORA_MYCO_CAVE.md:193-196`; `verify_grand_convergence_s5.py:5,41-54` — Hard host paths (`"$HOME/Projects/expedition/..."`) leak into repro blocks and manifest tables, and `:250` invokes `"$HOME/.venvs/aletheia-gpu/bin/python3"` (a GPU virtualenv) inside a report claiming strict K-06 CPU-only (`:5,254`). The verifier's hygiene check is both incomplete and self-exempting: it only globs `*.py` in its own directory (`:42`) and tests `("/" + "home" + "/")` (`:52`), an obfuscated literal that cannot catch `$HOME`, `.md`, `.json`, or other directories — yet `:5` claims "zero host paths across all staged probe modules". Remediation: scrub host paths, replace the GPU venv with a CPU-only interpreter in repro commands, and extend hygiene scanning to all staged file types with `$HOME`/`$VIRTUAL_ENV`/absolute-path patterns. (Positive: no bare `assert`s, no `torch.load`/pickle deserialization, and no `/tmp` leaks were found in any inspected source.)

8. `wc-spec/experiments/dec04_halo_rlvr_cure/SHA256SUMS:8,9,10`; `dec04_grand_convergence_s5/SHA256SUMS:18,21`; `dec04_halo_rlvr_apollo_tsd/SHA256SUMS:4`; `dec04_detreduce_gate0/SHA256SUMS:2,3,6`; `dec04_formal_governance_lean/SHA256SUMS:5,10,16`; `dec04_inverse_psychophysics/SHA256SUMS:7` — Byte-identical artifacts are duplicated across unrelated experiments (`probe_flora_myco.py` `faec276f…`, `probe_universal_jerk.py` `e0689e38…`, `verify_apollo_rl_dynamics.py` `74d5c0ec…`, three `PORTAL_*`/`NEO_LAB` docs, and `lean-toolchain` `582a63f8…` appearing 4×), with no `license` or provenance field present in any inspected `SHA256SUMS`/JSON range. Criterion "zero license: null code reuse" cannot be positively confirmed, and under the read-only constraint the digests themselves could not be recomputed, so "entries match repo files cleanly" is structurally but not cryptographically verified. Remediation: deduplicate to a single canonical source, attach explicit license/provenance metadata per reused file, and re-run `sha256sum -c` in a writable verification step.

[P2]

9. `wc-opti/experiments/dec04_grand_convergence_s5/dad_civil_evo_results.json:2512` — `"gain_vs_Z_dB": -0.0` is serialized (negative zero). Source: `probe_dad_civil_evo.py:525` `round(-10.0*math.log10(g_ex/(1.0/12.0)), 4)` with `g_ex == 1/12` for Z1. Remediation: normalize signed zero (`value + 0.0`) before `json.dumps` and add a canonical-JSON lint to the verifier.

10. `wc-opti/experiments/dec04_grand_convergence_s5/probe_dad_civil_evo.py:1768`; `probe_flora_myco.py:2029`; `probe_wild_evo_tournament.py:1910` — These serialize with `json.dumps(..., sort_keys=True)` but WITHOUT `allow_nan=False` and without a `_json_safe` pass (unlike `probe_bio_locomotion_opt.py:1089-1097,1272` and `probe_jerk_aniso_opt.py:1441-1448,1881`). Divergence branches return `float("inf")` (e.g. `probe_bio_locomotion_opt.py:574`, `probe_wild_evo_tournament.py:272`), so `Infinity`/`NaN` literals would be emitted as non-RFC-8259 JSON that `verify_grand_convergence_s5.py:65` (`json.loads`) silently accepts. No such literals were observed in the inspected JSON ranges. Remediation: add `allow_nan=False` plus `_json_safe` to all three probes and use `parse_constant` rejection in the verifier.

11. `wc-opti/experiments/dec04_grand_convergence_s5/probe_dad_civil_evo.py:499`; `probe_flora_myco.py:414,1214` — Hardcoded constants are emitted as measured receipts: `"rigid_clip_deriv_above_tau": 0.0`, `"w6b_cusp_singularity_ref": 215000.0`, and `"loop_metrics": {"min_in_deg": 40.0, "deg_std": 0.0, "isolated_node_frac": 0.0}` fabricated for the dense control. Remediation: compute these analytically in-code or tag them explicitly as `analytic_reference`/`not_measured`.

12. `wc-opti/experiments/dec04_grand_convergence_s5/probe_dad_civil_evo.py:100-102`; `probe_flora_myco.py:70-72` — `_set_seed` uses legacy global `np.random.seed(seed)` + `torch.manual_seed(seed)` instead of `np.random.Generator`/`torch.Generator`, while `torch.randperm` (dad `:828,1513`, wild `:1447,1680`) draws from global state. Dataset RNGs are properly seeded `default_rng` generators, so this is determinism hygiene, not an unseeded leak; bio/jerk use `Generator` throughout (`probe_bio_locomotion_opt.py:82`). Remediation: pass explicit `Generator` objects to every `randperm`/`randint` and drop `np.random.seed`.

13. `wc-opti/experiments/dec04_grand_convergence_s5/probe_bio_locomotion_opt.py:1149-1159`; `probe_jerk_aniso_opt.py:1547-1554,1647-1654`; `probe_wild_evo_tournament.py:97-106` — The "Oracle-LR fairness audit" selects best baseline LR directly on test seeds 0..4 and, in the jerk probe, also on the supposedly blind 10..14 holdout (`:1550`, `:1650`), i.e. test-set tuning. It is disclosed and used as a conservative upper bound against the locomotion arms, so it does not inflate the winners, but it is still evaluation-seed peeking and the wild probe loads a sibling module via `importlib.util.spec_from_file_location(...).exec_module()` (dynamic code execution) rather than a static import. Remediation: confine oracle-LR selection to calibration seeds only, drop the oracle audit from the blind split, and replace the dynamic `exec_module` with a normal import.

FILES_INSPECTED:
- wc-opti/experiments/dec04_grand_convergence_s5/BIO_LOCOMOTION_CAVE.md:1-231
- wc-opti/experiments/dec04_grand_convergence_s5/DAD_CIVIL_EVO_TOURNAMENT.md:1-222
- wc-opti/experiments/dec04_grand_convergence_s5/FLORA_MYCO_CAVE.md:1-196 (read as 1-100, 101-196; full 1-231 attempted)
- wc-opti/experiments/dec04_grand_convergence_s5/JERK_ANISO_PROBE.md:1-185
- wc-opti/experiments/dec04_grand_convergence_s5/WILD_EVO_TOURNAMENT.md:1-256
- wc-opti/experiments/dec04_grand_convergence_s5/SHA256SUMS:1-25
- wc-opti/experiments/dec04_grand_convergence_s5/probe_bio_locomotion_opt.py:1-450, 451-900, 901-1308
- wc-opti/experiments/dec04_grand_convergence_s5/probe_dad_civil_evo.py:1-450, 451-900, 901-1350, 1351-1773
- wc-opti/experiments/dec04_grand_convergence_s5/probe_flora_myco.py:1-450, 451-900, 901-1350, 1351-1800, 1801-2050
- wc-opti/experiments/dec04_grand_convergence_s5/probe_jerk_aniso_opt.py:1-490, 491-980, 981-1470, 1471-1933
- wc-opti/experiments/dec04_grand_convergence_s5/probe_wild_evo_tournament.py:1-480, 481-960, 961-1440, 1441-1916
- wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py:1-120 (extra, named in audit criteria)
- wc-opti/experiments/dec04_grand_convergence_s5/grand_convergence_fusion_results.json:1-180, 200-379, 3300-3419, 3420-3539, 3540-3659, 3660-3779, 4000-4179, 6600-6719, 6880-6999, 7000-7182
- wc-opti/experiments/dec04_grand_convergence_s5/grand_fusion_law2b_rescue_results.json:1-180, 181-549, 550-708
- wc-opti/experiments/dec04_grand_convergence_s5/dad_civil_evo_results.json:1-120, 2440-2534
- wc-opti/experiments/dec04_detreduce_gate0/SHA256SUMS:1-9
- wc-opti/experiments/dec04_harmonic_gauge_e8/SHA256SUMS:1-10
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/SHA256SUMS:1-4
- wc-spec/experiments/dec04_formal_governance_lean/SHA256SUMS:1-16
- wc-spec/experiments/dec04_halo_rlvr_cure/SHA256SUMS:1-10
- wc-spec/experiments/dec04_inverse_psychophysics/SHA256SUMS:1-10

session_id: local-c14f9738241930a98038913d4d00fca89ba645458f5e22e1df3715c13d66d147


---

## T4 (4-Kingdom Bio-Evo + SHA256SUMS) — `qwen / qwen4-max (1200s)`
- **Log:** `QWEN_T4_1200.log` (`sha256: 4503db1cb61e9934b54be8c11f130339497fb39e9a126e66cba2a6270e76e6f3`)

VERDICT: FAIL
COUNTS: P0=1 | P1=3 | P2=7

[P0]
1. `wc-opti/experiments/dec04_grand_convergence_s5/grand_fusion_law2b_rescue_results.json:633` + `verify_grand_convergence_s5.py:78-90` — The shipped Law-2b receipt is structurally incompatible with the shipped verifier, so the "3× -I bit-exact verified" governance claim cannot hold. The 709-line JSON contains only `{"blind_10_14": {…5 arms…}}` (no `deterministic_sha256` key, no primary split), yet the verifier does `law2b["deterministic_sha256"] == "2a42e4cc…"` (KeyError), requires `blind_10_14["5_PostTrainPrePTQ_KN_lr008"]["composite_gmean_vs_s0"] ≈ 0.38843381488597606` while the file ships `0.6205870637970123`, and requires `post_dptq4 < midkn_dptq4 < nokn_dptq4` while the file ships post=`0.0060347` > mid=`0.0035236` < noKN=`0.0053345` (ordering violated). Remediation: regenerate the receipt and verifier from the same run; restore the `deterministic_sha256`/primary-split fields the verifier asserts, or update the verifier's expected constants/ordering to the shipped schema, and re-run `verify_grand_convergence_s5.py` to a genuine RC=0 before claiming verification.

[P1]
2. `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py:5-12,66-72` — Docstring claims "exact quantitative invariants across all 8 locked result receipts" (naming Bio-Locomotion, Wild-Evo, Civil-Evo, Jerk/Aniso, Universal Jerk, Flora/Myco), but `verify_receipts()` only deep-checks `grand_convergence_fusion_results.json` and `grand_fusion_law2b_rescue_results.json`; the other 6 JSONs are merely `json.loads` + `sha256` with zero invariant assertions. Remediation: add per-receipt quantitative gates (e.g., bio OpC L1 5/5 + O(d)≤1e-10, dad C3 E8+H64 −25.6% Laplace, jerk Coupled blind gmean, flora F1 NMI/F3 spike-jump, wild W5 T1000 5/5) or correct the docstring to state hash/parse-only coverage for those 6.
3. `wc-opti/experiments/dec04_grand_convergence_s5/BIO_LOCOMOTION_CAVE.md:230`, `DAD_CIVIL_EVO_TOURNAMENT.md:8`, `FLORA_MYCO_CAVE.md:10,190`, `WILD_EVO_TOURNAMENT.md:9` vs `SHA256SUMS:16-22` — Report-certified probe-script SHA-256 receipts disagree with the manifest for 4/5 probes: bio `f84851ec…`≠`d3dc44e8…`, dad `21069b1f…`≠`4b596c6b…`, flora `92398a3b…`≠`faec276f…`, wild `bdcf12dd…`≠`d5ffaa2a…` (jerk `dde5491d…` matches). Result-JSON hashes all match the manifest, so the shipped scripts are not the versions the reports certify — broken reproducibility chain. Remediation: re-hash the shipped scripts, update the report receipts (or ship the exact certified scripts), and reconcile `scratch/`→`experiments/` relocation edits.
4. `wc-opti/experiments/dec04_grand_convergence_s5/BIO_LOCOMOTION_CAVE.md:62-63,175-178` vs `probe_bio_locomotion_opt.py:1063-1075,1240-1255` — §3.4 component-ablation numbers (`Only_Tail 0.00040`, `Only_Morph 0.000034`, `Only_Strouhal 0.00069`, tail-only `0.537→0.065`) and LR-03/LR-04 rejects (`Only_Riblet L3B 0.6608 / L2 0.2152`, `0.657 vs 0.152`) have no supporting arms in `make_optimizer_configs()` (only 8 arms) and no fields in the JSON payload (only `exact_invariants`+`benchmarks`); §3.4 also attributes causality on `cal_seed = 0`, a held-out TEST seed, contradicting the report's own "zero test-seed peeking" claim. Remediation: ship the ablation probe + receipt or remove the unsupported numbers, and re-run any design attribution strictly on cal seeds (100,101).

[P2]
5. `wc-opti/experiments/dec04_grand_convergence_s5/dad_civil_evo_results.json:2511` + `probe_dad_civil_evo.py` (main writer) — Shipped `"gain_vs_Z_dB": -0.0` (Z1 self-gain); dad writes `json.dumps(..., sort_keys=True)` without `allow_nan=False`/`_json_safe` (unlike bio/jerk), so any non-finite would emit invalid JSON. Remediation: normalize `-0.0→0.0` and add `_json_safe`+`allow_nan=False`.
6. `wc-opti/experiments/dec04_grand_convergence_s5/FLORA_MYCO_CAVE.md:186-191`, `WILD_EVO_TOURNAMENT.md:245-252` — Host-path/provenance leaks: `$HOME/Projects/expedition/scratch/…`, `$HOME/.venvs/aletheia-gpu/bin/python3`, and pervasive `scratch/…` references that do not exist in the snapshot (probes themselves are portable via `Path(__file__).parent`). Remediation: replace with snapshot-relative paths.
7. `wc-opti/experiments/dec04_grand_convergence_s5/DAD_CIVIL_EVO_TOURNAMENT.md:108,189` vs `probe_dad_civil_evo.py:1667,1670` (and `_run_c2_single`) — Flood-count claims mismatch code: C2 report "20 … bursts" but `set(range(18,240-15,12))`=18; C5 report/comment "14 floods" but `set(range(15,220-15,15))`=13. Remediation: correct counts to 18/13 (or the schedule).
8. `wc-opti/experiments/dec04_grand_convergence_s5/probe_dad_civil_evo.py:1485` + `DAD_CIVIL_EVO_TOURNAMENT.md:165` — C4 FLOP accounting counts FWHT cost `12*16*4`=768 while `AnthillLayer.forward` executes dense `@ H16` (12*256=3072 MACs); the "±1.30% FLOPs" match and the `df<=0.025` gate pass only via undercount (honest dense overhead ≈4.4% would fail the gate). Remediation: count actual dense MACs or implement FWHT, and restate the FLOP delta.
9. `wc-opti/experiments/dec04_grand_convergence_s5/probe_flora_myco.py` (`run_part0_invariants`, T3) — T3 hardcodes `u_isolated_20x=1.0`, `u_two_aligned=1+lam`, etc., then asserts the algebraic inequalities; it is a tautological identity check that cannot exercise the actual F3 gate implementation. Remediation: drive T3 through the real `Flytrap_Soft_Ca2`/`Hard2` gate on synthetic 1-spike/2-pulse streams.
10. `wc-opti/experiments/dec04_grand_convergence_s5/probe_dad_civil_evo.py:33-39,108` — Determinism hygiene: legacy global `np.random.seed`+`torch.manual_seed` (no `default_rng`), 4 BLAS/torch threads, and no `torch.use_deterministic_algorithms(True)` (flora sets it); bit-identical parity is claimed but not enforced. Remediation: use seeded `Generator`, set deterministic algorithms, and pin threads=1 for the parity claim.
11. `wc-opti/experiments/dec04_grand_convergence_s5/probe_bio_locomotion_opt.py` (`run_op_b_purcell_gauge`, ~695) — Coordinate-dependent fallback `e1=np.zeros_like(x); e1[0]=1.0` when ‖v‖,‖g1‖≤1e-15 breaks O(d) equivariance if triggered (T5 does not trigger it). Remediation: use a rotation-covariant fallback or skip the probe step when the frame is degenerate.

FILES_INSPECTED:
- wc-opti/experiments/dec04_grand_convergence_s5/BIO_LOCOMOTION_CAVE.md (1-232)
- wc-opti/experiments/dec04_grand_convergence_s5/DAD_CIVIL_EVO_TOURNAMENT.md (1-223)
- wc-opti/experiments/dec04_grand_convergence_s5/FLORA_MYCO_CAVE.md (1-197)
- wc-opti/experiments/dec04_grand_convergence_s5/JERK_ANISO_PROBE.md (1-186)
- wc-opti/experiments/dec04_grand_convergence_s5/WILD_EVO_TOURNAMENT.md (1-257)
- wc-opti/experiments/dec04_grand_convergence_s5/SHA256SUMS (1-26)
- wc-opti/experiments/dec04_grand_convergence_s5/probe_bio_locomotion_opt.py (1-450, 451-900, 901-1308)
- wc-opti/experiments/dec04_grand_convergence_s5/probe_dad_civil_evo.py (1-450, 451-900, 901-1350, 1351-1774; targeted 601-720, 1471-1590, 1601-1720)
- wc-opti/experiments/dec04_grand_convergence_s5/probe_flora_myco.py (1-450, 451-900, 901-1350, 1351-1800, 1801-2050)
- wc-opti/experiments/dec04_grand_convergence_s5/probe_jerk_aniso_opt.py (1-490, 491-980, 981-1470, 1471-1933)
- wc-opti/experiments/dec04_grand_convergence_s5/probe_wild_evo_tournament.py (1-480, 481-960, 961-1440, 1441-1916)
- wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py (1-480, full)
- wc-opti/experiments/dec04_grand_convergence_s5/grand_convergence_fusion_results.json (1-180, 7000-7183)
- wc-opti/experiments/dec04_grand_convergence_s5/grand_fusion_law2b_rescue_results.json (1-180, 550-709)
- wc-opti/experiments/dec04_grand_convergence_s5/dad_civil_evo_results.json (1-120, 2440-2535, 2495-2516)
- wc-opti/experiments/dec04_detreduce_gate0/SHA256SUMS (1-10)
- wc-opti/experiments/dec04_harmonic_gauge_e8/SHA256SUMS (1-11)
- wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/SHA256SUMS (1-5)
- wc-spec/experiments/dec04_formal_governance_lean/SHA256SUMS (1-17)
- wc-spec/experiments/dec04_halo_rlvr_cure/SHA256SUMS (1-11)
- wc-spec/experiments/dec04_inverse_psychophysics/SHA256SUMS (1-11)

Note: read-only audit; SHA-256 values could not be recomputed (no execution permitted), so manifest correctness was assessed via internal report-vs-manifest consistency and cross-manifest hash agreement (reused files `probe_flora_myco.py`, `probe_universal_jerk.py`, `verify_apollo_rl_dynamics.py`, `lean-toolchain`, shared MDs carry identical hashes across manifests). No `license: null` fields were present in any inspected manifest or Track-4 JSON. Primary bio/jerk/wild/flora benchmark seed protocols (cal 100/101 or 99, test 0..4, blind 10..14) are clean and seeded; report headline numbers match shipped code/JSON except the items cited above.
