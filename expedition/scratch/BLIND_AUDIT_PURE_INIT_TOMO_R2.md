Audit complete. I read all 20 files in full (parallel ≤500-line slices for source/Lean/tests/reports; summary + tail + targeted slices + grep for the two large JSON datasets), and cross-checked every required claim against raw rows. Below is the zero-trust result.

## Verification summary (all required checks)

**1. Lean kernel & tomography soundness — PASS**
- `lean/lake-manifest.json:3` `"packages": []`; `lean/lean-toolchain:1` `v4.36.0`; `lean/lakefile.toml` only whitelisted keys.
- `lean/PureInitTomo.lean`: 91 `theorem` decls, 0 imports, 0 `sorry`/`axiom`/`Classical.choice`/`native_decide`; `lean/VerifyAxioms.lean:3-93` = 91 `#print axioms`, name-set identical.
- `data/lean_formalization_axioms.json`: hand-counted buckets 28 `[]` + 32 `[propext]` + 31 `[propext,Quot.sound]` + 0 `[Quot.sound]` = 91, `forbidden_axioms_count:0`; matches summary/report/verdict.
- Section 2 honestly scoped as abstract rank-lattice + `Eq`-transport model (`STUDY_REPORT.md:80`, `lean/PureInitTomo.lean:267-480`); explicitly **not** mechanizing Python syntax checks/`leanchecker`.
- `init_choice_contagion_roots` (`data/axiom_tomography_matrix.json:194-228`): 8 roots incl. `Int.instLinearOrderPackage` + `init_beq_int_type_rfl`, exact sets match report (6 choice roots, 2 `[propext]`).
- 18 families / 180 probes; `totals.axiom_set_histogram` (`:4382-4395`) = 48 `[]`, 18 `[propext]`, 58 `[propext,Quot.sound]`, 1 `[Quot.sound]`, 48 `[propext,Classical.choice,Quot.sound]`, 1 `[Classical.choice]`, 5 native, 1 `sorryAx` — exact match to report. `family_summary` sums (125/48/49/5/1) verified by hand. Spot rows: `p17_08_funext`=`[Quot.sound]` (`:4057`), `p18_01`=`[Classical.choice]` (`:4123`), `p18_08`=`[sorryAx]`/`fresh_rc:null` (`:4309`), native probes emit per-theorem `._native.native_decide.ax_1_1`.

**2. Lexer / invariance / rewriter guards — PASS (2 latent hardening gaps)**
- `strip_lean_comments_and_strings` handles nested `/- -/`, `--`, strings, raw `r"…"`/`r#"…"#` with word boundary (`hr"x"`), `s!"{…}"`/`ident!"{…}"` brace-stack interpolation, char literals; unclosed → `GuardError`. Position-preserving (index alignment for header extraction holds).
- `extract_theorem_header`/`verify_statement_preserved`: depth-0 `let`/`have :=` via `pending_local_assign`, multi-decl smuggling rejected, modifier/`_root_`/comment normalization; tested at `tests/…:493-547`.
- `rescue_pure_init_proof` (`src/pure_init_rewriter.py:485`): `statement_preserved` computed (not hardcoded); every candidate gated by `verify_statement_preserved` + static scan + live `#print axioms` + `leanchecker` (`:594`); body-only rewrites, no unsound rule can pass.

**3. Strict JSON/float & fail-closed verifier — PASS**
- `parse_finite_float` (`:111`) rejects NaN/Inf/`1e999`/`1e-999` underflow/`-0.0`; `load_json_strict` rejects dup keys + CRLF, wraps decode/UTF8/OSError; `strict_json_eq` type-strict (`True≠1`, `-0.0≠0.0`). All exercised at `tests/…:563-601`.
- All validators use exact counts (180/18/10, 60/56/3, 5/120/3788, 15, 91) and re-derive flags/status/histograms/summaries; no fail-open `.get` defaults (each followed by `require`). Weak lower bounds compensated by exact verdict parity.
- `validate_on_disk_verdict` checks **all** sections, enforces `overall_pass == all(kill_gates)` (`tests/…:1240` tamper→`VERDICT_OVERALL_PASS_DRIFT`), KG4 drift rejected; static `--check` prints `live_lean_executed=False` (`src/verify_study.py` main). Hygiene scans host paths/secrets/CRLF/bare-`assert`/banned artifacts; `collect_artifact_sha256` = 19/19 non-self.

**4. External provenance & benchmarks — PASS (1 doc mismatch)**
- MIT LICENSE + snapshot present, SHA-recomputed offline, decls verbatim-in-snapshot; forbidden `license_verified_live_gh_api` key guarded (`src/verify_study.py:578`); scope honest. 15/15 clean, 12/12 rescued incl. `su2_two_axis_det_zero` (6 depth-0 `let`s, `T3c_prefix`), 6→`[]`, all `leanchecker_rc:0`.
- wc-spec: 120 signatures programmatically scanned (`_scan_wcspec_eval_signatures`, no hardcoded claim), 5 rounds/17 histograms (2+1+10+2+2), 3788 verdicts, 15/15 rescued across 13 tasks, dup `(task_id,original_proof)` rejected.
- Held-out: 56/57, 3/3 NC refused, `h14_03` refused (statement-level `Classical.propDecidable`), 19 zero-axiom; no `statement_preserved:false`, no `already_clean:true`.

**5. Tests — PASS**
- 13 substantive tests, **0 bare `assert`** repo-wide, no skips; genuinely live `#print axioms` parsing test (`tests/…:603-626`, real `subprocess.run`); exhaustive negative/tamper coverage of every guard code, lexer edge cases, strict-JSON, kill-gate conjuncts, hygiene, and verdict/CLI modes.

## Findings

- **[P2] Section 2/3 theorem counts misstated** — `lean/PureInitTomo.lean:9,11,267,482` + `STUDY_REPORT.md:80-81` — comments/report claim Section 2 = 27 and Section 3 = 34 theorems; actual declarations are **25** (lines 339-473) and **36** (lines 488-706). Section 1 = 30 correct; total 91 correct and all 91 verified by name in `VerifyAxioms.lean`. Narrative split only; no verification impact.
- **[P2] Stage-4 cure variant misnamed** — `STUDY_REPORT.md:68` — report says rollouts "cured by `T1b` `repeat' constructor; all_goals omega`", but all 15 raw records (`data/wcspec_live_rescue.json:110,142,…,558`) show `winning_rule_id:"T1b_single_ctor_to_repeat_first"` with `rewritten_proof:"(repeat' first | constructor | omega)"`. The rescue is real and certified; only the named tactic variant is wrong.
- **[P2] Statement-invariance normalizer collapses string-literal whitespace** — `src/lean_kernel_utils.py:538-542` — `normalize_statement_header` keeps strings (`keep_strings=True`) then `re.sub(r"\s+"," ")`, so a theorem *type* containing a string literal with space runs would compare equal to a single-space tampered variant. No shipped probe/lemma has string literals in its type (all arithmetic/`Prop`), so zero shipped impact; latent edge case.
- **[P2] `axioms_observed` flag computed but never consumed** — `src/lean_kernel_utils.py:706` + `src/pure_init_rewriter.py:594` — probe returns `axioms:[]` when `#print axioms` is unobserved; rescue accepts on `is_pure_init_clean(lean_rc, axioms)` without checking `axioms_observed`. If axiom output were absent/unparseable while `lean_rc=0` and `leanchecker_rc=0`, a candidate could be certified `CLEAN_ZERO_AXIOMS` without axiom evidence. Cannot trigger for the accepted single-theorem grammar on pinned 4.36.0 (name always correct, `#print axioms` always emits); `leanchecker` still kernel-certifies the term. Hardening gap.
- **[P2] Static `Classical.*` scan requires adjacent dot** — `src/lean_kernel_utils.py:49` — `_CLASSICAL_PREFIX_RE = Classical\.` has no whitespace tolerance, so `Classical . choice` evades the static token scan. Live `#print axioms` + `leanchecker` gates still catch it (defense-in-depth intact). Hardening gap.
- **[P2] Minor tomography validator hardening** — `src/verify_study.py` `validate_tomography_matrix` — matrix `lean_version`/`allowed_axioms` not value-checked against `4.36.0`/`{propext,Quot.sound}`; `init_choice_contagion_roots` validated by membership (6 choice roots + clean roots) but root count not pinned to 8 and exact per-root axiom sets not asserted. Shipped matrix matches every report claim (8 roots, exact sets); tamper-hardening only.

No fabricated data, no mocked-as-live certification, no soundness flaw, no statement tampering in shipped outputs, no skipped/faked certification, and no false-positive PASS were found. All material gates are fail-closed and every quantitative report/verdict claim is backed by consistent raw rows.

`P0=0 P1=0 P2=6`

VERDICT: PASS
