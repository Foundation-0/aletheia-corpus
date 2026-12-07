# Independent Adversarial Audit — `EXP-P393-P395-CGLS-GRIND-EXACT`

**Method & limits:** All 10 files were read completely (parallel `read_file` slices ≤450 lines; 4,312 physical lines incl. trailing newlines). Read-only: no shell, no Lean re-execution, no writes. Lean outcomes are assessed from static proof review + the captured `results.json` artifacts; SHA-256 digests and the git commit cannot be independently recomputed in this mode (noted below). All arithmetic was hand-checked with exact integer/rational math.

---

## 1. Verdict & Severity Counts

**Verdict: `REVISE`** — **P0: 0 | P1: 3 | P2: 6**

The formal core is sound: 84/84 theorems are genuine, non-vacuous, universally quantified as preregistered, Pure-`Init` clean; the live-Lean engine is real (no mocking/caching/hardcoded outcomes in the verifier); every Part B number hand-checks exactly; all 120 REPORT matrix cells match `results.json`. The revision items are integrity/evidence gaps: two kill gates and several quantitative claims are asserted without captured evidence, tactic-mechanism "laws" are asserted without proof-term capture, and one preregistered KG-1 command was silently altered.

---

## 2. Findings by Severity

### P0 — None found
No soundness bugs, vacuous hypotheses, hidden contradictions, mocked/fake Lean checks in the verifier, math errors, float leaks in the exact path, data fabrication, or `REPORT.md` ↔ `results.json` data contradictions were found (evidence in §4).

### P1-1 — KG-4/KG-5 gate booleans and external-harness numbers asserted with zero captured evidence
- **Evidence:** `REPORT.md:8` claims overall `PASS` with `KG-4 = True, KG-5 = True`; `REPORT.md:129` claims `124/124 (100.0%)` mutants killed, `0 survived, 0 truncated (null_mutant: passed)`; `REPORT.md:130` claims `r4=1/1` bit-identical 3×`-I` determinism and `aletheia audit-check` `0 findings`. But `results.json:2–6` records **only** `KG-1`, `KG-2`, `KG-3`, and `verify_p393_p395.py:994–1017` constructs only those three gates. No mutation log, determinism transcript, or audit-check output exists anywhere in the 10-file workspace. KG-4/KG-5 are preregistered kill gates (`PREREGISTRATION.md:85–86`).
- **Impact:** The headline five-gate PASS overstates what the artifacts establish; the mutation/determinism/static-audit claims are non-reproducible from the study record. (Design-side, KG-4 is *plausible*: payload is host-independent, timing/RSS go to `stderr` only at `verify_p393_p395.py:1070–1072`, zero bare `assert`s confirmed by grep in both `.py` files — but plausibility is not evidence.)
- **Fix:** Attach the harness artifacts (mutation JSON, three stdout byte-hashes, audit-check log) and reference them from `REPORT.md`, or extend the results schema with KG-4/KG-5 evidence fields; otherwise downgrade the wording to "executed externally; logs not included."

### P1-2 — Tactic-mechanism "laws" asserted without capture (incl. goals outside the suite)
- **Evidence:** `REPORT.md:20` claims kernel proof-term inspection "confirms" (a) `grind` enters via `Classical.byContradiction` and (b) `Lean.Grind.CommRing.Stepwise.imp_1eq` depends on `[propext, Classical.choice, Quot.sound]`, and cites grind behavior on `True` and `1 + 1 = 2`; `REPORT.md:25` claims `set_option pp.explicit true` inspection pinpointed `@Lean.Omega.Decidable.or_not_not_of_not_and P Q (Classical.propDecidable P) (Classical.propDecidable Q)`; `REPORT.md:24` attributes clean omega cells to `Decidable.byContradiction`. Neither `verify_p393_p395.py` nor `results.json` contains any proof-term dump, `pp.explicit` output, `#print axioms` of those internal constants, or `True`/`1+1=2` probe cells — the suite (`verify_p393_p395.py:111–142`) contains no such goals.
- **Impact:** The recorded per-cell axiom lists are *consistent* with these mechanisms but do not evidence them; the causal claims and the claimed inspections are not reproducible from the artifacts. This is exactly the "asserted without capture" failure mode the prereg's H-A1 transparency commitment targets.
- **Fix:** Add capture probes (`#print axioms Lean.Grind.CommRing.Stepwise.imp_1eq`, `#print axioms Lean.Omega.Decidable.or_not_not_of_not_and`, one `pp.explicit` proof term for a leaking conjunction cell, plus `True`/`1+1=2` grind cells) and store outputs in `results.json`; or reword as conjectured mechanisms.

### P1-3 — Preregistered KG-1 command silently altered: `leanchecker --fresh Spec` → `leanchecker Spec`
- **Evidence:** `PREREGISTRATION.md:82` locks `lake env leanchecker --fresh Spec`; `verify_p393_p395.py:729` runs `[lake_exe, "env", "leanchecker", "Spec"]` — **no `--fresh`**. (`--fresh VerifyAxioms` at :731 is correct.) `REPORT.md:30,127` honestly report the non-fresh variant, so this is prereg↔code drift, not a REPORT misstatement.
- **Impact:** A locked kill-gate command was changed without amendment. Practical soundness impact is low (leanchecker still kernel-rechecks `Spec`, and `--fresh VerifyAxioms` imports `Spec`), but prereg fidelity of a kill gate is broken.
- **Fix:** Add `"--fresh"` at :729 (and tighten the mock's argv expectation), or record a formal prereg amendment.

### P2-1 — Trivially-true self-check call; H-B3 "sequential fails self_check" never exercised on the measured ratio
- **Evidence:** `verify_p393_p395.py:987` calls `check_self_check_ratio(Fraction(1, 1))` — a tautological pass. The measured `seq_null_q` (:985–986, = 57/73) is only enforced via the inverted inequality in `certify_study_gates` (`THERMAL_SEQ_NULL_TOO_SMALL`). R5-06 (:897), despite its name `THERMAL_SEQ_NULL_DRIFT`, uses synthetic `115/155 = 23/31`, not 57/73.
- **Impact:** Mathematically equivalent enforcement exists, so no gate is bypassed; but the preregistered "violates self_check" event is never actually produced/recorded, and the trivial call is mutation-inert.
- **Fix:** `expect_rejection(lambda: check_self_check_ratio(seq_null_q), "SELF_CHECK_DRIFT_EXCEEDED")`, record it in results, and use 57/73 in R5-06.

### P2-2 — Stale/imprecise documentation
- **Evidence:** `verify_p393_p395.py:830` comment says "all **5** omega conjunction leaks" (there are 6, :145–152); :13 docstring says "**18** … R5 controls" (there are 20); `REPORT.md:130` adds `--include-host-hygiene` to the KG-5 flag list vs `PREREGISTRATION.md:86`; `REPORT.md:129` "0 truncated" vs prereg "0 skipped"; `PREREGISTRATION.md:6` / `REPORT.md:6` "bounded RAM via `nice -n 10`" (nice sets CPU priority, not a RAM bound); "Riccati" label in the T3 tier (`PREREGISTRATION.md`, `Spec.lean:757`) matches no theorem in the suite.
- **Fix:** Correct counts, flags, and wording.

### P2-3 — `leanchecker_rc: 0` reported without running leanchecker when a strategy has zero passing cells
- **Evidence:** `verify_p393_p395.py:768` initializes `leanchecker_pass_rc = 0`; if `passing_items` is empty the certification block is skipped yet the summary records `leanchecker_rc: 0` (exercised by the `empty_decide` mock path in `test_p393_p395.py::test_lean_runner_and_r5`). Not triggered in the real run (all strategies have passes).
- **Fix:** Record `null`/`"NOT_RUN"` for empty passing subsets.

### P2-4 — Statement/command parity is not machine-enforced; mock tests are name-keyed (mutation blind spot)
- **Evidence:** `verify_manifest_and_toolchain` checks theorem **names** only; nothing compares `TOMOGRAPHY_SPECS` statement strings (:111) or `TOMOGRAPHY_PRELUDE` (:64) against `Spec.lean`/`PREREGISTRATION.md`. The test mock (`test_p393_p395.py:45–140`) synthesizes outputs keyed solely by theorem name/filename, so mutants altering a probe statement, a prelude definition, a tactic string, or dropping `--fresh` from the VerifyAxioms checker call would survive the suite. **Manual audit found no actual drift** (all 30 statements, 6 mitigation statements, and prelude definitions match byte-for-byte).
- **Fix:** Add a normalized statement-parity check parsing `Spec.lean` declarations; assert exact subprocess argv lists in tests.

### P2-5 — IO/JSON/subprocess hardening edges (all fail-closed today)
- **Evidence:** `verify_p393_p395.py:216` single `os.write` (no short-write loop; no dir-fsync after `os.replace`); `O_NOFOLLOW` covers only the final component (no ancestor-symlink walk in helpers; mitigated by `Path(__file__).resolve()` in `main` and `tempfile`); `canonical_json` (:1049) `allow_nan=False` does **not** reject finite floats at serialization (parse-side `parse_float` rejection + `--check` parity are fail-closed); version gate (:715) substring `"4.36.0"` would accept suffixed builds; `subprocess.TimeoutExpired` is not mapped to a semantic `VerifyError` code (crashes fail-closed).
- **Fix:** Write loop, strict version regex, timeout→`VerifyError`, optional int/str/bool-only encoder guard.

### P2-6 — Test-coverage gaps
- **Evidence:** `main()`/CLI (`--write`, `--check`, stdout/stderr separation) is untested (`test_p393_p395.py:424–436` runs only the five test functions); no real-Lean integration test (mocks only, plus a host-dependent `locate_lean436_bin_dir` check); FIFO read path (`O_NONBLOCK`) untested; `abab_lin_bias` is recorded but never gated to equal `−m` (KG-3, :1006–1015, omits it). Otherwise coverage is strong: boundary-exact TAU/self-check/perturbed/progress probes, 11 subprocess failure keys, axiom-tamper detection, canonical-bytes parity, real-file manifest/prereg checks.
- **Fix:** Add CLI determinism test (byte-compare stdout across flag variants), FIFO test, and an `abab_lin_bias == -slope_m` gate.

---

## 3. Complete `Spec.lean` 84-Theorem Matrix

Axioms: Part A values are the exact live-captured lists from `results.json`. **‡** = auxiliary theorem whose per-theorem axiom list is not individually captured; constrained by `spec_certification` (`checked_count: 84`, `union_axioms: ["propext"]`, `9×[] + 75×[propext]`) to `[]` or `[propext]`. All 84 verified non-vacuous (hypotheses satisfiable; unused hypotheses noted), correctly quantified, and constructively proved. Lines = declaration start (grep-verified).

| # | theorem_name | lines | quantifier/form | axioms/tactic | soundness_verdict |
|--|--|--|--|--|--|
| 1 | `int_sq_nonneg` | L73 | ∀x:Int, 0≤x·x | ‡; `Int.decLe` cases + `mul_nonneg` | OK |
| 2 | `int_sq_pos_of_ne_zero` | L84 | ∀x≠0, 0<x·x | ‡; decLe/decLt split | OK (hx used) |
| 3 | `int_sq_eq_zero_iff` | L101 | ∀x, x²=0↔x=0 | ‡; decEq + #2 | OK |
| 4 | `int_two_mul` | L114 | ∀a, 2a=a+a | ‡; rw `add_mul` | OK |
| 5 | `int_sq_sub` | L117 | ∀a b, (a−b)² expansion | ‡; rw+`ac_rfl` | OK |
| 6 | `int_sq_add` | L123 | ∀a b, (a+b)² expansion | ‡; rw+`ac_rfl` | OK |
| 7 | `int_sub_add_pair` | L127 | ∀a1 a2 b1 b2 | ‡; rw+`ac_rfl` | OK |
| 8 | `int_det_combine` | L132 | ∀6 Ints, regrouping | ‡; rw+`ac_rfl` | OK |
| 9 | `det3Cols_add_1` | L150 | ∀Vec3⁴, col-1 additivity | ‡; dsimp+rw | OK |
| 10 | `det3Cols_add_2` | L164 | col-2 additivity | ‡; dsimp+rw | OK |
| 11 | `det3Cols_add_3` | L178 | col-3 additivity | ‡; dsimp+rw | OK |
| 12 | `det3Cols_scale_1` | L192 | ∀s, col-1 homogeneity | ‡; `ac_rfl` | OK |
| 13 | `det3Cols_scale_2` | L208 | col-2 homogeneity | ‡; `ac_rfl` | OK |
| 14 | `det3Cols_scale_3` | L224 | col-3 homogeneity | ‡; `ac_rfl` | OK |
| 15 | `det3Cols_dup_12` | L240 | det(a,a,c)=0 | ‡; `sub_self` | OK |
| 16 | `det3Cols_dup_23` | L244 | det(a,b,b)=0 | ‡; `add_left_neg` | OK |
| 17 | `det3Cols_dup_13` | L249 | det(a,b,a)=0 | ‡; swap+`add_right_neg` | OK |
| 18 | `det3Cols_span2_zero` | L257 | ∀u v + 6 coeffs, rank≤2 det=0 | ‡; multilinearity+dup | OK |
| 19 | `vscale_length` | L305 | ∀s v, length preserved | ‡; structural rfl/congrArg | OK |
| 20 | `vsub_length` | L309 | len-eq → length preserved | ‡; induction | OK (hlen used) |
| 21 | `dot_comm` | L314 | ∀u v | ‡; induction+`mul_comm` | OK |
| 22 | `normSq_nonneg` | L322 | ∀v, 0≤‖v‖² | ‡; induction | OK |
| 23 | `dot_zero_of_normSq_zero` | L328 | len-eq → ‖q‖²=0 → dot=0 | ‡; induction | OK (hyps satisfiable, used) |
| 24 | `dot_vscale_left` | L347 | ∀s u v | ‡; induction | OK |
| 25 | `dot_vscale_right` | L354 | ∀s u v | ‡; comm+#24 | OK |
| 26 | `dot_vsub_left` | L357 | len-eq → left subtraction | ‡; induction | OK |
| 27 | `dot_vsub_right` | L366 | len-eq → right subtraction | ‡; comm+#26 | OK |
| 28 | `normSq_vscale` | L370 | ∀s v, ‖sv‖²=s²‖v‖² | ‡; rw | OK |
| 29 | `normSq_vsub` | L374 | len-eq → expansion | ‡; rw+`ac_rfl` | OK |
| 30 | `cgls_cleared_residual_orthog` | L385 | ∀r q, len-eq → ⟨r′,q⟩=0 | ‡; bilinearity | OK |
| 31 | `cgls_cleared_energy_identity` | L396 | ∀r q, ‖r′‖²=D(‖r‖²D−c²) | ‡; calc | OK |
| 32 | `cgls_cauchy_schwarz_general` | L414 | ∀r q, c²≤‖r‖²D | ‡; decEq+#31 | OK |
| 33 | `cgls_energy_monotone` | L446 | ∀r q, ‖r′‖²≤D²‖r‖² | ‡; `mul_le_mul` | OK |
| 34 | `cgls_energy_strict_decrease_iff` | L462 | 0<D → (< ↔ c≠0) | ‡; iff | OK (hDpos used) |
| 35 | `cgls_step_excess_identity` | L482 | ∀r q tNum tDen (any Int) | ‡; calc | OK (stronger than prereg tDen>0) |
| 36 | `cgls_optimal_step_global_min` | L507 | ∀tNum tDen, global lower bound | ‡; sq_nonneg | OK |
| 37 | `cgls_optimal_step_unique_min` | L519 | equality ↔ tNum·D=tDen·c | ‡; iff | OK |
| 38 | `cglsStepResidual_length` | L544 | len-eq → length preserved | ‡; rw | OK |
| 39 | `cglsMultiStep_scale_pos` | L551 | 0<sc → (∀q∈ls, 0<‖q‖²) → 0<scale | ‡; induction | OK (zero-direction guard) |
| 40 | `cgls_kstep_monotone` | L562 | ∀qs r scale, guards → energy-ratio ≤ | ‡; induction+decLe | OK (scale=D² accumulation ✓) |
| 41 | `t1_nat_add_comm_assoc` | L616 | ∀a b c:Nat | `[propext]`; `ac_rfl` | OK |
| 42 | `t1_nat_linear_ineq` | L620 | ∀a b, a≤b→2a+3≤2b+5 | `[]`; Nat mono+`decide` | OK |
| 43 | `t1_int_linear_cancel` | L626 | ∀x y z, x+y=z→z−y=x | `[propext]`; rw | OK |
| 44 | `t1_int_trichotomy_bound` | L630 | ∀x, 0≤x∨x<0 | `[propext]`; decLe | OK |
| 45 | `t1_int_abs_nonneg` | L636 | ∀x, 0≤(if x≥0 then x else −x) | `[propext]`; split | OK |
| 46 | `t1_nat_dec_concrete` | L644 | ground ∧ (391+11=402 ✓) | `[]`; `decide` | OK |
| 47 | `t1_int_dec_concrete` | L647 | ground ∧ (−91+100=9 ✓) | `[]`; `decide` | OK |
| 48 | `t1_int_linear_system` | L650 | ∀x y, hyps→x=7∧y=3 | `[propext]`; calc+cancel | OK |
| 49 | `t2_int_sq_nonneg` | L671 | ∀x:Int | `[propext]`; := #1 | OK |
| 50 | `t2_int_am_gm_2` | L674 | ∀x y, 2xy≤x²+y² | `[propext]`; (x−y)²≥0 | OK |
| 51 | `t2_int_cauchy_2d` | L684 | ∀a b c d | `[propext]`; #32 on [a,b],[c,d] | OK |
| 52 | `t2_int_schur_2x2` | L692 | 0<a → 0≤ac−b² → SOS≥0 | `[propext]`; SOS identity | OK (0<a unused, satisfiable; identity holds ∀a) |
| 53 | `t2_nat_div_mod_id` | L712 | d>0 → d(n/d)+n%d=n | `[propext]`; `Nat.div_add_mod` | OK (d>0 unused; holds ∀d) |
| 54 | `t2_int_emod_nonneg` | L716 | ∀a, 0≤a%4∧a%4<4 | `[propext]`; emod lemmas | OK |
| 55 | `t2_qrat_add_comm` | L721 | ∀p q:QRat | `[propext]`; dsimp+comm | OK (den_pos enforced) |
| 56 | `t2_qrat_mul_distrib` | L726 | ∀p q r:QRat | `[propext]`; dsimp+`ac_rfl` | OK |
| 57 | `t2_nat_gauss_sum` | L737 | ∀n, 2·gaussSum n=n(n+1) | `[propext]`; induction | OK |
| 58 | `t2_nat_fin_sum_shift` | L748 | ∀n, finSum shift | `[]`; induction+rw | OK |
| 59 | `t3_brahmagupta_sq` | L759 | ∀a b c d | `[propext]`; sq identities | OK |
| 60 | `t3_rank2_det3_zero` | L779 | ∀8 Ints, det(c₁uuᵀ+c₂vvᵀ)=0 | `[propext]`; #18 | OK (indexing ✓) |
| 61 | `t3_orthog_pythagoras` | L793 | orth hyp → Pythagoras | `[propext]`; calc | OK (hyp used) |
| 62 | `t3_cgls_1step_energy_2d` | L805 | ∀r1 r2 q1 q2 | `[propext]`; 2D instance of #31 | OK |
| 63 | `t3_cgls_residual_orthog` | L816 | ∀4 Ints | `[propext]`; 2D instance of #30 | OK |
| 64 | `t3_mult_thermal_cancel` | L826 | 0<s → (s·tA)tB=(s·tB)tA | `[propext]`; `ac_rfl` | OK (0<s unused, satisfiable) |
| 65 | `t3_abba_linear_drift_cancel` | L831 | ∀tA tB d0 m | `[propext]`; calc | OK |
| 66 | `t4_struct_ext_pair` | L850 | ∀p q:IntPair, ext | `[]`; cases+rw | OK |
| 67 | `t4_prop_contrapositive_dec` | L859 | ∀a b, ∧ of implications | `[propext]`; constructor+decLe | OK |
| 68 | `t4_int_decle_clamp_bounds` | L868 | lo≤hi → clamp∈[lo,hi] | `[propext]`; decLe cases | OK (hyp used; clampDec semantics ✓) |
| 69 | `t4_prop_and_or_distrib` | L880 | ∀P Q R:Prop, ∧/∨ distrib | `[]`; pure constructor/cases | OK (no Classical) |
| 70 | `t4_list_length_append` | L893 | ∀xs ys:List Int | `[propext]`; `List.length_append` | OK |
| 71 | `cotimed_mult_ratio_exact` | L901 | s>0, tB>0 → ratio invariant | ‡; `ac_rfl` | OK (den_pos via `mul_pos`) |
| 72 | `qratEq_mul_congr` | L914 | qratEq congruence under mul | ‡; calc | OK |
| 73 | `cotimed_mult_trial_prod_exact` | L925 | ∀ss positive → prod=(tA/tB)^|ss| | ‡; induction+#72 | OK |
| 74 | `unpaired_sequential_mult_bias` | L938 | tA,tB>0, sA≠sB → strict ≠ | ‡; cancellation | OK (all hyps used, satisfiable) |
| 75 | `pair_diff_split` | L980 | ∀4 Ints | ‡; := #7 | OK |
| 76 | `pair_diff_combine` | L984 | ∀3 Ints | ‡; rw+`ac_rfl` | OK |
| 77 | `linearDrift_diff` | L989 | d(a)−d(b)=m(a−b) | ‡; calc | OK |
| 78 | `abab_block_linear_residual` | L997 | ∀5 Ints → 2(tA−tB)−2m | ‡; rw | OK (A@k0,k0+2; B@k0+1,k0+3 ✓) |
| 79 | `abba_block_linear_exact_cancel` | L1012 | → 2(tA−tB), any k0 | ‡; rw | OK (A@k0,k0+3; B@k0+1,k0+2 ✓) |
| 80 | `abba_nblocks_linear_exact_cancel` | L1024 | ∀n:Nat → 2n(tA−tB) | ‡; induction+natCast | OK (blocks at k0+4j ✓) |
| 81 | `quadDrift_diff` | L1036 | m(a−b)+c(a²−b²) | ‡; rw | OK |
| 82 | `int_sq_shift_diff` | L1043 | (k+a)²−(k+b)² identity | ‡; calc | OK |
| 83 | `abba_block_quad_residual` | L1058 | → 2(tA−tB)+4c | ‡; calc | OK (hand-checked +4c, k0-free) |
| 84 | `thue_morse_8_quad_exact_cancel` | L1094 | → 4(tA−tB), c cancelled | ‡; halves ±4c | OK (A@0,3,5,6 = ABBABAAB ✓) |

---

## 4. Parity & Math Verification Summary

**Coverage & Pure-`Init` (all PASS):**
- `Spec.lean` has exactly **84** `theorem` declarations (grep); `VerifyAxioms.lean` has exactly **84** `#print axioms` lines — **1-to-1, same order, no omissions/duplicates** (manually diffed; set-equality also enforced at runtime by `verify_manifest_and_toolchain`).
- Grep confirms **zero** `sorry/admit/axiom/opaque/native_decide/implemented_by/unsafe/Classical/Quot.sound/ofReduceBool/trustCompiler` in `Spec.lean` (only 2 comment hits); **zero** `import/partial/noncomputable`. `lake-manifest.json` `"packages": []`; `lean-toolchain` = `leanprover/lean4:v4.36.0`; `lakefile.toml` has no deps. `QRat.den_pos : 0 < den` enforced in the structure and in every constructor use; `cglsMultiStep` scale positivity guarded by `0 < normSq q` hypotheses.
- `results.json.spec_certification`: `checked_count 84`, `union_axioms ["propext"]`, `9×[] + 75×[propext]`, all RC=0 → **REPORT's "0 Quot.sound for all 84 Spec theorems" is evidenced in aggregate**; omega's `Quot.sound` is confined to probe files, no contradiction.

**Statement parity (PASS by manual byte-level diff):** all 30 `TOMOGRAPHY_SPECS` statements ≡ `PREREGISTRATION.md` ≡ `Spec.lean`; all 6 `OMEGA_CONJ_MITIGATION_SPECS` statements identical to their tomography counterparts; `TOMOGRAPHY_PRELUDE` definitions identical to `Spec.lean` §1. Quantifiers match (universal where prereg says universal; only `t1_*_dec_concrete` are ground, as preregistered). No type-annotation drift. (Enforcement gap = P2-4.)

**Tomography parity (PASS):** all 120 REPORT cells == `results.json` matrix, cell-by-cell. Summaries: constructive 30/30 (6 zero-axiom), decide 2/30 (`[]`), grind 25/30 (25 choice leaks; failures exactly `t2_int_sq_nonneg/am_gm_2/cauchy_2d/schur_2x2/nat_div_mod_id`), omega 12/30 (6 clean `[propext, Quot.sound]`, 6 conjunction leaks — exactly the 6 ∧-goals). Mitigation: `checked_count 6`, `choice_free true`, union `{propext, Quot.sound}` → "6/6 cleared" ✓. Live engine is genuine: real `subprocess.run` (no shell), isolated `TemporaryDirectory`, version gate, `lake build`, `-DwarningAsError=true`, per-strategy passing subsets **re-built and re-certified** with axiom-equality + `leanchecker` (fail-closed `require` on every RC); failed cells detected via `sorryAx`/missing output. Mocks exist only in the test file, clearly separated.

**Part B hand-checks (exact, all PASS):**
- **CGLS** (A = Vandermonde t=1..5, b=[2,7,15,30,48]): `‖r₀‖² = 4+49+225+900+2304 = 3482` ✓; `s₀=Aᵀb=[102,421,1845]`, `γ₀=3591670`, `q₀=[2368,8324,17970,31306,48332]`, `‖q₀‖²=3713865160`, `⟨r₀,q₀⟩=3591670` ✓; `α₀=359167/371386516` ✓; `‖r₁‖² = 3482 − 3591670²/3713865160 = 1579254911/185693258` ✓ **exact**. Normal-equation solution `x*=(12/5, −37/14, 33/14)` gives residual `(−4,16,−24,16,−4)/35`, `Aᵀr=0` (all three moments hand-checked = 0), `‖r‖²=1120/1225=32/35` ✓ **exact**; iterates 2–3 cross-checked (`ipₖ=γₖ` chain holds; `nr₂≈2.73131`, `nr₃≈0.914286=32/35`); `orth_dot=excess=0/1`, 4 perturbed steps ±1/2, ±1/10 strictly worse at every iteration (enforced live); zero-q/zero-step/dim guards present and R5-tested.
- **Thermal** (`s_k=(25+k)/25`, k=0..15, d₀=10, m=3/2, c=1/4): `Σs[0..7]=228/25`, `Σs[8..15]=292/25` → sequential ratio `57/73` (null) and `(5/4)(57/73)=285/292` (speedup) ✓; errors `16/73` (≈21.9%, bogus 73/57≈1.28×) and `20/73` (≈27.4%, winner inverted <1) ✓; sequential linear bias `−(3/2)(92−28)/8 = −12` ✓; ABAB `−m = −3/2` ✓; ABBA linear `0` ✓; ABBA quad `4c/2 = 1/2` ✓; Thue-Morse `0` ✓; co-timed max-err `0`, product `(5/4)^16` exact ✓; scales `1/1 … 8/5` ✓.
- **TAU:** complete-slow `(1/100)/(101/100) = 1/101` ✓; partial-fast `−5 − 1 + 1000/1001 = −5006/1001 < −5` ✓; lexicographic order enforced.
- **Spec identities:** ABBA quad `+4c` and TM second-half `−4c` hand-expanded ✓; Schur SOS, Brahmagupta, Gauss sum, clamp bounds, k-step energy-ratio semantics all verified ✓.

**R5 (PASS):** 20/20 controls each traced to a concrete `require()` with matching semantic code; none can pass trivially (e.g., R5-01 legitimately passes the excess≥0 and monotonicity checks before failing orthogonality with `orth_dot=3`; R5-20 reads the real prereg file). `expect_rejection` fails closed on escape/wrong code.

**Engineering (PASS with P2 edges):** zero floats in trust path (grep: only docstrings/rejectors); all division is `Fraction/Fraction` or `Fraction/int`; timing/RSS strictly `stderr`; zero bare `assert`s in both files; strict JSON rejects floats/`-0.0`/NaN/Inf/dup-keys; `type(x) is int` rejects `bool`; `O_NOFOLLOW|O_EXCL|O_NONBLOCK` + `fstat` regular-file checks + atomic replace; payload host-independent (determinism-ready).

**Not independently verifiable in this read-only snapshot (disclosed, not counted as findings beyond P1-1):** SHA-256 of `PREREGISTRATION.md` (`f5f1085d…` — consistent across `REPORT.md:4`, `verify_p393_p395.py:47`, `results.json`, runtime-enforced), `results.json` self-hash (`61f198de…`, `REPORT.md:131`), git plan commit `a6210e23…`, peak-RSS `~24.7 MiB`, and actual Lean re-execution. No `.git` or harness logs exist in the workspace.

**Bottom line:** the mathematics and formal proofs withstand adversarial review; the study record does not yet substantiate its five-gate PASS headline, its mechanistic "kernel laws," or its exact KG-1 command. Address P1-1…P1-3 (attach evidence or amend claims/prereg) to reach `PASS`.
