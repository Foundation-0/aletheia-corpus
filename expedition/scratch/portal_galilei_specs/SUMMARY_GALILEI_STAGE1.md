# Galillei Stage 1 Summary

## Verdict
- `STAGE1_GALILEI_VERDICT.json` (full live run): **overall_verdict=FAIL**, **critical=1**, **review=0** (leg1 PASS, leg2 PASS, leg3 FAIL)
- `STAGE1_GALILEI_STATIC.json` (--no-live): PASS, critical=0, review=0, leg3 SKIPPED
- `STAGE1_GALILEI_STATIC_O.json` (--no-live, optimize=1): **FAIL**, **critical=1**, **review=0**

## critical=1 diagnosis
- **VERDICT.json**: `"leg3: mutation M1_abc_explicit_sign_flip SURVIVED (rc=1 class=other)"`. Mutation on `abc_explicit` (AbcSharp70.lean) changed `(c : ℝ) ≤ exp(...)` to `<`. Lean **did reject** the mutant (rc=1, `error: Type mismatch` at 2809:2) but `spec_audit_stage1.py`'s error classifier labeled it `other` instead of expected `type_mismatch` → `killed=false`. **Bug in the script's error-classification regex, not a real spec/axiom/mutation finding.**
- **STATIC_O.json**: `"parity: output differs from STAGE1_GALILEI_STATIC.json"`. Diff shows only `config.flags.optimize` (0 vs 1) and `generated_utc` differ; all audit content (leg1/leg2/theorems/controls) is identical. **False positive: parity check compares volatile config/timestamp fields. Not a real Lean finding.**

## Leg 1 — transitive upstream axiom closure (lsernau/abc-lean)
- Forbidden scan: **941 modules scanned, 0 findings** for axiom/sorry/sorry_ax/admit/opaque/partial/unsafe/implemented_by/csimp keywords
- Closure: 936 repo modules + 1 external root (Mathlib)
- `#print axioms` parity across all 5 files: rc=0, axiom_union = {Classical.choice, Quot.sound, propext}, nonstandard=[] for every file (prints: AbcSharp70=4, BrownianGramDirichlet=12, Erdos977OrderClass=13, ManyTermsUnlocks=14, UniversalCurvatureRigidity=53)
- static_live_consistency: CONSISTENT_CLEAN → leg1 **PASS**

## Leg 2 — docstring/spec alignment (5 files, 12 theorems)
- All findings info-level only (UNREFLECTED_PRECONDITION, MISSING_DOCSTRING ×2, MIXED_COERCION_REVIEW ×2); no critical/review findings
- Synthetic planted-defect recall: **16/16** (NC1–NC7 all pass) → leg2 **PASS**

## Leg 3 — Lean mutation oracle (3 mutations)
- **M1_abc_explicit_sign_flip** — `abc_explicit`, AbcSharp70.lean, `≤`→`<`, rc=1, class=`other` (expected `type_mismatch`), **killed=false (SURVIVED — misclassified; Lean did reject with "Type mismatch")**
- **M2_tripod_ones_neg3_to_0** — `tripod_ones`, UniversalCurvatureRigidity.lean, `-3`→`0`, rc=1, class=unsolved_goals, **killed=true**
- **M3_dirichlet_bessel_tighten_rhs** — `dirichlet_bessel`, UniversalCurvatureRigidity.lean, RHS `entropy Z`→`entropy Z - 1`, rc=1, class=type_mismatch, **killed=true**
- leg3 **FAIL** solely due to M1 classifier misclassification

## Integrity
- SHA-256(`STAGE1_GALILEI_VERDICT.json`) = `83b833ca6920258b379c19dd8e15386b8b25ebd5c0b9d175588a5f8023ab5c42`
- `spec_audit_stage1.py` under `python3 -I -B -W error` (with required args + `--no-live --no-mutations`): **EXIT=0, verdict=PASS critical=0 review=0 → PASSES**. (Note: `--no-live` is a script arg, must follow the script name — `python3 -I -B -W error --no-live script.py` fails with "Unknown option".)
