# PR Draft: `google-deepmind/formal-papers`

**Target:** `https://github.com/google-deepmind/formal-papers` (`Apache-2.0`, `isPrivate: false`, `main @ 642cfe616f`, Lean `v4.36.0`, `0` open PRs)  
**Patch:** `formal-papers-verifier.patch` (`8 files changed, 1010 insertions(+), 80 deletions(-)`)  
**CLA & Policy Gate (for sign-off before opening):** `CONTRIBUTING.md` requires a signed [Google Contributor License Agreement](https://cla.developers.google.com/) under Apache-2.0 and prohibits AI tool `Co-Authored-By:` trailers on commits. Confirm CLA status on the submitting GitHub account before pushing or opening the PR.

**Title:**
`fix(meta,scripts): close #sr_verify_against, #sr_check_nonvacuous, and check_source_options bypasses`

**Body:**

## Summary

- **Contribution type:** [ ] Paper formalization (`formal-papers-<period>`) · [ ] `PaperLib` module / megatheorem discharge (`formal-papers`) · [x] Tooling / docs
- **Source work (if applicable):** N/A (tooling and verifier hardening)
- **Target package path:** `PaperLib/Meta/{Audit,VacuityAudit,StyleAudit}.lean`, `scripts/{check_source_options,pre_commit,test_pre_commit,test_check_source_options,test_meta_audit}.py`
- **Main theorems / declarations formalized:** N/A (meta audit commands, static source-option checks, and regression tests)

Five verifier bypasses (plus a `pre_commit.py` gating conflict when editing `PaperLib/Meta/*.lean`) let invalid specifications, vacuous or tautological declarations, and disallowed compiler-override attributes or imports pass static and command-level checks with exit code `0`:

1. **Parameterized `Prop` predicate bypass in `#sr_verify_against` (`PaperLib/Meta/Audit.lean`):**
   Because `rawSpecType.consumeMData.isProp` is only `true` for nullary `Prop` definitions, a parameterized specification such as `def spec_param (n : Nat) : Prop := n = n + 1` fell into the `else` branch and compared types against `Nat → Prop` instead of unfolding the body. As a result, a bogus predicate passed cleanly (`rc=0`):
   ```lean
   import PaperLib.Meta.Audit
   def spec_param (n : Nat) : Prop := n = n + 1
   def proof_param (_n : Nat) : Prop := True
   #sr_verify_against proof_param spec_param -- previously rc=0
   ```
   Unwrapping `rawSpecType` with `forallTelescopeReducing` and checking `(← whnf body).consumeMData.isProp` handles nullary, parameterized, aliased, dependent, higher-order, `let`-typed, and universe-polymorphic `Prop` definitions by instantiating `specInfo`'s body across the telescope (`mkForallFVars xs (specVal.beta xs)`), while rejecting bodyless `Prop`-returning `axiom`/`opaque` specs and preserving theorem-against-theorem comparisons.

2. **Syntactic-only vacuity and tautology checks in `#sr_check_nonvacuous`, `#sr_witness`, and `#sr_check_idiomatic` (`PaperLib/Meta/VacuityAudit.lean`, `PaperLib/Meta/StyleAudit.lean`):**
   Both gates computed `whnfD` for `True`/`False`, yet ran `isSyntacticEqSelf`, `isSyntacticExcludedMiddle`, and `isSyntacticNeqSelf` on unreduced syntax and only rejected literal `False` or `a ≠ a` hypotheses. Two minimal reproducers passed with `rc=0` under both `#sr_check_nonvacuous` and `#sr_check_idiomatic`:
   ```lean
   import PaperLib.Meta.VacuityAudit
   theorem vac_arith (_h : 1 = 2) : 3 = 4 := by contradiction
   #sr_check_nonvacuous vac_arith -- previously rc=0

   def MyEq (x : Nat) : Prop := x = x
   theorem my_eq_thm (n : Nat) : MyEq n := rfl
   #sr_check_nonvacuous my_eq_thm -- previously rc=0
   ```
   The fix consolidates signature checking into `checkNonVacuousSignature` (shared across `#sr_check_nonvacuous`, `#sr_check_idiomatic`, and `#sr_witness`):
   - Runs `isSyntacticEqSelf`, `isSyntacticExcludedMiddle`, and `isSyntacticNeqSelf` on both raw and `whnfD`-reduced expressions (including `p → False` negations, `whnfD`-reduced `Or` arms, and tautological conjunctions such as `True ∧ True`), while keeping syntactic `lhs == rhs` inside `Eq` so genuine definitional identities such as `n + 0 = n := rfl` remain accepted.
   - Peels `def`-aliased outer quantifiers/implications via `peelSpecBinders` while stopping at `Not`, `Ne`, and both direct and `def`-aliased `P → False` negation arrows so legitimate negation theorems (`1 ≠ 2`, `n ≠ n + 1`, `¬ (0 = n + 1)`, `(0 = n + 1) → False`) pass unaffected.
   - Adds a bounded soundness-preserving `isTriviallyAbsurdProp` detector catching `False`/`Empty`/`PEmpty`/`Fin 0`, `¬ True`, `True = False`, `True ↔ False`, distinct `Nat`/`String` literals in `Eq` (`1 = 2`), `0 = n + 1` and `n = n + 1`, distinct constructors and injective fields of non-`Prop` inductive types (`true = false`, `(1 : Int) = (2 : Int)` — explicitly guarded by `!(← isProp (← inferType lhsW))` so `Prop` proof-irrelevance equalities such as `Or.inl h1 = Or.inr h2` and `Exists.intro 1 h1 = Exists.intro 2 h2` remain accepted), impossible ground/successor `Nat.le` bounds (`2 < 1`, `n < 0`), universally quantified absurdities over canonically inhabited core domains (`∀ _ : Nat, 1 = 2`, while leaving `∀ _ : Empty, 1 = 2` accepted), and propagation through `And`, `Or`, and `Exists`.

3. **Multi-attribute, `attribute [...]`, and guillemet-escaped bypasses in `scripts/check_source_options.py`:**
   `_SOUNDNESS_BYPASS_RE` only matched `@\s*\[\s*(?:implemented_by|extern)\b`, `ATTRIBUTE_OPENER_PATTERN` stopped early on nested brackets or `]` inside strings, and `strip_comments_and_strings` blanked `«...»` guillemet interiors — allowing live Lean `v4.36.0` compiler overrides and direct `Lean` imports to pass `forbidden_tokens(..., check_headers=True)` with `{}`:
   - `@[inline, implemented_by foo] def bar : Nat := 0`
   - `attribute [implemented_by foo] bar`
   - `@[«implemented_by» my_impl] def my_spec : Nat := 0` (compiles and executes `my_impl` in Lean `v4.36.0`)
   - `@[inline, extern "c_foo"] def bar : Nat := 0` and `attribute [extern "c_foo"] bar`
   - `import «Lean»` (compiles and imports `Lean` in Lean `v4.36.0`)
   - `attribute [megatheorem] foo` and `@[«megatheorem»]` (with `in_papers=True`)
   Adding `_iter_attribute_top_level_spans` (tracking nested `[...]` depth over masked source and flushing unclosed `depth >= 1` tails fail-closed) paired with `_unmask_guillemets` and `_iter_attr_token_matches` catches depth-1 bare and exact guillemet-escaped attributes (`implemented_by`, `extern`, `csimp`, registration attributes, and `in_papers` `megatheorem`/`megatheorem_corollary`), guillemet-escaped options (`«skipKernelTC»`, `«maxHeartbeats» 0`), and guillemet-escaped compiler imports (`import «Lean»`) without false positives on nested arguments (`@[simp [extern]]`), dot-qualified attribute arguments (`@[inherit_doc Foo.extern]`, `@[inherit_doc Foo.«extern»]`), multi-word guillemets (`@[«my implemented_by»]`), comments, or string literals. Note that `KernelCheck.lean` runs during non-`--fast` `scripts/pre_commit.py` on content modules, whereas `.github/workflows/lean_action_ci.yml` invokes `pre_commit.py --fast` and does not invoke `kernel-check`; closing these static gaps protects CI directly as well as aligning the static pre-filter with `KernelCheck.lean`.

4. **`PaperLib/Meta/` exclusion parity in `scripts/pre_commit.py`:**
   `check_source_options.py --all` skips `PaperLib/Meta/**`, whereas `pre_commit.py` passed `PaperLib/Meta/*.lean` explicitly to `check_source_options.py`, causing `pre_commit.py --fast` (and CI) to reject legitimate edits to `PaperLib/Meta/` on `meta`/`elab`/`import Lean`. Filtering `PaperLib/Meta.lean` and `PaperLib/Meta/` out of `source_option_lean` restores parity while continuing to scan `PaperLib.lean` and all content modules.

## Licensing & Attribution

- [ ] All committed Lean / docs code is contributed under **Apache-2.0** and I have signed (or will sign) the [Google CLA](https://cla.developers.google.com/).
- [x] Any AI tools used are **not** listed as commit authors or `Co-Authored-By:` co-authors, and the origins of submitted material are accurately represented.
- [ ] Source license verified permissive (`CC-BY-4.0 / 3.0 / 2.5 / 2.0 / 1.0`, `CC0-1.0`, `CC-PDM-1.0`, `CC-PDDC`, `Apache-2.0`, `MIT`, `BSD-2-Clause`, `BSD-3-Clause`, or public domain — no `NC`/`ND`/`SA`) OR I am an author/copyright holder of the source work (`arXiv-1.0`). *(N/A — tooling PR, no third-party paper source)*
- [ ] For `CC-BY` / `CC0` works: `README.md ## Source & Attribution` and `/- Source paper attribution (adapted work): ... -/` headers after `module` are included. *(N/A — tooling PR)*
- [x] **No raw manuscript / paper source files committed** (`.source/` and `source/` are absent from `git status` and this PR diff).

## Verification Checklist

- [x] `lake build` compiles cleanly with zero `sorry`, zero `admit`, and zero warnings. *(Verified in isolated Lean `v4.36.0` build of `PaperLib.Meta.{Compat,Audit,VacuityAudit,StyleAudit}` using exact `lakefile.toml` `[leanOptions]`, `10 jobs`, `0` warnings; `lake env leanchecker --fresh` exited `0` on all `4/4` modules.)*
- [ ] `lake exe runLinter` and `lake exe module-system` pass on all touched modules. *(CI-deferred — requires full Mathlib/TauCeti/PaperLib build cache in `Lean Action CI`)*
- [ ] `lake exe axioms` audited — standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, plus any cited `PaperLib` `megatheorem`s disclosed below. *(CI-deferred for full repo; `PaperLib.Meta.*` are `public meta` tooling modules checked `sorry`-free and `leanchecker --fresh` clean)*
  - Axioms / megatheorems used: standard Lean axioms only (meta tooling modules, `0` `sorry`, `0` custom axioms).
- [ ] For work PRs (`formal-papers-<period>`): static & metadata gates pass (`scripts/fix_lean_lint.py --check`, `scripts/check_source_options.py`, `scripts/formalization_yaml.py validate`, and `scripts/doctor.py check-pr`). *(N/A — hub `formal-papers` tooling PR; `scripts/formalization_yaml.py validate formalization.yaml` exits `0`)*
- [ ] For `PaperLib/` PRs (`formal-papers`): `scripts/pre_commit.py`, `scripts/check_annotations.py`, and `scripts/reverse_cone_ci.py` pass. *(`scripts/pre_commit.py --fast` passes `4/4` checks including `Import DAG clean` on the full 8-file diff; `check_annotations.py` is N/A for `PaperLib/Meta/`; full `reverse_cone_ci.py --execute` is CI-deferred pending full cache)*
- [ ] Statement fidelity audited against compiled source (non-vacuity witnesses included; totalization guards checked; no `ERRATA*.md` or `PROGRESS.md`; `status.axioms` omitted from hand-authored `formalization.yaml`). *(N/A — tooling PR; no paper formalization statements added)*

Additional standalone regression and corpus checks run locally:

- [x] Full Python + Lean `unittest` suite (`python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `unittest discover -s scripts -t scripts -p "test_*.py"`): **`103/103` tests pass** in all three modes (`90/90` existing + `13` new test methods: `5` in `test_check_source_options.py` covering `52` subcases; `7` in `test_meta_audit.py` covering `100` Lean gate checks [`97` core + `3` isolated headline reruns] plus `1` multi-line diagnostic parser test, running under exact `lakefile.toml` `-D` flags; `1` in `test_pre_commit.py`; `test_meta_audit.py` skips cleanly when `lean` is absent in the `metadata` CI job).
- [x] Full `PaperLib/` corpus false-positive check with patched `check_source_options.forbidden_tokens(..., check_headers=True, in_papers=False)` across all `84,004` non-Meta `.lean` files (`947` `_SOUNDNESS_KEYWORDS`, `83` guillemet-containing, `1,568` `has_candidate`, and `77,070` broader keyword/attribute files): **`0` hits / `0` false positives**.

## Formalization Notes / Caveats

- **`#sr_verify_against` contract:** Compares types via `isDefEq` at `.default` transparency (binder-info insensitive) after checking distinct names, current-module axiom purity on `proofId`, and matching `levelParams.length`. `Prop`-returning specifications unfold their definition body across `forallTelescopeReducing` (rejecting bodyless `axiom`/`opaque` specs); non-`Prop` specifications (e.g. theorems or `Type`-valued declarations) compare directly against `rawSpecType`, matching baseline behavior.
- **Bounded vacuity/tautology scope:** `isTriviallyAbsurdProp` and `isTautologicalConclusion?` are intentionally bounded, soundness-preserving structural detectors (not a general SAT/SMT decision procedure) so real `PaperLib` theorems do not suffer false positives.
- **`PaperLib/Meta/Linter/UnusedPropHyp.lean`:** Intentionally left scoped to explicit `Prop` binders to avoid false positives on implicit or typeclass `Prop` binders introduced via `variable` across `PaperLib`.
