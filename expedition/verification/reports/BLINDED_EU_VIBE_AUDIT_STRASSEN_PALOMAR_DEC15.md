# Blinded Independent EU RO Sharpness Pre-Audit — Finite-Profile Catalytic Strassen Positivstellensatz Converse (Palomar Submission 6)

- **Date (UTC):** `2026-12-15`
- **Auditor:** Independent EU read-only peer (`vibe` CLI / `mistral-large-4-0`, `--read-only --thinking low`, zero bash, parallel `read_file` over clean read-only snapshot; prompt completely blinded with zero model/vendor/CLI/internal identifiers)
- **Target Package:** `Foundation-0/math0` branch `palomar/strassen-converse`, `project_path: studies/strassen-positivstellensatz-converse`
- **Overall Verdict:** `PASS_WITH_MINOR_NOTES` (`0` blockers, `1` actionable clarity note resolved post-audit, `2` benign notes)

---

## Verbatim Auditor Report

### Verdict
`PASS_WITH_MINOR_NOTES`

### Blockers
None.

### Minor Notes
1. **`scripts/check.sh` step 6 header overclaims C11 verification** (`scripts/check.sh:313` prints "6/6 ... and ISO C11 (O3 + ASan/UBSan) verification", but lines 318–325 run only the Python verifier three ways; no `cc`/C11 invocation exists anywhere in the script). `README.md:70` (module table) and `formalization.yaml` `review.notes` both claim the C11 ASan/UBSan parity is part of the harness. Either the step header/README claim should be dropped or the C11 step restored.
2. **`.github/workflows/palomar-preflight.yml:20`** carries `request_id: preflight001` — a tracking-ID-shaped field, though it is a required input of the reusable `PalomarSubmission` workflow, so likely benign.
3. `finite_power_catalytic_positivstellensatz` is trivially true at `r = 0` (powers reduce to `one`), but this is an honest instantiation, not a claimed sharp case — no action needed.

### Audit Checklist (Dimensions 1–5)

**1. Mathematical Scope Fidelity & Overclaim Check — PASS**
- `Challenge.lean:9-23` header explicitly scopes all converses to `Z2Semiring`, `TensorProfile`, finite rational move cones, fixed finite `r : Nat`, and disclaims Strassen's infinite-dimensional real asymptotic spectrum theorem.
- `studies/.../README.md:3-5` and `README.md:57-61` ("Explicit Scope Boundaries") repeat the same exclusions (no general `n x n` exponent bounds, no `ω`).
- `formalization.yaml` `project.description` and `status.scope` state the identical boundary, including "not formalised" items.
- `finite_power_catalytic_positivstellensatz` (`Challenge.lean` ~line 186; `formalization.yaml` `fidelity.divergences` item 1) is described as the move-cone converse applied to lifted `(u_k)^r ⪯ (v_k)^r` — no `r → ∞` limit is claimed anywhere. Honest.

**2. Zero Custom-Type Trust Gap — PASS**
- `Challenge.lean`: 280 lines, 19,663 bytes (< 32 KiB), zero `import` lines (line 5 is bare `module`); all 20 theorems use only `Nat`, `Int`, `Rat`, `Fin`, `Bool` plus the in-file mathematical structures. `scripts/check.sh:55-57` enforces the no-import rule.
- `Bridge.lean` builds a verified ordered-field isomorphism (`ofRatQ`/`toRatQ` with `ofRatQ_eq_iff`, `ofRatQ_le_iff`, `ofRatQ_lt_iff`, `ofRatQ_add/mul/pow`, `sumFin`/`dotRat`/`dotNatRat` transports, lines 30–210), structure-level `rfl` isomorphisms `toZ2`/`toTP`, spectral-point transports `toZ2Point`/`ofTPPoint` etc., and per-definition `iff` bridges (`farkasPrimal_iff`, `farkasDual_iff`, `conicSeparator_iff`, `conicCertificate_iff`, `natCatalyticCert_iff`, `natConeSeparator_iff`, `catalyticConeDom_iff`, `spectralConeSeparator_iff`, `cone_forall_w_iff`). Traced the sign/denominator algebra in `ofRatQ_le_iff`/`ofRatQ_lt_iff` (cross-multiplication by positive denominators `hk1`, `hk2`) and the `u`/`v` side placement in `CatalyticConeDom`/`SpectralConeSeparator`/`NatConeSeparator` — no swaps, no weakened conversions, no trivialisation. `Solution.lean` is a pure re-export of `StrassenBridge` results with byte-identical statements.

**3. Sharpness, Non-Vacuity, Zero Vacuous Binders — PASS**
- All 20 theorems in `Challenge.lean` (~lines 127–276) have live binders; hypotheses `hn : 1 ≤ n`, `hz : 0 < φ.eval z`, `0 < D` are all semantically load-bearing, and degenerate indices are handled explicitly (`fstIdx`/`sndIdx` `b = 0` cases via `Fin.elim0`, `Challenge.lean:105-109`). Quantification over all `m n r N` means `m = 0`/`r = 0` cases don't render any theorem vacuous.
- Every prose `<->` claim has a matching `↔` in `Challenge.lean` (e.g. `farkas_iff_not_dual`, `nat_cone_farkas_duality`, `two_move_pareto_boundary`).
- Benchmarks are non-trivial and arithmetic was spot-checked: `7^3..7^5 = 343/2401/16807` vs `8^3..8^5 = 512/4096/32768`; the Pareto boundary `19 ≤ a ∧ 19 ≤ b` is consistent with `D = 1, q = (3, 5)` (`3·3 + 2·5 = 19`) and separator `w = (0,1,7,12)` giving `w·y = 18 < 19 = w·x` at `(18,18)`; `avgFunctional` obstruction `121/4 < 65/2` checks out. The five obstruction theorems each target a distinct dropped hypothesis (catalyst, positivity, nonnegativity, submultiplicativity, scaling).

**4. Axiom Accounting, Metadata, Workflows — PASS (with note 2 above)**
- `comparator.json:5-25` lists exactly the 20 theorem names in the same order as `Challenge.lean` and `Solution.lean`; `permitted_axioms` = `[propext, Classical.choice, Quot.sound]` (`comparator.json:26-30`).
- `formalization.yaml` v0.4 (line 3), `license: "Apache-2.0"` (line 25), single human author/maintainer, per-theorem axiom split (`concrete_semirings_valid` = `[propext, Quot.sound]`, other 19 add `Classical.choice`) matches `status.scope` text; `main_results` and `alignment.statements` names/orders match the comparator; `sources` carry `relationship` + `author_endorsement` fields; `related_formalizations` references only the public `Foundation-0/math0` commit. No private paths or leaked IDs found.
- Workflows: `palomar-preflight.yml:5-7` and `ci.yml:9-11` both target branch `palomar/strassen-converse`; `project_path`, `comparator_config_path`, `formalization_metadata_path` (line 21) all point into the study directory consistently.

**5. Verification Script & Reproducibility — PASS (with note 1 above)**
- `scripts/check.sh` enforces: build (step 1); hygiene greps for `sorry`/`native_decide`/`axiom`/`set_option`/imports and module headers (step 2, lines 41–66); `≤300` lines / `≤32` KiB on `Challenge.lean`; `Defs.lean`/`Challenge.lean` definition-prefix byte identity; dynamically computed theorem count/order across `Challenge.lean`, `Solution.lean`, `comparator.json`, and both `formalization.yaml` sections (step 3, lines 68–121); full-signature equality via Python regex over complete statements with whitespace normalisation only — no truncation (lines 100–120); kernel-level `Expr`/`levelParams`/transitive-dependency parity between Challenge and Solution plus per-theorem axiom audit including the special "no `Classical.choice` on `concrete_semirings_valid`" check and the 4-module constructive-core zero-`Classical.choice` sweep (step 4, lines 123–262); `leanchecker --fresh` (step 5, skippable only via documented `--quick`); Python verifier in 3 modes + mutant suite (step 6). No false-pass edge case found in the signature or axiom parsing.

---

## Post-Audit Resolution

- **Minor Note 1 (Resolved):** Although `test_strassen_pos.py` already invoked `spv.check_c11_parity(STUDY_DIR, raw)` internally, `studies/strassen-positivstellensatz-converse/scripts/check.sh` Step 6 was updated to also invoke `python3 -I -B strassen_pos_verify.py --check-c11-parity --verbose` AND direct `cc -std=c11 -O3` and `cc -std=c11 -O1 -g -fsanitize=address,undefined` compilations with `cmp -s certificate.json` directly inside `scripts/check.sh`, making the C11 parity check transparent to any reader inspecting `scripts/check.sh` alone.
- **Minor Note 2 (Confirmed Benign):** `request_id: preflight001` is a required input of `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@e54accd4d2753bddebc7a485cad6f6ca73ec6df5`.
- **Minor Note 3 (Confirmed Benign):** `r = 0` is an honest universal base case of `finite_power_catalytic_positivstellensatz` over `r : Nat`.
- **Re-Verification:** Re-ran full `LAKE_SERIAL=1 flock /tmp/lean_build.lock studies/strassen-positivstellensatz-converse/scripts/check.sh` and `aletheia audit-check --safety-scan --include-host-hygiene` + `--lean-audit` after the edit: **100% PASS**.
