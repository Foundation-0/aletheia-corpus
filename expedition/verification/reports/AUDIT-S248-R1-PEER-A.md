# Round-1 blinded audit: Boltzmann lumpability, HN polygon and meta-observer shield bundle

## VERDICT: **CONDITIONAL_PASS**

The core mathematics in `RatQ`, `BoltzmannLumpability` and `HarderNarasimhanPolygon` is correct. I found no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque` or Mathlib use in any Lean code. The headline theorems are non-vacuous and carry the right guards.

The bundle is not ready to go upstream for three reasons:
- **Overclaims:** the "polymatroid fibring" theorem is an algebraic tautology, and the meta-observer shield is a model that is not connected to any real Lean declaration.
- **Schema validator:** it is too weak and accepts a made-up `faithful` verdict.
- **Licensing:** there is no `LICENSE`, no `ATTRIBUTION.md` and no SPDX headers.

**Scope note:** I read every file in full. I did not run `lake build`, the Python script, or any SHA-256 check, because this audit was not allowed to run shell commands. So the axiom profile `[propext, Quot.sound]`, the 92/92 live result and the hashes in the receipt are **not independently reproduced**.

## SEVERITY_COUNTS (C/H/M/L): **0 / 3 / 6 / 8**

---

## Verified correct (no finding)

**RatQ**
- `mul_inv_cancel` (`RatQ.lean:500`) and `div_mul_cancel` (`:513`) both carry the `≠ 0` guard. `inv 0 = 0` is stated in its docstring.
- `finSum_comm` (`:647`) and `finSum_fiber` (`:718`) are sound.
- `eval_sub_eq_mul_quotLinear` (`:854`) is the Ruffini factor theorem.
- `poly_eval_zero_of_roots` (`:896`) requires `length ≤ d`, `NoDup` roots and `d ≤ #roots`. That is the correct root-count bound.

**BoltzmannLumpability**
- `intertwiner_iff_kemeny_snell` (`:169`) is a genuine two-way equivalence.
- `lumped_isMarkovKernel` (`:217`) correctly requires φ to be surjective.
- `lumpability_semigroup` (`:246`) holds for any V.
- `lumped_detailed_balance` and `lumped_boltzmann_equilibrium` (`:302`, `:345`) carry Markov, probability and detailed-balance hypotheses.
- `boltzmann_lumpability_all_beta` (`:484`): the discrepancy polynomial has length ≤ 2C+1 (`:444`), so 2C+1 distinct roots force it to vanish everywhere. Correct.
- `boltzmannKernel_intertwines` (`:499`) requires `Z_i(q) ≠ 0`.

**3-state witness (hand-checked)**
- P²: row 0 = (5/9, 3/9, 1/9), row 1 = (1/3, 1/3, 1/3), so (P²V)₀₁ = 1/9 ≠ 1/3 = (P²V)₁₁.
- With μ₀ = (½, ½, 0): μ₀P lumps to (5/6, 1/6), matching P̄ row 0.
- μ₀P² = (4/9, 1/3, 2/9), so block 1 gets 2/9 = 8/36.
- (P̄²)₀₁ = 5/36 + 4/36 = 9/36. The defect is 1/36. ✔
- `witness3_p2_obstruction` (`:643`) holds for all P̄ because two rows in the same block differ. It is non-vacuous.

**HarderNarasimhanPolygon**
- The slope relations clear denominators and need `dr > 0` side conditions in the transitivity lemmas (`:75–132`), so nothing divides by zero.
- The mediant identities (`:136`, `:147`) are correct.
- `hn_global_upper_envelope` (`:571`), `hn_filtration_unique` (`:775`), `bestNextAux_spec` (`:810`), `hnFiltration_isHN` and `hn_exists_unique` (`:928–935`) are sound.
- `strictly_concave_full_chain_is_unique_hn` (`:1024`) correctly guards `i+2 ≤ n`.

**MetaObserverShield**
- The tier-lattice laws hold: `tierJoin_comm`, `_assoc`, `_le_iff`, `_mono`.
- The classifier results hold: `classifyProfile_tier0_iff`, `_not_rejected_iff`, `_monotone`, `_append` and `classifyAudit_tier0_iff`.
- `AxiomId.sorryAx`, `.ofReduceBool` and the other entries are constructors of a data type, not Lean axioms. I did not count them as violations.

**VerifyAxioms coverage**
- 20 + 25 + 17 + 30 = 92 `#print axioms` lines.
- Every theorem the receipt names has a matching line.

**Python arithmetic**
- No float use, no `/` or `//` operator in code (`q_div` uses the `Fraction` constructor) and no bare `assert`.
- I hand-checked the A1 and A2 detailed-balance and lumpability data and the A3 all-β polynomials. All correct.
- R5-2 checks out: Δ(q) = 6q² − 5q + 1, and at q = 2/3 the block-1 probabilities are 18/47 vs 3/8.
- R5-3 and R5-4 are valid profiles that hit the real checker.

---

## Findings

### HIGH

**H1. `polymatroid_fibring_identity` is an algebraic tautology with an overclaiming docstring.**
- **Where:** `HarderNarasimhanPolygon.lean:1044-1071`.
- **Problem:** `defect := hZ12 − hJ12` is defined so that the identity telescopes. It holds for **any** nine rationals once `hJ1 = hZ1` and `hJ2 = hZ2`. There is no entropy, polymatroid, submodularity or Ruzsa-distance hypothesis. The docstring's "Ruzsa-distance equality" and "conditional mutual-information fibring defect" are not what the theorem proves.
- **Related gaps:**
  - `IsSubmodular` (`:942`) is defined but no theorem uses it.
  - The Python mirror (`verify_strike5_6.py:480-495`) checks the same tautology.
  - The coverage-function submodularity check (`:453-469`) is not tied to any Lean claim.
  - The receipt still claims "submodular & fibring identities" (`STRIKE5_6_RECEIPT.md:19`, `:32`, `:47`).
- **Fix:** rename it to a telescoping identity, or add real polymatroid axioms and use them.

**H2. No licensing or attribution files.**
- There is no `LICENSE`, no `ATTRIBUTION.md`, and no SPDX header in any of the 5 `.lean` files or the `.py` file.
- This blocks any upstream submission.

**H3. The `formal-claims-audit` schema validator accepts a made-up `faithful` verdict.**
- **Where:** `verify_strike5_6.py:822-843`.
- **Problem:** the positive sample packet has `verdict: "faithful"` while `axioms: null`, `independent_statement: null`, `reviewer: null` and the build is "pending". The validator passes it. That breaks the receipt's own rule (`STRIKE5_6_RECEIPT.md:71`) against reporting `faithful` verdicts that are not backed by a build.
- **Other gaps in the validator:**
  - Extra or unknown top-level keys are not rejected. It only checks that the 13 required keys are present, not that they are the only keys.
  - It does not check that the build state and `axioms` are consistent with each other.

### MEDIUM

**M1. The live axiom gate does not enforce the claimed 92/92.**
- **Where:** `verify_strike5_6.py:807`.
- **Problem:** it only requires `len(axiom_lines) >= 90`. It never matches theorem names against the expected list. Two dropped `#print` lines, or a silently renamed theorem, would still pass. The receipt says "92/92" (`STRIKE5_6_RECEIPT.md:48`).

**M2. The static scan is incomplete.**
- **Where:** `verify_strike5_6.py:777-796`.
- **Problem:** it only searches for `sorry`, `native_decide`, `axiom` and `import Mathlib`. It does not check for `unsafe`, `implemented_by`, `extern`, `opaque`, `@[csimp]`, `Classical`, `admit`, or `set_option` and `macro` overrides.
- My manual grep found none of these, but the script would not catch them.

**M3. The verifier's hygiene metrics are hard-coded, not computed.**
- `"bare_asserts": 0` and `"exact_q_only": True` are literals (`verify_strike5_6.py:1010-1011`).
- The receipt's `ast_div=0` and `float_consts=0` (`STRIKE5_6_RECEIPT.md:6`) come from no shipped code. There is no AST self-scan.

**M4. MetaObserverShield is a model, not connected to any real Lean declaration.**
- **Declaration metadata is self-reported:** `DeclMeta` fields such as `isCompilerGenerated` and `isUnsafe` are supplied by the caller (`MetaObserverShield.lean:113-118`). Nothing reads the actual Lean environment. "Fail-closed" therefore only holds relative to trusting those inputs.
- **The non-vacuity guard is never applied:** `PropExpr` (`:438`) is never used on any theorem in this bundle.
- **`ctorIdx._impl` is unchecked:** whether `ctorIdx._impl` exists in v4.36.0 is not checked anywhere in the bundle.
- **Receipt overclaim:** the claim that it is "ready to accompany" an upstream PR (`STRIKE5_6_RECEIPT.md:84`) goes too far.

**M5. Internal tracking IDs appear in shipped files.**
- `track-s248-boltzmann-lumpability-metashield` (`STRIKE5_6_RECEIPT.md:3`).
- `Wave-33` and `STRIKE-5`/`STRIKE-6` appear in the receipt title and throughout, in the Lean headers (`BoltzmannLumpability.lean:2`, `HarderNarasimhanPolygon.lean:2`, `MetaObserverShield.lean:2`), in `VerifyAxioms.lean:4-6`, and in the Python docstring.
- The file name `STRIKE5_6_RECEIPT.md` is itself an internal ID.
- I found no `[REDACTED_SECRET:unix_home_path]`, `$HOME` or `LOCK-C*` strings.

**M6. Receipt §4 makes claims the bundle cannot back up.**
- **Where:** `STRIKE5_6_RECEIPT.md:62-84`.
- **Problem:** it cites upstream repo state, pinned commits, truncated SHA-256 values and "Verified" file hashes for files that are not in the bundle. None of it can be checked here, and it should not be presented as verified.

### LOW

**L1. Some public declarations are not in `VerifyAxioms`.**
- Examples: `RatQ.sub_eq_zero_iff`, `quotLinear_length_le`, `finSum_ite_eq`, `HarderNarasimhanPolygon.hnBuild_props`, `mediant_le_iff_*`, `rangeChainFrom_*`, `MetaObserverShield.evalHyps_append`, `tierJoin_idem`, the def `certifiedClaim_cut_compose`, and the private `Std.Associative` / `Std.Commutative` instances (`HarderNarasimhanPolygon.lean:1036-1037`).
- Where these are used by audited theorems they are covered transitively. Unused ones are unchecked.
- The receipt row for RatQ names 16 theorems but says "20 audited" (`STRIKE5_6_RECEIPT.md:30`).

**L2. `BoltzmannGraph` is described more narrowly than it is defined.**
- **Where:** `BoltzmannLumpability.lean:418-427`.
- **Problem:** the docstring says "integer costs", but the structure accepts any polynomial over Q, including negative coefficients. There is no positivity guard, so `boltzmannKernel` (`:475`) need not be Markov.
- The theorem is a generalisation rather than a weakening, but the name and docstring are imprecise.

**L3. The non-vacuity soundness results are weaker than their names.**
- `nonVacuousStmt_sound` drops the R6 conclusion (`MetaObserverShield.lean:522`, the `_`).
- `dup_premise_always_rejected` only covers a duplicate at the head of the list (`:561`).
- R7 is purely syntactic, so a goal like `or (atom 0) (not (atom 0))` passes.

**L4. Two "rejection" theorems are true by construction.**
- `false_premise_no_certified_claim` and `contradictory_premise_no_certified_claim` (`MetaObserverShield.lean:405-414`) follow directly from the `witness_valid` field. They carry little information.

**L5. Some R5 controls go through test-local wrappers.**
- R5-5 to R5-11 go through `check_tier0_only` and `check_decl_gate` (`verify_strike5_6.py:908`, `:927`), which create the error codes themselves. They do still call the real classifiers.
- The JSON dup-key and NaN controls (`:968-975`) are not otherwise schema-valid payloads.

**L6. Certificate check order.**
- `check_boltzmann_all_beta_certificate` checks the `2C+1` threshold only after the fresh-q checks (`verify_strike5_6.py:181-186`). With too few samples, it can fail with a different error first.

**L7. Minor cleanup items.**
- Dead code: unused `hc` at `HarderNarasimhanPolygon.lean:142`.
- The receipt's "engineering note" says `BEq String`, `omega` and `List.Mem` pull in `Classical.choice` (`STRIKE5_6_RECEIPT.md:35-39`). Nothing in the bundle demonstrates this.

**L8. Build, hashes and axiom output were not reproduced in this audit.** This is the scope limit described above.

---

## Prior-art (Law-4) assessment
- **N0/N1 tags:** the tags for Kemeny–Snell 1960 and Harder–Narasimhan 1975 / Bost / Grayson are honest. Neither result is presented as new.
- **HN scope:** the HN module formalises only the combinatorial concave-polygon (upper hull) result for one rank/degree profile, not HN filtrations of bundles. The "HN filtration" naming should say so.
- **Fujishige 2005:** the citation is not backed by any submodularity theorem (H1).
- **N2:** no N2 claim is made. ✔

---

**PROMOTE_TO_F0_AND_UPSTREAM: NO**

What has to be fixed first: rescope or prove H1, add licensing (H2), tighten the validator (H3), enforce exact name matching in the axiom gate (M1), remove internal IDs (M5), and reproduce the build and axiom output independently (L8).
