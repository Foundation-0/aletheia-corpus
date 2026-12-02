Task: Close ALL audit findings in `$HOME/Projects/expedition/verification/reports/AUDIT-S248-R1-PEER-A.md` (0C/3H/6M/8L) and `AUDIT-S248-R1-PEER-B.md` (0C/0H/0M/4L) PLUS all 15 `aletheia audit-check --lean-audit` findings in `$HOME/Projects/expedition/track-s248-boltzmann-lumpability-metashield/`, and achieve 100% `aletheia mutate --max-mutants 0` + 0 `audit-check` findings + 3x `-I` + `lake build` 0-warn + 100% `VerifyAxioms.lean` <= `[propext, Quot.sound]`.

Read BOTH audit reports in full before editing:
- `$HOME/Projects/expedition/verification/reports/AUDIT-S248-R1-PEER-A.md`
- `$HOME/Projects/expedition/verification/reports/AUDIT-S248-R1-PEER-B.md`
Also inspect `$HOME/Projects/expedition/track-s245-kahler-schur-ptkrein/test_strike2_r5.py` (or `test_kahler_schur_ptkrein_r5.py`) if helpful as a reference pattern for 100% `aletheia mutate` gate-injection + direct guard tests (write 100% clean-room tests for this bundle).

Required Closures (pure math / formal verification ONLY; ZERO model/vendor names, ZERO raw home paths, ZERO internal tracking IDs anywhere in public files):
1. **Close all 15 `aletheia audit-check --lean-audit` findings in `MetaObserverShield.lean`:**
   - Currently `aletheia audit-check --lean-audit` flags the `AxiomId` constructors `.sorryAx`, `.ofReduceBool`, `.trustCompiler` in `MetaObserverShield.lean` (`LEAN4_SORRY_AX`, `LEAN4_OF_REDUCE_BOOL`, `LEAN4_TRUST_COMPILER`).
   - Rename those `AxiomId` constructors cleanly (e.g., `axSorrySentinel`, `axReduceBool`, `axTrustCompiler`, `axClassicalChoice`, `axPropext`, `axQuotSound`) while keeping `parseAxiomName` mapping the exact external strings `"sorryAx"`, `"Lean.ofReduceBool"`, `"Lean.trustCompiler"`, `"Classical.choice"`, `"propext"`, `"Quot.sound"` inside string literals (which comment/string stripping safely skips!). Verify `aletheia audit-check --lean-audit` gives **0 findings**!

2. **Close Peer A H1 + Peer B F3 (Non-tautological Polymatroid Fibring Theorem):**
   - Currently `HarderNarasimhanPolygon.lean:1044-1071` defines `polymatroid_fibring_identity` over 9 free `RatQ.Q` values (`defect := hZ12 - hJ12`), and `IsSubmodular` (`:942`) is unused.
   - Replace that tautology with a **genuine constructive `RatPolymatroid m`** formalization over `SetMask m := Fin m → Bool` (or using `IsSubmodular` on integer/rational set functions):
     - Define `RatPolymatroid m` with `rank : SetMask m → RatQ.Q` (or `Int` coerced to `RatQ.Q`), `rank_empty : rank empty = 0`, `rank_mono`, and `rank_submod` (using `IsSubmodular`!).
     - Define `condMutualInfo h A B C := h(A ∪ C) + h(B ∪ C) - h(A ∪ B ∪ C) - h(C)` and **prove `condMutualInfo_nonneg`** from submodularity (`IsSubmodular` / `rank_submod`)!
     - Define `ruzsaDist h X Y := h(X ∪ Y) - (1/2) * (h X + h Y)` and `condRuzsaDist h X Y W := (h(X ∪ Y ∪ W) - h W) - (1/2) * ((h(X ∪ W) - h W) + (h(Y ∪ W) - h W))`.
     - Under genuine **polymatroid determinacy hypotheses** (`h (X ∪ U) = h X`, `h (Y ∪ V) = h Y`, `h (U ∪ V ∪ W) = h (U ∪ V)`, or standard conditional fibring determinacy where `S = U ∪ V` or `(X, Y, U, V, S, W)` satisfy `h(U ∪ X) = h X`, `h(V ∪ Y) = h Y`, `h(W ∪ S) = h S`, `h(U ∪ V ∪ S) = h(U ∪ V)` — verify the exact identity cleanly!), prove BOTH:
       - **`polymatroid_fibring_identity`**: `d_h(X, Y | S)` / `d_h(X, Y) = d_h(U, V) + d_h(X, Y | U ∪ V) + I_h(...)` where the defect is genuine `condMutualInfo` (NOT a free variable!), AND
       - **`polymatroid_fibring_drop_le`**: `d_h(U, V) + d_h(X, Y | U ∪ V) ≤ d_h(X, Y)` derived from `condMutualInfo_nonneg` (actually using `IsSubmodular`!), PLUS a concrete non-vacuous polymatroid witness over `Fin 6 → Bool` (with `IsSubmodular` proved by `decide` / arithmetic and `I_h = 1 > 0`!).
   - Also tie the Python coverage-function submodularity check in `verify_boltzmann_hn_shield.py` directly to a genuine `RatPolymatroid` fibring drop witness (not 9 disconnected rationals)!

3. **Close Peer A H2 + Peer B F2 (Licensing & Attribution):**
   - Add standard 21-line MIT `LICENSE` and clean `ATTRIBUTION.md` (citing Kemeny & Snell 1960, Harder & Narasimhan 1975, Bost, Grayson, Fujishige 2005, Gowers-Green-Manners-Tao).
   - Add `SPDX-License-Identifier: MIT` headers to ALL `.lean`, `.py`, `.toml`, and `.md` files (accurately noting `lean-toolchain` and `lake-manifest.json` are covered by `LICENSE`).

4. **Close Peer A H3 (Fail-closed Schema Validator):**
   - Harden `validate_fca_verdict_json` in Python:
     - Reject unknown extra top-level keys (`set(data.keys()) == set(FCA_REQUIRED)`) and unknown extra keys inside nested objects (`lab_statement`, `independent_statement`, `tool`).
     - Enforce cross-field consistency: when `verdict` is `"faithful"` (or anything other than `"does not build"`), require `axioms` is a non-null `list[str]`, `reviewer` is a non-null non-empty string, `independent_statement` is non-null, and `tool["version"]` does not contain `"pending"` / `"not-run"`!
     - Update the positive `sample_packet` in `run_suite_part_c` to be a fully populated valid packet, AND add R5 negative controls verifying that `"verdict": "faithful"` with `axioms: null` / `"pending"` / extra keys is rejected!

5. **Close Peer A M1, M2, M3, M4, M5, M6 & L1..L7:**
   - **M1 & L1 & Peer B F4:** Add ALL non-private `theorem` declarations across all 4 `.lean` modules to `VerifyAxioms.lean` (100% theorem coverage), and enforce exact **set equality** in Python against statically parsed theorems and live `lake env lean VerifyAxioms.lean` output (plus run `lake build` before live check!).
   - **M2:** Expand the static Lean scan to word-boundary regexes checking `sorry`, `admit`, `axiom` (excluding `#print axioms` in `VerifyAxioms.lean`), `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `macro`, `elab`, `set_option`, `Classical`, `ofReduceBool`, `trustCompiler`, `import Mathlib`, `import Lean` over `strip_lean_comments_and_strings`.
   - **M3:** Compute AST hygiene metrics dynamically via Python's `ast` module in `verify_boltzmann_hn_shield.py` over both `.py` files (`ast.Assert == 0`, `ast.Div == 0`, float constants `== 0`, disallowed imports `== 0`) and enforce via `require(...)`!
   - **M4:** In `MetaObserverShield.lean` and `VERIFICATION_RECEIPT.md`, state honestly that `MetaObserverShield` is an **abstract algebraic specification model** operating on caller-supplied `DeclMeta` / `PropExpr` (not inspecting real `.olean` environments), clarify `ctorIdx._impl` honestly as a modeled compiler-escape pattern (or test locally and qualify honestly), instantiate `checkNonVacuousStmt` on concrete examples, and remove the overclaiming `"ready to accompany upstream PR"` sentence.
   - **M5 & Peer B F1:** Rename `verify_strike5_6.py` -> `verify_boltzmann_hn_shield.py`, `STRIKE5_6_RECEIPT.md` -> `VERIFICATION_RECEIPT.md`, and name the new R5 test suite `test_boltzmann_hn_shield_r5.py` (delete old `verify_strike5_6.py` and `STRIKE5_6_RECEIPT.md`). Scrub ALL `track-s248*`, `Wave-33`, `STRIKE-5*`, `STRIKE-6`, `STRIKE5_6`, `aletheia`, `/home/`, `$HOME`, and model/vendor names from ALL files!
   - **M6:** Remove Receipt §4's uncheckable claims about external repo commits / external file SHA-256 hashes not present in this bundle; retain only the self-contained schema specification and verified bundle checks!
   - **L2:** Clarify `BoltzmannGraph` docstring (general rational polynomials over `Q`; add edge-nonnegativity / nonzero partition-function hypotheses where needed for Markov property!).
   - **L3:** Strengthen `nonVacuousStmt_sound` so it does NOT drop the R6 `NoDup` conclusion (`_`), generalize `dup_premise_always_rejected` to ANY duplicate pair in the list (not only head-of-list!), and document R7's syntactic scope honestly.
   - **L4:** Document `false_premise_no_certified_claim` and `contradictory_premise_no_certified_claim` honestly as witness-field sanity checks.
   - **L5:** Export clean public gate helpers `require_tier0_pure_init` and `require_decl_safe` in `verify_boltzmann_hn_shield.py` so R5-5..11 call real exported verifiers (not test-local wrappers), and make the JSON dup-key and NaN R5 controls use otherwise schema-valid payloads!
   - **L6:** Check `len(sample_qs) >= 2 * max_cost + 1` BEFORE the `new_qs` loop in `check_boltzmann_all_beta_certificate`.
   - **L7:** Remove unused `hc` at `HarderNarasimhanPolygon.lean:142` (`mediant_cross_identity`), and remove unsubstantiated `BEq String`/`omega`/`List.Mem` prose unless directly demonstrated.

6. **100% Mutation Kill Rate (`aletheia mutate --max-mutants 0`) & All Gates:**
   - Refactor `verify_boltzmann_hn_shield.py` with clean `ok_*` predicates called inside `require(...)` and write `test_boltzmann_hn_shield_r5.py` (direct guard & boundary tests + gate-injection across every suite pinned in `GATE_MANIFEST` + hygiene/axiom-parser fixture tests, ZERO bare asserts, ZERO floats).
   - Run `lake build` -> 0 errors, 0 warnings.
   - Run `lake env lean VerifyAxioms.lean` -> RC=0, 100% theorems strictly `<= [propext, Quot.sound]`.
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `verify_boltzmann_hn_shield.py` and `test_boltzmann_hn_shield_r5.py` (0 `__pycache__` left behind!).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate verify_boltzmann_hn_shield.py --test-cmd "python3 -I -B test_boltzmann_hn_shield_r5.py" --max-mutants 0 --workers 4` -> **100% kill rate (0 survivors)**!
   - Copy bundle (excluding `.lake/` and `__pycache__`) to `/tmp/check_s248_clean` and run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check /tmp/check_s248_clean --safety-scan --include-host-hygiene --lean-audit --allow-project-import RatQ BoltzmannLumpability HarderNarasimhanPolygon MetaObserverShield` -> **PASS (0 findings)**, then delete `/tmp/check_s248_clean`.
   - Update `VERIFICATION_RECEIPT.md` with accurate metrics, scope, and exact SHA-256 manifest of all shipped files (excluding `VERIFICATION_RECEIPT.md`).
   - Write a <=15-line receipt to `$HOME/Projects/expedition/scratch/EXT_S248_R2_RECEIPT.md`.
